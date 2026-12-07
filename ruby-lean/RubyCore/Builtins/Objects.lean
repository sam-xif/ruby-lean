import RubyCore.Builtins.Numerics

/-!
BasicObject / Object core, Kernel I/O, and the nil / boolean rules.

Each rule file matches its own builtin ids and hands anything it does not
recognise to the next file in the chain.
-/

namespace RubyCore

namespace Builtins

/-- Does CRuby marshal an instance of `k` as a plain object (`T_OBJECT`, the
    `o` record), with nothing in the model standing in for native data? True
    when every class from `k` up to `Object` is a named class the program
    defined. A class the prelude or a modeled library defined (`libraryNamespace`)
    may be native data in CRuby (`Encoding`, `Struct`, an exception), or a
    library class whose instance variables differ from the real library's, so
    it answers no. `fuel` bounds the walk by the heap size. -/
def marshalPlainClass (h : Heap) : Nat → ObjId → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if k == Boot.objectId then true
    else match h.classPayload? k with
      | some cp =>
        cp.libraryNamespace.isNone && !cp.isModule && cp.attached.isNone &&
        cp.name != "" && cp.namePermanent &&
        match cp.superclass with
        | some s => marshalPlainClass h fuel s
        | none => false
      | none => false

/-- What `Marshal.dump` may write for a value without dispatching a user
    method: the immediates by name (`nil`, `true`, `false`, `integer`, `float`,
    `symbol`), `object` for a plain instance of a program-defined class, `string`,
    `array`, `hash` or `range` for an instance of exactly that core class (a
    Hash only without a default). Any value with a singleton class, a subclass
    of a core class, or other native data has no answer, and the prelude
    declines it. -/
def marshalKind (h : Heap) : Value → Option String
  | .ref o =>
    let obj := h.get o
    if obj.eigen.isSome then none else
    match obj.payload with
    | .none => if marshalPlainClass h h.objs.size obj.klass then some "object" else none
    | .str _ => if obj.klass == Boot.stringId then some "string" else none
    | .arr _ => if obj.klass == Boot.arrayId then some "array" else none
    -- A default (value or proc) is a `}` record or a TypeError, not a `{` one.
    | .hsh _ => if obj.klass == Boot.hashId && obj.hashDflt.isNone then some "hash" else none
    | .range _ _ _ => if obj.klass == Boot.rangeId then some "range" else none
    | _ => none
  | .nil => some "nil"
  | .bool true => some "true"
  | .bool false => some "false"
  | .int _ => some "integer"
  | .flt _ => some "float"
  | .sym _ => some "symbol"

/-- BasicObject / Object core, Kernel I/O, and the nil / boolean rules. -/
def runObjects (bid : String) (recv : Value) (args : List Value) (m : Machine) : BRes :=
  let h := m.heap
  match bid with
  | "Object#__coerce_defined?" =>
    .ok (.bool (match lookup h recv "coerce" with
      | some (_, md) => !md.undefined | none => false)) m
  | "BasicObject#method_missing" =>
    match args with
    | [] => .err Boot.argumentErrorId "no method name given" m
    | .sym name :: _ =>
      let desc := receiverDesc h recv
      match m.missingReason with
      | .vcall => .err Boot.nameErrorId
          s!"undefined local variable or method '{name}' for {desc}" m
      | .privateCall => .err Boot.noMethodErrorId
          s!"private method '{name}' called for {desc}" m
      | .protectedCall => .err Boot.noMethodErrorId
          s!"protected method '{name}' called for {desc}" m
      | .superCall => .err Boot.noMethodErrorId
          s!"super: no superclass method '{name}' for {desc}" m
      | .ordinary => .err Boot.noMethodErrorId
          s!"undefined method '{name}' for {desc}" m
    | name :: _ => .err Boot.argumentErrorId
        s!"method name must be a Symbol but {className h (realClassOf h name)} is given" m
  | "Object#===" =>
    match args with
    | [other] =>
      if recv.identEq other then .ok (.bool true) m
      else .unsupported "Object#=== requires its equality-dispatch twin"
    | _ => .err Boot.argumentErrorId
        s!"wrong number of arguments (given {args.length}, expected 1)" m
  /- ─── BasicObject / Object core ─── -/
  | "BasicObject#==" | "Object#==" =>
    match args with
    | [b] =>
      -- default == is identity — except Exception, which compares
      -- class + message [V]
      match recv, b with
      | .ref x, .ref y =>
        match (h.get x).payload, (h.get y).payload with
        | .exc ma, .exc mb =>
          .ok (.bool ((h.get x).klass == (h.get y).klass && valueEq h ma mb)) m
        | _, _ => .ok (.bool (recv.identEq b)) m
      | _, _ => .ok (.bool (recv.identEq b)) m
    | _ => .unsupported "==/arity"
  | "BasicObject#equal?" | "Object#equal?" =>
    match args with
    | [b] => .ok (.bool (recv.identEq b)) m
    | _ => .unsupported "equal?/arity"
  | "Object#eql?" =>
    match args with
    | [b] => .ok (.bool (valueEql h recv b)) m
    | _ => .unsupported "eql?/arity"
  | "BasicObject#!" | "Object#!" => .ok (.bool (!recv.truthy)) m
  | "BasicObject#!=" | "Object#!=" =>
    match args with
    | [b] => .ok (.bool (!(valueEq h recv b))) m
    | _ => .unsupported "!=/arity"
  | "Object#__write" =>
    -- The primitive the prelude's repr twins write through: append a String to
    -- stdout verbatim, with no rendering of any kind.
    binArg m args fun a =>
      match strPayload? h a with
      | some str =>
        if isBinaryStr h a && hasHighByte str then
          .unsupported "__write of a byte string holding a byte ≥ 0x80"
        else .ok .nil { m with out := m.out ++ str }
      | none => .unsupported "__write of a non-String"
  | "Object#__addr_str" =>
    -- The `0x…` an object's default `inspect` carries. The observation
    -- normalizes addresses on both sides, so only the *shape* matters — but it
    -- has to be `Repr.fakeAddr`'s shape, since the two render the same objects.
    match recv with
    | .ref o => okStr m (fakeAddr o)
    | _ => .unsupported "__addr_str of an immediate"
  | "Object#to_s" | "Object#__any_to_s" =>
    -- A resolved Object#to_s renders class/address even on a native payload.
    -- Only main's ordinary to_s has the special singleton spelling.
    if bid == "Object#to_s" && recv.identEq (.ref Boot.mainId) then okStr m "main" else
    -- CRuby's **`rb_any_to_s`**: `#<Foo:0x…>`, the form every C-level
    -- renderer falls back to when a user `to_s` hands it something that is not a
    -- String. A primitive rather than prelude Ruby for the reason `Heap.anyToS`
    -- gives: the C function names the class through `rb_obj_class` and
    -- `rb_class2name`, so it **dispatches nothing** — `"#{Foo.new}"` with a bad
    -- `Foo#to_s` *and* a `def Foo.to_s` still says `#<Foo:0x…>` [V], which a Ruby
    -- `self.class.to_s` would get wrong. `realClassOf`, so a singleton method on
    -- the object does not rename it either [V].
    --
    -- Not `Heap.anyToS`: that one is the *eigenclass naming* rule, where a class
    -- argument is named by its path (`#<Class:Foo>`). Here a class is just an
    -- object of class `Class` — `"#{Foo}"` with a bad `Foo.to_s` is
    -- `#<Class:0x…>` [V], not `Foo`.
    match recv with
    | .ref o => okStr m s!"#<{className h (realClassOf h recv)}:{fakeAddr o}>"
    -- CRuby prints the *immediate's own VALUE* (`#<Integer:0x…b>` for 5, i.e.
    -- `2n+1`), and reproducing that encoding to keep the observation's
    -- occurrence-order normalization honest is not worth it for a program that
    -- has redefined `Integer#to_s` to return a non-String.
    | _ => .unsupported "__any_to_s of an immediate (CRuby prints its VALUE address)"
  | "Object#instance_variables_to_inspect" => .ok .nil m
  | "Object#respond_to_missing?" =>
    -- The **default** one, which answers `false` for every name [V]. It exists so
    -- that a user override can call `super`, which is the idiomatic way to write
    -- one and which failed with `super: no superclass method
    -- 'respond_to_missing?'`. A *builtin* rather than a prelude
    -- `def respond_to_missing?(name, priv = false) = false`, because
    -- `__user_defines?` cannot tell a prelude definition from a program's and the
    -- two rules that consult this name — `__check_convert` here and
    -- `respond_to?`'s gate in `Interp/Reflect.lean` — both mean "did the *program*
    -- write one".
    match args with
    | [_] | [_, _] => .ok (.bool false) m
    | _ => .err Boot.argumentErrorId
        s!"wrong number of arguments (given {args.length}, expected 1..2)" m
  | "Object#__match_to_caller" =>
    -- Declares the running activation a stand-in for a CRuby **C function** as far
    -- as `$~` goes: every later read or write in this body resolves to the
    -- caller's frame slot. `String#sub`/`#gsub`/`#index` and
    -- `Regexp.last_match` are prelude Ruby where CRuby has C, and a C
    -- function sets its caller's backref — so without this the caller of `gsub`
    -- would see no match where CRuby shows it the last one.
    --
    -- A marker *call* rather than a Lean-side list of transparent bids, because a
    -- reader of `gsub` has to be able to see it: this is the one property of the
    -- method not derivable from its body. It must be the body's first statement.
    .ok .nil (m.setCurrentFrame { m.currentFrame with matchXparent := true })
  | "Object#__user_defines?" =>
    -- Heap introspection the object language cannot perform: does this object's
    -- ancestor chain carry a **non-builtin** definition of `name`? Prelude Ruby
    -- needs it to reproduce CRuby's `rb_check_funcall` rule, which consults a
    -- *custom* `respond_to?` if the class has one and otherwise falls back to
    -- "the method is defined, or `method_missing` can serve it".
    --
    -- `classOf`, not `realClassOf`: the chain that matters is the one *dispatch*
    -- would walk, which starts at the **eigenclass**. `bootstraptest/test_yjit_167`
    -- is exactly this — `def obj.to_ary` on a single object, which `a, b, c = obj`
    -- must find — and `realClassOf` skipped it.
    let defines : String → Bool := fun n => reprOverridden h [n] (classOf h recv)
    binArg m args fun a =>
      match a with
      | .sym n => .ok (.bool (defines n)) m
      | .ref o => match (h.get o).payload with
        | .str n => .ok (.bool (defines n)) m
        | _ => .unsupported "__user_defines? of a non-name"
      | _ => .unsupported "__user_defines? of a non-name"
  | "Object#__default_inspect?" =>
    -- Does `inspect` on this receiver resolve to the **default** one? The
    -- sorbet-runtime shim needs it and cannot ask in Ruby: the gem's test is
    -- `obj.method(:inspect).owner == Kernel`, and there is no `Method#owner`
    -- here. `__user_defines?` is the wrong question — it answers "is there a
    -- *non-builtin* definition", so an `Array` (whose `inspect` is a builtin of
    -- its own, not Kernel's) would come back as default and the gem says
    -- otherwise. This asks the owner directly.
    match lookup h recv "inspect" with
    | some (owner, _) => .ok (.bool (owner == Boot.objectId)) m
    | none => .ok (.bool true) m
  | "Object#__key_hash_record" =>
    -- `rubyHashKey`'s condition: the key's `hash` answers one Integer for as
    -- long as the program runs. The first answer is recorded against the key's
    -- identity, and a different later one declines, as does a non-Integer
    -- (CRuby converts it with `to_int`, which the twins do not model).
    match args with
    | [.ref o, .int n] =>
      match m.keyHashes.find? (·.1 == o) with
      | some (_, n0) =>
        if n0 == n then .ok .nil m
        else .unsupported "a Hash key whose hash answered two different Integers"
      | none => .ok .nil { m with keyHashes := (o, n) :: m.keyHashes }
    | [_, _] => .unsupported "a Hash key whose hash answered a non-Integer"
    | _ => .unsupported "__key_hash_record arity"
  | "Object#__ruby_hash_key?" => .ok (.bool (rubyHashKey h recv)) m
  | "Object#__called_from_library?" =>
    -- Is the method that called the running prelude method itself library
    -- code? The running method is the head of the stack; a builtin pushes no
    -- frame.
    match m.stack with
    | _ :: fid :: _ => .ok (.bool (m.frames.getD fid default).libraryOrigin) m
    | _ => .ok (.bool false) m
  | "Object#__program_defines?" =>
    -- As `__user_defines?`, but counting only the **program's** definitions
    -- (`programOverridden`). `Marshal` uses the prelude's own reflection
    -- methods and must decline exactly when the program has replaced one of
    -- them, which CRuby's marshal.c would not have called.
    binArg m args fun a =>
      match a with
      | .sym n => .ok (.bool (programOverridden h [n] (classOf h recv))) m
      | _ => .unsupported "__program_defines? of a non-Symbol"
  | "Object#__marshal_kind" =>
    -- The value is the argument, not the receiver, so a `BasicObject` instance
    -- (which has no `Object` methods to call) is still classified.
    binArg m args fun a =>
      .ok (match marshalKind h a with | some k => .sym k | none => .nil) m
  | "Object#__marshal_plain_class?" =>
    -- `Marshal.load` asks before allocating: an `o` record names a class, and
    -- only a plain program-defined class is rebuilt without its own allocator.
    binArg m args fun a =>
      match a with
      | .ref k => .ok (.bool (marshalPlainClass h h.objs.size k)) m
      | _ => .ok (.bool false) m
  | "Object#__coerce_failed" =>
    -- The two messages the coerce protocol's prelude twins raise. They are
    -- primitives for one reason: `coerceDesc`'s rule for naming an operand (a
    -- special constant shows its `inspect`, everything else its class) is already
    -- written once, and a second copy in Ruby is a second copy to drift — the
    -- messages themselves are the *only* thing these builtins produce.
    binArg m args fun b =>
      .err Boot.typeErrorId
        s!"{coerceDesc h b} can't be coerced into {className h (realClassOf h recv)}" m
  | "Object#__cmp_failed" =>
    -- `rb_cmperr`, which names the **original** operands, not the coerced pair.
    binArg m args fun b =>
      .err Boot.argumentErrorId
        s!"comparison of {className h (realClassOf h recv)} with {coerceDesc h b} failed" m
  | "Object#nil?" | "NilClass#nil?" =>
    .ok (.bool (match recv with | .nil => true | _ => false)) m
  | "Object#class" => .ok (.ref (realClassOf h recv)) m
  | "Object#itself" => .ok recv m
  | "Object#inspect" =>
    match inspectP m recv with
    | .ok s => okStr m s
    | .error e => .unsupported e
  | "Object#frozen?" | "Hash#frozen?" =>
    match recv with
    | .ref o => .ok (.bool (h.get o).frozen) m
    | _ => .ok (.bool true) m
  | "Module#method_added" | "Module#method_removed" | "Module#method_undefined"
  | "BasicObject#singleton_method_added" | "BasicObject#singleton_method_removed"
  | "BasicObject#singleton_method_undefined" =>
    if args.length == 1 then .ok .nil m else
      .err Boot.argumentErrorId s!"wrong number of arguments (given {args.length}, expected 1)" m
  | "Object#freeze" | "Module#freeze" | "String#freeze" | "Array#freeze" | "Hash#freeze" =>
    match recv with
    | .ref o =>
      let h := match (h.get o).eigen with
        | some e => h.set e { h.get e with frozen := true }
        | none => h
      .ok recv { m with heap := h.set o { h.get o with frozen := true } }
    | _ => .ok recv m
  | "Object#is_a?" | "Object#kind_of?" =>
    match args with
    | [.ref k] =>
      if (h.classPayload? k).isSome then .ok (.bool (isA h recv k)) m
      else .err Boot.typeErrorId "class or module required" m
    | [_] => .err Boot.typeErrorId "class or module required" m
    | _ => .unsupported "is_a?/arity"
  | "Object#instance_of?" =>
    match args with
    | [.ref k] =>
      if (h.classPayload? k).isSome then .ok (.bool (realClassOf h recv == k)) m
      else .err Boot.typeErrorId "class or module required" m
    | [_] => .err Boot.typeErrorId "class or module required" m
    | _ => .unsupported "instance_of?/arity"
  | "Object#block_given?" =>
    -- true iff the enclosing method activation received a block (the block
    -- is propagated onto block frames, so the current frame's blk answers) [V]
    .ok (.bool m.currentFrame.blk.isSome) m
  | "Object#__unsupported__" =>
    -- The prelude's fragment gate: RubyCore-level core-library code cannot
    -- return `.unsupported` on its own, so it calls this to declare a form it
    -- does not model (`Enumerator`, a `<=>`-less comparison, …). Keeps the
    -- "declare, never guess" discipline available to prelude authors.
    match args with
    | [a] => match strPayload? h a with
      | some s => .unsupported s
      | none => .unsupported "prelude gate (non-String reason)"
    | _ => .unsupported "prelude gate"
  | "Object#require" | "Object#require_relative" =>
    .unsupported "require needs interpreter feature loading"
  -- Registered on Range (not inherited from Object) so the L6 shadow check sees
  -- the right owner; `Repr` already renders `.range` payloads [V].
  | "Range#inspect" =>
    match inspectP m recv with
    | .ok s => okStr m s
    | .error e => .unsupported e
  | "Range#to_s" =>
    match toSP m recv with
    | .ok s => okStr m s
    | .error e => .unsupported e
  | "Range#first" | "Range#begin" =>
    match recv with
    | .ref o => match (h.get o).payload with
      | .range lo _ _ => .ok lo m
      | _ => .unsupported "Range#first"
    | _ => .unsupported "Range#first"
  | "Range#last" | "Range#end" =>
    match recv with
    | .ref o => match (h.get o).payload with
      | .range _ hi _ => .ok hi m
      | _ => .unsupported "Range#last"
    | _ => .unsupported "Range#last"
  | "Range#exclude_end?" =>
    match recv with
    | .ref o => match (h.get o).payload with
      | .range _ _ e => .ok (.bool e) m
      | _ => .unsupported "Range#exclude_end?"
    | _ => .unsupported "Range#exclude_end?"
  | "Random#rand" =>
    match recv with
    | .ref o =>
      match (h.get o).payload with
      | .rng st =>
        match args with
        | [] =>   -- Random#rand → Float in [0,1); mutate the object's MT state
          let (r, st') := MT.nextReal st
          .ok (.flt r) { m with heap := h.set o { h.get o with payload := .rng st' } }
        | _ => .unsupported "Random#rand(n) (bounded draw not modeled)"
      | _ => .unsupported "rand on non-Random receiver"
    | _ => .unsupported "Random#rand"
  | "Object#rand" =>
    -- Deterministic placeholder for CRuby's *unseeded* Kernel#rand. Its value is
    -- observationally irrelevant to any program CRuby runs deterministically: an
    -- output that depends on unseeded `rand` is nondeterministic under CRuby's
    -- double-run and excluded as `control_invalid`, so a fixed value here can
    -- never cause a recorded disagreement — while output-*independent* uses run
    -- (q_learning's `rand < exploration` with exploration 0 always takes the
    -- exploit branch since 0.0 < 0.0 is false, matching CRuby's rand ∈ [0,1)).
    -- Seeded RNG (`srand`, `Random.new(seed)`) stays UNMODELED (gates), so a
    -- deterministic seeded program cannot silently diverge here. See notes L43.
    match args with
    | [] => .ok (.flt 0.0) m                           -- rand → Float in [0,1)
    | [.int n] =>
      if n > 0 then .ok (.int 0) m                     -- rand(n) → Integer in [0,n)
      else .unsupported "rand(n <= 0)"                  -- rand(0) is Float [0,1): rare, gate
    | _ => .unsupported "rand (float/range arg)"
  /- ─── Kernel I/O ─── -/
  | "Object#puts" => putsImpl m args
  | "Object#print" =>
    args.foldlM (fun m a => do
      match toSP m a with
      | .ok s => pure (m.emit s)
      | .error e => none) m
    |> fun
      | some m => .ok .nil m
      | none => .unsupported "print: impure to_s"
  | "Object#p" =>
    let rec go (m : Machine) : List Value → Option Machine
      | [] => some m
      | a :: rest =>
        match inspectP m a with
        | .ok s => go (m.emit (s ++ "\n")) rest
        | .error _ => none
    match go m args with
    | none => .unsupported "p: impure inspect"
    | some m =>
      match args with
      | [] => .ok .nil m
      | [a] => .ok a m
      | _ => let (v, m) := allocArr m args.toArray; .ok v m
  | "Object#String" =>
    match args with
    | [a] =>
      match toSP m a with
      | .ok s => okStr m s
      | .error e => .unsupported e
    | _ => .unsupported "String()/arity"
  | "Object#raise" => raiseImpl m args
  /- ─── nil / booleans ─── -/
  | "NilClass#to_s" => okStr m ""
  | "NilClass#inspect" => okStr m "nil"
  | "NilClass#to_a" => let (v, m) := allocArr m #[]; .ok v m
  | "NilClass#&" | "FalseClass#&" => .ok (.bool false) m
  | "NilClass#|" | "FalseClass#|" =>
    match args with
    | [b] => .ok (.bool b.truthy) m
    | _ => .unsupported "|/arity"
  | "TrueClass#&" =>
    match args with
    | [b] => .ok (.bool b.truthy) m
    | _ => .unsupported "&/arity"
  | "TrueClass#|" => .ok (.bool true) m
  | "TrueClass#to_s" | "TrueClass#inspect" => okStr m "true"
  | "FalseClass#to_s" | "FalseClass#inspect" => okStr m "false"
  | _ => runNumerics bid recv args m

end Builtins

end RubyCore
