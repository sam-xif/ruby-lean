import RubyCore.Builtins.Modules
import RubyCore.Numeric.FloatMod

/-!
Array and Hash rules.

Each rule file matches its own builtin ids and hands anything it does not
recognise to the next file in the chain.
-/

namespace RubyCore

namespace Builtins

/-- One step of CRuby's Kahan-Babuska balancing compensated summation, with the
    running sum `f` and compensation `c` (`rb_ary_sum`, array.c:8258;
    `sum_iter_Kahan_Babuska`, enum.c:4654). The non-finite branches are CRuby's:
    a NaN operand becomes the sum once, an infinite operand replaces the sum
    unless it cancels an opposite infinity into NaN, and a finite term never
    disturbs an infinite sum. The caller adds `c` to `f` once at the end. -/
def kahanStep (f c x : Float) : Float × Float :=
  if f.isNaN then (f, c)
  else if x.isNaN then (x, c)
  else if x.isInf then
    if f.isInf && ((x.toBits >>> 63) != (f.toBits >>> 63)) then (nanFloat, c)
    else (x, c)
  else if f.isInf then (f, c)
  else
    let t := f + x
    let c' := if f.abs ≥ x.abs then c + ((f - t) + x) else c + ((x - t) + f)
    (t, c')

/-- The compensated tail of `sum`: convert the remaining Integers to Float and
    reject anything else, as `rb_ary_sum`'s float loop does. -/
def kahanSumRest (f c : Float) : List Value → Option (Float × Float)
  | [] => some (f, c)
  | x :: rest =>
    match num? x with
    | some (.i n) =>
      let fc := kahanStep f c (Float.ofInt n)
      kahanSumRest fc.1 fc.2 rest
    | some (.f v) =>
      let fc := kahanStep f c v
      kahanSumRest fc.1 fc.2 rest
    | none => none

/-- `Array#sum` with no initial value: exact integer addition until a Float
    appears, then CRuby's compensated summation (`rb_ary_sum`, array.c:8234).
    Adding each element in turn instead answers `0.6000000000000001` for
    `[0.1, 0.2, 0.3].sum`, where CRuby answers `0.6`. -/
def sumArrayValues (acc : Int) : List Value → Option Num
  | [] => some (.i acc)
  | x :: rest =>
    match num? x with
    | some (.i n) => sumArrayValues (acc + n) rest
    | some (.f _) =>
      match kahanSumRest (Float.ofInt acc) 0.0 (x :: rest) with
      | some (f, c) => some (.f (f + c))
      | none => none
    | none => none

/-- Array and Hash rules. -/
def runCollections (bid : String) (recv : Value) (args : List Value) (m : Machine) : BRes :=
  let h := m.heap
  match bid with
  /- ─── Array ─── -/
  | "Array#==" | "Array#eql?" => keyGate h bid recv args fun _ =>
    binArg m args fun b =>
      match arrPayload? h recv, arrPayload? h b with
      | some _, some _ =>
        .ok (.bool (if bid == "Array#eql?" then valueEql h recv b else valueEq h recv b)) m
      | _, _ => .ok (.bool false) m
  | "Array#!=" =>
    binArg m args fun b => .ok (.bool (!(valueEq h recv b))) m
  | "Array#[]" =>
    match arrPayload? h recv, args with
    | some xs, [.int i] =>
      let idx := if i < 0 then i + xs.size else i
      if idx < 0 || idx ≥ xs.size then .ok .nil m
      else .ok xs[idx.toNat]! m
    | some xs, [.ref ro] =>
      match (h.get ro).payload with
      | .range lo hi excl =>
        -- Array slice by Range: normalize endpoints (nil begin → 0, nil end → to
        -- last; negative → +size), then take start..(excl ? end-1 : end).
        let n : Int := xs.size
        let startI? : Option Int := match lo with
          | .nil => some 0
          | .int i => some (if i < 0 then i + n else i)
          | _ => none
        match startI? with
        | none => .unsupported "Array#[] range non-int begin"
        | some s =>
          if s < 0 || s > n then .ok .nil m
          else
            let lastI? : Option Int := match hi with
              | .nil => some (n - 1)
              | .int i => let e := if i < 0 then i + n else i; some (if excl then e - 1 else e)
              | _ => none
            match lastI? with
            | none => .unsupported "Array#[] range non-int end"
            | some lastRaw =>
              let lastI := min lastRaw (n - 1)
              if lastI < s then let (v, m) := allocArr m #[]; .ok v m
              else
                let sub := ((xs.toList.drop s.toNat).take (lastI.toNat - s.toNat + 1)).toArray
                let (v, m) := allocArr m sub; .ok v m
      | _ =>
        -- not a Range: `rb_ary_aref1` falls through to `NUM2LONG`
        withIndex m (.ref ro) "Array#[] non-int index" fun i =>
          let idx := if i < 0 then i + xs.size else i
          if idx < 0 || idx ≥ xs.size then .ok .nil m else .ok xs[idx.toNat]! m
    | some xs, [a] =>
      withIndex m a "Array#[] non-int index" fun i =>
        let idx := if i < 0 then i + xs.size else i
        if idx < 0 || idx ≥ xs.size then .ok .nil m else .ok xs[idx.toNat]! m
    | some xs, [a, b] =>
      withIndex m a "Array#[] non-int index" fun start =>
        withIndex m b "Array#[] non-int length" fun len =>
          match sliceRange xs.size start len with
          | none => .ok .nil m
          | some (off, count) =>
            let (v, m) := allocArr m ((xs.toList.drop off).take count).toArray
            .ok v m
    | some _, _ => .unsupported "Array#[] index form"
    | _, _ => .unsupported "[]"
  | "Array#[]=" =>
    match recv, arrPayload? h recv, args with
    | .ref o, some xs, [idx, v] =>
      match idx with
      | .ref ro =>
        match (h.get ro).payload with
        | .range lo hi excl =>
          if (h.get o).frozen then frozenErr m recv "Array"
          else aryAsetRange m o xs lo hi excl (.ref ro) v
        | _ => arrayAsetInt m o xs idx v
      | _ => arrayAsetInt m o xs idx v
    | _, some _, _ => .unsupported "Array#[]= non-int index"
    | _, _, _ => .unsupported "[]="
  | "Array#<<" | "Array#push" =>
    match recv, arrPayload? h recv with
    | .ref o, some xs =>
      if (h.get o).frozen then frozenErr m recv "Array"
      else
        match bid, args with
        | "Array#<<", [v] =>
          .ok recv { m with heap := h.set o { h.get o with payload := .arr (xs.push v) } }
        | "Array#push", _ =>
          .ok recv { m with heap := h.set o { h.get o with payload := .arr (xs ++ args.toArray) } }
        | _, _ => .unsupported "<</arity"
    | _, _ => .unsupported "<<"
  | "Array#pop" =>
    match recv, arrPayload? h recv, args with
    | .ref o, some xs, [] =>
      if (h.get o).frozen then frozenErr m recv "Array"
      else if xs.isEmpty then .ok .nil m
      else .ok xs.back! { m with heap := h.set o { h.get o with payload := .arr xs.pop } }
    | _, _, _ => .unsupported "pop with arg"
  | "Array#shift" =>
    match recv, arrPayload? h recv, args with
    | .ref o, some xs, [] =>
      if (h.get o).frozen then frozenErr m recv "Array"
      else if xs.isEmpty then .ok .nil m
      else .ok xs[0]! { m with heap := h.set o { h.get o with payload := .arr (xs.extract 1 xs.size) } }
    | _, _, _ => .unsupported "shift with arg"
  | "Array#unshift" =>
    match recv, arrPayload? h recv with
    | .ref o, some xs =>
      if (h.get o).frozen then frozenErr m recv "Array"
      else .ok recv { m with heap := h.set o { h.get o with payload := .arr (args.toArray ++ xs) } }
    | _, _ => .unsupported "unshift"
  | "Array#length" | "Array#size" =>
    match arrPayload? h recv with
    | some xs => .ok (.int xs.size) m
    | none => .unsupported "length"
  | "Array#first" =>
    match arrPayload? h recv, args with
    | some xs, [] => .ok (xs[0]?.getD .nil) m
    | _, _ => .unsupported "first(n)"
  | "Array#last" =>
    match arrPayload? h recv, args with
    | some xs, [] => .ok (xs.back?.getD .nil) m
    | _, _ => .unsupported "last(n)"
  | "Array#empty?" =>
    match arrPayload? h recv with
    | some xs => .ok (.bool xs.isEmpty) m
    | none => .unsupported "empty?"
  | "Array#include?" =>
    binArg m args fun b =>
      match arrPayload? h recv with
      | some xs =>
        if hasUserEq h b || xs.any (hasUserEq h) then
          .unsupported "Array#include? with a user-defined =="
        else .ok (.bool (xs.any (valueEq h · b))) m
      | none => .unsupported "include?"
  | "Array#index" =>
    binArg m args fun b =>
      match arrPayload? h recv with
      | some xs =>
        if hasUserEq h b || xs.any (hasUserEq h) then
          .unsupported "Array#index with a user-defined =="
        else match xs.toList.findIdx? (valueEq h · b) with
        | some i => .ok (.int i) m
        | none => .ok .nil m
      | none => .unsupported "index"
  | "Array#+" =>
    binArg m args fun b =>
      match arrPayload? h recv, arrPayload? h b with
      | some xs, some ys => let (v, m) := allocArr m (xs ++ ys); .ok v m
      | some _, none => .err Boot.typeErrorId
          s!"no implicit conversion of {coerceName h b} into Array" m
      | _, _ => .unsupported "+"
  | "Array#-" => keyGate h bid recv args fun _ =>
    binArg m args fun b =>
      match arrPayload? h recv, arrPayload? h b with
      | some xs, some ys =>
        let (v, m) := allocArr m (xs.filter (fun x => !(ys.any (valueEql h x ·))))
        .ok v m
      | _, _ => .unsupported "-"
  -- Set intersection/union. Both **deduplicate** and keep the receiver's order
  -- [V]: `[1,2,2,3] & [2,3,4]` is `[2,3]`, `[1,2,2,3] | [3,4,4]` is `[1,2,3,4]`.
  -- Element identity is `eql?` (`valueEql`), matching `Array#-` above.
  | "Array#&" => keyGate h bid recv args fun _ =>
    binArg m args fun b =>
      match arrPayload? h recv, arrPayload? h b with
      | some xs, some ys =>
        let keep := xs.foldl (fun acc x =>
          if ys.any (valueEql h x ·) && !(acc.any (valueEql h x ·)) then acc.push x else acc) #[]
        let (v, m) := allocArr m keep
        .ok v m
      | _, _ => .unsupported "&"
  | "Array#|" => keyGate h bid recv args fun _ =>
    binArg m args fun b =>
      match arrPayload? h recv, arrPayload? h b with
      | some xs, some ys =>
        let dedup := fun (acc : Array Value) (x : Value) =>
          if acc.any (valueEql h x ·) then acc else acc.push x
        let (v, m) := allocArr m (ys.foldl dedup (xs.foldl dedup #[]))
        .ok v m
      | _, _ => .unsupported "|"
  | "Array#*" =>
    binArg m args fun b =>
      match arrPayload? h recv, b with
      | some xs, .int n =>
        if n < 0 then .err Boot.argumentErrorId "negative argument" m
        else
          let (v, m) := allocArr m ((List.replicate n.toNat xs).foldl (· ++ ·) #[])
          .ok v m
      | some _, _ => .unsupported "Array#* join form"
      | _, _ => .unsupported "*"
  | "Array#concat" =>
    match recv, arrPayload? h recv, args with
    | .ref o, some xs, [b] =>
      match arrPayload? h b with
      | some ys =>
        if (h.get o).frozen then frozenErr m recv "Array"
        else .ok recv { m with heap := h.set o { h.get o with payload := .arr (xs ++ ys) } }
      | none => .err Boot.typeErrorId
          s!"no implicit conversion of {coerceName h b} into Array" m
    | _, _, _ => .unsupported "concat"
  | "Array#inspect" | "Array#to_s" =>
    match inspectP m recv with
    | .ok s => okStr m s
    | .error e => .unsupported e
  | "Array#to_a" => .ok recv m
  | "Array#reverse" =>
    match arrPayload? h recv with
    | some xs => let (v, m) := allocArr m xs.reverse; .ok v m
    | none => .unsupported "reverse"
  | "Array#join" => joinImpl m recv args
  | "Array#flatten" =>
    match arrPayload? h recv, args with
    | some _, [] =>
      match flattenAll m recv 100 with
      | some vs => let (v, m) := allocArr m vs.toArray; .ok v m
      | none => .unsupported "flatten depth"
    | _, _ => .unsupported "flatten(n)"
  | "Array#compact" =>
    match arrPayload? h recv with
    | some xs =>
      let (v, m) := allocArr m (xs.filter (fun x => match x with | .nil => false | _ => true))
      .ok v m
    | none => .unsupported "compact"
  | "Array#uniq" => keyGate h bid recv args fun _ =>
    match arrPayload? h recv, args with
    | some xs, [] =>
      let ys := xs.foldl (init := #[]) fun acc x =>
        if acc.any (valueEql h x ·) then acc else acc.push x
      let (v, m) := allocArr m ys
      .ok v m
    | _, _ => .unsupported "uniq"
  | "Array#frozen?" =>
    match recv with
    | .ref o => .ok (.bool (h.get o).frozen) m
    | _ => .unsupported "frozen?"
  | "Array#sort" => sortImpl m recv
  | "Array#min" | "Array#max" =>
    match arrPayload? h recv, args with
    | some xs, [] =>
      if xs.isEmpty then .ok .nil m
      else
        match sortKey? h xs with
        | some keyed =>
          let sorted := keyed.toList.mergeSort (fun a b => leKey a.1 b.1)
          .ok (if bid == "Array#min" then sorted.head!.2 else sorted.getLast!.2) m
        | none => .unsupported "min/max needs <=> dispatch"
    | _, _ => .unsupported "min/max with arg"
  | "Array#sum" =>
    match arrPayload? h recv, args with
    | some xs, [] =>
      match sumArrayValues 0 xs.toList with
      | some n => .ok n.value m
      | none => .unsupported "sum of non-numerics"
    | _, _ => .unsupported "sum with arg"
  /- ─── Hash ─── -/
  | "Hash#to_a" =>
    match hshPayload? h recv with
    | some pairs =>
      let (values, m) := pairs.foldl (fun (acc, m) (k, v) =>
        let (pair, m) := allocArr m #[k, v]
        (acc.push pair, m)) (#[], m)
      let (value, m) := allocArr m values
      .ok value m
    | none => .unsupported "Hash#to_a without a Hash payload"
  | "Hash#==" => keyGate h bid recv args fun _ =>
    binArg m args fun b =>
      match recv, b with
      | .ref _, .ref _ => .ok (.bool (valueEq h recv b)) m
      | _, _ => .ok (.bool false) m
  | "Hash#[]" | "Hash#__aref_hashed" => keyGate h bid recv args fun _ =>
    binArg m args fun b =>
      match recv with
      | .ref o =>
        match (h.get o).payload with
        | .hsh xs =>
          match xs.find? (fun (k, _) => valueEql h k b) with
          | some (_, v) => .ok v m
          | none =>
            -- Miss: consult the hash's default. A static `val` is returned as-is;
            -- a `prc` default_proc must call a closure (push a frame), which a pure
            -- builtin cannot do — it is intercepted in `invoke`, so reaching
            -- it here means the interception missed → gate rather than answer wrong.
            match (h.get o).hashDflt with
            | some (.val d) => .ok d m
            | some (.prc _) => .unsupported "Hash#[] default_proc"
            | none => .ok .nil m
        | _ => .unsupported "[]"
      | _ => .unsupported "[]"
  | "Hash#[]=" | "Hash#__aset_hashed" => keyGate h bid recv args fun _ =>
    match recv, args with
    | .ref o, [k, v] =>
      match (h.get o).payload with
      | .hsh xs =>
        if (h.get o).frozen then frozenErr m recv "Hash"
        else if m.hashIterationActive o && !xs.any (fun (k', _) => valueEql h k' k) then
          .err Boot.runtimeErrorId "can't add a new key into hash during iteration" m
        else
          let xs := match xs.toList.findIdx? (fun (k', _) => valueEql h k' k) with
            | some i => xs.set! i (xs[i]!.1, v)
            | none => xs.push (k, v)
          .ok v { m with heap := h.set o { h.get o with payload := .hsh xs } }
      | _ => .unsupported "[]="
    -- Arity is checked before the receiver's payload (CRuby's `[]=` is a C
    -- function of arity 2, so the check precedes any element handling). Dispatch
    -- has already resolved `Hash#[]=`, so the receiver is a Hash: a wrong arity
    -- is an `ArgumentError`, not an unmodeled case. This matters beyond fidelity
    -- — ArgumentError is in `typeErrorFamily`, so gating here made a *reachable
    -- type-stuck outcome* invisible to the checker (the DRuby-reproduction plan
    -- §4; the hashslice call site `h['a','b'] = 3, 4` is exactly this shape).
    | _, _ => .err Boot.argumentErrorId
        s!"wrong number of arguments (given {args.length}, expected 2)" m
  | "Hash#length" | "Hash#size" =>
    match hshPayload? h recv with
    | some xs => .ok (.int xs.size) m
    | none => .unsupported "size"
  | "Hash#empty?" =>
    match hshPayload? h recv with
    | some xs => .ok (.bool xs.isEmpty) m
    | none => .unsupported "empty?"
  | "Hash#key?" | "Hash#has_key?" | "Hash#include?" | "Hash#member?" | "Hash#__key_p_hashed" => keyGate h bid recv args fun _ =>
    binArg m args fun b =>
      match hshPayload? h recv with
      | some xs => .ok (.bool (xs.any (fun (k, _) => valueEql h k b))) m
      | none => .unsupported "key?"
  | "Hash#keys" =>
    match hshPayload? h recv with
    | some xs => let (v, m) := allocArr m (xs.map (·.1)); .ok v m
    | none => .unsupported "keys"
  | "Hash#values" =>
    match hshPayload? h recv with
    | some xs => let (v, m) := allocArr m (xs.map (·.2)); .ok v m
    | none => .unsupported "values"
  | "Hash#delete" | "Hash#__delete_hashed" => keyGate h bid recv args fun _ =>
    match recv, args with
    | .ref o, [k] =>
      match (h.get o).payload with
      | .hsh xs =>
        if (h.get o).frozen then frozenErr m recv "Hash"
        else
          match xs.find? (fun (k', _) => valueEql h k' k) with
          | some (_, v) =>
            let xs := xs.filter (fun (k', _) => !(valueEql h k' k))
            .ok v { m with heap := h.set o { h.get o with payload := .hsh xs } }
          | none => .ok .nil m
      | _ => .unsupported "delete"
    | _, _ => .unsupported "delete/arity"
  | "Hash#fetch" | "Hash#__fetch_hashed" => keyGate h bid recv args fun _ =>
    match hshPayload? h recv, args with
    | some xs, [k] =>
      match xs.find? (fun (k', _) => valueEql h k' k) with
      | some (_, v) => .ok v m
      | none =>
        match inspectP m k with
        | .ok ki => .err Boot.keyErrorId s!"key not found: {ki}" m
        | .error e => .unsupported e
    | some xs, [k, dflt] =>
      match xs.find? (fun (k', _) => valueEql h k' k) with
      | some (_, v) => .ok v m
      | none => .ok dflt m
    | _, _ => .unsupported "fetch"
  | "Hash#inspect" | "Hash#to_s" =>
    match inspectP m recv with
    | .ok s => okStr m s
    | .error e => .unsupported e
  | "Hash#merge" => keyGate h bid recv args fun _ =>
    -- Non-mutating merge: start from self's entries, fold each Hash arg in with
    -- later keys overriding — an existing key keeps its position but takes the
    -- new value, a new key is appended (CRuby's order semantics, mirroring the
    -- `Hash#[]=` update-or-append above). The conflict-resolution *block* form is
    -- not modeled (a pure builtin sees no block; cf. `Hash#fetch`), and a non-Hash
    -- argument gates rather than risk a wrong `TypeError` message.
    match hshPayload? h recv with
    | none => .unsupported "merge"
    | some base =>
      if args.all (fun a => (hshPayload? h a).isSome) then
        let acc := args.foldl (init := base) fun cur a =>
          match hshPayload? h a with
          | none => cur                       -- unreachable given the `all` guard
          | some other =>
            other.foldl (init := cur) fun cur (k, v) =>
              match cur.toList.findIdx? (fun (k', _) => valueEql h k' k) with
              | some i => cur.set! i (k, v)
              | none => cur.push (k, v)
        let (v, m) := allocHsh m acc; .ok v m
      else .unsupported "merge: non-Hash arg"
  | _ => runModules bid recv args m

end Builtins

end RubyCore
