import RubyCore.Builtins.Collections

/-!
String, Symbol and Proc rules.

Each rule file matches its own builtin ids and hands anything it does not
recognise to the next file in the chain.
-/

namespace RubyCore

namespace Builtins

/-- CRuby's `rb_isspace` set, which is what `strtol`/`strtod` skip: the six
    ASCII whitespace characters. Unicode whitespace is not in it [V]. -/
def rbIsSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0b' || c == '\x0c' || c == '\r'

/-- The set `String#strip` removes from both ends: `rbIsSpace` plus NUL, which
    is CRuby's `" \t\n\v\f\r\0"` and nothing else — Unicode whitespace and
    every byte above `\x7f` are kept [V]. -/
def stripChar (c : Char) : Bool :=
  rbIsSpace c || c == '\x00'

/-- `String#strip`: drop `stripChar` at both ends and leave the middle alone
    (`"a\0b".strip` is `"a\0b"`) [V]. -/
def stripEnds (s : String) : String :=
  let cs := s.toList.dropWhile stripChar
  String.ofList (cs.reverse.dropWhile stripChar).reverse

/-- CRuby's ASCII `smart_chomp` (`string.c:10025`): drop one trailing `\r\n`,
    `\n` or `\r`. A bare `\r` is a line ending to the default `chomp` and to
    `chomp("\n")`, which both select this path. -/
def smartChomp (s : String) : String :=
  if s.endsWith "\r\n" then (s.dropEnd 2).toString
  else if s.endsWith "\n" || s.endsWith "\r" then (s.dropEnd 1).toString
  else s

/-- The value of `c` as a digit, `100` when it is not one: `a`-`z` and `A`-`Z`
    are digits 10-35, and a radix is at most 36 (or `100` is above it), so the
    sentinel never passes a `< base` test. -/
def radixDigit (c : Char) : Nat :=
  let n := c.toNat
  if n ≥ 48 && n ≤ 57 then n - 48
  else if n ≥ 97 && n ≤ 122 then n - 87
  else if n ≥ 65 && n ≤ 90 then n - 55
  else 100

/-- Drop the radix prefix an **explicit** base accepts. A base accepts only its
    own prefix, so `"0b11".to_i(16)` reads `b11` as base-16 digits (`2833`) while
    `"0x11".to_i(16)` reads `11` [V]. -/
def stripRadixPrefix (base : Nat) : List Char → List Char
  | '0' :: x :: r =>
    match base, x with
    | 16, 'x' | 16, 'X' | 2, 'b' | 2, 'B' | 8, 'o' | 8, 'O' | 10, 'd' | 10, 'D' => r
    | _, _ => '0' :: x :: r
  | cs => cs

/-- Resolve base `0`, which means "read the prefix": `0x` hex, `0b` binary,
    `0o` octal, `0d` decimal, and a bare leading `0` octal (`"017".to_i(0)` is
    `15`). A single `"0"` is the digit zero. The bare `0` stays in the digit
    stream because it is a digit: it is value-neutral in base 8, and it is what
    lets a `_` follow it (`"0_17".to_i(0)` is `15`, not `0`) [V]. -/
def autoRadix : List Char → Nat × List Char
  | '0' :: x :: r =>
    match x with
    | 'x' | 'X' => (16, r)
    | 'b' | 'B' => (2, r)
    | 'o' | 'O' => (8, r)
    | 'd' | 'D' => (10, r)
    | _ => (8, '0' :: x :: r)
  | cs => (10, cs)

/-- `String#to_i`'s radix parse: skip whitespace, take an optional sign, resolve
    the radix and its prefix, then read digits, with `_` a separator only
    **between** two of them (`"f_".to_i(16)` is 15, `"_f".to_i(16)` is 0) [V].
    Reading stops at the first character that is not a digit in that radix and
    no digit at all is `0`, never an error: `"9".to_i(8)` is `0` [V]. -/
def parseIntPrefix (str : String) (radix : Nat) : Int :=
  let cs := str.toList.dropWhile rbIsSpace
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (base, cs) :=
    if radix == 0 then autoRadix cs else (radix, stripRadixPrefix radix cs)
  let rec grab : List Char → List Char → List Char
    | acc, d :: r =>
      if radixDigit d < base then grab (d :: acc) r
      else if d == '_' then
        match r with
        | e :: r' => if radixDigit e < base && !acc.isEmpty then grab (e :: acc) r' else acc.reverse
        | [] => acc.reverse
      else acc.reverse
    | acc, [] => acc.reverse
  let digits := grab [] cs
  let n : Int := digits.foldl (fun acc c => acc * (base : Int) + (radixDigit c : Int)) 0
  if neg then -n else n

/-- The double nearest `m · 10^e`, ties to even: `strtod`'s answer, computed
    exactly. The quotient is formed over natural numbers, scaled so that the
    integer part is a 53-bit significand (or fewer bits at the subnormal
    floor), and rounded once — so no intermediate step rounds. A decimal
    magnitude above 10^310 is beyond the largest double and answers infinity;
    one below 10^-330 is below half the smallest subnormal and answers zero. -/
def decimalToFloat (m : Nat) (e : Int) : Float :=
  if m == 0 then 0.0 else
  let mag : Int := ((Nat.toDigits 10 m).length : Int) + e
  if mag > 310 then (1.0 / 0.0 : Float)
  else if mag < -330 then 0.0
  else
  let num : Nat := if e ≥ 0 then m * 10 ^ e.toNat else m
  let den : Nat := if e ≥ 0 then 1 else 10 ^ (-e).toNat
  -- Pick the binary exponent `k` so that `num / (den · 2^k)` is in [2^52, 2^53).
  let k0 : Int := (num.log2 : Int) - (den.log2 : Int) - 52
  let quot (k : Int) : Nat × Nat × Nat :=
    let n := if k ≥ 0 then num else num * 2 ^ (-k).toNat
    let d := if k ≥ 0 then den * 2 ^ k.toNat else den
    (n / d, n % d, d)
  let k := if (quot k0).1 ≥ 2 ^ 53 then k0 + 1
    else if (quot k0).1 < 2 ^ 52 then k0 - 1 else k0
  let k := if k < -1074 then -1074 else k
  let (q, r, d) := quot k
  let q := if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q
  let (q, k) := if q == 2 ^ 53 then (2 ^ 52, k + 1) else (q, k)
  if k + 52 > 1023 then (1.0 / 0.0 : Float)
  else Float.scaleB (Float.ofNat q) k

/-- `String#to_f`'s lenient prefix parse: whitespace, sign, digits with `_`
    separators, an optional fraction, an optional exponent; stop at the first
    character that does not fit, and answer `0.0` on no match at all [V]. The
    digits and the exponent are kept exact and rounded once, by
    `decimalToFloat`, as `strtod` does. -/
def parseFloatPrefix (str : String) : Float :=
  let cs := str.toList.dropWhile rbIsSpace
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  -- digits, allowing `_` strictly between digits
  let rec digits : List Char → List Char → List Char × List Char
    | acc, d :: r =>
      if d.isDigit then digits (d :: acc) r
      else if d == '_' && !acc.isEmpty then
        match r with
        | e :: r' => if e.isDigit then digits (e :: acc) r' else (acc.reverse, d :: r)
        | [] => (acc.reverse, d :: r)
      else (acc.reverse, d :: r)
    | acc, [] => (acc.reverse, [])
  let (intPart, rest) := digits [] cs
  let toNatOf : List Char → Nat := fun ds =>
    ds.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0
  let (fracPart, noFrac, rest) := match rest with
    | '.' :: r =>
      let (fs, r') := digits [] r
      if fs.isEmpty then ([], true, '.' :: r)
      else (fs, false, r')
    | r => ([], true, r)
  -- An **empty integer part is not a failure** when there is a fraction: `strtod`
  -- accepts a leading dot, so `".5".to_f` is 0.5 and `"-.5".to_f` is -0.5 [V].
  -- Bailing on `intPart.isEmpty` alone answered 0.0 for both, and made
  -- `Float(".5")` — which validates the grammar itself and then defers here —
  -- answer 0.0 too. Only "no digits anywhere" is the no-match case.
  if intPart.isEmpty && noFrac then 0.0 else
  let expo : Int := match rest with
    | e :: r =>
      if e == 'e' || e == 'E' then
        let (esign, r) := match r with
          | '-' :: r' => (true, r')
          | '+' :: r' => (false, r')
          | r' => (false, r')
        let (es, _) := digits [] r
        if es.isEmpty then 0 else (if esign then -(toNatOf es : Int) else (toNatOf es : Int))
      else 0
    | [] => 0
  let scaled := decimalToFloat (toNatOf (intPart ++ fracPart)) (expo - (fracPart.length : Int))
  if neg then -scaled else scaled

/-- String, Symbol and Proc rules. -/
def runStrings (bid : String) (recv : Value) (args : List Value) (m : Machine) : BRes :=
  let h := m.heap
  match bid with
  /- ─── String ─── -/
  | "String#+" =>
    binArg m args fun b =>
      match strPayload? h recv, strPayload? h b with
      | some s, some t =>
        match concatEnc h recv s b t with
        | .ok bin => okStrEnc m bin (s ++ t)
        | .error e => .unsupported e
      | some _, none => .err Boot.typeErrorId
          s!"no implicit conversion of {coerceName h b} into String" m
      | _, _ => .unsupported "String#+"
  | "String#*" =>
    binArg m args fun b =>
      match strPayload? h recv, b with
      | some s, .int n =>
        if n < 0 then .err Boot.argumentErrorId "negative argument" m
        else okStrFrom m recv (String.join (List.replicate n.toNat s))
      | _, _ => .unsupported "String#*"
  | "String#==" | "String#eql?" =>
    -- `valueEql`, not a bare payload compare: equality consults the encoding tag
    -- when a non-ASCII byte is in play, and both `==` and `eql?` do.
    binArg m args fun b =>
      match strPayload? h recv, strPayload? h b with
      | some _, some _ => .ok (.bool (valueEql h recv b)) m
      | _, _ => .ok (.bool false) m
  | "String#!=" =>
    binArg m args fun b => .ok (.bool (!(valueEq h recv b))) m
  | "String#<" | "String#>" | "String#<=" | "String#>=" =>
    binArg m args fun b =>
      match strPayload? h recv, strPayload? h b with
      | some s, some t =>
        let o := strCompare s t
        let r := match bid with
          | "String#<" => o == .lt
          | "String#>" => o == .gt
          | "String#<=" => o != .gt
          | _ => o != .lt
        .ok (.bool r) m
      | some _, none =>
        -- Comparable message follows the coerceDesc rule [V]: special
        -- constants by inspect ("with 1", "with :k"), else class name
        -- ("with Array")
        .err Boot.argumentErrorId
          s!"comparison of String with {coerceDesc h b} failed" m
      | _, _ => .unsupported "String comparison"
  | "String#<=>" =>
    binArg m args fun b =>
      match strPayload? h recv, strPayload? h b with
      | some s, some t => .ok (ordValue (strCompare s t)) m
      | _, _ => .ok .nil m
  | "String#length" | "String#size" =>
    match strPayload? h recv with
    | some s => .ok (.int s.length) m  -- character count (UTF-8-aware) [D]
    | none => .unsupported "length"
  | "String#to_s" | "String#to_str" => .ok recv m
  | "String#to_f" =>
    -- As lenient as `to_i`: leading whitespace, optional sign, digits with `_`
    -- separators, an optional fraction and an optional exponent, and stop at the
    -- first character that does not fit. No match at all is `0.0` [V].
    match strPayload? h recv with
    | none => .unsupported "String#to_f on a non-String"
    | some str => .ok (.flt (parseFloatPrefix str)) m
  | "String#__binary?" =>
    .ok (.bool (isBinaryStr h recv)) m
  | "String#__bytes" =>
    -- The UTF-8 bytes of the receiver — already one per character when it is
    -- binary, encoded when it is not.
    match strPayload? h recv with
    | none => .unsupported "String#bytes on a non-String"
    | some str =>
      let bs : List Nat :=
        if isBinaryStr h recv then str.toList.map (·.toNat)
        else str.toUTF8.toList.map (·.toNat)
      let (v, m) := allocArr m (bs.map (fun b => Value.int (Int.ofNat b))).toArray
      .ok v m
  | "String#b" =>
    -- String#b always creates a mutable base String, including binary receivers.
    -- Reinterpret UTF-8 as bytes; already-binary payloads only need copying.
    match strPayload? h recv with
    | none => .unsupported "String#b on a non-String"
    | some str =>
      if isBinaryStr h recv then okStrEnc m true str
      else
        let bytes := str.toUTF8.toList.map (fun b => Char.ofNat b.toNat)
        let (v, m) := allocStrEnc m (String.mk bytes) true
        .ok v m
  | "String#__as_utf8" =>
    -- Re-decode the byte characters as UTF-8. An **invalid** sequence cannot be
    -- represented — a Lean `String` holds Unicode scalars, not bytes — so it
    -- gates rather than producing a different string.
    match strPayload? h recv with
    | none => .unsupported "String#force_encoding on a non-String"
    | some str =>
      if !isBinaryStr h recv then .ok recv m
      else
        let bytes := ByteArray.mk (str.toList.map (fun c => UInt8.ofNat c.toNat)).toArray
        match String.fromUTF8? bytes with
        | some decoded => let (v, m) := allocStr m decoded; .ok v m
        | none =>
          .unsupported "force_encoding to UTF-8 of an invalid byte sequence"
  | "String#__force_binary" | "String#__force_utf8" =>
    -- `force_encoding` **mutates and returns the receiver** [V], so it cannot be
    -- `b`/`__as_utf8` (which copy). Retagging also
    -- rewrites the payload — going to binary splits each scalar into its UTF-8
    -- bytes and coming back reassembles them — so both fields move together, on
    -- the same object.
    match recv, strPayload? h recv with
    | .ref o, some str =>
      if (h.get o).frozen then
        frozenErr m recv "String"
      else
        let toBinary := bid == "String#__force_binary"
        if (h.get o).binary == toBinary then .ok recv m
        else if toBinary then
          let bytes := str.toUTF8.toList.map (fun b => Char.ofNat b.toNat)
          let o' := { h.get o with payload := Payload.str (String.mk bytes), binary := true }
          .ok recv { m with heap := h.set o o' }
        else
          let bytes := ByteArray.mk (str.toList.map (fun c => UInt8.ofNat c.toNat)).toArray
          match String.fromUTF8? bytes with
          | some decoded =>
            let o' := { h.get o with payload := Payload.str decoded, binary := false }
            .ok recv { m with heap := h.set o o' }
          | none =>
            .unsupported "force_encoding to UTF-8 of an invalid byte sequence"
    | _, _ => .unsupported "String#force_encoding on a non-String"
  | "String#ord" =>
    match strPayload? h recv with
    | some str =>
      match str.toList with
      | c :: _ => .ok (.int c.toNat) m
      | [] => .err Boot.argumentErrorId "empty string" m
    | none => .unsupported "String#ord on a non-String"
  | "String#chars" =>
    match strPayload? h recv with
    | some str =>
      let bin := isBinaryStr h recv
      let (vs, m) := str.toList.foldl (fun (acc, m) c =>
        let (v, m) := allocStrEnc m (String.singleton c) bin; (acc.push v, m)) (#[], m)
      let (v, m) := allocArr m vs
      .ok v m
    | none => .unsupported "String#chars on a non-String"
  | "String#to_i" =>
    -- CRuby's `to_i` is lenient by design: skip leading whitespace, take an
    -- optional sign, resolve the radix, then read digits (with `_` allowed
    -- *between* digits), and stop at the first character that does not fit. No
    -- digit at all is `0`, not an error — which is why `"nope".to_i` is `0` and
    -- not a `TypeError` [V]. The radix argument is `NUM2INT`'d by CRuby, which
    -- takes an Integer or truncates a Float; anything else is *converted* with
    -- `to_int`, a dispatch this arm refuses rather than guesses.
    match strPayload? h recv with
    | none => .unsupported "String#to_i on a non-String"
    | some str =>
      match args with
      | [] => .ok (.int (parseIntPrefix str 10)) m
      | [.int b] =>
        if b == 0 || (2 ≤ b && b ≤ 36) then .ok (.int (parseIntPrefix str b.toNat)) m
        else .err Boot.argumentErrorId s!"invalid radix {b}" m
      | [_] => .unsupported
          "String#to_i with a non-Integer radix (CRuby converts it with to_int)"
      | _ => .err Boot.argumentErrorId
          s!"wrong number of arguments (given {args.length}, expected 0..1)" m
  | "String#inspect" =>
    -- the *result* is UTF-8 whatever the receiver was [V] — escaping makes it
    -- pure ASCII — but the escaping itself is tag-sensitive
    match strPayload? h recv with
    | some s => okStr m (escapeStringEnc (isBinaryStr h recv) s)
    | none => .unsupported "inspect"
  | "String#<<" | "String#concat" =>
    binArg m args fun b =>
      match recv, strPayload? h recv, strPayload? h b with
      | .ref o, some s, some t =>
        if (h.get o).frozen then
          frozenErr m recv "String"
        else
          -- appending *widens* the receiver in place: `(+"x") << "café".b` is
          -- ASCII-8BIT afterwards [V], by the same compatibility rule as `+`
          match concatEnc h recv s b t with
          | .error e => .unsupported e
          | .ok bin =>
            let o' := { h.get o with payload := Payload.str (s ++ t), binary := bin }
            .ok recv { m with heap := h.set o o' }
      | _, some _, none => .unsupported "String#<< non-string (codepoint append)"
      | _, _, _ => .unsupported "<<"
  | "String#empty?" =>
    match strPayload? h recv with
    | some s => .ok (.bool s.isEmpty) m
    | none => .unsupported "empty?"
  | "String#include?" =>
    binArg m args fun b =>
      match strPayload? h recv, strPayload? h b with
      | some s, some t => .ok (.bool (t.isEmpty || (s.splitOn t).length > 1)) m
      | some _, none => .err Boot.typeErrorId
          s!"no implicit conversion of {coerceName h b} into String" m
      | _, _ => .unsupported "include?"
  | "String#reverse" =>
    match strPayload? h recv with
    | some s => okStrFrom m recv (String.ofList s.toList.reverse)
    | none => .unsupported "reverse"
  | "String#upcase" =>
    match strPayload? h recv with
    | some s => okStrFrom m recv s.toUpper
    | none => .unsupported "upcase"
  | "String#downcase" =>
    match strPayload? h recv with
    | some s => okStrFrom m recv s.toLower
    | none => .unsupported "downcase"
  | "String#strip" =>
    match strPayload? h recv with
    | some s =>
      if args.isEmpty then okStrFrom m recv (stripEnds s)
      else
        -- Ruby 4.0's `strip(*selectors)` takes a character-selector language
        -- (ranges, negation, escapes), which the model does not have, so the
        -- with-selector form is refused rather than answered with the default
        -- whitespace set [V]
        .unsupported "String#strip with character selectors"
    | none => .unsupported "strip"
  | "String#chomp" =>
    -- CRuby's `chompped_length` (`string.c:10054`): no argument and a
    -- one-character `"\n"` suffix both take `smart_chomp`; `""` strips every
    -- trailing `\n`/`\r\n` pair but never a bare `\r`; any other suffix is
    -- removed once. The old arm left the `\r` in `"a\r\n".chomp("\n")` and
    -- stripped bare `\r` under `chomp("")`, where CRuby keeps it [V].
    match strPayload? h recv, args with
    | some s, [] => okStrFrom m recv (smartChomp s)
    | some s, [a] =>
      match strPayload? h a with
      | none => .unsupported "chomp with a non-String argument"
      | some suf =>
        if suf == "\n" then okStrFrom m recv (smartChomp s)
        else if suf.isEmpty then
          let rec strip : Nat → String → String
            | 0, t => t
            | n + 1, t =>
              if t.endsWith "\n" then
                let t' := (t.dropEnd 1).toString
                let t'' := if t'.endsWith "\r" then (t'.dropEnd 1).toString else t'
                strip n t''
              else t
          okStrFrom m recv (strip (s.length + 1) s)
        else if s.endsWith suf then okStrFrom m recv (s.dropEnd suf.length).toString
        else okStrFrom m recv s
    | _, _ => .unsupported "chomp arity"
  | "String#start_with?" =>
    match strPayload? h recv with
    | some s =>
      match anyStrArg h (fun t => s.startsWith t) args with
      | some b => .ok (.bool b) m
      | none => .unsupported "start_with?"
    | none => .unsupported "start_with?"
  | "String#end_with?" =>
    match strPayload? h recv with
    | some s =>
      match anyStrArg h (fun t => s.endsWith t) args with
      | some b => .ok (.bool b) m
      | none => .unsupported "end_with?"
    | none => .unsupported "end_with?"
  | "String#frozen?" =>
    match recv with
    | .ref o => .ok (.bool (h.get o).frozen) m
    | _ => .unsupported "frozen?"
  | "String#+@" =>
    -- `+str`: an unfrozen String. CRuby 4.0.5 returns a *fresh* object even when
    -- the receiver is already unfrozen (`(+a).equal?(a)` is false [V], unlike what
    -- the 3.x docs describe), so always copy.
    match recv with
    | .ref o => let (v, m) := dupObj m o false; .ok v m
    | _ => .unsupported "+@ on a non-String"
  | "String#-@" =>
    -- `-str`: a frozen (deduplicated) string; sharing is unobservable here [V]
    match recv with
    | .ref o =>
      if (h.get o).frozen then .ok recv m
      else
        let (v, m) := dupObj m o false
        match v with
        | .ref o2 =>
          .ok v { m with heap := m.heap.set o2 { m.heap.get o2 with frozen := true } }
        | _ => .unsupported "-@"
    | _ => .unsupported "-@ on a non-String"
  | "String#to_sym" =>
    match strPayload? h recv with
    -- a Symbol in the model carries no encoding, so a byte string only interns
    -- while its bytes are ASCII
    | some s =>
      if isBinaryStr h recv && hasHighByte s then
        .unsupported "String#to_sym of a byte string holding a byte ≥ 0x80"
      else .ok (.sym s) m
    | none => .unsupported "to_sym"
  | "String#[]" =>
    match strPayload? h recv, args with
    | some s, [.int i] =>
      let cs := s.toList
      let idx := if i < 0 then i + cs.length else i
      if idx < 0 || idx ≥ cs.length then .ok .nil m
      else okStrFrom m recv (String.singleton cs[idx.toNat]!)
    | some str, [.int start, .int len] =>
      let cs := str.toList
      match sliceRange cs.length start len with
      | none => .ok .nil m
      | some (off, count) => okStrFrom m recv (String.ofList ((cs.drop off).take count))
    | some str, [.ref ro] =>
      match (h.get ro).payload with
      | .range lo hi excl =>
        let cs := str.toList
        let n : Int := cs.length
        let st? : Option Int := match lo with
          | .nil => some 0
          | .int i => some (if i < 0 then i + n else i)
          | _ => none
        let last? : Option Int := match hi with
          | .nil => some (n - 1)
          | .int i => let e := if i < 0 then i + n else i; some (if excl then e - 1 else e)
          | _ => none
        match st?, last? with
        | some st, some lastRaw =>
          if st < 0 || st > n then .ok .nil m
          else
            let lastI := min lastRaw (n - 1)
            let count := if lastI < st then 0 else (lastI - st + 1).toNat
            okStrFrom m recv (String.ofList ((cs.drop st.toNat).take count))
        | _, _ => .unsupported "String#[] non-Integer range endpoint"
      -- `s["sub"]` → the substring if present, else nil [V]
      | .str sub =>
        if sub.isEmpty || (str.splitOn sub).length > 1 then okStrFrom m recv sub else .ok .nil m
      -- `s[/re/]` → the whole match, or nil [V]. Sets `$~` like any match.
      | .regexp src opts =>
        match runSearch src opts str with
        | .gate why => .unsupported why
        | .miss => .ok .nil (setMatchGlobals m none)
        | .hit a b caps names =>
          let (md, m) := allocMData m str caps names (isBinaryStr h recv)
          okStrFrom (setMatchGlobals m (some md)) recv (charSlice str a b)
      -- neither a Range, a String nor a Regexp: `rb_str_aref` falls through to
      -- `NUM2LONG`, so `"abc"[nil]` is a TypeError rather than a gate
      | _ =>
        withIndex m (.ref ro) "String#[] non-index argument" fun i =>
          let cs := str.toList
          let idx := if i < 0 then i + cs.length else i
          if idx < 0 || idx ≥ cs.length then .ok .nil m
          else okStrFrom m recv (String.singleton cs[idx.toNat]!)
    | some str, [a] =>
      withIndex m a "String#[] non-index argument" fun i =>
        let cs := str.toList
        let idx := if i < 0 then i + cs.length else i
        if idx < 0 || idx ≥ cs.length then .ok .nil m
        else okStrFrom m recv (String.singleton cs[idx.toNat]!)
    -- `s[/re/, n]` / `s[/re/, "name"]` → that capture, or nil [V].
    | some str, [.ref ro, sel] =>
      match (h.get ro).payload with
      | .regexp src opts =>
        match runSearch src opts str with
        | .gate why => .unsupported why
        | .miss => .ok .nil (setMatchGlobals m none)
        | .hit _ _ caps names =>
          let (md, m) := allocMData m str caps names (isBinaryStr h recv)
          let m := setMatchGlobals m (some md)
          match runRegex "MatchData#[]" md [sel] m with
          | .ok v m => .ok v m
          | other => other
      | _ => .unsupported "String#[] index form"
    | some _, _ => .unsupported "String#[] index form"
    | _, _ => .unsupported "[]"
  /- ─── Symbol ─── -/
  | "Symbol#to_s" =>
    match recv with | .sym s => okStr m s | _ => .unsupported "to_s"
  | "Symbol#inspect" =>
    match recv with | .sym s => okStr m (symInspect s) | _ => .unsupported "inspect"
  | "Symbol#==" =>
    binArg m args fun b => .ok (.bool (recv.identEq b)) m
  | "Symbol#to_sym" => .ok recv m
  | "Symbol#to_proc" =>
    match recv with
    | .sym s =>
      -- `:m.to_proc` ≈ `->(x, *a){ x.m(*a) }` — lambda-like (no auto-splat).
      let cl : Closure :=
        { params := [.req "__recv", .rest (some "__rest")], locals := [],
          body := .send (some (.var .lvar "__recv")) s
                    [.splat (some (.var .lvar "__rest"))] none,
          -- No binding: only the parameters occur free (§A6a).
          -- `&:symbol` now reaches this same entry through lookup.
          captured := none, home := 0, lam := true }
      let (o, h) := m.heap.alloc { klass := Boot.procId, payload := .proc cl }
      .ok (.ref o) { m with heap := h }
    | _ => .unsupported "to_proc"
  /- ─── Proc ─── -/
  | "Proc#lambda?" =>
    match recv with
    | .ref o => match (h.get o).payload with
      | .proc c => .ok (.bool c.lam) m
      | _ => .unsupported "lambda?"
    | _ => .unsupported "lambda?"
  | "Proc#to_proc" => .ok recv m
  | _ => runCollections bid recv args m

end Builtins

end RubyCore
