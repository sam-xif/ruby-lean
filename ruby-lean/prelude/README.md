# The prelude

The part of Ruby's core library that the model implements in Ruby rather than
as Lean builtins.

* `core/` is booted before every program. Its files run in the order of their
  names, as one program: `scripts/gen_prelude.rb` joins them, desugars the
  result and writes `RubyCore/Generated/PreludeJson.lean`, from which the build
  produces `Prelude.lean` and the booted heap. The numeric prefix fixes the
  order; a later file may reopen a class an earlier one defines. A new file
  takes a free number between its neighbours.
* `features/` holds the optional libraries (`json`, `uri`, `pathname`,
  `forwardable`, `sorbet-runtime`). Each is its own program and runs when the
  program under test requires it.

`Pathname`'s pure path half is in `core/`, because the pinned CRuby boots
`pathname.so` itself.

## Rules for writing prelude code

The conformance check against CRuby depends on these.

1. **Stay inside the desugar fragment and the Lean fragment.** Generation fails
   loudly on the former; the latter shows up as gates at *call* time. `while`,
   `if`, `yield`, `block_given?`, `def`, `alias`, arithmetic, `Array#[]`/`[]=`/
   `push`/`length`, `Hash#[]`/`[]=` are all safe.
2. **Declare, never guess.** A form this code cannot model faithfully calls
   `__unsupported__("reason")`, the builtin that returns the engine's
   Unsupported gate, the Ruby-level equivalent of `.unsupported` in Lean.
   Blockless methods not yet connected to the native Enumerator descriptor
   remain explicit gates.
3. **Repr-sensitive methods** (`to_s`, `inspect`, `==`, `eql?`, `message`,
   `to_str`) require dispatch at their consumers. Purity is per-class,
   impure builtin receivers dispatch prelude twins, and frozen errors
   and final observations dispatch too. When adding an override, test
   ordinary I/O, nested container repr, errors and the final observation;
   other pure consumers must still defer or gate when they cannot dispatch.
4. **A prelude method is the model of the CRuby builtin of that name.** It
   suppresses the shadow gate for its own name, so fidelity is on the prelude.
   Match CRuby exactly, including the empty-receiver and tie cases.
5. **Optional feature bodies are smaller behavioral models of the upstream
   source.** User definition hooks during require gate unless declaration order
   and callback behavior match upstream (Forwardable). Keep library origin
   separate from boot-only `preludeMode`; the latter must never silently
   suppress runtime user callbacks.
