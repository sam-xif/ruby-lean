# `Books/Contracts/` — preconditions, postconditions and frames on Ruby methods

A Ruby method carries a Sorbet `sig` and any of a `pre` block, a `post` block and
a `modifies` block.
`bin/prove-contracts` reads the program and the files it loads, states each
contract as a Lean theorem about the model's `stepFn`, tests it, and asks
Claude for a proof that Lean then checks. Only Lean's check is trusted: the
extractor, the tests and the agent can cost a proof, never fake one.

```ruby
require "sorbet-runtime"
require_relative "../../../runtime/contracts"

module Arith
  extend T::Sig
  extend Contracts

  sig { params(x: Integer, lo: Integer, hi: Integer).returns(Integer) }
  pre { |_x, lo, hi| lo <= hi }
  post { |x, lo, hi, r| lo <= r && r <= hi && (r == x || x < lo || x > hi) }
  def self.clamp(x, lo, hi)
    ...
  end
end
```

A method that changes an object it did not allocate says which:

```ruby
module Tally
  extend T::Sig
  extend Contracts

  LOG = []

  sig { params(x: Integer).returns(Integer) }
  modifies { |_x| [Tally::LOG] }
  post { |x, r| r == 2 * x }
  def self.double_and_log(x)
    LOG.push(x)
    x * 2
  end
end
```

```bash
bin/prove-contracts books/Books/Contracts/examples/arith/main.rb
bin/prove-contracts books/Books/Contracts/examples/arith/main.rb --method between --no-agent
bin/prove-contracts books/Books/Contracts/examples/arith/main.rb --list
```

## What a proof says

For a method `m` of `Owner` whose arguments are built from the values `a₁ … aₙ`
(see [Arguments](#arguments))
([`Contract.lean`](Contract.lean)):

```lean
def Accepts (p : Expr) : Prop := ∃ v m', Runs p v m' ∧ Truthy v

def Unchanged (fp : List ObjId) (m₀ m₁ : Machine) : Prop :=
  ∀ o, o < m₀.heap.objs.size → o ∉ fp → m₁.heap.get o = m₀.heap.get o

def Modifies (setup call : Expr) : Prop :=
  ∃ fp m₀ r m₁, Runs setup fp m₀ ∧ Returns (resume m₀ call) r m₁ ∧
    Unchanged (footprint m₀ fp) m₀ m₁

def Statement : Prop :=
  ∀ (a₁ … aₙ : Int), Accepts (pre a₁ … aₙ) →
    Accepts (post a₁ … aₙ) ∧ Modifies (setup a₁ … aₙ) (call a₁ … aₙ)
```

`pre` is the program's definitions followed by the precondition with its block
parameters bound to the arguments. `post` is the definitions, then
`contract_result__ = Owner.m(a₁, …, aₙ)` (or `Owner.new.m(…)` for an instance
method), then the postcondition, conjoined with a check that the result has the
`sig`'s return type. Both run from the booted prelude, exactly as `rubycore`
runs a program.

`setup` is the definitions, then `$contract_recv__ = Owner` (or `Owner.new`),
then the `modifies` block's parameters bound to the arguments, then its Array.
`call` is `$contract_recv__.m(a₁, …, aₙ)` on its own, continued from the machine
`setup` ends in (`resume`), as the model continues a program from one top-level
statement to the next. The frame says that every object that existed when the
call started is unchanged when it returns, unless the `modifies` list names it.

- **Total correctness.** `Runs` means the program finishes normally: no
  exception, no unsupported feature, no stuck state. So a proof also shows that
  the call terminates and raises nothing.
- **Truthy.** A condition holds when its value is neither `nil` nor `false`, as
  in Ruby.
- **A `sig` is required**, and gives the arguments their types.
- **Frames.** Without a `modifies` block a method may change no object that
  existed before the call, the receiver included. Objects it allocates are new
  and free to change. In the block, `self` is the receiver, and constants are
  read at the top level, so they are written in full (`Tally::LOG`); a constant
  that is not defined at the top level is declined. The frame covers heap
  objects, which include classes, their methods and their constants. It does
  not cover global variables or output. `modifies` is not checked at run time.
- The conditions run on their own copies of the program, so they need not be
  pure for the statement to be sound; a condition that calls the method under
  contract or a method with effects is warned about.

Each proved contract becomes `Proved/<Owner><Method>.lean`, which builds with
this book. It checks with `#guard` that its `pre`, `post`, `setup` and `call`
are the exact programs `bin/ruby-lean` exports for the Ruby source, and with
`#guard_msgs` that its theorem uses only the standard axioms.
[`Proved/`](Proved/) has six: integers (`DistanceBetween`), a frame
(`TallyDoubleAndLog`), Strings (`TextSurround`), and objects (`GeometryDot`,
`GeometryLengthSquared`, and `GeometryShift`, which changes its argument).

A frame is proved by comparing the heap before and after the call, which the
kernel can do because the booted heap is small: `Unchanged.of_view` reduces
`Unchanged` to an equality of two lists of objects, with those the list names
blanked out, proved by `kernel_rfl`.

## Arguments

A contract quantifies over every argument it can build, from values of Lean
types:

| `sig` type | Lean variables | The argument |
|---|---|---|
| `Integer` | `n : Int` | the literal `n` |
| `String` | `s : String` | the literal `"s"`, a new String |
| a class `K` of the program | the variables of `K#initialize`'s arguments | `K.new(…)` |

A class argument needs a `sig` on `K#initialize`, whose argument types are again
from this table; a class built from itself is declined. So for

```ruby
sig { params(s: Segment).returns(Integer) }
post { |_s, r| r >= 0 }
def self.length_squared(s) …
```

with `Segment#initialize(from: Point, to: Point)` and `Point#initialize(x: Integer,
y: Integer)`, the statement is for all `s_from_x s_from_y s_to_x s_to_y : Int`,
and the argument is `Segment.new(Point.new(s_from_x, s_from_y), Point.new(s_to_x,
s_to_y))`. That is the claim: the contract holds for every Segment those
constructors build, not for every Segment a program could reach some other way
(one mutated after it was built, or sharing a Point with another argument).

Each program builds every argument once and passes that object on: the
postcondition and the `modifies` list see the very object the method received,
so a method that changes its argument can say so with `modifies { |p| [p] }`
([`Geometry.shift`](examples/arith/lib/geometry.rb)). A result may also be an
instance of a class of the program; the postcondition then checks `is_a?`.

## What the tool does, contract by contract

1. **Extract** ([`extract/extract.rb`](extract/extract.rb)). Parse the entry
   file with Prism, follow `require_relative` to a fixed set of files (each
   loaded once; a cycle is a no-op, as in Ruby), keep the definitions, and
   strip the annotations. A `require_relative` with a computed path, a missing
   file, or a loaded file that does more than define things is declined.
   Statements in the entry file other than definitions are dropped and listed.
2. **State** ([`prover/lean.py`](prover/lean.py)). Turn each program into a
   Lean term with `bin/ruby-lean --lean-term`, replacing the placeholder
   literals that stood for the arguments by Lean variables.
3. **Test** ([`prover/falsify.py`](prover/falsify.py)). Run the contract on
   small arguments under CRuby and under the model. A counterexample ends the
   attempt (the contract is false); a disagreement between the two is a bug in
   the model and is reported as one.
4. **Prove** ([`prover/agent.py`](prover/agent.py)). Re-check a proof saved by
   an earlier run, or one given with `--proof`. Otherwise run Claude with four
   tools — `run_lean` (elaborate scratch Lean after the statement),
   `check_proof`, `read_file` and `search` (both limited to the model, the
   books and the docs) — until `check_proof` accepts. A proof may not contain
   `sorry`, `native_decide`, `axiom` or other escapes, and its axioms are audited.

Exit status: 0 every contract proved, 1 some contract not proved, 2 a contract
is false or the model disagrees with CRuby, 3 the program was declined.

## Credentials

The agent uses the Anthropic Python SDK (`pip install anthropic`) and finds
credentials the way the SDK does; none are stored in this directory.

```bash
ant auth login   # or set ANTHROPIC_API_KEY
```

`--model` (default `claude-opus-5-5`), `--effort` (default `high`) and
`--max-turns` (default 60) control the agent; `--transcripts DIR` saves each
conversation. `--no-agent` stops after re-checking saved proofs.

## Tests

```bash
bundle exec ruby books/Books/Contracts/extract/test/test_extract.rb
python3 -m pytest books/Books/Contracts/prover/tests
```

The Python tests use a scripted client in place of the API and do not run Lean.

## Limits

- Arguments are `Integer`, `String`, or instances of the program's classes built
  by their typed `initialize`; results are `Integer`, `String`, `T::Boolean`,
  `NilClass`, an instance of the program's class, or `void`. Parameters must be
  required and positional.
- Instance methods are called on `Owner.new` with no arguments, so their owner
  must be a class whose `initialize` takes none.
- Files are linked statically by the extractor. The model's own `require` runs
  only the prelude's features, so `require_relative` across the user's files is
  resolved before the program reaches the model.
- A `modifies` list names objects, not what they reach: listing an Array lets
  the call change that Array, not the objects in it.
- Loops need an invariant proof in the style of
  [`Books/FastPower`](../FastPower/README.md); `invariant { … }` in the method
  body is checked at run time and shown to the agent as a hint.
