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
[`Proved/`](Proved/) has ten: integers (`DistanceBetween`, and `ArithClamp`,
through the program logic), a frame (`TallyDoubleAndLog`), Strings
(`TextSurround`), objects (`GeometryDot`, `GeometryLengthSquared`, and
`GeometryShift`, which changes its argument, and `PlaneDot`, typed by the type
checker and proved through the program logic) and arrays (`ListsSize`, and
`ListsAdd`, through the program logic).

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
| `T::Array[Integer]` | see [below](#contracts-with-an-array) | any array of integers |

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
([`Geometry.shift`](examples/arith/lib/geometry.rb)).

## Types

Every type in a `sig` is read by `to_ty` from the type-soundness book's
[`read_sigs.rb`](../TypeSoundness/scripts/read_sigs.rb), into the type checker's
own grammar, the one `denM` is defined over
([`extract/sig_types.rb`](extract/sig_types.rb)). It reads `Integer`, `String`,
`Float`, `Symbol`, `T::Boolean`, `NilClass`, class names, `T.nilable(…)`,
`T.any` of two types, `T::Array[…]` and `T::Hash[…, …]`, nested in any way, and
`void`. A class name is resolved the way Ruby resolves it, innermost scope first,
among the program's classes, or else must be a builtin class such as `Array`.
`T.untyped`, `T.any` of three or more types (nest them:
`T.any(A, T.any(B, C))`) and procs are declined.

A result may have any of these types. The postcondition program checks it in
Ruby first: `T.any(String, T::Array[Integer])` becomes
`(r.is_a?(String) || (r.is_a?(Array) && r.all? { |e| e.is_a?(Integer) }))`. A
contract with an Array anywhere in its types states the result's type in Lean
instead, as `denM` of the same type
([Contracts with an Array](#contracts-with-an-array)). An argument's type is
narrower; see the table above.

## Contracts with an Array

A contract whose `sig` has a `T::Array[Integer]` argument or result is stated
another way, with the type-soundness book's `denM`, which says which values
inhabit a type at a given machine ([`Denotation.lean`](Denotation.lean)):

```
∀ machine m of the world, ∀ arguments a with denM τᵢ m aᵢ, pre accepts at m →
  ∃ v m', the call returns v, leaving m', ∧ denM τᵣ m' v ∧ post accepts at m'
```

How it differs from the statement above:

- **An argument is any value of its `sig` type.** An `Array[Integer]` argument
  is an array of any length.
- **The postcondition runs in the machine the call left.** `Lists.add(a, x)` in
  [`examples/arrays`](examples/arrays/main.rb) pushes `x`, and its
  postcondition `a.last == x` is about that push.
- **The return type is a fact proved in Lean** (`denM τᵣ m' v`), not an `is_a?`
  check.

The world is the program's machine after its definitions have run. Next come
any objects at all, among them one object per object argument, read off the
argument's type: an ordinary `Array` for an array, an ordinary instance of its
class for an instance. Where the arguments are is a parameter of the statement
([`Placement.lean`](Placement.lean)). The header states the contract once,
`StatementIn F`, for a family `F` of placements, and names two:

| Statement | The arguments are | Proved by |
|---|---|---|
| `Statement` (`StatementIn FirstFree`) | at the first free ids, in argument order, then any objects | running the programs (`statement_of_world` states it with `world` and `slot`), or from the strong statement |
| `StrongStatement` (`StatementIn Placement`) | at any fresh, distinct ids | the program logic, which never computes an id |

`statement_of_strong` gives `Statement` from `StrongStatement`, and a contract
proved the strong way records both (`contract_holds_everywhere` and
`contract_holds`). The two differ because the model can observe an id:
`Object#inspect` writes it into a String, so a contract that depends on that
text holds at the first free ids and not at every placement, and no renaming
lemma relates two placements. Reading an argument and comparing two by identity
are decided by a placement's facts alone. The array's length and elements, and every later object, are unknown,
yet the kernel still evaluates calls: the program's objects come first, so
every read of a class, a method or an argument reduces. A proof turns
`denM (.arrayOf .int)` into "the array holds some `ns : List Int`"
(`den_int_array`) and evaluates with `ns` unknown. Where the kernel can't go on,
such as at the last element of an array of unknown length, the proof shows what
the value is, and `returns_of_value` carries the run on from there.

The statement defines the program's machine, `m₀`, by writing it out
([`MachineTerm.lean`](MachineTerm.lean)): the machine the program starts in,
with the objects and fields its definitions changed or added, and every
unchanged object of the booted heap by name. The header proves once, by
`kernel_rfl`, that `m₀` is the machine the definitions leave. Otherwise the
kernel would run the definitions again for every theorem that mentions the
world, which for a small program costs over a second per theorem.
[`Proved/ListsSize.lean`](Proved/ListsSize.lean) is one such proof, and
[`DenotationExamples.lean`](DenotationExamples.lean) has three more, written by
hand.

The extractor writes four small programs for such a contract: the definitions,
and the precondition, the call and the postcondition, each with its parameters
assigned `nil` first so the desugarer reads them as locals. The statement drops
those assignments again (`body`). Tests run the usual pre- and postcondition
programs, with array literals in place of the arguments.

Such a statement is made for any contract with an Array anywhere in its argument
or result types. Its arguments must be Integers or `T::Array[Integer]`s; its
result may have any type in [Types](#types). It must be a
`def self.` method with no `modifies` block. A contract that meets the same
conditions with only Integer arguments is stated this way too, so that the
program logic can prove it; `--untyped` states it the older way instead.

So is one whose arguments are instances of the program's classes, typed by the
type-soundness book's own checker ([`prover/types.py`](prover/types.py)). The
extractor also writes the definitions with their sigs; the prover runs the
checker's pipeline on them (`read_sigs.rb`, the desugarer's `export-json`,
`emit_deriv.rb`) and then `validateD`, and reads from its certificate the fields
it proved each class's typed `initialize` sets
([`CheckedTypes.lean`](CheckedTypes.lean)). An object argument's type is then
`.inst` with those fields, and the statement places a new object for it after the
arrays: an ordinary instance of its class whose instance variables hold the
statement's values (`instObj`). Two object arguments are therefore two objects,
which is the statement the method's callers need only if aliasing cannot matter.
So the prover keeps the typed statement only when the checker accepts the whole
program, every field has an immediate type (Integer, Float, Symbol, `true`,
`false`, `nil`), and nothing writes an instance variable outside an `initialize`.
Otherwise the contract is stated the older way, with the reason as a warning.
Arrays and objects in one statement are not combined yet.

Not covered yet: an argument array
at any other id, or one with a singleton class or instance variables; two
arguments that are the same array; a machine other than "just after the
definitions ran"; and anything that needs induction over the array, such as a
loop over it or a sort.

### Proving it through the program logic

The statement's header also imports the program logic
([`Books/ProgramLogic/`](../ProgramLogic/README.md)), a Hoare logic over the
model's `Expr` whose rules are each proved sound once. A proof in it follows the
program's syntax and evaluates `m₀` only for a few facts, which the header states
([`prover/world.py`](prover/world.py)): that no enumerator runs, the constant
naming the method's owner, that calling the method enters its body, and what the
builtins the programs call do (Integer operators, and Array methods on the first
array argument). With object arguments, and no array, it also states the world
with them at a placement's ids (`ObjWorld P`), and a specification for each
field-reading method (`def x = @x`) the programs call on them, from one dispatch
fact per class with the receiver at any id; a proof from these proves the strong
statement. The prover picks them from the programs and checks each with the
kernel before writing it, leaving out any that fails, and writes them as one
declaration, `world_dispatch`, since the kernel reduces `m₀` again in each
declaration that needs it; the forms the rules take (`owner_const`,
`method_entry`, `int_lt`, `push_spec`, …) are instances of lemmas proved for any
heap. The proof is then derivations built by `derive_triple`, a specification for
the method from its body, and `holdsAt_of_triples`, which gives `HoldsAt` from
one triple per program. [`Proved/ListsAdd.lean`](Proved/ListsAdd.lean),
[`Proved/ArithClamp.lean`](Proved/ArithClamp.lean) and
[`Proved/PlaneDot.lean`](Proved/PlaneDot.lean) are proved so; `ListsAdd`
checks in 4.3 s, against 10.1 s for the same contract proved by running
([`prover/examples/add.proof`](prover/examples/add.proof)), and `PlaneDot` in
4.3 s, against 33 s for `GeometryDot`, its contract proved by running.

For a typed contract the prover first writes the standard proof itself
([`prover/skeleton.py`](prover/skeleton.py)): the derivations, the method's
specification and the assembly have the same form for every contract, and
`logic_vc` does the routine part of each verification condition (parameter
reads, calls to field readers, operands, both cases of a branch). What depends on
the method is its answer and what its precondition establishes, which the prover
reads off the method's body and the precondition program when they are Integer
arithmetic on the parameters and their fields, with `if`s. If the proof checks,
the contract is proved with no agent: `ThreeDPlane.dot`, over two three-field
points, is proved in 11 s from upload, testing included, and `Plane.bigger`
(`p.x > p.y ? p.x : p.y`, with the postcondition `r >= p.x && r >= p.y`) in
10 s, and `Arith.clamp`, whose postcondition needs its precondition, in 14 s.
The precondition's fact reaches the postcondition with the call's answer. A loop
is left to the agent, with `result` a hole: `Arith.sum_to` reaches it in 8.5 s. Otherwise the agent starts from that proof, with `sorry`
where the prover could not write a part and Lean's messages, and completes it.

The agent is taught both ways and may mix them: a fact the logic needs can be
proved by running, and what the logic does not cover yet (loops, blocks, Strings,
writing an instance variable, methods of objects other than field readers) is
proved by running. Its prompt lists
the logic's rules and the lemmas `derive_triple` applies, read from the logic's
files ([`prover/logic.py`](prover/logic.py)), so a rule added there reaches the
agent with no change to the prover. When a typed proof is accepted, the prover
records which of the logic's theorems it used (`#logic_uses`), and the server
keeps the list with the proof.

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
   small arguments on the model, the semantics the theorem is about. An input
   the precondition accepts and the postcondition does not is a counterexample:
   the contract is false, and no proof is attempted. With `--cruby` the
   arguments also run under CRuby, and a disagreement between the two is
   reported as a bug in the model; that runs the program for real, so it is for
   code you trust.
4. **Prove** ([`prover/agent.py`](prover/agent.py)). Re-check a proof saved by
   an earlier run, or one given with `--proof`, then, for a typed contract, the
   standard proof ([`prover/skeleton.py`](prover/skeleton.py)). Otherwise run
   Claude, starting from that proof when there is one, with four
   tools — `run_lean` (elaborate scratch Lean after the statement),
   `check_proof`, `read_file` and `search` (both limited to the model, the
   books and the docs) — until `check_proof` accepts.

   The agent's Lean runs build on each other. The header is compiled once
   into a module that each run imports, under `books/.lake/contract-headers/`,
   named by a hash of its text and of the compiled books it imports. A
   `run_lean` call with `keep` that checks is compiled into one more module
   after it, so later runs see its declarations without checking them again.
   `check_proof` checks the submitted text against those modules first, and
   then, to accept it, checks the kept blocks and the submitted text as one
   file after the header. That file is what is recorded.

[`prover/pipeline.py`](prover/pipeline.py) does steps 2 to 4 for one contract;
the command line and the server both run it.

A proof may not contain `sorry`, `native_decide`, `axiom` or other escapes, and
its axioms are audited. Nor may it, or the agent's scratch Lean, contain anything
that runs code while Lean elaborates: `#eval`, `run_tac` and its kin, elaborators,
simprocs, `initialize`, `IO` or the `Lean` namespace. `#contract_trace k m`
([`Explore.lean`](Explore.lean)) shows a concrete run instead of
`#eval Books.trace`. Every Lean run is limited in CPU time.

Exit status: 0 every contract proved, 1 some contract not proved, 2 a contract
is false or the model disagrees with CRuby, 3 the program was declined.

## The server, its client and the playground

`bin/contracts-server` proves contracts in programs sent to it over HTTP:

```bash
bin/contracts-server --data contracts-data              # http://127.0.0.1:8642/
bin/contracts-client prove books/Books/Contracts --entry examples/arith/main.rb
```

The client uploads every `.rb` file under a directory as a **snapshot**, a set
of files that never changes, named by a hash of their paths and contents. It
then starts a **job** proving some or all of the snapshot's contracts and
prints each step as it happens. Every file the entry loads must lie under the
directory, the contracts runtime included.

- **Jobs.** A job runs each contract through the pipeline: tests on the model,
  then any proof sent with the job (`--proof Geometry.shift=shift.proof`) or
  stored by the server, then, with `--agent` on a server started with
  `--allow-agent`, Claude. Each step is stored as an event, so a client follows
  a job by polling. `cancel` stops a job and kills its Lean processes. Work a
  stopped server interrupted is queued again when it starts.
- **Proofs are kept by statement.** A proved contract's proof is stored under a
  hash of its Lean statement, which includes the exact programs. A later
  contract that states the same theorem, in any snapshot, reuses it after
  Lean checks it again. With a typed proof the server keeps the program logic's
  theorems it used; `GET /v1/logic-usage` counts them over every kept proof. A
  job's `typed` option, true by default (the client's `--untyped` sets it
  false), says whether Integer contracts are stated the typed way, as
  `bin/prove-contracts --untyped` does.
- **No uploaded code runs.** The extractor only parses, and with `--root`,
  which the server passes, it refuses to load files outside the snapshot. The
  tests run on the model, which is an interpreter written in Lean with no real
  input or output. CRuby never runs on the server. Proofs may not contain
  anything that runs code. A subprocess stopped by an outside signal is never
  taken as a verdict, so a shutdown cannot make a contract false.
- **Access.** The server listens on localhost unless given `--tokens FILE`
  (`name token` per line); with tokens, every API request needs
  `Authorization: Bearer <token>`. The agent uses the server's own Anthropic
  credentials; clients send none.
- **The page.** `/` lists the snapshots; `/snapshots/<id>` shows a snapshot's
  contracts, how each argument is built, and its jobs, updating while they run,
  with each contract's events, test results and proved Lean file. It can start
  jobs too.
- **The playground.** `/playground` is an editor for one Ruby file. Check uploads
  it with the contracts runtime as a snapshot and shows each contract's
  progress, counterexamples and Lean's messages, and takes a pasted proof for
  any contract.

The API (all JSON, under `/v1`) is listed at the top of
[`prover/server/http.py`](prover/server/http.py), and
[`prover/client.py`](prover/client.py) has a method for each endpoint.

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
The server's tests run it over real HTTP, with the real extractor and a scripted
prover.

## Limits

- Arguments are `Integer`, `String`, `T::Array[Integer]`, or instances of the
  program's classes built by their typed `initialize`; results may have any type
  in [Types](#types). A contract with an Array has the narrower list in
  [Contracts with an Array](#contracts-with-an-array). Parameters must be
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
