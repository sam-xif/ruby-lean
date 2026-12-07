# Changelog

## Unreleased

* One command, `make check`, runs every check: the build, every proof book, the
  axiom audits, the checker over its corpus, and the model against CRuby.
  Continuous integration runs the same targets and all of them block.
* `bin/ruby-lean` prints a program's output and value, and `--compare` runs it
  under CRuby as well. `bin/ruby-lean-check` type-checks one Sorbet-annotated
  program. `bin/new-book` starts a proof about a program, with a first theorem
  proved by the kernel.
* The model's sources are grouped: `Numeric/`, `Regex/`, `Generated/` and
  `Sorbet/` beside the semantics proper. Typing definitions that only proofs use
  moved to `books/Books/Metatheory/`.
* The set of corpus programs the checker accepts is recorded in
  `books/Books/TypeSoundness/corpus/accepted.txt` and compared on every run.
* The documentation is a site (`make docs-serve`) organized by task.
* `make lint` formats and lints the Python (ruff), the Ruby tooling (RuboCop),
  the shell scripts (shellcheck) and the workflows (actionlint).
* Unit tests for the desugarer (`make desugar-unit`) and for the derivation
  emitter and signature reader (`make emitter-unit`). These suites and
  difftest's record their line and branch coverage, which may not fall.
* `make check-not-weakened`, and a pull-request check run from `main`'s copy,
  fail a change that weakens a check: a recorded result that fell, a dropped
  check or audited theorem, a new `sorry` or lint suppression, fewer tests.
  `.github/CODEOWNERS` lists the files that define the checks.
* `Marshal.dump` and `Marshal.load` (format 4.8) for values that carry no user
  code: the immediates, `String`, `Array`, `Hash`, `Range` and plain objects of
  the program's classes, byte for byte with CRuby. `String#to_f` rounds once,
  as `strtod` does.
* A Hash key whose `hash` the program defines has it called as often as CRuby
  does, in lookups, insertions, deletions, literals and `Marshal.load`. A key
  whose `eql?` is written in Ruby (a program's class, `Struct`, `Pathname`)
  declines; the model used to match such keys by identity.
* The type checker accepts a Hash literal or lookup only when its key type is
  built from immediates, `String`, `Array` and `Hash`, whose `hash` is the
  built-in one.

## 0.01

The first version that can be built from a clean checkout: the model, the
desugarer, the differential tester, the type checker and its soundness theorem.
