# Checker/ — the type checker

A type checker for a fragment of Sorbet-annotated Ruby. Its entry point is

```lean
def validateD (p : Expr) (d : Deriv) : Bool
```

`p` is a program and `d` is a proposed typing derivation, an untrusted hint.
[`bin/ruby-lean-check`](../../../../docs/guides/prove-type-safety.md) runs it on a
Ruby file.

The theorem that gives `true` its meaning, `validateD_safe_run`, is the result of
[the book this directory is part of](../README.md): a program `validateD`
accepts never ends in an uncaught `NoMethodError`, `ArgumentError` or
`TypeError` when the model runs it.

## Isolated from the model

Nothing under `Checker/` imports the model (`RubyCore`), or anything else in
this book: every import is of another checker module or of the vendored `Json`
library. The checker has its own copy of the syntax and the types, so it can be
read, audited and re-implemented without the model or the proof in scope. It
is in the same Lake library as the proof, so the compiler does not enforce
this; [`scripts/check-isolation.sh`](../scripts/check-isolation.sh)
does, and `make soundness` runs it first.

## Layout

| Directory | Contents |
|---|---|
| `Lang/` | The copied language: `Expr`, `Ty`, JSON decoding |
| `Static/` | The tables, contexts and predicates that the typing rules are stated over |
| `Judgment/` | The typing rules, as inductive judgments: `DJudge` and its companions |
| `Guards/` | The decidable side conditions the rules use |
| `Check/` | The executable checker: `Deriv` and `validateD`. Each check returns its typing judgment together with the list of rules it used, so `validateD` can refuse a derivation that uses a rule without a proof |
| `Audit/` | What that rule list is built from: `Derive.lean` derives, from the judgments in `Judgment/`, copies indexed by the rules they use; `Erase.lean` maps each back to its plain judgment; `Permissions.lean` decides whether every rule in a list is enabled |
| `Controls/` | Derivations the checker must refuse. Built with everything else, so a control that stops holding fails the build |
| `ClinkPolicy.lean` | The list of enabled typing rules. `validateD` refuses a derivation that uses any other |
| `Main.lean` | The `validate-one` executable: one program and one derivation in, `validateD`'s verdict out |
| `examples/` | A program Sorbet accepts and CRuby rejects, which the checker's rules are written to refuse |

A typing rule says nothing here about why it is sound. That is a proof about the
model's `stepFn`, and it is in [`../Rules/`](../Rules/).
[Adding a typing rule](../../../../docs/contributing.md#adding-a-typing-rule)
describes the steps.

## How a disabled rule is refused

`ClinkPolicy.lean` can switch typing rules off, and the soundness theorem covers
only the rules that are on. For that to mean anything, `validateD` has to know
which rules an accepted derivation used, and the answer has to be one the proof
can rely on.

A typing judgment such as `DJudge` is a proposition, and Lean cannot compute
with a proof: given a finished `DJudge` proof, no function can list the rules
that built it. A list the checker kept on the side would not help either,
because nothing would tie it to the proof, and a bug that left out a rule's
name would let that rule through.

So the list is part of the judgment's type:

1. **Traced judgments.** `Audit/Derive.lean` reads every rule of the 17
   judgment families in `Judgment/` and derives a copy of each family, in the
   namespace `Checker.Audit`, with one more index, `used : List String`. In each
   derived rule, `used` is the rule's own name followed by the `used` lists of
   its premises. The kernel accepts a traced judgment only if its list names
   exactly the rules that built it. The copies are derived when the book is
   built, so a rule added to `Judgment/` is traced without further work.
2. **The checker builds traced judgments.** Each check in `Check/` returns a
   traced judgment, and `Audit.check` returns `Audit.Certified`, which carries
   the judgment together with its list, `rulesUsed`.
3. **Acceptance checks the list.** `validateD` accepts only when
   `Audit.rulesEnabled clinkEnabled c.rulesUsed` holds: every rule in the list
   is on. `validateD_enabled` in `Check/Check.lean` states what acceptance
   gives the proof: a traced judgment whose rules are all enabled.
4. **The proof uses only enabled rules.** `Registry/AuditBridge.lean` derives,
   for each traced family, a theorem that a traced judgment whose rules are all
   enabled is sound. Its proof follows the judgment rule by rule and takes each
   rule's soundness proof from the registry, so a disabled rule's proof is
   never needed. `Soundness.lean` applies it to what `validateD_enabled`
   returns.

`Audit/Erase.lean` maps each traced judgment back to its plain one (`toRaw`),
for proofs that are stated about the plain judgments and do not need the list.
`Audit/Permissions.lean` defines `rulesEnabled` and the lemmas that split it
across a rule's premises.

## The scripts in front of it

`validateD` is handed a program and a derivation. Producing them from a Ruby
file is the job of scripts in [`../scripts/`](../scripts/), none of which is trusted:
`srb_sigs.py` reads the signatures with Sorbet (`read_sigs.rb` does the same
with Prism, for the browser), and `emit_deriv.rb` proposes the derivation. A
mistake in any of them can make the checker decline a program; it cannot make
it accept one.
