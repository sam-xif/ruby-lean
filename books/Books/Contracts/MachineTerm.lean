import Books.Lib.Boot

/-!
# A machine written out as a Lean term

A contract's world starts from the program's machine once its definitions have
run, `finished fuel defs`. The kernel can compute that machine, but it computes
it again for every theorem that mentions it, because the kernel shares no work
between declarations. For a small program the definitions are a dozen
transitions, and those cost the kernel well over a second each time.

`machineTerm` prints the machine instead, as a term the header defines `m₀` by
and then proves equal to `finished fuel defs` once. The term is written against
the machine the program starts in: a field the definitions did not change is
taken from it, and so is every object of the booted heap they left alone, by
name (`RubyCore.Booted.object_i`). Only what the definitions changed or
allocated is written out.

The printer is untrusted: a wrong term makes the header's equality fail to
check, never a wrong statement.
-/
namespace Books.Contracts.MachineTerm
open RubyCore

/-- A `Float` is printed as its bit pattern, which is exact and which the kernel
    can compare. -/
local instance (priority := high) : Repr Float where
  reprPrec x prec := Repr.addAppParen ("Float.ofBits " ++ repr x.toBits) prec

local instance (priority := high) valueRepr : Repr Value where
  reprPrec v prec := match v with
    | .ref o => Repr.addAppParen ("RubyCore.Value.ref " ++ repr o) prec
    | .int n => Repr.addAppParen ("RubyCore.Value.int " ++ reprArg n) prec
    | .flt x => Repr.addAppParen ("RubyCore.Value.flt " ++ reprArg x) prec
    | .sym s => Repr.addAppParen ("RubyCore.Value.sym " ++ repr s) prec
    | .bool b => Repr.addAppParen ("RubyCore.Value.bool " ++ repr b) prec
    | .nil => "RubyCore.Value.nil"

deriving instance Repr for MT.State
deriving instance Repr for MethodDef, ClassPayload, Closure, EnumSize, EnumData
deriving instance Repr for Payload, HashDefault, Object
deriving instance Repr for Frame, Jump, BlockPassCall, BlockPassPhase, FrozenPhase
deriving instance Repr for PendingBlk, SplatCall, ConversionCall, Pending, Ctl
deriving instance Repr for BeginNode, MethodEdit, Kont, Execution, EnumState

/-- The class payload of a booted object, so that a changed class can be written
    as an update of its booted one. -/
def classPayload : Payload → ClassPayload
  | .cls c => c
  | _ => default

open Std (Format)

/-- `name := value`, with the value's lines indented under its first. -/
private def assign (name : String) (value : Format) : Format :=
  Format.text (name ++ " := ") ++ Format.nest (name.length + 4) value

/-- One field of a structure update, if `new` is not what the base already has. -/
private def field {α : Type} [Repr α] (name : String) (base new : α) : List Format :=
  if reprStr base == reprStr new then [] else [assign name (repr new)]

/-- A list field that grew at the front, as the new entries before the base's
    (`baseText`); otherwise as `field` writes it. Methods and constants are
    added this way. -/
private def listField {α : Type} [Repr α] (name baseText : String) (base new : List α) :
    List Format :=
  let k := new.length - base.length
  if new.length ≥ base.length && reprStr (new.drop k) == reprStr base then
    if k == 0 then []
    else [assign name (repr (new.take k) ++ Format.line ++ s!"++ {baseText}.{name}")]
  else field name base new

/-- `{ base with f₁, f₂, … }`, or `base` when nothing changed. -/
private def update (baseText : String) (fs : List Format) : Format :=
  if fs.isEmpty then baseText
  else Format.text ("{ " ++ baseText ++ " with") ++
    Format.nest 2 (Format.line ++ Format.joinSep fs ("," ++ Format.line)) ++ " }"

/-- A class payload, as an update of `baseText`. -/
private def classUpdate (baseText : String) (b c : ClassPayload) : Format :=
  update baseText <|
    field "superclass" b.superclass c.superclass ++
    field "libraryNamespace" b.libraryNamespace c.libraryNamespace ++
    listField "methods" baseText b.methods c.methods ++
    listField "consts" baseText b.consts c.consts ++
    field "privateConsts" b.privateConsts c.privateConsts ++
    field "name" b.name c.name ++ field "namePermanent" b.namePermanent c.namePermanent ++
    field "isModule" b.isModule c.isModule ++ field "initialized" b.initialized c.initialized ++
    field "ancestryReady" b.ancestryReady c.ancestryReady ++
    field "allocatorUnavailable" b.allocatorUnavailable c.allocatorUnavailable ++
    field "attached" b.attached c.attached ++ field "includes" b.includes c.includes ++
    field "cvars" b.cvars c.cvars ++ field "prepends" b.prepends c.prepends

/-- Object `i` of the booted heap, as it is now (`o`): its name if it is
    unchanged, else an update of it. -/
private def objectUpdate (i : Nat) (b o : Object) : Format :=
  let name := s!"RubyCore.Booted.object_{i}"
  let payload : List Format := match b.payload, o.payload with
    | .cls bc, .cls oc =>
      if reprStr bc == reprStr oc then []
      else [assign "payload" (".cls " ++ classUpdate s!"(classPayload {name}.payload)" bc oc)]
    | bp, op => field "payload" bp op
  update name <|
    field "klass" b.klass o.klass ++ field "ivars" b.ivars o.ivars ++
    field "frozen" b.frozen o.frozen ++
    field "iterationResult" b.iterationResult o.iterationResult ++
    field "throwTag" b.throwTag o.throwTag ++ field "throwValue" b.throwValue o.throwValue ++
    field "revision" b.revision o.revision ++ field "eigen" b.eigen o.eigen ++ payload ++
    field "hashDflt" b.hashDflt o.hashDflt ++ field "binary" b.binary o.binary

/-- The objects of `heap`: each object of the booted heap by name, or as an update
    of it, and each new object written out. -/
private def objects (heap : Heap) : Format :=
  let booted := Booted.heap.objs
  let items := (List.range heap.objs.size).map fun i =>
    let o := heap.objs[i]!
    if h : i < booted.size then objectUpdate i booted[i] o else repr o
  "#[" ++ Format.nest 2 (Format.joinSep items ("," ++ Format.line)) ++ "]"

/-- `m` as a term, written as an update of `baseText`, a term for `base`. -/
def machineTerm (baseText : String) (base m : Machine) : String :=
  let names :=
    if reprStr base.heap.nameStrings == reprStr m.heap.nameStrings then
      Format.text s!"{baseText}.heap.nameStrings"
    else repr m.heap.nameStrings
  let heap := assign "heap" ("{ " ++ Format.nest 2 (assign "objs" (objects m.heap) ++ "," ++
    Format.line ++ assign "nameStrings" names) ++ " }")
  let fields :=
    field "ctl" base.ctl m.ctl ++ field "kont" base.kont m.kont ++
    field "stack" base.stack m.stack ++ field "frames" base.frames m.frames ++
    [heap] ++
    field "enumerators" base.enumerators m.enumerators ++
    field "hashIterationLocks" base.hashIterationLocks m.hashIterationLocks ++
    field "activeEnumerator" base.activeEnumerator m.activeEnumerator ++
    field "liveBreakScopes" base.liveBreakScopes m.liveBreakScopes ++
    field "objectInspections" base.objectInspections m.objectInspections ++
    field "frozenInspections" base.frozenInspections m.frozenInspections ++
    field "numericLiterals" base.numericLiterals m.numericLiterals ++
    field "globals" base.globals m.globals ++
    field "out" base.out m.out ++
    field "currentExc" base.currentExc m.currentExc ++
    field "missingReason" base.missingReason m.missingReason ++
    field "preludeMode" base.preludeMode m.preludeMode ++
    field "featurePrograms" base.featurePrograms m.featurePrograms ++
    field "loadedFeatures" base.loadedFeatures m.loadedFeatures ++
    field "loadingFeatures" base.loadingFeatures m.loadingFeatures ++
    field "attemptedFeatures" base.attemptedFeatures m.attemptedFeatures
  (update baseText fields).pretty 100

end Books.Contracts.MachineTerm
