module

public meta import Lean.Elab.Tactic.BuiltinTactic
public meta import Lean.Meta.InferType
public meta import Lean.Parser.Term
public meta import Mathlib.Tactic.Linter.UnusedTactic

/-! # A refusal with its reason

`fail_if_success tac` accepts every failure of `tac`, also a misspelled name. `refuses tac` accepts only a term of a wrong
type. `refuses "words" tac` accepts only an error that contains the words.

Three things are tested.

* Every name in the refused term is a variable or a constant, perhaps with a field behind it. This also covers a part of the term
  that Lean does not reach. Only a misspelled field is not found there, see `unknownNames`.
* `tac` fails, and its error has the reason.
* Lean elaborates the term again and goes on after an error. Every error that it reports has the reason. So a misspelled
  field behind a wrong argument is found.

A limit of time or depth is no refusal. It stops the test with its own error. `RefusesControls.lean` tests all of this. -/

public meta section

open Lean Elab Tactic

namespace Growth1324.Tests

/-- The two ways in which Lean 4.36 begins the error for a term of a wrong type. -/
def isMismatch (error : String) : Bool :=
  error.startsWith "Type mismatch" || error.startsWith "Application type mismatch"

/-- All names in a piece of syntax. -/
def namesIn (stx : Syntax) : List Name := Id.run do
  let mut found := []
  for part in stx.topDown do
    if part.isIdent then found := part.getId :: found
  return found

/-- Is this the name of a constant, or of a constant with a field behind it? Lean first reads `And.intor` as the constant `And` with
the field `intor`. But a type has no fields, so behind a type the whole name has to be a constant. -/
def isConstantName (name : Name) : TacticM Bool := do
  for (decl, fields) in (← resolveGlobalName name (enableLog := false)) do
    if fields.isEmpty then return true
    unless (← Meta.isTypeFormerType (← getConstInfo decl).type) do return true
  return false

/-- The names in `stx` that are neither a variable nor a constant.

This search does not see

* a wrong field behind a variable, a term or a constant that is not a type, as in `h.lefft`,
* a wrong name of a field in `{ c with lefft := x }`, of a named argument, or after a single dot, as in `.intor`,
* a wrong name in the type of a variable that `fun` binds.

The first two kinds mean something only together with a type. Lean has to report all of these. If Lean does not reach such a name,
nothing reports it. -/
partial def unknownNames (bound : List Name) (stx : Syntax) : TacticM (Array Name) := do
  match stx with
  | .ident _ _ name _ =>
    if bound.contains name.getRoot then return #[]
    if (← resolveLocalName name).isSome then return #[]
    if (← isConstantName name) then return #[]
    return #[name]
  | .node _ kind args =>
    if kind == hygieneInfoKind || kind == ``Parser.Term.letId || kind == ``Parser.Term.structInstLVal ||
        kind == ``Parser.Term.dotIdent then
      return #[]
    let mut bound := bound
    let mut args := args
    if kind == ``Parser.Term.basicFun then
      bound := namesIn (args.getD 0 .missing) ++ bound
    if kind == ``Parser.Term.namedArgument then
      args := args.set! 1 .missing
    if kind == ``Parser.Term.proj then
      args := args.set! 2 .missing
    let mut found := #[]
    for arg in args do
      found := found ++ (← unknownNames bound arg)
    return found
  | _ => return #[]

/-- The errors of `tac`, without those that only follow from an earlier one. With `recover`, Lean goes on after an error. The
goal and the messages are as before. A limit of time or depth is thrown. -/
def errorsOf (recover : Bool) (tac : Syntax) : TacticM (Array String) := do
  let before ← Tactic.saveState
  Core.resetMessageLog
  -- This does not restore the state, so the messages are still there.
  let thrown : Option Exception ← tryCatchRuntimeEx
    (do withRecover recover (evalTactic tac); return none)
    (fun ex => return some ex)
  let mut errors : Array MessageData := #[]
  for message in (← Core.getMessageLog).toArray do
    if message.severity matches .error then errors := errors.push message.data
  if let some (.error _ message) := thrown then errors := errors.push message
  let mut texts : Array String := #[]
  for message in errors do
    unless message.hasSyntheticSorry do texts := texts.push (← message.toString)
  before.restore
  if let some ex := thrown then
    if ex.isRuntime || texts.isEmpty then throw ex
  return texts

/-- `refuses tac` succeeds if `tac` fails because a term has a wrong type. `refuses "words" tac` succeeds if `tac` fails with an
error that contains the words. A name that does not exist is an error in both forms. The goal does not change. -/
syntax (name := refuses) "refuses " (str)? tacticSeq : tactic

elab_rules : tactic
  | `(tactic| refuses $[$words:str]? $tac:tacticSeq) => withMainContext do
    if let some words := words then
      if words.getString.length < 12 then
        throwError "refuses: these words say too little about the error"
    let unknown ← unknownNames [] tac
    unless unknown.isEmpty do
      throwError "refuses: the refused term has a name that does not exist: {unknown.toList}"
    let expected (error : String) : Bool :=
      match words with
      | some words => error.contains words.getString
      | none => isMismatch error
    for recover in [false, true] do
      let errors ← errorsOf recover tac
      if errors.isEmpty then
        throwError "refuses: Lean accepts this:{indentD tac}"
      if let some other := errors.find? (!expected ·) then
        throwError "refuses: Lean stops for another reason:\n{other}"

/-! `refuses` never changes the goal, and neither does the tactic that it refuses. Mathlib's linter for tactics without effect has to
know both, as it does for `fail_if_success`. The first line is for `refuses` itself, the second for the tactics inside it. -/

allow_unused_tactic Growth1324.Tests.refuses
initialize Mathlib.Linter.UnusedTactic.addIgnoreTacticKind ``Growth1324.Tests.refuses

end Growth1324.Tests
