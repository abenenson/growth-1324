module

public import Lean

public section

/-! The kernel checks the declarations of one compiled module again.

    lake env lean --run scripts/ReplayOne.lean Growth1324.Upper.Bound

This runs `replayFromImports` of the program `leanchecker`, which belongs to Lean, for exactly the module that is named.
The program itself takes all modules whose names begin with the given one into one process, and with more than one module
this process crashes in Lean 4.36.0. The function is taken from the compiled file of `LeanChecker` in the toolchain.
An `import` of that file is not possible here, because it has a `main` of its own. -/

open Lean

unsafe def main (names : List String) : IO UInt32 := do
  let [name] := names | throw <| IO.userError "give the name of one module"
  initSearchPath (← findSysroot)
  let checker ← importModules #[{ module := `LeanChecker }] {}
  let some found := checker.find? `replayFromImports | throw <| IO.userError "LeanChecker has no replayFromImports"
  unless found.type == .forallE `module (mkConst ``Name) (mkApp (mkConst ``IO) (mkConst ``Unit)) .default do
    throw <| IO.userError s!"replayFromImports has another type: {found.type}"
  let replay ← IO.ofExcept <| checker.evalConst (Name → IO Unit) {} `replayFromImports (checkMeta := false)
  replay name.toName
  IO.println s!"accepted {name}"
  return 0
