import Lean

/-! Replay the actual compiled module contents with the Lean kernel.
Each module is checked in a fresh environment containing only its imports;
this preserves private name scopes. This file is a driver, never imported
by the proof library. The withImportModules callback returns only counts
and does not retain references to objects in unmapped regions. -/
open Lean

unsafe def checkModule (md : ModuleData) : IO (Nat × Nat × Nat) :=
  withImportModules md.imports {} fun deps => do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    let mut skipped := 0
    let mut thms := 0
    for ci in md.constants do
      let n := ci.name
      if deps.constants.contains n then continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"new axiom: {n}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw (IO.userError s!"hole: {n}")
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      if let .thmInfo _ := ci then thms := thms + 1
      decls := decls.insert n ci
    let checked ← deps.replay decls
    for (n,_) in decls do
      unless checked.constants.contains n do throw (IO.userError s!"missing declaration: {n}")
    return (decls.size,thms,skipped)

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `Balance_Game}] {}
  let mut mods := 0
  let mut decls := 0
  let mut thms := 0
  let mut skipped := 0
  for m in project.header.moduleNames, md in project.header.moduleData do
    unless (`Balance_Game).isPrefixOf m do continue
    let (n,k,s) ← checkModule md
    IO.println s!"Replayed {m}: {n} safe declarations"
    mods := mods+1
    decls := decls+n
    thms := thms+k
    skipped := skipped+s
  unless mods > 0 && thms > 0 do throw (IO.userError "no project theorems found")
  IO.println s!"Kernel replay OK: {mods} modules, {decls} safe declarations ({thms} theorem declarations including generated helpers); skipped {skipped} unsafe/partial compiler declarations."
