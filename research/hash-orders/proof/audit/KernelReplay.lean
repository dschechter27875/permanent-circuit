import Lean
import Lean.Replay
open Lean
/-- Load only external dependencies into a base environment, then transfer
the proof declarations from the project object files via Lean's own replay API. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root : System.FilePath := args.headD "."
  let modules := (args.drop 1).toArray
  let names := modules.map (fun s => s.toName)
  let mut imports : Array Import := #[{ module := `Init }]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for mod in modules do
    let (data,_) ← readModuleData (root / ((mod.replace "." "/") ++ ".olean"))
    for i in data.imports do
      if !names.contains i.module && !imports.any (fun j => j.module == i.module) then
        imports := imports.push i
    for c in data.constants do
      constants := constants.insert c.name c
  let base ← importModules (imports.push { module := `TestBook }) {}
  let full ← importModules #[{module := `SharpRate}] {}
  let (_, st) := ((CollectAxioms.collect `Permanent.ABP.bothFamilies).run full).run {}
  let (_, st) := ((CollectAxioms.collect `Permanent.ABP.permanentABP).run full).run st
  let (_, st) := ((CollectAxioms.collect `Permanent.Projection.permanentProjection).run full).run st
  constants := constants.filter fun n _ => st.visited.contains n && !base.contains n
  let goals := #[`Permanent.ABP.permanentABP, `Permanent.Projection.permanentProjection,
                 `Permanent.ABP.bothFamilies]
  for g in goals do
    if base.contains g then throw (IO.userError s!"already loaded {g}")
  IO.println s!"Replaying {constants.size} project declarations in combined proof outside TestBook from {modules.size} supplied modules"
  let env ← base.replay constants
  for g in goals do
    unless (env.find? g).any (fun c => c.isTheorem) do
      throw (IO.userError s!"missing {g}")
    IO.println s!"PASS kernel replay of {g}"
