import Family
open Lean
set_option maxHeartbeats 10000000
run_cmd do
  let env ← getEnv
  let (_, s) := ((CollectAxioms.collect ``Permanent.Gates.permanentFamily).run env).run {}
  logInfo m!"Full axiom list for permanentFamily: {s.axioms}"
  for name in s.visited do
    if let some c := env.checked.get.find? name then
      if let some e := c.value? (allowOpaque := true) then
        if e.getUsedConstants.contains ``Lean.ofReduceBool then
          logInfo m!"Direct use of Lean.ofReduceBool: {name} : {c.type}"
  for name in s.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice, ``Lean.ofReduceBool].contains name do
      throwError "Unexpected axiom {name}"

