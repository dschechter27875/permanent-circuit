import SharpRate
open Lean
set_option maxHeartbeats 10000000
run_cmd do
  let env ← getEnv
  let (_, s) := ((CollectAxioms.collect ``Permanent.ABP.bothFamilies).run env).run {}
  logInfo m!"Full axiom list for bothFamilies: {s.axioms}"
  let mut native := 0
  for name in s.visited do
    if let some c := env.checked.get.find? name then
      if let some e := c.value? (allowOpaque := true) then
        if e.getUsedConstants.contains ``Lean.ofReduceBool then
          native := native + 1
          unless name == `Permanent.Exact.numeric._proof_1 do
            throwError "Unexpected direct native reduction {name}"
          logInfo m!"Direct use of Lean.ofReduceBool: {name} : {c.type}"
  unless native == 1 do throwError "Native check count changed"
  for name in s.axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice, ``Lean.ofReduceBool].contains name do
      throwError "Unexpected axiom {name}"

