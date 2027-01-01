import QFT
import Lean.Util.CollectAxioms

#check FourierSchur.Paper.theorem_1_1
#print FourierSchur.Main.Theorem_1_1
#print FourierSchur.GateBounds.Bounds
#print axioms FourierSchur.Paper.theorem_1_1

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  for n in #[``FourierSchur.Paper.theorem_1_1, ``FourierSchur.Main.theorem_1_1,
             ``FourierSchur.Main.paper_instances] do
    for a in (← collectAxioms n) do
      unless allowed.contains a do
        throwError "Unexpected axiom {a} in {n}"
  IO.println "PASS Theorem 1.1 and its two base entry points"
