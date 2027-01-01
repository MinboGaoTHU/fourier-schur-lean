import Solution
import Lean.Util.CollectAxioms

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let raw ← IO.FS.readFile "verification/comparator.json"
  let json ← IO.ofExcept (Json.parse raw)
  let targets ← IO.ofExcept (json.getObjValAs? (Array String) "theorem_names")
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let output ← IO.FS.Handle.mk "per-target.tsv" .write
  output.putStrLn "theorem\tpropext\tQuot.sound\tClassical.choice"
  for text in targets do
    let n := text.toName
    let some (.thmInfo _) := (← getEnv).find? n | throwError "No theorem {n}"
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
    let cols := allowed.toList.map fun a => if axioms.contains a then "1" else "0"
    output.putStrLn (String.intercalate "\t" (text :: cols))
  output.flush
  IO.println s!"PASS individual axiom reports for {targets.size} theorems"
