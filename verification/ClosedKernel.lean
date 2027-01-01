import Lean
import Lean.Replay

/-! Extra kernel check. Take the dependency closure of the named proof targets
directly from compiled declarations. Recheck in a fresh empty environment.
This tool does not trust mathlib as a pre-imported kernel environment. -/
open Lean

def dependencies (ci : ConstantInfo) : Array Name := Id.run do
  let mut a := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then a := a ++ v.getUsedConstants
  match ci with
  | .inductInfo v => return a ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => return a.push v.induct
  | .recInfo v =>
    for r in v.rules do a := (a.push r.ctor) ++ r.rhs.getUsedConstants
    return a ++ v.all.toArray
  | _ => return a

def extract (roots : Array Name) : IO (Std.HashMap Name ConstantInfo) := do
  let source ← importModules #[{module := `Solution}] {}
  let mut work := roots.push `Eq |>.push `Quot
  let mut out : Std.HashMap Name ConstantInfo := {}
  while !work.isEmpty do
    let name := work.back!
    work := work.pop
    if out.contains name then continue
    let some ci := source.find? name | throw (IO.userError s!"Missing {name}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe or partial {name}")
    if let .axiomInfo _ := ci then
      unless #[`propext,`Classical.choice,`Quot.sound].contains name do
        throw (IO.userError s!"Axiom {name}")
      IO.println s!"Dependency axiom {name}"
    out := out.insert name ci
    for dep in dependencies ci do
      unless out.contains dep do work := work.push dep
  return out.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile "verification/comparator.json"))
  let targets := (← IO.ofExcept (json.getObjValAs? (Array String) "theorem_names")).map String.toName
  let closure ← extract targets
  IO.println s!"Kernel replay from empty environment for {closure.size} declarations"
  (← IO.getStdout).flush
  let verified ← (← mkEmptyEnvironment).replay closure
  for n in targets do
    let some (.thmInfo _) := verified.toKernelEnv.find? n
      | throw (IO.userError s!"No theorem {n} after replay")
  IO.println s!"PASS empty-environment Lean kernel replay for {targets.size} named targets and their dependencies"
