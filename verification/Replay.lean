import Lean
import Lean.Replay
import Comparator

/-! Local verification using the vendored Comparator library on compiled modules.
Read the challenge and solution separately. Recheck the entire manuscript
proof layer in one kernel replay, as in LeanChecker.replayFromImports. This
is distinct from the standalone lean4export check from the empty environment. -/
open Lean

def isLocal (n : Name) : Bool :=
  (`FourierSchur).isPrefixOf n || (`Reference).isPrefixOf n || (`Vendor).isPrefixOf n ||
  n == `Challenge || n == `Solution

abbrev Constants := Std.HashMap Name ConstantInfo

structure Scope where
  ext : NameSet := {}
  seen : NameSet := {}
  decls : Constants := {}

def readScope (roots : Array Name) : IO Scope := do
  let mut todo := roots
  let mut ctx : Scope := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if ctx.seen.contains name then continue
    if !isLocal name then
      ctx := {ctx with ext := ctx.ext.insert name}
      continue
    let (data, _) ← readModuleData (← findOLean name)
    if data.isModule then throw (IO.userError s!"Expected ordinary import module {name}")
    let mut decls := ctx.decls
    for c in data.constants do
      if let some v := decls[c.name]? then
        unless v == c do throw (IO.userError s!"Conflicting declarations {c.name}")
      decls := decls.insert c.name c
    ctx := {ctx with seen := ctx.seen.insert name, decls}
    todo := todo ++ data.imports.map (·.module)
  return ctx

def mergeScope (base fresh : Constants) : IO Constants := do
  let mut out := base
  for (n,v) in fresh do
    if let some old := out[n]? then
      unless old == v do throw (IO.userError s!"Unexpected override {n}")
    out := out.insert n v
  return out

def compareFiles (file : String) (challenge solution : Export.ExportedEnv)
    (sample : Bool := false) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile ("verification/"++file++".json")))
  let names := (← IO.ofExcept (json.getObjValAs? (Array String) "theorem_names")).map String.toName
  let names ← if sample then do
      let selected := names.filter (fun n => solution.constMap.contains n)
      unless selected.size == 1470 && selected.contains `FourierSchur.NineQuarters.nine_quarters do
        throw (IO.userError "Unexpected sample target set")
      pure selected
    else pure names
  let legal := #[``propext, ``Quot.sound, ``Classical.choice]
  let prim := #[``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div,
    ``Nat.mod, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft,
    ``Nat.shiftRight, ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce]
  IO.ofExcept (Comparator.compareAt challenge solution (names ++ legal) #[] prim)
  IO.ofExcept (Comparator.checkAxioms solution names #[] legal)
  IO.println s!"PASS {file} Comparator.compareAt and Comparator.checkAxioms for {names.size} targets"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let sample := args == ["sample"]
  unless sample || args.isEmpty do throw (IO.userError "Expected no arguments or sample")
  let topics := #[`Foundations.CircuitModel, `Foundations.MatrixMultiplication,
    `MatrixMultiplication.RationalRank, `Fourier.CosetCircuits, `HarmonicAnalysis.HermiteState]
  let sol ← readScope (if sample then topics.map (fun m => `FourierSchur ++ m) else #[`Solution])
  let ref ← readScope (if sample then topics.map (fun m => `Reference ++ m) else #[`Challenge])
  for n in sol.seen.toList do
    unless n == `Solution || (`Vendor).isPrefixOf n || (`FourierSchur).isPrefixOf n do
      throw (IO.userError s!"Invalid solution import {n}")
  for n in ref.seen.toList do
    unless n == `Challenge || (`Vendor).isPrefixOf n || (`Reference).isPrefixOf n do
      throw (IO.userError s!"Invalid challenge import {n}")
  let old := sol.ext.toList ++ ref.ext.toList
  let base ← importModules (old.eraseDups.toArray.map fun n => {module := n}) {}
  for n in base.header.moduleNames do
    if isLocal n then throw (IO.userError s!"Local dependency in base {n}")
  let env := base.constants.map₁
  let solution : Export.ExportedEnv := ⟨← mergeScope env sol.decls,#[]⟩
  let challenge : Export.ExportedEnv := ⟨← mergeScope env ref.decls,#[]⟩
  if sample then
    compareFiles "comparator" challenge solution true
  else
    compareFiles "endpoints" challenge solution
    compareFiles "obstructions" challenge solution
    compareFiles "comparator" challenge solution
  let mut allThm := #[]
  let mut allDef := #[]
  for (name,info) in sol.decls do
    match info with
    | .axiomInfo _ => throw (IO.userError s!"Axiom in solution: {name}")
    | .thmInfo _ => allThm := allThm.push name
    | .defnInfo _ => allDef := allDef.push name
    | _ => pure ()
  IO.ofExcept (Comparator.checkAxioms solution allThm allDef #[``propext,``Quot.sound,``Classical.choice])
  IO.println s!"PASS axiom traversal from {allThm.size} theorems and {allDef.size} definitions"
  IO.println s!"Replaying {sol.decls.size} declarations over the Lean and mathlib imports"
  (← IO.getStdout).flush
  let checked ← base.replay sol.decls
  for (name,info) in sol.decls do
    if info.isTheorem && (checked.toKernelEnv.find? name).isNone then
      throw (IO.userError s!"Missing theorem after replay {name}")
  IO.println s!"PASS Lean kernel replay of {sol.seen.toList.length} solution modules"
