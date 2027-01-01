import Reference.PulseCircuits.MaskedLatch

-- Pulse Slot Masked Save
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two reversible selections on a single occupied or spare letter. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 240000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Masked
open Model Model.Generation Control GridFlagAux
open NandCompiler (ket join zeros left right bits_ext join_left join_right)
open SmallUniform (controlNot controlledNot_run triple triple_action)
open DigitalPulse.Edge DigitalPulse.Edge.Dispatch
open OriginalAlphabet (Hot.rows)
open EffectiveLibraryBits A2TM
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open scoped Classical Matrix
variable {n p w k K l : ℕ}

theorem changeTop (x : Bits n) (s o u t : Bool) :
    Function.update (cell x s o u) (topBit n) t = cell x t o u := by sorry

theorem changeSaved (x : Bits n) (s o u t : Bool) :
    Function.update (cell x s o u) (savedBit n) t = cell x s o t := by sorry

theorem latch_run (x : Bits n) (s o : Bool) :
    run (latch n) (ket (cell x s o false)) = ket (cell x (o && s) o s) := by sorry

theorem toggle_run (x : Bits n) (s o u : Bool) :
    run (toggle n) (ket (cell x s o u)) = ket (cell x (s ^^ o) o u) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
