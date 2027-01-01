import FourierSchur.PulseCircuits.MaskedLatch

-- Pulse Slot Masked Save
section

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
    Function.update (cell x s o u) (topBit n) t = cell x t o u := by
  apply bits_ext (n:=n+2) (m:=1)
  · intro i
    obtain ⟨i,rfl⟩ := (flat (n+1) 1).surjective i
    cases i with
    | inl j =>
      obtain ⟨j,rfl⟩ := (flat n 1).surjective j
      cases j with
      | inl a =>
        have h : left (n+2) 1 (left (n+1) 1 (left n 1 a)) ≠ topBit n :=
          fun e => a.isLt.ne (congrArg Fin.val e)
        change Function.update (cell x s o u) _ _ (left (n+2) 1 (left (n+1) 1 (left n 1 a))) =
          cell x t o u (left (n+2) 1 (left (n+1) 1 (left n 1 a)))
        rw [Function.update_of_ne h]
        simp only [cell,field,join_left]
      | inr a =>
        fin_cases a
        change Function.update (cell x s o u) (topBit n) t (topBit n) = cell x t o u (topBit n)
        rw [Function.update_self,ctop]
    | inr j =>
      fin_cases j
      change Function.update (cell x s o u) (topBit n) t (activeBit n) = cell x t o u (activeBit n)
      rw [Function.update_of_ne (at' n),cactive,cactive]
  · intro j
    fin_cases j
    change Function.update (cell x s o u) (topBit n) t (savedBit n) = cell x t o u (savedBit n)
    rw [Function.update_of_ne (ts n).symm,csaved,csaved]

theorem changeSaved (x : Bits n) (s o u t : Bool) :
    Function.update (cell x s o u) (savedBit n) t = cell x s o t := by
  apply bits_ext (n:=n+2) (m:=1)
  · intro i
    have h : left (n+2) 1 i ≠ savedBit n := fun e => i.isLt.ne (congrArg Fin.val e)
    simp only [Function.update_of_ne h,cell,field,join_left]
  · intro i
    fin_cases i
    change Function.update (cell x s o u) (savedBit n) t (savedBit n) = cell x s o t (savedBit n)
    rw [Function.update_self,csaved]

theorem latch_run (x : Bits n) (s o : Bool) :
    run (latch n) (ket (cell x s o false)) = ket (cell x (o && s) o s) := by
  rw [latch,run_append,run_append,controlledNot_run,csaved,ctop,changeSaved,
    controlledNot_run,csaved,ctop,changeTop,triple_action,ctop,cactive,csaved,changeTop]
  cases s <;> cases o <;> rfl

theorem toggle_run (x : Bits n) (s o u : Bool) :
    run (toggle n) (ket (cell x s o u)) = ket (cell x (s ^^ o) o u) := by
  rw [toggle,controlledNot_run,ctop,cactive,changeTop]

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
