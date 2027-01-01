import FourierSchur.PulseCircuits.MaskedSave

-- Pulse Slot Masked Dock
section

/-! Use the one-letter printer on the low wires and leave occupancy and saved set untouched. -/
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

open OriginalAlphabet.PulseAddress.Bank (bank run_bank)
open GridTensorCore (read state_at read_at)

def pin (n : ℕ) : Fin (1*n) ≃ Fin n := finCongr (one_mul n)
def dock (n : ℕ) : Layout (n+2) (1*n) 2 :=
  (Equiv.sumCongr (pin n) (Equiv.refl _)).trans (flat n 2)
def flags (o u : Bool) : Bits 2 := field (fun _ : Fin 1 => o) u

theorem docked (x : Bits n) (s o u : Bool) :
    cell x s o u = pack (dock (n+1)) (flags o u) (field x s ∘ pin (n+1)) := by
  apply bits_ext (n:=n+1) (m:=2)
  · intro i
    have h : left (n+1) 2 i = dock (n+1) (.inl ((pin (n+1)).symm i)) := by
      simp only [dock,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.apply_symm_apply]
      rfl
    rw [h,pack_left,Function.comp_apply,Equiv.apply_symm_apply,← h]
    change field (field (field x s) o) u (left (n+2) 1 (left (n+1) 1 i)) = _
    simp only [field,join_left]
  · intro i
    have h : right (n+1) 2 i = dock (n+1) (.inr i) := rfl
    rw [h,pack_right,← h]
    fin_cases i
    · exact cactive x s o u
    · exact csaved x s o u

theorem sorted (x : Bits n) :
    read (OriginalAlphabet.Hot.rows 1 n) (x ∘ pin n) 0 = x := by
  funext i
  rw [read_at,Function.comp_apply]
  congr 1

theorem single (C : Circuit n) (x y : Bits n) :
    run (bank (fun _ : Fin 1 => C)) (ket (x ∘ pin n)) (y ∘ pin n) =
      run C (ket x) y := by
  erw [← OriginalAlphabet.product_ket (OriginalAlphabet.Hot.rows 1 n) (x ∘ pin n),run_bank,state_at,
    Fin.prod_univ_one,sorted,sorted]

def block (p w : ℕ) : Circuit (p+w+3) :=
  place (dock (p+w+1)) (Ma.gates 1 p w true)

theorem block_entry (x y : Bits (p+w)) (s t o v u r : Bool) :
    run (block p w) (ket (cell x s o u)) (cell y t v r) =
      if flags v r = flags o u then
        run (Ma.letter p w true) (ket (field x s)) (field y t) else 0 := by
  erw [block,docked,docked,← split_pack,place_run,split_ket]
  split
  · exact single _ _ _
  · rw [map_zero]; rfl

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
