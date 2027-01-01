import FourierSchur.PulseCircuits.MaskedLinkLetter

-- Pulse Slot Masked Link Code
section

/-! The transposed data bits are the physical letter at the enlarged group count. -/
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

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

open BinaryQFT (number number_injective)
open PulseGrid (address_number number_fin)
open OriginalAlphabet.VacuumGrid (number_rename)

def resize (p w : ℕ) : Fin (p+w+2) ≃ Fin (p+1+w+1) := finCongr (by omega)

theorem field_number (x : Bits n) (s : Bool) :
    number (field x s) = number x + 2^n*s.toNat := by
  change number (pack (flat n 1) (fun _ => s) x) = _
  rw [MPSCoordinates.number_pair,BinaryQFT.number_cons]
  simp [BinaryQFT.number]

theorem at_item (s o : Bool) (i : Fin (2^p)) (j : Fin (2^w)) :
    Ma.atLetter (item o (char s i j)) ∘ resize p w = pair (payload i j) o s := by
  rw [char_item]
  apply number_injective
  have h : number (Ma.atLetter (char s (group o i) j)) = (char s (group o i) j).val :=
    (number_rename (Variable.letter_width (p+1) w).symm (code _)).trans (number_fin _)
  rw [resize,number_rename,h,pair,field_number,field_number,payload,address_number]
  change j.val+2^w*(group o i).val+2^(p+1)*2^w*s.toNat =
    j.val+2^w*i.val+2^(p+w)*o.toNat+2^(p+w+1)*s.toNat
  rw [group_value,pow_add,pow_succ,pow_succ,pow_add]
  ring

theorem assembled (x : Initial p w K) (i : Fin K) :
    run (rotate (p+w)) (ket (lane x i)) =
      ket (Ma.atLetter (source x i) ∘ resize p w) := by
  change run (rotate (p+w)) (ket (field (code (x.2 i) ∘ low p w) (x.1 i))) =
    ket (Ma.atLetter (item (x.1 i) (x.2 i)) ∘ resize p w)
  obtain ⟨s,h,j,he⟩ := represented (x.2 i)
  erw [he,lane_char,at_item]
  exact rotated _ _ _

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Link Layout
section

/-! The low-to-high packed words consumed by the actual grouped loader. Only the width equality requires a cast. -/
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

open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (read read_at state_at)
open BitCircuit (width code Encoding)
open OriginalAlphabet.PulseAddress (guard_uniform)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open OriginalAlphabet.ClockLift (Stripe.merge Stripe.joined)
variable {N P W S : ℕ → ℕ} {A E : ℕ → Bool}

open OriginalAlphabet (dataSize dataWires pairIndex pairIndex_left pairIndex_right letterIndex)
open OriginalAlphabet (letterIndex_val)
open OriginalAlphabet.ClockLift

namespace Link
open PulseRoute (outer inner mask Source body)
open OriginalAlphabet.Unpack (raw plain)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)

def matchWidth (K p w : ℕ) :
    Fin ((K+K)*(p+w+2)) ≃ Fin (raw K (p+1) w + raw K (p+1) w) :=
  finCongr (by unfold raw; ring)

def out (x : Pair p w K) := join (OriginalAlphabet.Unpack.plain (source x.1)) (OriginalAlphabet.Unpack.plain (source x.2))
def packed (x : Pair p w K) := out x ∘ matchWidth K p w

theorem match_left (i : Fin K) (j : Fin (p+w+2)) :
    matchWidth K p w (OriginalAlphabet.Hot.rows (K+K) (p+w+2) ⟨left K K i,j⟩) =
    left _ (raw K (p+1) w) (OriginalAlphabet.Hot.rows K (p+1+w+1) ⟨i,resize p w j⟩) := by
  apply Fin.ext
  change j.val+(p+w+2)*i.val = j.val+(p+1+w+1)*i.val
  ring

theorem match_right (i : Fin K) (j : Fin (p+w+2)) :
    matchWidth K p w (OriginalAlphabet.Hot.rows (K+K) (p+w+2) ⟨right K K i,j⟩) =
    right (raw K (p+1) w) _ (OriginalAlphabet.Hot.rows K (p+1+w+1) ⟨i,resize p w j⟩) := by
  apply Fin.ext
  change j.val + (p+w+2)*(K+i.val) = K*(p+1+w+1)+(j.val+(p+1+w+1)*i.val)
  ring

theorem get_left (x : Pair p w K) (i : Fin K) :
    GridTensorCore.read (OriginalAlphabet.Hot.rows (K+K) (p+w+2)) (packed x) (left K K i) =
    Ma.atLetter (source x.1 i) ∘ resize p w := by
  funext j
  erw [read_at,packed,Function.comp_apply,match_left,out,join_left]
  exact congrFun (Ma.atLetter_read (source x.1) i) (resize p w j)

theorem get_right (x : Pair p w K) (i : Fin K) :
    GridTensorCore.read (OriginalAlphabet.Hot.rows (K+K) (p+w+2)) (packed x) (right K K i) =
    Ma.atLetter (source x.2 i) ∘ resize p w := by
  funext j
  erw [read_at,packed,Function.comp_apply,match_right,out,join_right]
  exact congrFun (Ma.atLetter_read (source x.2) i) (resize p w j)

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
