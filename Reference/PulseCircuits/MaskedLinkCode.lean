import Reference.PulseCircuits.MaskedLinkLetter

-- Pulse Slot Masked Link Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    number (field x s) = number x + 2^n*s.toNat := by sorry

theorem at_item (s o : Bool) (i : Fin (2^p)) (j : Fin (2^w)) :
    Ma.atLetter (item o (char s i j)) ∘ resize p w = pair (payload i j) o s := by sorry

theorem assembled (x : Initial p w K) (i : Fin K) :
    run (rotate (p+w)) (ket (lane x i)) =
      ket (Ma.atLetter (source x i) ∘ resize p w) := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end

-- Pulse Slot Masked Link Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    left _ (raw K (p+1) w) (OriginalAlphabet.Hot.rows K (p+1+w+1) ⟨i,resize p w j⟩) := by sorry

theorem match_right (i : Fin K) (j : Fin (p+w+2)) :
    matchWidth K p w (OriginalAlphabet.Hot.rows (K+K) (p+w+2) ⟨right K K i,j⟩) =
    right (raw K (p+1) w) _ (OriginalAlphabet.Hot.rows K (p+1+w+1) ⟨i,resize p w j⟩) := by sorry

theorem get_left (x : Pair p w K) (i : Fin K) :
    GridTensorCore.read (OriginalAlphabet.Hot.rows (K+K) (p+w+2)) (packed x) (left K K i) =
    Ma.atLetter (source x.1 i) ∘ resize p w := by sorry

theorem get_right (x : Pair p w K) (i : Fin K) :
    GridTensorCore.read (OriginalAlphabet.Hot.rows (K+K) (p+w+2)) (packed x) (right K K i) =
    Ma.atLetter (source x.2 i) ∘ resize p w := by sorry

end Link

end FourierSchur.PulseSlot.Variable.Physical.Masked

end
end
