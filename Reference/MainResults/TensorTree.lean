import Reference.MainResults.RecursiveConstruction
import Reference.Recursion.MarketByCapRotor
import Reference.RowOperations.RowCircuitGeneratorInput

-- Recursive Compiler Tensor Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sum the number of live addresses geometrically over actual direct descendants. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6940
noncomputable section
namespace FourierSchur.RecursiveCompiler.TensorLive
open Substitution (Family siteFee portFee bill bill_append sameChild debit_row calls turn split compile circuit volume volume_eq)
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed chain_length chain_width PortAction chain_action)
open InteractionLayerNext.Rows (directed)
open TransformReduction (Machine Box)
open RowRecursionPrint
open RowExtensionPrinter
open AppendInsert (Source restrict key record)
open AppendRoute (path digit digit_val)
open CutWidthProjection (Inputs)
open RectShift (front front_ket)
open Insertion (undo)
variable {L M r d w h k u s v t n m p N A i : ℕ} {δ ε : ℝ}
variable {E F : Cell} {X : Family} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable {Y₀ : Family}
open Substitution (forward body enough here descend total_bound)
open RecursionNode (schedule fourierChildren valid_children)
variable {P g : ℕ}

/-- Encode a natural number for the occurrence summation. Only the length is read. -/
def allowance (q : ℕ) : Family :=
  fun n _ => ⟨_,List.replicate (q*n) (SmallErase.tilt (SmallCycleControl.bits 0))⟩

theorem allowance_length (q n w : ℕ) : (allowance q n w).2.length = q*n := by sorry

theorem invoke (env : Substitution.Selective.Context V T table t K e L m d (α+4))
    (hc : Splice.cheap C c) (h : 10≤c)
    (hy : ∀ i, 2 ≤ i → 2*i ≤ m → Cost T (X i (min d i)).2 (P*i)) :
    Cost T (body T L α X m d).2
      (5185*multiplier C*m*L^(degree e c+2)+volume (allowance P) L m d) := by sorry

theorem tree_cost (h : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → Substitution.Selective.InstalledAt V table t L m)
    (hp : MainPhysical.Digital.row_program V T t K e)
    (hc : Splice.cheap C c) (hx : 10≤c)
    (ha : 0<α) (hl : enough K L j α) (hm : m≤2^j)
    (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L) :
    Cost T (forward T L j α m d).2 (2*(5185*multiplier C*L^(degree e c+2))*m) := by sorry

end FourierSchur.RecursiveCompiler.TensorLive

end
end
