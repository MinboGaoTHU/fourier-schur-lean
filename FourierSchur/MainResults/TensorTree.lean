import FourierSchur.MainResults.RecursiveConstruction
import FourierSchur.Recursion.MarketByCapRotor
import FourierSchur.RowOperations.RowCircuitGeneratorInput

-- Recursive Compiler Tensor Tree
section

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

theorem allowance_length (q n w : ℕ) : (allowance q n w).2.length = q*n :=
  List.length_replicate

theorem invoke (env : Substitution.Selective.Context V T table t K e L m d (α+4))
    (hc : Splice.cheap C c) (h : 10≤c)
    (hy : ∀ i, 2 ≤ i → 2*i ≤ m → Cost T (X i (min d i)).2 (P*i)) :
    Cost T (body T L α X m d).2
      (5185*multiplier C*m*L^(degree e c+2)+volume (allowance P) L m d) := by
  have hl := env.large
  have hX : Costs T (Substitution.insert L m d X) (Substitution.insert L m d (allowance P)) := by
    intro n v
    by_cases he : Substitution.active m d n v
    · rw [Substitution.insert,Substitution.insert,if_pos he,if_pos he,allowance_length]
      exact hy n he.1 he.2.1
    · rw [Substitution.insert,Substitution.insert,if_neg he,if_neg he]
      exact Cost.gates T _
  have pr := rate hc h (by omega : 1≤L) e
  have f := root env pr ⟨hX,Substitution.common L m d (allowance P)⟩
  have z := (schedule (by omega : 4≤L) env.positive env.narrow env.finite).2
  apply f.relax
  rw [volume_eq hl env.positive env.narrow env.finite]
  exact Nat.add_le_add_right (sum_bound z e c C) _

theorem tree_cost (h : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → Substitution.Selective.InstalledAt V table t L m)
    (hp : MainPhysical.Digital.row_program V T t K e)
    (hc : Splice.cheap C c) (hx : 10≤c)
    (ha : 0<α) (hl : enough K L j α) (hm : m≤2^j)
    (hd : 1≤d) (hw : d≤m) (he : (m:ℝ)≤Real.exp L) :
    Cost T (forward T L j α m d).2 (2*(5185*multiplier C*L^(degree e c+2))*m) := by
  induction j generalizing α m d with
  | zero =>
    rw [pow_zero] at hm
    apply (Cost.gates T _).relax
    change (Direct.Explicit.Binary.callAt (L^2) m).2.length ≤ _
    rw [Splice.tiny_length (by omega)]
    exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (here hl ha)
    have env : Substitution.Selective.Context V T table t K e L m d (α+4) :=
      ⟨hp.1,hp.2.1,(by
        intro M hM D hd
        exact h h₁ (Permutation.stages h₂).1 hd ((Nat.cast_le.mpr hM).trans he) D hd),h₁,hd,hw,Tree.bounded he,he,by linarith,h₂⟩
    let A := 5185*multiplier C*L^(degree e c+2)
    have f := invoke (X:=forward T L j (α+9)) (P:=2*A) env hc hx (by
      intro i hi hn
      exact ih (by linarith : 0<α+9) (descend hl) (by rw [pow_succ] at hm;omega)
        (le_min hd (by omega)) (min_le_right _ _) ((Nat.cast_le.mpr (by omega : i≤m)).trans he))
    obtain ⟨_,_,_,hs⟩ := valid_children h₁ hd hw env.finite
    have total : volume (allowance (2*A)) L m d * 2 ≤ 2*A*m := by
      refine total_bound (s:=2*A) ?_ hs
      intro x _
      exact (allowance_length _ _ _).le
    apply (Cost.direction (x:=body T L α (forward T L j (α+9)) m d) f true).relax
    rw [show 5185*multiplier C*m*L^(degree e c+2) = A*m by unfold A; ring]
    change A*m+_≤2*A*m
    rw [mul_assoc 2 A m] at total ⊢
    omega

end FourierSchur.RecursiveCompiler.TensorLive

end
end
