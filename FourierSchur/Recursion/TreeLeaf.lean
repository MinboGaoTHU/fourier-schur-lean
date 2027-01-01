import FourierSchur.Recursion.TreeStart

-- Recursive Compiler Tree Leaf
section

/-! Bind the direct leaf at its actual position in the generated tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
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
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem leaf_ok (hq : Site.leaf s w ∈ RecursionNode.program L m d) :
    Sound (joinBank table (L^2)) L m D (peak L m d e) α [.leaf s w]
      (Splice.leaf (job L (min m (s*w)) s w ⌈α⌉₊ 0)) s w := by
  have hu : usable L m d := (usable_iff ..).mpr
    ⟨env.large,env.positive,env.narrow,env.finite⟩
  have hl := env.large
  have v := (RecursionNode.schedule (by omega : 4≤L) env.positive env.narrow env.finite).1 _ hq
  have a := (RecursionNode.geometry _ v).2.2.2.2
  obtain ⟨hd,he,hf⟩ := Splice.leaf_case pr.cheap pr.exponent hu env.bounded
    (Branch.clocks env).2.1 hq ⌈α⌉₊ 0
  refine ⟨?_,by omega,tolerance α L,(Real.exp_pos _).le,?_,he⟩
  · apply relaxation (Paid.gates _ _ _)
    · refine hf.trans ?_
      rw [bill,load_one,Site.cap,mul_comm (Splice.baseFee C),Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ pr.leaf).trans (Nat.le_add_right _ _)
    · omega
  · have g : 0≤gap α L := (Real.exp_pos _).le
    exact (Branch.local_error α L).trans ((by linarith : gap α L ≤ 8*gap α L).trans
      (allowance_one a _ _))

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Error
section

/-! The same additive exponent reserve suffices for every recursion depth and every promised width. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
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
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

theorem margin (hL : 100≤L) : (41480:ℝ) ≤ Real.exp L := by
  have p : (2:ℝ)≤Real.exp 1 := Real.exp_one_gt_d9.le.trans' (by norm_num)
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) p 16
  rw [← Real.exp_nat_mul] at h
  have l : 100≤(L:ℝ) := by exact_mod_cast hL
  exact le_trans (by norm_num : (41480:ℝ)≤2^16) (h.trans (Real.exp_le_exp.mpr (by norm_num;linarith)))

theorem reserve (hL : 100≤L) (hm : (m:ℝ)≤Real.exp L)
    (h : load m xs ≤ RecursionNode.factor L*m) (α : ℝ) :
    fee L m (α+4) xs ≤ gap α L := by
  have l : (L:ℝ)≤Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  have b : (load m xs:ℝ) ≤ 5185*(L:ℝ)^2*m := by
    unfold RecursionNode.factor at h
    exact_mod_cast h
  have q : 8*(load m xs:ℝ) ≤ Real.exp (4*L) := by
    calc
      _ ≤ 41480*(L:ℝ)^2*m := by linarith
      _ ≤ Real.exp L * Real.exp L ^ 2 * Real.exp L := by
        have := margin hL
        gcongr
      _ = _ := by
        rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
        congr 1
        push_cast
        ring
  unfold fee gap
  rw [← mul_assoc,mul_comm (load m xs:ℝ) 8]
  refine (mul_le_mul_of_nonneg_right q (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Pay
section

/-! The branch gate and tensor accounts concatenate the upper tree, the extension and the lower tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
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
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem split_paid (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Issued (joinBank table (L^2)) L m D (peak L m d e) xs E)
    (b : Issued (joinBank table (L^2)) L m D (peak L m d e) ys F) :
    Issued (joinBank table (L^2)) L m D (peak L m d e)
      (xs++[.extend u s w]++ys) (split T L m s w u E F) := by
  have g := Branch.payment env (E:=E) (F:=F) x (min_le_left ..) hw a b
  have h := row_bill pr (min m (s*w))
  refine relaxation g.1 ?_ ?_
  · rw [bill_append,bill_append]
    have f : bill L m D [.extend u s w] =
        min m (s*w)*D + Branch.calls L (min m (s*w)) u w := by
      rw [bill,row_load,Branch.debit_row]
    rw [f]
    omega
  · rw [RecursionNode.load_append,RecursionNode.load_append,row_load,Nat.add_mul,Nat.add_mul]
    omega

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Port
section

/-! Retain the global peak across a flip even when the child's local capacity is smaller. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Tree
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
variable {E F : Cell} {X : Type} {U V T : Machine} {f g a b : ℕ → ℕ}
open Stage (pairSize)
open Visits (rows)
open InteractionLayerNext.Order (output)
open Direct (Enc)
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (Setup debit unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}

open Splice (orient portFee siteFee)
open Strict.UniformStop (bothWays)
open Permutation (device)

theorem peak_mono (h : M≤m) : peak L M d e ≤ peak L m d e := by
  unfold peak
  gcongr

variable (env : Setup V T table t K e L m d α)
include env

theorem flip (x : RowHalvingScale.Input L M s w) (y : RowHalvingScale.Input L M w s)
    (hw : w≤d) (hs : s≤w) (hm : M≤m)
    (he : Enc E M w s (by have := (RowHalvingScale.data y).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 j k (peak L m d e)) :
    let z := orient T (job L M s w ⌈α⌉₊ 0) E
    Enc z M s w (by have := (RowHalvingScale.data x).2.2.1;omega) (δ+gap α L+gap α L) ∧
    bothWays (joinBank table (L^2)) z (j+siteFee L M s w e)
      (k+2*(M*unitCost e L)) (peak L m d e) := by
  have a := hw.trans env.narrow
  have h₁ := (RowHalvingScale.data x).2.2.1
  have h₂ := (RowHalvingScale.data y).2.2.1
  obtain ⟨f,p⟩ := Splice.site_port env.printed env.ordered env.loaded env.accuracy (B:=2) (by norm_num)
    (Branch.area env (hs.trans a) a) env.clock x hw 0
  obtain ⟨g,q⟩ := Splice.site_port env.printed env.ordered env.loaded env.accuracy (B:=2) (by norm_num)
    (Branch.area env a (hs.trans a)) env.clock y (hs.trans hw) 0
  dsimp only [orient]
  rw [SignedTransposition.exchanged_job]
  refine ⟨SignedTransposition.steps_port L s w ⌈α⌉₊ 0 h₁ h₂ (e:=E)
    (a:=Permutation.device T (job L M w s ⌈α⌉₊ 0)) (b:=Permutation.device T (job L M s w ⌈α⌉₊ 0))
    he (fun z => (g z).1) (fun z => (f z).1),?_⟩
  have u := Splice.steps_paid (E:=E) (P:=Permutation.device T (job L M w s ⌈α⌉₊ 0))
    (Q:=Permutation.device T (job L M s w ⌈α⌉₊ 0)) L s w ⌈α⌉₊ 0 M hp
      (Splice.raise_peak q (peak_mono hm)) (Splice.raise_peak p (peak_mono hm))
  apply Permutation.price u
  · unfold siteFee;omega
  · unfold unitCost;omega

end FourierSchur.RecursiveCompiler.Tree

end
end
