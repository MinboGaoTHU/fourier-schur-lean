import Reference.Recursion.MarketBroadReal

-- Recursive Compiler Market Broad Node
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space swap implementation of the node step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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

open RowRecursionPrint.Stage (allowance)
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}
open InteractionLayerNext (Installed)
open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)
open Branch (branch branch_print Valid encode up_pos prepare prepare_charge ordinaryCost)
open Splice (gap peak)
open MainPhysical (joinBank)
variable {table : ℕ → ℕ → ℕ → Library}

open Branch (unitCost base ordinary_bound)
variable (env : Context V T table t K e L m d α)
include env

theorem internal (hX : complete X (tolerance α L/8)) (x : Input L M u s w) (h : M≤m) (hδ : 0≤δ) (hη : 0≤η) :
    let v := width M u w
    let p := RowRecursionPrice.rows L u s
    let hu : 1≤u := (by obtain ⟨a,b,_⟩ := RowRecursionPrice.scale x;omega)
    let hp : 1≤p := (by have g := (RowRecursionPrice.dimensions x).2.1; have := x.extend; unfold p;omega)
    Enc E (RowRecursionChild.cap M u w) u w hu δ →
    Enc F (RowRecursionChild.cap M p v) p v hp η →
    Enc (fork X T M u w (pack (L^2) L M u s w) E F) M s w (by have := x.extend;omega)
      (δ+(6*tolerance α L+tolerance α L+η)) := by sorry

theorem payment (X : Family) (x : Input L M u s w) (h : M≤m) (hw : w≤d)
    (he : Paid (joinBank table (L^2)) E.2 J X₀ (peak L m d e))
    (hf : Paid (joinBank table (L^2)) F.2 j Y (peak L m d e)) :
    let z := pack (L^2) L M u s w
    Strict.UniformStop.bothWays (joinBank table (L^2)) (fork X T M u w z E F)
      (J+j+Branch.base*(M*unitCost e L)+calls X L M u w)
      (X₀+Y+4*(M*unitCost e L)) (peak L m d e) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Costs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space swap implementation of the costs step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable (env : Context V T table t K e L m d α) (pr : Rate C c e L D)
include pr
include env

theorem leaf_ok (hq : Site.leaf s w ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α [.leaf s w]
      (Splice.leaf (job L (min m (s*w)) s w ⌈α⌉₊ 0)) s w := by sorry

theorem split_paid (hc : sameChild X d) (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Issued X (joinBank table (L^2)) L m D (peak L m d e) xs E)
    (b : Issued X (joinBank table (L^2)) L m D (peak L m d e) ys F) :
    Issued X (joinBank table (L^2)) L m D (peak L m d e)
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Induct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space swap implementation of the induct step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable (env : Context V T table t K e L m d α) (pr : Rate C c e L D)
  (hX : complete X (tolerance α L/8) ∧ complete X (tolerance ⌈α⌉₊ L/8) ∧ sameChild X d)
include env hX

theorem flip (x : RowHalvingScale.Input L M s w) (y : RowHalvingScale.Input L M w s)
    (hw : w≤d) (hs : s≤w) (hm : M≤m)
    (he : Enc E M w s (by have := (RowHalvingScale.data y).2.2.1;omega) δ)
    (hp : Paid (joinBank table (L^2)) E.2 j k (peak L m d e)) :
    let z := orient X T (job L M s w ⌈α⌉₊ 0) E
    Enc z M s w (by have := (RowHalvingScale.data x).2.2.1;omega) (δ+gap α L+gap α L) ∧
    bothWays (joinBank table (L^2)) z (j+siteFee X L M s w e)
      (k+2*(M*unitCost e L)) (peak L m d e) := by sorry

include pr

theorem split_ok (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Sound X (joinBank table (L^2)) L m D (peak L m d e) α xs E u w)
    (b : Sound X (joinBank table (L^2)) L m D (peak L m d e) α ys F
      (RowRecursionPrice.rows L u s) (width (min m (s*w)) u w)) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α
      (xs++[.extend u s w]++ys) (split X T L m s w u E F) s w := by sorry

theorem turn_ok (hv : ∀ q ∈ convertPair s w, Site.Valid L m d q)
    (ha : Sound X (joinBank table (L^2)) L m D (peak L m d e) α xs E (max s w) (min s w)) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α (xs++convertPair s w)
      (turn X T L m ⌈α⌉₊ s w E) s w := by sorry

theorem induction_tree (plan : Plan (L^5) m d j s v B)
    (mem : ∀ q ∈ sites L m j s v, q ∈ RecursionNode.program L m d) :
    Sound X (joinBank table (L^2)) L m D (peak L m d e) α (sites L m j s v)
      (compile X T L m ⌈α⌉₊ j s v) s v := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space swap implementation of the root step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable (env : Context V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem small_root (h : m ≤ (L^5)^4) :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by sorry

variable (hX : complete X (tolerance α L/8) ∧ complete X (tolerance ⌈α⌉₊ L/8) ∧ sameChild X d)
include hX

theorem large_root (h : (L^5)^4 < m) :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by sorry

theorem root :
    Result X (joinBank table (L^2)) L m d D (peak L m d e) α (circuit X T L m d ⌈α⌉₊) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Invoke
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space swap implementation of the invoke step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open RecursionNode (fourierChildren requestList schedule valid_children)
open Direct.Explicit

theorem supply (env : Context V T table t K e L m d (α+4)) (ha : 0<α)
    (hX : supplied X m d (gap (α+9) L)) :
    complete (insert L m d X) (tolerance (α+4) L/8) ∧
      complete (insert L m d X) (tolerance ⌈α+4⌉₊ L/8) ∧ sameChild (insert L m d X) d := by sorry

theorem invoke (env : Context V T table t K e L m d (α+4)) (ha : 0<α)
    (hc : Splice.cheap C c) (h : 10≤c) (hX : supplied X m d (gap (α+9) L)) :
    charge X T table e (5185*multiplier C) (degree e c+2) L m d α := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end

-- Recursive Compiler Market Broad Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full-space swap implementation of the device step of recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Broad
open MainSwap.Wide (Pool Raw)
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
open RowExtension (Paid)
open QueryPhysical (Library)
open RowRecursionPrice (delta width tolerance)
open RecursionNode (Site sites load convertPair)
open RecursionNodePrint (usable usable_iff)
open PermutationNetwork (job)
open MainPhysical (joinBank)
open Encoding (Plan up)
open Splice (gap peak)
open Branch (unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

variable {P g : ℕ}

theorem install {K' : ℕ} (hk : K' ≤ K) (h : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → InstalledAt V table t L m) (hp : Printed T ∧ Raw V T t K' e)
    (hc : Splice.cheap C c) (hl : 10≤c) :
    Device T table K e (5185*multiplier C) (degree e c+2) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Broad

end
end
