import Reference.Recursion.MarketByCapRotor
import Reference.ExteriorPowers.ExteriorFlowClockedError

-- Recursive Compiler Market By Cap Induct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recursive substitution for the two orientations and all cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Header
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Write the actual output width and widen slot descriptions without changing their indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (natural valid eps padding padding_size padding_run cost)
open SmallCycleControl (registers)
open SchurSlice (W)
open Recursion (weight)
open TMList (Rows)
open SKInput (Slot description)
variable {x : Instance} {M₀ : Instance → Box} {plan : Instance → List ℕ}
open Polynomial (X eval_X)
open Roll (Feeds)
open RowCircuitGenerator (largest largest_fast)

theorem header_output (ht : Printed T)
    (hp : Writes RowCircuitGenerator.cost (query params) (fun q => code (Rows.mk (plan q.1))))
    (h : ∀ x, Feeds T (plan x) 0 (M₀ x)) :
    Writes RowCircuitGenerator.cost (query params) (fun q => unsigned (span M₀ q.1)) := by sorry

theorem widened {xs : List ℕ} (h : Feeds T xs 0 E) {k : ℕ} (hw : E.1 ≤ k)
    (p : ℕ) (S : ∀ i, List (Slot (T i).1))
    (hS : ∀ i, (S i).map Slot.g = (T i).2) :
    Stream p (widen hw E.2) (RowCircuitGenerator.body (Rows.mk (xs.map fun i => description (S i) p))) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market Public
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary interface for all widths, with constants valid also at exponent zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (natural valid eps padding padding_size padding_run cost)
open SmallCycleControl (registers)
open SchurSlice (W)
open Recursion (weight)
open TMList (Rows)
open SKInput (Slot description)
variable {x : Instance} {M₀ : Instance → Box} {plan : Instance → List ℕ}
open RowCircuitGenerator (clock factor logSize)
variable {z : ℝ}

theorem release_cost (hp : 0≤z) (hx : valid x) (j U : ℕ)
    (h : ((M₀ x).2.length:ℝ) ≤ weight z x.1 x.2.1 * (clock U x:ℝ)^j) :
    ((release M₀ x).length:ℝ) ≤ weight z x.1 x.2.1 *
      ((2+factor U^j)*logSize x^(j:ℝ)) := by sorry

theorem width_result (hp : 0≤z) (hu : Uniform params (span M₀) (release M₀))
    (j U : ℕ) (hj : 0<j)
    (h : ∀ x, valid x → accepts (M₀ x) x.1 (RowCircuitGenerator.width x) (eps x) ∧
      ((M₀ x).2.length:ℝ) ≤ weight z x.1 x.2.1 * (clock U x:ℝ)^j) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ FourierSchur.Uniform.generated (GateBounds.narrow Main.data)
      (fun n v => 2≤n ∧ 1≤v) (weight z) C c := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Close the root and charge every requested occurrence in the complete tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary uniform generator for the physical public circuit, charging the traversal once. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution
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
open Branch (Setup unitCost)
variable {lib : Library} {H α η : ℝ} {t₀ e G R K C c D j ℓ B : ℕ}
variable {table : ℕ → ℕ → ℕ → Library} {xs ys : List Site}
open Tree (Rate fee fee_append allowance_one load_one row_load turn_load turn_error
  row_bill perm_tensor perm_cost peak_mono direct_inverse Inverse action sum_bound reserve rate
  multiplier degree)
open Strict.UniformStop (bothWays)
open RowRecursionPrice (tolerance)

open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (natural valid eps padding padding_size padding_run cost)
open SmallCycleControl (registers)
open SchurSlice (W)
open Recursion (weight)
open TMList (Rows)
open SKInput (Slot description)
variable {x : Instance} {M₀ : Instance → Box} {plan : Instance → List ℕ}
open Polynomial (X eval_X)
open Roll (Feeds)
open RowCircuitGenerator (body body_fast)

theorem release_print (ht : Printed T)
    (hp : Writes RowCircuitGenerator.cost (query params) (fun q => code (Rows.mk (plan q.1))))
    (h : ∀ x, Feeds T (plan x) 0 (M₀ x)) :
    Uniform params (span M₀) (release M₀) := by sorry

end FourierSchur.RecursiveCompiler.Substitution

end
end

-- Recursive Compiler Market By Cap Invoke
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The selected banks give the same error and resource bounds at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market By Cap Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform row printer and square constrained tickets suffice for full recursive substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Substitution.Selective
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

theorem install {K' : ℕ} (hk : K' ≤ K) (h : ∀ {L m : ℕ}, 100≤L → K≤L^2 → 1≤m → (m:ℝ)≤Real.exp L → InstalledAt V table t L m) (hp : MainPhysical.Digital.row_program V T t K' e)
    (hc : Splice.cheap C c) (hl : 10≤c) :
    Device T table K e (5185*multiplier C) (degree e c+2) := by sorry

end FourierSchur.RecursiveCompiler.Substitution.Selective

end
end

-- Recursive Compiler Market Broad Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extract row actions and gate fees independently of the number of unused wires. -/
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainPhysical.Ports.Broad
open Model QueryPhysical InteractionLayerNext
open InteractionLayerNext.Rows
open RowRecursionPrice (Change Input changes deformation tolerance delta)
open RowHalvingScale (Bounded)
open TransformReduction (Machine)
open scoped Classical
variable {V T : Machine} {v : Σ n, Circuit n} {lib : Library}
    {t N₀ N e L M u s w D d B R G : ℕ} {hd : 1 ≤ d}
    {H A ε θ δ : ℝ} {l : List ℕ}

open MainSwap.Wide (Pool Raw)

theorem occurrence (hT : Raw V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ)
    (c : Change) (hc : c ∈ changes L M u s w) :
    ∃ l, MainSwap.Wide.Trace V lib (MainSwap.Wide.extra V N M (s+w)) N M c.alphabet (s+w) (M*N^e)
        (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (T (key N L M u s w c)) l ∧
      ∀ hd : 1 ≤ c.alphabet, acts (T (key N L M u s w c)) M c.alphabet c.limit hd
        (Real.exp (-Real.pi * deformation L u)) (tolerance A L) := by sorry

open RowExtension (Paid)

def Entry (lib : Library) (M B : ℕ) (H θ ε : ℝ) (c : Change) (v : Σ n, Circuit n) : Prop :=
  Paid lib v.2 B B H ∧
  ∀ hd : 1 ≤ c.alphabet, Flow v M c.alphabet c.limit hd θ ε c.inverse

theorem audit (ht : Printed T) (hT : Raw V T t N₀ e) (hn : N₀ ≤ N)
    (h : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ) :
    let B := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let z := pack N L M u s w
    let cs := changes L M u s w
    let wires := [0,1,2,3].map (fun i => execute T i z)
    List.Forall₂ (Entry lib M B H (Real.exp (-Real.pi*deformation L u)) (tolerance A L)) cs wires := by sorry

end FourierSchur.MainPhysical.Ports.Broad

end
end

-- Recursive Compiler Market Broad Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Four physical actions with unrestricted workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Calls.Broad
open Model InteractionLayerNext QueryPhysical
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input delta width retained changes deformation tolerance)
open MainPhysical (Ordered)
open MainPhysical.Ports (Flow Entry)
open TransformReduction (Machine)
variable {V T : Machine} {M d u s w L K t e G R N : ℕ} {c : Σ n, Circuit n}
    {A θ ε δ : ℝ} {lib : Library}

open MainSwap.Wide (Pool Raw)

theorem installed (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ) :
    let z := pack N L M u s w
    Family x T N (tolerance A L) := by sorry

end FourierSchur.RecursiveCompiler.Calls.Broad

end
end

-- Recursive Compiler Market Broad Four
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Four row transcripts without a width debit. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger.Broad
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (Installed Printed)
open InteractionLayerNext.Rows (pack execute)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowRecursionPrice (Input changes)
variable {V T : Machine} {M N G R t K e B L u s w : ℕ} {A H δ : ℝ} {lib : Library}

open MainSwap.Wide (Pool Raw)

def line (lib : Library) (B : ℕ) (H : ℝ) (c : Cell) : Prop :=
  Paid lib c.2 B B H

def four (T : Machine) (lib : Library) (B : ℕ) (H : ℝ) (z : ℕ) :=
  line lib B H (execute T 0 z) ∧ line lib B H (execute T 1 z) ∧
  line lib B H (execute T 2 z) ∧ line lib B H (execute T 3 z)

theorem issue (ht : Printed T) (hT : Raw V T t K e) (hn : K≤N)
    (x : Input L M u s w) (ha : 0<A) (hA : (A+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Pool V lib N M (s+w) G δ) :
    four T lib (M*N^e) (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (pack N L M u s w) := by sorry

end FourierSchur.RecursiveCompiler.Ledger.Broad

end
end

-- Recursive Compiler Market Broad Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical routing charges only data wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger.Broad
open Model QueryPhysical RowExtensionPrinter
open RowExtension (Paid)
open InteractionLayerNext (chain chain_length)
open InteractionLayerNext.Rows (execute pack)
open RowRecursionPrice (Input width retained delta)
open TransformReduction (Machine)
variable {M r d c v B L u s w N : ℕ} {lib : Library} {H : ℝ} {T : Machine}

open MainSwap.Wide (Pool Raw)

theorem tail_pay (hm : 1≤M) (hs : r+c≤2*M) {a b : Cell}
    (ha : line lib B H a) (hb : line lib B H b) :
    Paid lib (Tail.suffix hm hs a b).2 (AppendRoute.fee M+2*B) (2*B) H := by sorry

theorem last_pair (x : Input L M u s w) (h : four T lib B H (pack N L M u s w)) :
    Paid lib (Tail.printer T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) (2*B) H := by sorry

theorem pass_pay (hm : 1≤M) (hn : r+d≤2*M) (hv : v≤M) {a b : Cell}
    (ha : line lib B H a) (hb : line lib B H b) :
    Paid lib (pass hm hn v a b).2 (AppendRoute.fee M+2*B) (2*B) H := by sorry

theorem first_pair (x : Input L M u s w) (h : four T lib B H (pack N L M u s w)) :
    Paid lib (binaryPass T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) (2*B) H := by sorry

end FourierSchur.RecursiveCompiler.Ledger.Broad

end
end

-- Recursive Compiler Market Broad Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Add the costs of both lower ports once. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7300
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger.Broad
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (chain chain_length)
open RowExtensionPrinter.Stage (header)
open Insertion (openFrame openChild pathBody link merge)
open RowRecursionPrice (Input width retained delta)
open InteractionLayerNext.Rows (pack)
open TransformReduction (Machine)
variable {M n r d h c v J K j k L u s w N : ℕ} {lib : Library}
  {H : ℝ} {x E F : Cell} {T : Machine}

open MainSwap.Wide (Pool Raw)

theorem linear (x : Input L M u s w) (p : four T lib J H (pack N L M u s w))
    (E F : Machine) (e : Paid lib (E (pack N L M u s w)).2 j K H)
    (f : Paid lib (F (pack N L M u s w)).2 k n H) :
    let z := pack N L M u s w
    Paid lib (Insertion.program T E F z).2 (3*AppendRoute.fee M+4*J+j+k) (4*J+n+K) H := by sorry

end FourierSchur.RecursiveCompiler.Ledger.Broad

end
end

-- Recursive Compiler Market Broad Roll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two half-row actions for a generated bank of arbitrary width. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Broad
open Model QueryPhysical
open InteractionLayerNext (Installed Printed chain chain_length chain_printed)
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input delta width retained tolerance)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowCut (Words)
open RowHalvingScale (base)
open PermutationNetwork (job)
open InitLaunch (Domain)
variable {V T U : Machine} {M u s w L K t e G R N : ℕ} {A B η δ : ℝ} {lib : Library}

open MainSwap.Wide (Pool Raw)

theorem physical (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ)
    (hm' : (M:ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (ψ : Words (Labels L M u s w)) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowRecursionPrice.cut_ok x).2.1; omega)
    let hc : 2 ≤ 2*delta L u+(s-u) := by omega
    let θ := AppendInsert.parameter L (delta L u)
    let z := pack N L M u s w
    let ε := 3*tolerance A L*‖ψ‖
    Printed (binaryPass T) ∧ Printed (Tail.printer T) ∧
    Maps (binaryPass T z) (entry hd 1 ψ) (narrow hd 1 θ (width M u w) ψ) ε ∧
    Maps (Tail.printer T z) (Tail.child hc 1 θ (width M u w) ψ) (Tail.enlarged hc 1 ψ) ε := by sorry

theorem roll_action (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (x : RowHalvingScale.Input L M u w) (ha : 0 < A) (hA : (A+1)*L ≤ (L^2:ℕ))
    (hm : (M:ℝ) ≤ Real.exp (L^2:ℕ)) (hs : ((base L u+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (hg : G ≤ (L^2)^t) (hi : Pool V lib (L^2) M (base L u+w) G δ)
    (hm' : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (a i : ℕ) (y : Domain M (retained L u+2*delta L u) w) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let hc : 2 ≤ 2*delta L u+(base L u-u) := by omega
    let θ := AppendInsert.parameter L (delta L u)
    let ψ := weak (retained L u) (2*delta L u) (base L u-u) y
    let z := job L M u w a i
    Maps (U z) (Tail.child hc 1 θ (width M u w) ψ) (narrow hd 1 θ (width M u w) ψ) η →
    Maps (roll T U z)
      (RowHalvingPrint.state
        (show 2 ≤ retained L u+(2*delta L u+(base L u-u)) by omega) (by omega) 1 y)
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (6*tolerance A L + η) := by sorry

end FourierSchur.RecursiveCompiler.Broad

end
end

-- Recursive Compiler Market Broad Execute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply the two child encoders to the same middle packet. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Direct.Broad
open Model QueryPhysical
open InteractionLayerNext (Installed Printed PortAction)
open RowRecursionPrice (delta width retained tolerance)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowHalvingScale (base)
open PermutationNetwork (job)
open InitLaunch (Domain)
open RowRecursionBoundary (Live)
open AppendInsert (preGood postGood parameter)
open Tail (Body)
variable {V T E F : Machine} {M u s w L K t e G R N r d h v : ℕ} {A B η δ ζ θ ε : ℝ}
  {lib : Library}

open MainSwap.Wide (Pool Raw)

theorem execute (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ L^2)
    (x : RowHalvingScale.Input L M u w) (ha : 0 < A) (hA : (A+1)*L ≤ (L^2:ℕ))
    (hm : (M:ℝ) ≤ Real.exp (L^2:ℕ)) (hs : ((base L u+w:ℕ):ℝ) ≤ Real.exp (L^2:ℕ))
    (hg : G ≤ (L^2)^t) (hi : Pool V lib (L^2) M (base L u+w) G δ)
    (hm' : ((u*w:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (a i : ℕ) (y : Domain M (retained L u+2*delta L u) w) :
    let hd : 2 ≤ 2*delta L u := (by have := (RowHalvingScale.data x).2.2.2.2.2.1; omega)
    let hc : 2 ≤ 2*delta L u+(base L u-u) := by omega
    let z := job L M u w a i
    Enc (E z) (RowRecursionChild.cap M (2*delta L u+(base L u-u)) (width M u w))
      (2*delta L u+(base L u-u)) (width M u w) (by omega) η →
    Enc (F z) (RowRecursionPrice.boundary L M u w) (2*delta L u) (width M u w) (by omega) ζ →
    Maps (inverseEnd T E F z)
      (RowHalvingPrint.state
        (show 2 ≤ retained L u+(2*delta L u+(base L u-u)) by omega) (by omega) 1 y)
      (permuted (show 2 ≤ retained L u+2*delta L u by omega) y) (6*tolerance A L + (η+ζ)) := by sorry

end FourierSchur.RecursiveCompiler.Direct.Broad

end
end

-- Recursive Compiler Market Broad Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Combine the actions of the four interfaces and the middle stage. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion.Broad
open Model QueryPhysical
open InteractionLayerNext (Installed Printed chain)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowCut (Words)
open Tail (Body)
open Direct (Enc)
open RowRecursionChild (cap)
variable {V T : Machine} {M u s w L K t e G R N : ℕ} {A B η δ ζ : ℝ}
  {lib : Library} {E F : Body}

open MainSwap.Wide (Pool Raw)

theorem full_action (ht : Printed T) (hT : Raw V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Pool V lib N M (s+w) G δ)
    (hm' : (M:ℝ) ≤ Real.exp (B*L)) (hL : 840+5*B+(A+1) ≤ (L:ℝ))
    (hη : 0≤η) (hζ : 0≤ζ)
    (ψ : Words (RecursiveCompiler.Labels L M u s w)) :
    let r := retained L u
    let d := 2*delta L u
    let h := s-u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    let hc : 2≤d+h := by omega
    let hM := (RowRecursionPrice.scale x).2.2.2
    let hv : 1≤v := (RowRecursionPrice.width_ok x).1
    let z := pack N L M u s w
    let b := link hM r d h v (le_min hM (Nat.mul_pos (by omega) hv))
      (Nat.mul_pos (by omega) hv) E F
    let p := joinBody T z b
    let ε := (6*tolerance A L+ζ+η)*‖ψ‖
    Enc E (RowRecursionChild.cap M (d+h) v) (d+h) v (by omega) η →
    Enc F (d*v) d v (by omega) ζ →
      Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) ε ∧
      Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) ε := by sorry

end FourierSchur.RecursiveCompiler.Insertion.Broad

end
end
