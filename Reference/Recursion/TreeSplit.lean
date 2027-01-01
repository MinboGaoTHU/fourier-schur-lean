import Reference.Recursion.TreeLeaf

-- Recursive Compiler Tree Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Put the two child encoders into their exact parent layouts, with all capacities clipped at the original m. -/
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

theorem split_ok (x : RowRecursionPrice.Input L (min m (s*w)) u s w) (hw : w≤d)
    (a : Sound (joinBank table (L^2)) L m D (peak L m d e) α xs E u w)
    (b : Sound (joinBank table (L^2)) L m D (peak L m d e) α ys F
      (RowRecursionPrice.rows L u s) (width (min m (s*w)) u w)) :
    Sound (joinBank table (L^2)) L m D (peak L m d e) α
      (xs++[.extend u s w]++ys) (split T L m s w u E F) s w := by sorry

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run the optional signed transposition and account for both physical calls in order. -/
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

theorem turn_ok (hv : ∀ q ∈ convertPair s w, Site.Valid L m d q)
    (ha : Sound (joinBank table (L^2)) L m D (peak L m d e) α xs E (max s w) (min s w)) :
    Sound (joinBank table (L^2)) L m D (peak L m d e) α (xs++convertPair s w)
      (turn T L m ⌈α⌉₊ s w E) s w := by sorry

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Induct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Induct on the oriented rectangle tree, including all signed turns before each returning parent. -/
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

theorem induction_tree (plan : Plan (L^5) m d j s v B)
    (mem : ∀ q ∈ sites L m j s v, q ∈ RecursionNode.program L m d) :
    Sound (joinBank table (L^2)) L m D (peak L m d e) α (sites L m j s v)
      (compile T L m ⌈α⌉₊ j s v) s v := by sorry

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Root
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finish the root by the adjoint of the permutation encoder. The small branch is the adjoint of the direct Fourier list. -/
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

def Result (lib : Library) (L m d D : ℕ) (H α : ℝ) (E : Cell) :=
  let xs := RecursionNode.program L m d
  Issued lib L m D H xs E ∧
  ∃ ht : RectRegisters.W m ≤ E.1,
    Direct.Explicit.Restricted.Action (F:=directed E true) d ht (fee L m α xs)

theorem direct_inverse (h : RectRegisters.W m ≤ E.1)
    (he : Direct.Explicit.Restricted.Action (F:=E) d h δ) (a : δ≤ε) :
    Direct.Explicit.Restricted.Action (F:=directed (directed E true) true) d h ε := by sorry

theorem bill_inverse (h : E.2.length ≤ bill L m D xs) :
    Issued lib L m D H xs (directed E true) := by sorry

variable (env : Setup V T table t K e L m d α) (pr : Rate C c e L D)
include env pr

theorem small_root (h : m ≤ (L^5)^4) :
    Result (joinBank table (L^2)) L m d D (peak L m d e) α (circuit T L m d ⌈α⌉₊) := by sorry

end FourierSchur.RecursiveCompiler.Tree

end
end
