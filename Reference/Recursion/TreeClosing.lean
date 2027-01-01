import Reference.Recursion.TreeSplit
import Reference.Recursion.TreeLeaf

-- Recursive Compiler Tree Closing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A nonterminal root has a certified encoder at depth 12 L and one last conversion. -/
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

theorem large_root (h : (L^5)^4 < m) :
    Result (joinBank table (L^2)) L m d D (peak L m d e) α (circuit T L m d ⌈α⌉₊) := by sorry

theorem root :
    Result (joinBank table (L^2)) L m d D (peak L m d e) α (circuit T L m d ⌈α⌉₊) := by sorry

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both physical directions on every normalized coherent narrow Fourier input, including padding and the phase. -/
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

def Inverse (E : Cell) (m d : ℕ) (ε : ℝ) :=
  ∃ h : RectRegisters.W m ≤ E.1,
    ∀ x y, (GateBounds.narrow Main.data m d).valid x y → ‖x‖ = 1 →
      ‖run E.2 (ReachPad h y) - ReachPad h x‖ ≤ ε ∧
      ‖run (dagger E.2) (ReachPad h x) - ReachPad h y‖ ≤ ε

theorem action (h : RectRegisters.W m ≤ E.1)
    (he : Direct.Explicit.Restricted.Action (F:=directed E true) d h δ) (a : δ≤ε) :
    Inverse E m d ε := by sorry

theorem sum_bound (h : load m xs ≤ RecursionNode.factor L*m) (e c C : ℕ) :
    load m xs * (multiplier C * L^degree e c) ≤
      (5185*multiplier C)*m*L^(degree e c+2) := by sorry

def volume (L m d : ℕ) := ((RecursionNode.fourierChildren L m d).map (Permutation.lengths L)).sum

theorem volume_eq (L m d : ℕ) : volume L m d = debit L m (RecursionNode.program L m d) := by sorry

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An explicit precision choice and an ordinary gate bound plus the lengths of exactly the requested calls. -/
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

open Strict.UniformStop (bothWays)
open RecursionNode (program factor schedule valid_children fourierChildren requestList)

def outcome (T : Machine) (table : ℕ → ℕ → ℕ → Library) (e P g L m d : ℕ) (α : ℝ) :=
  let z := circuit T L m d ⌈α+4⌉₊
  let b := P*m*L^g
  let req := fourierChildren L m d
  Inverse z m d (gap α L) ∧
    bothWays (joinBank table (L^2)) z (b+volume L m d) b (peak L m d e) ∧
    (∀ x ∈ req, 2≤x.1 ∧ x.1<m ∧ 1≤x.2 ∧ x.2=min d x.1) ∧
    req.length = (requestList L m d).length ∧ 2*(req.map Prod.fst).sum≤m

theorem invoke (env : Setup V T table t K e L m d (α+4))
    (hc : Splice.cheap C c) (h : 10≤c) :
    outcome T table e (5185*multiplier C) (degree e c+2) L m d α := by sorry

end FourierSchur.RecursiveCompiler.Tree

end
end

-- Recursive Compiler Tree Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unconditional physical correctness and resource bounds for the literal recursion, before the global binary emission proof. -/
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

def threshold (K : ℕ) (α : ℝ) := max 100 (Permutation.start K ⌈α+4⌉₊ 2)

theorem bounded (hm : (m:ℝ)≤Real.exp L) : m≤4^L := by sorry

theorem physical :
    ∃ (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e P g : ℕ),
      Printed V ∧ Printed T ∧ MainPhysical.access V table t K ∧
      MainPhysical.Digital.row_program V T t K e ∧ 0<P ∧ 0<g ∧
      ∀ α : ℝ, 0<α → ∀ {L m d : ℕ}, threshold K α ≤ L → 1≤d → d≤m →
        (m:ℝ)≤Real.exp L → outcome T table e P g L m d α := by sorry

end FourierSchur.RecursiveCompiler.Tree

end
end
