import Reference.Recursion.BranchStart

-- Recursive Compiler Branch Align
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Repack both child outputs coherently while preserving the original row split. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionChild (cap fit fits)
open RectMiddle (front_sum front_smul)

theorem pair_pos (hm : 1≤M) : 0<pairSize M := by sorry

def adjust (hm : 1≤M) (n u : ℕ) : Cell :=
  ⟨_,Resize.circuit (pair_pos hm) M n u⟩

theorem adjust_port (hm : 1≤M) (hu : 2≤u)
    (q : X → Inputs M u w) (hq : ∀ x, (q x).1.val≤n) (b : X → Bits (pairSize M)) :
    PortAction (adjust hm n u).2
      (fun x => front (b x) (column hu 1 (q x)))
      (fun x => front (b x) (column hu 1 (fit (q x) (hq x)))) 0 := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The cost of the split, its single layout bit, and the original streams. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionPrint.Stage (allowance)

theorem budget (hm : 1≤M) :
    Stream.budget M 0 1 + 6*Stream.full M 0 1 ≤ 160000*allowance M := by sorry

theorem pair_charge (hm : 1≤M) (u : ℕ) :
    RecursiveCompiler.amount (pairPath hm u) ≤ 281000*allowance M := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The row split and the first recursive invocation use precisely the retained capacity. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionChild (cap fit fits)

def prepare (hm : 1≤M) (hn : 1≤n) (u : ℕ) (E : Cell) :=
  chain (pairPath hm u) (chain (upper hm hn E) (undo (adjust hm n u)))

def inlet (r d h : ℕ) (hu : 2≤r+d) (x : Source M r d h w) :=
  front (recordBits (key (r+d) x)) (column hu 1 (restrict r d h x))

theorem prepare_port (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M (r+d) w)
    (hu : 2≤r+d) (hs : r+(d+h)≤2*M)
    (hg : 0≤δ) (he : Enc E (RowRecursionChild.cap M (r+d) w) (r+d) w (by omega) δ) :
    PortAction (prepare hm hn (r+d) E).2
      (fun x : Source M r d h w => ket (RectEncoder.input (AppendPort.label x)))
      (inlet r d h hu) δ := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch In
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Turn a uniform coherent estimate into a port estimate, even for repeated labels. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowCut (Words)

theorem coherent [Fintype X] (x : X → Space n) (y : X → Space m)
    (hx : ∀ z : Words X, ‖∑ j, z j • x j‖ = ‖z‖)
    (hy : ∀ z : Words X, ‖∑ j, z j • y j‖ = ‖z‖)
    (e : ∀ z : Words X, Maps F (∑ j, z j • x j) (∑ j, z j • y j) (ε*‖z‖)) :
    PortAction F.2 x y ε := by sorry

def Valid (r d h w M : ℕ) (hd : 2≤d) (F : Cell) (ε : ℝ) :=
  ∀ z : Words (Source M r d h w),
    Maps F (entry hd 1 z) (Tail.enlarged (by omega) 1 z) (ε*‖z‖)

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both capacity conversions use at most the parent word and frame allowances. -/
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Branch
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

open RowRecursionPrint.Stage (allowance)

theorem path_charge (hm : 1≤M) (hn : 1≤n) (h : n≤M) :
    RecursiveCompiler.amount (Insertion.pathBody hm hn) ≤ 120400*allowance M := by sorry

theorem word_space (hm : 1≤M) (hu : u≤2*M) (h : n≤M) :
    Resize.size (pairSize M) n u ≤ 10*allowance M := by sorry

theorem adjust_charge (hm : 1≤M) (hu : u≤2*M) (h : n≤M) :
    RecursiveCompiler.amount (adjust hm n u) ≤ 300*allowance M := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end
