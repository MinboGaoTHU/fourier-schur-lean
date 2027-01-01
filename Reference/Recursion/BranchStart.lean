import Reference.Recursion.SpliceEntry

-- Recursive Compiler Branch Start
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact padding and alignment of the two streams at a row cut. -/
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

theorem regroup (x : Bits p) (y : Bits n) (z : Bits m)
    (h₁ : p+n+m ≤ N) (h₂ : p+(n+m) ≤ N) :
    ReachPad h₁ (ket (join (join x y) z)) = ReachPad h₂ (ket (join x (join y z))) := by sorry

theorem cut_align (hs : r+(d+h) ≤ 2*M) (x : Source M r d h w) (b : Bool) :
    AppendRoute.Aligned (digit M (r+d))
      (path M (restrict r d h x).2.val b) (record (key (r+d) x) b) (path M x.2.val b) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical split on both tableaux into the original lower masks and the compact upper paths. -/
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

def separated (r d h : ℕ) (x : Source M r d h w) :=
  join (recordBits (key (r+d) x)) (rows M (restrict r d h x).2.val)

theorem output_space (M : ℕ) : 1+(pairSize M+pairSize M) ≤ Stream.full M 0 1 := by sorry

theorem split_run (hm : 1≤M) (hs : r+(d+h) ≤ 2*M) (x : Source M r d h w) :
    run (Stream.split hm (by decide : 0<1) 0 (r+d))
      (ReachPad (Stream.left M 0 1) (ket (join (zeros 1) (rows M x.2.val)))) =
    ReachPad (output_space M) (ket (join (zeros 1) (separated r d h x))) := by sorry

def split (hm : 1≤M) (u : ℕ) : Cell := ⟨_,Stream.split hm (by decide : 0<1) 0 u⟩

theorem split_port (hm : 1≤M) (hs : r+(d+h) ≤ 2*M) (w : ℕ) :
    PortAction (split hm (r+d)).2
      (fun x : Source M r d h w => ket (join (zeros 1) (rows M x.2.val)))
      (fun x => ket (join (zeros 1) (separated r d h x))) 0 := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Return the single layout bit to zero and keep all lower position records. -/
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

theorem erase_port (f : X → Bits n) :
    PortAction (Erase.gate 1 n).2 (fun q => ket (join (zeros 1) (f q))) (fun q => ket (f q)) 0 := by sorry

def sort (hm : 1≤M) (u : ℕ) :=
  chain (undo (Erase.gate 1 (pairSize M)))
    (chain (split hm u) (Erase.gate 1 (pairSize M+pairSize M)))

theorem sort_port (hm : 1≤M) (hs : r+(d+h) ≤ 2*M) (w : ℕ) :
    PortAction (sort hm (r+d)).2
      (fun x : Source M r d h w => ket (rows M x.2.val))
      (fun x => ket (separated r d h x)) 0 := by sorry

def pairPath (hm : 1≤M) (u : ℕ) := chain (Visits.route hm) (sort hm u)

theorem pair_port (hm : 1≤M) (hs : r+(d+h) ≤ 2*M) (w : ℕ) :
    PortAction (pairPath hm (r+d)).2
      (fun x : Source M r d h w => ket (RectEncoder.input (AppendPort.label x)))
      (fun x => ket (separated r d h x)) 0 := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Pack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run the bounded child encoder under the unchanged record of the two paths. -/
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

def upper (hm : 1≤M) (hn : 1≤n) (E : Cell) :=
  leave (pairSize M) (chain (undo (Insertion.pathBody hm hn)) E)

theorem enc_port (hm : 1≤M) (hn : 1≤n) (hu : 2≤u) (hs : u≤2*M)
    (hg : 0≤δ) (he : Enc E n u w (by omega) δ)
    (q : X → Inputs M u w) (hq : ∀ x, (q x).1.val≤n) (b : X → Bits (pairSize M)) :
    PortAction (upper hm hn E).2
      (fun x => ket (join (b x) (rows M (q x).2.val)))
      (fun x => front (b x) (column hu 1 (fit (q x) (hq x)))) δ := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generators for the routing stage including its padded scratch registers. -/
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

open Insertion (inverse_print)

theorem sort_print (m : Fast f) (u : Fast g) (hm : ∀ q, 1≤f q) :
    Printed (fun q => sort (hm q) (g q)) := by sorry

theorem pair_print (m : Fast f) (u : Fast g) (hm : ∀ q, 1≤f q) :
    Printed (fun q => pairPath (hm q) (g q)) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end
