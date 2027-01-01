import Reference.Recursion.BranchAlign
import Reference.Recursion.BranchStart

-- Recursive Compiler Branch Out
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compose the upper encoder and the stopped extension at their physical ports. -/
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

theorem valid_port (hm : 1≤M) (hd : 2≤d) (hs : r+(d+h)≤2*M)
    (hf : Valid r d h w M hd F ε) :
    PortAction F.2 (inlet (M:=M) (w:=w) r d h (by omega))
      (column (by omega : 2≤r+(d+h)) 1) ε := by sorry

def branch (hm : 1≤M) (hn : 1≤n) (u : ℕ) (E F : Cell) :=
  chain (prepare hm hn u E) F

theorem encode (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M (r+d) w)
    (hd : 2≤d) (hs : r+(d+h)≤2*M) (hg : 0≤δ)
    (he : Enc E (RowRecursionChild.cap M (r+d) w) (r+d) w (by omega) δ)
    (hf : Valid r d h w M hd F ε) :
    Enc (branch hm hn (r+d) E F) M (r+(d+h)) w (by omega) (δ+ε) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Pay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pay only for the ordinary routing operations in addition to the unchanged upper child. -/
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
open RowExtension (Paid)
open Ledger (serial spectator)
open RowRecursionPrice (Input delta retained width tolerance)
open InteractionLayerNext.Rows (pack)
open Direct.Explicit
open QueryPhysical (Library)
variable {lib : Library} {J X₀ j l b₀ e G R K Y Z : ℕ} {H α B η θ : ℝ}

theorem ordinary {C : Cell} (h : RecursiveCompiler.amount C ≤ J) : Paid lib C.2 J 0 H := by sorry

theorem prepare_charge (hm : 1≤M) (hn : 1≤n) (hu : u≤2*M) (h : n≤M)
    (he : Paid lib E.2 J X₀ H) :
    Paid lib (prepare hm hn u E).2 (402000*allowance M+J) X₀ H := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common machine prints the forward and inverse row branch for any printed child machines. -/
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

theorem upper_print (m : Fast f) (n : Fast a) (hm : ∀ q, 1≤f q) (hn : ∀ q, 1≤a q)
    (hU : Printed U) : Printed (fun q => upper (hm q) (hn q) (U q)) := by sorry

theorem adjust_print (m : Fast f) (n : Fast a) (u : Fast g) (hm : ∀ q, 1≤f q) :
    Printed (fun q => adjust (hm q) (a q) (g q)) := by sorry

theorem branch_print (m : Fast f) (n : Fast a) (u : Fast g)
    (hm : ∀ q, 1≤f q) (hn : ∀ q, 1≤a q) (hU : Printed U) (hV : Printed V) :
    Printed (fun q => branch (hm q) (hn q) (g q) (U q) (V q)) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the unrounded additive error at a cut, counting each recursive error exactly once. -/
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

open RowRecursionPrice (Input retained delta width tolerance)
open InteractionLayerNext (Installed)
open InteractionLayerNext.Rows (pack)
open Insertion (wired)
variable {K e G R : ℕ} {lib : QueryPhysical.Library} {α B η θ : ℝ}

def lower (T : Machine) (z : ℕ) (F : Cell) := wired T (fun _ => F) z

theorem lower_run (ht : Printed T) (ho : MainPhysical.Ordered V T t K e) (hk : K≤N)
    (x : Input L M u s w) (ha : 0<α) (hA : (α+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Installed V lib N M (s+w) G R θ)
    (hb : (M:ℝ)≤Real.exp (B*L)) (hL : 840+5*B+(α+1)≤(L:ℝ))
    (hη : 0≤η) :
    let r := retained L u
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d;omega)
    Enc F (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) η →
    Valid r d (s-u) w M hd (lower T (pack N L M u s w) F)
      (6*tolerance α L+tolerance α L+η) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Fast
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The child argument can vary with the entire compilation input independently of the row address. -/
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

open RowExtension.Integrated (fields_fast)
open RowRecursionChild (cap)
open Direct (guard_pos)

theorem lower_print (hz : Fast a) (hn : Small (fun q => (a q).unpair.1.unpair.1))
    (ht : Printed T) (hu : Printed U) : Printed (fun q => lower T (a q) (U q)) := by sorry

def fork (T : Machine) (M u w z : ℕ) (E F : Cell) :=
  branch (guard_pos M) (guard_pos (RowRecursionChild.cap M u w)) u E (lower T z F)

theorem fork_print (m : Fast f) (u : Fast g) (w : Fast b)
    (hz : Fast a) (hn : Small (fun q => (a q).unpair.1.unpair.1))
    (ht : Printed T) (hu : Printed U) (hv : Printed V) :
    Printed (fun q => fork T (f q) (g q) (b q) (a q) (U q) (V q)) := by sorry

end FourierSchur.RecursiveCompiler.Branch

end
end
