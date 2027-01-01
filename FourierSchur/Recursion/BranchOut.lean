import FourierSchur.Recursion.BranchAlign
import FourierSchur.Recursion.BranchStart

-- Recursive Compiler Branch Out
section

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
      (column (by omega : 2≤r+(d+h)) 1) ε := by
  refine coherent _ _ ?_ ?_ hf
  · intro z
    exact entry_norm hm hd (by omega) zero_lt_one z
  · intro z
    exact Tail.enlarged_norm hm (by omega) hs zero_lt_one z

def branch (hm : 1≤M) (hn : 1≤n) (u : ℕ) (E F : Cell) :=
  chain (prepare hm hn u E) F

theorem encode (hm : 1≤M) (hn : 1≤RowRecursionChild.cap M (r+d) w)
    (hd : 2≤d) (hs : r+(d+h)≤2*M) (hg : 0≤δ)
    (he : Enc E (RowRecursionChild.cap M (r+d) w) (r+d) w (by omega) δ)
    (hf : Valid r d h w M hd F ε) :
    Enc (branch hm hn (r+d) E F) M (r+(d+h)) w (by omega) (δ+ε) := by
  apply Enc.of_inputs
  have a := chain_action (c:=prepare hm hn (r+d) E) (c':=F)
    (prepare_port hm hn (by omega) hs hg he) (valid_port hm hd hs hf)
  have eq : column (M:=M) (w:=w) (by omega : 2≤r+(d+h)) 1 =
      InteractionLayerNext.Order.column (by omega) 1 := funext (order_eq _ _)
  rw [eq] at a
  exact a

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Pay
section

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

theorem ordinary {C : Cell} (h : RecursiveCompiler.amount C ≤ J) : Paid lib C.2 J 0 H :=
  (Paid.gates lib C.2 H).relax ((Nat.le_add_right _ _).trans h)

theorem prepare_charge (hm : 1≤M) (hn : 1≤n) (hu : u≤2*M) (h : n≤M)
    (he : Paid lib E.2 J X₀ H) :
    Paid lib (prepare hm hn u E).2 (402000*allowance M+J) X₀ H := by
  have a := ordinary (lib:=lib) (H:=H) (C:=pairPath hm u) (pair_charge hm u)
  have b := ordinary (lib:=lib) (H:=H) (C:=Insertion.pathBody hm hn) (path_charge hm hn h)
  have c := ordinary (lib:=lib) (H:=H) (C:=adjust hm n u) (adjust_charge hm hu h)
  have g := spectator (x:=chain (undo (Insertion.pathBody hm hn)) E)
    (serial (x:=undo (Insertion.pathBody hm hn)) (y:=E) b.dagger he) (pairSize M)
  have z := serial (x:=pairPath hm u) (y:=chain (upper hm hn E) (undo (adjust hm n u)))
    a (serial (x:=upper hm hn E) (y:=undo (adjust hm n u)) g c.dagger)
  simp only [zero_add,add_zero] at z
  exact z.relax (by omega)

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Code
section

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
    (hU : Printed U) : Printed (fun q => upper (hm q) (hn q) (U q)) := by
  have g : Printed (fun q => Direct.frames (hn q) (hm q)) :=
    ⟨Frames.room_fast n m,Frames.print n m hn hm,TMAdjoint.uniform_dagger (Frames.print n m hn hm)⟩
  exact leave_printed (Stage.pairSize_fast m)
    (chain_printed (inverse_print (chain_printed g (Visits.route_printed m hm))) hU)

theorem adjust_print (m : Fast f) (n : Fast a) (u : Fast g) (hm : ∀ q, 1≤f q) :
    Printed (fun q => adjust (hm q) (a q) (g q)) := by
  have p := Stage.pairSize_fast m
  have v := Resize.print p m n u (fun q => pair_pos (hm q))
  exact ⟨Resize.bank_fast p m n u,v,TMAdjoint.uniform_dagger v⟩

theorem branch_print (m : Fast f) (n : Fast a) (u : Fast g)
    (hm : ∀ q, 1≤f q) (hn : ∀ q, 1≤a q) (hU : Printed U) (hV : Printed V) :
    Printed (fun q => branch (hm q) (hn q) (g q) (U q) (V q)) :=
  chain_printed (chain_printed (pair_print m u hm)
    (chain_printed (upper_print m n hm hn hU) (inverse_print (adjust_print m n u hm)))) hV

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Run
section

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
      (6*tolerance α L+tolerance α L+η) := by
  intro r d v hd hF ψ
  let z := pack N L M u s w
  have hD := (Direct.Explicit.Lane.packed_bill x hA hm).1
  have g := Insertion.full_action (E:=F) (F:=Direct.Explicit.Lane.dispatch z)
    ht ho hk x ha hA hm hs hg hi hb hL hη (Real.exp_pos _).le ψ hF hD
  unfold lower Insertion.wired Insertion.program
  rw [Insertion.work_eq x]
  exact g.1

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Fast
section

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
    (ht : Printed T) (hu : Printed U) : Printed (fun q => lower T (a q) (U q)) := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have i := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have h := EffectiveLibraryBinary.nat_sub.comp (sw.fst.pair i)
  have hu' := Insertion.choose_print (fields_fast.fst.comp hz) (fields_fast.snd.fst.comp hz)
    (fields_fast.snd.snd.comp hz) (h.comp hz) (Direct.Explicit.Binary.requested_fast.comp hz)
    hu (Direct.Explicit.Lane.dispatch_print hz hn)
  exact chain_printed ((binaryPass_printed ht).reindex hz)
    (chain_printed hu' ((Tail.printed ht).reindex hz))

def fork (T : Machine) (M u w z : ℕ) (E F : Cell) :=
  branch (guard_pos M) (guard_pos (RowRecursionChild.cap M u w)) u E (lower T z F)

theorem fork_print (m : Fast f) (u : Fast g) (w : Fast b)
    (hz : Fast a) (hn : Small (fun q => (a q).unpair.1.unpair.1))
    (ht : Printed T) (hu : Printed U) (hv : Printed V) :
    Printed (fun q => fork T (f q) (g q) (b q) (a q) (U q) (V q)) := by
  have k := fast_const (α:=ℕ) (1:ℕ)
  exact branch_print (max_fast k m) (max_fast k (min_fast.comp (m.pair (nprod u w)))) u
    (fun _ => guard_pos _) (fun _ => guard_pos _) hu (lower_print hz hn ht hv)

end FourierSchur.RecursiveCompiler.Branch

end
end
