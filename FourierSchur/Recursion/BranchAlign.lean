import FourierSchur.Recursion.BranchStart

-- Recursive Compiler Branch Align
section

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

theorem pair_pos (hm : 1≤M) : 0<pairSize M :=
  Nat.add_pos_left (Split.pos hm) _

def adjust (hm : 1≤M) (n u : ℕ) : Cell :=
  ⟨_,Resize.circuit (pair_pos hm) M n u⟩

theorem adjust_port (hm : 1≤M) (hu : 2≤u)
    (q : X → Inputs M u w) (hq : ∀ x, (q x).1.val≤n) (b : X → Bits (pairSize M)) :
    PortAction (adjust hm n u).2
      (fun x => front (b x) (column hu 1 (q x)))
      (fun x => front (b x) (column hu 1 (fit (q x) (hq x)))) 0 := by
  refine PortAction.of_exact (Resize.left (pairSize M) M n u) (Resize.right (pairSize M) M n u) ?_
  intro i
  simp only [column,front_sum,front_smul,front_ket,map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases z with ⟨x,y⟩
  erw [encoded,encoded]
  exact congrArg (fun p => HeckeFactor.encode (q i).1.val u 1 (x,y) (q i).2.val • p)
    (Resize.action (pair_pos hm) hu (Nat.le_of_lt_succ (q i).1.isLt) (hq i)
      (b i) x y)

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Size
section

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
    Stream.budget M 0 1 + 6*Stream.full M 0 1 ≤ 160000*allowance M := by
  obtain ⟨b,s,z⟩ := Insertion.lengths hm
  have q := RowRecursionPrint.Stage.total_bound hm
  unfold RowRecursionPrint.Stage.cost RowRecursionPrint.Stage.room at q
  unfold Stream.budget Stream.work Stream.full Stream.room Stream.space Stream.size
    RowExtensionPrinter.Layout.room RowExtensionPrinter.Layout.work RowExtensionPrinter.Layout.compact
  omega

theorem pair_charge (hm : 1≤M) (u : ℕ) :
    RecursiveCompiler.amount (pairPath hm u) ≤ 281000*allowance M := by
  have h := budget hm
  have a := Visits.route_cost hm
  have b : RecursiveCompiler.amount (split hm u) ≤ 160000*allowance M :=
    (Nat.add_le_add (Stream.cost hm (by decide : 0<1) 0 u) le_rfl).trans h
  let e := Erase.gate 1 (pairSize M)
  let f := Erase.gate 1 (pairSize M+pairSize M)
  have c : RecursiveCompiler.amount e ≤ 81+15*(1+pairSize M) := Erase.fee _ _
  have d : RecursiveCompiler.amount f ≤ 81+15*(1+(pairSize M+pairSize M)) := Erase.fee _ _
  have t : pairSize M ≤ 2*allowance M := by
    unfold Stage.pairSize
    have := (Insertion.lengths hm).2.1
    omega
  have ha := (Insertion.lengths hm).1
  refine (amount_chain _ _).trans ((Nat.add_le_add a (amount_chain _ _)).trans ?_)
  rw [Insertion.undo_amount]
  refine (Nat.add_le_add le_rfl (Nat.add_le_add c (amount_chain _ _))).trans ?_
  exact (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add b d))).trans (by omega)

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Merge
section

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
      (inlet r d h hu) δ := by
  let q := fun x : Source M r d h w => restrict r d h x
  let b := fun x : Source M r d h w => recordBits (key (r+d) x)
  have g := chain_action (c:=upper hm hn E) (c':=undo (adjust hm (RowRecursionChild.cap M (r+d) w) (r+d)))
    (enc_port hm hn hu (by omega) hg he q (fun x => fits (q x)) b)
    (adjust_port hm hu q (fun x => fits (q x)) b).symm
  have t := chain_action (c:=pairPath hm (r+d))
    (c':=chain (upper hm hn E) (undo (adjust hm (RowRecursionChild.cap M (r+d) w) (r+d))))
    (pair_port hm hs w) g
  rw [add_zero,zero_add] at t
  exact t

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch In
section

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
    PortAction F.2 x y ε := by
  obtain ⟨hn,hm,_⟩ := e 0
  refine ⟨hn,hm,?_⟩
  intro I inst f a
  let z : Words X := WithLp.toLp 2 (fun j => ∑ i, if j = f i then a i else 0)
  have eq {l : ℕ} (g : X → Space l) : ∑ j, z j • g j = ∑ i, a i • g (f i) :=
    RectShift.group f a g
  obtain ⟨_,_,h⟩ := e z
  dsimp only
  rw [← eq x,← eq y,hx z,hy z]
  exact ⟨rfl,h⟩

def Valid (r d h w M : ℕ) (hd : 2≤d) (F : Cell) (ε : ℝ) :=
  ∀ z : Words (Source M r d h w),
    Maps F (entry hd 1 z) (Tail.enlarged (by omega) 1 z) (ε*‖z‖)

end FourierSchur.RecursiveCompiler.Branch

end
end

-- Recursive Compiler Branch Wire
section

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
    RecursiveCompiler.amount (Insertion.pathBody hm hn) ≤ 120400*allowance M := by
  have hM : 1 ≤ allowance M := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  have hw := Direct.frame_bound hm hn h
  have hw' := Direct.frame_bound hm hm le_rfl
  have f : RecursiveCompiler.amount (Direct.frames hn hm) ≤ 400*allowance M := by
    change (Frames.circuit hn hm).length + 6*Frames.room n M ≤ _
    refine (Nat.add_le_add (Frames.cost hn hm) le_rfl).trans ?_
    unfold Frames.room
    omega
  exact (amount_chain _ _).trans ((Nat.add_le_add f (Visits.route_cost hm)).trans (by omega))

theorem word_space (hm : 1≤M) (hu : u≤2*M) (h : n≤M) :
    Resize.size (pairSize M) n u ≤ 10*allowance M := by
  have a := widths hm (r:=0) (d:=u) (by omega) h
  unfold Resize.size Heads.span Stage.header Stage.pairSize at *
  omega

theorem adjust_charge (hm : 1≤M) (hu : u≤2*M) (h : n≤M) :
    RecursiveCompiler.amount (adjust hm n u) ≤ 300*allowance M := by
  have ha := (Insertion.lengths hm).1
  have p := word_space hm hu (le_refl M)
  have q := word_space hm hu h
  change (Resize.circuit (pair_pos hm) M n u).length + 6*Resize.bank (pairSize M) M n u ≤ _
  refine (Nat.add_le_add (Resize.cost (pair_pos hm) M n u) le_rfl).trans ?_
  unfold Resize.bank
  omega

end FourierSchur.RecursiveCompiler.Branch

end
end
