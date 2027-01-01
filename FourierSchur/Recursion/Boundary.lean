import FourierSchur.Recursion.Rotate
import FourierSchur.Recursion.Direct

-- Recursive Compiler Boundary
section

/-! Decode the small rectangular frame and expose both paths. The record
of the lower portion and both insertion masks stay in their original slots. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
open Model
open InteractionLayerNext (PortAction chain chain_action)
open RowRecursionBoundary (res fit)
open RowExtensionPrinter.Stage (header)
open NandCompiler (ket)
open RectShift (front front_ket)
open CutWidthProjection (Inputs)
open Tail (Body)
open Direct (Enc frames)
variable {M n r d h v : ℕ} {δ : ℝ} {F : Body}

def pathBody (hm : 1≤M) (hn : 1≤n) : Body :=
  chain (frames hn hm) (Visits.route hm)

theorem frame_path (hm : 1≤M) (hn : 1≤n) (hd : d≤2*M)
    {X : Type} (q : X → Inputs M d v) (hq : ∀ x, (q x).1.val≤n) :
    PortAction (pathBody hm hn).2
      (fun x => ket (RectEncoder.input (AppendPort.resize (q x) (hq x))))
      (fun x => ket (Visits.rows M (q x).2.val)) 0 := by
  have f : PortAction (frames hn hm).2
      (fun x => ket (RectEncoder.input (AppendPort.resize (q x) (hq x))))
      (fun x => ket (RectEncoder.input (AppendPort.label (q x)))) 0 :=
    PortAction.of_exact (Frames.source _ _) (Frames.target _ _) (fun x =>
      Frames.action hn hm (hq x) (Nat.le_of_lt_succ (q x).1.isLt)
        (FourierCode.coords (AppendPort.label (q x)).val.2))
  have g := chain_action (c:=frames hn hm) (c':=Visits.route hm) f ((Visits.port hm hd v).reindex q)
  rw [zero_add] at g
  exact g

def openFrame (hm : 1≤M) (hn : 1≤n) (F : Body) :=
  leave (header M) (chain (undo F) (pathBody hm hn))

theorem open_frame (hm : 1≤M) (hn : 1≤n) (hd : 2≤d) (hs : d≤2*M)
    (hg : 0≤δ) (hF : Enc F n d v (by omega) δ)
    {X : Type} (q : X → Inputs M d v) (hq : ∀ x, (q x).1.val≤n)
    (b : X → Bits (header M)) :
    PortAction (openFrame hm hn F).2
      (fun x => front (b x) (column hd 1 (RowRecursionChild.fit (q x) (hq x))))
      (fun x => front (b x) (ket (Visits.rows M (q x).2.val))) δ := by
  let a := fun x => RowRecursionChild.fit (q x) (hq x)
  have e := chain_action (c:=undo F) (c':=pathBody hm hn) (hF.decode.reindex a)
    (frame_path hm hn hs q hq)
  rw [add_zero] at e
  simp only [order_eq]
  exact e.carry hg b

theorem start_eq (a : Pair M r d h v) :
    front (tags (left a)) (ket (Visits.rows M (res (left a)).2.val)) = ket (startBits a) := by
  rw [front_ket]
  simp only [tags,label,HodgeLift.code_prod]
  rfl

theorem boundary (hm : 1≤M) (hn : 1≤d*v) (hd : 2≤d) (hs : d≤2*M)
    (hg : 0≤δ) (hF : Enc F (d*v) d v (by omega) δ) :
    PortAction (openFrame hm hn F).2 (start (M:=M) (r:=r) (h:=h) (v:=v) hd)
      (fun a => ket (startBits a)) δ := by
  have e := open_frame hm hn hd hs hg hF (fun a : Pair M r d h v => res (left a))
    (fun a => Nat.le_of_lt_succ (fit (res (left a))).1.isLt) (fun a => tags (left a))
  simp only [start_eq] at e
  exact e

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Child
section

/-! Decode the recursive frame at its billed capacity. Restore the
larger frame coherently on the way back, including the original length. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
open Model
open InteractionLayerNext (PortAction chain chain_action)
open RowRecursionChild (res fit bound cap)
open RowExtensionPrinter.Stage (header tagPos)
open NandCompiler (ket)
open RectShift (front front_ket)
open RectMiddle (front_sum front_smul)
open Tail (Body badge)
open Direct (Enc shrink)
variable {M r d h v : ℕ} {ε : ℝ} {E : Body}

theorem resize_right (hm : 1≤M) (hc : 2≤d+h) (a : Pair M r d h v) :
    run (shrink hm (d+h) v).2
      (ReachPad (Resize.left (header M) M (RowRecursionChild.cap M (d+h) v) (d+h)) (finish hc a)) =
      ReachPad (Resize.right (header M) M (RowRecursionChild.cap M (d+h) v) (d+h))
        (front (badge (right a)) (column hc 1 (fit (res (right a)) (bound _)))) := by
  have l : header M + RowHalvingPrint.pairBits M (d+h) ≤
      Resize.bank (header M) M (RowRecursionChild.cap M (d+h) v) (d+h) := Resize.left _ _ _ _
  have u : header M + RowHalvingPrint.pairBits (RowRecursionChild.cap M (d+h) v) (d+h) ≤
      Resize.bank (header M) M (RowRecursionChild.cap M (d+h) v) (d+h) := Resize.right _ _ _ _
  change run (Resize.circuit (tagPos hm) M (RowRecursionChild.cap M (d+h) v) (d+h))
      (ReachPad l (finish hc a)) =
    ReachPad u (front (badge (right a)) (column hc 1 (fit (res (right a)) (bound _))))
  simp only [finish,column,front_sum,front_smul,front_ket,map_sum,map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases z with ⟨x,y⟩
  erw [encoded,encoded]
  let j := right a
  let q := res j
  exact congrArg (fun u => HeckeFactor.encode q.1.val (d+h) 1 (x,y) q.2.val • u)
    (Resize.action (tagPos hm) hc (Nat.le_of_lt_succ q.1.isLt) (bound j) (badge j) x y)

theorem end_eq (a : Pair M r d h v) :
    front (badge (right a)) (ket (Visits.rows M (res (right a)).2.val)) = ket (endBits a) := by
  rw [front_ket]
  simp only [badge,label,HodgeLift.code_prod]
  rfl

def openChild (hm : 1≤M) (c v : ℕ) (ha : 1≤RowRecursionChild.cap M c v) (E : Body) :=
  chain (shrink hm c v) (openFrame hm ha E)

theorem child (hm : 1≤M) (ha : 1≤RowRecursionChild.cap M (d+h) v) (hc : 2≤d+h) (hs : d+h≤2*M)
    (he : 0≤ε) (hE : Enc E (RowRecursionChild.cap M (d+h) v) (d+h) v (by omega) ε) :
    PortAction (openChild hm (d+h) v ha E).2 (finish (M:=M) (r:=r) (v:=v) hc)
      (fun a => ket (endBits a)) ε := by
  have f := PortAction.of_exact (Resize.left _ _ _ _) (Resize.right _ _ _ _)
    (fun a : Pair M r d h v => resize_right hm hc a)
  have g := open_frame hm ha hc hs he hE (fun a : Pair M r d h v => res (right a))
    (fun a => bound (right a)) (fun a => badge (right a))
  simp only [end_eq] at g
  have z := chain_action (c:=shrink hm (d+h) v) (c':=openFrame hm ha E) f g
  rw [zero_add] at z
  exact z

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Link
section

/-! General insertion with both real rectangular encoders. No promise on
the lower slots is needed. The bound applies to every coherent input. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
open Model
open InteractionLayerNext (PortAction chain chain_action)
open RowRecursionChild (cap)
open Tail (Body)
open Direct (Enc)
open RowCut (Words)
open AppendInsert (Source postGood)
variable {M r d h v w : ℕ} {δ ε η t : ℝ} {E F : Body}

def link (hm : 1≤M) (r d h v : ℕ) (ha : 1≤RowRecursionChild.cap M (d+h) v) (hb : 1≤d*v)
    (E F : Body) :=
  chain (openFrame hm hb F) (chain (merge hm r d h) (undo (openChild hm (d+h) v ha E)))

theorem link_port (hm : 1≤M) (hs : r+(d+h)≤2*M) (hd : 2≤d) (hc : 2≤d+h)
    (ha : 1≤RowRecursionChild.cap M (d+h) v) (hb : 1≤d*v) (he : 0≤ε) (hg : 0≤δ)
    (hE : Enc E (RowRecursionChild.cap M (d+h) v) (d+h) v (by omega) ε)
    (hF : Enc F (d*v) d v (by omega) δ) :
    PortAction (link hm r d h v ha hb E F).2
      (start (M:=M) (r:=r) (h:=h) (v:=v) hd) (finish hc) (δ+ε) := by
  let u := undo (openChild hm (d+h) v ha E)
  have f := boundary (h:=h) (r:=r) hm hb hd (by omega) hg hF
  have g := (child (r:=r) hm ha hc (by omega) he hE).symm
  have e := chain_action (c:=merge hm r d h) (c':=u) (merge_run hm hs v) g
  rw [zero_add] at e
  exact chain_action (c:=openFrame hm hb F) (c':=chain (merge hm r d h) u) f e

theorem bounded (hd : 2≤d) (hc : 2≤d+h) (hs : r+(d+h)≤2*M) (ht : 1<t)
    (hp : 0≤η) {p : Body}
    (htwo : PortAction p.2
      (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1≤d+h by omega) 1)
      (InteractionLayerNext.Order.column (show 1≤d+h by omega) t) η)
    (ψ : Words (Source M r d h w)) :
    ‖Tail.child hc 1 t v ψ‖ ≤ ‖ψ‖ := by
  have q := (htwo.reindex (RowRecursionChild.res (M:=M) (r:=r) (c:=d+h) (v:=v))).carry hp Tail.badge
  obtain ⟨_,_,q⟩ := q
  have g := (q _ id (fun j => postGood M w r d h v t ψ j.val)).1
  have hy := Tail.child_norm (by omega) hc hs ht v ψ
  simp only [Tail.child,order_eq] at hy ⊢
  exact g.trans_le hy

theorem apply_link (hm : 1≤M) (hs : r+(d+h)≤2*M) (hd : 2≤d) (hc : 2≤d+h)
    (ha : 1≤RowRecursionChild.cap M (d+h) v) (hb : 1≤d*v) (he : 0≤ε) (hg : 0≤δ) (ht : 1<t)
    (hE : Enc E (RowRecursionChild.cap M (d+h) v) (d+h) v (by omega) ε)
    (hF : Enc F (d*v) d v (by omega) δ)
    (hp : 0≤η) {p : Body}
    (htwo : PortAction p.2
      (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1≤d+h by omega) 1)
      (InteractionLayerNext.Order.column (show 1≤d+h by omega) t) η)
    (ψ : Words (Source M r d h w)) :
    Maps (link hm r d h v ha hb E F) (narrow hd 1 t v ψ)
      (Tail.child hc 1 t v ψ) ((δ+ε)*‖ψ‖) := by
  have e := link_port hm hs hd hc ha hb he hg hE hF
  have f := coherent (p:=link hm r d h v ha hb E F) hd hc ht ψ e
  exact f.2.weaken (mul_le_mul_of_nonneg_left (bounded hd hc hs ht hp (p:=p) htwo ψ)
    (add_nonneg hg he))

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Full
section

/-! The full action on arbitrary amplitudes, in both directions, using
the four scheduled basis changes and one use of each rectangular encoder. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Insertion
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

def joinBody (T : Machine) (z : ℕ) (p : Body) : Body :=
  chain (binaryPass T z) (chain p (Tail.printer T z))

theorem full_action (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ N)
    (x : Input L M u s w) (ha : 0 < A) (hA : (A+1)*L ≤ N)
    (hm : (M:ℝ) ≤ Real.exp N) (hs : ((s+w:ℕ):ℝ) ≤ Real.exp N)
    (hg : G ≤ N^t) (hi : Installed V lib N M (s+w) G R δ)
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
      Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) ε := by
  intro r d h v hd hc hM hv z b p ε hE hF
  obtain ⟨_,_,_,first,last⟩ := physical ht hT hn x ha hA hm hs hg hi hm' hL ψ
  obtain ⟨⟨_,_,h₂,_⟩,_⟩ := Calls.installed ht hT hn x ha hA hm hs hg hi
  have s' : r+(d+h) ≤ 2*M := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from le_trans (by decide) x.scale)
  have ht' := AppendInsert.parameter_gt l (RowRecursionPrice.cut_ok x).2.1
  have middle := apply_link hM s' hd hc (le_min hM (Nat.mul_pos (by omega) hv))
    (Nat.mul_pos (by omega) hv) hη hζ ht' hE hF (η:=tolerance A L) (Real.exp_pos _).le
    (p:=execute T 2 z) h₂ ψ
  have out : Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) ε :=
    (first.seq (middle.seq last)).weaken (by unfold ε; exact le_of_eq (by ring))
  exact ⟨out,out.reverse⟩

end FourierSchur.RecursiveCompiler.Insertion

end
end
