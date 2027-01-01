import Reference.Recursion.Rotate
import Reference.Recursion.Direct

-- Recursive Compiler Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun x => ket (Visits.rows M (q x).2.val)) 0 := by sorry

def openFrame (hm : 1≤M) (hn : 1≤n) (F : Body) :=
  leave (header M) (chain (undo F) (pathBody hm hn))

theorem open_frame (hm : 1≤M) (hn : 1≤n) (hd : 2≤d) (hs : d≤2*M)
    (hg : 0≤δ) (hF : Enc F n d v (by omega) δ)
    {X : Type} (q : X → Inputs M d v) (hq : ∀ x, (q x).1.val≤n)
    (b : X → Bits (header M)) :
    PortAction (openFrame hm hn F).2
      (fun x => front (b x) (column hd 1 (RowRecursionChild.fit (q x) (hq x))))
      (fun x => front (b x) (ket (Visits.rows M (q x).2.val))) δ := by sorry

theorem start_eq (a : Pair M r d h v) :
    front (tags (left a)) (ket (Visits.rows M (res (left a)).2.val)) = ket (startBits a) := by sorry

theorem boundary (hm : 1≤M) (hn : 1≤d*v) (hd : 2≤d) (hs : d≤2*M)
    (hg : 0≤δ) (hF : Enc F (d*v) d v (by omega) δ) :
    PortAction (openFrame hm hn F).2 (start (M:=M) (r:=r) (h:=h) (v:=v) hd)
      (fun a => ket (startBits a)) δ := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Child
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (front (badge (right a)) (column hc 1 (fit (res (right a)) (bound _)))) := by sorry

theorem end_eq (a : Pair M r d h v) :
    front (badge (right a)) (ket (Visits.rows M (res (right a)).2.val)) = ket (endBits a) := by sorry

def openChild (hm : 1≤M) (c v : ℕ) (ha : 1≤RowRecursionChild.cap M c v) (E : Body) :=
  chain (shrink hm c v) (openFrame hm ha E)

theorem child (hm : 1≤M) (ha : 1≤RowRecursionChild.cap M (d+h) v) (hc : 2≤d+h) (hs : d+h≤2*M)
    (he : 0≤ε) (hE : Enc E (RowRecursionChild.cap M (d+h) v) (d+h) v (by omega) ε) :
    PortAction (openChild hm (d+h) v ha E).2 (finish (M:=M) (r:=r) (v:=v) hc)
      (fun a => ket (endBits a)) ε := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Link
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (start (M:=M) (r:=r) (h:=h) (v:=v) hd) (finish hc) (δ+ε) := by sorry

theorem bounded (hd : 2≤d) (hc : 2≤d+h) (hs : r+(d+h)≤2*M) (ht : 1<t)
    (hp : 0≤η) {p : Body}
    (htwo : PortAction p.2
      (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1≤d+h by omega) 1)
      (InteractionLayerNext.Order.column (show 1≤d+h by omega) t) η)
    (ψ : Words (Source M r d h w)) :
    ‖Tail.child hc 1 t v ψ‖ ≤ ‖ψ‖ := by sorry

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
      (Tail.child hc 1 t v ψ) ((δ+ε)*‖ψ‖) := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) ε := by sorry

end FourierSchur.RecursiveCompiler.Insertion

end
end
