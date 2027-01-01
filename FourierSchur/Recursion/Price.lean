import FourierSchur.Recursion.Rotate
import FourierSchur.Recursion.Direct
import FourierSchur.RowOperations.RowExtensionPrinterChain
import FourierSchur.Recursion.Boundary

-- Recursive Compiler Price
section

/-! Static widths and gate counts for the two stable partitions.
All estimates charge the actual number of padded wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform RowRecursionPrint
open RowRecursionPrint.Stage (allowance)
variable {M n : ℕ}

theorem lengths (hm : 1≤M) :
    bits M+1 ≤ allowance M ∧ Split.span M ≤ allowance M ∧
    RowExtensionPrinter.Stage.size M ≤ 3*allowance M := by
  have h : M*(bits M+1) ≤ allowance M := Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)
  have b := (Nat.le_mul_of_pos_left (bits M+1) hm).trans h
  have s : Split.span M ≤ allowance M := (Nat.mul_le_mul_left M (AppendRoute.size_le M)).trans h
  refine ⟨b,s,?_⟩
  unfold RowExtensionPrinter.Stage.size
  omega

theorem converter (hm : 1≤M) (hn : n≤2*M+1) :
    RowExtensionPrinter.space M n ≤ 41*allowance M ∧
    RowExtensionPrinter.cost M n ≤ 870*allowance M := by
  obtain ⟨b,s,_⟩ := lengths hm
  have h : M ≤ allowance M := Nat.le_mul_of_pos_right _ (by positivity)
  have a : RowExtensionPrinter.amount M ≤ 36*allowance M := by
    unfold RowExtensionPrinter.amount RowExtensionPrinter.fee countPair sumFee
    have he : M*Split.digitWidth M ≤ allowance M := s
    nlinarith only [hm,h,he]
  have c : M*RowExtensionPrinter.dim n ≤ allowance M :=
    (Nat.mul_le_mul_left M (Nat.clog_mono_right 2 hn)).trans s
  have x : RowExtensionPrinter.span M n ≤ 2*allowance M :=
    (Nat.add_le_add (Nat.le_of_succ_le b) c).trans (two_mul _).ge
  have y : RowExtensionPrinter.span M (2*M+1) ≤ 2*allowance M :=
    (Nat.add_le_add (Nat.le_of_succ_le b) s).trans (two_mul _).ge
  unfold RowExtensionPrinter.space RowExtensionPrinter.cost
  omega

theorem split_charge (hm : 1≤M) :
    Stream.budget M (RowExtensionPrinter.Stage.size M) (bits M) +
      6*Stream.full M (RowExtensionPrinter.Stage.size M) (bits M) ≤ 160000*allowance M := by
  obtain ⟨b,s,z⟩ := lengths hm
  have q := RowRecursionPrint.Stage.total_bound hm
  unfold RowRecursionPrint.Stage.cost RowRecursionPrint.Stage.room at q
  unfold Stream.budget Stream.work Stream.full Stream.room Stream.space Stream.size
    RowExtensionPrinter.Layout.room RowExtensionPrinter.Layout.work RowExtensionPrinter.Layout.compact
  omega

theorem rotated_charge (hm : 1≤M) (r d : ℕ) :
    amount (Rotation.read hm r d) ≤ 170000*allowance M := by
  obtain ⟨b,s,z⟩ := lengths hm
  obtain ⟨p,u⟩ := converter hm (n:=2*M+1) le_rfl
  have f : Mark.bank M ≤ 41*allowance M := p
  have t : Mark.blocks M ≤ 86*allowance M := by
    unfold Mark.blocks RowExtensionPrinter.Layout.work Mark.prefixSize
    omega
  have y := (Direct.header_cost hm d r).1
  have g : Mark.room M ≤ 95*allowance M := by
    change Mark.blocks M + RowExtensionPrinter.Stage.header M + 2 + 1 ≤ _
    omega
  have a := Rotation.charge_pair hm r d
  have c := split_charge hm
  unfold amount
  change _ + 6*max (Mark.room M) (Stream.full M (RowExtensionPrinter.Stage.size M) (bits M)) ≤ _
  omega

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Route Print
section

/-! The route printer receives the capacity in binary. Lengths and
row digits are quantum data, including for both inverse scans. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open InteractionLayerNext (Printed chain_printed)
open RowExtensionPrinter RowRecursionPrint
variable {L : ℕ → ℕ}

theorem lane_fast (m : Fast L) : Fast (fun q => lane (L q)) :=
  RowExtensionPrinter.space_fast m (nplus m (fast_const 1))

theorem enter_printed (m : Fast L) (hm : ∀ q, 1≤L q) :
    Printed (fun q => ⟨inputRoom (L q),enter (hm q)⟩) := by
  have z := fast_const (α:=ℕ) (0:ℕ)
  have b := bits_fast m
  have h := Load.print z b (nprod m b) (nplus z b) (lane_fast m)
    (fun q => Mark.nonempty (hm q)) (fun _ => le_rfl) (fun _ => start _)
  exact ⟨Load.room_fast z b (nprod m b) (nplus z b) (lane_fast m),h,TMAdjoint.uniform_dagger h⟩

theorem leave_printed (m : Fast L) (hm : ∀ q, 1≤L q) :
    Printed (fun q => ⟨outputRoom (L q),leave (hm q)⟩) := by
  have z := fast_const (α:=ℕ) (0:ℕ)
  have b := bits_fast m
  have h := Layout.print z b z (Split.span_fast m) (nplus z b) (lane_fast m)
    (fun q => Mark.nonempty (hm q)) (fun _ => le_rfl) (fun _ => final _)
  exact ⟨Layout.room_fast z b z (Split.span_fast m) (nplus z b) (lane_fast m),h,TMAdjoint.uniform_dagger h⟩

theorem change_printed (m : Fast L) (hm : ∀ q, 1≤L q) :
    Printed (fun q => ⟨stageWidth (L q),changeBoth (hm q)⟩) := by
  have z := fast_const (α:=ℕ) (0:ℕ)
  have k := nplus m (fast_const 1)
  have w := lane_fast m
  have b := nplus z (bits_fast m)
  have h := converter_print m k z k hm (fun q => by omega)
  have e : Uniform parameters (fun q => stageWidth (L q)) (fun q => changeBoth (hm q)) :=
    carry_uniform (together_print w w h h) b
  exact ⟨Layout.work_fast b w,e,TMAdjoint.uniform_dagger e⟩

theorem route_printed (m : Fast L) (hm : ∀ q, 1≤L q) : Printed (fun q => route (hm q)) := by
  have s : Printed (fun q => ⟨Scan.space (L q) 0,Scan.gates (hm q) 0⟩) :=
    ⟨Scan.space_fast m (fast_const 0),Scan.gates_print m (fast_const 0) hm,
      TMAdjoint.uniform_dagger (Scan.gates_print m (fast_const 0) hm)⟩
  have k := chain_printed (leave_printed m hm) (Insertion.inverse_print s)
  exact chain_printed (printed m hm) (chain_printed (enter_printed m hm)
    (chain_printed (change_printed m hm) k))

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Merge Bill
section

/-! Charge the rotations, recovery of lengths, disposal of the old
clock, and inverse stable partition on the exact concatenated circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform RowRecursionPrint
open RowRecursionPrint.Stage (allowance)
open RowExtensionPrinter.Stage (size)
open Tail (Body)
variable {M : ℕ}

theorem undo_amount (p : Body) : amount (undo p) = amount p := by
  simp only [amount,undo,dagger_cost]

theorem scan_bound (hm : 1≤M) :
    (Scan.gates hm 0).length + 6*Scan.space M 0 ≤ 100000*allowance M := by
  have a := RowRecursionPrint.Stage.total_bound hm
  have b := (Scan.cost hm 0).2
  unfold RowRecursionPrint.Stage.cost RowRecursionPrint.Stage.room at a
  omega

theorem clock_bound (hm : 1≤M) :
    (Clock.gates hm).length + 6*Clock.room M ≤ 100018*allowance M ∧
    (Clock.fill hm).length + 6*Clock.bank M ≤ 200*allowance M := by
  obtain ⟨b,s,z⟩ := lengths hm
  have f := scan_bound hm
  have g := Clock.charge hm
  constructor
  · unfold Clock.gates
    erw [widen_length,SchurControl.length]
    unfold Clock.room
    omega
  · refine (Nat.add_le_add g le_rfl).trans ?_
    unfold Clock.bank Clock.extra Clock.size
    omega

theorem gate_bound (hm : 1≤M) (r d : ℕ) :
    amount (gates hm r d) ≤ 261000*allowance M := by
  obtain ⟨b,c⟩ := clock_bound hm
  have k := (Stream.cost hm (Mark.nonempty hm) (size M) (r+d))
  have e := split_charge hm
  unfold gates
  refine (amount_chain _ _).trans ((Nat.add_le_add le_rfl (amount_chain _ _)).trans ?_)
  simp only [amount,dagger_cost]
  omega

theorem merge_bound (hm : 1≤M) (r d h : ℕ) :
    amount (merge hm r d h) ≤ 601000*allowance M := by
  have b := rotated_charge hm r d
  have c := rotated_charge hm r (d+h)
  have g := gate_bound hm r d
  unfold merge
  refine (amount_chain _ _).trans ((Nat.add_le_add le_rfl (amount_chain _ _)).trans ?_)
  rw [undo_amount]
  omega

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Route Bill
section

/-! Length and scratch-space accounting of the two complete path readers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Visits
open Model SmallUniform RowRecursionPrint
open RowRecursionPrint.Stage (allowance)
open RowExtensionPrinter
open InteractionLayerNext (chain)
variable {M : ℕ}

theorem readers (hm : 1≤M) :
    (enter hm).length + 6*inputRoom M ≤ 900*allowance M ∧
    (leave hm).length + 6*outputRoom M ≤ 900*allowance M ∧
    (changeBoth hm).length + 6*stageWidth M ≤ 2300*allowance M := by
  obtain ⟨a,b,_⟩ := Insertion.lengths hm
  obtain ⟨l,c⟩ := Insertion.converter hm (n:=M+1) (by omega)
  have h := (Nat.mul_le_mul_left M (Nat.le_succ (bits M))).trans (simple M)
  have p : stageWidth M ≤ 83*allowance M := by
    unfold stageWidth Layout.work clockSpace lane
    omega
  have u : Load.compact 0 (bits M) (M*bits M) ≤ 4*allowance M := by
    unfold Load.compact
    omega
  have v : Layout.compact 0 (bits M) 0 (Split.span M) ≤ 3*allowance M := by
    unfold Layout.compact
    omega
  have e : (enter hm).length ≤ 48+Load.compact 0 (bits M) (M*bits M)+2*stageWidth M :=
    Load.price (Mark.nonempty hm) (show 0+bits M ≤ clockSpace M from le_rfl) (start M)
  have f : (leave hm).length ≤ 48+stageWidth M+2*Layout.compact 0 (bits M) 0 (Split.span M) :=
    Layout.price (Mark.nonempty hm) (show 0+bits M ≤ clockSpace M from le_rfl) (final M)
  have g : (laneGate hm).length ≤ RowExtensionPrinter.cost M (M+1) :=
    (RowExtensionPrinter.length hm (show M+1≤2*M+1 by omega) 0 (M+1)).2
  refine ⟨?_,?_,?_⟩
  · change _ + 6*(Load.compact 0 (bits M) (M*bits M)+stageWidth M+2+1) ≤ _
    omega
  · change _ + 6*(stageWidth M+Layout.compact 0 (bits M) 0 (Split.span M)+2+1) ≤ _
    omega
  · unfold changeBoth
    erw [together_length,together_length,List.length_nil]
    omega

theorem route_cost (hm : 1≤M) :
    RecursiveCompiler.amount (route hm) ≤ 120000*allowance M := by
  obtain ⟨a,b,c⟩ := readers hm
  have s := Insertion.scan_bound hm
  have e := charge hm
  unfold route body
  refine (amount_chain _ _).trans ((Nat.add_le_add le_rfl (amount_chain _ _)).trans ?_)
  refine (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (amount_chain _ _))).trans ?_
  refine (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (amount_chain _ _)))).trans ?_
  simp only [RecursiveCompiler.amount,dagger_cost]
  omega

end FourierSchur.RecursiveCompiler.Visits

end
end

-- Recursive Compiler Combined Bill
section

/-! Each rectangular encoder occurs once. Widening, tags, path
conversion, insertion, and the two clocks fit one local allowance. -/
set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform
open RowExtensionPrinter.Stage (header tagPos)
open RowRecursionPrint.Stage (allowance)
open Tail (Body)
open Direct (shrink frames frame_bound header_cost)
variable {M n r d h v c : ℕ}

theorem frame_bill (hm : 1≤M) (hn : 1≤n) (h : n≤M) (F : Body) :
    amount (openFrame hm hn F) ≤ amount F + 121000*allowance M := by
  have hM : 1 ≤ allowance M := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  have hw := frame_bound hm hn h
  have hw' := frame_bound hm hm le_rfl
  have f : amount (frames hn hm) ≤ 400*allowance M := by
    change (Frames.circuit hn hm).length + 6*Frames.room n M ≤ _
    refine (Nat.add_le_add (Frames.cost hn hm) le_rfl).trans ?_
    unfold Frames.room
    omega
  have z := (amount_chain (frames hn hm) (Visits.route hm)).trans
    (Nat.add_le_add f (Visits.route_cost hm))
  have u := amount_chain (undo F) (pathBody hm hn)
  rw [undo_amount] at u
  have y := (header_cost hm 0 0).1
  unfold pathBody at u
  rw [amount,openFrame,leave_length]
  change _ + 6*(header M + (InteractionLayerNext.chain (undo F) (pathBody hm hn)).1) ≤ _
  unfold pathBody
  unfold amount at u z ⊢
  omega

theorem child_bill (hm : 1≤M) (hs : c≤2*M) (ha : 1≤RowRecursionChild.cap M c v) (E : Body) :
    amount (openChild hm c v ha E) ≤ amount E + 122000*allowance M := by
  let a := RowRecursionChild.cap M c v
  have hM : 1 ≤ allowance M := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  have hh := (header_cost hm 0 c).1
  have s : amount (shrink hm c v) ≤ 300*allowance M := by
    have p := widths hm (r:=0) (d:=c) (by omega) (le_refl M)
    have q := widths hm (r:=0) (d:=c) (by omega) (show a ≤ M from min_le_left _ _)
    have z := Resize.cost (tagPos hm) M a c
    change (Resize.circuit (tagPos hm) M a c).length + 6*Resize.bank (header M) M a c ≤ _
    refine (Nat.add_le_add z le_rfl).trans ?_
    unfold Resize.bank
    omega
  unfold openChild
  refine (amount_chain _ _).trans ((Nat.add_le_add s (frame_bill hm ha (min_le_left _ _) E)).trans ?_)
  omega

theorem link_bill (hm : 1≤M) (hc : d+h≤2*M) (ha : 1≤RowRecursionChild.cap M (d+h) v)
    (hb : 1≤d*v) (hv : d*v≤M) (r : ℕ) (E F : Body) :
    amount (link hm r d h v ha hb E F) ≤ amount E + amount F + AppendRoute.fee M := by
  have f := frame_bill hm hb hv F
  have u := child_bill hm hc ha E
  have k := merge_bound hm r d h
  have y : AppendRoute.fee M = 15000000*allowance M := Nat.mul_assoc _ _ _
  unfold link
  refine (amount_chain _ _).trans ((Nat.add_le_add f (amount_chain _ _)).trans ?_)
  rw [undo_amount]
  omega

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Scope
section

/-! A total binary printer for the two actual encoders and all
intervening ordinary gates, using the same request for the four calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model SmallUniform EffectiveLibraryBits
open RowExtensionPrinter.Stage (header_fast tagPos)
open InteractionLayerNext (Printed chain_printed)
open RowExtension.Integrated (fields fields_fast)
open RowRecursionPrice (width)
open Tail (Body)
open EffectiveLibraryBinary (nat_sub)
open Direct (guard_pos)
variable {M D H R V N : ℕ → ℕ} {E F T : ℕ → Body}

theorem open_print (m : Fast M) (n : Fast N) (hm : ∀ q, 1≤M q) (hn : ∀ q, 1≤N q) (hf : Printed F) :
    Printed (fun q => openFrame (hm q) (hn q) (F q)) := by
  have a : Printed (fun q => Direct.frames (hn q) (hm q)) :=
    ⟨Frames.room_fast n m,Frames.print n m hn hm,TMAdjoint.uniform_dagger (Frames.print n m hn hm)⟩
  exact leave_printed (header_fast m) (chain_printed (inverse_print hf)
    (chain_printed a (Visits.route_printed m hm)))

theorem link_print (m : Fast M) (r : Fast R) (d : Fast D) (h : Fast H) (v : Fast V)
    (hm : ∀ q, 1≤M q) (ha : ∀ q, 1≤RowRecursionChild.cap (M q) (D q+H q) (V q))
    (hb : ∀ q, 1≤D q*V q) (he : Printed E) (hf : Printed F) :
    Printed (fun q => link (hm q) (R q) (D q) (H q) (V q) (ha q) (hb q) (E q) (F q)) := by
  have c := nplus d h
  have a : Fast (fun q => RowRecursionChild.cap (M q) (D q+H q) (V q)) :=
    RowExtensionPrinter.Stage.clip m (nprod c v)
  have p := header_fast m
  have g := Resize.print p m a c (fun q => tagPos (hm q))
  have j : Printed (fun q => Direct.shrink (hm q) (D q+H q) (V q)) :=
    ⟨Resize.bank_fast p m a c,g,TMAdjoint.uniform_dagger g⟩
  have k := chain_printed j (open_print m a hm ha he)
  exact chain_printed (open_print m (nprod d v) hm hb hf)
    (chain_printed (merge_printed m r d h hm) (inverse_print k))

def choose (M r d h v : ℕ) (E F : Body) :=
  link (M:=max 1 M) (guard_pos M) r (max 1 d) h (max 1 v)
    (le_min (guard_pos M) (Nat.mul_pos (lt_of_lt_of_le (guard_pos d) (Nat.le_add_right _ _)) (guard_pos v)))
    (Nat.mul_pos (guard_pos d) (guard_pos v)) E F

theorem choose_print (m : Fast M) (r : Fast R) (d : Fast D) (h : Fast H) (v : Fast V)
    (he : Printed E) (hf : Printed F) :
    Printed (fun q => choose (M q) (R q) (D q) (H q) (V q) (E q) (F q)) := by
  have k := fast_const (α:=ℕ) (1:ℕ)
  exact link_print (max_fast k m) r (max_fast k d) h (max_fast k v) (fun _ => guard_pos _)
    (fun _ => le_min (guard_pos _) (Nat.mul_pos (lt_of_lt_of_le (guard_pos _) (Nat.le_add_right _ _)) (guard_pos _)))
    (fun _ => Nat.mul_pos (guard_pos _) (guard_pos _)) he hf

def work (E F : ℕ → Body) (z : ℕ) :=
  let a := fields z
  choose a.1 a.2.1 a.2.2 (z.unpair.2.unpair.2.unpair.1-z.unpair.2.unpair.1.unpair.2)
    (Direct.requested z) (E z) (F z)

theorem work_print (he : Printed E) (hf : Printed F) : Printed (work E F) := by
  have p := TMPair.unpair.comp TMPair.unpair.snd
  have u := (TMPair.unpair.comp p.fst).snd
  have sw := TMPair.unpair.comp p.snd
  have v : Fast Direct.requested := RowHalvingPrint.width_fast fields_fast.fst u sw.snd
  have h := nat_sub.comp (sw.fst.pair u)
  exact choose_print fields_fast.fst fields_fast.snd.fst fields_fast.snd.snd h v he hf

def program (T E F : ℕ → Body) (z : ℕ) := joinBody T z (work E F z)

theorem program_printed (ht : Printed T) (he : Printed E) (hf : Printed F) :
    Printed (program T E F) :=
  chain_printed (binaryPass_printed ht) (chain_printed (work_print he hf) (Tail.printed ht))

end FourierSchur.RecursiveCompiler.Insertion

end
end

-- Recursive Compiler Interface
section

/-! The requested fields yield the same gates in the binary construction
and the estimates. All references to encoders use their charged frames. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Insertion
open Model
open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input width retained delta tolerance)
open RowExtension.Integrated (fields)
open Tail (Body)
variable {M r d h v L u s w N : ℕ} {A : ℝ}

theorem choose_eq (hm : 1≤M) (hd : 1≤d) (hv : 1≤v) (r h : ℕ) (E F : Body) :
    choose M r d h v E F =
      link hm r d h v (le_min hm (Nat.mul_pos (by omega) hv)) (Nat.mul_pos hd hv) E F := by
  have e (a b c : ℕ) (f : 1≤a) (g : 1≤RowRecursionChild.cap a (b+h) c) (i : 1≤b*c)
      (ea : a=M) (eb : b=d) (ec : c=v) :
      link f r b h c g i E F =
      link hm r d h v (le_min hm (Nat.mul_pos (by omega) hv)) (Nat.mul_pos hd hv) E F := by
    subst a b c
    rfl
  exact e (max 1 M) (max 1 d) (max 1 v) (le_max_left _ _)
    (le_min (le_max_left _ _) (Nat.mul_pos
      (show 0<max 1 d+h by omega) (Direct.guard_pos _)))
    (Nat.mul_pos (Direct.guard_pos _) (Direct.guard_pos _))
    (max_eq_right hm) (max_eq_right hd) (max_eq_right hv)

theorem work_eq (x : Input L M u s w) (E F : ℕ → Body) (N : ℕ) :
    let d := 2*delta L u
    let v := width M u w
    let hd : 1≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hv := (RowRecursionPrice.width_ok x).1
    let z := pack N L M u s w
    work E F z = link hm (retained L u) d (s-u) v
      (le_min hm (Nat.mul_pos (by omega) hv)) (Nat.mul_pos hd hv) (E z) (F z) := by
  intro d v hd hm hv z
  simp only [work,z,fields,Direct.requested,pack,Nat.unpair_pair]
  exact choose_eq hm hd hv _ _ _ _

theorem work_bill (x : Input L M u s w) (E F : ℕ → Body) (N : ℕ) :
    let z := pack N L M u s w
    amount (work E F z) ≤ amount (E z)+amount (F z)+AppendRoute.fee M := by
  intro z
  have h := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  unfold z
  rw [work_eq x]
  exact link_bill _ (by omega) _ _ (RowRecursionPrice.boundary_ok x).2.2 _ _ _

theorem errors (hL : 7≤(L:ℝ)) :
    6*tolerance A L+tolerance A L+tolerance A L ≤ Real.exp (-A*L) := by
  have hp : 8 ≤ Real.exp L := by linarith [Real.add_one_le_exp (L:ℝ)]
  have e := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-((A+1)*L))).le
  rw [← Real.exp_add,show L + -((A+1)*L) = -A*L by ring] at e
  unfold tolerance
  linarith only [e]

end FourierSchur.RecursiveCompiler.Insertion

end
end
