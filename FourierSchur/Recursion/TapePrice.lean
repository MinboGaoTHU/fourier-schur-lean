import FourierSchur.CircuitAssembly.PhysicalRowSupply
import FourierSchur.RowOperations.RowExtensionPrinterChain
import FourierSchur.Recursion.Termination

-- Recursive Compiler Tape Price
section

/-! Exact billing under the embeddings used by the binary printer.
A physical gate list is charged directly against its own trace. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical SmallUniform
open RowExtension (Paid)
open InteractionLayerNext (chain Trace)
open RowRecursionLedger (Under)
open CircuitPrinter (Family)
variable {V : Family} {lib : Library} {M d N D B J J' K K' n : ℕ} {H : ℝ}
  {x y : Cell} {l : List ℕ} {c : Circuit n}

theorem serial (f : Paid lib x.2 J K H) (g : Paid lib y.2 J' K' H) :
    Paid lib (chain x y).2 (J+J') (K+K') H :=
  (f.layout (widenLayout (le_max_left x.1 y.1))).append (g.layout (widenLayout (le_max_right x.1 y.1)))

theorem spectator (f : Paid lib x.2 J K H) (m : ℕ) :
    Paid lib (leave m x).2 J K H := f.layout (GridFlagAux.turn (Control.flat m x.1))

theorem traced (f : Trace V lib N M d D B H x l) :
    x.1 ≤ B ∧ Paid lib x.2 B B H := by
  obtain ⟨hw,_,⟨g,hg,hc,_⟩,hs,hp⟩ := f
  exact ⟨hw,g,hg,l,⟨hs,hp⟩,hc⟩

theorem control (f : Paid lib c J K H) :
    ∃ D : Circuit (n+1), Paid (Under lib) D (22*J) K H ∧
      D.length ≤ 22*c.length ∧ ∀ a b, run D (RowRecursionBoundary.branches a b) =
        RowRecursionBoundary.branches (run c a) b := by
  obtain ⟨j,hj,l,hl,hb⟩ := f
  obtain ⟨D,k,hk,g,hp,ha⟩ := RowExtension.guard_length hb
  exact ⟨D,⟨k,hk.trans (Nat.mul_le_mul_left 22 hj),l,hl,g⟩,hp,ha⟩

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Four
section

/-! All four ordered calls have a separate bound on the ordinary gates
and on the dimension squares, regardless of their compiled length. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (Installed Printed)
open InteractionLayerNext.Rows (pack execute)
open MainPhysical (Ordered)
open TransformReduction (Machine)
open RowRecursionPrice (Input changes)
variable {V T : Machine} {M N G R t K e B L u s w : ℕ} {A H δ : ℝ} {lib : Library}

def line (lib : Library) (B : ℕ) (H : ℝ) (c : Cell) : Prop :=
  c.1 ≤ B ∧ Paid lib c.2 B B H

def four (T : Machine) (lib : Library) (B : ℕ) (H : ℝ) (z : ℕ) :=
  line lib B H (execute T 0 z) ∧ line lib B H (execute T 1 z) ∧
  line lib B H (execute T 2 z) ∧ line lib B H (execute T 3 z)

theorem issue (ht : Printed T) (hT : Ordered V T t K e) (hn : K≤N)
    (x : Input L M u s w) (ha : 0<A) (hA : (A+1)*L≤N)
    (hm : (M:ℝ)≤Real.exp N) (hs : ((s+w:ℕ):ℝ)≤Real.exp N)
    (hg : G≤N^t) (hi : Installed V lib N M (s+w) G R δ) :
    four T lib (M*N^e) (max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e) (pack N L M u s w) := by
  obtain ⟨_,_,_,bills,_,_,p⟩ := MainPhysical.Ports.audit ht hT hn x ha hA hm hs hg hi
  simp only [List.map_cons,List.map_nil] at p
  unfold changes at p
  obtain ⟨a,b,c,f⟩ := Calls.four p
  exact ⟨traced a.1,traced b.1,traced c.1,traced f.1⟩

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Open
section

/-! Separate ordinary routing from the charges of the four calls.
Removing both calls in a half leaves precisely its routing lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7100
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical RowExtensionPrinter
open RowExtension (Paid)
open InteractionLayerNext (chain chain_length)
open InteractionLayerNext.Rows (execute pack)
open RowRecursionPrice (Input width retained delta)
open TransformReduction (Machine)
variable {M r d c v B L u s w N : ℕ} {lib : Library} {H : ℝ} {T : Machine}

def empty : Cell := ⟨0,[]⟩

theorem routes (hm : 1≤M) (hn : r+d≤2*M) (hv : v≤M) :
    (separator hm hn).2.length + (cutter hm d v).2.length ≤ AppendRoute.fee M := by
  have h := pass_bill hm hn hv empty empty
  simp only [pass,chain_length,leave_length,empty,List.length_nil] at h
  omega

theorem tail_routes (hm : 1≤M) (hs : r+c≤2*M) :
    (Tail.undo hm hs).2.length +
      (Erase.gate (Stage.pairSize M) (RowHalvingPrint.pairBits M (r+c))).2.length ≤
      AppendRoute.fee M := by
  dsimp only [Erase.gate]
  have h := Tail.cost hm hs empty empty
  simp only [Tail.suffix,chain_length,leave_length,empty,List.length_nil] at h
  omega

theorem tail_pay (hm : 1≤M) (hs : r+c≤2*M) {a b : Cell}
    (ha : line lib B H a) (hb : line lib B H b) :
    Paid lib (Tail.suffix hm hs a b).2 (AppendRoute.fee M+2*B) (2*B) H := by
  let u := Tail.undo hm hs
  let v := Erase.gate (Stage.pairSize M) (RowHalvingPrint.pairBits M (r+c))
  have p := serial (x:=v) (y:=b) (Paid.gates lib v.2 H) hb.2
  have q := serial (x:=u) (y:=chain v b) (Paid.gates lib u.2 H) p
  have z := serial (x:=leave (Stage.header M) a) (y:=chain u (chain v b))
    (spectator (x:=a) ha.2 _) q
  rw [zero_add,zero_add,← two_mul] at z
  have f : u.2.length + v.2.length ≤ AppendRoute.fee M := tail_routes hm hs
  exact z.relax (by omega)

theorem last_pair (x : Input L M u s w) (h : four T lib B H (pack N L M u s w)) :
    Paid lib (Tail.printer T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) (2*B) H := by
  rw [Tail.exact_job x T N]
  exact tail_pay _ _ h.2.2.1 h.2.2.2

theorem pass_pay (hm : 1≤M) (hn : r+d≤2*M) (hv : v≤M) {a b : Cell}
    (ha : line lib B H a) (hb : line lib B H b) :
    Paid lib (pass hm hn v a b).2 (AppendRoute.fee M+2*B) (2*B) H := by
  let k := cutter hm d v
  let j := separator hm hn
  have p := serial (x:=leave (Stage.header M) b) (y:=k)
    (spectator (x:=b) hb.2 _) (Paid.gates lib k.2 H)
  have q := serial (x:=j) (y:=chain (leave (Stage.header M) b) k) (Paid.gates lib j.2 H) p
  have z := serial (x:=leave (Stage.pairSize M) a) (y:=chain j (chain (leave (Stage.header M) b) k))
    (spectator (x:=a) ha.2 _) q
  rw [add_zero,zero_add,← two_mul] at z
  have f : j.2.length+k.2.length ≤ AppendRoute.fee M := routes hm hn hv
  exact z.relax (by omega)

theorem first_pair (x : Input L M u s w) (h : four T lib B H (pack N L M u s w)) :
    Paid lib (binaryPass T (pack N L M u s w)).2 (AppendRoute.fee M+2*B) (2*B) H := by
  rw [pack_pass x T N]
  exact pass_pay _ _ (RowRecursionPrice.boundary_ok x).2.2 h.1 h.2.1

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Insert
section

/-! A reusable billing rule for the actual two rectangular ports. The
dimension lists pass through reindexing and through both inversions. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7300
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (chain chain_length)
open RowExtensionPrinter.Stage (header)
open Insertion (openFrame openChild pathBody link merge)
open RowRecursionPrice (Input width retained delta)
open InteractionLayerNext.Rows (pack)
open TransformReduction (Machine)
variable {M n r d h c v J K j k L u s w N : ℕ} {lib : Library}
  {H : ℝ} {x E F : Cell} {T : Machine}

theorem frame (hm : 1≤M) (hn : 1≤n) (p : Paid lib x.2 J K H) :
    Paid lib (openFrame hm hn x).2 (J+(pathBody hm hn).2.length) K H := by
  have f := serial (x:=Insertion.undo x) (y:=pathBody hm hn)
    p.dagger (Paid.gates lib (pathBody hm hn).2 H)
  rw [add_zero] at f
  exact spectator (x:=chain (Insertion.undo x) (pathBody hm hn)) f (header M)

theorem child (hm : 1≤M) (ha : 1≤RowRecursionChild.cap M c v) (p : Paid lib x.2 J K H) :
    Paid lib (openChild hm c v ha x).2
      ((Direct.shrink hm c v).2.length+(J+(pathBody hm ha).2.length)) K H := by
  have f := serial (x:=Direct.shrink hm c v) (y:=openFrame hm ha x)
    (Paid.gates lib _ H) (frame (x:=x) hm ha p)
  rw [zero_add] at f
  exact f

theorem insertion (hm : 1≤M) (hc : d+h≤2*M) (ha : 1≤RowRecursionChild.cap M (d+h) v)
    (hb : 1≤d*v) (hv : d*v≤M) (r : ℕ) (e : Paid lib E.2 J K H) (f : Paid lib F.2 j k H) :
    Paid lib (link hm r d h v ha hb E F).2 (AppendRoute.fee M+J+j) (k+K) H := by
  have q := serial (x:=merge hm r d h) (y:=Insertion.undo (openChild hm (d+h) v ha E))
    (Paid.gates lib _ H) (child (x:=E) hm ha e).dagger
  rw [zero_add] at q
  have z := serial (x:=openFrame hm hb F)
    (y:=chain (merge hm r d h) (Insertion.undo (openChild hm (d+h) v ha E))) (frame (x:=F) hm hb f) q
  have a := Insertion.link_bill hm hc ha hb hv r empty empty
  have b : (link hm r d h v ha hb empty empty).2.length ≤ AppendRoute.fee M := by
    have w : amount empty = 0 := rfl
    rw [w,zero_add,zero_add] at a
    exact (Nat.le_add_right _ _).trans a
  simp only [link,openChild,openFrame,Insertion.undo,chain_length,dagger_cost,leave_length,
    empty,List.length_nil] at b
  exact z.relax (by omega)

theorem linear (x : Input L M u s w) (p : four T lib J H (pack N L M u s w))
    (E F : Machine) (e : Paid lib (E (pack N L M u s w)).2 j K H)
    (f : Paid lib (F (pack N L M u s w)).2 k n H) :
    let z := pack N L M u s w
    Paid lib (Insertion.program T E F z).2 (3*AppendRoute.fee M+4*J+j+k) (4*J+n+K) H := by
  intro z
  have m : Paid lib (Insertion.work E F z).2 (AppendRoute.fee M+j+k) (n+K) H := by
    unfold z
    rw [Insertion.work_eq x]
    have hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
      (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
    exact insertion _ (by omega) _ _ (RowRecursionPrice.boundary_ok x).2.2 _ e f
  have q := serial (x:=Insertion.work E F z) (y:=Tail.printer T z) m (last_pair x p)
  have a := serial (x:=binaryPass T z) (y:=chain (Insertion.work E F z) (Tail.printer T z))
    (first_pair x p) q
  rw [show 2*J+(n+K+2*J)=4*J+n+K by omega] at a
  exact a.relax (by omega)

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Closed
section

/-! Build the controlled version by controlling each billed block
separately. The replacement agrees on the full Hilbert space. -/
set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical SmallUniform
open RowExtension (Paid)
open InteractionLayerNext (chain)
open RowRecursionLedger (Under)
open RowRecursionBoundary (branches)
open RowExtensionPrinter.Stage (header pairSize)
open Strict (halted remaining compiled decoding sized safe)
variable {M d r v J K B n : ℕ} {lib : Library} {H : ℝ} {c f m g : Cell}

theorem controller (p : Paid lib c.2 J K H) :
    ∃ D : Circuit (c.1+3), halted c D ∧ D.length ≤ 22*c.2.length ∧
      Paid (Under lib) D (22*J) K H := by
  have y := p.layout (widenLayout (Nat.le_add_right c.1 2))
  obtain ⟨D,b,hp,u⟩ := control y
  have q (z) : run D (branches 0 z) = branches 0 z := by rw [u,map_zero]
  refine ⟨D,⟨u,q,?_⟩,?_,b⟩
  · intro z
    apply (run D).injective
    rw [run_dagger,LinearIsometryEquiv.apply_symm_apply,q]
  · exact hp.trans_eq (congrArg (22*·) (Control.place_length _ _))

theorem identical {D D' : Circuit (c.1+3)} (a : halted c D) (b : halted c D') :
    run D = run D' := by
  apply LinearIsometryEquiv.ext
  intro z
  obtain ⟨x,y,rfl⟩ := RowExtension.branches_all z
  rw [a.1,b.1]

theorem glue (p : Cell) {x y : Circuit n} (h : run x = run y) :
    run (chain p ⟨n,x⟩).2 = run (chain p ⟨n,y⟩).2 := by
  have e : run (widen (le_max_right p.1 n) x) = run (widen (le_max_right p.1 n) y) := by
    unfold widen
    rw [Control.run_place,Control.run_place,h]
  apply LinearIsometryEquiv.ext
  intro z
  dsimp only [chain]
  erw [run_append,run_append,e]

theorem same_compiled (hm : 1≤M) (hn : r+d≤2*M) (v : ℕ) (c f m g : Cell)
    {D D' : Circuit ((remaining hm d v f m g).1+3)}
    (a : halted (remaining hm d v f m g) D) (b : halted (remaining hm d v f m g) D') :
    run (compiled hm hn v c f m g D).2 = run (compiled hm hn v c f m g D').2 := by
  have e := identical a b
  have q : run (Strict.trigger (sized hm d v f m g) (d*v) ++ D) =
      run (Strict.trigger (sized hm d v f m g) (d*v) ++ D') := by
    apply LinearIsometryEquiv.ext
    intro w
    rw [run_append,run_append,e]
  exact glue (leave (pairSize M) c) (glue (separator hm hn) q)

theorem all_remaining (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    (hf : line lib B H f) (hmid : Paid lib m.2 J K H)
    (hg : Paid lib g.2 (AppendRoute.fee M+2*B) (2*B) H) :
    Paid lib (remaining hm d v f m g).2 (2*AppendRoute.fee M+3*B+J) (3*B+K) H := by
  have p := serial (x:=leave (header M) f) (y:=cutter hm d (d*v))
    (spectator (x:=f) hf.2 _) (Paid.gates lib _ H)
  have q := serial (x:=m) (y:=g) hmid hg
  have z := serial (x:=decoding hm d v f) (y:=chain m g) p q
  rw [show B+0+(K+2*B)=3*B+K by omega] at z
  have b := routes hm hn hv
  exact z.relax (by omega)

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Stop
section

/-! Guarding the entire suffix multiplies ordinary cost by at most
twenty-two, and leaves the list of charged dimensions intact. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (chain)
open RowRecursionLedger (Under)
open RowExtensionPrinter.Stage (pairSize)
open Strict (halted remaining compiled sized safe trigger trigger_price)
open RowRecursionPrint (bits)
variable {M d r v J K B n : ℕ} {lib : Library} {H : ℝ} {c f m g : Cell}

def stoppedCost (M B J : ℕ) :=
  B+AppendRoute.fee M+(12*RowRecursionPrint.count (bits M)+3)+22*(2*AppendRoute.fee M+3*B+J)

theorem stopped_pay (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    (hc : line lib B H c) (hf : line lib B H f) (hmid : Paid lib m.2 J K H)
    (hg : Paid lib g.2 (AppendRoute.fee M+2*B) (2*B) H) :
    let u := remaining hm d v f m g
    ∃ D : Circuit (u.1+3), halted u D ∧
      (safe u (sized hm d v f m g) v D).2.length ≤
        12*RowRecursionPrint.count (bits M)+3+22*u.2.length ∧
      Paid (Under lib) (compiled hm hn v c f m g D).2 (stoppedCost M B J) (4*B+K) H := by
  intro u
  have p := all_remaining (f:=f) (m:=m) (g:=g) hm hn hv hf hmid hg
  obtain ⟨D,hD,hk,hd⟩ := controller (c:=u) p
  let e := sized hm d v f m g
  have a := trigger_price e (d*v)
  have t := (Paid.gates (Under lib) (trigger e (d*v)) H).append hd
  have t' := serial (x:=separator hm hn) (y:=safe u e v D) (Paid.gates (Under lib) _ H) t
  have z := serial (x:=leave (pairSize M) c) (y:=chain (separator hm hn) (safe u e v D))
    (spectator (x:=c) hc.2.under _) t'
  rw [show B+(0+(0+(3*B+K)))=4*B+K by omega] at z
  have b := routes hm hn hv
  refine ⟨D,hD,?_,z.relax ?_⟩
  · change (trigger e (d*v)++D).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add a hk
  · unfold stoppedCost
    omega

theorem transfer {x y : Cell} {a : ℕ} {p : Space n} {q : Space a} {ε : ℝ}
    (w : x.1=y.1) (e : HEq (run x.2) (run y.2)) (h : Maps x p q ε) :
    Maps y p q ε := by
  obtain ⟨b,x⟩ := x
  obtain ⟨c,y⟩ := y
  change b=c at w
  subst c
  have eq : run x = run y := eq_of_heq e
  obtain ⟨u,v,h⟩ := h
  exact ⟨u,v,by change ‖run y _ - _‖ ≤ _; rw [← eq]; exact h⟩

end FourierSchur.RecursiveCompiler.Ledger

end
end

-- Recursive Compiler Tape Both
section

/-! A physical accounting of the very same stopped circuit, with
generic costs for its recursive and boundary ports. Both orientations
reverse the actual occurrence list. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Ledger
open Model QueryPhysical
open RowExtension (Paid)
open InteractionLayerNext (chain)
open RowRecursionLedger (Under)
open InteractionLayerNext.Rows (pack execute)
open RowRecursionPrice (Input width retained delta)
open TransformReduction (Machine)
open RowCut (Words)
open Strict (halted remaining compiled certified)
open Insertion (link undo)
variable {L M u s w N B J K j k : ℕ} {lib : Library} {A H : ℝ} {T : Machine} {E F : Cell}

def result (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ) (E F : Cell)
    (lib : Library) (B J K j k : ℕ) (H : ℝ) : Prop :=
  let r := retained L u
  let d := 2*delta L u
  let v := width M u w
  let hd : 2≤d := by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega
  let hc : 2≤d+(s-u) := by omega
  let hm := (RowRecursionPrice.scale x).2.2.2
  let hv := (RowRecursionPrice.width_ok x).1
  let hs : r+(d+(s-u)) ≤ 2*M := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  let hn : r+d ≤ 2*M := by omega
  let z := pack N L M u s w
  let m := link hm r d (s-u) v (le_min hm (Nat.mul_pos (by omega) hv))
    (Nat.mul_pos (by omega) hv) E F
  let body := remaining hm d v (execute T 1 z) m (Tail.printer T z)
  ∃ D : Circuit (body.1+3), halted body D ∧
    let p := compiled hm hn v (execute T 0 z) (execute T 1 z) m (Tail.printer T z) D
    let cost := stoppedCost M B (AppendRoute.fee M+J+j)
    Paid (Under lib) p.2 cost (4*B+(k+K)) H ∧
    Paid (Under lib) (dagger p.2) cost (4*B+(k+K)) H ∧
    ∀ ψ : Words (RecursiveCompiler.Labels L M u s w),
      let err := Real.exp (-A*L)*‖ψ‖
      Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) err ∧
      Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) err

theorem realize (x : Input L M u s w)
    (p : four T lib B H (pack N L M u s w))
    (e : Paid lib E.2 J K H) (f : Paid lib F.2 j k H)
    (q : certified x T N A E F) : result x T N A E F lib B J K j k H := by
  let r := retained L u
  let d := 2*delta L u
  let v := width M u w
  have hd : 2≤d := by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega
  let hm := (RowRecursionPrice.scale x).2.2.2
  have hv : 1≤v := (RowRecursionPrice.width_ok x).1
  have hs : r+(d+(s-u)) ≤ 2*M := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  have hn : r+d ≤ 2*M := by omega
  have hb : d*v≤M := (RowRecursionPrice.boundary_ok x).2.2
  let z := pack N L M u s w
  let m := link hm r d (s-u) v (le_min hm (Nat.mul_pos (by omega) hv)) (Nat.mul_pos (by omega) hv) E F
  have hm' : Paid lib m.2 (AppendRoute.fee M+J+j) (k+K) H :=
    insertion (E:=E) (F:=F) hm (by omega) _ _ hb r e f
  let a := execute T 0 z
  let b := execute T 1 z
  let g := Tail.printer T z
  obtain ⟨D,hD,_,pd⟩ := stopped_pay (c:=a) (f:=b) (m:=m) (g:=g) hm hn hb p.1 p.2.1 hm' (last_pair x p)
  obtain ⟨C,hC,_,_,u⟩ := q
  have eq := same_compiled hm hn v a b m g hC hD
  refine ⟨D,hD,pd,pd.dagger,?_⟩
  intro ψ err
  have z' := transfer (x:=compiled hm hn v a b m g C) (y:=compiled hm hn v a b m g D)
    rfl (heq_of_eq eq) (u ψ).1
  exact ⟨z',z'.reverse⟩

end FourierSchur.RecursiveCompiler.Ledger

end
end
