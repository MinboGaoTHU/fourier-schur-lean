import FourierSchur.Recursion.LatchUpper
set_option Elab.async true

-- Recursive Compiler Latch Input
section

/-! Both runs use the same device library. The spare calls the reverse list first. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}

theorem guarded_paid (p : Paid lib F J K H) :
    Paid lib (guardList F) (2*J+14*(n+1)+2) (2*K) H := by
  obtain ⟨i,hi,q,a,b⟩ := p
  have w := Switch.arm_bill b
  have g := Billed.gates (lib:=Extended lib) (invert ((n+1)+(n+1)))
  have t := (g.seq w).seq g
  rw [List.nil_append,List.append_nil] at t
  have s : (invert ((n+1)+(n+1))).length = 1 := rfl
  refine ⟨_,?_,q.reverse++q,?_,t⟩
  · omega
  · rw [two_mul]
    exact a.flip.join a

def guardCost (M n J : ℕ) :=
  12*RowRecursionPrint.count (RowRecursionPrint.bits M)+5+2*J+14*(n+1)

theorem latch_paid {c : Cell} (e : fits M d c.1) (v : ℕ) (p : Paid lib c.2 J K H) :
    Paid lib (latch c e v).2 (guardCost M c.1 J) (2*K) H := by
  let u := compare (room e) (d*v)
  have a := serial (x:=u) (y:=echo c) (Paid.gates lib u.2 H) (guarded_paid p)
  rw [Nat.zero_add] at a
  have h : u.2.length ≤ 12*RowRecursionPrint.count (RowRecursionPrint.bits M)+3 :=
    trigger_price _ _
  exact a.relax (by unfold guardCost; omega)

def fullCost (M n b J : ℕ) :=
  b+AppendRoute.fee M+guardCost M n (2*AppendRoute.fee M+3*b+J)

theorem install_paid {c f m g : Cell} (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    (hc : line lib b H c) (hf : line lib b H f) (hmid : Paid lib m.2 J K H)
    (hg : Paid lib g.2 (AppendRoute.fee M+2*b) (2*b) H) :
    Paid lib (install hm hn v c f m g).2
      (fullCost M (remaining hm d v f m g).1 b J) (7*b+2*K) H := by
  let a := leave (Stage.pairSize M) c
  let u := remaining hm d v f m g
  let z := latch u (sized hm d v f m g) v
  have p := Ledger.all_remaining (f:=f) (m:=m) (g:=g) hm hn hv hf hmid hg
  have t := latch_paid (c:=u) (sized hm d v f m g) v p
  have g₀ := serial (x:=separator hm hn) (y:=z) (Paid.gates lib _ H) t
  have k := serial (x:=a) (y:=chain (separator hm hn) z) (spectator (x:=c) hc.2 _) g₀
  rw [show b+(0+2*(3*b+K))=7*b+2*K by omega] at k
  have h := Ledger.routes hm hn hv
  exact k.relax (by unfold fullCost;dsimp only [u];omega)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Output
section

/-! Bound the extra wires of the stop test independently of the cost per physical query. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}
open InteractionLayerNext (chain_width)

theorem decode_width (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M) {a : Cell} (ha : a.1 ≤ b) :
    (decoding hm d v a).1 ≤ AppendRoute.fee M+b := by
  have p := pass_bill hm hn hv Ledger.empty Ledger.empty
  simp only [pass,chain_width,Ledger.empty,leave, List.length_nil] at p
  simp only [decoding,chain_width,leave]
  omega

theorem finish_width (hm : 1≤M) (hs : r+h≤2*M) {a c : Cell} (ha : a.1 ≤ b) (hc : c.1 ≤ b) :
    (Tail.suffix hm hs a c).1 ≤ AppendRoute.fee M+b := by
  have p := Tail.cost hm hs Ledger.empty Ledger.empty
  simp only [Tail.suffix,chain_width,Ledger.empty,leave,List.length_nil] at p
  simp only [Tail.suffix,chain_width,leave]
  omega

theorem rest_width (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    {f m g : Cell} (hf : f.1≤b) (hg : g.1≤AppendRoute.fee M+b) :
    (remaining hm d v f m g).1 ≤ AppendRoute.fee M+b+amount m := by
  have a := decode_width hm hn hv hf
  unfold remaining amount
  rw [chain_width,chain_width]
  omega

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Suffix
section

/-! Only the widths of the two supplied subroutines are charged for spectator wires. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}
open InteractionLayerNext (chain_width)
open Insertion (link openFrame openChild undo)

theorem link_width (hm : 1≤M) (hc : d+h≤2*M) (ha : 1≤RowRecursionChild.cap M (d+h) v)
    (hb : 1≤d*v) (hv : d*v≤M) (r : ℕ) (E F : Cell) :
    (link hm r d h v ha hb E F).1 ≤ AppendRoute.fee M+E.1+F.1 := by
  have q := Insertion.link_bill hm hc ha hb hv r Ledger.empty Ledger.empty
  simp only [amount,link,openFrame,openChild,undo,chain_width,leave,Ledger.empty,List.length_nil] at q
  simp only [link,openFrame,openChild,undo,chain_width,leave]
  omega

theorem packed_width (x : Input L M r s w) (h : (M:ℝ) ≤ Real.exp N) :
    let z := pack N L M r s w
    (Lane.dispatch z).1 ≤ Lane.coefficient*M*(N+2)^5 + (Binary.actual z).1 := by
  have hd : 2≤2*delta L r := by have := (RowRecursionPrice.cut_ok x).2.1; omega
  have hv := (RowRecursionPrice.width_ok x).1
  have a := Nat.le_mul_of_pos_right (2*delta L r) hv
  have b := Nat.le_mul_of_pos_left (width M r w) (by omega : 0<2*delta L r)
  have u : 2*delta L r * width M r w ≤ M := (RowRecursionPrice.boundary_ok x).2.2
  dsimp only
  rw [Lane.on_pack hd hv,Binary.decode]
  exact (rectangle_width (hd.trans a) hd a b ((Nat.cast_le.mpr u).trans h)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)) _)

theorem merge_width (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N) (E : ℕ → Cell) :
    let z := pack N L M r s w
    (Insertion.work E Lane.dispatch z).1 ≤
      AppendRoute.fee M+(E z).1+(Lane.coefficient*M*(N+2)^5+(Binary.actual z).1) := by
  dsimp only
  rw [Insertion.work_eq x]
  have hs := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  exact (link_width _ (by omega) _ _ (RowRecursionPrice.boundary_ok x).2.2 _ _ _).trans
    (Nat.add_le_add_left (packed_width x h) _)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Vacuum
section

/-! Execute the same program on a requested address and discharge the vacuum and width conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}
open Direct (Enc)
variable {A B : ℝ}

theorem pipeline_receipt (x : Input L M r s w) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (h₇ : 7≤(L:ℝ)) (hA : 840+5*B+(A+1)≤(L:ℝ))
    (hf : Calls.Family x T N (tolerance A L)) (E : ℕ → Cell) :
    let d := 2*delta L r
    let v := width M r w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    let z := pack N L M r s w
    Enc (E z) (RowRecursionChild.cap M (d+(s-r)) v) (d+(s-r)) v (by omega) (tolerance A L) →
    Enc (Lane.dispatch z) (d*v) d v (by omega) (tolerance A L) →
    receipt x T N A (E z) (Lane.dispatch z)
      (pipeline T E (Insertion.timestamp (pack (2^N) L M r s w))) := by
  intro d v hd z hE hF
  rw [on_request x,Insertion.work_eq x]
  exact prove x hM h₇ hA hf _ _ hE hF

theorem bound_rest (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M)
    {f m g : Cell} (hf : f.1≤b) (hg : g.1≤AppendRoute.fee M+b)
    (ha : m.1 ≤ AppendRoute.fee M+J) :
    (remaining hm d v f m g).1 ≤ AppendRoute.fee M+b+J := by
  have a := decode_width hm hn hv hf
  unfold remaining
  rw [InteractionLayerNext.chain_width,InteractionLayerNext.chain_width]
  omega

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Cost
section

/-! Separate the ordinary charges for the child and Fourier calls, in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}
def fixed (M N b : ℕ) :=
  21*AppendRoute.fee M+21*b+12*RowRecursionPrint.count (RowRecursionPrint.bits M)+19+
    16*(Lane.coefficient*M*(N+2)^5)

def surcharge (a c J j : ℕ) := 2*J+6*j+14*(a+c)

theorem paid_run (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N)
    (p : four T lib b H (pack N L M r s w))
    (e : Paid lib (E (pack N L M r s w)).2 J K H)
    (u : Paid lib (Binary.actual (pack N L M r s w)).2 j k H) :
    let z := pack N L M r s w
    let a := pipeline T E (Insertion.timestamp (pack (2^N) L M r s w))
    Paid lib a.2 (fixed M N b+surcharge (E z).1 (Binary.actual z).1 J j)
      (7*b+2*(3*k+K)) H := by
  intro z a
  let hm := (RowRecursionPrice.scale x).2.2.2
  have hn : retained L r+2*delta L r≤2*M := by
    have q := (RowRecursionPrice.dimensions x).1.trans_le x.site
    omega
  have hv : 2*delta L r*width M r w ≤ M := (RowRecursionPrice.boundary_ok x).2.2
  have hg : (Tail.printer T z).1 ≤ AppendRoute.fee M+b := by
    unfold z
    rw [Tail.exact_job x T N]
    exact finish_width _ _ p.2.2.1.1 p.2.2.2.1
  have hw := merge_width x h E
  dsimp only at hw
  rw [Nat.add_assoc (AppendRoute.fee M)] at hw
  have hy := bound_rest (g:=Tail.printer T z) (f:=execute T 1 z)
    (m:=Insertion.work E Lane.dispatch z) hm hn hv p.2.1.1 hg hw
  have hp := install_paid (c:=execute T 0 z) (f:=execute T 1 z)
    (m:=Insertion.work E Lane.dispatch z) (g:=Tail.printer T z)
    hm hn hv p.1 p.2.1 (work_paid x h e u) (Ledger.last_pair x p)
  unfold a
  rw [on_request x]
  apply hp.relax
  unfold fixed fullCost guardCost surcharge
  unfold z at *
  omega

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Trace
section

/-! An overlong raw pair reaches the final flag-one subspace exactly, even without a tableau promise. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

theorem last_wire {a : Circuit m} {x : Space n} {y : Space m} (e : n ≤ m)
    (t : run a (ReachPad e x) = y) : Maps ⟨m,a⟩ x y 0 := by
  refine ⟨e,le_rfl,?_⟩
  change ‖run a (ReachPad e x) - ReachPad (le_refl m) y‖ ≤ _
  rw [ReachPad_self,t,sub_self,norm_zero]

theorem locked {a : Circuit n} {x : Space n} (h : run a x = x) : Maps ⟨n,a⟩ x x 0 :=
  last_wire (a:=a) (le_refl n) (by rw [ReachPad_self,h])

theorem bypass (c : Cell) (eq : n = (c.1+1)+(c.1+1)) (z : Space n) :
    let y := slot (flat n 1) (fun _ => true) z
    Maps (echo c) y y 0 := by
  subst n
  intro y
  have a := (halted c.2 z).1
  simp only [branches,map_zero,zero_add] at a
  exact locked a

theorem stop_pair (c : Cell) (e : fits M d c.1) (v : ℕ) (l : Bits (Stage.header M))
    (i j : Fin (M+1)) (x y : Bits (Cut.letters M d)) (h : d*v < max i.val j.val) :
    let z := ket (Guard.raw l i j x y)
    let a := slot (flat (c.1+c.1+2) 1) (fun _ => true)
      (ReachPad ((Guard.strict (room e)).le.trans (Nat.le_add_right _ 2)) z)
    Maps (latch c e v) z a 0 ∧ Maps (Insertion.undo (latch c e v)) a z 0 := by
  intro z a
  have t := flag (room e) v l i j x y
  dsimp only at t
  rw [decide_eq_true h] at t
  have p : Maps (compare (room e) (d*v)) z a 0 := by
    exact last_wire (a:=trigger (room e) (d*v)) (address (room e)) t
  have u : Maps (echo c) a a 0 := bypass c (n:=c.1+c.1+2) (by omega) _
  have k := p.seq u
  rw [zero_add] at k
  exact ⟨k,k.reverse⟩

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
