import FourierSchur.Recursion.LatchInput
import FourierSchur.Recursion.RowCost

-- Recursive Compiler Latch Ready
section

/-! A uniform polynomial for the physical overhead, excluding the two named ports. -/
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
open RowRecursionPrint.Stage (allowance)
open MainPhysical (multiplier)

theorem majorize (hm : 1≤M) :
    fixed M N b ≤ 400000000*allowance M + 21*b + 16*(Lane.coefficient*M*(N+2)^5) := by
  have a := (Ledger.cheap hm).1
  have e : AppendRoute.fee M = 15000000*allowance M := Nat.mul_assoc _ _ _
  unfold fixed RowRecursionPrint.count RowRecursionPrint.block
  omega

theorem poly_gate (K e : ℕ) (A B : ℝ) (ha : 0 < A) :
    ∃ C c : ℕ, 0<C ∧ 5≤c ∧ ∀ {L M : ℕ}, 1≤L → 1≤M → (M:ℝ)≤Real.exp (B*L) →
      let N := multiplier K A B*L
      fixed M N (M*N^e) ≤ C*M*L^c := by
  let a := Ledger.factor K A B + 2
  let c := 5+e
  let C := 400000021+16*Lane.coefficient
  refine ⟨C*a^c,c,Nat.mul_pos (by unfold C;omega) (pow_pos (by unfold a;omega) _),
    by unfold c;omega,?_⟩
  intro L M hL hm hM N
  have q := (Ledger.clocks (A:=A) (B:=B) K hL).2
  have u : N+2 ≤ a*L := by unfold N a;rw [Nat.add_mul];omega
  have h : 1≤a*L := by omega
  have p : allowance M ≤ M*(a*L)^c := Ledger.block h
    ((Ledger.digits K ha hL hm hM).2.trans (Nat.mul_le_mul_right L (Nat.le_add_right _ _)))
    (by unfold c;omega)
  have g : M*N^e ≤ M*(a*L)^c :=
    Nat.mul_le_mul_left M ((Nat.pow_le_pow_left (by omega : N≤a*L) e).trans
      (Nat.pow_le_pow_right h (by unfold c;omega)))
  have t : Lane.coefficient*M*(N+2)^5 ≤ Lane.coefficient*(M*(a*L)^c) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left u 5).trans
      (Nat.pow_le_pow_right h (by unfold c;omega))))
  have eq : C*a^c*M*L^c = 400000021*(M*(a*L)^c)+16*(Lane.coefficient*(M*(a*L)^c)) := by
    unfold C;rw [mul_pow];ring
  rw [eq]
  exact (majorize hm).trans (by omega)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Bill
section

/-! Both ways of using the ports have reversible, occurrence-by-occurrence bills. -/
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
open TransformReduction (Machine)
open Direct (Enc)
open Insertion (timestamp undo wired)
open MainPhysical (multiplier interpret four_calls)
open InteractionLayerNext (Installed)
open RowExtension (Book)
variable {A B : ℝ} {V : Machine} {t₀ e C c : ℕ}

def bothWays (lib : Library) (a : Cell) (J K : ℕ) (H : ℝ) :=
  Paid lib a.2 J K H ∧ Paid lib (undo a).2 J K H

theorem dual {a : Cell} (p : Paid lib a.2 J K H) : bothWays lib a J K H :=
  ⟨p,p.dagger⟩

def charged (lib : Library) (b R : ℕ) (H : ℝ) (p q U F : Cell) : Prop :=
  ∀ J K j k : ℕ, Paid lib U.2 J K H → Paid lib F.2 j k H →
    bothWays lib p (R+surcharge U.1 F.1 J j) (7*b+2*(3*k+K)) H ∧
    bothWays lib q (R+J+3*j) (4*b+3*k+K) H

theorem bills (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N)
    (p : four T lib b H (pack N L M r s w)) (E : Machine)
    {R : ℕ} (hr : fixed M N b ≤ R) :
    let z := pack N L M r s w
    let a := timestamp (pack (2^N) L M r s w)
    charged lib b R H (pipeline T E a) (wired T E a) (E z) (Binary.actual z) := by
  intro z a J K j k he hf
  constructor
  · exact dual ((paid_run (E:=E) x h p he hf).relax (Nat.add_le_add_right hr _))
  · unfold a
    rw [Insertion.timestamp_at]
    apply dual
    have t := Ledger.linear x p E Lane.dispatch he (at_address x h hf)
    apply t.relax
    unfold fixed at hr
    omega

theorem basic {R : ℕ} {p q U F : Cell} (g : charged lib b R H p q U F) :
    bothWays lib p (R+surcharge U.1 F.1 U.2.length F.2.length) (7*b) H ∧
    bothWays lib q (R+U.2.length+3*F.2.length) (4*b) H := by
  simpa only [mul_zero,add_zero] using
    g _ _ _ _ (Paid.gates lib U.2 H) (Paid.gates lib F.2 H)

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Gate
section

/-! Uniform correctness and both physical bills refer to the printed lists themselves. -/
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
open TransformReduction (Machine)
open Direct (Enc)
open Insertion (timestamp undo wired)
open MainPhysical (multiplier interpret four_calls)
open InteractionLayerNext (Installed)
open RowExtension (Book)
variable {A B : ℝ} {V : Machine} {t₀ e C c : ℕ}

def correct (x : Input L M r s w) (A : ℝ) (p : Cell) : Prop :=
  let d := 2*delta L r
  let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
  let hc : 2≤d+(s-r) := by omega
  amount (undo p) = amount p ∧
  ∀ ψ : Words (RecursiveCompiler.Labels L M r s w),
    let err := Real.exp (-A*L)*‖ψ‖
    Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) err ∧
    Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) err

def outcome (x : Input L M r s w) (T E : Machine) (lib : Library)
    (N b R : ℕ) (H A : ℝ) : Prop :=
  let z := pack N L M r s w
  let a := timestamp (pack (2^N) L M r s w)
  let p := pipeline T E a
  let q := wired T E a
  let U := E z
  let F := Binary.actual z
  correct x A p ∧ correct x A q ∧
  charged lib b R H p q U F ∧
  bothWays lib p (R+surcharge U.1 F.1 U.2.length F.2.length) (7*b) H ∧
  bothWays lib q (R+U.2.length+3*F.2.length) (4*b) H

theorem verify (x : Input L M r s w) (ha : 0<A)
    (hb : ((s*w:ℕ):ℝ) ≤ Real.exp (B*L)) (h₇ : 7≤(L:ℝ))
    (hL : 840+5*B+(A+1)≤(L:ℝ)) (h : Insertion.family V T t₀ K e) :
    let N := multiplier K A B * L
    let z := pack N L M r s w
    let d := 2*delta L r
    let v := width M r w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    Calls.Family x T N (tolerance A L) →
    four T lib b H z → ∀ R, fixed M N b ≤ R →
    ∀ E : Machine, Enc (E z) (RowRecursionChild.cap M (d+(s-r)) v) (d+(s-r)) v (by omega)
      (tolerance A L) → outcome x T E lib N b R H A := by
  intro N z d v hd act hp R hr E hE
  have hM : (M:ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr x.area).trans hb
  have hF := (Lane.shared_bill x hb K A).1
  have hs := pipeline_receipt x hM h₇ hL act E hE hF
  obtain ⟨_,_,_,_,_,_,_,_,u⟩ := h A B ha x hb h₇ hL
  have hq := (u E Lane.dispatch hE hF).2.2
  have g := bills x (MainPhysical.clocks x hb K A).2.2.1 hp E hr
  refine ⟨hs.2,?_,g,basic g⟩
  rw [Insertion.timestamp_at]
  exact hq

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Deploy
section

/-! The supplied encoder is the only parameter of the extension after fixing the physical family. -/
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
open TransformReduction (Machine)
open Direct (Enc)
open Insertion (timestamp undo wired)
open MainPhysical (multiplier interpret four_calls)
open InteractionLayerNext (Installed)
open RowExtension (Book)
variable {A B : ℝ} {V : Machine} {t₀ e C c : ℕ}

def row (V T : Machine) (t K e : ℕ) : Prop :=
  ∀ A B : ℝ, 0<A → ∃ C c : ℕ, 0<C ∧ 5≤c ∧
  ∀ {L M r s w : ℕ}, ∀ x : Input L M r s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7≤(L:ℝ) → 840+5*B+(A+1)≤(L:ℝ) →
    let N := multiplier K A B * L
    let z := pack N L M r s w
    let d := 2*delta L r
    let v := width M r w
    let p := d+(s-r)
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d;omega)
    let hc : 1≤p := (by unfold p;omega)
    let b := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    let child := fun E : Machine =>
      Enc (E z) (RowRecursionChild.cap M p v) p v hc (tolerance A L)
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      let rate := (M/(s+w)+1)^3*R
      Installed V lib N M (s+w) G rate δ ∧
      (∃ bills, Book V (interpret T) lib N L M r s w b rate H (tolerance A L) bills) ∧
      four T lib b H z ∧ 7*b ≤ C*M*L^c ∧
      L^5*(3*(d*v)) ≤ 36*M ∧ L^5*(6*(d*v)) ≤ 72*M ∧ v≤w ∧ d*v≤M ∧ p*v≤6*M ∧
      (∃ a : RectRegisters.W (d*v) ≤ (Binary.actual z).1,
        Restricted.Action (F:=Binary.actual z) v a (tolerance A L / 8)) ∧
      (∀ E : Machine, child E → outcome x T E lib N b (C*M*L^c) H A) ∧
      ∃ E : Machine, child E ∧ outcome x T E lib N b (C*M*L^c) H A

theorem deploy (ht : Printed T) (ho : MainPhysical.Ordered V T t₀ K e)
    (hf : four_calls V T t₀ K e) (u : Insertion.family V T t₀ K e) : row V T t₀ K e := by
  intro A B ha
  obtain ⟨C,c,hC,hc,pay⟩ := poly_gate K e A B ha
  refine ⟨C,c,hC,hc,?_⟩
  intro L M r s w x hb h₇ hL N z d v p hd hc' b H child
  obtain ⟨lib,G,R,δ,hg,hr,hi,book,acts,_⟩ := hf A B ha x hb
  obtain ⟨hk,hA,hM,hs⟩ := MainPhysical.clocks x hb K A
  have q := Ledger.issue ht ho hk x ha hA hM hs hg hi
  have hm := (RowRecursionPrice.scale x).2.2.2
  have hp : fixed M N b ≤ C*M*L^c :=
    pay (le_trans (by decide) x.scale) hm ((Nat.cast_le.mpr x.area).trans hb)
  have a := verify x ha hb h₇ hL u acts q _ hp
  obtain ⟨E,_,hE,_,g,hw,hn,hp'⟩ := Insertion.both x ha h₇
  refine ⟨lib,G,R,δ,hg,hr,hi,book,q,?_,g,?_,hw,hn,hp',?_,a,
    (fun _ => E),hE.encoder,a (fun _ => E) hE.encoder⟩
  · exact le_trans (by unfold fixed;omega) hp
  · rw [show 6*(d*v) = 2*(3*(d*v)) by omega,mul_left_comm]
    exact (Nat.mul_le_mul_left 2 g).trans (by omega)
  · unfold z
    rw [Binary.decode]
    exact Binary.action hA _ _

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Strict
section

/-! The literal two-length test and exact bypass are part of the same generated list. -/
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
open TransformReduction (Machine)
open Direct (Enc)
open Insertion (timestamp undo wired)
open MainPhysical (multiplier interpret four_calls)
open InteractionLayerNext (Installed)
open RowExtension (Book)
variable {A B : ℝ} {V : Machine} {t₀ e C c : ℕ}
def tested (c : Cell) (e : fits M d c.1) (v : ℕ) : Prop :=
  ∀ (l : Bits (Stage.header M)) (i j : Fin (M+1)) (x y : Bits (Cut.letters M d)),
    let z := ket (Guard.raw l i j x y)
    let u := ReachPad ((Guard.strict (room e)).le.trans (Nat.le_add_right _ 2)) z
    let out := fun b : Bool => slot (flat (c.1+c.1+2) 1) (fun _ => b) u
    run (compare (room e) (d*v)).2 (ReachPad (address (room e)) z) =
      out (decide (d*v < max i.val j.val)) ∧
    (d*v < max i.val j.val →
      Maps (latch c e v) z (out true) 0 ∧ Maps (undo (latch c e v)) (out true) z 0)

def strict_program (T : Machine) : Prop :=
  ∀ {L M r s w : ℕ}, Input L M r s w → ∀ (E : Machine) (N : ℕ),
    let d := 2*delta L r
    let v := width M r w
    let z := pack N L M r s w
    ∃ (hm : 1≤M) (hn : retained L r+d≤2*M),
      let c := remaining hm d v (execute T 1 z) (Insertion.work E Lane.dispatch z) (Tail.printer T z)
      let e := sized hm d v (execute T 1 z) (Insertion.work E Lane.dispatch z) (Tail.printer T z)
      pipeline T E (timestamp (pack (2^N) L M r s w)) =
        chain (leave (Stage.pairSize M) (execute T 0 z)) (chain (separator hm hn) (latch c e v)) ∧
      tested c e v

theorem literal (T : Machine) : strict_program T := by
  intro L M r s w x E N d v z
  have hn := (RowRecursionPrice.dimensions x).1.trans_le x.site
  refine ⟨(RowRecursionPrice.scale x).2.2.2,by unfold d;omega,on_request x T E N,?_⟩
  intro l i j x' y
  exact ⟨flag _ _ _ _ _ _ _,stop_pair _ _ _ _ _ _ _ _⟩

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Final
section

/-! Lemma 5.5 and Algorithm 5.2. Physical devices and printers are chosen before exponents and instances. -/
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
open TransformReduction (Machine)
open Direct (Enc)
open Insertion (timestamp undo wired)
open MainPhysical (multiplier interpret four_calls)
open InteractionLayerNext (Installed)
open RowExtension (Book)
variable {A B : ℝ} {V : Machine} {t₀ e C c : ℕ}

def generators (T : Machine) : Prop :=
  ∀ E : Machine, Printed (fun q => E (timestamp q)) →
    Printed (fun q => pipeline T E (timestamp q)) ∧
    Printed (fun q => wired T E (timestamp q))

theorem print_both (ht : Printed T) : generators T := by
  intro E he
  exact ⟨pipeline_print Insertion.timestamp_fast Insertion.timestamp_small ht he,
    Insertion.wired_print Insertion.timestamp_fast Insertion.timestamp_small ht he⟩

theorem lemma_5_5 :
    Printed Binary.actual ∧
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Printed T ∧
      MainPhysical.Digital.row_program V T t K e ∧ four_calls V T t K e ∧
      generators T ∧ strict_program T ∧ row V T t K e := by
  obtain ⟨V,T,t,K,e,hv,ht,hp,hf,hu⟩ := Insertion.supplied
  exact ⟨Binary.printed,V,T,t,K,e,hv,ht,hp,hf,print_both ht,literal T,deploy ht hp.2.1 hf hu⟩

theorem algorithm_5_2 :
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Printed T ∧
      MainPhysical.Digital.row_program V T t K e ∧
      strict_program T ∧ (∀ E : Machine, Printed E →
        Printed (fun q => pipeline T E (timestamp q))) ∧ row V T t K e := by
  obtain ⟨V,T,t,K,e,hv,ht,hp,_,_,s,p⟩ := lemma_5_5.2
  exact ⟨V,T,t,K,e,hv,ht,hp,s,fun _ => generated ht,p⟩

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
