import FourierSchur.Recursion.Price
import FourierSchur.Recursion.GateReceipt

-- Recursive Compiler Termination
section

/-! Test both lengths before every remaining operation. The arbitrary
stopped component is preserved exactly by the entire controlled suffix,
including on the inverse gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RecursiveCompiler.Strict
open Model SmallUniform RowExtensionPrinter
open RowRecursionBoundary (branches)
open RowRecursionPrint (bits)
open InteractionLayerNext (chain chain_width chain_length)
open AppendInsert (Source)
open RowCut (Words)
variable {M r d h v w n : ℕ} {t ε : ℝ}

def decoding (hm : 1≤M) (d v : ℕ) (f : Cell) :=
  chain (leave (Stage.header M) f) (cutter hm d (d*v))

def remaining (hm : 1≤M) (d v : ℕ) (f m g : Cell) :=
  chain (decoding hm d v f) (chain m g)

theorem sized (hm : 1≤M) (d v : ℕ) (f m g : Cell) :
    fits M d (remaining hm d v f m g).1 := by
  have h := le_max_left (Guard.work M (Stage.header M) (Cut.letters M d))
    (Resize.bank (Stage.header M) M (d*v) d)
  exact ((h.trans (Nat.le_add_right _ 3)).trans (le_max_right _ _)).trans (le_max_left _ _)

def halted (c : Cell) (D : Circuit (c.1+3)) : Prop :=
  (∀ a b, run D (branches a b) = branches
    (run (widen (Nat.le_add_right c.1 2) c.2) a) b) ∧
  (∀ b, run D (branches 0 b) = branches 0 b) ∧
  (∀ b, run (dagger D) (branches 0 b) = branches 0 b)

def safe (c : Cell) (e : fits M d c.1) (v : ℕ) (D : Circuit (c.1+3)) : Cell :=
  ⟨_,trigger e (d*v) ++ D⟩

theorem protect (hm : 1≤M) (hd : 2≤d) (t : ℝ) (v : ℕ) (c : Cell) (e : fits M d c.1)
    (r h w n : ℕ) :
    ∃ D : Circuit (c.1+3), halted c D ∧
      (safe c e v D).2.length ≤ 12*RowRecursionPrint.count (bits M)+3+22*c.2.length ∧
      ∀ ψ : Words (Source M r d h w), ∀ (y : Space n) (ε : ℝ),
        Maps c (full hd t t v ψ) y ε → Maps (safe c e v D) (full hd t t v ψ) y ε := by
  obtain ⟨D,p,u,b,a⟩ := guard (r:=r) (h:=h) (w:=w) (n:=n) e hm hd t v c.2
  refine ⟨D,⟨u,fun z => by rw [u,map_zero],b⟩,p,?_⟩
  rintro ψ y ε ⟨_,hy,g⟩
  exact ⟨address e,hy.trans (Nat.le_add_right _ 3),(a ψ y hy).trans_le g⟩

end FourierSchur.RecursiveCompiler.Strict

end
end

-- Recursive Compiler Stop Program
section

/-! The flag precedes the second basis change. All subsequent gates,
including the three boundary Fourier invocations, the supplied encoder,
the third and fourth basis changes, and erasure, use this same flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict
open Model SmallUniform RowExtensionPrinter
open RowRecursionBoundary (branches)
open RowRecursionPrint (finish finish_run)
open NandCompiler (ket)
open InteractionLayerNext (chain PortAction)
open AppendInsert (Source upperWords)
open CutLaw (act)
open RowCut (Words)
open Control (flat)
open ShuffleLift (slot)
variable {M d r h w v n K : ℕ} {t ε δ : ℝ}

theorem flag (e : fits M d K) (v : ℕ) (l : Bits (Stage.header M)) (i j : Fin (M+1))
    (x y : Bits (Cut.letters M d)) :
    let f := decide (d*v < max i.val j.val)
    let z := ket (Guard.raw l i j x y)
    run (trigger e (d*v)) (ReachPad (address e) z) =
      slot (flat (K+2) 1) (fun _ => f)
        (ReachPad ((Guard.strict e).le.trans (Nat.le_add_right _ 2)) z) := by
  intro f z
  have eq : RowRecursion.overflow (d*v) i j = f := by
    apply Bool.eq_iff_iff.mpr
    rw [RowRecursion.overflow_spec]
    simp only [f,decide_eq_true_eq]
  rw [trigger,run_append]
  have a := Guard.prepare_run (d*v) e l i j x y
  rw [eq] at a
  exact (congrArg (run (finish K)) a).trans ((finish_run _ _).trans
    (congrArg (slot (flat (K+2) 1) (fun _ => f)) (ReachPad_comp _ _ _)))

def compiled (hm : 1≤M) (hn : r+d≤2*M) (v : ℕ) (c f m g : Cell)
    (D : Circuit ((remaining hm d v f m g).1+3)) :=
  chain (leave (Stage.pairSize M) c) (chain (separator hm hn)
    (safe (remaining hm d v f m g) (sized hm d v f m g) v D))

theorem stages (hm : 1≤M) (hd : 2≤d) (hn : r+d≤2*M) (ht : 0<t)
    (he : 0≤ε) (v : ℕ) (c f m g : Cell)
    (hc : PortAction c.2 (InteractionLayerNext.Order.column (M:=M) (w:=w) (show 1≤r+d by omega) 1)
      (InteractionLayerNext.Order.column (show 1≤r+d by omega) t) ε)
    (hf : PortAction f.2 (InteractionLayerNext.Order.column (M:=M) (w:=v) (show 1≤d by omega) t)
      (InteractionLayerNext.Order.column (show 1≤d by omega) 1) ε)
    (hp : ∀ ψ : Words (Source M r d h w),
      ‖act (upperWords M w r d h t) ψ - projected t v ψ‖ ≤ δ*‖ψ‖)
    (Y : Words (Source M r d h w) → Space n) (η : ℝ)
    (hr : ∀ ψ, Maps (chain m g) (narrow hd 1 t v ψ) (Y ψ) (η*‖ψ‖)) :
    let z := remaining hm d v f m g
    ∃ D : Circuit (z.1+3), halted z D ∧
      (safe z (sized hm d v f m g) v D).2.length ≤
        12*RowRecursionPrint.count (RowRecursionPrint.bits M)+3+22*z.2.length ∧
      ∀ ψ, Maps (compiled hm hn v c f m g D) (entry hd 1 ψ) (Y ψ)
        ((2*ε+δ+η)*‖ψ‖) := by
  intro z
  obtain ⟨D,p,b,u⟩ := protect hm hd t v z (sized hm d v f m g) r h w n
  refine ⟨D,p,b,?_⟩
  intro ψ
  obtain ⟨a,k,q⟩ := pieces hm hd hn ht he v ψ c f hc hf (hp ψ)
  have last := u ψ (Y ψ) _ (q.seq (hr ψ))
  exact (a.seq (k.seq last)).weaken (by exact le_of_eq (by ring))

end FourierSchur.RecursiveCompiler.Strict

end
end

-- Recursive Compiler Stop Bill
section

/-! The controlled suffix appears once, including the decoder.
Its ordinary overhead is bounded on the actual gate sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.RecursiveCompiler.Strict
open Model SmallUniform RowExtensionPrinter
open InteractionLayerNext (chain chain_length chain_width)
open RowRecursionPrint (bits)
variable {M d v r : ℕ}

theorem charge (hm : 1≤M) (hn : r+d≤2*M) (hv : d*v≤M) (c f m g : Cell)
    (D : Circuit ((remaining hm d v f m g).1+3))
    (hp : (safe (remaining hm d v f m g) (sized hm d v f m g) v D).2.length ≤
      12*RowRecursionPrint.count (bits M)+3+22*(remaining hm d v f m g).2.length) :
    amount (compiled hm hn v c f m g D) ≤
      22*(AppendRoute.fee M+amount c+amount f+amount m+amount g) +
        12*RowRecursionPrint.count (bits M)+21 := by
  have k := pass_bill hm hn hv c f
  simp only [pass,chain_length] at k
  simp only [chain_width] at k
  rw [amount,compiled,chain_length,chain_length,chain_width,chain_width]
  have s : (safe (remaining hm d v f m g) (sized hm d v f m g) v D).1 =
      (remaining hm d v f m g).1+3 := rfl
  have f₁ : (remaining hm d v f m g).2.length =
      (leave (Stage.header M) f).2.length + (cutter hm d (d*v)).2.length +
      (m.2.length + g.2.length) := by simp only [remaining,decoding,chain_length]
  have f₂ : (remaining hm d v f m g).1 =
      max (max (leave (Stage.header M) f).1 (cutter hm d (d*v)).1) (max m.1 g.1) := rfl
  rw [f₁] at hp
  unfold amount
  omega

end FourierSchur.RecursiveCompiler.Strict

end
end

-- Recursive Compiler Stop Receipt
section

/-! Strict cutoff for the complete algorithm. The same D controls the
whole continuation for every input, and also fixes the stopped subspace
when run backwards. All terms of the width-tail estimate are included. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict
open Model
open Direct (Enc)
open RowRecursionPrice (Input width retained delta tolerance)
open InteractionLayerNext (chain)
open InteractionLayerNext.Rows (pack execute)
open RowCut (Words)
open AppendInsert (upperWords)
open CutLaw (act)
open TransformReduction (Machine)
open Insertion (link apply_link undo)
variable {L M u s w N : ℕ} {A B : ℝ} {T : Machine}

def certified (x : Input L M u s w) (T : Machine) (N : ℕ) (A : ℝ) (E F : Cell) : Prop :=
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
    amount p ≤ 22*(3*AppendRoute.fee M+amount E+amount F+Calls.price T 0 z+
        Calls.price T 1 z+Calls.price T 2 z+Calls.price T 3 z)+
      12*RowRecursionPrint.count (RowRecursionPrint.bits M)+21 ∧
    amount (undo p) = amount p ∧
    ∀ ψ : Words (RecursiveCompiler.Labels L M u s w),
      let err := Real.exp (-A*L)*‖ψ‖
      Maps p (entry hd 1 ψ) (Tail.enlarged hc 1 ψ) err ∧
      Maps (undo p) (Tail.enlarged hc 1 ψ) (entry hd 1 ψ) err

theorem certify (x : Input L M u s w) (hM : (M:ℝ) ≤ Real.exp (B*L))
    (h₇ : 7≤(L:ℝ)) (hA : 840+5*B+(A+1)≤(L:ℝ))
    (hf : Calls.Family x T N (tolerance A L)) (E F : Cell) :
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := (by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega)
    Enc E (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) (tolerance A L) →
    Enc F (d*v) d v (by omega) (tolerance A L) →
    certified x T N A E F := by
  intro d v hd hE hF
  let r := retained L u
  let hm := (RowRecursionPrice.scale x).2.2.2
  have hv : 1≤v := (RowRecursionPrice.width_ok x).1
  have hs : r+(d+(s-u)) ≤ 2*M := (RowRecursionPrice.dimensions x).2.2.1.trans_le
    (x.upper.trans (Nat.mul_le_mul_left 2 x.site))
  have hn : r+d≤2*M := by omega
  have hc : 2≤d+(s-u) := by omega
  have hb : d*v ≤ M := (RowRecursionPrice.boundary_ok x).2.2
  have hΔ := (RowRecursionPrice.cut_ok x).2.1
  have h₁ : 1≤(L:ℝ) := by linarith
  have he : 0≤tolerance A L := (Real.exp_pos _).le
  let θ := AppendInsert.parameter L (delta L u)
  have hθ : 1<θ := AppendInsert.parameter_gt h₁ hΔ
  let z := pack N L M u s w
  let m := link hm r d (s-u) v (le_min hm (Nat.mul_pos (by omega) hv))
    (Nat.mul_pos (by omega) hv) E F
  obtain ⟨c,f,j,k⟩ := hf
  have last := Tail.two_calls x T N hM hA he ⟨j,k⟩
  have hp (ψ : Words (RecursiveCompiler.Labels L M u s w)) :
      ‖act (upperWords M w r d (s-u) θ) ψ - projected θ v ψ‖ ≤ tolerance A L*‖ψ‖ := by
    obtain ⟨_,_,hu,hcut,_⟩ := RowRecursionPrice.cut_ok x
    have q := error (r:=retained L u) h₁ hM hA hΔ (by omega) hs ψ
    dsimp only at q
    rw [show CutWidth.cutoff M (retained L u+2*delta L u) w = width M u w by rw [hcut]; rfl,
      neg_mul] at q
    exact q
  have hr (ψ : Words (RecursiveCompiler.Labels L M u s w)) :
      Maps (chain m (Tail.printer T z)) (narrow hd 1 θ v ψ)
        (Tail.enlarged hc 1 ψ) ((5*tolerance A L)*‖ψ‖) := by
    have a := apply_link hm hs hd hc (le_min hm (Nat.mul_pos (by omega) hv))
      (Nat.mul_pos (by omega) hv) he he hθ hE hF he (p:=execute T 2 z) j ψ
    exact (a.seq (last ψ).2).weaken (by unfold tolerance; rw [neg_mul]; exact le_of_eq (by ring))
  obtain ⟨D,hdone,hprice,hok⟩ := stages hm hd hn (zero_lt_one.trans hθ) he v
    (execute T 0 z) (execute T 1 z) m (Tail.printer T z) c f hp (Tail.enlarged hc 1) _ hr
  refine ⟨D,hdone,?_,Insertion.undo_amount _,?_⟩
  · refine (charge hm hn hb (execute T 0 z) (execute T 1 z) m (Tail.printer T z) D hprice).trans ?_
    have h₁ : amount m ≤ amount E+amount F+AppendRoute.fee M :=
      Insertion.link_bill hm (by omega) _ _ hb r E F
    have h₂ : amount (Tail.printer T z) ≤ AppendRoute.fee M+Calls.price T 2 z+Calls.price T 3 z :=
      (last 0).1
    change _ ≤ 22*(3*AppendRoute.fee M+amount E+amount F+amount (execute T 0 z)+
      amount (execute T 1 z)+Calls.price T 2 z+Calls.price T 3 z)+12*RowRecursionPrint.count (RowRecursionPrint.bits M)+21
    omega
  · intro ψ
    have a := (hok ψ).weaken (mul_le_mul_of_nonneg_right
      (le_trans (by linarith : 2*tolerance A L+tolerance A L+5*tolerance A L ≤
        6*tolerance A L+tolerance A L+tolerance A L) (Insertion.errors h₇)) (norm_nonneg ψ))
    exact ⟨a,a.reverse⟩

end FourierSchur.RecursiveCompiler.Strict

end
end

-- Recursive Compiler Stop Packet
section

/-! Instantiate the strict algorithm with an actual fixed layer,
including the boundary Fourier calls. The recursive port is universal,
and we also provide an independent direct witness at this port. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400
noncomputable section
namespace FourierSchur.RecursiveCompiler.Strict
open Model QueryPhysical
open InteractionLayerNext (Printed Installed)
open RowExtension (Book)
open InteractionLayerNext.Rows (pack)
open MainPhysical (multiplier interpret four_calls)
open RowRecursionPrice (Input width retained delta tolerance)
open TransformReduction (Machine)
open Direct (Enc)
open Insertion (Receipt)
variable {V T : Machine} {t K e : ℕ}

def actual (V T : Machine) (t K e : ℕ) : Prop :=
  ∀ (A B : ℝ), 0<A → ∀ {L M u s w : ℕ}, ∀ x : Input L M u s w,
    ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) → 7≤(L:ℝ) → 840+5*B+(A+1)≤(L:ℝ) →
    let N := multiplier K A B * L
    let z := pack N L M u s w
    let d := 2*delta L u
    let v := width M u w
    let hd : 2≤d := by have := (RowRecursionPrice.cut_ok x).2.1; unfold d; omega
    let hc : 2≤d+(s-u) := by omega
    let hm := (RowRecursionPrice.scale x).2.2.2
    let hv := (RowRecursionPrice.width_ok x).1
    let hb := (RowRecursionPrice.boundary_ok x).1
    let hj : 1≤RowRecursionChild.cap M (d+(s-u)) v := le_min hm (Nat.mul_pos (by omega) hv)
    let ε := tolerance A L
    let b := M*N^e
    let H := max 1 ((M:ℝ)/(s+w:ℕ))*(N:ℝ)^e
    ∃ (lib : Library) (G R : ℕ) (δ : ℝ), G ≤ N^t ∧ R ≤ N^t ∧
      let rate := (M/(s+w)+1)^3*R
      Installed V lib N M (s+w) G rate δ ∧
      (∃ bills, Book V (interpret T) lib N L M u s w b rate H ε bills) ∧
      Calls.price T 0 z+Calls.price T 1 z+Calls.price T 2 z+Calls.price T 3 z ≤
        4*b*(1+rate)+24*b ∧
      L^5*(3*(d*v)) ≤ 36*M ∧ v≤w ∧ d*v≤M ∧ (d+(s-u))*v≤6*M ∧
      ∃ F : Cell, Receipt (show 1≤d*v from hb) hd hv ε F ∧
        (∀ E : Cell, Enc E (RowRecursionChild.cap M (d+(s-u)) v) (d+(s-u)) v (by omega) ε →
          certified x T N A E F) ∧
        ∃ E : Cell, Receipt hj hc hv ε E ∧ certified x T N A E F

theorem build (p : four_calls V T t K e) : actual V T t K e := by
  intro A B ha L M u s w x hb h₇ hL N z d v hd hc hm hv hn hj ε b H
  obtain ⟨lib,G,R,δ,hg,hr,hi,book,acts,pay⟩ := p A B ha x hb
  obtain ⟨E,F,hE,hF,f,w₁,w₂,w₃⟩ := Insertion.both x ha h₇
  have hm' : (M:ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr x.area).trans hb
  have k := certify x hm' h₇ hL acts
  exact ⟨lib,G,R,δ,hg,hr,hi,book,pay,f,w₁,w₂,w₃,F,hF,
    fun S hs => k S F hs hF.encoder,E,hE,k E F hE.encoder hF.encoder⟩

theorem algorithm :
    ∃ (V T : Machine) (t K e : ℕ), Printed V ∧ Printed T ∧
      MainPhysical.Digital.row_program V T t K e ∧ four_calls V T t K e ∧
      Insertion.family V T t K e ∧ actual V T t K e := by
  obtain ⟨V,T,t,K,e,hv,ht,hp,hf,hu⟩ := Insertion.supplied
  exact ⟨V,T,t,K,e,hv,ht,hp,hf,hu,build hf⟩

end FourierSchur.RecursiveCompiler.Strict

end
end
