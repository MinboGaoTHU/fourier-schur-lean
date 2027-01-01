import FourierSchur.CollectiveSwaps.One
import FourierSchur.PulseCircuits.TapePrinted
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.CollectiveSwaps.Seed
import FourierSchur.CollectiveSwaps.Outer
import FourierSchur.ExteriorPowers.ExteriorTintPlace
import FourierSchur.PulseCircuits.WireSides
import FourierSchur.PulseCircuits.VacuaPrintDesignPrice
import FourierSchur.PulseCircuits.PortIntro
import FourierSchur.PulseCircuits.QueryReceipt

-- Exterior Flow Fixed
section

/-! Single-precision accounting.  Restrict a book to a chosen time
before certifying it.  An entry outside that time has zero cost and
zero gates, and can be deleted from the transcript. The surviving
entries are literal placements of the corresponding exchange or its
adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.ExteriorFlow.Exchange
open Model (Circuit dagger dagger_cost)
open QueryPhysical (Library Billed squares squares_append)
open PulseSlot.Visit (parts block_dagger)
variable {N : ℕ → ℕ} {D : ∀ z, Circuit (N z)} {n b T g : ℕ}
    {S : Circuit n} {l : List ℕ}

def freeze (D : ∀ z, Circuit (N z)) (T : ℕ) (z : ℕ) : Circuit (N z) :=
  if z.unpair.2 = T then D z else []

theorem freeze_at (D : ∀ z, Circuit (N z)) (b T : ℕ) :
    freeze D T (Nat.pair b T) = D (Nat.pair b T) := by
  simp [freeze]

def fixed (D : ∀ z, Circuit (N z)) (T : ℕ) : Library :=
  fun n b S => 1 ≤ T ∧ (b:ℝ) ≤ Real.exp T ∧ parts (D (Nat.pair b T)) b 0 n b S

theorem fixed_inv (h : fixed D T n b S) : fixed D T n b (dagger S) := by
  obtain ⟨ht,hb,_,h|h⟩ := h
  · exact ⟨ht,hb,rfl,.inr (block_dagger h)⟩
  have h' := block_dagger h
  rw [TMAdjoint.involutive] at h'
  exact ⟨ht,hb,rfl,.inl h'⟩

theorem reverse (h : Billed (fixed D T) S g l) :
    Billed (fixed D T) (dagger S) g l.reverse := by
  induction h with
  | gates F => rw [← dagger_cost F]; exact .gates _
  | call h => exact .call (fixed_inv h)
  | seq _ _ hi hj =>
    rw [List.reverse_append,Nat.add_comm,dagger,List.reverse_append,List.map_append]
    exact hj.seq hi

theorem leaf (h : MainSwap.library (freeze D T) T 0 n b S) :
    fixed D T n b S ∨ S.length = 0 := by
  obtain ⟨t,_,ht,_,hb,d,hd,h⟩ := h
  have h₀ : d = 0 := Nat.eq_zero_of_le_zero hd
  subst d
  by_cases he : t = T
  · subst t
    rw [freeze_at] at h
    exact .inl ⟨ht,hb,h⟩
  have hx := MainSwap.cell h
  simp only [freeze,Nat.unpair_pair,if_neg he,List.length_nil,Nat.mul_zero] at hx
  exact .inr (Nat.eq_zero_of_le_zero hx)

theorem exact_script (h : Billed (MainSwap.library (freeze D T) T 0) S g l) :
    ∃ l', squares l' ≤ squares l ∧ (∀ b ∈ l', b ∈ l) ∧ Billed (fixed D T) S g l' := by
  induction h with
  | gates F => exact ⟨[],le_rfl,fun _ hh => hh,.gates _⟩
  | @call b F h =>
    rcases leaf h with h|h
    · exact ⟨[b],le_rfl,fun _ hh => hh,.call h⟩
    refine ⟨[],Nat.zero_le _,by simp,?_⟩
    simpa only [h] using Billed.gates (lib:=fixed D T) F
  | seq _ _ hi hj =>
    obtain ⟨i,h₁,h₂,h₃⟩ := hi
    obtain ⟨j,h₄,h₅,h₆⟩ := hj
    refine ⟨i++j,?_,?_,h₃.seq h₆⟩
    · rw [squares_append,squares_append]
      exact Nat.add_le_add h₁ h₄
    intro b hb
    exact List.mem_append.mpr ((List.mem_append.mp hb).imp (h₂ b) (h₅ b))

theorem guarantees (h : Billed (fixed D T) S g l) :
    ∀ b ∈ l, 1 ≤ T ∧ (b:ℝ) ≤ Real.exp T := by
  induction h with
  | gates => simp
  | call h =>
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨h.1,h.2.1⟩
  | seq _ _ hi hj =>
    intro b hb
    exact (List.mem_append.mp hb).elim (hi b) (hj b)

end FourierSchur.ExteriorFlow.Exchange

end
end

-- Exterior Join Native Account
section

/-! Actual exchange leaves may differ from one another in dimension,
precision, orientation and embedding. The ledger stays on the very
same sublists through placement, inverse and concatenation. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model Control QueryPhysical PulseSlot.Visit
variable {n m k t a b g h T R : ℕ} {P : ℕ → Prop}
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {x y : Circuit n} {l : List ℕ}

def Account (D : ∀ z, Circuit (w z)) (T R : ℕ) (P : ℕ → Prop)
    (g : ℕ) (x : Circuit n) : Prop :=
  ∃ f ≤ g, ∃ l, squares l ≤ g ∧ (∀ a ∈ l, P a) ∧ Billed (library D T R) x f l

def Receipt (D : ∀ z, Circuit (w z)) (T R : ℕ) (P : ℕ → Prop)
    (g : ℕ) (x : Circuit n) : Prop :=
  ∃ f ≤ g, ∃ l, squares l ≤ g ∧ (∀ a ∈ l, P a) ∧ Billed (library D T R) x f l ∧
    Billed (library D T R) (dagger x) f l.reverse

theorem reverse_call (hx : library D T R n a x) : library D T R n a (dagger x) := by
  obtain ⟨s,hs,hs',ha,he,j,hj,_,h|h⟩ := hx
  · exact ⟨s,hs,hs',ha,he,j,hj,rfl,.inr (block_dagger h)⟩
  have hu := block_dagger h
  rw [TMAdjoint.involutive] at hu
  exact ⟨s,hs,hs',ha,he,j,hj,rfl,.inl hu⟩

theorem reverse_record (hx : Billed (library D T R) x g l) :
    Billed (library D T R) (dagger x) g l.reverse := by
  induction hx with
  | gates U => rw [← dagger_cost U]; exact .gates _
  | call h => exact .call (reverse_call h)
  | @seq c d i j l r _ _ ih hg =>
    rw [List.reverse_append,Nat.add_comm]
    rw [dagger,List.reverse_append,List.map_append]
    exact hg.seq ih

theorem place_record (hx : Billed (library D T R) x g l) (e : Layout m n a) :
    Billed (library D T R) (Control.place e x) g l := by
  induction hx with
  | gates U => rw [← place_length e U]; exact .gates _
  | call h =>
    obtain ⟨s,hs,hs',ha,he,j,hj,_,h|h⟩ := h
    · exact .call ⟨s,hs,hs',ha,he,j,hj,rfl,.inl (.embed e h)⟩
    exact .call ⟨s,hs,hs',ha,he,j,hj,rfl,.inr (.embed e h)⟩
  | seq _ _ ih hg =>
    rw [Control.place,List.map_append]
    exact ih.seq hg

theorem Account.receipt (hx : Account D T R P g x) : Receipt D T R P g x := by
  obtain ⟨f,hf,l,hl,hp,hx⟩ := hx
  exact ⟨f,hf,l,hl,hp,hx,reverse_record hx⟩

theorem Account.ordinary (x : Circuit n) : Account D T R P x.length x :=
  ⟨_,le_rfl,[],Nat.zero_le _,by simp,.gates x⟩

theorem Account.mono (hx : Account D T R P g x) (hb : g ≤ h) : Account D T R P h x := by
  obtain ⟨f,hf,l,hl,hp,hx⟩ := hx
  exact ⟨f,hf.trans hb,l,hl.trans hb,hp,hx⟩

theorem Account.join (hx : Account D T R P g x) (hy : Account D T R P h y) :
    Account D T R P (g+h) (x++y) := by
  obtain ⟨f,hf,l,hl,hp,hx⟩ := hx
  obtain ⟨i,hi,r,hr,hq,hy⟩ := hy
  refine ⟨f+i,Nat.add_le_add hf hi,l++r,?_,?_,hx.seq hy⟩
  · rw [squares_append]
    exact Nat.add_le_add hl hr
  intro b hb
  exact (List.mem_append.mp hb).elim (hp b) (hq b)

theorem Account.place (hx : Account D T R P g x) (e : Layout m n a) :
    Account D T R P g (Control.place e x) := by
  obtain ⟨f,hf,l,hl,hp,hx⟩ := hx
  exact ⟨f,hf,l,hl,hp,place_record hx e⟩

theorem Account.close (hx : Account D T R P g x) (A : Circuit n) :
    Account D T R P (2*A.length+g) (A ++ x ++ dagger A) := by
  have h := ((Account.ordinary A).join hx).join (Account.ordinary (dagger A))
  rw [dagger_cost] at h
  exact h.mono (by omega)

end FourierSchur.MainSwap.Native

end
end

-- Main Swap Supply
section

/-! The digital machine is addressed by the actual GridPrinter key.
The dimension-dependent price is charged to the real swap library
before releasing the basis-call addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open PulseSlot.Variable.Physical.Query.Wire (closesUnderWires parts_close)
open TransformReduction (Machine)
open RecursionNode (Weighted charges dial digitalTolerance)
open QueryPulseThreshold (threshold callExponent)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {V₀ : Machine}
variable {d t r K L N M B : ℕ} {p C : ℝ}

theorem closed (D : ∀ z, Circuit (w z)) (N r : ℕ) :
    closesUnderWires (library D N r) := by
  rintro m a U ⟨t,ht,ht',ha,he,j,hj,h⟩ e
  exact ⟨t,ht,ht',ha,he,j,hj,parts_close _ _ _ h e⟩

theorem adjusted (h : ⌈(22:ℝ)^r*C⌉₊ ≤ L) (d : ℕ) :
    surcharge C d (L^3) r ≤ (L:ℝ)^(3*d+1) := by
  rw [surcharge,Nat.cast_pow,← pow_mul,pow_succ,mul_comm ((22:ℝ)^r*C)]
  exact mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr h)) (by positivity)

theorem weighted (hC : 0 < C) (hD : Whole p C d D) (h : ⌈(22:ℝ)^r*C⌉₊ ≤ L) :
    Weighted (library D (L^3) r) (charges (p-2) ((L:ℝ)^(3*d+1))) := by
  intro n a U hu
  obtain ⟨ha,hg,_⟩ := occurrence hC hD hu
  have h₀ : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  refine hg.trans ((mul_le_mul_of_nonneg_left (adjusted h d) (by positivity)).trans_eq ?_)
  rw [charges,← mul_assoc,← Real.rpow_two,← Real.rpow_add h₀,show 2+(p-2)=p by ring]

theorem global_price (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (h : ⌈(22:ℝ)^r*C⌉₊ ≤ L) :
    Priced (library D (L^3) r)
      ⌈(Real.exp ((L^3:ℕ):ℝ))^(p-2)*(L:ℝ)^(3*d+1)⌉₊ := by
  intro n a U hu
  apply RecursionNode.range_charge (H:=Real.exp ((L^3:ℕ):ℝ)) (sub_nonneg.mpr hp)
    (by positivity) (weighted hC hD h) n a U
  refine ⟨?_,hu⟩
  obtain ⟨s,hs,_,_,ha,_⟩ := hu
  exact ha.trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr hs))

/-- The endpoint p=2 has a polynomial global price, even when
the largest dimension is exponential in L. -/
theorem square_price (hC : 0 < C) (hD : Whole 2 C d D) (h : ⌈(22:ℝ)^r*C⌉₊ ≤ L) :
    Priced (library D (L^3) r) (L^(3*d+1)) := by
  simpa only [sub_self,Real.rpow_zero,one_mul,← Nat.cast_pow,Nat.ceil_natCast]
    using global_price le_rfl hC hD h

def floorClock (K r : ℕ) (C : ℝ) :=
  max K (max ⌈(22:ℝ)^r*C⌉₊
    (max (threshold ((1:ℝ)+4+6) 1 10) ⌈callExponent ((1:ℝ)+4+6) 1 10⌉₊))

theorem dial_error (h : floorClock K r C ≤ L) :
    Real.exp (-((L^3:ℕ):ℝ)) ≤ digitalTolerance L := by
  have hx : callExponent ((1:ℝ)+4+6) 1 10 ≤ (L:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h))))
  rw [digitalTolerance,Real.exp_le_exp,neg_mul,neg_le_neg_iff,Nat.cast_pow,Nat.cast_pow,
    pow_succ' (L:ℝ) 2]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

def Field (V₀ : Machine) (D : ∀ z, Circuit (w z)) (r t L M B : ℕ) :=
  ∃ G : ℕ, ∃ δ : ℝ, G ≤ (L^2)^t ∧ 0 ≤ δ ∧ δ ≤ digitalTolerance L ∧
    ∀ u j, 0 < u → u ≤ M → 0 < j → j ≤ B →
    Ticket (library D (L^3) r) (V₀ (rawKey L u j B)) (dial L) u j B G δ

def Native (V₀ : Machine) (D : ∀ z, Circuit (w z)) (r t K : ℕ) :=
  ∀ L : ℕ, 1000 ≤ L → K ≤ L →
  ∀ M B : ℕ, 0 < M → (M:ℝ) ≤ Real.exp L → M ≤ B^2 →
    (B:ℝ) ≤ Real.exp ((L^2:ℕ):ℝ) → Field V₀ D r t L M B

theorem provision (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (native : Native V₀ D r t K) :
    Source V₀ (fun L => library D (L^3) r) t (floorClock K r C) (p-2) (3*d+1) := by
  intro L hl hL
  obtain ⟨hk,hg,hq,_⟩ := (show K ≤ L ∧ ⌈(22:ℝ)^r*C⌉₊ ≤ L ∧
      threshold ((1:ℝ)+4+6) 1 10 ≤ L ∧ ⌈callExponent ((1:ℝ)+4+6) 1 10⌉₊ ≤ L by
    simpa only [floorClock,max_le_iff] using hL)
  refine ⟨?_,weighted hC hD hg⟩
  intro M B hm he ha hb
  obtain ⟨G,δ,hG,hδ,hd,hf⟩ := native L hl hk M B hm he ha hb
  have hq' : threshold ((1:ℝ)+4+6) 1 10 ≤ L^2 := hq.trans (Nat.le_self_pow (by decide) L)
  refine ⟨G,⌈(Real.exp ((L^3:ℕ):ℝ))^(p-2)*(L:ℝ)^(3*d+1)⌉₊,δ,hG,hq',hd,?_,fun u j hu hu' hj hj' => (hf u j hu hu' hj hj').slot⟩
  intro b h₁ h₂
  refine ⟨?_,global_price hp hC hD hg,hδ,hm,h₁,h₂⟩
  intro u j hu hu' hj hj'
  exact (hf u j hu hu' hj (hj'.trans h₂)).compiles (closed _ _ _)

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Flow Mixed
section

/-! A pulse may reverse its Hamiltonian by using the adjoint circuit.
There is one entry of the same dimension at each marked occurrence,
even when signs alternate in the middle of a subdivision. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.ExteriorFlow.Program
open Model QueryPhysical
open DigitalPulse.Edge.Guard (Trace inverted charged)
variable {w t j i m q r n : ℕ} {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}
variable {F : Circuit n} {S T : Circuit m}

def Both (lib : Library) (F : Circuit n) (w : ℕ) (S : Circuit m) (j : ℕ) : Prop :=
  ∃ k, S.length = k + j*F.length ∧ Billed lib S k (List.replicate j w) ∧
    Billed lib (dagger S) k (List.replicate j w)

variable {lib : Library}

theorem Both.free (S : Circuit m) : Both lib F w S 0 := by
  refine ⟨S.length,by simp,.gates _,?_⟩
  rw [← dagger_cost S]
  exact .gates _

theorem Both.join (h₁ : Both lib F w S i) (h₂ : Both lib F w T j) :
    Both lib F w (S++T) (i+j) := by
  obtain ⟨k,hk,hv,hv'⟩ := h₁
  obtain ⟨l,hl,hu,hu'⟩ := h₂
  refine ⟨k+l,?_,?_,?_⟩
  · rw [append_cost,hk,hl,add_mul]
    omega
  · rw [List.replicate_add]
    exact .seq hv hu
  · rw [Nat.add_comm i j,Nat.add_comm k l,List.replicate_add]
    simp only [dagger,List.reverse_append,List.map_append]
    exact .seq hu' hv'

theorem Both.surround (P : Circuit m) (hs : Both lib F w S j) :
    Both lib F w (P ++ S ++ dagger P) j := by
  have h := ((Both.free P).join hs).join (Both.free (dagger P))
  rw [Nat.zero_add,Nat.add_zero] at h
  exact h

theorem Both.word (V : ℕ → Circuit m) (n : ℕ)
    (h : ∀ i < n, Both lib F w (V i) j) :
    Both lib F w (gates V n) (n*j) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact .free _
  | succ n ih =>
    rw [gates_succ,Nat.succ_mul]
    exact (ih fun i hi => h i (by omega)).join (h n (by omega))

theorem Both.repeated (V : ℕ → Circuit m) (n l : ℕ)
    (h : ∀ i < n, Both lib F w (V i) j) :
    Both lib F w (batch V n l) (l*n*j) := by
  induction l with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; exact .free _
  | succ l ih =>
    rw [batch_succ,Nat.succ_mul,Nat.add_mul]
    exact ih.join (Both.word V n h)

theorem Both.trace (ht : 1 ≤ t) (hw : 1 ≤ w) (he : (w:ℝ) ≤ Real.exp t)
    (hs : Trace (D (Nat.pair w t)) S j ∨ Trace (dagger (D (Nat.pair w t))) S j) :
    Both (MainSwap.library D t r) (D (Nat.pair w t)) w S j := by
  rcases hs with h|h
  · have h₁ := Nat.sub_add_cancel (charged h)
    exact ⟨_,h₁.symm,trace_bill ht le_rfl hw he h h₁.symm⟩
  · have h' := inverted h
    rw [TMAdjoint.involutive] at h'
    have h₁ := Nat.sub_add_cancel (charged h')
    obtain ⟨hq,hq'⟩ := trace_bill (R:=r) ht le_rfl hw he h' h₁.symm
    rw [TMAdjoint.involutive] at hq'
    exact ⟨_,(dagger_cost S).symm.trans h₁.symm,hq',hq⟩

end FourierSchur.ExteriorFlow.Program

end
end

-- Exterior Join Native Constant
section

/-! A fixed local alphabet gives the very same script in both
directions. Changing public upper bounds does not change a sublist. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model QueryPhysical
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
variable {n b G g T R t r : ℕ} {P Q : ℕ → Prop} {x : Circuit n} {l : List ℕ}

theorem grow_record (ht : T ≤ t) (hr : R ≤ r) (h : Billed (library D T R) x g l) :
    Billed (library D t r) x g l := by
  induction h with
  | gates => exact .gates _
  | call h =>
    obtain ⟨s,hs,hs',ha,hb,j,hj,h⟩ := h
    exact .call ⟨s,hs.trans ht,hs',ha,hb,j,hj.trans hr,h⟩
  | seq _ _ hi hj => exact hi.seq hj

theorem Account.grow (ht : T ≤ t) (hr : R ≤ r) (h : Account D T R P G x) :
    Account D t r P G x := by
  obtain ⟨f,hf,l,hl,hp,hx⟩ := h
  exact ⟨f,hf,l,hl,hp,grow_record ht hr hx⟩

theorem Account.weaken (h : Account D T R P G x) (hp : ∀ a, P a → Q a) :
    Account D T R Q G x := by
  obtain ⟨f,hf,l,hl,hq,hx⟩ := h
  exact ⟨f,hf,l,hl,fun a ha => hp a (hq a ha),hx⟩

theorem Account.inv (h : Account D T R P G x) : Account D T R P G (dagger x) := by
  obtain ⟨f,hf,l,hl,hp,hx⟩ := h
  have hs : squares l.reverse = squares l := by simp [squares]
  exact ⟨f,hf,l.reverse,hs.trans_le hl,fun a h => hp a (List.mem_reverse.mp h),
    reverse_record hx⟩

theorem Receipt.uniform (h : Receipt D T R P G x) (hb : ∀ a, P a → a = b) :
    ∃ f ≤ G, ∃ l, Billed (library D T R) x f l ∧ Billed (library D T R) (dagger x) f l ∧
      squares l ≤ G ∧ ∀ a ∈ l, P a := by
  obtain ⟨f,hf,l,hl,hp,hx,hy⟩ := h
  have hu : ∀ a ∈ l, a = b := fun a ha => hb a (hp a ha)
  have he : l.reverse = l := by
    calc
      l.reverse = (List.replicate l.length b).reverse :=
        congrArg List.reverse (List.eq_replicate_length.mpr hu)
      _ = l := by rw [List.reverse_replicate]; exact (List.eq_replicate_length.mpr hu).symm
  rw [he] at hy
  exact ⟨f,hf,l,hx,hy,hl,hp⟩

theorem Receipt.constant (h : Receipt D T R (fun a => a = b) G x) :
    ∃ f ≤ G, ∃ l, Billed (library D T R) x f l ∧ Billed (library D T R) (dagger x) f l ∧
      squares l ≤ G ∧ ∀ a ∈ l, a = b :=
  h.uniform (b:=b) (fun _ h => h)

end FourierSchur.MainSwap.Native

end
end

-- Exterior Join Native Drive
section

/-! The signed-time driver on the original clock. Each digit executes
its literal exchange leaves unconditionally between two routing
networks. In particular the number of controls of a leaf is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model Control QueryPhysical
open PulseSlot.Variable.Physical
open OriginalAlphabet.Retained (front)
open PulseSlot.Signed (addresses)
open PulseRoutePlace (relabel)
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
variable {P : ℕ → Prop} {n m a p b G T R : ℕ} {x : Circuit n}

theorem wire_closed (D : ∀ z, Circuit (w z)) (T R : ℕ) :
    Query.Wire.closesUnderWires (library D T R) := by
  rintro n a x ⟨s,hs,hs',ha,he,j,hj,h⟩ e
  exact ⟨s,hs,hs',ha,he,j,hj,Query.Wire.parts_close _ _ _ h e⟩

theorem Account.relabel (h : Account D T R P G x) (e : Equiv.Perm (Fin n)) :
    Account D T R P G (PulseRoutePlace.relabel e x) := by
  obtain ⟨f,hf,l,hl,hp,hx⟩ := h
  exact ⟨f,hf,l,hl,hp,Query.Wire.relabel_trace (wire_closed _ _ _) hx e⟩

theorem play (hn : 0 < n) (i : Fin p) {U : Circuit (n+a)} (h : Account D T R P G U) :
    Account D T R P (14*n+G) (Select.play hn a i U) := by
  have hu : Account D T R P G (PulseCompact.beside n U) := h.place _
  have hg := (hu.place (front p (n+(n+a)))).close (Select.tap hn a i)
  rw [Select.tap_price] at hg
  exact hg.mono (by omega)

theorem scan (hn : 0 < n) {U : Fin (b+1+2) → Circuit (n+a)}
    (hu : ∀ i, Account D T R P G (U i)) (is : List (Fin (b+1+2))) :
    Account D T R P (is.length*(14*n+G)) (Query.scan (b:=b) hn a U is) := by
  induction is with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact Account.ordinary ([] : Circuit (2*b+4+(n+(n+a))))
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul is.length (14*n+G),Nat.add_comm (is.length*(14*n+G))]
    exact (play hn (PulseSlot.Signed.addresses b i) (hu i)).join ih

theorem drive (hb : b ≤ m) (hn : 0 < n) {U : Fin (m+2) → Circuit (n+a)}
    (hu : ∀ i, Account D T R P G (U i)) :
    Account D T R P ((b+3)*(14*n+G)) (Query.drive hb hn a U) := by
  have h := scan (b:=b) (a:=a) hn (U:=U ∘ Query.liftDigit hb)
    (fun i => hu (Query.liftDigit hb i)) (List.finRange (b+1+2))
  rw [List.length_finRange] at h
  exact h

theorem fork (hn : 0 < n) {U : Bool → Circuit (n+a)}
    (hu : ∀ i, Account D T R P G (U i)) :
    Account D T R P (2*(14*n+G+1)) (Query.fork hn a U) := by
  have ht : Account D T R P 1 (Query.toggle (n+(n+a))) := Account.ordinary (Query.toggle (n+(n+a)))
  have h := (((play hn (0:Fin 1) (hu true)).join ht).join
    (play hn (0:Fin 1) (hu false))).join ht
  exact h.mono (by omega)

theorem duplex (hn : 0 < n) {M : Bool → ℕ} {U : ∀ i, Circuit (M i)}
    (hu : ∀ i, Account D T R P G (U i)) :
    Account D T R P (2*(14*n+G+1)) (Query.duplex hn M U) :=
  fork hn (a:=M true+M false) (U:=Query.arms n M U) (fun i => (hu i).place _)

theorem combine (hb : b ≤ m) (hn : 0 < n) {M : Bool → ℕ}
    {U : ∀ i, Fin (m+2) → Circuit (n+M i)}
    (hu : ∀ i j, Account D T R P G (U i j)) :
    Account D T R P (Query.fee b n G) (Query.combine hb hn M U) :=
  duplex (Query.live_pos b n) (M:=fun i => Query.spanSize b n (M i))
    (U:=fun i => Query.drive hb hn (M i) (U i))
    (fun i => drive (a:=M i) hb hn (U:=U i) (hu i))

end FourierSchur.MainSwap.Native

end
end

-- Exterior Join Native Seed
section

/-! From a segment on the retained hot design register to a payload
packet. The trigger mask and both design flights are ordinary gates.
All inner exchanges have the same clock keys and control depths. -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 7700
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.MainSwap.Packet
open Model Model.Generation Control EffectiveLibraryBits
open PulseSlot.Variable PulseSlot.Variable.Physical
open OriginalAlphabet (designCoefficient)
open OriginalAlphabet.ActiveKeys (Stamp)
open OriginalAlphabet.RationalPair (library)
open OriginalAlphabet.GridPrinter (fadd fmul)
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseCompact (defect)
open TMAdjoint (uniform_append uniform_dagger)
open SmallEraseTM (parameters)
open Native (Account)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
variable {K p w L D n m : ℕ} {a y δ : ℝ}

abbrev space (K p w n m : ℕ) := Masked.total K p w + (Prepare.effort (p+w) n + m)

theorem spare {K p w n m : ℕ} (h : 0 < Prepare.seed (p+w) n) :
    Masked.total K p w + 1 ≤ space K p w n m :=
  Nat.add_le_add_left ((show 1 ≤ Prepare.seed (p+w) n from h).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) _

def prepared (nk : 0 < K) (h : 0 < Prepare.seed (p+w) n) (dual : Bool)
    (U : Circuit (space K p w n m)) : Circuit (space K p w n m + extent K p w) :=
  (check nk (spare h)).protect (install n h dual U)

theorem prepared_pos (nk : 0 < K) (h : 0 < Prepare.seed (p+w) n) (dual : Bool)
    (U : Circuit (space K p w n m)) : 0 < (prepared nk h dual U).length := by
  unfold prepared Stamp.protect OriginalAlphabet.Interlock.close
  erw [List.length_append,List.length_append,place_length,install_length]
  omega

theorem prepared_error (nk : 0 < K)
    (he : bits L countPower D = p+w) (e : 2^p*2^w = 2^bits L countPower D)
    (hL : 240 ≤ L) (ha : 0 ≤ a) (dual : Bool) (hδ : 0 ≤ δ)
    {U : Circuit (frameSize L D K p w a m)}
    (hs : ∀ i : Sectors p w K, Steps he e hL dual (Stamp.entry i) (Stamp.exitWord i) y δ U)
    (x : inputs p w K) :
    let Z := prepared nk (Prepare.positive he hL ha) dual U
    let h₀ := ((fit K p w).trans (Nat.le_add_right _ (keySize L D p w a + m))).trans
      (Nat.le_add_right _ (extent K p w))
    let t := evolveAt dual y x
    ‖defect Z h₀ (state x) (state t)‖ ≤ ‖x‖*δ ∧
      ‖defect (dagger Z) h₀ (state t) (state x)‖ ≤ ‖x‖*δ :=
  aggregate nk (frame_spare he hL ha K m) hδ (enter_all he e hL ha dual hs) x

section Printing
variable {F P W N M : ℕ → ℕ} {Z : ℕ → Bool}

theorem prepared_uniform (hk : Fast F) (hp : Fast P) (hw : Fast W)
    (hn : Fast N) (hm : Fast M) (hd : Fast Z)
    (nk : ∀ z, 0 < F z) (h : ∀ z, 0 < Prepare.seed (P z+W z) (N z))
    {U : ∀ z, Circuit (space (F z) (P z) (W z) (N z) (M z))}
    (hu : Uniform parameters _ U) :
    let R := fun z => space (F z) (P z) (W z) (N z) (M z) + extent (F z) (P z) (W z)
    let C := fun z => prepared (nk z) (h z) (Z z) (U z)
    Fast R ∧ Uniform parameters R C ∧ Uniform parameters R (fun z => dagger (C z)) := by
  intro R C
  have ht := Masked.total_fast hk hp hw
  have he := Prepare.effort_fast (fadd hp hw) hn
  have hR := fadd ht (fadd he hm)
  have hb := fadd (fadd hp hw) (fast_const 1)
  have hx := fadd (fmul (fadd hk hk) (fadd hb (fast_const 1))) (fast_const 1)
  have hr : Fast R := fadd hR hx
  have hl := Prepare.loader_uniform hk (fadd hp hw) hn hm hd nk h
  have hI := uniform_append (uniform_append hl hu) (uniform_dagger hl)
  have hP := Stamp.plan_uniform (K:=fun z => F z + F z)
    (B:=fun z => digits (P z) (W z)) (S:=fun z => Masked.total (F z) (P z) (W z))
    (C:=fun _ => 1) (N:=fun z => space (F z) (P z) (W z) (N z) (M z))
    (fun z => Nat.add_pos_left (nk z) _) (fun _ => Nat.one_pos)
    (fun _ => fit _ _ _) (fun z => spare (h z)) (fadd hk hk) hb (fast_const 1) ht hR
  have hs := SmallEraseTM.uniform_flat hI (fun z => extent (F z) (P z) (W z)) hr
  have hc : Uniform parameters R C := uniform_append (uniform_append hP hs) (uniform_dagger hP)
  exact ⟨hr,hc,uniform_dagger hc⟩

end Printing

def seedFee (a : ℝ) : Polynomial ℕ :=
  94*Vacua.Print.seedRule a + 24*(Polynomial.C (designCoefficient a)*Polynomial.X+2)+12

theorem seedFee_eval (a : ℝ) (L : ℕ) :
    (seedFee a).eval L =
      94*(Vacua.Print.seedRule a).eval L + 24*(designCoefficient a*L+2)+12 := by
  unfold seedFee
  generalize Vacua.Print.seedRule a = u
  generalize designCoefficient a = d
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_C]

theorem prepared_cost {N : ℕ → ℕ} {S : ∀ z, Circuit (N z)} {T R G : ℕ} {P : ℕ → Prop}
    (nk : 0 < K) (he : bits L countPower D = p+w) (hL : 240 ≤ L)
    (ha : (power countPower:ℝ) ≤ a) (hd : (D:ℝ) ≤ Real.exp (a*L)) (dual : Bool)
    {U : Circuit (frameSize L D K p w a m)} (hu : Account S T R P G U) :
    Account S T R P (G + K*(seedFee a).eval L)
      (prepared nk (Prepare.positive he hL ((Nat.cast_nonneg _).trans ha)) dual U) := by
  let s := OriginalAlphabet.RationalPair.library.length L D a
  have h := Prepare.positive he hL ((Nat.cast_nonneg _).trans ha)
  let Y := Prepare.loader K (p+w) s m h dual
  let X := check nk (spare (K:=K) (m:=m) h)
  have hY : Y.length = Prepare.seed (p+w) s + (K+K)*(23*Prepare.seed (p+w) s) := by
    unfold Y Prepare.loader
    erw [Prepare.keep_count,Prepare.design_length]
  have ht := (((hu.close Y).place (flat _ (extent K p w))).close X.gates)
  refine ht.mono ?_
  have hX : X.gates.length ≤ extent K p w*6 := X.length
  have hs : Prepare.seed (p+w) s ≤ (Vacua.Print.seedRule a).eval L := by
    rw [← he]
    exact Vacua.Print.seed_budget hL ha hd
  have he' : p+w ≤ designCoefficient a*L := he.symm.trans_le (Vacua.Print.word_bound hL ha hd)
  have hn : Prepare.seed (p+w) s ≤ K*(Vacua.Print.seedRule a).eval L :=
    hs.trans (Nat.le_mul_of_pos_left _ nk)
  change X.gates.length ≤ ((K+K)*(p+w+2)+1)*6 at hX
  erw [hY,seedFee_eval]
  linarith only [hX,hn,Nat.mul_le_mul_left K hs,Nat.mul_le_mul_left K he',nk]

end FourierSchur.MainSwap.Packet

end
end

-- Main Swap Outer Cost
section

/-! The two conjugating threshold circuits are ordinary gates. Charges for
the repeated incident exchange circuits are carried through the true gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1300
noncomputable section
namespace FourierSchur.MainSwap.Rows
open Model Native PulseGrid OriginalAlphabet
open PulseSlot.Variable PulseSlot.Variable.Physical
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open scoped Classical

variable {K p w n j L d T R G : ℕ} {P : ℕ → Prop} {A a : ℝ}
    {W : ℕ → ℕ} {D : ∀ z, Circuit (W z)}

theorem protect_cost (hp : 1 ≤ p+w) (e : dataWidth K p w ≤ n)
    (j : ℕ) (s : Bool) {U : Circuit n} (h : Account D T R P G U) :
    Account D T R P (2*Restrict.fee K p w + G) (row j e s U) := by
  apply (h.close (extendCircuit e (if s then phase p w K j else []))).mono
  rw [extend_length]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  cases s
  · exact Nat.zero_le _
  · exact fee K j hp

theorem series (hp : 1 ≤ p+w) (e : dataWidth K p w ≤ n)
    (j : ℕ) (s : ℕ → Bool) (U : ℕ → Circuit n) (u : List ℕ)
    (h : ∀ i ∈ u, Account D T R P G (U i)) :
    Account D T R P (u.length*(2*Restrict.fee K p w + G)) (runRows j e s U u) := by
  induction u with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact Account.ordinary []

  | cons i u ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (protect_cost hp e j (s i) (h i List.mem_cons_self)).join
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

theorem ledger (hp : 1 ≤ p+w) (e : dataWidth K p w ≤ n) (j : ℕ)
    (b : Bool) (U : ℕ → Circuit n)
    (h : ∀ i < outer L A a b, Account D T R P G (U i)) :
    Account D T R P (outer L A a b*(2*Restrict.fee K p w + G)) (rowList j e L A a b U) := by
  cases b
  · exact (h 0 Nat.one_pos).mono (by rw [outer,if_neg (by decide),one_mul]; omega)
  have hh := series hp e j (PulseAddress.Outer.switch L) U (List.range (outer L A a true))
    (fun i hi => h i (List.mem_range.mp hi))
  rw [List.length_range] at hh
  exact hh

theorem rounds (hL : 240 ≤ L) (hd : 1 ≤ d)
    (hs : 2^p*2^w = 2^bits L countPower d)
    (A a : ℝ) (b : Bool) :
    outer L A a b ≤ L^bill A a := by
  cases b
  · exact Nat.one_le_pow _ _ (by omega)
  have h := (sequence_cost hL hd hs
    (show |(0:ℝ)| ≤ ((2^p*2^w:ℕ):ℝ)/d by rw [abs_zero]; positivity) (A+1) (a+1)).1
  rw [PulseAddress.Outer.length_eq] at h
  exact h

theorem digit_bound (hL : 240 ≤ L) (hu : (power countPower:ℝ) ≤ a)
    (hd : (d:ℝ) ≤ Real.exp (a*L)) (hw : bits L countPower d = p+w)
    (hc : designCoefficient a+1 ≤ L) : p+w+1 ≤ L^2 := by
  have h := Vacua.Print.word_bound hL hu hd
  rw [hw] at h
  have ht := Nat.mul_le_mul_right L hc
  rw [Nat.add_mul,one_mul,← sq] at ht
  omega

theorem guard_cost (K : ℕ) (hL : 240 ≤ L) (hw : p+w+1 ≤ L^2) :
    2*Restrict.fee K p w ≤ K*L^11 := by
  calc
    _ = K*(176*(p+w+1)^5) := by unfold Restrict.fee; ring
    _ ≤ K*(L*(L^2)^5) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hw _))
    _ = _ := by ring

theorem account (hp : 1 ≤ p+w) (e : dataWidth K p w ≤ n) (j : ℕ)
    (b : Bool) (U : ℕ → Circuit n) (c : ℕ)
    (h : ∀ i < outer L A a b, Account D T R P (K*L^c) (U i))
    (hL : 240 ≤ L) (hd : 1 ≤ d) (hs : 2^p*2^w = 2^bits L countPower d)
    (hw : p+w+1 ≤ L^2) :
    Account D T R P (K*L^(bill A a+c+12)) (rowList j e L A a b U) := by
  have hm : 1 ≤ L := by omega
  refine (ledger hp e j b U h).mono ?_
  calc
    _ ≤ L^bill A a * (K*L^(c+11)+K*L^(c+11)) := by
      exact Nat.mul_le_mul (rounds hL hd hs A a b) (Nat.add_le_add
        ((guard_cost K hL hw).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by omega))))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by omega))))
    _ ≤ L^bill A a * (L*(K*L^(c+11))) := by
      rw [← two_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by rw [pow_add L (_+c),pow_add L (bill A a) c,pow_add L c]; ring

end FourierSchur.MainSwap.Rows

end
end

-- Main Swap Applied
section

/-! Apply the swap price to the actual output. A gate interval under
the adjoint or wire embeddings still refers to the original call. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.MainSwap.Direct
open Model QueryPhysical
open EffectiveLibraryBits
open FourierSchur.Uniform (Instance params)
open RowCircuitGenerator (clock width valid entries eps)
open TransformReduction (Machine)
open SmallUniform (targetCost)
open PulseSlot.Visit (parts)
open ExteriorJoin (SwapAction)
open SmallEraseTM (parameters)
open Recursion (weight)
variable {n a L t K r e s d : ℕ} {p C J c : ℝ} {F : Circuit n}
  {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)} {V T : Machine} {x : Instance}

/-- The original swap matrix, the exact guarded and placed word, and
its physical interval in F. In particular a=1 is admissible. -/
def Occurs (D : ∀ z, Circuit (w z)) (L r a : ℕ) (F : Circuit n) :=
  ∃ t ≤ L^3, 1 ≤ t ∧ 1 ≤ a ∧ (a:ℝ) ≤ Real.exp t ∧
    SwapAction (D (Nat.pair a t)) (32*t) (a^2) a (Real.exp (-(t:ℝ))) ∧
    ∃ j ≤ r, ∃ m : ℕ, ∃ U : Circuit m,
      parts (D (Nat.pair a t)) a j m a U ∧
      U.length ≤ 22^j * (D (Nat.pair a t)).length ∧ Inside F U

theorem actual_cell (hD : Whole p C d D) {g : ℕ} {l : List ℕ}
    (h : Billed (Extended (library D (L^3) r)) F g l) (ha : a ∈ l) :
    Occurs D L r a F := by
  obtain ⟨m,U,⟨t,ht,ht',ha,he,j,hj,hU⟩,hi⟩ := inside_library h ha
  exact ⟨t,ht,ht',ha,he,(hD a t ha ht' he).2,j,hj,m,U,hU,cell hU,hi⟩

def Fourier (D : ∀ z, Circuit (w z)) (K r e : ℕ)
    (cost : ℕ → ℕ → ℝ) (J c : ℝ) (x : Instance) :=
  let L := clock K x
  let Q := GateBounds.narrow Main.data x.1 x.2.1
  ∃ b : ℕ, ∃ U : Circuit (Q.wires+b), ∃ g : ℕ, ∃ l : List ℕ,
    RowHalvingScale.Bounded (2*L^6*x.1*((L^2)^e))
      (Recursion.radius x.1 (width x)*((L^2)^e:ℕ)) l ∧
    (∃ f, Outline (library D (L^3) r) U g l f) ∧
    (∃ f, Outline (library D (L^3) r) (dagger U) g l.reverse f) ∧
    (∀ a ∈ l, Occurs D L r a U ∧ Occurs D L r a (dagger U)) ∧
    x.1 ≤ U.length ∧ (U.length:ℝ) ≤ targetCost cost J c x ∧
    ∀ y z, Q.valid y z → ‖y‖ = 1 →
      ‖run U (clean Q.wires b y) - clean Q.wires b z‖ ≤ eps x ∧
      ‖run (dagger U) (clean Q.wires b z) - clean Q.wires b y‖ ≤ eps x

theorem Product.fourier (hD : Whole p C d D) (hx : valid x)
    (h : Product V T (fun l => library D (l^3) r) K t e (p-2) J c x) :
    Fourier D K r e (weight (p-2)) J c x := by
  obtain ⟨_,b,U,_,j,l,_,_,_,_,_,_,_,hl,⟨f,hf⟩,⟨m,hm⟩,hn,hu,act⟩ := h
  rw [(RowCircuitGenerator.cap hx).2.2.1] at hn
  refine ⟨b,U,2*x.1+j,l,hl,⟨f,hf⟩,⟨m,hm⟩,?_,hn,hu,act⟩
  intro a ha
  exact ⟨actual_cell hD hf.bill ha,actual_cell hD hm.bill (List.mem_reverse.mpr ha)⟩

theorem recursive (hp : 2 ≤ p) (hC : 0 < C) (hD : Whole p C d D)
    (ht : 2 ≤ t) (native : Native V D r t K) :
    ∃ (H e : ℕ) (T : Machine) (J c : ℝ),
      0 < J ∧ 0 < c ∧ floorClock K r C ≤ H ∧ Fast (fun q => (T q).1) ∧
      InteractionLayerNext.Layer61 V T t H e ∧ InteractionLayerNext.Rows52 V T t H e ∧
      Public H ∧ ∀ x : Instance, valid x →
        Product V T (fun l => library D (l^3) r) H t e (p-2) J c x ∧
        Fourier D H r e (weight (p-2)) J c x := by
  obtain ⟨H,e,T,J,c,hJ,hc,hH,hw,h₁,h₂,h₃,h⟩ :=
    compile ht (sub_nonneg.mpr hp) (provision hp hC hD native)
  exact ⟨H,e,T,J,c,hJ,hc,hH,hw,h₁,h₂,h₃,fun x hx =>
    ⟨h x hx,(h x hx).fourier hD hx⟩⟩

theorem endpoint (hC : 0 < C) (hD : Whole 2 C d D)
    (ht : 2 ≤ t) (native : Native V D r t K) :
    ∃ (H e : ℕ) (J c : ℝ),
      0 < J ∧ 0 < c ∧ Public H ∧ ∀ x : Instance, valid x →
        Fourier D H r e (fun n _ => (n:ℝ)) J c x := by
  obtain ⟨H,e,_,J,c,hJ,hc,_,_,_,_,hp,h⟩ := recursive le_rfl hC hD ht native
  have he : weight ((2:ℝ)-2) = (fun n _ : ℕ => (n:ℝ)) := by
    funext n m
    simp [weight]
  exact ⟨H,e,J,c,hJ,hc,hp,fun x hx => he ▸ (h x hx).2⟩

/-- Both gate directions use one binary time index on the full alphabet
domain, including the one-letter phase. -/
theorem scheduled (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
      0 < C ∧ Fast w ∧ (∀ z, 1 ≤ w z) ∧ Generation.Uniform parameters w D ∧
      Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Whole p C d D ∧
      ∀ b : Raw → ℕ, Fast b →
        Fast (fun q => w (send b q)) ∧
        Generation.Uniform parameters (fun q => w (send b q)) (fun q => D (send b q)) ∧
        Generation.Uniform parameters (fun q => w (send b q))
          (fun q => dagger (D (send b q))) ∧
        ∀ L u j B : ℕ, 1 ≤ L →
          let a := b (L,u,j,B)
          1 ≤ a → (a:ℝ) ≤ Real.exp ((L^3:ℕ):ℝ) →
          let F := D (send b (rawKey L u j B))
          (F.length:ℝ) ≤ (a:ℝ)^p * (C*(L:ℝ)^(3*d)) ∧
          SwapAction F (32*L^3) (a*a) a (Real.exp (-((L^3:ℕ):ℝ))) := by
  obtain ⟨C,d,w,D,hC,hw,h₁,hf,hi,hD⟩ := positive_book hp hyp
  refine ⟨C,d,w,D,hC,hw,h₁,hf,hi,hD,?_⟩
  intro b hb
  obtain ⟨hW,hF,hI⟩ := send_uniform hb hw hf
  refine ⟨hW,hF,hI,?_⟩
  intro L u j B hl a ha he
  rw [send_key b hl]
  exact cube_action hD hl ha he

end FourierSchur.MainSwap.Direct

end
end

-- Exterior Join Native Emit
section

/-! The retained physical pulse in native order. The routing proof
uses the unrestricted ordinary length only to establish the metric
estimate. Its independent exchange account follows the two actual
gate permutations, and the inverse traverses that account backwards. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 1600
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model Model.Generation EffectiveLibraryBits
open PulseSlot (allSizes)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (high low sites ambient cutoff height sizeAt precision supplyBits
  budget fanAccuracy cutoff_fits ambient_fits sites_pos precision_lt output nativeOrder
  nativeWorks)
open SmallEraseTM (parameters)
open SmallUniform (indexed)
open PulseCompact (defect)
open OriginalAlphabet.Retained (weight)
open scoped Classical
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits

abbrev Rows (U : Bool → ℕ → ℕ) :=
  ∀ i z, ℕ → Circuit (dataWidth (sites z) (high z) (Query.Wire.low z)+U i z)

def span (A : ℝ) (r : ℕ) (U : Bool → ℕ → ℕ) (z : ℕ) :=
  sizeAt (Query.Wire.precision A r z) (sites z) (high z) (Query.Wire.low z) (fun i => U i z)

theorem fits (A : ℝ) (r : ℕ) (U : Bool → ℕ → ℕ) (z : ℕ) :
    Query.Wire.size (Query.Wire.precision A r z) (sites z) (Nat.clog 2 (cutoff z)) ≤ span A r U z :=
  Query.Wire.route_le (p:=high z) (w:=Query.Wire.low z)
    (Nat.add_sub_of_le (Query.Wire.bits_fit (cutoff_fits z))).symm
    (Query.fits_size (Query.Wire.precision A r z) (dataWidth (sites z) (high z) (Query.Wire.low z))
      (fun i => U i z))

variable {A : ℝ} {r z : ℕ} {U : Bool → ℕ → ℕ}
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
variable {P : ℕ → Prop} {G T R : ℕ}

def emit (hA : 0 ≤ A) (r : ℕ) (U : Bool → ℕ → ℕ) (V : Rows U) (z : ℕ) :
    Circuit (span A r U z) :=
  nativeOrder (j:=cutoff z) (fits A r U z) (output (U:=U) hA r V z)

theorem span_fast (A : ℝ) (r : ℕ) (hu : ∀ i, Fast (U i)) : Fast (span A r U) :=
  Query.Wire.size_fast (Query.Wire.precision_fast A r) Query.Wire.sites_fast
    Query.Wire.high_fast Query.Wire.low_fast hu

theorem emit_uniform (hA : 0 ≤ A) (r : ℕ) {V : Rows U} (hu : ∀ i, Fast (U i))
    (hv : ∀ i, Uniform parameters _ (indexed (V i))) :
    Fast (span A r U) ∧ Uniform parameters (span A r U) (emit hA r U V) ∧
      Uniform parameters (span A r U) (fun z => dagger (emit hA r U V z)) :=
  ⟨span_fast A r hu,
    Query.Wire.generated_order (I:=Query.Wire.precision A r) (J:=sites) (T:=cutoff) (S:=span A r U)
      (F:=output (U:=U) hA r V) (Query.Wire.precision_fast A r) (span_fast A r hu)
      (fits A r U) (Query.Wire.output_uniform (U:=U) hA r V hu hv).1⟩

def Works (A : ℝ) (r z : ℕ) (V : Rows U) : Prop :=
  ∀ i (j : Fin (supplyBits A r z+2)),
    ∀ hc : Restrict.Fits (high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z), ∀ v,
    let E := packet (cutoff_fits z) (ambient_fits z) hc
    ‖defect (V i z j.val) (Nat.le_add_right _ (U i z)) (E v)
      (E (Restrict.act i (weight (supplyBits A r z) j) v))‖ ≤
      ‖v‖*Real.exp (-(fanAccuracy A r)*height z)

theorem emit_correct (hA : 0 ≤ A) (hL : allSizes (budget A r) 1 ≤ height z)
    {V : Rows U} (hv : Works A r z V) :
    nativeWorks (emit hA r U V z) (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
      (Real.exp (-(budget A r)*height z)) := by
  have hc : Restrict.Fits (high z) (Query.Wire.low z) (sites z) (cutoff z) (ambient z) := by
    intro n hn hn'
    have hd : ambient z ≤ 2^HaarFinalParam.bits (height z) PaddedPhysical.countPower (ambient z) :=
      (le_max_left _ _).trans (Nat.le_pow_clog (by decide : 1<2) _)
    have he : 2^high z * 2^Query.Wire.low z = 2^HaarFinalParam.bits (height z) PaddedPhysical.countPower (ambient z) :=
      Moments.group_partition (sites z) _
    rw [he]
    exact Moments.padded_capacity (K:=sites z) (j:=cutoff z) (min_le_left _ _) hd hn hn'
  let F := fun i (j : Fin (supplyBits A r z+2)) => V i z j.val
  let G := fun i => ∑ j, (F i j).length
  have hg (i : Bool) : PulseSlot.Variable.Physical.valid (K:=sites z) (D:=ambient z)
      (p:=high z) (w:=Query.Wire.low z) (j:=cutoff z) (u:=U i z) (b:=supplyBits A r z) ([] : Circuit 0) 0 0 (G i)
      (cutoff_fits z) (ambient_fits z) hc i
      (Real.exp (-(fanAccuracy A r)*height z)) (F i) := by
    intro j
    have a : (F i j).length ≤ G i := Finset.single_le_sum
      (f:=fun j => (F i j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    constructor
    · exact (PulseSlot.Visit.ordinary ([] : Circuit 0) 0 (F i j)).mono a
    intro v
    have hv' := hv i j hc v
    dsimp only [F] at *
    with_reducible exact hv'
  have ht : Query.tol (Query.Wire.precision A r z) (Real.exp (-(fanAccuracy A r)*height z)) ≤
      Real.exp (-(budget A r)*height z) :=
    Query.tolerated (A:=budget A r) (C:=1) (L:=height z) (precision_lt hA r z) hL
  have hr := (Query.Wire.split_routed (U:=fun i => U i z) (V:=F)
    (device:=fun _ => ([] : Circuit 0)) (dep:=fun _ => 0) (calls:=fun _ => 0)
    (cost:=G) (h:=cutoff_fits z) (hw:=ambient_fits z) (hc:=hc)
    (precision_lt hA r z).le (sites_pos z) (Real.exp_pos _).le ht hg).2
  exact hr.native_works

theorem emit_account (hA : 0 ≤ A) {V : Rows U}
    (hv : ∀ i (j : Fin (supplyBits A r z+2)), Account D T R P G (V i z j.val)) :
    Account D T R P (Query.fee (Query.Wire.precision A r z) (dataWidth (sites z) (high z) (Query.Wire.low z)) G)
      (emit hA r U V z) := by
  have h := combine (M:=fun i => U i z) (U:=fun i j => V i z j.val)
    (precision_lt hA r z).le (positive (sites_pos z) (high z) (Query.Wire.low z)) hv
  unfold emit nativeOrder output Query.Wire.driver
  exact (h.relabel _).relabel _

end FourierSchur.MainSwap.Native

end
end

-- Exterior Join Native Paid
section

/-! Cost of the two orientations and the addressed signed clock.
An exchange can keep any admissible dimension predicate through the
driver. No common dimension for separate calls is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1650
noncomputable section
namespace FourierSchur.MainSwap.Native
open Model
open PulseSlot (allSizes)
open PulseSlot.Variable PulseSlot.Variable.Physical
open Query.Wire (high low sites ambient cutoff height sizeAt precision supplyBits
  budget sites_pos precision_lt nativeWorks payload_limit clock_size)
open PaddedPhysical (countPower)
open scoped Classical
variable {A a : ℝ} {r z e : ℕ} {U : Bool → ℕ → ℕ}
variable {w : ℕ → ℕ} {D : ∀ z, Circuit (w z)}
variable {P : ℕ → Prop} {T R : ℕ}

theorem driver_bounds {K n L b : ℕ} (hK : 0 < K) (hl : 240 ≤ L)
    (hb : 2*b+4 ≤ 2*L^2) (hn : n ≤ K*(2*(L^2+2))) (e : ℕ) :
    Query.fee b n (K*L^e) ≤ K*L^(e+8) ∧
    ∀ u : Bool → ℕ, (∀ i, u i ≤ K*L^e) → Query.Size b n u ≤ K*L^(e+8) := by
  let X := L^2
  let Z := K*L^e*X
  have hx : 1 ≤ X := Nat.one_le_pow _ L (by omega)
  have hz : K ≤ K*L^e := Nat.le_mul_of_pos_right _ (pow_pos (by omega) e)
  have h₀ : K*L^e ≤ Z := Nat.le_mul_of_pos_right _ hx
  have h₁ : X ≤ Z := Nat.le_mul_of_pos_left _ (hK.trans_le hz)
  have h₂ : K*X ≤ Z := Nat.mul_le_mul_right X hz
  have h₃ : Z ≤ X*Z := Nat.le_mul_of_pos_left _ hx
  have h₄ : 566*(X*Z) ≤ K*L^(e+8) := by
    have hc : 566 ≤ L^4 :=
      (by decide : 566 ≤ (240:ℕ)^4).trans (Nat.pow_le_pow_left hl _)
    refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
    unfold Z X
    rw [pow_add L e 8]
    ring
  change n ≤ K*(2*(X+2)) at hn
  have hn' : n ≤ 6*Z := by
    rw [Nat.mul_left_comm K 2,Nat.mul_add,Nat.mul_two K] at hn
    omega
  change 2*b+4 ≤ 2*X at hb
  have hw := Nat.mul_le_mul (show b+3 ≤ 2*X by omega) (show 14*n+K*L^e ≤ 85*Z by omega)
  rw [show 2*X*(85*Z) = 170*(X*Z) by ring] at hw
  constructor
  · unfold Query.fee Query.live
    omega
  intro u hu
  have hh := hu true
  have hh' := hu false
  unfold Query.Size Query.live Query.spanSize
  omega

theorem public_bounds (hA : 0 ≤ A) (hL : allSizes (budget A r) 1 ≤ height z)
    (hl : 240 ≤ height z) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a)
    (ht : 80*(a+1)+1 ≤ height z) (hd : (ambient z:ℝ) ≤ Real.exp (a*height z)) (e : ℕ) :
    Query.fee (Query.Wire.precision A r z) (dataWidth (sites z) (high z) (Query.Wire.low z))
        (sites z*height z^e) ≤ sites z*height z^(e+8) ∧
    ∀ U : Bool → ℕ → ℕ, (∀ i, U i z ≤ sites z*height z^e) →
      span A r U z ≤ sites z*height z^(e+8) := by
  have hn := payload_limit ha hl ht hd
  rw [Query.Wire.payloadRule] at hn
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_ofNat] at hn
  have hb := clock_size hL (precision_lt hA r z)
  have h := driver_bounds (sites_pos z) hl hb hn e
  exact ⟨h.1,fun U hu => h.2 (fun i => U i z) hu⟩

theorem paid (hA : 0 ≤ A) (hL : allSizes (budget A r) 1 ≤ height z)
    (hl : 240 ≤ height z) (ha : (HaarFinalParam.power countPower:ℝ) ≤ a)
    (ht : 80*(a+1)+1 ≤ height z) (hd : (ambient z:ℝ) ≤ Real.exp (a*height z))
    {V : Rows U} (hv : Works A r z V)
    (hh : ∀ i (j : Fin (supplyBits A r z+2)),
      Account D T R P (sites z*height z^e) (V i z j.val)) :
    nativeWorks (emit hA r U V z) (Query.Wire.precision A r z) (sites z) (cutoff z) (ambient z)
      (Real.exp (-(budget A r)*height z)) ∧
      Receipt D T R P (sites z*height z^(e+8)) (emit hA r U V z) :=
  ⟨emit_correct hA hL hv,
    ((emit_account hA (V:=V) hh).mono (public_bounds hA hL hl ha ht hd e).1).receipt⟩

end FourierSchur.MainSwap.Native

end
end
