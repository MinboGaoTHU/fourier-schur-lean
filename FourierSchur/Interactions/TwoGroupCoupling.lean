import FourierSchur.Interactions.TwistSites

-- Two Groups Coupling
section

/-!
# Passage from (F.2) to exact half-line transport on a rank-one block

The scalar part of the pole is allowed to be nonzero. Its factor is
retained in both endpoint frames and thus cancels, including its phase.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsCoupling
open Filter Topology Set Finset Transport TwoGroups TwoGroupsFactor TwoGroupsFrame
open TwoGroupsAsymptotic TwoGroupsPacket Connection ConnectionCommute Complex

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι]
variable {B P Q W : A} {d : ι → ℤ} {u v : ℝ} {X : ι → A} {f : ι → ℝ → ℂ}

def lifted (d : ι → ℤ) (v : ℝ) (f : ι → ℝ → ℂ) (j : ι) (x : ℝ) :=
  osc v x * gauged (d j) f j x

omit [Fintype ι] in
theorem combine (d : ι → ℤ) (v : ℝ) (f : ι → ℝ → ℂ) (j l : ι) (x : ℝ) :
    phases d x j l * lifted d v f l x = osc v x * gauged (d j) f l x := by
  rw [phases,lifted,gauged,gauged,mul_left_comm,← mul_assoc (cis _),← cis_add]
  congr 3
  ring

theorem lifted_deriv (v : ℝ) (h : Solution d u f) (j : ι) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lifted d v f j)
      ((x:ℂ)⁻¹ * (I*v*lifted d v f j x + I*u * ∑ l, phases d x j l * lifted d v f l x)) x := by
  refine ((osc_deriv v hx).mul (h.gauge (d j) j x hx)).congr_deriv ?_
  simp only [combine,← Finset.mul_sum]
  simp only [lifted,ofReal_intCast]
  ring

theorem packet_deriv (hc : Columns B P Q d u v X) (h : Solution d u f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => packet X (fun j => lifted d v f j y))
      (twist B P Q x * packet X (fun j => lifted d v f j x)) x := by
  rw [twist,smul_mul_assoc,hc.action,← Complex.coe_smul,ofReal_inv,← packet_smul]
  refine HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => ?_
  exact (lifted_deriv v h j hx).smul_const (X j)

omit [Fintype ι] in
theorem lift_limit (d : ι → ℤ) (v : ℝ) (f : ι → ℝ → ℂ) (j : ι) {L : Filter ℝ} {b : ℝ} {c : ℂ}
    (hd : Tendsto (fun x => osc (-b) x * gauged (d j) f j x) L (𝓝 c)) :
    Tendsto (fun x => lifted d v f j x - osc (b+v) x*c) L (𝓝 0) := by
  have ht := (hd.sub_const c).norm
  rw [sub_self,norm_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ht.congr' ?_
  filter_upwards with x
  have he : osc (b+v) x * osc (-b) x = osc v x := by
    rw [osc,osc,← cis_add,← add_mul,add_comm b v,add_neg_cancel_right]
    rfl
  rw [← one_mul ‖_ - c‖,← osc_norm (b+v) x,← norm_mul,mul_sub,← mul_assoc,he]
  rfl

theorem approach (X : ι → A) (g w : ι → ℝ → ℂ) {L : Filter ℝ}
    (hg : ∀ j, Tendsto (fun x => g j x - w j x) L (𝓝 0)) :
    Tendsto (fun x => packet X (fun j => g j x) - packet X (fun j => w j x)) L (𝓝 0) := by
  simpa only [packet,sub_smul,Finset.sum_sub_distrib,zero_smul,Finset.sum_const_zero]
    using! tendsto_finsetSum Finset.univ (fun j _ => (hg j).smul_const (X j))

theorem columns (hs : Split B P Q W) (hd : Adjacent d) (hc : Columns B P Q d u v X) :
    W * (∑ j, X j) = packet X (coefficient d u) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he => simp [packet]
  | inr he =>
    obtain ⟨f,hf⟩ := TwoGroupsExistence.exists_solution d u
    have hQ : star Q = -P := by
      have he := congrArg star hs.2.1
      rw [star_star,star_neg] at he
      exact neg_eq_iff_eq_neg.mp he.symm
    have hH : star (B+P+Q) = -(B+P+Q) := by simp [hs.1,hs.2.1,hQ]; abel
    have hi (x : ℝ) : Infinity.frame (B+P+Q) x * (∑ j, X j) =
        packet X (fun _ => osc (Fintype.card ι * u + v) x * 1) := by
      have h1 : (∑ j, X j) = packet X (fun _ => 1) := by simp [packet]
      rw [h1]
      exact frame_packet hH X (fun _ => Fintype.card ι * u + v) (fun _ => 1)
        (fun y => hc.initial _) x
    have ho (x : ℝ) : Infinity.frame B x * packet X (coefficient d u) =
        packet X (fun j => osc (mult d j*u+v) x * coefficient d u j) := by
      refine frame_packet hs.1 X (fun j => mult d j*u+v) (coefficient d u) (fun y => ?_) x
      apply hc.out hd
      intro j l hl
      simp [coefficient,mult,balance,hl]
    refine carries hs (V := fun x => packet X (fun j => lifted d v f j x))
      (fun x hx => packet_deriv hc hf hx) ?_ ?_
    · simp only [hi]
      exact approach X (lifted d v f) (fun _ x => osc (Fintype.card ι * u + v) x * 1)
        (fun j => lift_limit d v f j (TwoGroupsEquation.incoming hf _ j))
    · simp only [ho]
      exact approach X (lifted d v f) (fun j x => osc (mult d j*u+v) x * coefficient d u j)
        (fun j => lift_limit d v f j (amplitude hd hf j))

end FourierSchur.TwoGroupsCoupling

end
end

-- Holomorphic Gauge
section

/-! # Lemma F.4. Passing from finite endpoint corrections to real frames

For either endpoint, a logarithmic coordinate s tends to infinity.  The
uncorrected equation has at worst exponential growth in s.  Correcting the
left frame to an order exceeding that growth gives a uniform holomorphic
limit.  Unitarity on the real axis identifies this limit with the prescribed
regularization.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicGauge

open Set Filter Topology NormedSpace
open FourierSchur.Transport FourierSchur.ModeDecomposition FourierSchur.PhaseLog
open FourierSchur.HolomorphicLimit

variable {A : Type*} [CStarAlgebra A] {K C : ℝ} {B : A}

def Z (B : A) (z : ℂ) : A := (Complex.I*z) • B

def anchor (B : A) (s : ℝ) (z : ℂ) : A := exp (s • Z B z)

theorem Zdiff (B : A) : Differentiable ℂ (Z B) := by unfold Z; fun_prop

theorem Znorm (B : A) (z : ℂ) : ‖Z B z‖ = ‖z‖*‖B‖ := by
  simp [Z,norm_smul]

theorem Zbound (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) {z : ℂ} (hz : z ∈ Ω K) : ‖Z B z‖ ≤ 2*K := by
  rw [Znorm]
  exact mul_le_mul (omega_norm hK hz) hb (norm_nonneg _) (by norm_num)

theorem anchor_unit (hB : IsSelfAdjoint B) (s h : ℝ) : anchor B s h ∈ unitary A := by
  convert rotation_unitary B hB (s*h) using 1
  simp only [anchor,Z,rotation,Complex.ofReal_mul,← Complex.coe_smul,smul_smul]
  congr 2
  ring

theorem anchor_deriv (B : A) (s : ℝ) (z : ℂ) :
    HasDerivAt (fun t => anchor B t z) (anchor B s z * Z B z) s :=
  hasDerivAt_exp_smul_const _ _

theorem anchor_diff (B : A) (s : ℝ) : Differentiable ℂ (anchor B s) := by
  have he : anchor B s = (fun w : ℂ => exp (w • B)) ∘ (fun z : ℂ => (s:ℂ)*(Complex.I*z)) := by
    ext z
    simp [anchor,Z,mul_smul,Complex.coe_smul]
  rw [he]
  exact (differentiable_exp_smul_const ℂ B).comp (by fun_prop)

variable [Nontrivial A]

theorem norm_exp (X : A) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  rw [Real.exp_eq_exp_ℝ, exp_eq_tsum ℝ (𝔸:=A), exp_eq_tsum ℝ (𝔸:=ℝ)]
  apply (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂:=ℝ) X)).trans
  apply (norm_expSeries_summable' (𝕂:=ℝ) X).tsum_le_tsum _ (expSeries_summable' (𝕂:=ℝ) ‖X‖)
  intro n
  rw [norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

theorem anchor_bound (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) {s : ℝ} (hs : 0 ≤ s)
    {z : ℂ} (hz : z ∈ Ω K) : ‖anchor B s z‖ ≤ Real.exp (2*K*s) := by
  apply (norm_exp _).trans
  rw [Real.exp_le_exp,norm_smul,Real.norm_of_nonneg hs,mul_comm]
  exact mul_le_mul_of_nonneg_right (Zbound hK hb hz) hs

structure Radial (K : ℝ) (G U : ℝ → ℂ → A) : Prop where
  diff : ∀ s > 0, DifferentiableOn ℂ (U s) (Ω K)
  ode : ∀ s > 0, ∀ z ∈ Ω K, HasDerivAt (fun t => U t z) (G s z * U s z) s
  bound : ∀ s > 0, ∀ z ∈ Ω K, ‖U s z‖ ≤ Real.exp (6*K*s)
  unit : ∀ s > 0, ∀ h ∈ Icc (-1:ℝ) 0, U s h ∈ unitary A

structure Expansion (K C : ℝ) (B : A) (G R : ℝ → ℂ → A) : Prop where
  diff : ∀ s > 0, DifferentiableOn ℂ (R s) (Ω K)
  start : ∀ z ∈ Ω K, ‖R 1 z‖ ≤ Real.exp C
  decay : ∀ s > 0, ∀ z ∈ Ω K, ∃ e,
    HasDerivAt (fun t => R t z) (e - Z B z * R s z - R s z * G s z) s ∧
      ‖e‖ ≤ Real.exp (C - (8*K+1)*s)
  vanish : ∀ z ∈ Ω K, Tendsto (fun s => R s z) atTop (𝓝 1)

variable {G R U : ℝ → ℂ → A}

theorem Expansion.fast (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) (hr : Expansion K C B G R)
    (hu : Radial K G U) :
    FastLimit K (C+8*K) (fun s z => anchor B s z * R s z * U s z) := by
  constructor
  · intro s hs
    exact (((anchor_diff B s).differentiableOn).mul (hr.diff s hs)).mul (hu.diff s hs)
  · intro z hz
    have hs : (0:ℝ) < 1 := one_pos
    refine (norm_mul_le _ _).trans ((mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul (anchor_bound hK hb hs.le hz)
        (hr.start z hz) (norm_nonneg _) (Real.exp_pos _).le))
      (hu.bound 1 hs z hz) (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  intro z hz s hs
  obtain ⟨e,hd,he⟩ := hr.decay s hs z hz
  refine ⟨anchor B s z * e * U s z, ?_, ?_⟩
  · refine (((anchor_deriv B s z).mul hd).mul (hu.ode s hs z hz)).congr_deriv ?_
    simp only [Pi.mul_apply]
    noncomm_ring
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (anchor_bound hK hb hs.le hz)
      he (norm_nonneg _) (Real.exp_pos _).le))
    (hu.bound s hs z hz) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem Expansion.endpoint (hK : 2 ≤ K) (hB : IsSelfAdjoint B) (hb : ‖B‖ ≤ K)
    (hr : Expansion K C B G R) (hu : Radial K G U) :
    ∃ F : ℂ → A, Bounded K (C+8*K+1) F ∧ ∀ h ∈ Icc (-1:ℝ) 0,
      Tendsto (fun s => anchor B s h * U s h) atTop (𝓝 (F h)) := by
  obtain ⟨F,hf,ht⟩ := (hr.fast hK hb hu).exists_limit
  refine ⟨F,hf,fun h hh => ?_⟩
  have hz := omega_real (by linarith : 0 < K) hh
  have hv : Tendsto (fun s => anchor B s h * R s h * U s h - anchor B s h * U s h)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_iff_norm_sub_tendsto_zero.mp (hr.vanish h hz))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    change ‖R s h - 1‖ = _
    rw [← sub_mul, ← mul_sub_one, CStarRing.norm_mul_mem_unitary _ (hu.unit s hs h hh),
      CStarRing.norm_mem_unitary_mul _ (anchor_unit hB s h)]
  simpa using (ht h hz).sub hv

end FourierSchur.HolomorphicGauge

end
end

-- Holomorphic Series
section

/-! # Lemma F.4. Common majorant for the two finite recursions -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicSeries

open Filter Topology
open FourierSchur.HolomorphicResolvent FourierSchur.HolomorphicLimit FourierSchur.Transport

def order (K : ℝ) : ℕ := ⌈16*K⌉₊

def majorant (K : ℝ) (p : ℕ) : ℝ := Real.exp (50*K*((p:ℝ)+1))

def budget (K : ℝ) : ℝ := 1000*K^2

def weight (p : ℕ) (s : ℝ) : ℝ := Real.exp (-(p:ℝ)*s)

variable {K s : ℝ} {p : ℕ}

theorem order_lower (hK : 2 ≤ K) : (8*K+1) ≤ (order K : ℝ) :=
  le_trans (by linarith : 8*K+1 ≤ 16*K) (Nat.le_ceil _)

theorem order_upper (hK : 2 ≤ K) : (order K : ℝ) ≤ 17*K :=
  (Nat.ceil_lt_add_one (by linarith : 0 ≤ 16*K)).le.trans (by linarith)

theorem majorant_pos (K : ℝ) (p : ℕ) : 0 < majorant K p := Real.exp_pos _

theorem majorant_zero (hK : 2 ≤ K) : 4*K ≤ majorant K 0 := by
  simp only [majorant,Nat.cast_zero, zero_add, mul_one]
  linarith [Real.add_one_le_exp (50*K)]

theorem majorant_succ (K : ℝ) (p : ℕ) :
    majorant K (p+1) = Real.exp (50*K) * majorant K p := by
  rw [majorant,majorant,← Real.exp_add]
  push_cast
  congr 1
  ring

theorem majorant_final (hK : 2 ≤ K) : 2*majorant K (order K) ≤ Real.exp (budget K) := by
  have ha : (2:ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  refine (mul_le_mul_of_nonneg_right ha (majorant_pos K _).le).trans ?_
  rw [majorant,← Real.exp_add,Real.exp_le_exp,budget]
  nlinarith [mul_le_mul_of_nonneg_left (order_upper hK) (by linarith : 0 ≤ K)]

theorem weight_pos (p : ℕ) (s : ℝ) : 0 < weight p s := Real.exp_pos _

theorem weight_le (p : ℕ) (hs : 0 ≤ s) : weight p s ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs)

theorem weight_zero (s : ℝ) : weight 0 s = 1 := by simp [weight]

theorem weight_succ (p : ℕ) (s : ℝ) : weight (p+1) s = weight p s * Real.exp (-s) := by
  rw [weight,weight,← Real.exp_add]
  push_cast
  congr 1
  ring

theorem weight_deriv (p : ℕ) (s : ℝ) :
    HasDerivAt (weight p) (weight p s * (-(p:ℝ))) s := by
  unfold weight
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-(p:ℝ))).exp

theorem weight_limit (p : ℕ) : Tendsto (weight (p+1)) atTop (𝓝 0) := by
  have hm : Tendsto (fun s : ℝ => ((p+1:ℕ):ℝ)*s) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  unfold weight
  simpa only [Function.comp_def,neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hm

theorem weight_final (hK : 2 ≤ K) (hs : 0 ≤ s) :
    weight (order K) s * (2*majorant K (order K)) ≤ Real.exp (budget K - (8*K+1)*s) := by
  rw [sub_eq_add_neg,add_comm,Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (majorant_final hK) (by
    have := majorant_pos K (order K)
    positivity) (Real.exp_pos _).le
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (order_lower hK) hs)

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] {H : A} {z : ℂ}

theorem pencil_succ (p : ℕ) : (1:ℝ) ≤ ((p+1:ℕ):ℝ) := by push_cast; simp

theorem solve_le (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (p : ℕ) (hz : z ∈ Ω K) (x : A) :
    ‖solve H (p+1:ℕ) z x‖ ≤ 2*‖x‖ := by
  apply (solve_bound (by linarith : 0 < K) hH hN (pencil_succ p) hz x).trans
  exact mul_le_mul_of_nonneg_right (div_le_self (by norm_num) (pencil_succ p)) (norm_nonneg _)

end FourierSchur.HolomorphicSeries

end
end

-- Twist Sites Signal
section

/-! # Lemma F.2. Three-frequency fields from actual word-site operators -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open FourierSchur.SiteConnection FourierSchur.HilbertConnection FourierSchur.MixedConnection
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.TwistData

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  (d : S → Bool)

def left (I J : Finset α) : Finset α := I.filter fun u => u ∉ J

def right (I J : Finset α) : Finset α := I.filter fun u => u ∈ J

omit [Fintype α] in
theorem disjoint_children (I J : Finset α) : Disjoint (left I J) (right I J) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.mem_filter.mp hi).2 ((Finset.mem_filter.mp hj).2)

def children (A B : Finset S) (I J : Finset α) (h : ℝ) : Op (Space S α) :=
  pole d A B (left I J) h + pole d A B (right I J) h

structure Models (A B : Finset S) (I J : Finset α) (h : ℝ)
    (X : Signal (Op (Space S α))) : Prop where
  value : X.value = pole d A B I h
  constant : X.b = children d A B I J h
  rotated : ∀ t : ℝ, X.wave t = turn (numberOp d B J) t (pole d A B I h)

variable {A B D : Finset S}

theorem pole_skew (hab : Disjoint A B) (I : Finset α) (h : ℝ) :
    star (pole d A B I h) = -pole d A B I h :=
  residue_skew h (omega_self (block_star d A) (block_star d B) (block_commute d hab) I)

theorem models_exist (hab : Disjoint A B) (I J : Finset α) (h : ℝ) :
    ∃ X : Signal (Op (Space S α)), Models d A B I J h X := by
  obtain ⟨E,n,hE,hn⟩ := resolution_of_integer_spectrum _
    (count_self (block_star d B) J) (integer_spectrum d B J)
  have ha := adjacent_residue h (omega_adjacent (block_law d B) (block_commute d hab) I J hE hn)
  have hk := pole_skew d hab I h
  refine ⟨⟨mode E n (pole d A B I h) 0,mode E n (pole d A B I h) 1,
    mode E n (pole d A B I h) (-1),mode_zero_star hE n _ hk,mode_one_star hE n _ hk⟩,
    mode_sum hE ha,?_,?_⟩
  · change mode E n (pole d A B I h) 0 = _
    unfold pole coupling
    rw [mode_residue,omega_children (block_law d B) (block_commute d hab) I J hE hn]
    simp only [children,left,right,pole,coupling,residue,smul_add]
  · intro t
    have ht := (decomposition hE ha t).symm
    rw [hn] at ht
    exact ht

theorem combined_value {R : Type*} [CStarAlgebra R] (X Y : Signal R) :
    (combine X Y).value = X.value + Y.value := by
  simp only [Signal.value,combine]
  abel

theorem combined_wave {R : Type*} [CStarAlgebra R] (X Y : Signal R) (t : ℝ) :
    (combine X Y).wave t = X.wave t + Y.wave t := by
  simp only [Signal.wave,combine,Infinity.field,smul_add]
  abel

variable {d} {I J : Finset α} {h : ℝ} {X Y Z : Signal (Op (Space S α))}

theorem merge_right (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hx : Models d A B I J h X) (hz : Models d A D I J h Z) :
    Models d A (B ∪ D) I J h (combine X Z) := by
  constructor
  · rw [combined_value,hx.value,hz.value,pole_union_right d hbd]
  · change X.b + Z.b = _
    simp only [hx.constant,hz.constant,children,pole_union_right d hbd]
    abel
  · intro t
    rw [combined_wave,hx.rotated,hz.rotated,number_union d hbd,pole_union_right d hbd,
      turn_merge (number_commute d hbd J) (untouched d had hbd I J h) (untouched d hab hbd.symm I J h)]

theorem merge_left (hab : Disjoint A B)
    (hy : Models d B D I J h Y) (hz : Models d A D I J h Z) :
    Models d (A ∪ B) D I J h (combine Y Z) := by
  constructor
  · rw [combined_value,hy.value,hz.value,pole_union_left d hab,add_comm]
  · change Y.b + Z.b = _
    simp only [hy.constant,hz.constant,children,pole_union_left d hab]
    abel
  · intro t
    rw [combined_wave,hy.rotated,hz.rotated,pole_union_left d hab,turn_add,add_comm]

/-- Flatness relations after rotation of all three couplings by the actual site charges. -/
theorem relations (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hx : Models d A B I J h X) (hy : Models d B D I J h Y) (hz : Models d A D I J h Z) :
    Relations X Y Z := by
  have h₁ := braid d hab had hbd I h
  rw [add_comm] at h₁
  have h₂ := braid d had hab hbd.symm I h
  rw [pole_symm d hbd.symm] at h₂
  have hb := turn_braid (number_commute d hbd J) (untouched d had hbd I J h)
    (number_total d hbd I J h) (untouched d hab hbd.symm I J h) h₁ h₂
  constructor
  · intro x y
    rw [hx.rotated,hy.rotated,hz.rotated]
    exact (hb x y).1
  · intro x y
    rw [hx.rotated,hy.rotated,hz.rotated]
    exact (hb x y).2

end FourierSchur.TwistSites

end
end

-- Holomorphic Connection
section

/-!
# Lemma F.4. Real-axis connections

Only the defining real differential equations and regularized limits are
used as input to analytic continuation.  Existence follows from Lemma F.1.
Unitarity and normalization at zero follow directly from these definitions.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicConnection

open Set Filter Topology
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.HolomorphicGauge

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι] {F : ℝ → A}
variable {H D N B : A} {K h : ℝ} {V : ℝ → A}

structure PhiODE (H D : A) (h : ℝ) (V : ℝ → A) : Prop where
  center : V (1/2) = 1
  unit : ∀ t ∈ Ioo (0:ℝ) 1, V t ∈ unitary A
  equation : ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt V (phi (residue h H) (residue h D) t * V t) t

structure TwistODE (H N : A) (h : ℝ) (V : ℝ → A) : Prop where
  center : V 1 = 1
  unit : ∀ t > (0:ℝ), V t ∈ unitary A
  equation : ∀ t > (0:ℝ), HasDerivAt V
    (t⁻¹ • (rotation N t * residue h H * rotation N (-t) * V t)) t

def Phi (H D : A) (F : ℝ → A) : Prop :=
  ∀ h ∈ Ioo (-2:ℝ) 2, ∃ V, PhiODE H D h V ∧
    Tendsto (transport (stripped (residue h H) V)
      (stripped (residue h D) (fun t => V (1-t)))) (𝓝[>] 0) (𝓝 (F h))

def Twist (H N B : A) (F : ℝ → A) : Prop :=
  ∀ h ∈ Ioo (-2:ℝ) 2, ∃ V, TwistODE H N h V ∧
    Tendsto (transport (stripped (residue h H) V)
      (framed (residue h B) V)) (𝓝[>] 0) (𝓝 (F h))

theorem phi_exists [Nontrivial A] (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D) :
    ∃ F, Phi H D F := by
  have he (h : ℝ) : ∃ W : A, ∃ V, PhiODE H D h V ∧
      Tendsto (transport (stripped (residue h H) V)
        (stripped (residue h D) (fun t => V (1-t)))) (𝓝[>] 0) (𝓝 W) := by
    obtain ⟨V,hc,hu,hd,W,_,ht,_⟩ := lemma_F_1_phi h H D hH hD
    exact ⟨W,V,⟨hc,hu,hd⟩,ht⟩
  choose F hf using he
  exact ⟨F,fun h _ => hf h⟩

theorem twist_exists [Nontrivial A] {E : ι → A} {n : ι → ℤ} (hE : Resolution E)
    (hH : IsSelfAdjoint H) (ha : Adjacent E n H) :
    ∃ F, Twist H (number E n) (mode E n H 0) F := by
  have he (h : ℝ) : ∃ W : A, ∃ V, TwistODE H (number E n) h V ∧
      Tendsto (transport (stripped (residue h H) V)
        (framed (residue h (mode E n H 0)) V)) (𝓝[>] 0) (𝓝 W) := by
    obtain ⟨V,hc,hu,hd,W,_,ht,_⟩ := lemma_F_1_twist h hE hH ha
    rw [SiteConnection.mode_residue] at ht
    exact ⟨W,V,⟨hc,hu,hd⟩,ht⟩
  choose F hf using he
  exact ⟨F,fun h _ => hf h⟩

theorem PhiODE.reflected (hv : PhiODE H D h V) : PhiODE D H h (fun t => V (1-t)) := by
  refine ⟨?_,fun t ht => hv.unit _ ⟨by linarith [ht.2],by linarith [ht.1]⟩,
    reflected_phi _ _ _ hv.equation⟩
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,hv.center]

theorem Phi.unit (hf : Phi H D F) (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
    (hh : h ∈ Ioo (-2:ℝ) 2) : F h ∈ unitary A := by
  obtain ⟨V,hv,ht⟩ := hf h hh
  apply isClosed_unitary.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t hmem
  exact (unitary A).mul_mem
    (stripped_unitary _ _ (residue_skew h hD) (hv.reflected.unit t hmem))
    (Unitary.star_mem (stripped_unitary _ _ (residue_skew h hH) (hv.unit t hmem)))

theorem Twist.unit (hf : Twist H N B F) (hH : IsSelfAdjoint H) (hB : IsSelfAdjoint B)
    (hh : h ∈ Ioo (-2:ℝ) 2) : F h ∈ unitary A := by
  obtain ⟨V,hv,ht⟩ := hf h hh
  apply isClosed_unitary.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t hmem
  exact (unitary A).mul_mem
    ((unitary A).mul_mem (frame_unitary _ (residue_skew h hB) t) (hv.unit _ (inv_pos.mpr hmem)))
    (Unitary.star_mem (stripped_unitary _ _ (residue_skew h hH) (hv.unit t hmem)))

theorem Phi.zero (hf : Phi H D F) : F 0 = 1 := by
  obtain ⟨V,hv,ht⟩ := hf 0 (by norm_num)
  have hd (t : ℝ) (hm : t ∈ Ioo (0:ℝ) 1) : HasDerivAt V 0 t := by
    simpa [phi,residue] using hv.equation t hm
  have he (t : ℝ) (hm : t ∈ Ioo (0:ℝ) 1) : V t = 1 := by
    rw [← hv.center]
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (f:=V) isPreconnected_Ioo
      (fun t hm => (hd t hm).differentiableAt.differentiableWithinAt)
      (fun t hm => (hd t hm).deriv) hm (by constructor <;> norm_num)
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t hm
  have hl : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hm.2],by linarith [hm.1]⟩
  simp [transport,stripped,residue,he t hm,he _ hl]

theorem Twist.zero (hf : Twist H N B F) : F 0 = 1 := by
  obtain ⟨V,hv,ht⟩ := hf 0 (by norm_num)
  have hd (t : ℝ) (hm : 0 < t) : HasDerivAt V 0 t := by
    simpa [residue] using hv.equation t hm
  have he (t : ℝ) (hm : 0 < t) : V t = 1 := by
    rw [← hv.center]
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (f:=V) (s:=Ioi (0:ℝ)) isPreconnected_Ioi
      (fun t hm => (hd t hm).differentiableAt.differentiableWithinAt)
      (fun t hm => (hd t hm).deriv) hm (by norm_num : (1:ℝ) ∈ Ioi (0:ℝ))
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hm
  simp [transport,stripped,residue,framed,frame,he t hm,he _ (inv_pos.mpr hm)]

theorem phi_of_commute (hf : ∀ h ∈ Ioo (-2:ℝ) 2,
    ConnectionCommute.Phi (residue h H) (residue h D) (F h)) : Phi H D F := by
  intro h hh
  obtain ⟨hH,hD,_,V,hc,hd,ht⟩ := hf h hh
  have hsk (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) :
      star (phi (residue h H) (residue h D) t) = -phi (residue h H) (residue h D) t := by
    simp [phi,star_smul,hH,hD,add_comm]
  have hu := propagator_unitary isOpen_Ioo isPreconnected_Ioo hsk hd
    (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1) hc
  exact ⟨V,⟨hc,hu,hd⟩,ht⟩

theorem twist_of_commute {E : ι → A} {n : ι → ℤ} (hE : Resolution E) (ha : Adjacent E n H)
    (hf : ∀ h ∈ Ioo (-2:ℝ) 2, ConnectionCommute.Split (mode E n (residue h H) 0)
      (mode E n (residue h H) 1) (mode E n (residue h H) (-1)) (F h)) :
    Twist H (number E n) (mode E n H 0) F := by
  intro h hh
  obtain ⟨hB,hP,_,V,hc,hd,ht⟩ := hf h hh
  have hadj := adjacent_residue h ha
  have hsk (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) := twist_skew _ _ _ hB hP t
  have hu := propagator_unitary isOpen_Ioi isPreconnected_Ioi hsk hd
    (by norm_num : (1:ℝ) ∈ Ioi 0) hc
  rw [mode_sum hE hadj,SiteConnection.mode_residue] at ht
  refine ⟨V,⟨hc,hu,?_⟩,ht⟩
  intro t hmem
  rw [decomposition hE hadj]
  simpa only [twist,smul_mul_assoc] using hd t hmem

end FourierSchur.HolomorphicConnection

end
end

-- Holomorphic Spin
section

/-! # Lemma F.4. Time-dependent conjugations at infinity -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicSpin

open Set Filter Topology NormedSpace
open FourierSchur.ModeDecomposition FourierSchur.HolomorphicResolvent

variable {A : Type*} [CStarAlgebra A] {N X : A}

def spin (N : A) (s : ℝ) (X : A) : A :=
  rotation N (Real.exp s) * X * rotation N (-Real.exp s)

theorem cancel (N : A) (x : ℝ) : rotation N (-x) * rotation N x = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [rotation,rotation,Complex.ofReal_neg,neg_mul,neg_smul,
    ← exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,exp_zero]

theorem fixed (hX : N * X = X * N) (s : ℝ) : spin N s X = X := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have he : SemiconjBy X N N := hX.symm
  have hd := (he.smul_right (-((Real.exp s : ℂ) * Complex.I))).exp_neg_mul_mul_exp_eq_self
  simpa only [spin,rotation,Complex.ofReal_neg,neg_mul,neg_smul,neg_neg] using hd

theorem mul (N : A) (s : ℝ) (X Y : A) : spin N s (X*Y) = spin N s X * spin N s Y := by
  simp only [spin,mul_assoc,← mul_assoc (rotation N (-Real.exp s)) (rotation N (Real.exp s)),cancel,
    one_mul]

theorem sub (N : A) (s : ℝ) (X Y : A) : spin N s (X-Y) = spin N s X - spin N s Y := by
  simp [spin,mul_sub,sub_mul]

theorem add (N : A) (s : ℝ) (X Y : A) : spin N s (X+Y) = spin N s X + spin N s Y := by
  simp [spin,mul_add,add_mul]

theorem smul (N : A) (s c : ℝ) (X : A) : spin N s (c • X) = c • spin N s X := by
  simp [spin]

theorem norm (hN : IsSelfAdjoint N) (s : ℝ) (X : A) : ‖spin N s X‖ = ‖X‖ := by
  rw [spin,CStarRing.norm_mul_mem_unitary _ (rotation_unitary N hN _),
    CStarRing.norm_mem_unitary_mul _ (rotation_unitary N hN _)]

theorem diff {F : ℂ → A} {S : Set ℂ} (hF : DifferentiableOn ℂ F S) (N : A) (s : ℝ) :
    DifferentiableOn ℂ (fun z => spin N s (F z)) S :=
  (hF.const_mul (rotation N (Real.exp s))).mul_const (rotation N (-Real.exp s))

theorem rotation_deriv' (N : A) (x : ℝ) :
    HasDerivAt (rotation N) ((Complex.I • N) * rotation N x) x := by
  have he : rotation N = fun y : ℝ => exp (y • (Complex.I • N)) := by
    funext y
    rw [rotation,mul_smul,Complex.coe_smul]
  rw [he]
  exact hasDerivAt_exp_smul_const' _ _

theorem derivative (N X : A) (s : ℝ) :
    HasDerivAt (fun t => spin N t X) (Real.exp s • spin N s (Complex.I • ad N X)) s := by
  have h₁ := (rotation_deriv N _).scomp s (Real.hasDerivAt_exp s)
  have h₂ := (rotation_deriv' N _).scomp s (Real.hasDerivAt_exp s).fun_neg
  refine ((h₁.mul_const X).mul h₂).congr_deriv ?_
  simp only [spin,ad_apply,Function.comp_apply,neg_smul,smul_mul_assoc,
    mul_smul_comm,mul_neg,mul_assoc,mul_add,add_mul,neg_mul,smul_add,smul_neg,sub_eq_add_neg]

end FourierSchur.HolomorphicSpin

end
end

-- Twist Sites
section

/-! # Lemma F.2 on mixed words
The alphabet is cut at an arbitrary subset J. The site sets need only be
pairwise disjoint. The half-line transport here is defined with the original
rotations and endpoint frames of Definition 6.2.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open Filter Topology FourierSchur.Connection FourierSchur.Transport
open FourierSchur.ConnectionCommute FourierSchur.TwistData
open FourierSchur.HilbertConnection FourierSchur.MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

def C (d : S → Bool) (A B : Finset S) (I J : Finset α) (h : ℝ) (W : Op (Space S α)) : Prop :=
  W ∈ unitary (Op (Space S α)) ∧
  ∃ U : ℝ → Op (Space S α), U 1 = 1 ∧
    (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (turn (numberOp d B J) t (pole d A B I h) * U t)) t) ∧
    Tendsto (transport (stripped (pole d A B I h) U) (Infinity.framed (children d A B I J h) U))
      (𝓝[>] 0) (𝓝 W)

def reassociate (d : S → Bool) (A B D : Finset S) (I : Finset α) (h : ℝ)
    (W : Op (Space S α)) : Prop :=
  Phi (pole d A B I h) (pole d B D I h) W

variable {d : S → Bool} {A B D : Finset S} {I J : Finset α} {h : ℝ}
  {X : Signal (Op (Space S α))} {F G H U V W T : Op (Space S α)}

theorem Models.limit_iff (hx : Models d A B I J h X) :
    X.limit W ↔ C d A B I J h W := by
  have hv : X.b + X.p + X.q = pole d A B I h := hx.value
  have hw (t : ℝ) : Infinity.field X.b X.p X.q t =
      turn (numberOp d B J) t (pole d A B I h) := hx.rotated t
  simp only [Signal.limit,Split,hv,twist,hw,smul_mul_assoc,X.hb,X.hp,true_and,C]
  rw [hx.constant]

theorem exists_C [Nonempty α] (d : S → Bool) (hab : Disjoint A B) (I J : Finset α) (h : ℝ) :
    ∃ W, C d A B I J h W := by
  obtain ⟨X,hx⟩ := models_exist d hab I J h
  obtain ⟨W,hw⟩ := exists_split X.hb X.hp
  exact ⟨W,hx.limit_iff.mp hw⟩

theorem exists_reassociate [Nonempty α] (d : S → Bool) (hab : Disjoint A B) (hbd : Disjoint B D)
    (I : Finset α) (h : ℝ) : ∃ W, reassociate d A B D I h W :=
  exists_phi (pole_skew d hab I h) (pole_skew d hbd I h)

/-- The two child associators multiply on the same mixed word space. -/
theorem child_product
    (hg : reassociate d A B D (left I J) h G) (hh : reassociate d A B D (right I J) h H) :
    Phi (children d A B I J h) (children d B D I J h) (G * H) := by
  have hj := disjoint_children I J
  exact phi_product (pole_disjoint d hj A B A B h h) (pole_disjoint d hj A B B D h h)
    (pole_disjoint d hj B D A B h h) (pole_disjoint d hj B D B D h h) hg hh

/-- The mixed-site twist identity from the abstract three-frequency identity. -/
theorem lemma_F_2
    (hBinary : Binary (Op (Space S α)))
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hf : reassociate d A B D I h F)
    (hg : reassociate d A B D (left I J) h G) (hh : reassociate d A B D (right I J) h H)
    (hu : C d A B I J h U) (hv : C d B D I J h V)
    (hw : C d A (B ∪ D) I J h W) (ht : C d (A ∪ B) D I J h T) :
    V * W * F = (G * H) * U * T := by
  obtain ⟨X,hx⟩ := models_exist d hab I J h
  obtain ⟨Y,hy⟩ := models_exist d hbd I J h
  obtain ⟨Z,hz⟩ := models_exist d had I J h
  apply hBinary X Y Z _ _ _ _ _ _ (relations hab had hbd hx hy hz)
  · rw [hx.value,hy.value]
    exact hf
  · rw [hx.constant,hy.constant]
    exact child_product hg hh
  · exact hx.limit_iff.mpr hu
  · exact hy.limit_iff.mpr hv
  · exact (merge_right hab had hbd hx hz).limit_iff.mpr hw
  · exact (merge_left hab hy hz).limit_iff.mpr ht

/-- Existence of all seven regularized transports with the claimed identity.
No connection matrices or propagators are supplied. -/
theorem lemma_F_2_exists [Nonempty α] (hBinary : Binary (Op (Space S α)))
    (d : S → Bool) (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (I J : Finset α) (h : ℝ) :
    ∃ F G H U V W T : Op (Space S α),
      reassociate d A B D I h F ∧
      reassociate d A B D (left I J) h G ∧ reassociate d A B D (right I J) h H ∧
      C d A B I J h U ∧ C d B D I J h V ∧
      C d A (B ∪ D) I J h W ∧ C d (A ∪ B) D I J h T ∧
      V * W * F = (G * H) * U * T := by
  obtain ⟨F,hf⟩ := exists_reassociate d hab hbd I h
  obtain ⟨G,hg⟩ := exists_reassociate d hab hbd (left I J) h
  obtain ⟨H,hh⟩ := exists_reassociate d hab hbd (right I J) h
  obtain ⟨U,hu⟩ := exists_C d hab I J h
  obtain ⟨V,hv⟩ := exists_C d hbd I J h
  obtain ⟨W,hw⟩ := exists_C d (Finset.disjoint_union_right.mpr ⟨hab,had⟩) I J h
  obtain ⟨T,ht⟩ := exists_C d (Finset.disjoint_union_left.mpr ⟨had,hbd⟩) I J h
  exact ⟨F,G,H,U,V,W,T,hf,hg,hh,hu,hv,hw,ht,lemma_F_2 hBinary hab had hbd hf hg hh hu hv hw ht⟩

end FourierSchur.TwistSites

end
end

-- Holomorphic Endpoint
section

/-!
# Lemma F.4. Changing variables in the prescribed real limits

At a pair of regular poles the center 1/2 contributes a constant
normalization.  At the incoming pole on the half-line the gauge used in
the radial equation tends to one.  The outgoing gauge gives exactly the
reciprocal frame in the definition.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicEndpoint

open Set Filter Topology NormedSpace
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.HolomorphicGauge FourierSchur.HolomorphicLimit
open FourierSchur.HolomorphicSeries FourierSchur.HolomorphicConnection

variable {A : Type*} [CStarAlgebra A] {K h : ℝ} {B H D N : A}
variable {U : ℝ → ℂ → A} {V : ℝ → A} {W : A}

theorem residue_Z (h : ℝ) (H : A) : residue h H = Z (-H) h := by
  rw [residue,Z,mul_smul,Complex.coe_smul,smul_neg,smul_neg,neg_smul]

theorem phi_normalize (H : A) (V : ℝ → A) (h s : ℝ) :
    stripped (residue h H) V (Real.exp (-s)/2) =
    anchor (-H) (Real.log 2) h * (anchor (-H) s h * V (Real.exp (-s)/2)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [stripped,residue_Z,Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp,
    show -(-s-Real.log 2) = Real.log 2 + s by ring,add_smul,
    exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _),mul_assoc]
  rfl

theorem small_time : Tendsto (fun s => Real.exp (-s)) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨Real.tendsto_exp_neg_atTop_nhds_zero,Eventually.of_forall fun _ => Real.exp_pos _⟩

theorem half_time : Tendsto (fun s => Real.exp (-s)/2) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2,
    Eventually.of_forall fun _ => div_pos (Real.exp_pos _) (by norm_num)⟩

theorem phi_limit (ha : Tendsto (fun s => anchor (-H) s h * U s h) atTop (𝓝 W))
    (he : ∀ s > 0, U s h = V (Real.exp (-s)/2)) :
    Tendsto (fun s => stripped (residue h H) V (Real.exp (-s)/2)) atTop
      (𝓝 (anchor (-H) (Real.log 2) h * W)) := by
  refine ((tendsto_const_nhds (x:=anchor (-H) (Real.log 2) h)).mul ha).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [he s hs,phi_normalize]

theorem twist_incoming (hH : IsSelfAdjoint H) (hv : TwistODE H N h V)
    (ha : Tendsto (fun s => anchor (-H) s h * U s h) atTop (𝓝 W))
    (he : ∀ s > 0, U s h = rotation N (-Real.exp (-s)) * V (Real.exp (-s))) :
    Tendsto (fun s => stripped (residue h H) V (Real.exp (-s))) atTop (𝓝 W) := by
  have hr : Tendsto (fun s => rotation N (-Real.exp (-s))) atTop (𝓝 1) := by
    have hc := (HolomorphicBoundary.rotation_continuous N).tendsto 0
    have hn := Real.tendsto_exp_neg_atTop_nhds_zero.neg
    rw [neg_zero] at hn
    simpa only [Function.comp_def,show rotation N 0 = 1 by simp [rotation]] using hc.comp hn
  have hd : Tendsto (fun s => anchor (-H) s h * U s h -
      stripped (residue h H) V (Real.exp (-s))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hr).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [stripped,Real.log_exp,neg_neg,residue_Z,he s hs]
    change ‖rotation N (-Real.exp (-s)) - 1‖ =
      ‖anchor (-H) s h * _ - anchor (-H) s h * V (Real.exp (-s))‖
    rw [← mul_sub,← sub_one_mul,CStarRing.norm_mem_unitary_mul _ (anchor_unit hH.neg s h),
      CStarRing.norm_mul_mem_unitary _ (hv.unit _ (Real.exp_pos _))]
  simpa using ha.sub hd

theorem twist_outgoing (ha : Tendsto (fun s => anchor B s h * U s h) atTop (𝓝 W))
    (he : ∀ s > 0, U s h = V (Real.exp s)) :
    Tendsto (fun s => framed (residue h B) V (Real.exp (-s))) atTop (𝓝 W) := by
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [he s hs,framed,frame,Real.log_exp,Real.exp_neg,inv_inv,residue_Z,
    show Z (-B) h = -Z B h by rw [Z,Z,smul_neg],smul_neg,neg_smul,neg_neg]
  rfl

theorem normalize_bound [Nontrivial A] (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) :
    Bounded K (2*K) (anchor B (Real.log 2)) := by
  refine ⟨(anchor_diff _ _).differentiableOn,fun z hz => ?_⟩
  refine (anchor_bound hK hb (Real.log_nonneg (by norm_num)) hz).trans
    (Real.exp_le_exp.mpr ?_)
  apply mul_le_of_le_one_right (by linarith)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end FourierSchur.HolomorphicEndpoint

end
end

-- Two Groups Turn
section

/-!
# Compression of Definition 6.2 to (F.2)

Only the unrotated pole and the actual signed letter count need be
checked on the selected vectors. They may be embedded in an arbitrary
larger word.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsTurn
open Finset Transport TwoGroups TwoGroupsFactor TwoGroupsFrame TwoGroupsAsymptotic
open TwoGroupsPacket Connection ConnectionCommute Complex ModeDecomposition
open TwistSites HilbertConnection MixedConnection InnerProductSpace

variable {R : Type*} [CStarAlgebra R] {ι : Type*} [Fintype ι]
variable {B P Q W H N : R} {d : ι → ℤ} {u v : ℝ} {X : ι → R}

theorem rotation_eigen (hn : IsSelfAdjoint N) {Y : R} {a : ℤ}
    (he : N * Y = -(a:ℂ) • Y) (x : ℝ) :
    rotation N x * Y = cis (-(a:ℝ)*x) • Y := by
  have hs : star (I • N) = -(I • N) := by
    rw [star_smul,hn,star_def,conj_I,neg_smul]
  have hy : (I • N) * Y = (I * (Complex.ofReal (-(a:ℝ)))) • Y := by
    rw [smul_mul_assoc,he,smul_smul,ofReal_neg,ofReal_intCast]
  rw [rotation,← smul_smul,Complex.coe_smul]
  exact eigen hs hy x

theorem turn_column (hn : IsSelfAdjoint N)
    (he : ∀ j, N * X j = -(d j:ℂ) • X j)
    (hh : ∀ l, H * X l = (I*v) • X l + (I*u) • (∑ j, X j))
    (x : ℝ) (l : ι) :
    turn N x H * X l = (I*v) • X l + (I*u) • packet X (fun j => phases d x j l) := by
  rw [turn,mul_assoc,rotation_eigen hn (he l),mul_smul_comm,mul_assoc,hh,mul_add,
    mul_smul_comm,mul_smul_comm,Finset.mul_sum,smul_add,smul_comm _ (I*v),smul_comm _ (I*u)]
  have heq (j : ι) : cis (-(d l:ℝ) * -x) • (rotation N x * X j) = phases d x j l • X j := by
    rw [rotation_eigen hn (he j),smul_smul,← cis_add,phases]
    congr 2
    ring
  simp only [Finset.smul_sum,heq,packet]
  simp [phases,cis]

theorem rank_one (hs : Split B P Q W) (hd : Adjacent d) (hn : IsSelfAdjoint N)
    (hw : ∀ x, Infinity.field B P Q x = turn N x H)
    (he : ∀ j, N * X j = -(d j:ℂ) • X j)
    (hh : ∀ l, H * X l = (I*v) • X l + (I*u) • (∑ j, X j)) :
    W * (∑ j, X j) = packet X (coefficient d u) := by
  refine TwoGroupsCoupling.columns (v:=v) hs hd ?_
  intro x l
  rw [hw]
  exact turn_column hn he hh x l

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem rank_one_vec {B P Q W H N : Op V} {X : ι → V}
    (hs : Split B P Q W) (hd : Adjacent d) (hn : IsSelfAdjoint N)
    (hw : ∀ x, Infinity.field B P Q x = turn N x H)
    (he : ∀ j, N (X j) = -(d j:ℂ) • X j)
    (hh : ∀ l, H (X l) = (I*v) • X l + (I*u) • (∑ j, X j)) :
    W (∑ j, X j) = ∑ j, coefficient d u j • X j := by
  rcases subsingleton_or_nontrivial V with h|h
  · exact Subsingleton.elim _ _
  obtain ⟨y,hy⟩ := exists_ne (0 : V)
  let Y : ι → Op V := fun j => rankOne ℂ (X j) y
  have hy1 (j : ι) : N * Y j = -(d j:ℂ) • Y j := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [Y,mul_apply_eq_comp,rankOne_apply,map_smul,he,
      _root_.smul_apply]
    exact smul_comm _ _ _
  have hy2 (l : ι) : H * Y l = (I*v) • Y l + (I*u) • (∑ j, Y j) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [Y,mul_apply_eq_comp,rankOne_apply,map_smul,hh,
      _root_.smul_apply,_root_.add_apply,_root_.sum_apply,
      smul_add,← Finset.smul_sum]
    congr 1 <;> exact smul_comm _ _ _
  have e := congrArg (fun T : Op V => T y) (rank_one hs hd hn hw hy1 hy2)
  have hy' : inner ℂ y y ≠ 0 := mt inner_self_eq_zero.mp hy
  apply smul_right_injective V hy'
  simpa only [Y,mul_apply_eq_comp,packet,_root_.sum_apply,rankOne_apply,
    _root_.smul_apply,map_sum,map_smul,Finset.smul_sum,
    smul_comm (inner ℂ y y)] using! e

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {A D : Finset S} {K J : Finset α} {h : ℝ}

theorem split {W : Op (Space S α)} {X : ι → Space S α}
    (had : Disjoint A D) (hc : C o A D K J h W) (hd : Adjacent d)
    (he : ∀ j, numberOp o D J (X j) = -(d j:ℂ) • X j)
    (hh : ∀ l, pole o A D K h (X l) = (I*v) • X l + (I*u) • (∑ j, X j)) :
    W (∑ j, X j) = ∑ j, coefficient d u j • X j := by
  obtain ⟨Z,hz⟩ := models_exist o had K J h
  exact rank_one_vec (B:=Z.b) (P:=Z.p) (Q:=Z.q) (hz.limit_iff.mpr hc) hd
    (count_self (block_star o D) J) hz.rotated he hh

end FourierSchur.TwoGroupsTurn

end
end
