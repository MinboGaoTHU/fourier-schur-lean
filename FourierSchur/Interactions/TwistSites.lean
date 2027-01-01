import FourierSchur.Interactions.TwoGroupLaplacian
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import FourierSchur.Interactions.CollectiveOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Operator.Banach

-- Twist Sites Rotation
section

/-! # Lemma F.2. Simultaneous conjugation of the three braid relations -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open NormedSpace FourierSchur.ModeDecomposition

variable {R : Type*} [CStarAlgebra R]

def turn (N : R) (x : ℝ) (X : R) : R := rotation N x * X * rotation N (-x)

theorem rot_cancel (N : R) (x : ℝ) : rotation N (-x) * rotation N x = 1 := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  rw [rotation,rotation,Complex.ofReal_neg,neg_mul,neg_smul,
    ← exp_add_of_commute (Commute.refl _).neg_left,neg_add_cancel,exp_zero]

theorem rot_add (N : R) (x y : ℝ) : rotation N (x + y) = rotation N x * rotation N y := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  rw [rotation,rotation,rotation,Complex.ofReal_add,add_mul,add_smul,
    exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]

theorem rot_sum {N M : R} (h : Commute N M) (x : ℝ) :
    rotation (N + M) x = rotation N x * rotation M x := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  rw [rotation,rotation,rotation,smul_add,exp_add_of_commute ((h.smul_left _).smul_right _)]

theorem turn_add (N : R) (x : ℝ) (X Y : R) :
    turn N x (X + Y) = turn N x X + turn N x Y := by
  simp only [turn,mul_add,add_mul]

theorem turn_mul (N : R) (x : ℝ) (X Y : R) :
    turn N x (X * Y) = turn N x X * turn N x Y := by
  simp only [turn,mul_assoc,← mul_assoc (rotation N (-x)) (rotation N x),rot_cancel,one_mul]

theorem turn_comp (N : R) (x y : ℝ) (X : R) :
    turn N x (turn N y X) = turn N (x + y) X := by
  simp only [turn,neg_add_rev,rot_add,mul_assoc]

theorem turn_commute {X Y : R} (h : Commute X Y) (N : R) (x : ℝ) :
    Commute (turn N x X) (turn N x Y) := by
  change turn N x X * turn N x Y = turn N x Y * turn N x X
  rw [← turn_mul,← turn_mul,h.eq]

theorem turn_fixed {N X : R} (h : Commute N X) (x : ℝ) : turn N x X = X := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  have he : Commute (rotation N x) X := (h.smul_left (x * Complex.I : ℂ)).exp_left
  have hc : rotation N x * rotation N (-x) = 1 := by
    simpa only [neg_neg] using rot_cancel N (-x)
  rw [turn,he.eq,mul_assoc,hc,mul_one]

theorem turn_sum {N M : R} (h : Commute N M) (x : ℝ) (X : R) :
    turn (N + M) x X = turn N x (turn M x X) := by
  rw [turn,rot_sum h,add_comm N M,rot_sum h.symm]
  simp only [turn,mul_assoc]

theorem turn_other {N M X : R} (h : Commute N M) (hx : Commute M X) (x y : ℝ) :
    turn M x (turn N y X) = turn N y X := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  have hc (s : ℝ) : Commute M (rotation N s) := (h.symm.smul_right (s * Complex.I : ℂ)).exp_right
  exact turn_fixed (((hc y).mul_right hx).mul_right (hc (-y))) x

theorem turn_difference {N M Y : R} (h : Commute N M) (hy : Commute (N + M) Y) (x y : ℝ) :
    turn M x (turn N y Y) = turn M (x-y) Y := by
  have e : turn M y (turn N y Y) = Y := by
    rw [← turn_sum h.symm,add_comm M N,turn_fixed hy]
  calc
    _ = turn M (x-y) (turn M y (turn N y Y)) := by rw [turn_comp,sub_add_cancel]
    _ = _ := by rw [e]

theorem turn_merge {N M X Z : R} (h : Commute N M)
    (hx : Commute M X) (hz : Commute N Z) (t : ℝ) :
    turn (N + M) t (X + Z) = turn N t X + turn M t Z := by
  rw [turn_add,turn_sum h t X,turn_fixed hx,add_comm N M,turn_sum h.symm,turn_fixed hz]

/-- Independent absolute angles at B and C produce the relative angle on BC. -/
theorem turn_braid {N M X Y Z : R} (h : Commute N M)
    (hx : Commute M X) (hy : Commute (N+M) Y) (hz : Commute N Z)
    (hab : Commute X (Y+Z)) (hac : Commute Z (X+Y)) (x y : ℝ) :
    Commute (turn N y X) (turn M (x-y) Y + turn M x Z) ∧
      Commute (turn M x Z) (turn N y X + turn M (x-y) Y) := by
  have h₁ := turn_commute (turn_commute hab N y) M x
  have h₂ := turn_commute (turn_commute hac N y) M x
  simp only [turn_add,turn_other h hx,turn_fixed hz,turn_difference h hy] at h₁ h₂
  exact ⟨h₁,h₂⟩

end FourierSchur.TwistSites

end
end

-- Two Groups Factor
section

/-!
# The integrating factor on a horizontal Laplace ray

Factoring out s^(ipu) at infinity gives a factor tending to one.
On a ray through the j-th frequency, factoring out s^(imⱼu)
at zero gives the exponential of a signed argument sum.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsFactor
open Filter Topology Complex TwoGroups TwoGroupsIntegral

variable {ι : Type*} [Fintype ι]

def factor (d : ι → ℤ) (a u s : ℝ) :=
  Complex.exp (I * u * ∑ l, Complex.log (pole d a l s))

def Adjacent (d : ι → ℤ) := ∀ j l, d j - d l = 0 ∨ d j - d l = 1 ∨ d j - d l = -1

def balance (d : ι → ℤ) (j : ι) : ℝ := ∑ l, ((d j - d l : ℤ):ℝ)

omit [Fintype ι] in
theorem slit (d : ι → ℤ) (a : ℝ) (l : ι) {s : ℝ} (hs : 0 < s) :
    pole d a l s ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl ((pole_re d a l s).symm ▸ hs))

theorem factor_deriv (d : ι → ℤ) (a u : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (factor d a u) (factor d a u s *
      (I*u * ∑ l, 1 / pole d a l s)) s := by
  exact ((HasDerivAt.fun_sum (u:=Finset.univ)
    (fun l _ => (pole_deriv d a l s).clog_real (slit d a l hs))).const_mul (I*u)).cexp

omit [Fintype ι] in
theorem log_infty (d : ι → ℤ) (a : ℝ) (l : ι) :
    Tendsto (fun s : ℝ => Complex.log (pole d a l s) - (Real.log s:ℂ)) atTop (𝓝 0) := by
  let c := I * (a - (d l:ℂ))
  have he : Tendsto (fun s : ℝ => 1 + (s:ℂ)⁻¹ * c) atTop (𝓝 (1:ℂ)) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜:=ℝ))).mul_const c).const_add (1:ℂ)
  have ht := (differentiableAt_log one_mem_slitPlane).continuousAt.tendsto.comp he
  rw [Complex.log_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have hn := ofReal_ne_zero.mpr hs.ne'
  have hp := slitPlane_ne_zero (slit d a l hs)
  have hw : (s:ℂ) * (1 + (s:ℂ)⁻¹ * c) = pole d a l s := by
    rw [mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    rfl
  have hh : 1 + (s:ℂ)⁻¹ * c ≠ 0 := by
    intro h
    rw [h,mul_zero] at hw
    exact hp hw.symm
  simp only [Function.comp_apply,← hw,Complex.log_ofReal_mul hs hh,add_sub_cancel_left]

theorem factor_infty (d : ι → ℤ) (a u : ℝ) :
    Tendsto (fun s => factor d a u s * osc (-(Fintype.card ι * u)) s) atTop (𝓝 1) := by
  have ht := tendsto_finsetSum Finset.univ fun l _ => log_infty d a l
  have he := (((ht.const_mul (I*u))).cexp)
  simp only [Finset.sum_const_zero,mul_zero,Complex.exp_zero] at he
  refine he.congr' (.of_forall fun s => ?_)
  dsimp only
  rw [factor,osc,Transport.cis,← Complex.exp_add]
  congr 1
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast]
  ring

omit [Fintype ι] in
theorem log_zero {d : ι → ℤ} (hd : Adjacent d) (j l : ι) :
    Tendsto (fun s : ℝ => Complex.log (pole d (d j) l s) -
      if d l = d j then (Real.log s:ℂ) else 0) (𝓝[>] 0)
      (𝓝 ((Real.pi / 2 : ℂ) * I * (↑(d j - d l):ℂ))) := by
  by_cases he : d l = d j
  · simp only [he,sub_self,Int.cast_zero,mul_zero,if_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [he,pole,Complex.ofReal_log hs.out.le]
  have hn : d j - d l ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have h0 : pole d (d j) l 0 = I * ((d j - d l:ℤ):ℂ) := by simp [pole]
  have hz : pole d (d j) l 0 ∈ slitPlane := by
    rw [h0]
    rcases (hd j l).resolve_left hn with h|h <;>
      simp [h,mem_slitPlane_iff]
  have ht := (differentiableAt_log hz).continuousAt.tendsto.comp
    (pole_deriv d (d j) l 0).continuousAt.tendsto
  have hlim : Complex.log (pole d (d j) l 0) =
      (Real.pi / 2 : ℂ) * I * ((d j - d l:ℤ):ℂ) := by
    rw [h0]
    rcases (hd j l).resolve_left hn with h|h <;> simp [h,Complex.log_I,Complex.log_neg_I]
  rw [hlim] at ht
  simpa [he,Function.comp_def] using ht.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

theorem factor_zero {d : ι → ℤ} (hd : Adjacent d) (u : ℝ) (j : ι) :
    Tendsto (fun s => factor d (d j) u s * osc (-(mult d j * u)) s) (𝓝[>] 0)
      (𝓝 (Complex.exp (-(Real.pi:ℂ)*u/2 * balance d j))) := by
  have ht := tendsto_finsetSum Finset.univ fun l _ => log_zero hd j l
  have he := (ht.const_mul (I*u)).cexp
  have hlim : (I * u) * (∑ l, (Real.pi / 2 : ℂ) * I * ((d j - d l:ℤ):ℂ)) =
      -(Real.pi:ℂ)*u/2 * balance d j := by
    rw [← Finset.mul_sum,balance,Complex.ofReal_sum]
    simp only [Complex.ofReal_intCast]
    linear_combination ((Real.pi:ℂ)/2*u*∑ l, ((d j - d l:ℤ):ℂ)) * I_sq
  rw [hlim] at he
  refine he.congr' (.of_forall fun s => ?_)
  dsimp only
  rw [factor,osc,Transport.cis,← Complex.exp_add]
  congr 1
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  simp only [mult,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast]
  ring

end FourierSchur.TwoGroupsFactor

end
end

-- Connection Commute
section

/-!
# Commuting regularized transport (Lemmas 6.3 and F.6)

The coefficients of the differential equation control the commutant
of the fundamental solution. The same statement survives removal of
the endpoint frames and passage to the limit in operator norm.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ConnectionCommute
open Set Filter Connection Transport
open scoped Topology

variable {A : Type*} [CStarAlgebra A]

theorem flow {U H : ℝ → A} {S : Set ℝ} (ho : IsOpen S)
    (hc : IsPreconnected S) (hH : ∀ t ∈ S, star (H t) = -H t)
    (hU : ∀ t ∈ S, HasDerivAt U (H t * U t) t)
    {s : ℝ} (hs : s ∈ S) (hs₀ : U s = 1)
    {Z : A} (hZ : ∀ t ∈ S, Commute (H t) Z) (t : ℝ) (ht : t ∈ S) : Commute (U t) Z := by
  have hV (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun r => Z * U r) (H t * (Z * U t)) t := by
    refine ((hU t ht).const_mul Z).congr_deriv ?_
    rw [← mul_assoc, ← (hZ t ht).eq, mul_assoc]
  have h := mixed_gram ho hc hH hU hV ht hs
  rw [hs₀,star_one,one_mul,mul_one,← mul_assoc] at h
  exact (commute_unitary_iff_star_left_conjugate (propagator_unitary ho hc hH hU hs hs₀ t ht)).mpr h

theorem commute_inverse {X Z : A} (h : Commute X Z) (hu : X ∈ unitary A) :
    Commute (star X) Z := by
  apply (commute_unitary_iff_star_right_conjugate (Unitary.star_mem hu)).mpr
  rw [star_star]
  exact (commute_unitary_iff_star_left_conjugate hu).mp h

theorem limit_closed {Z W : A} {F : ℝ → A}
    (ht : Tendsto F (𝓝[>] 0) (𝓝 W)) (hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), Commute (F t) Z) :
    Commute W Z := by
  have ha := ht.mul (tendsto_const_nhds (x := Z))
  have hb := (tendsto_const_nhds (x := Z)).mul ht
  exact tendsto_nhds_unique ha (hb.congr' (hc.mono fun _ h => h.eq.symm))

/-- The actual connection matrix in (6.2), using skew residues. -/
def Phi (X Y W : A) : Prop :=
  star X = -X ∧ star Y = -Y ∧ W ∈ unitary A ∧
    ∃ U : ℝ → A, U (1/2) = 1 ∧
      (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t) ∧
      Tendsto (transport (stripped X U) (stripped Y (fun t => U (1-t)))) (𝓝[>] 0) (𝓝 W)

/-- The actual connection matrix in (6.3), using its three Fourier modes. -/
def Split (B P Q W : A) : Prop :=
  star B = -B ∧ star P = -Q ∧ W ∈ unitary A ∧
    ∃ U : ℝ → A, U 1 = 1 ∧
      (∀ t > (0:ℝ), HasDerivAt U (twist B P Q t * U t) t) ∧
      Tendsto (transport (stripped (B+P+Q) U) (Infinity.framed B U)) (𝓝[>] 0) (𝓝 W)

theorem exists_phi [Nontrivial A] {X Y : A} (hX : star X = -X) (hY : star Y = -Y) :
    ∃ W, Phi X Y W := by
  obtain ⟨U,hs,_,hd,W,hu,ht,_⟩ := phi_regularization X Y hX hY
  exact ⟨W,hX,hY,hu,U,hs,hd,ht⟩

theorem exists_split [Nontrivial A] {B P Q : A} (hB : star B = -B) (hP : star P = -Q) :
    ∃ W, Split B P Q W := by
  obtain ⟨U,hs,_,hd,W,hu,ht,_⟩ := twist_regularization B P Q hB hP
  exact ⟨W,hB,hP,hu,U,hs,hd,ht⟩

theorem Phi.invariant {X Y W Z : A} (h : Phi X Y W) (hx : Commute X Z) (hy : Commute Y Z) :
    Commute W Z := by
  obtain ⟨hX,hY,_,U,h0,hd,ht⟩ := h
  have hsk (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) : star (phi X Y t) = -phi X Y t := by
    simp [phi, star_smul,hX,hY,add_comm]
  have hs : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have hc (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) : Commute (phi X Y t) Z :=
    (hx.smul_left _).add_left (hy.smul_left _)
  have hg := flow isOpen_Ioo isPreconnected_Ioo hsk hd hs h0 hc
  apply limit_closed ht
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t h
  have h' : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
  have hu := propagator_unitary isOpen_Ioo isPreconnected_Ioo hsk hd hs h0 t h
  exact ((hy.smul_left (-Real.log t)).exp_left.mul_left (hg (1-t) h')).mul_left
    (commute_inverse ((hx.smul_left (-Real.log t)).exp_left.mul_left (hg t h))
      (stripped_unitary X U hX hu))

theorem Phi.commute {X Y W X' Y' W' : A} (h : Phi X Y W) (g : Phi X' Y' W')
    (hxx : Commute X X') (hxy : Commute X Y') (hyx : Commute Y X') (hyy : Commute Y Y') :
    Commute W W' := by
  exact (g.invariant (h.invariant hxx hyx).symm (h.invariant hxy hyy).symm).symm

theorem Split.invariant {B P Q W Z : A} (h : Split B P Q W)
    (hb : Commute B Z) (hp : Commute P Z) (hq : Commute Q Z) : Commute W Z := by
  obtain ⟨hB,hP,_,U,h0,hd,ht⟩ := h
  have hsk (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) := twist_skew B P Q hB hP t
  have hs : (1:ℝ) ∈ Ioi (0:ℝ) := by norm_num
  have hc (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : Commute (twist B P Q t) Z :=
    ((hb.add_left (hp.smul_left (cis t))).add_left (hq.smul_left (cis (-t)))).smul_left _
  have hg := flow isOpen_Ioi isPreconnected_Ioi hsk hd hs h0 hc
  have hQ : star Q = -P := by
    have he := congrArg star hP
    rw [star_star,star_neg] at he
    rw [he,neg_neg]
  have hsum : star (B+P+Q) = -(B+P+Q) := by rw [star_add,star_add,hB,hP,hQ]; abel
  apply limit_closed ht
  filter_upwards [self_mem_nhdsWithin] with t h
  have hu := propagator_unitary isOpen_Ioi isPreconnected_Ioi hsk hd hs h0 t h
  have ht : 0 < t := h
  have hf := (((hb.add_left hp).add_left hq).smul_left (-Real.log t)).exp_left
  exact ((hb.smul_left (Real.log t)).exp_left.mul_left (hg t⁻¹ (inv_pos.mpr ht))).mul_left
    (commute_inverse (hf.mul_left (hg t h)) (stripped_unitary _ _ hsum hu))

theorem Split.commute {B P Q W B' P' Q' W' : A} (h : Split B P Q W) (g : Split B' P' Q' W')
    (hc : ∀ x ∈ ({B,P,Q} : Set A), ∀ y ∈ ({B',P',Q'} : Set A), Commute x y) :
    Commute W W' := by
  have he (y : A) (hy : y ∈ ({B',P',Q'} : Set A)) : Commute y W :=
    (h.invariant (hc B (by simp) y hy) (hc P (by simp) y hy) (hc Q (by simp) y hy)).symm
  exact (g.invariant (he B' (by simp)) (he P' (by simp)) (he Q' (by simp))).symm

end FourierSchur.ConnectionCommute

end
end

-- Site Connection
section

/-! # Specializing the endpoint theorem to Definition 6.2
The block generators need satisfy only the matrix-unit commutator, adjoint and
disjointness identities. We derive the allowed transitions and identify the
infinite endpoint frame with the sum of the two child couplings.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SiteConnection

open FourierSchur.Collective FourierSchur.ModeDecomposition FourierSchur.Connection
open Finset

variable {A α ι : Type*} [CStarAlgebra A]

def omega (F G : α → α → A) (I : Finset α) : A := ∑ u ∈ I, ∑ v ∈ I, F u v * G v u

def count (G : α → α → A) (J : Finset α) : A := ∑ i ∈ J, G i i

theorem omega_self {F G : α → α → A} (hf : AdjointUnits F) (hg : AdjointUnits G)
    (hc : Independent F G) (I : Finset α) : IsSelfAdjoint (omega F G I) := by
  change star (omega F G I) = omega F G I
  simp only [omega, star_sum, star_mul, hf _ _, hg _ _]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hc i j j i).eq.symm

variable [DecidableEq α]

def charge (J : Finset α) (v : α) : ℤ := if v ∈ J then 1 else 0

theorem number_bracket {G : α → α → A} (hg : UnitsLaw G)
    (J : Finset α) (u v : α) :
    bracket (count G J) (G v u) = (((charge J v - charge J u : ℤ) : ℂ)) • G v u := by
  rw [count,bracket_sum_left]
  simp only [hg _ _ _ _,Finset.sum_sub_distrib]
  by_cases h₁ : v ∈ J <;> by_cases h₂ : u ∈ J <;>
    simp [charge,h₁,h₂]

theorem term_bracket {F G : α → α → A} (hg : UnitsLaw G) (hc : Independent F G)
    (J : Finset α) (u v : α) :
    bracket (count G J) (F u v * G v u) =
      (((charge J v - charge J u : ℤ) : ℂ)) • (F u v * G v u) := by
  have he : F u v * count G J = count G J * F u v := by
    rw [count, Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (hc u v i i).eq
  rw [← mul_smul_comm, ← number_bracket hg J u v, bracket, bracket,
    ← mul_assoc, ← he, mul_assoc, mul_assoc, mul_sub]

variable [Fintype ι]

theorem mul_number {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (i : ι) :
    E i * number E n = (n i : ℂ) • E i := by
  have h := congrArg star (number_mul hE n i)
  simpa only [star_mul, hE.self, number_self hE,star_smul,star_intCast] using h

theorem off_mode {E : ι → A} (hE : Resolution E) (n : ι → ℤ)
    {X : A} {d : ℤ} (hX : bracket (number E n) X = (d : ℂ) • X)
    (i j : ι) (hne : n i - n j ≠ d) : E i * X * E j = 0 := by
  have he := congrArg (fun Y => E i * Y * E j) hX
  simp only [bracket] at he
  rw [mul_sub, sub_mul, ← mul_assoc, mul_number hE, smul_mul_assoc, smul_mul_assoc,
    ← mul_assoc (E i) X, mul_assoc (E i * X), number_mul hE, mul_smul_comm, mul_smul_comm,
    smul_mul_assoc, ← sub_smul] at he
  have hsc : (n i : ℂ) - n j - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  exact (smul_eq_zero.mp (show ((n i : ℂ) - n j - d) • (E i * X * E j) = 0 by
    rw [sub_smul,he,sub_self])).resolve_left hsc

theorem mode_project {E : ι → A} (hE : Resolution E) (n : ι → ℤ)
    {X : A} {d : ℤ} (hX : bracket (number E n) X = (d : ℂ) • X) (k : ℤ) :
    mode E n X k = if d = k then X else 0 := by
  classical
  have hx : mode E n X k = ∑ i, ∑ j, if d = k then E i * X * E j else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases he : n i - n j = d
    · rw [he]
    · simp [off_mode hE n hX i j he]
  rw [hx]
  by_cases he : d = k
  · simp only [if_pos he,← Finset.mul_sum,hE.total,mul_one,← Finset.sum_mul,one_mul]
  · simp [he]

theorem omega_adjacent {F G : α → α → A} (hg : UnitsLaw G) (hc : Independent F G)
    (I J : Finset α) {E : ι → A} (hE : Resolution E) {n : ι → ℤ} (hn : number E n = count G J) :
    Adjacent E n (omega F G I) := by
  intro i j hij
  simp only [omega, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  have hm := term_bracket hg hc J u v
  rw [← hn] at hm
  apply off_mode hE n hm i j
  intro he
  rw [he] at hij
  unfold charge at hij
  split_ifs at hij <;> norm_num at hij

theorem mode_add (E : ι → A) (n : ι → ℤ) (X Y : A) (k : ℤ) :
    mode E n (X+Y) k = mode E n X k + mode E n Y k := by
  unfold mode
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp [mul_add, add_mul]

theorem mode_terms {β : Type*} (E : ι → A) (n : ι → ℤ) (f : β → A) (s : Finset β) (k : ℤ) :
    mode E n (∑ i ∈ s, f i) k = ∑ i ∈ s, mode E n (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mode]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,mode_add,ih]

theorem mode_residue (E : ι → A) (n : ι → ℤ) (H : A) (h : ℝ) (k : ℤ) :
    mode E n (residue h H) k = residue h (mode E n H k) := by
  simp only [mode, residue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · simp only [smul_mul_assoc,mul_smul_comm]
  · simp

theorem omega_children {F G : α → α → A} (hg : UnitsLaw G) (hc : Independent F G)
    (I J : Finset α) {E : ι → A} (hE : Resolution E) {n : ι → ℤ} (hn : number E n = count G J) :
    mode E n (omega F G I) 0 =
      omega F G (I.filter fun u => u ∉ J) + omega F G (I.filter fun u => u ∈ J) := by
  simp only [omega, mode_terms, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have he (v : α) : mode E n (F u v * G v u) 0 =
      if charge J v - charge J u = 0 then F u v * G v u else 0 := by
    have hr := term_bracket hg hc J u v
    rw [← hn] at hr
    exact mode_project hE n hr 0
  by_cases hu : u ∈ J
  · simp only [hu,not_true_eq_false,if_false, if_true, zero_add]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ J <;> simp [he,charge,hv,hu]
  · simp only [hu, not_false_eq_true, if_false, if_true, add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ J <;> simp [he,charge,hv,hu]

/-- Theorem F.1 for the exact alphabet bisection (6.3), including the
    identification of the outgoing frame with the two child couplings. -/
theorem alphabet_connection [Nontrivial A] {F G : α → α → A} (hg : UnitsLaw G)
    (hc : Independent F G) (hf : AdjointUnits F) (hg' : AdjointUnits G)
    (I J : Finset α) {E : ι → A} (hE : Resolution E) {n : ι → ℤ}
    (hn : number E n = count G J) (h : ℝ) :
    ∃ U : ℝ → A, U 1 = 1 ∧ (∀ t > (0:ℝ), U t ∈ unitary A) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (count G J) t * residue h (omega F G I) *
        rotation (count G J) (-t) * U t)) t) ∧
      Regularized (stripped (residue h (omega F G I)) U)
        (Infinity.framed (residue h
          (omega F G (I.filter fun u => u ∉ J) + omega F G (I.filter fun u => u ∈ J))) U)
        (2*(|h| * ‖omega F G I‖)*(3+4*(|h| * ‖omega F G I‖))) := by
  have ha := omega_adjacent hg hc I J hE hn
  have h' := lemma_F_1_twist h hE (omega_self hf hg' hc I) ha
  simp only [hn, mode_residue, omega_children hg hc I J hE hn] at h'
  exact h'

end FourierSchur.SiteConnection

end
end

-- Two Groups Equation
section

/-!
# The exact Laplace transform in F.3

The incoming asymptotic determines the constants of integration despite
the oscillation of s^(ipu). All derivatives use the real coordinate s
of a horizontal ray. Taking the ray height as a free parameter gives
the formula on the entire right half-plane.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsEquation
open Filter Topology Complex TwoGroups TwoGroupsIntegral TwoGroupsAbel TwoGroupsFactor
open TwoGroupsLaplace

variable {ι : Type*} [Fintype ι] {d : ι → ℤ} {u : ℝ} {f : ι → ℝ → ℂ}

theorem incoming (h : Solution d u f) (a : ℝ) (j : ι) :
    Tendsto (fun x => osc (-(Fintype.card ι * u)) x * gauged a f j x) (𝓝[>] 0) (𝓝 1) := by
  let b := Fintype.card ι * u
  have ht : Tendsto (fun x => osc (-b) x * (f j x - osc b x)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Pi.sub_apply,b,norm_mul,osc_norm,one_mul,norm_zero] using (h.incoming j).norm
  have hw : Tendsto (fun x => Transport.cis (-a*x)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Transport.cis] using (frequency_deriv (-a) 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hx := hw.mul (ht.add_const 1)
  rw [zero_add,mul_one] at hx
  apply hx.congr'
  filter_upwards with x
  rw [mul_sub,osc_cancel,sub_add_cancel]
  unfold gauged
  ring

theorem leading (h : Solution d u f) (a : ℝ) (j : ι) :
    Tendsto (fun s => osc (Fintype.card ι * u) s * product d a f j s)
      atTop (𝓝 (gamma (Fintype.card ι * u))) := by
  have ht := TwoGroupsAbel.at_infinity (bounded h a j) (incoming h a j)
  rw [mul_one] at ht
  have he : Tendsto (fun s : ℝ => 1 + (s:ℂ)⁻¹ * (I * (a - (d j:ℂ))))
      atTop (𝓝 (1:ℂ)) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜:=ℝ))).mul_const (I * (a - (d j:ℂ)))).const_add (1:ℂ)
  have hh := he.mul ht
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold product pole
  have hn := ofReal_ne_zero.mpr hs.ne'
  field_simp

theorem products_equal (h : Solution d u f) (a : ℝ) (j l : ι) {s : ℝ} (hs : 0 < s) :
    product d a f j s = product d a f l s := by
  have h0 (x : ℝ) (hx : 0 < x) :
      HasDerivAt (product d a f j - product d a f l) 0 x := by
    simpa only [sub_self] using (equation h a j hx).sub (equation h a l hx)
  have ht := ((leading h a j).sub (leading h a l)).norm
  rw [sub_self,norm_zero] at ht
  have hc : Tendsto (fun _ : ℝ => ‖product d a f j s - product d a f l s‖) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have he := const_on_pos h0 hx hs
    simp only [Pi.sub_apply] at he
    rw [← mul_sub,norm_mul,osc_norm,one_mul,he]
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc))

theorem common (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    (∑ l, 1 / pole d a l s) * product d a f j s = ∑ l, lap (gauged a f l) s := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [products_equal h a j l hs,product,← mul_assoc,one_div,
    inv_mul_cancel₀ (slitPlane_ne_zero (slit _ _ _ hs)),one_mul]

theorem conserved (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => factor d a u r * product d a f j r) 0 s := by
  refine ((factor_deriv d a u hs).mul (equation h a j hs)).congr_deriv ?_
  rw [mul_assoc, mul_assoc (I * _),common h a j hs]
  ring

theorem laplace (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    factor d a u s * product d a f j s = gamma (Fintype.card ι * u) := by
  have ht := (factor_infty d a u).mul (leading h a j)
  rw [one_mul] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds (f:=atTop (α:=ℝ))) (ht.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [mul_assoc,← mul_assoc (osc _ _),osc_cancel,one_mul]
  exact const_on_pos (fun _ hx => conserved h a j hx) ht hs

end FourierSchur.TwoGroupsEquation

end
end

-- Twist Data
section

/-! # Lemma F.2. Three-frequency coupling data for the flat connection -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistData

open FourierSchur.ConnectionCommute

structure Signal (A : Type*) [CStarAlgebra A] where
  b : A
  p : A
  q : A
  hb : star b = -b
  hp : star p = -q

variable {A : Type*} [CStarAlgebra A]

def Signal.value (X : Signal A) : A := X.b+X.p+X.q

def Signal.wave (X : Signal A) : ℝ → A := Infinity.field X.b X.p X.q

def Signal.coeff (X : Signal A) : ℝ → A := Connection.twist X.b X.p X.q

def Signal.limit (X : Signal A) (W : A) : Prop := Split X.b X.p X.q W

def combine (X Y : Signal A) : Signal A where
  b := X.b+Y.b
  p := X.p+Y.p
  q := X.q+Y.q
  hb := by rw [star_add,X.hb,Y.hb]; abel
  hp := by rw [star_add,X.hp,Y.hp]; abel

structure Relations (X Y Z : Signal A) : Prop where
  ab : ∀ x y : ℝ, Commute (X.wave y) (Y.wave (x-y) + Z.wave x)
  ac : ∀ x y : ℝ, Commute (Z.wave x) (X.wave y + Y.wave (x-y))

def Binary (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (X Y Z : Signal A) (F G U V W T : A), Relations X Y Z →
    Phi X.value Y.value F → Phi X.b Y.b G →
    X.limit U → Y.limit V → (combine X Z).limit W → (combine Y Z).limit T →
    V * W * F = G * U * T

end FourierSchur.TwistData

end
end

-- Twist Sites Product
section

/-! # The product rule for regularized two-pole transports
The product solution is normalized at the same base point. The endpoint
frames split because both residues of one equation commute with both of
the other. The finite cutoff identity is passed to the regularized limit.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open Filter Topology Set NormedSpace FourierSchur.Connection FourierSchur.Transport
open FourierSchur.ConnectionCommute

variable {R : Type*} [CStarAlgebra R]

structure Solution (X Y : R) (U : ℝ → R) : Prop where
  skewX : star X = -X
  skewY : star Y = -Y
  base : U (1/2) = 1
  deriv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t

variable {X Y P Q Z F G : R} {U V : ℝ → R}

theorem Solution.skew (h : Solution X Y U) (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) :
    star (phi X Y t) = -phi X Y t := by
  simp [phi,star_smul,h.skewX,h.skewY,add_comm]

theorem half_mem : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num

theorem Solution.unit (h : Solution X Y U) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    U t ∈ unitary R :=
  propagator_unitary isOpen_Ioo isPreconnected_Ioo h.skew h.deriv half_mem h.base t ht

theorem Solution.invariant (h : Solution X Y U) (hx : Commute X Z) (hy : Commute Y Z)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : Commute (U t) Z := by
  refine flow isOpen_Ioo isPreconnected_Ioo h.skew h.deriv half_mem h.base ?_ t ht
  exact fun _ _ => (hx.smul_left _).add_left (hy.smul_left _)

theorem Solution.product (h : Solution X Y U) (k : Solution P Q V)
    (hxp : Commute X P) (hxq : Commute X Q) (hyp : Commute Y P) (hyq : Commute Y Q) :
    Solution (X+P) (Y+Q) (fun t => U t * V t) := by
  constructor
  · rw [star_add,h.skewX,k.skewX]; abel
  · rw [star_add,h.skewY,k.skewY]; abel
  · rw [h.base,k.base,one_mul]
  intro t ht
  have ht' : Commute (U t) (phi P Q t) :=
    ((h.invariant hxp hyp t ht).smul_right _).add_right
      ((h.invariant hxq hyq t ht).smul_right _)
  have he : phi (X+P) (Y+Q) t = phi X Y t + phi P Q t := by
    simp only [phi,smul_add]
    abel
  refine ((h.deriv t ht).mul (k.deriv t ht)).congr_deriv ?_
  simp only [he,add_mul,mul_assoc,ht'.left_comm]

theorem strip_mul (hx : Commute X P) (t : ℝ) (hu : Commute (U t) P) (V : ℝ → R) :
    stripped (X+P) (fun r => U r * V r) t = stripped X U t * stripped P V t := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  have he := (hu.smul_right (-Real.log t)).exp_right
  simp only [stripped,smul_add,exp_add_of_commute ((hx.smul_left _).smul_right _),
    mul_assoc,he.left_comm]

theorem strip_invariant (hx : Commute X Z) (t : ℝ) (hu : Commute (U t) Z) :
    Commute (stripped X U t) Z :=
  ((hx.smul_left (-Real.log t)).exp_left).mul_left hu

theorem product_reorder {a b c e : R} (hac : Commute a c) (hae : Commute a e)
    (ha : a ∈ unitary R) (hc : c ∈ unitary R) :
    b * star a * (e * star c) = b * e * star (a * c) := by
  have hf := commute_inverse (hae.mul_right (commute_inverse hac.symm hc).symm) ha
  rw [star_mul,mul_assoc,hf.eq,mul_assoc,mul_assoc]

theorem finite_product (h : Solution X Y U) (k : Solution P Q V)
    (hxp : Commute X P) (hxq : Commute X Q) (hyp : Commute Y P) (hyq : Commute Y Q)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    transport (stripped X U) (stripped Y (fun r => U (1-r))) t *
      transport (stripped P V) (stripped Q (fun r => V (1-r))) t =
    transport (stripped (X+P) (fun r => U r * V r))
      (stripped (Y+Q) (fun r => U (1-r) * V (1-r))) t := by
  have ht' : 1-t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hp := strip_invariant hxp t (h.invariant hxp hyp t ht)
  have hq := strip_invariant hxq t (h.invariant hxq hyq t ht)
  unfold transport
  rw [strip_mul hxp t (h.invariant hxp hyp t ht),
    strip_mul (U := fun r => U (1-r)) hyq t (h.invariant hxq hyq (1-t) ht') (fun r => V (1-r))]
  exact product_reorder (strip_invariant hp.symm t (k.invariant hp.symm hq.symm t ht)).symm
    (strip_invariant (U := fun r => V (1-r)) hq.symm t
      (k.invariant hp.symm hq.symm (1-t) ht')).symm
    (stripped_unitary X U h.skewX (h.unit t ht)) (stripped_unitary P V k.skewX (k.unit t ht))

theorem phi_product (hxp : Commute X P) (hxq : Commute X Q) (hyp : Commute Y P) (hyq : Commute Y Q)
    (hf : Phi X Y F) (hg : Phi P Q G) : Phi (X+P) (Y+Q) (F*G) := by
  obtain ⟨hx,hy,hf,U,hu,hd,ht⟩ := hf
  obtain ⟨hp,hq,hg,V,hv,he,hr⟩ := hg
  have h : Solution X Y U := ⟨hx,hy,hu,hd⟩
  have k : Solution P Q V := ⟨hp,hq,hv,he⟩
  have hk := h.product k hxp hxq hyp hyq
  refine ⟨hk.skewX,hk.skewY,(unitary R).mul_mem hf hg,_,hk.base,hk.deriv,?_⟩
  apply (ht.mul hr).congr'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht'
  exact finite_product h k hxp hxq hyp hyq t ht'

end FourierSchur.TwistSites

end
end

-- Two Groups Frame
section

/-!
# A solution-level characterization of the regularized half-line transport

The comparison works in every C*-algebra. The test solution need not be
unitary, so in matrix algebras it can encode just a column.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsFrame
open Filter Topology Set Connection ConnectionCommute NormedSpace Transport TwoGroups

variable {A : Type*} [CStarAlgebra A]

theorem orbit {B : A} (hB : star B = -B) {V : ℝ → A}
    (hd : ∀ t : ℝ, HasDerivAt V (B * V t) t) (t : ℝ) : exp (t • B) * V 0 = V t := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hu : exp (t • B) ∈ unitary A := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    change star (t • B) = -(t • B)
    rw [star_smul,star_trivial,hB,smul_neg]
  have he := mixed_gram (H:=fun _ => B) (U:=fun x : ℝ => exp (x • B)) isOpen_univ
    isPreconnected_univ (fun _ _ => hB) (fun x _ => hasDerivAt_exp_smul_const' B x)
    (fun x _ => hd x) (mem_univ t) (mem_univ 0)
  rw [zero_smul,exp_zero,star_one,one_mul] at he
  rw [← he,← mul_assoc,Unitary.mul_star_self_of_mem hu,one_mul]

theorem eigen {B X : A} (hB : star B = -B) {b : ℝ} (hx : B * X = (Complex.I*b) • X)
    (t : ℝ) : exp (t • B) * X = cis (b*t) • X := by
  have hd (s : ℝ) : HasDerivAt (fun r => cis (b*r) • X) (B * (cis (b*s) • X)) s := by
    refine ((frequency_deriv b s).smul_const X).congr_deriv ?_
    rw [mul_smul_comm,hx,smul_smul,mul_comm (cis _)]
  simpa only [mul_zero,cis,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] using!
    orbit hB hd t

theorem frame_eigen {B X : A} (hB : star B = -B) {b : ℝ}
    (hx : B * X = (Complex.I*b) • X) (x : ℝ) : Infinity.frame B x * X = osc b x • X :=
  eigen hB hx (Real.log x)

theorem remove (B : A) (U : ℝ → A) (t : ℝ) :
    Infinity.frame B t * stripped B U t = U t := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [Infinity.frame,stripped,neg_smul,← mul_assoc,
    ← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero,one_mul]

theorem unframe_iff {B X : A} (hB : star B = -B) (U : ℝ → A) {L : Filter ℝ} :
    Tendsto (stripped B U) L (𝓝 X) ↔
      Tendsto (fun x => U x - Infinity.frame B x * X) L (𝓝 0) := by
  rw [← tendsto_sub_nhds_zero_iff]
  conv_lhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  have he (x : ℝ) : ‖stripped B U x - X‖ = ‖U x - Infinity.frame B x * X‖ := by
    rw [← CStarRing.norm_mem_unitary_mul _ (Infinity.frame_unitary B hB x),mul_sub,remove]
  simp only [he]

theorem carries {B P Q W X Y : A} (h : Split B P Q W) {V : ℝ → A}
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt V (twist B P Q t * V t) t)
    (hx : Tendsto (fun t => V t - Infinity.frame (B+P+Q) t * X) (𝓝[>] 0) (𝓝 0))
    (hy : Tendsto (fun t => V t - Infinity.frame B t * Y) atTop (𝓝 0)) :
    W * X = Y := by
  obtain ⟨hB,hP,_,U,hu,hu',hw⟩ := h
  have hQ : star Q = -P := by
    have he := congrArg star hP
    rw [star_star,star_neg] at he
    exact neg_eq_iff_eq_neg.mp he.symm
  have hH : star (B+P+Q) = -(B+P+Q) := by simp [hB,hP,hQ]; abel
  have hsk (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) := twist_skew B P Q hB hP t
  have hut := propagator_unitary isOpen_Ioi isPreconnected_Ioi hsk hu'
    (show (1:ℝ) ∈ Ioi 0 by norm_num) hu
  let Z := V 1
  have hsol (t : ℝ) (ht : 0 < t) : V t = U t * Z := by
    have he := mixed_gram isOpen_Ioi isPreconnected_Ioi hsk hu' hd ht
      (show (1:ℝ) ∈ Ioi 0 by norm_num)
    rw [hu,star_one,one_mul] at he
    unfold Z
    rw [← he,← mul_assoc,Unitary.mul_star_self_of_mem (hut _ ht),one_mul]
  have hh := hw.mul ((unframe_iff hH V).mpr hx)
  refine tendsto_nhds_unique hh (((unframe_iff hB V).mpr hy).comp tendsto_inv_nhdsGT_zero
    |>.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : stripped (B+P+Q) V t = stripped (B+P+Q) U t * Z := by
    rw [stripped,stripped,hsol _ ht,mul_assoc]
  change stripped B V t⁻¹ = transport _ _ t * stripped (B+P+Q) V t
  rw [he,transport,mul_assoc,← mul_assoc (star _),
    Unitary.star_mul_self_of_mem (stripped_unitary _ U hH (hut _ ht)),one_mul,stripped,
    Real.log_inv,neg_neg,hsol _ (inv_pos.mpr ht),Infinity.framed,Infinity.frame,mul_assoc]

theorem fixed {B P Q W X : A} (h : Split B P Q W) {b : ℝ}
    (hb : B * X = (Complex.I*b) • X) (hp : P * X = 0) (hq : Q * X = 0) :
    W * X = X := by
  have hQ : star Q = -P := by
    have he := congrArg star h.2.1
    rw [star_star,star_neg] at he
    exact neg_eq_iff_eq_neg.mp he.symm
  have hH : star (B+P+Q) = -(B+P+Q) := by simp [h.1,h.2.1,hQ]; abel
  have he : (B+P+Q) * X = (Complex.I*b) • X := by rw [add_mul,add_mul,hp,hq,add_zero,add_zero,hb]
  refine carries h (V:=fun t => osc b t • X) ?_ ?_ ?_
  · intro t ht
    refine ((osc_deriv b ht).smul_const X).congr_deriv ?_
    rw [twist,smul_mul_assoc,mul_smul_comm,Infinity.field,add_mul,add_mul,smul_mul_assoc,
      smul_mul_assoc,hb,hp,hq,smul_zero,smul_zero,add_zero,add_zero,smul_smul,
      ← Complex.coe_smul,smul_smul,Complex.ofReal_inv]
    ring_nf
  · simp only [frame_eigen hH he,sub_self,tendsto_const_nhds]
  · simp only [frame_eigen h.1 hb,sub_self,tendsto_const_nhds]

end FourierSchur.TwoGroupsFrame

end
end

-- Hilbert Connection
section

/-! # Lemma F.1 on finite-dimensional complex Hilbert spaces
Use the finite spectral theorem to construct the required projectors. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HilbertConnection

open FourierSchur.Collective FourierSchur.ModeDecomposition FourierSchur.Connection
open FourierSchur.SiteConnection InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

abbrev Op (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] := V →L[ℂ] V

def proj [Fintype ι] (b : OrthonormalBasis ι ℂ V) (i : ι) : Op V :=
  rankOne ℂ (b i) (b i)

theorem resolution_of_basis [Fintype ι] (b : OrthonormalBasis ι ℂ V) :
    Resolution (proj b) := by
  constructor
  · intro i
    rw [proj, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
  · intro i
    rw [proj]
    exact isIdempotentElem_rankOne_self (b.orthonormal.norm_eq_one i)
  · intro i j hij
    rw [proj,proj,ContinuousLinearMap.mul_def,rankOne_comp_rankOne,
      b.orthonormal.inner_eq_zero hij, zero_smul]
  · exact b.sum_rankOne_eq_id

theorem basis_representation [Fintype ι] (b : OrthonormalBasis ι ℂ V)
    (N : Op V) (n : ι → ℤ) (he : ∀ i, N (b i) = (n i : ℂ) • b i) :
    number (proj b) n = N := by
  have h : N * (∑ i, proj b i) = N := by rw [(resolution_of_basis b).total, mul_one]
  refine Eq.trans ?_ h
  rw [Finset.mul_sum,number]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply ContinuousLinearMap.ext
  intro x
  change (n i : ℂ) • (proj b i x) = N (proj b i x)
  rw [proj,rankOne_apply,map_smul,he,smul_comm]

variable {α : Type*}

theorem count_self {G : α → α → Op V} (hg : AdjointUnits G) (J : Finset α) :
    IsSelfAdjoint (SiteConnection.count G J) := by
  change star (SiteConnection.count G J) = _
  simp only [SiteConnection.count,star_sum,hg _ _]

/-- The two-pole connection with the exact couplings from Definition 6.2. -/
theorem lemma_F_1_Phi [Nontrivial V] {F G H : α → α → Op V}
    (hf : AdjointUnits F) (hg : AdjointUnits G) (hh : AdjointUnits H)
    (hfg : Independent F G) (hgh : Independent G H) (I : Finset α) (h : ℝ) :
    ∃ U : ℝ → Op V, U (1/2) = 1 ∧ (∀ t ∈ Set.Ioo (0:ℝ) 1, U t ∈ unitary (Op V)) ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt U (phi (residue h (omega F G I))
        (residue h (omega G H I)) t * U t) t) ∧
      Regularized (stripped (residue h (omega F G I)) U)
        (stripped (residue h (omega G H I)) (fun t => U (1-t)))
        (2*|h| * (‖omega F G I‖ + ‖omega G H I‖)) := by
  exact lemma_F_1_phi h _ _ (omega_self hf hg hfg I) (omega_self hg hh hgh I)

variable [FiniteDimensional ℂ V]

def IntegerSpectrum (N : Op V) : Prop :=
  ∀ z : ℂ, Module.End.HasEigenvalue N.toLinearMap z → ∃ m : ℤ, z = (m : ℂ)

theorem resolution_of_integer_spectrum (N : Op V)
    (hN : IsSelfAdjoint N) (hi : IntegerSpectrum N) :
    ∃ (E : Fin (Module.finrank ℂ V) → Op V) (n : Fin (Module.finrank ℂ V) → ℤ),
      Resolution E ∧ number E n = N := by
  have hS : N.toLinearMap.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hN
  let b := hS.eigenvectorBasis rfl
  choose n h using fun i => hi _ (hS.hasEigenvalue_eigenvalues rfl i)
  refine ⟨proj b,n,resolution_of_basis b,basis_representation b N n ?_⟩
  intro i
  rw [← h i]
  exact hS.apply_eigenvectorBasis rfl i

/-- The half-line part of F.1 under the stated hypotheses of Definition 6.2.
    Neither spectral projectors, a selection rule, nor a propagator are given. -/
theorem lemma_F_1_C [DecidableEq α] [Nontrivial V] {F G : α → α → Op V} (hg : UnitsLaw G)
    (hc : Independent F G) (hf : AdjointUnits F) (hg' : AdjointUnits G)
    (I J : Finset α) (hn : IntegerSpectrum (SiteConnection.count G J)) (h : ℝ) :
    ∃ U : ℝ → Op V, U 1 = 1 ∧ (∀ t > (0:ℝ), U t ∈ unitary (Op V)) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (SiteConnection.count G J) t *
        residue h (omega F G I) * rotation (SiteConnection.count G J) (-t) * U t)) t) ∧
      Regularized (stripped (residue h (omega F G I)) U)
        (Infinity.framed (residue h
          (omega F G (I.filter fun u => u ∉ J) + omega F G (I.filter fun u => u ∈ J))) U)
        (2*(|h| * ‖omega F G I‖)*(3+4*(|h| * ‖omega F G I‖))) := by
  obtain ⟨E,n,hE,he⟩ := resolution_of_integer_spectrum _ (count_self hg' J) hn
  exact alphabet_connection hg hc hf hg' I J hE he h

end FourierSchur.HilbertConnection

end
end

-- Two Groups Asymptotic
section

/-!
# Lemma F.3 and equation (F.2)

Equating the Laplace limits on the ray through each frequency determines
the outgoing constants, including their phases. The hypotheses of the
main statement are just the two integer levels, the equation, and the
prescribed incoming asymptotic.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsAsymptotic
open Filter Topology Complex Transport TwoGroups TwoGroupsWave TwoGroupsIntegral
open TwoGroupsAbel TwoGroupsFactor TwoGroupsEquation

variable {ι : Type*} [Fintype ι] {d : ι → ℤ} {u : ℝ} {f : ι → ℝ → ℂ}

def coefficient (d : ι → ℤ) (u : ℝ) (j : ι) :=
  gamma (Fintype.card ι * u) / gamma (mult d j * u) *
    Complex.exp ((Real.pi:ℂ)*u/2 * balance d j)

theorem gamma_ne (b : ℝ) : gamma b ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp)

theorem identify (hd : Adjacent d) (h : Solution d u f) (j : ι) {c : ℂ}
    (hc : Tendsto (amp d u f j j) atTop (𝓝 c)) :
    c = coefficient d u j := by
  have ha := TwoGroupsAbel.at_zero (b := mult d j * u) (TwoGroupsIntegral.bounded h (d j) j) hc
  have hx : Tendsto (fun s => osc (mult d j * u) s * product d (d j) f j s) (𝓝[>] 0)
      (𝓝 (gamma (mult d j * u) * c)) := by
    simpa [product,pole] using ha
  have he := (factor_zero hd u j).mul hx
  have hu : gamma (Fintype.card ι * u) =
      Complex.exp (-(Real.pi:ℂ)*u/2 * balance d j) * (gamma (mult d j*u) * c) := by
    refine tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[>] (0:ℝ))) (he.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mul_assoc,← mul_assoc (osc _ _),osc_cancel,one_mul]
    exact laplace h _ _ hs
  rw [coefficient,hu,neg_mul,neg_div,neg_mul,Complex.exp_neg]
  have hg := gamma_ne (mult d j*u)
  have hz := Complex.exp_ne_zero ((Real.pi:ℂ)*u/2 * balance d j)
  field_simp

theorem amplitude (hd : Adjacent d) (h : Solution d u f) (j : ι) :
    Tendsto (amp d u f j j) atTop (𝓝 (coefficient d u j)) := by
  obtain ⟨c,hc⟩ := outgoing h j
  exact identify hd h j hc ▸ hc

theorem expansion (hd : Adjacent d) (h : Solution d u f) (j : ι) :
    Tendsto (fun x => f j x - cis (d j*x) * osc (mult d j*u) x * coefficient d u j)
      atTop (𝓝 0) := by
  have ht := ((amplitude hd h j).sub_const (coefficient d u j)).norm
  rw [sub_self,norm_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply ht.congr'
  filter_upwards with x
  have he : cis (d j*x) * osc (mult d j*u) x * amp d u f j j x = f j x := by
    unfold amp gauged
    rw [neg_mul,mul_assoc,← mul_assoc (osc _ _),mul_comm (osc _ _) (osc _ _),
      osc_cancel,one_mul,← mul_assoc,mul_comm (cis _) (cis _),cis_neg_mul,one_mul]
  calc
    _ = ‖cis (d j*x) * osc (mult d j*u) x * (amp d u f j j x - coefficient d u j)‖ := by
      rw [norm_mul,norm_mul,osc_norm,cis,norm_exp_ofReal_mul_I,mul_one,one_mul]
    _ = _ := by rw [mul_sub,he]

theorem osc_power (b : ℝ) {x : ℝ} (hx : 0 < x) :
    osc b x = (x:ℂ) ^ (I*b) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),← ofReal_log hx.le,
    osc,cis,ofReal_mul]
  congr 1
  ring

theorem balance_sign (hd : Adjacent d) (j : ι) :
    (balance d j:ℂ) = ∑ l, (↑(Int.sign (d j - d l)):ℂ) := by
  rw [balance,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases hd j l with h|h|h <;> simp [h]

theorem eq_F_2 (hd : Adjacent d) (h : Solution d u f) (j : ι) :
    Tendsto (fun x : ℝ => f j x -
      Complex.exp (I*d j*x) * (x:ℂ) ^ (I*mult d j*u) *
        (Complex.Gamma (1+I*Fintype.card ι*u) / Complex.Gamma (1+I*mult d j*u)) *
        Complex.exp ((Real.pi:ℂ)*u/2 * ∑ l, (↑(Int.sign (d j - d l)):ℂ))) atTop (𝓝 0) := by
  apply (expansion hd h j).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [osc_power _ hx,coefficient,balance_sign hd,cis,gamma,gamma]
  push_cast
  rw [show (d j:ℂ)*x*I = I*d j*x by ring]
  simp only [mul_assoc]

theorem lemma_F_3 (hd : ∃ r : ℤ, ∀ j, d j = r ∨ d j = r+1)
    (hf : ∀ j x, 0 < x → HasDerivAt (f j)
      (I*d j*f j x + I*u/x * ∑ l, f l x) x)
    (h0 : ∀ j, Tendsto (fun x : ℝ => f j x - (x:ℂ) ^ (I*Fintype.card ι*u))
      (𝓝[>] 0) (𝓝 0)) (j : ι) :
    Tendsto (fun x : ℝ => f j x -
      Complex.exp (I*d j*x) * (x:ℂ) ^ (I*mult d j*u) *
        (Complex.Gamma (1+I*Fintype.card ι*u) / Complex.Gamma (1+I*mult d j*u)) *
        Complex.exp ((Real.pi:ℂ)*u/2 * ∑ l, (↑(Int.sign (d j - d l)):ℂ))) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := hd
  have hh : Adjacent d := by
    intro i l
    rcases hr i with h|h <;> rcases hr l with g|g <;> omega
  refine eq_F_2 hh ⟨hf,fun i => (h0 i).congr' ?_⟩ j
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Pi.sub_apply,osc_power _ hx]
  simp only [ofReal_mul,ofReal_natCast,mul_assoc]

end FourierSchur.TwoGroupsAsymptotic

end
end

-- Two Groups Existence
section

/-!
# Existence in Lemma F.3

Solve a skew-adjoint matrix equation with a simple pole at zero. Its
incoming frame limit is unitary, so prescribing the all-ones column at
the pole gives an actual solution for every frequency list.
-/
set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace FourierSchur.TwoGroupsExistence
open Filter Topology Set Connection TwoGroups TwoGroupsFrame Matrix Complex

theorem regular {A : Type*} [CStarAlgebra A] [Nontrivial A] {B D : A}
    (hb : star B = -B) (hd : star D = -D) (X : A) :
    ∃ F : ℝ → A, (∀ t : ℝ, 0 < t → HasDerivAt F ((t⁻¹ • B + D) * F t) t) ∧
      Tendsto (fun t => F t - Infinity.frame B t * X) (𝓝[>] 0) (𝓝 0) := by
  let H := fun t : ℝ => t⁻¹ • B + D
  have hc : ContinuousOn H (Ioi (0:ℝ)) := by
    exact ((continuousOn_id.inv₀ (fun _ h => ne_of_gt h)).smul continuousOn_const).add
      continuousOn_const
  have hh (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : star (H t) = -H t := by
    simp only [H,star_add,star_smul,star_trivial,hb,hd,smul_neg]; abel
  obtain ⟨U,_,hu,hder⟩ := propagator _ _ (by norm_num : (1:ℝ) ∈ Ioi 0) H hc hh twist_cover
  obtain ⟨v,hv,hlim,_⟩ := stripped_limit B U hb zero_lt_one (norm_nonneg D)
    (fun x hx => hu _ hx.1) (fun x hx => ⟨D,le_rfl,hder x hx.1⟩)
  refine ⟨fun t => U t * (star v * X),?_,?_⟩
  · intro t ht
    exact ((hder t ht).mul_const _).congr_deriv (mul_assoc _ _ _)
  · apply (unframe_iff hb _).mp
    have hm := hlim.mul_const (star v * X)
    rw [← mul_assoc,Unitary.mul_star_self_of_mem hv,one_mul] at hm
    simpa only [stripped,mul_assoc] using! hm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def allOnes (ι : Type*) : Matrix ι ι ℂ := Matrix.of fun _ _ => 1

def rankOne (ι : Type*) (u : ℝ) := (I*u) • allOnes ι

def frequencies (d : ι → ℤ) := diagonal (fun j => I * d j)

omit [Fintype ι] [DecidableEq ι] in
theorem rankOne_skew (u : ℝ) : star (rankOne ι u) = -(rankOne ι u) := by
  ext i j
  simp [rankOne,allOnes,Matrix.star_apply]

omit [Fintype ι] in
theorem frequencies_skew (d : ι → ℤ) : star (frequencies d) = -frequencies d := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [frequencies,Matrix.star_apply]
  · simp [frequencies,Matrix.star_apply,h,Ne.symm h]

omit [DecidableEq ι] in
theorem incoming_vector (u : ℝ) :
    rankOne ι u * allOnes ι = (I*(↑(Fintype.card ι * u:ℝ))) • allOnes ι := by
  ext i j
  simp [rankOne,allOnes,Matrix.mul_apply]
  ring

theorem entries (d : ι → ℤ) (u : ℝ) (X : Matrix ι ι ℂ) (x : ℝ) (j l : ι) :
    ((x⁻¹ • rankOne ι u + frequencies d) * X) j l =
      I * d j * X j l + I * u / x * ∑ k, X k l := by
  rw [add_mul,smul_mul_assoc,rankOne,smul_mul_assoc,frequencies,Matrix.add_apply,
    Matrix.diagonal_mul,Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,
    smul_eq_mul,Complex.ofReal_inv]
  simp only [Matrix.mul_apply,allOnes,Matrix.of_apply,one_mul]
  ring

theorem exists_solution [Nonempty ι] (d : ι → ℤ) (u : ℝ) :
    ∃ f : ι → ℝ → ℂ, Solution d u f := by
  obtain ⟨F,hf,hl⟩ := regular (rankOne_skew u) (frequencies_skew d) (allOnes ι)
  let l : ι := Classical.arbitrary ι
  refine ⟨fun j t => F t j l,?_,?_⟩
  · intro j x hx
    let P := (Matrix.entryLinearMap ℝ ℂ j l).toContinuousLinearMap
    refine (P.hasFDerivAt.comp_hasDerivAt x (hf x hx)).congr_deriv ?_
    exact entries d u (F x) x j l
  · intro j
    let P := (Matrix.entryLinearMap ℝ ℂ j l).toContinuousLinearMap
    have hh := (P.continuous.tendsto _).comp hl
    rw [map_zero] at hh
    refine hh.congr' (.of_forall fun t => ?_)
    change (F t - Infinity.frame (rankOne ι u) t * allOnes ι) j l =
      F t j l - osc (Fintype.card ι * u) t
    rw [frame_eigen (rankOne_skew u) (incoming_vector u)]
    simp [allOnes]

end FourierSchur.TwoGroupsExistence

end
end

-- Holomorphic Flow
section

/-!
# Lemma F.4, holomorphic propagation on regular intervals

Volterra iteration gives a majorant with a factorial denominator.
It yields normal convergence in the complex parameter on every disc
and locally uniform convergence of the time derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.HolomorphicFlow
open Set Filter MeasureTheory
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable {K : ℝ} {D : ℝ → A}

/-- Unscaled time-ordered integrals, with the later coefficient on the left. -/
def coeff (D : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 1
  | n+1 => fun s => ∫ t in (0:ℝ)..s, D t * coeff D n t

theorem coeff_continuous (hc : Continuous D) (n : ℕ) : Continuous (coeff D n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (intervalIntegral.differentiable_integral_of_continuous (hc.mul ih)).continuous

theorem coeff_deriv (hc : Continuous D) (n : ℕ) (s : ℝ) :
    HasDerivAt (coeff D (n+1)) (D s * coeff D n s) s := by
  have h := hc.mul (coeff_continuous hc n)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

def term (D : ℝ → A) (n : ℕ) (s : ℝ) (z : ℂ) : A := z^n • coeff D n s

theorem term_deriv (hc : Continuous D) (n : ℕ) (s : ℝ) (z : ℂ) :
    HasDerivAt (fun t => term D (n+1) t z) ((z • D s) * term D n s z) s := by
  unfold term
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_succ']
  exact (coeff_deriv hc n s).const_smul (z^(n+1))

variable [Nontrivial A]

theorem coeff_bound (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K) (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ‖coeff D n s‖ ≤ (K*s)^n / n.factorial := by
  induction n generalizing s with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    calc
      _ ≤ ∫ t in (0:ℝ)..s, (K^(n+1)/(n.factorial:ℝ)) * t^n := by
        apply intervalIntegral.norm_integral_le_of_norm_le hs
        · apply Eventually.of_forall
          intro t ht
          refine (norm_mul_le _ _).trans ?_
          refine (mul_le_mul (hb t ht.1.le) (ih t ht.1.le) (norm_nonneg _) hK).trans_eq ?_
          rw [mul_pow,pow_succ]
          ring
        · exact (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero n),
          sub_zero,Nat.factorial_succ,mul_pow]
        push_cast
        field_simp

def solution (D : ℝ → A) (s : ℝ) (z : ℂ) : A := ∑' n, term D n s z

theorem majorant (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s T R : ℝ} {z : ℂ} (hs : 0 ≤ s) (hst : s ≤ T) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖term D n s z‖ ≤ (R*K*T)^n / n.factorial := by
  have hR := (norm_nonneg _).trans hz
  rw [term,norm_smul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (coeff_bound hK hb n s hs)
    (norm_nonneg _) (pow_nonneg hR n)).trans ?_
  rw [← mul_div_assoc,← mul_pow,← mul_assoc]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hst (by positivity)) _)
    (by positivity)

theorem exponential (r : ℝ) :
    HasSum (fun n : ℕ => r^n / n.factorial) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

theorem summable (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s : ℝ} (hs : 0 ≤ s) (z : ℂ) : Summable (fun n => term D n s z) := by
  exact Summable.of_norm_bounded (exponential _).summable
    (majorant hK hb hs le_rfl le_rfl)

theorem norm_bound (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s : ℝ} (hs : 0 ≤ s) (z : ℂ) : ‖solution D s z‖ ≤ Real.exp (‖z‖*K*s) := by
  exact (summable hK hb hs z).hasSum.norm_le_of_bounded (exponential _)
    (majorant hK hb hs le_rfl le_rfl)

theorem initial (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K) (z : ℂ) :
    solution D 0 z = 1 := by
  rw [solution,(summable hK hb le_rfl z).tsum_eq_zero_add]
  simp [term,coeff]

theorem entire (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s : ℝ} (hs : 0 ≤ s) : Differentiable ℂ (solution D s) := by
  intro z
  let R := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [R]
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun n w => term D n s w) (U:=Metric.ball (0:ℂ) R)
    (exponential (R*K*s)).summable
    (fun n => ((differentiable_id.pow n).smul_const (coeff D n s)).differentiableOn)
    Metric.isOpen_ball (fun n w hw => majorant hK hb hs le_rfl
      (le_of_lt (by simpa using hw : ‖w‖ < R)) n)
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

theorem continuous_time (hc : Continuous D) (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    (z : ℂ) : ContinuousOn (fun s => solution D s z) (Ici 0) := by
  intro s hs
  let T := s + 1
  have hl : s < T := by unfold T; linarith
  have h : ContinuousOn (fun t => solution D t z) (Icc 0 T) := by
    apply continuousOn_tsum (f:=fun n t => term D n t z) _ (exponential (‖z‖*K*T)).summable
    · intro n t ht
      exact majorant hK hb ht.1 ht.2 le_rfl n
    · intro n
      exact (continuous_const.smul (coeff_continuous hc n)).continuousOn
  exact (h s ⟨hs,hl.le⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (Iic_mem_nhds hl))

theorem time_deriv (hc : Continuous D) (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s : ℝ} (hs : 0 < s) (z : ℂ) :
    HasDerivAt (fun t => solution D t z) ((z • D s) * solution D s z) s := by
  let T := s + 1
  have hx : s ∈ Ioo 0 T := ⟨hs, by unfold T; linarith⟩
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g:=fun n t => term D (n+1) t z) (g':=fun n t => (z • D t) * term D n t z)
    ((exponential (‖z‖*K*T)).summable.mul_left (‖z‖*K))
    isOpen_Ioo isPreconnected_Ioo (fun n t _ => term_deriv hc n t z)
    (fun n t ht => (norm_mul_le _ _).trans (mul_le_mul
      (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb _ ht.1.le) (norm_nonneg _))
      (majorant hK hb ht.1.le ht.2.le le_rfl n) (norm_nonneg _) (by positivity)))
    hx ((summable_nat_add_iff 1).mpr (summable hK hb hs.le z)) hx
  rw [(summable hK hb hs.le z).tsum_mul_left] at hd
  apply (hd.const_add (1:A)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with t ht
  rw [solution,(summable hK hb (le_of_lt ht) z).tsum_eq_zero_add]
  simp only [term,coeff,pow_zero,one_smul]

theorem flow (D : ℝ → A) (hc : ContinuousOn D (Ici 0)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ s ≥ 0, ‖D s‖ ≤ K) :
    ∃ U : ℝ → ℂ → A, (∀ z, U 0 z = 1) ∧ (∀ s ≥ 0, Differentiable ℂ (U s)) ∧
      (∀ z, ContinuousOn (fun s => U s z) (Ici 0)) ∧
      (∀ s > 0, ∀ z, HasDerivAt (fun t => U t z) ((z • D s) * U s z) s) ∧
      (∀ s ≥ 0, ∀ z, ‖U s z‖ ≤ Real.exp (‖z‖*K*s)) := by
  let E := fun s => D (max s 0)
  have hE : Continuous E :=
    hc.comp_continuous (continuous_id.max continuous_const) (fun s => show 0 ≤ max s 0 from le_max_right s 0)
  have hB (s : ℝ) (_ : s ≥ 0) : ‖E s‖ ≤ K := hb _ (le_max_right _ _)
  refine ⟨solution E,initial hK hB,fun _ hs => entire hK hB hs,continuous_time hE hK hB,?_,
    fun _ hs => norm_bound hK hB hs⟩
  intro s hs z
  rw [show D s = E s by unfold E; rw [max_eq_left hs.le]]
  exact time_deriv hE hK hB hs z

end FourierSchur.HolomorphicFlow

end
end

-- Holomorphic Resolvent
section

/-!
# Lemma F.4. Resolvent of a commutator

The C*-norm estimate uses a norming functional and differentiates its real
part on a unitary conjugacy orbit. In particular there is no dimension loss
from repeatedly converting the operator norm to a Hilbert–Schmidt norm.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicResolvent

open FourierSchur.Transport FourierSchur.ModeDecomposition NormedSpace
open scoped Ring

variable {A : Type*} [CStarAlgebra A] {K j : ℝ} {H : A} {z : ℂ}

def ad (H : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A H - (ContinuousLinearMap.mul ℂ A).flip H

theorem ad_apply (H x : A) : ad H x = H*x - x*H := rfl

theorem ad_bound (H x : A) : ‖ad H x‖ ≤ 2*‖H‖*‖x‖ := by
  rw [ad_apply]
  exact (norm_sub_le _ _).trans (by linarith [norm_mul_le H x, norm_mul_le x H])

def orbit (H x : A) (t : ℝ) : A := rotation H t * x * star (rotation H t)

theorem orbit_zero (H x : A) : orbit H x 0 = x := by simp [orbit,rotation]

theorem orbit_derivative (hH : IsSelfAdjoint H) (x : A) :
    HasDerivAt (orbit H x) (Complex.I • ad H x) 0 := by
  have hr := rotation_deriv H 0
  refine ((hr.mul_const x).mul hr.star).congr_deriv ?_
  simp [rotation, ad_apply, star_smul, show star H = H from hH, sub_eq_add_neg]

theorem norm_support {g : A →L[ℂ] ℂ} (hg : ‖g‖ = 1) (y : A) : ‖g y‖ ≤ ‖y‖ :=
  (g.le_opNorm y).trans_eq (by rw [hg, one_mul])

theorem ad_real (hH : IsSelfAdjoint H) (x : A) {g : A →L[ℂ] ℂ}
    (hg : ‖g‖ = 1) (hx : g x = (‖x‖:ℂ)) : (g (ad H x)).im = 0 := by
  let f := Complex.reCLM.comp (g.restrictScalars ℝ)
  have hm : IsLocalMax (fun t => f (orbit H x t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change (g (orbit H x t)).re ≤ (g (orbit H x 0)).re
    rw [orbit_zero, hx, Complex.ofReal_re]
    have hu := rotation_unitary H hH t
    refine (Complex.re_le_norm _).trans ((norm_support hg _).trans_eq ?_)
    rw [orbit,CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
      CStarRing.norm_mem_unitary_mul _ hu]
  have hd := hm.hasDerivAt_eq_zero (f.hasFDerivAt.comp_hasDerivAt 0
    (orbit_derivative hH x))
  change (g (Complex.I • ad H x)).re = 0 at hd
  simpa only [map_smul, smul_eq_mul, Complex.I_mul_re, neg_eq_zero] using hd

def pencil (H : A) (j : ℝ) (z : ℂ) : A →L[ℂ] A :=
  (j:ℂ) • (1 : A →L[ℂ] A) + (Complex.I * z) • ad H

theorem pencil_apply (H : A) (j : ℝ) (z : ℂ) (x : A) :
    pencil H j z x = (j:ℂ) • x + (Complex.I * z) • ad H x := rfl

theorem lower (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) (hz : z ∈ Ω K) (x : A) :
    (j/2)*‖x‖ ≤ ‖pencil H j z x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  obtain ⟨g,hg,hx'⟩ := exists_dual_vector ℂ x hn.ne'
  let μ := (g (ad H x)).re / ‖x‖
  have hμ : |μ| ≤ 2*K := by
    rw [show μ = _ from rfl, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (Complex.abs_re_le_norm _).trans ((norm_support hg _).trans ((ad_bound H x).trans ?_))
    gcongr
  have he : g (ad H x) = (μ:ℂ) * (‖x‖:ℂ) := by
    apply Complex.ext
    · simp [μ,div_mul_cancel₀ _ hn.ne']
    · simp [ad_real hH x hg hx']
  have hv : g (pencil H j z x) = ((j:ℂ) + Complex.I * z * μ) * (‖x‖:ℂ) := by
    rw [pencil_apply, map_add,map_smul,map_smul,hx',he,smul_eq_mul,smul_eq_mul]
    rw [add_mul, mul_assoc (Complex.I*z)]
    rfl
  refine le_trans ?_ (norm_support hg _)
  rw [hv,norm_mul,Complex.norm_of_nonneg hn.le]
  exact mul_le_mul_of_nonneg_right (resolvent_lower hK hμ hj hz) hn.le

variable [FiniteDimensional ℂ A]

theorem pencil_unit (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) (hz : z ∈ Ω K) : IsUnit (pencil H j z) := by
  have hin : Function.Injective (pencil H j z) := by
    intro x y hxy
    have h := lower hK hH hN hj hz (x-y)
    rw [map_sub,hxy,sub_self,norm_zero] at h
    by_contra hne
    exact (mul_pos (by linarith : 0 < j/2) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge h
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hin, (LinearMap.injective_iff_surjective (f:=(pencil H j z).toLinearMap)).mp hin⟩

def solve (H : A) (j : ℝ) (z : ℂ) : A →L[ℂ] A := (pencil H j z)⁻¹ʳ

theorem solves (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) (hz : z ∈ Ω K) (y : A) :
    pencil H j z (solve H j z y) = y := by
  change (pencil H j z * (pencil H j z)⁻¹ʳ) y = _
  rw [Ring.mul_inverse_cancel _ (pencil_unit hK hH hN hj hz)]
  rfl

theorem solve_bound (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) (hz : z ∈ Ω K) (y : A) :
    ‖solve H j z y‖ ≤ 2/j*‖y‖ := by
  have h := lower hK hH hN hj hz (solve H j z y)
  rw [solves hK hH hN hj hz] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < j)]
  linarith

theorem solve_diff (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) : DifferentiableOn ℂ (solve H j) (Ω K) := by
  have hd : DifferentiableOn ℂ (pencil H j) (Ω K) := by unfold pencil; fun_prop
  exact hd.inverse (fun _ hz => pencil_unit hK hH hN hj hz)

end FourierSchur.HolomorphicResolvent

end
end

-- Mixed Connection
section

/-!
# Definition 6.2 and Lemma F.1 on words with mixed defining and dual sites

Each occupied site has its own polarity. A defining site contributes |u⟩⟨v|,
a dual site contributes −|v⟩⟨u|. In particular blocks may straddle the
boundary between the defining word and the reversed dual word.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MixedConnection

open FourierSchur.Collective FourierSchur.SiteConnection FourierSchur.HilbertConnection
open FourierSchur.Connection FourierSchur.ModeDecomposition

abbrev Space (S α : Type*) [Fintype S] [Fintype α] [DecidableEq S] :=
  EuclideanSpace ℂ (S → α)

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

def entry (a : S) (u v : α) : Matrix (S → α) (S → α) ℂ := Matrix.of fun x y =>
  if x a = u ∧ y = Function.update x a v then 1 else 0

def letter (a : S) (u v : α) : Op (Space S α) :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=S → α) (entry a u v)

theorem letter_apply (a : S) (u v : α) (f : Space S α) (x : S → α) :
    letter a u v f x = if x a = u then f (Function.update x a v) else 0 := by
  change ((entry a u v).mulVec f.ofLp) x = _
  by_cases hx : x a = u <;>
    simp [Matrix.mulVec, dotProduct, entry, hx, ite_mul]

theorem letter_star (a : S) : AdjointUnits (letter (α:=α) a) := by
  intro u v
  rw [letter, ← map_star, letter]
  apply congrArg
  ext x y
  have hh : (y a = u ∧ x = Function.update y a v) ↔
      (x a = v ∧ y = Function.update x a u) := by
    constructor
    · rintro ⟨hu,rfl⟩
      simp [Function.update_idem, ← hu]
    · rintro ⟨hv,rfl⟩
      simp [Function.update_idem, ← hv]
  simp [Matrix.star_apply, entry, hh]

theorem letter_product (a : S) (i j k l : α) :
    letter a i j * letter a k l = if j = k then letter a i l else 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro x
  by_cases hx : x a = i <;> by_cases hj : j = k <;>
    simp [letter_apply, hx, hj, Function.update_idem]

theorem letter_commute {a b : S} (hab : a ≠ b) (i j k l : α) :
    Commute (letter a i j) (letter b k l) := by
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro x
  by_cases hx : x a = i <;> by_cases hy : x b = k <;>
    simp [letter_apply, hx, hy, Function.update_of_ne hab,
      Function.update_of_ne hab.symm, Function.update_comm hab]

def oriented (d : S → Bool) (a : S) : α → α → Op (Space S α) :=
  if d a then dual (letter a) else letter a

theorem oriented_law (d : S → Bool) (a : S) : UnitsLaw (oriented (α:=α) d a) := by
  have hu : UnitsLaw (letter (α:=α) a) := by
    intro i j k l
    rw [bracket, letter_product, letter_product]
  rw [oriented]
  split
  · exact dual_law hu
  · exact hu

theorem oriented_star (d : S → Bool) (a : S) : AdjointUnits (oriented (α:=α) d a) := by
  rw [oriented]
  split
  · exact adjoint_dual (letter_star a)
  · exact letter_star a

theorem oriented_commute (d : S → Bool) {a b : S} (hab : a ≠ b) :
    Independent (oriented (α:=α) d a) (oriented d b) := by
  intro i j k l
  unfold oriented
  split_ifs
  · exact ((letter_commute hab j i l k).neg_left).neg_right
  · exact (letter_commute hab j i k l).neg_left
  · exact (letter_commute hab i j l k).neg_right
  · exact letter_commute hab i j k l

def block (d : S → Bool) (A : Finset S) (u v : α) : Op (Space S α) :=
  ∑ a ∈ A, oriented d a u v

theorem block_law (d : S → Bool) (A : Finset S) : UnitsLaw (block (α:=α) d A) := by
  intro i j k l
  unfold block
  rw [bracket_sum_left, ← sum_ite_sub]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [bracket_sum_right, Finset.sum_eq_single_of_mem a ha]
  · exact oriented_law d a i j k l
  intro b _ hba
  exact sub_eq_zero.mpr (oriented_commute d hba.symm i j k l)

theorem block_star (d : S → Bool) (A : Finset S) : AdjointUnits (block (α:=α) d A) := by
  intro u v
  simp only [block, star_sum, oriented_star d _ u v]

theorem block_commute (d : S → Bool) {A B : Finset S} (hab : Disjoint A B) :
    Independent (block (α:=α) d A) (block d B) := by
  intro i j k l
  unfold block
  apply Commute.sum_left
  intro a ha
  apply Commute.sum_right
  intro b hb
  have hn : a ≠ b := by
    intro he
    subst b
    exact Finset.disjoint_left.mp hab ha hb
  exact oriented_commute d hn i j k l

def weight (d : S → Bool) (a : S) (u : α) (x : S → α) : ℤ :=
  if x a = u then if d a then -1 else 1 else 0

theorem oriented_diag (d : S → Bool) (a : S) (u : α) (f : Space S α) (x : S → α) :
    oriented d a u u f x = (weight d a u x : ℂ) * f x := by
  by_cases hx : x a = u
  · subst u
    cases hd : d a <;> simp [oriented, hd, dual, letter_apply, weight]
  · cases hd : d a <;> simp [oriented, hd, dual, letter_apply, weight, hx]

def total (d : S → Bool) (A : Finset S) (J : Finset α) (x : S → α) : ℤ :=
  ∑ i ∈ J, ∑ a ∈ A, weight d a i x

theorem count_apply (d : S → Bool) (A : Finset S) (J : Finset α)
    (f : Space S α) (x : S → α) :
    SiteConnection.count (block d A) J f x = (total d A J x : ℂ) * f x := by
  simp only [SiteConnection.count, block, total, sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply, oriented_diag, Int.cast_sum, Finset.sum_mul]

theorem integer_spectrum (d : S → Bool) (A : Finset S) (J : Finset α) :
    IntegerSpectrum (SiteConnection.count (block d A) J) := by
  intro z hz
  obtain ⟨f,hf⟩ := hz.exists_hasEigenvector
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf.2 (PiLp.ext h)
  refine ⟨total d A J x, mul_right_cancel₀ hx ?_⟩
  have he := hf.apply_eq_smul
  change SiteConnection.count (block d A) J f = z • f at he
  rw [← count_apply, he, PiLp.smul_apply, smul_eq_mul]

def coupling (d : S → Bool) (A B : Finset S) (I : Finset α) : Op (Space S α) :=
  omega (block d A) (block d B) I

def numberOp (d : S → Bool) (A : Finset S) (J : Finset α) : Op (Space S α) :=
  SiteConnection.count (block d A) J

variable [Nonempty α]

theorem lemma_F_1_Phi (d : S → Bool) {A B C : Finset S}
    (hab : Disjoint A B) (hbc : Disjoint B C) (I : Finset α) (h : ℝ) :
    ∃ U : ℝ → Op (Space S α), U (1/2) = 1 ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, U t ∈ unitary (Op (Space S α))) ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt U (phi (residue h (coupling d A B I))
        (residue h (coupling d B C I)) t * U t) t) ∧
      Regularized (stripped (residue h (coupling d A B I)) U)
        (stripped (residue h (coupling d B C I)) (fun t => U (1-t)))
        (2*|h| * (‖coupling d A B I‖ + ‖coupling d B C I‖)) := by
  exact HilbertConnection.lemma_F_1_Phi (block_star d A) (block_star d B) (block_star d C)
    (block_commute d hab) (block_commute d hbc) I h

theorem lemma_F_1_C (d : S → Bool) {A B : Finset S} (hab : Disjoint A B)
    (I J : Finset α) (h : ℝ) :
    ∃ U : ℝ → Op (Space S α), U 1 = 1 ∧
      (∀ t > (0:ℝ), U t ∈ unitary (Op (Space S α))) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (numberOp d B J) t *
        residue h (coupling d A B I) * rotation (numberOp d B J) (-t) * U t)) t) ∧
      Regularized (stripped (residue h (coupling d A B I)) U)
        (Infinity.framed (residue h
          (coupling d A B (I.filter fun u => u ∉ J) + coupling d A B (I.filter fun u => u ∈ J))) U)
        (2*(|h| * ‖coupling d A B I‖)*(3+4*(|h| * ‖coupling d A B I‖))) := by
  exact HilbertConnection.lemma_F_1_C (block_law d B) (block_commute d hab)
    (block_star d A) (block_star d B) I J (integer_spectrum d B J) h

theorem phi_truncation (d : S → Bool) {A B C : Finset S}
    (hab : Disjoint A B) (hbc : Disjoint B C) (I : Finset α) {h c L : ℝ}
    (hA : ‖residue h (coupling d A B I)‖ ≤ Real.exp (c*L))
    (hB : ‖residue h (coupling d B C I)‖ ≤ Real.exp (c*L)) :
    ∃ U : ℝ → Op (Space S α), U (1/2) = 1 ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, U t ∈ unitary (Op (Space S α))) ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt U (phi (residue h (coupling d A B I))
        (residue h (coupling d B C I)) t * U t) t) ∧
      Regularized (stripped (residue h (coupling d A B I)) U)
        (stripped (residue h (coupling d B C I)) (fun t => U (1-t)))
        (4*Real.exp (c*L)) := by
  obtain ⟨U,hu,hv,hd,he⟩ := lemma_F_1_Phi d hab hbc I h
  refine ⟨U,hu,hv,hd,regularized_mono he ?_⟩
  rw [residue_norm] at hA hB
  linarith

theorem twist_truncation (d : S → Bool) {A B : Finset S} (hab : Disjoint A B)
    (I J : Finset α) {h c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hA : ‖residue h (coupling d A B I)‖ ≤ Real.exp (c*L)) :
    ∃ U : ℝ → Op (Space S α), U 1 = 1 ∧
      (∀ t > (0:ℝ), U t ∈ unitary (Op (Space S α))) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (numberOp d B J) t *
        residue h (coupling d A B I) * rotation (numberOp d B J) (-t) * U t)) t) ∧
      Regularized (stripped (residue h (coupling d A B I)) U)
        (Infinity.framed (residue h
          (coupling d A B (I.filter fun u => u ∉ J) + coupling d A B (I.filter fun u => u ∈ J))) U)
        (14*Real.exp (2*c*L)) := by
  obtain ⟨U,hu,hv,hd,he⟩ := lemma_F_1_C d hab I J h
  refine ⟨U,hu,hv,hd,regularized_mono he ?_⟩
  rw [residue_norm] at hA
  have hm := exp_budget (h:=-1) (by constructor <;> norm_num) hc hL _ (by positivity) hA
  simpa only [abs_neg, abs_one, one_mul] using hm

end FourierSchur.MixedConnection

end
end

-- Two Groups Packet
section

/-!
# A rank-one coupling inside an ambient C*-algebra

A family X of columns, possibly with other spectator registers, is
specified by the action of the field on each column. No independence
or normalization of this family is required.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsPacket
open Filter Topology Set Finset Transport TwoGroups TwoGroupsFactor TwoGroupsFrame
open TwoGroupsAsymptotic Complex

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι]

def packet (X : ι → A) (z : ι → ℂ) := ∑ j, z j • X j

def phases (d : ι → ℤ) (x : ℝ) (j l : ι) := cis (((d l:ℝ)-d j)*x)

def Columns (B P Q : A) (d : ι → ℤ) (u v : ℝ) (X : ι → A) : Prop :=
  ∀ (x : ℝ) (l : ι), Infinity.field B P Q x * X l =
    (I*v) • X l + (I*u) • packet X (fun j => phases d x j l)

variable {B P Q : A} {d : ι → ℤ} {u v : ℝ} {X : ι → A}

theorem packet_add (X : ι → A) (z w : ι → ℂ) :
    packet X (fun j => z j + w j) = packet X z + packet X w := by
  simp only [packet,add_smul,Finset.sum_add_distrib]

theorem packet_smul (X : ι → A) (a : ℂ) (z : ι → ℂ) :
    packet X (fun j => a * z j) = a • packet X z := by
  simp only [packet,Finset.smul_sum,smul_smul]

theorem packet_apply (C : A) (X : ι → A) (z : ι → ℂ) :
    C * packet X z = ∑ l, z l • (C * X l) := by
  simp only [packet,Finset.mul_sum,mul_smul_comm]

theorem Columns.action (h : Columns B P Q d u v X) (x : ℝ) (z : ι → ℂ) :
    Infinity.field B P Q x * packet X z =
      packet X (fun j => I*v*z j + I*u * ∑ l, phases d x j l * z l) := by
  rw [packet_apply,packet_add,packet_smul,packet_smul]
  simp only [h x,smul_add,Finset.sum_add_distrib,packet,Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.smul_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_comm (z l),smul_smul (z l),mul_comm (z l)]

theorem Columns.initial (h : Columns B P Q d u v X) (z : ℂ) :
    (B+P+Q) * packet X (fun _ => z) =
      packet X (fun _ => I * ((Fintype.card ι * u+v : ℝ):ℂ) * z) := by
  have he := h.action 0 (fun _ => z)
  simp only [Infinity.field,phases,mul_zero,neg_zero,cis,ofReal_zero,zero_mul,Complex.exp_zero,
    one_smul,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  rw [he]
  congr 1
  funext j
  push_cast
  ring

omit [Fintype ι] in
theorem phases_pi (hd : Adjacent d) (j l : ι) :
    phases d Real.pi j l = if d l = d j then 1 else -1 := by
  rw [phases,← Int.cast_sub]
  split
  · rename_i hh
    simp [hh,cis]
  · rename_i hh
    have hn : d l - d j ≠ 0 := sub_ne_zero.mpr hh
    rcases (hd l j).resolve_left hn with h|h
    · simp [h,cis]
    · rw [h,Int.cast_neg,Int.cast_one,neg_one_mul,← cis_star]
      simp [cis]

theorem average (hd : Adjacent d) (j : ι) (z : ι → ℂ)
    (hz : ∀ l, d l = d j → z l = z j) :
    (∑ l, z l) + (∑ l, phases d Real.pi j l * z l) = 2 * mult d j * z j := by
  have he (l : ι) : z l + phases d Real.pi j l * z l =
      if d l = d j then 2*z j else 0 := by
    rw [phases_pi hd]
    split
    · rename_i hh
      rw [hz _ hh]; ring
    · ring
  rw [← Finset.sum_add_distrib]
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mult]
  ring

theorem Columns.out (h : Columns B P Q d u v X) (hd : Adjacent d) (z : ι → ℂ)
    (hz : ∀ j l, d l = d j → z l = z j) :
    B * packet X z = packet X (fun j => I * ((mult d j * u + v : ℝ):ℂ) * z j) := by
  have hz0 := h.action 0 z
  simp only [phases,mul_zero,cis,ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at hz0
  have hpi := h.action Real.pi z
  have ha : Infinity.field B P Q 0 + Infinity.field B P Q Real.pi = B+B := by
    unfold Infinity.field
    rw [← cis_star Real.pi]
    simp only [neg_zero,cis,ofReal_zero,zero_mul,
      Complex.exp_zero,Complex.exp_pi_mul_I,star_neg,star_one,one_smul,neg_smul]
    abel
  have ht := congrArg (fun C => C * packet X z) ha
  rw [add_mul,hz0,hpi,← packet_add,add_mul] at ht
  apply (smul_right_injective A (show (2:ℂ) ≠ 0 by norm_num))
  dsimp only
  rw [two_smul,← ht,← packet_smul]
  congr 1
  funext j
  push_cast
  linear_combination I*u * (average hd j z (hz j))

theorem frame_packet {C : A} (hc : star C = -C) (X : ι → A) (a : ι → ℝ) (z : ι → ℂ)
    (h : ∀ y : ℝ, C * packet X (fun j => cis (a j*y)*z j) =
      packet X (fun j => I*a j * (cis (a j*y)*z j))) (x : ℝ) :
    Infinity.frame C x * packet X z = packet X (fun j => osc (a j) x * z j) := by
  let V := fun y => packet X (fun j => cis (a j*y)*z j)
  have hv (y : ℝ) : HasDerivAt V (C * V y) y := by
    unfold V
    rw [h]
    refine HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => ?_
    exact (((frequency_deriv (a j) y).mul_const (z j)).smul_const (X j)).congr_deriv
      (by rw [mul_assoc])
  have he : V 0 = packet X z := by simp [V,cis]
  exact he ▸ orbit hc hv (Real.log x)

end FourierSchur.TwoGroupsPacket

end
end

-- Holomorphic Boundary
section

/-!
# Regular half-line evolution with skew-adjoint generators

At zero only continuity is assumed. The Gram identity on the open ray
extends to zero by its right-hand limit. Connectedness then upgrades a
one-sided isometry to a unitary even for an infinite-dimensional algebra.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicBoundary
open Set Filter Topology Connection Transport ModeDecomposition

variable {A : Type*} [CStarAlgebra A] {U V G : ℝ → A} {N : A}

theorem gram (hg : ∀ t > 0, star (G t) = -G t)
    (hu : ∀ t > 0, HasDerivAt U (G t * U t) t)
    (hv : ∀ t > 0, HasDerivAt V (G t * V t) t)
    (hU : ContinuousOn U (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (u₀ : U 0 = 1) (v₀ : V 0 = 1) (s : ℝ) (hs : 0 ≤ s) : star (U s) * V s = 1 := by
  rcases hs.eq_or_lt with h|h
  · subst s; rw [u₀,v₀,star_one,one_mul]
  have hlim : Tendsto (fun t => star (U t) * V t) (𝓝[>] 0) (𝓝 (star (U 0) * V 0)) :=
    ((hU.star.mul hV) 0 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  rw [u₀,v₀,star_one,one_mul] at hlim
  have hlim' : Tendsto (fun t => star (U t) * V t) (𝓝[>] 0) (𝓝 (star (U s) * V s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mixed_gram (S:=Ioi 0) isOpen_Ioi isPreconnected_Ioi hg hu hv h ht
  exact tendsto_nhds_unique hlim' hlim

theorem unit (hg : ∀ t > 0, star (G t) = -G t)
    (hu : ∀ t > 0, HasDerivAt U (G t * U t) t)
    (hU : ContinuousOn U (Ici 0)) (u₀ : U 0 = 1)
    (s : ℝ) (hs : 0 ≤ s) : U s ∈ unitary A := by
  have h := gram hg hu hu hU hU u₀ u₀
  refine Unitary.mem_iff.mpr ⟨h s hs,?_⟩
  refine prefix_identity (s:=Ici 0) isPreconnected_Ici (fun r => U r * star (U r))
    (hU.mul hU.star) ?_ (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hs ?_
  · intro r hr
    rw [mul_assoc, ← mul_assoc (star (U r)), h r hr, one_mul]
  · simp [u₀]

theorem unique (hg : ∀ t > 0, star (G t) = -G t)
    (hu : ∀ t > 0, HasDerivAt U (G t * U t) t)
    (hv : ∀ t > 0, HasDerivAt V (G t * V t) t)
    (hU : ContinuousOn U (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (u₀ : U 0 = 1) (v₀ : V 0 = 1)
    (s : ℝ) (hs : 0 ≤ s) : U s = V s := by
  have hm := gram hg hu hv hU hV u₀ v₀ s hs
  have hi := (Unitary.mem_iff.mp (unit hg hu hU u₀ s hs)).2
  calc
    U s = U s * (star (U s) * V s) := by rw [hm,mul_one]
    _ = V s := by rw [← mul_assoc,hi,one_mul]

theorem rotation_star (hN : IsSelfAdjoint N) (s : ℝ) :
    star (rotation N s) = rotation N (-s) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [rotation,rotation,NormedSpace.star_exp]
  simp [star_smul,hN.star_eq]

theorem rotation_inv (hN : IsSelfAdjoint N) (s : ℝ) :
    rotation N (-s) * rotation N s = 1 := by
  rw [← rotation_star hN s]
  exact (Unitary.mem_iff.mp (rotation_unitary N hN s)).1

theorem rotation_continuous (N : A) : Continuous (rotation N) :=
  continuous_iff_continuousAt.mpr (fun s => (rotation_deriv N s).continuousAt)

theorem rotation_left (N : A) (s : ℝ) :
    HasDerivAt (rotation N) ((Complex.I • N) * rotation N s) s := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine (rotation_deriv N s).congr_deriv ?_
  exact (((Commute.refl N).smul_left (s * Complex.I : ℂ)).smul_right Complex.I).exp_left.eq

theorem turn_norm (hN : IsSelfAdjoint N) (x : A) (s : ℝ) :
    ‖rotation N s * x * rotation N (-s)‖ = ‖x‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (rotation_unitary _ hN _),
    CStarRing.norm_mem_unitary_mul _ (rotation_unitary _ hN _)]

theorem turn_skew (hN : IsSelfAdjoint N) (x : A) (hx : star x = -x) (s : ℝ) :
    star (rotation N s * x * rotation N (-s)) = -(rotation N s * x * rotation N (-s)) := by
  rw [star_mul,star_mul,rotation_star hN,rotation_star hN,hx,neg_neg,neg_mul,mul_neg,mul_assoc]

end FourierSchur.HolomorphicBoundary

end
end

-- Holomorphic Limit
section

/-!
# Exponentially accurate endpoint corrections in Lemma F.4

Logarithmic distance s tends to infinity at either kind of endpoint. A
derivative bound C exp(−s) gives convergence uniformly in the complex
coupling z. It is enough to bound the corrected solution at one finite s.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicLimit

open Set Filter Topology FourierSchur.Transport FourierSchur.PhaseLog
open scoped ComplexConjugate

variable {A : Type*} [CStarAlgebra A] {K C D : ℝ}

structure Bounded (K C : ℝ) (F : ℂ → A) : Prop where
  diff : DifferentiableOn ℂ F (Ω K)
  bound : ∀ z ∈ Ω K, ‖F z‖ ≤ Real.exp C

theorem Bounded.mono {F : ℂ → A} (hf : Bounded K C F) (h : C ≤ D) : Bounded K D F :=
  ⟨hf.diff,fun z hz => (hf.bound z hz).trans (Real.exp_le_exp.mpr h)⟩

theorem Bounded.mul {F G : ℂ → A} (hf : Bounded K C F) (hg : Bounded K D G) :
    Bounded K (C+D) (fun z => F z * G z) := by
  refine ⟨hf.diff.mul hg.diff,fun z hz => ?_⟩
  rw [Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul (hf.bound z hz) (hg.bound z hz)
    (norm_nonneg _) (Real.exp_pos C).le)

theorem Bounded.reflection {F : ℂ → A} (hf : Bounded K C F) :
    Bounded K C (fun z => star (F (conj z))) := by
  constructor
  · intro z hz
    have hd := hf.diff.differentiableAt ((omega_open K).mem_nhds (omega_conj hz))
    exact (differentiableAt_star_conj_iff.mpr hd).differentiableWithinAt
  intro z hz
  rw [norm_star]
  exact hf.bound _ (omega_conj hz)

theorem omega_norm {z : ℂ} (hK : 2 ≤ K) (hz : z ∈ Ω K) : ‖z‖ ≤ 2 := by
  rcases hz with ⟨hz,_⟩|hz
  · exact hz.le
  · exact hz.le.trans ((div_le_iff₀ (by linarith : 0 < 8*K)).mpr (by linarith))

structure FastLimit (K C : ℝ) (U : ℝ → ℂ → A) : Prop where
  diff : ∀ s > 0, DifferentiableOn ℂ (U s) (Ω K)
  start : ∀ z ∈ Ω K, ‖U 1 z‖ ≤ Real.exp C
  decay : ∀ z ∈ Ω K, ∀ s > 0, ∃ v, HasDerivAt (fun r => U r z) v s ∧
    ‖v‖ ≤ Real.exp C * Real.exp (-s)

theorem FastLimit.point {U : ℝ → ℂ → A} (hu : FastLimit K C U) {z : ℂ}
    (hz : z ∈ Ω K) :
    ∃ u : A, ‖u‖ ≤ Real.exp (C+1) ∧
      ∀ s ≥ 1, ‖U s z - u‖ ≤ Real.exp C * Real.exp (-s) := by
  let f := fun t : ℝ => U (-Real.log t) z
  have hd (t : ℝ) (ht : t ∈ Ioc 0 (Real.exp (-1))) :
      DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ Real.exp C := by
    have hs : 0 < -Real.log t := by
      linarith [(Real.log_le_iff_le_exp ht.1).mpr ht.2]
    obtain ⟨v,hv,hb⟩ := hu.decay z hz _ hs
    have he : HasDerivAt f (-(t⁻¹) • v) t :=
      HasDerivAt.scomp (g₁ := fun r => U r z) t hv (Real.hasDerivAt_log ht.1.ne').neg
    rw [neg_neg, Real.exp_log ht.1] at hb
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv,norm_smul,Real.norm_eq_abs,abs_neg,abs_inv,abs_of_pos ht.1,
      inv_mul_le_iff₀ ht.1,mul_comm]
    exact hb
  obtain ⟨u,_,_,herr⟩ := finite_endpoint (isClosed_univ (X:=A)) (Real.exp_pos (-1))
    (Real.exp_pos C).le f (fun _ _ => trivial) (fun t ht => (hd t ht).1)
    (fun t ht => (hd t ht).2)
  have h (s : ℝ) (hs : 1 ≤ s) : ‖U s z - u‖ ≤ Real.exp C * Real.exp (-s) := by
    simpa only [f,Real.log_exp,neg_neg] using herr (Real.exp (-s))
      ⟨Real.exp_pos _,Real.exp_le_exp.mpr (by linarith)⟩
  refine ⟨u,?_,h⟩
  have h₁ := h 1 le_rfl
  have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h₃ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h₄ := norm_sub_norm_le (U 1 z) u
  have h₅ := norm_sub_norm_le u (U 1 z)
  rw [norm_sub_rev] at h₅
  rw [Real.exp_add]
  nlinarith [hu.start z hz, Real.exp_pos C]

theorem FastLimit.exists_limit {U : ℝ → ℂ → A} (hu : FastLimit K C U) :
    ∃ F : ℂ → A, Bounded K (C+1) F ∧
      ∀ z ∈ Ω K, Tendsto (fun s => U s z) atTop (𝓝 (F z)) := by
  classical
  choose! F hf he using fun z (hz : z ∈ Ω K) => hu.point hz
  have ht : TendstoUniformlyOn U F atTop (Ω K) := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    have hx : Tendsto (fun s => Real.exp C * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=Real.exp C)).mul Real.tendsto_exp_neg_atTop_nhds_zero
    filter_upwards [eventually_ge_atTop (1:ℝ), hx.eventually (gt_mem_nhds hε)] with s hs h
    intro z hz
    rw [dist_comm,dist_eq_norm]
    exact (he z hz s hs).trans_lt h
  have hd := ht.tendstoLocallyUniformlyOn.differentiableOn
    ((eventually_gt_atTop (0:ℝ)).mono hu.diff) (omega_open K)
  exact ⟨F,⟨hd,hf⟩,fun z hz => ht.tendsto_at hz⟩

end FourierSchur.HolomorphicLimit

end
end

-- Twist Sites Algebra
section

/-! # Lemma F.2. Infinitesimal braid and charge relations on mixed words -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open FourierSchur.Collective (bracket bracket_sum_left bracket_mul_right UnitsLaw Independent)
open FourierSchur.SiteConnection FourierSchur.HilbertConnection FourierSchur.MixedConnection
open FourierSchur.Connection Finset

variable {R α : Type*} [CStarAlgebra R] [DecidableEq α]

theorem diag_term {F G : α → α → R} (hf : UnitsLaw F) (hg : UnitsLaw G)
    (hc : Independent F G) (i j u v : α) :
    bracket (F u v * G v u) (F i j + G i j) =
      ((if v = i then F u j * G v u else 0) - (if j = u then F i v * G v u else 0)) +
      ((if u = i then F u v * G v j else 0) - (if j = v then F u v * G i u else 0)) := by
  have h₁ : bracket (F u v) (F i j + G i j) = bracket (F u v) (F i j) := by
    rw [bracket,bracket,mul_add,add_mul,(hc u v i j).eq]
    abel
  have h₂ : bracket (G v u) (F i j + G i j) = bracket (G v u) (G i j) := by
    rw [bracket,bracket,mul_add,add_mul,(hc i j v u).eq]
    abel
  rw [bracket_mul_right,h₁,h₂,hf,hg,sub_mul,mul_sub]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero]

theorem matrix_invariant {F G : α → α → R} (hf : UnitsLaw F) (hg : UnitsLaw G)
    (hc : Independent F G) (I : Finset α) (i j : α) (hij : i ∈ I ↔ j ∈ I) :
    Commute (omega F G I) (F i j + G i j) := by
  apply sub_eq_zero.mp
  change bracket (omega F G I) (F i j + G i j) = 0
  simp only [omega,bracket_sum_left,diag_term hf hg hc,sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f := fun u v => if j = u then F i v * G v u else 0),
    sum_comm (f := fun u v => if u = i then F u v * G v j else 0)]
  by_cases hi : i ∈ I
  · simp [hi,hij.mp hi]
  · simp [hi,mt hij.mpr hi]

omit [DecidableEq α] in
theorem omega_symm {F G : α → α → R} (hc : Independent F G) (I : Finset α) :
    omega F G I = omega G F I := by
  rw [omega,omega,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (hc j i i j).eq

omit [DecidableEq α] in
theorem omega_other {F G H : α → α → R} (hfh : Independent F H) (hgh : Independent G H)
    (I : Finset α) (i j : α) : Commute (omega F G I) (H i j) := by
  unfold omega
  refine Commute.sum_left _ _ _ fun u _ => Commute.sum_left _ _ _ fun v _ => ?_
  exact (hfh u v i j).mul_left (hgh v u i j)

variable {S : Type*} [Fintype S] [Fintype α] [DecidableEq S] (d : S → Bool)

def pole (A B : Finset S) (I : Finset α) (h : ℝ) : Op (Space S α) :=
  residue h (coupling d A B I)

theorem letters {I J : Finset α} (hIJ : Disjoint I J) (A B : Finset S)
    {i j u v : α} (hi : i ∈ I) (hj : j ∈ I) (hu : u ∈ J) (hv : v ∈ J) :
    Commute (block d A i j) (block d B u v) := by
  unfold block
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
  by_cases h : a = b
  · subst b
    have hju : j ≠ u := by rintro rfl; exact disjoint_left.mp hIJ hj hu
    have hvi : v ≠ i := by rintro rfl; exact disjoint_left.mp hIJ hi hv
    apply sub_eq_zero.mp
    change bracket (oriented d a i j) (oriented d a u v) = 0
    rw [oriented_law d a,if_neg hju,if_neg hvi,sub_self]
  · exact oriented_commute d h i j u v

theorem pole_disjoint {I J : Finset α} (hIJ : Disjoint I J)
    (A B D E : Finset S) (h k : ℝ) :
    Commute (pole d A B I h) (pole d D E J k) := by
  unfold pole residue coupling omega
  refine Commute.smul_left (Commute.smul_left (Commute.smul_right
    (Commute.smul_right ?_ _) _) _) _
  refine Commute.sum_left _ _ _ fun i hi => Commute.sum_left _ _ _ fun j hj =>
    Commute.sum_right _ _ _ fun u hu => Commute.sum_right _ _ _ fun v hv => ?_
  exact ((letters d hIJ A D hi hj hu hv).mul_right
    (letters d hIJ A E hi hj hv hu)).mul_left
      ((letters d hIJ B D hj hi hu hv).mul_right (letters d hIJ B E hj hi hv hu))

variable {A B D : Finset S}

theorem pole_union_left (hab : Disjoint A B) (D : Finset S) (I : Finset α) (h : ℝ) :
    pole d (A ∪ B) D I h = pole d A D I h + pole d B D I h := by
  simp only [pole,residue,coupling,omega,block,sum_union hab,add_mul,sum_add_distrib,smul_add]

theorem pole_union_right (hbd : Disjoint B D) (A : Finset S) (I : Finset α) (h : ℝ) :
    pole d A (B ∪ D) I h = pole d A B I h + pole d A D I h := by
  simp only [pole,residue,coupling,omega,block,sum_union hbd,mul_add,sum_add_distrib,smul_add]

theorem number_union (hab : Disjoint A B) (J : Finset α) :
    numberOp d (A ∪ B) J = numberOp d A J + numberOp d B J := by
  simp only [numberOp,SiteConnection.count,block,sum_union hab,sum_add_distrib]

theorem number_commute (hab : Disjoint A B) (J : Finset α) :
    Commute (numberOp d A J) (numberOp d B J) := by
  unfold numberOp SiteConnection.count
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
    block_commute d hab i i j j

theorem number_total (hab : Disjoint A B) (I J : Finset α) (h : ℝ) :
    Commute (numberOp d A J + numberOp d B J) (pole d A B I h) := by
  unfold numberOp SiteConnection.count pole residue coupling
  rw [← sum_add_distrib]
  refine Commute.smul_right (Commute.smul_right (Commute.sum_left _ _ _ fun i _ => ?_) _) _
  exact (matrix_invariant (block_law d A) (block_law d B) (block_commute d hab)
    I i i Iff.rfl).symm

theorem untouched (had : Disjoint A D) (hbd : Disjoint B D) (I J : Finset α) (h : ℝ) :
    Commute (numberOp d D J) (pole d A B I h) := by
  unfold numberOp SiteConnection.count pole residue coupling
  refine Commute.smul_right (Commute.smul_right (Commute.sum_left _ _ _ fun i _ => ?_) _) _
  exact (omega_other (block_commute d had) (block_commute d hbd) I i i).symm

theorem pole_symm (hab : Disjoint A B) (I : Finset α) (h : ℝ) :
    pole d A B I h = pole d B A I h :=
  congrArg (residue h) (omega_symm (block_commute d hab) I)

/-- The infinitesimal braid relation holds for the unrotated poles. -/
theorem braid (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (I : Finset α) (h : ℝ) :
    Commute (pole d A B I h) (pole d A D I h + pole d B D I h) := by
  rw [← pole_union_left d hab]
  unfold pole residue coupling
  refine Commute.smul_left (Commute.smul_left (Commute.smul_right
    (Commute.smul_right ?_ _) _) _) _
  unfold omega
  refine Commute.sum_right _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
  have e : block d (A ∪ B) i j = block d A i j + block d B i j := sum_union hab
  rw [e]
  exact (matrix_invariant (block_law d A) (block_law d B) (block_commute d hab)
    I i j (iff_of_true hi hj)).mul_right
      (omega_other (block_commute d had) (block_commute d hbd) I j i)

end FourierSchur.TwistSites

end
end
