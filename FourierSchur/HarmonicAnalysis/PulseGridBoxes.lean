import FourierSchur.HarmonicAnalysis.HermiteState
import Mathlib.MeasureTheory.Integral.Pi
import FourierSchur.HarmonicAnalysis.Oscillator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.RealDeriv
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Matrix.Block
import FourierSchur.HarmonicAnalysis.HaarBound
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import FourierSchur.HarmonicAnalysis.HaarPolyWeight

-- Pulse Grid Boxes
section

/-! # Simultaneous vector-valued encoding of a finite set of axes -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.PulseGrid
open Grid GridOperators Finset MeasureTheory
open scoped Real Classical InnerProductSpace
variable {N : ℕ} [NeZero N] {M : Type} [Fintype M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev SamplesOn (M : Type) (N : ℕ) (V : Type) := Errors.Register (M → ZMod N) V
abbrev Field (M V : Type) [Fintype M] [NormedAddCommGroup V] :=
  Lp V 2 (volume : Measure (M → ℝ))

def cube (z : M → ZMod N) : Set (M → ℝ) :=
  Set.univ.pi fun i => cell (spacing N) (signed (z i))

omit [NeZero N] in
theorem cube_measurable (z : M → ZMod N) : MeasurableSet (cube z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem cube_measure (z : M → ZMod N) :
    volume (cube z) = ENNReal.ofReal (spacing N ^ Fintype.card M) := by
  rw [cube,volume_pi,Measure.pi_pi]
  simp only [cell,Real.volume_Ioc,add_sub_cancel_left,prod_const,card_univ,
    ENNReal.ofReal_pow (spacing_pos N).le]

theorem cube_volume (z : M → ZMod N) :
    volume.real (cube z) = spacing N ^ Fintype.card M := by
  rw [measureReal_def,cube_measure,ENNReal.toReal_ofReal (pow_nonneg (spacing_pos N).le _)]

omit [Fintype M] in
theorem cube_disjoint {z w : M → ZMod N} (h : z ≠ w) : Disjoint (cube z) (cube w) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hs : signed (z i) ≠ signed (w i) := by
    intro he
    apply hi
    simpa only [signed_cast] using congrArg (fun j : ℤ => (j:ZMod N)) he
  exact Set.disjoint_left.mpr fun _ hv hw =>
    Set.disjoint_left.mp (cells_disjoint (spacing_pos N) hs)
      (hv i (Set.mem_univ _)) (hw i (Set.mem_univ _))

def average (f : (M → ℝ) → V) (z : M → ZMod N) : V :=
  ((√(spacing N))⁻¹)^Fintype.card M • ∫ x in cube z, f x

omit [NeZero N] in
theorem avg_ae {f g : (M → ℝ) → V} (he : f =ᵐ[volume] g) (z : M → ZMod N) :
    average f z = average g z := by
  rw [average,average,integral_congr_ae (ae_restrict_of_ae he)]

omit [InnerProductSpace ℂ V] in
theorem on_cube {f : (M → ℝ) → V} (hf : MemLp f 2 volume) (z : M → ZMod N) :
    IntegrableOn f (cube z) := by
  have : IsFiniteMeasure (volume.restrict (cube z)) :=
    ⟨by rw [Measure.restrict_apply_univ,cube_measure]; exact ENNReal.ofReal_lt_top⟩
  exact (hf.restrict _).integrable (by norm_num)

theorem cube_bound {f : (M → ℝ) → V} (hf : MemLp f 2 volume) (z : M → ZMod N) :
    ‖average f z‖^2 ≤ ∫ x in cube z, ‖f x‖^2 := by
  let h := spacing N ^ Fintype.card M
  have hh : 0 < h := pow_pos (spacing_pos N) _
  have hi : Integrable (fun x => ‖f x‖^2) := by
    apply MemLp.integrable_norm_pow (p:=2) _ (by decide)
    simpa using hf
  let A := ∫ x in cube z, ‖f x‖
  have hc : IntegrableOn (fun _ : M → ℝ => A^2) (cube z) :=
    integrableOn_const (by rw [cube_measure]; exact ENNReal.ofReal_ne_top)
  have hu : 0 ≤ ∫ x in cube z, (h^2 * ‖f x‖^2 - (2*h*A) * ‖f x‖) + A^2 := by
    apply integral_nonneg
    intro x
    change 0 ≤ h^2 * ‖f x‖^2 - (2*h*A)*‖f x‖ + A^2
    nlinarith only [sq_nonneg (h*‖f x‖ - A)]
  have hb := (hi.integrableOn (s:=cube z)).const_mul (h^2)
  have hl := (on_cube hf z).norm.const_mul (2*h*A)
  have hd : IntegrableOn (fun x => h^2 * ‖f x‖^2 - (2*h*A)*‖f x‖) (cube z) := hb.sub hl
  rw [integral_add hd hc,integral_sub hb hl,integral_const_mul,integral_const_mul,
    setIntegral_const,smul_eq_mul,cube_volume] at hu
  change 0 ≤ h^2 * (∫ x in cube z, ‖f x‖^2) - (2*h*A)*A + h*A^2 at hu
  have hs := spacing_pos N
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,
    ← pow_mul,Nat.mul_comm,pow_mul,inv_pow,Real.sq_sqrt hs.le,inv_pow,
    inv_mul_le_iff₀ hh]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  apply le_of_mul_le_mul_left _ hh
  change h * A^2 ≤ h * (h * ∫ x in cube z, ‖f x‖^2)
  linarith only [hu]

def averages (N : ℕ) [NeZero N] (f : (M → ℝ) → V) : SamplesOn M N V :=
  WithLp.toLp 2 (average f)

variable [DecidableEq M]

theorem averages_bound (N : ℕ) [NeZero N] {f : (M → ℝ) → V} (hf : MemLp f 2 volume) :
    ‖averages N f‖^2 ≤ ∫ x, ‖f x‖^2 := by
  have hi : Integrable (fun x => ‖f x‖^2) := by
    apply MemLp.integrable_norm_pow (p:=2) _ (by decide)
    simpa using hf
  rw [PiLp.norm_sq_eq_of_L2]
  refine (sum_le_sum (fun z _ => cube_bound hf z)).trans ?_
  rw [← integral_biUnion_finset univ (s:=cube) (fun _ _ => cube_measurable _)
    (fun _ _ _ _ => cube_disjoint) (fun _ _ => hi.integrableOn)]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)

def boxLinear (M : Type) [Fintype M] (N : ℕ) [NeZero N]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Field M V →ₗ[ℂ] SamplesOn M N V where
  toFun u := averages N u
  map_add' u v := by
    ext z
    change average (u+v : Field M V) z = average u z + average v z
    rw [avg_ae (Lp.coeFn_add u v)]
    simp only [average,Pi.add_apply,integral_add (on_cube (Lp.memLp u) z)
      (on_cube (Lp.memLp v) z),smul_add]
  map_smul' c u := by
    ext z
    change average (c • u : Field M V) z = c • average u z
    rw [avg_ae (Lp.coeFn_smul c u)]
    simp only [average,Pi.smul_apply,integral_smul]
    exact smul_comm _ _ _

theorem field_energy (u : Field M V) : (∫ x, ‖u x‖^2) = ‖u‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,integral_ofReal]
  rfl

theorem box_bound (N : ℕ) [NeZero N] (u : Field M V) : ‖boxLinear M N V u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← field_energy]
  exact averages_bound N (Lp.memLp u)

def boxE (M : Type) [Fintype M] [DecidableEq M] (N : ℕ) [NeZero N]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Field M V →L[ℂ] SamplesOn M N V :=
  (boxLinear M N V).mkContinuous 1 (by intro u; rw [one_mul]; exact box_bound N u)

theorem boxE_apply (N : ℕ) [NeZero N] (u : Field M V)
    {f : (M → ℝ) → V} (he : ⇑u =ᵐ[volume] f) (z : M → ZMod N) :
    boxE M N V u z = average f z := avg_ae he z

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Hermite
section

/-! # Appendix E.1 on the individual occupied oscillator levels

The Gaussian times every polynomial is a Schwartz function with
arbitrary Hilbert-space coefficients. The derivative stays within this
class, so the estimate is available on the entire Hermite core.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.PulseGrid
open HermiteState SchwartzMap MeasureTheory
open scoped ContDiff Real
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

inductive GaussianSpan : (ℝ → V) → Prop
  | atom (v : V) : GaussianSpan (fun x => gaussian x • v)
  | add {f g : ℝ → V} : GaussianSpan f → GaussianSpan g → GaussianSpan (fun x => f x + g x)
  | scale (c : ℝ) {f : ℝ → V} : GaussianSpan f → GaussianSpan (fun x => c • f x)
  | coord {f : ℝ → V} : GaussianSpan f → GaussianSpan (fun x => x • f x)

theorem GaussianSpan.smooth {f : ℝ → V} (hf : GaussianSpan f) : ContDiff ℝ ∞ f := by
  induction hf with
  | atom v => unfold gaussian; fun_prop
  | add _ _ h k => exact h.add k
  | scale _ _ h => exact contDiff_const.smul h
  | coord _ h => exact contDiff_id.smul h

theorem GaussianSpan.slope {f : ℝ → V} (hf : GaussianSpan f) : GaussianSpan (deriv f) := by
  induction hf with
  | atom v =>
    have he : deriv (fun x => gaussian x • v) = fun x => (-1:ℝ) • (x • (gaussian x • v)) := by
      funext x
      rw [((derivative_zero x).smul_const v).deriv,mul_smul,neg_smul,neg_one_smul]
    rw [he]
    exact ((GaussianSpan.atom v).coord).scale _
  | @add f g hf hg h k =>
    have he : deriv (fun x => f x + g x) = fun x => deriv f x + deriv g x :=
      funext fun x => ((hf.smooth.differentiable (by simp) x).hasDerivAt.add
        (hg.smooth.differentiable (by simp) x).hasDerivAt).deriv
    rw [he]
    exact h.add k
  | @scale c f hf h =>
    have he : deriv (fun x => c • f x) = fun x => c • deriv f x :=
      funext fun x => ((hf.smooth.differentiable (by simp) x).hasDerivAt.const_smul c).deriv
    rw [he]
    exact h.scale _
  | @coord f hf h =>
    have he : deriv (fun x => x • f x) = fun x => f x + x • deriv f x := by
      funext x
      have hv := (hasDerivAt_id' x).smul (hf.smooth.differentiable (by simp) x).hasDerivAt
      simpa only [one_smul, add_comm] using! hv.deriv
    rw [he]
    exact hf.add h.coord

theorem gaussian_decay (k : ℕ) (x : ℝ) :
    |x|^k * |gaussian x| ≤ k.factorial * (Real.exp 1 * Real.pi ^ (-(1:ℝ)/4)) := by
  have hx := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp |x| (abs_nonneg _) k)
  have hc : |x| + -(x^2)/2 ≤ 1 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  unfold gaussian
  rw [abs_of_pos (by positivity : 0 < Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(x ^ 2)/2))]
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ Real.pi ^ (-(1:ℝ)/4) *
    Real.exp (-(x^2)/2))).trans ?_
  calc
    _ = k.factorial * (Real.exp (|x| + -(x^2)/2) * Real.pi ^ (-(1:ℝ)/4)) := by
      rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hc) (by positivity)) (by positivity)

theorem GaussianSpan.bound {f : ℝ → V} (hf : GaussianSpan f) (k : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖^k * ‖f x‖ ≤ C := by
  induction hf generalizing k with
  | atom v =>
    refine ⟨k.factorial * (Real.exp 1 * Real.pi ^ (-(1:ℝ)/4)) * ‖v‖,fun x => ?_⟩
    rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gaussian_decay k x) (norm_nonneg _)
  | @add f g _ _ h k' =>
    obtain ⟨C,hC⟩ := h k
    obtain ⟨D,hD⟩ := k' k
    refine ⟨C+D,fun x => ?_⟩
    refine (mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) (by positivity : 0 ≤ ‖x‖^k)).trans ?_
    rw [mul_add]
    exact add_le_add (hC x) (hD x)
  | @scale c f _ h =>
    obtain ⟨C,hC⟩ := h k
    refine ⟨‖c‖ * C,fun x => ?_⟩
    rw [norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  | @coord f _ h =>
    obtain ⟨C,hC⟩ := h (k+1)
    refine ⟨C,fun x => ?_⟩
    rw [norm_smul,← mul_assoc,← pow_succ]
    exact hC x

def GaussianSpan.schwartz {f : ℝ → V} (hf : GaussianSpan f) : 𝓢(ℝ,V) where
  toFun := f
  smooth' := hf.smooth
  decay' k n := by
    have h : GaussianSpan (iteratedDeriv n f) := by
      induction n with
      | zero => simpa using hf
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.slope
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h.bound k

theorem wave_span (n : ℕ) (v : V) : GaussianSpan (fun x => wave n x • v) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact .atom v
    | succ n =>
      have he : (fun x => wave (n+1) x • v) =
          fun x => (√((n:ℝ)+1))⁻¹ •
            (√2 • (x • (wave n x • v)) + (-√(n:ℝ)) • (wave (n-1) x • v)) := by
        funext x
        simp only [smul_smul,← add_smul,neg_mul,← sub_eq_add_neg]
        rw [← mul_assoc,← HermiteState.next,inv_mul_cancel_left₀ (by positivity)]
      rw [he]
      exact GaussianSpan.scale _ (((ih n (by omega)).coord.scale _).add
        ((ih (n-1) (by omega)).scale _))

def level (n : ℕ) (v : V) : 𝓢(ℝ,V) := (wave_span n v).schwartz

theorem level_apply (n : ℕ) (v : V) (x : ℝ) : level n v x = wave n x • v := rfl

end FourierSchur.PulseGrid

end
end

-- Haar Final Trace Tail
section

/-! # H.1. Lower bounds for a traced even power on a common domain

All estimates are for algebraic endomorphisms. In particular they do
not require the matrix of quadratures to be a bounded operator.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HaarTail
open FockUnitary HaarDynamics Finset
open scoped InnerProductSpace
variable {U I : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {A : Module.End ℂ U} {M : ℝ}

/-- Cauchy-Schwarz between neighboring integer powers. -/
theorem neighbors (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ) (x : U) :
    ‖A x‖^2 ≤ ‖x‖ * ‖A (A x)‖ := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),hs]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem lower_step (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    {x : U} (hx : M * ‖x‖ ≤ ‖A x‖) : M * ‖A x‖ ≤ ‖A (A x)‖ := by
  by_cases hz : x = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [← mul_assoc,mul_comm ‖x‖ M]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
    ((sq ‖A x‖).symm.le.trans (neighbors hs x))

theorem lower_power (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    {x : U} (hm : 0 ≤ M) (hx : M * ‖x‖ ≤ ‖A x‖) (L : ℕ) :
    M^L * ‖x‖ ≤ ‖(A^L) x‖ := by
  have hstep (n : ℕ) : M * ‖(A^n) x‖ ≤ ‖A ((A^n) x)‖ := by
    induction n with
    | zero => simpa only [pow_zero,Module.End.one_apply] using hx
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact lower_step hs ih
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ',pow_succ' A,Module.End.mul_apply,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hm).trans (hstep L)

theorem power_pair (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    (L : ℕ) (x y : U) : ⟪(A^L) x,y⟫_ℂ = ⟪x,(A^L) y⟫_ℂ := by
  induction L generalizing y with
  | zero => simp
  | succ L ih =>
    conv_lhs => rw [pow_succ',Module.End.mul_apply,hs,ih]
    rw [pow_succ,Module.End.mul_apply]

theorem square_moment (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    (L : ℕ) (x : U) : ‖(A^L) x‖^2 = (⟪x,(A^(2*L)) x⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),power_pair hs,two_mul,pow_add,Module.End.mul_apply]
  rfl

theorem moment_of_diagonal (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    {x : U} (hm : 0 ≤ M) (hx : M * ‖x‖^2 ≤ ‖⟪x,A x⟫_ℂ‖) (L : ℕ) :
    M^(2*L) * ‖x‖^2 ≤ (⟪x,(A^(2*L)) x⟫_ℂ).re := by
  have he : M * ‖x‖ ≤ ‖A x‖ := by
    by_cases hz : x = 0
    · simp [hz]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    rw [mul_left_comm,← sq]
    exact hx.trans (norm_inner_le_norm _ _)
  rw [← square_moment hs,mul_comm 2 L,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (lower_power hs hm he L) _

variable [Fintype I] [DecidableEq I] {Y : Mat I U}

/-- Entrywise symmetry on the same invariant domain. -/
def Paired (Y : Mat I U) : Prop :=
  ∀ i j x y, ⟪Y i j x,y⟫_ℂ = ⟪x,Y j i y⟫_ℂ

theorem Paired.action (hy : Paired Y) (x y : Multi I U) :
    ⟪act Y x,y⟫_ℂ = ⟪x,act Y y⟫_ℂ := by
  simp only [PiLp.inner_apply,act_apply,sum_inner,inner_sum,hy _ _ _ _]
  rw [sum_comm]

def column (i : I) (x : U) : Multi I U :=
  WithLp.toLp 2 fun j => if j = i then x else 0

omit [InnerProductSpace ℂ U] in
theorem column_norm (i : I) (x : U) : ‖column i x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [column]
  · intro j _ hj
    simp [column,hj]

theorem column_inner (Y : Mat I U) (i : I) (x : U) :
    ⟪column i x,act Y (column i x)⟫_ℂ = ⟪x,Y i i x⟫_ℂ := by
  rw [PiLp.inner_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [act_apply,sum_eq_single_of_mem i (mem_univ _)]
    · simp [column]
    · intro j _ hj
      simp [column,hj]
  · intro j _ hj
    simp [column,hj]

theorem Paired.diagonal (hy : Paired Y) (L : ℕ) (i : I) (x : U) :
    0 ≤ (⟪x,(Y^(2*L)) i i x⟫_ℂ).re := by
  rw [← column_inner, map_pow,← square_moment hy.action]
  exact sq_nonneg _

theorem Paired.trace_lower (hy : Paired Y) (L : ℕ) (i : I) {x : U}
    (hm : 0 ≤ M) (hx : M * ‖x‖^2 ≤ ‖⟪x,Y i i x⟫_ℂ‖) :
    M^(2*L) * ‖x‖^2 ≤ (⟪x,(Y^(2*L)).trace x⟫_ℂ).re := by
  rw [Matrix.trace,LinearMap.sum_apply,inner_sum,Complex.re_sum]
  apply le_trans _ (single_le_sum (f:=fun j => (⟪x,(Y^(2*L)) j j x⟫_ℂ).re)
    (fun j _ => hy.diagonal L j x) (mem_univ i))
  rw [← column_inner Y i] at hx
  rw [← column_inner, map_pow,← column_norm i x]
  exact moment_of_diagonal hy.action hm (by simpa only [column_norm] using hx) L

theorem Paired.average_lower (hy : Paired Y) (L : ℕ) {x : U} {S : Finset I}
    (hs : S.Nonempty) (hm : 0 ≤ M)
    (hx : S.card * (M * ‖x‖^2) ≤ ‖⟪x,(∑ i ∈ S, Y i i) x⟫_ℂ‖) :
    M^(2*L) * ‖x‖^2 ≤ (⟪x,(Y^(2*L)).trace x⟫_ℂ).re := by
  have hi : ∃ i ∈ S, M * ‖x‖^2 ≤ ‖⟪x,Y i i x⟫_ℂ‖ := by
    by_contra! hn
    rw [LinearMap.sum_apply,inner_sum] at hx
    obtain ⟨i,hi⟩ := hs
    have he := (hx.trans (norm_sum_le _ _)).trans_lt
      (sum_lt_sum (fun j hj => (hn j hj).le) ⟨i,hi,hn i hi⟩)
    rw [sum_const,nsmul_eq_mul] at he
    exact (lt_irrefl _ he)
  obtain ⟨i,_,hi⟩ := hi
  exact hy.trace_lower L i hm hi

/-- The absolute value covers the ordinary and contragredient actions.
An entire group may be used, or just one highest-weight coordinate. -/
theorem Paired.sector_lower (hy : Paired Y) (L : ℕ) {x : U} {S : Finset I}
    (hs : S.Nonempty) (hm : 0 ≤ M) {z : ℂ} (hz : S.card * M ≤ ‖z‖)
    (hx : (∑ i ∈ S, Y i i) x = z • x) :
    M^(2*L) * ‖x‖^2 ≤ (⟪x,(Y^(2*L)).trace x⟫_ℂ).re := by
  apply hy.average_lower L hs hm
  rw [hx,inner_smul_right,norm_mul,← mul_assoc]
  exact mul_le_mul hz ((norm_sq_eq_re_inner (𝕜:=ℂ) x).le.trans (Complex.re_le_norm _))
    (sq_nonneg _) (norm_nonneg _)

theorem lower_norm {x y : U} {b : ℝ}
    (hf : b * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) : b * ‖x‖ ≤ ‖y‖ := by
  by_cases hz : x = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [mul_left_comm,← sq]
  exact hf.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))

theorem Paired.sector_norm (hy : Paired Y) (L : ℕ) {x : U} {S : Finset I}
    (hs : S.Nonempty) (hm : 0 ≤ M) {z : ℂ} (hz : S.card * M ≤ ‖z‖)
    (hx : (∑ i ∈ S, Y i i) x = z • x) :
    M^(2*L) * ‖x‖ ≤ ‖(Y^(2*L)).trace x‖ :=
  lower_norm (hy.sector_lower L hs hm hz hx)

theorem Paired.projected_bound (hy : Paired Y) (L : ℕ) {x : U} {S : Finset I}
    (hs : S.Nonempty) (hm : 0 ≤ M) {z : ℂ} (hz : S.card * M ≤ ‖z‖)
    (P : Module.End ℂ U) (hc : ∀ y, ‖P y‖ ≤ ‖y‖) (hp : Commute P (Y^(2*L)).trace)
    (hx : (∑ i ∈ S, Y i i) (P x) = z • P x) :
    M^(2*L) * ‖P x‖ ≤ ‖(Y^(2*L)).trace x‖ := by
  apply (hy.sector_norm L hs hm hz hx).trans
  rw [← Module.End.mul_apply,← hp.eq,Module.End.mul_apply]
  exact hc _

end FourierSchur.HaarTail

end
end

-- Pulse Grid Split
section

/-! # Factoring the simultaneous sampling map at a specified axis -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.PulseGrid
open Grid GridOperators Finset MeasureTheory
open scoped Real Classical InnerProductSpace
variable {N : ℕ} [NeZero N] {M : Type} [Fintype M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [DecidableEq M]
abbrev Off {M : Type} (m : M) := {i : M // i ≠ m}

omit [Fintype M] in
def join (m : M) {B : Type} (x : B) (u : Off m → B) : M → B :=
  (Equiv.funSplitAt m B).symm (x,u)

omit [Fintype M] in
theorem join_self (m : M) {B : Type} (x : B) (u : Off m → B) : join m x u m = x :=
  congrArg Prod.fst ((Equiv.funSplitAt m B).apply_symm_apply (x,u))

omit [Fintype M] in
theorem join_off (m : M) {B : Type} (x : B) (u : Off m → B) (i : Off m) :
    join m x u i = u i :=
  congrFun (congrArg Prod.snd ((Equiv.funSplitAt m B).apply_symm_apply (x,u))) i

theorem prod_single {A : Type*} [CommMonoid A] (m : M) (f : M → A) :
    ∏ i, f i = f m * ∏ i : Off m, f i := by
  rw [Fintype.prod_eq_mul_prod_compl m f]
  exact congrArg (f m * ·) (Finset.prod_subtype _ (by simp) f)

def splitPoint (m : M) : (M → ℝ) ≃ᵐ ℝ × (Off m → ℝ) where
  toEquiv := Equiv.funSplitAt m ℝ
  measurable_toFun := (measurable_pi_apply m).prodMk (measurable_pi_lambda _ fun i =>
    measurable_pi_apply i.val)
  measurable_invFun := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i = m
    · subst i
      change Measurable (fun u : ℝ × (Off m → ℝ) => join m u.1 u.2 m)
      simp only [join_self]
      exact measurable_fst
    · have hh : (fun u : ℝ × (Off m → ℝ) => join m u.1 u.2 i) =
          (fun u => u.2 ⟨i,h⟩) := funext fun u => join_off m u.1 u.2 ⟨i,h⟩
      change Measurable (fun u : ℝ × (Off m → ℝ) => join m u.1 u.2 i)
      rw [hh]
      exact (measurable_pi_apply (⟨i,h⟩ : Off m)).comp measurable_snd

omit [Fintype M] in
theorem preimage_product (m : M) (s : M → Set ℝ) :
    (splitPoint m).symm ⁻¹' (Set.univ.pi s) =
      s m ×ˢ (Set.univ.pi fun i : Off m => s i) := by
  ext ⟨x,u⟩
  simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
  change (∀ i, join m x u i ∈ s i) ↔ x ∈ s m ∧ ∀ i : Off m, u i ∈ s i
  constructor
  · intro h
    exact ⟨by rw [← join_self m x u];exact h m, fun i => by rw [← join_off m x u i];exact h i⟩
  · rintro ⟨h,e⟩ i
    by_cases hi : i = m
    · subst i; rwa [join_self]
    · simpa only [join_off] using (show join m x u (⟨i,hi⟩ : Off m) ∈ s i by
        rw [join_off];exact e ⟨i,hi⟩)

theorem join_preserving (m : M) :
    MeasurePreserving (splitPoint m).symm (volume.prod volume) volume := by
  refine ⟨(splitPoint m).symm.measurable,?_⟩
  rw [volume_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [(splitPoint m).symm.map_apply,preimage_product,Measure.prod_prod,
    Measure.pi_pi,prod_single m]

theorem average_split [CompleteSpace V] (m : M) (z : M → ZMod N)
    {f : (M → ℝ) → V} (hf : MemLp f 2 volume) :
    average f z = encode (spacing N)
      (fun x => average (fun u => f (join m x u)) (fun i : Off m => z i)) (signed (z m)) := by
  have hp := join_preserving m
  have he := (splitPoint m).symm.measurableEmbedding
  have hi := ((hp.restrict_preimage_emb he (cube z)).integrable_comp_emb he).mpr (on_cube hf z)
  have hs := hp.setIntegral_preimage_emb he f (cube z)
  unfold cube at hs hi
  rw [preimage_product] at hs hi
  rw [setIntegral_prod (fun x => f ((splitPoint m).symm x)) hi] at hs
  have hc : Fintype.card M = Fintype.card (Off m) + 1 := by
    simpa only [sum_const,card_univ,smul_eq_mul,mul_one,Nat.add_comm] using
      (show (∑ _i : M, (1:ℕ)) = 1 + ∑ _i : Off m, (1:ℕ) from by
        rw [Fintype.sum_eq_add_sum_compl m (fun _ => 1)]
        exact congrArg (1 + ·) (Finset.sum_subtype _ (by simp) (fun _ => 1)))
  rw [average,encode,cube,← hs,hc,pow_succ',mul_smul]
  simp only [average,cube,integral_smul]
  rfl

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Fourier
section

/-! # The phase of the radian Fourier transform on the Hermite basis -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.PulseGrid
open HermiteState SchwartzMap MeasureTheory
open scoped ContDiff Real
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Errors
variable [CompleteSpace V]

theorem radian_vacuum_zero (v : V) :
    radianFourier V (level 0 v) 0 = (π ^ (-(1:ℝ)/4)) • v := by
  have hg : (∫ x : ℝ, Real.exp (-(x^2)/2)) = √(2*π) := by
    convert integral_gaussian (1/2) using 2
    · congr 1
      funext x
      ring
    · ring
  rw [radian_integral]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,level_apply,
    wave_zero,gaussian,integral_smul_const,integral_const_mul,hg,smul_smul]
  rw [mul_comm (π ^ _),inv_mul_cancel_left₀ (by positivity)]

theorem radian_vacuum (v : V) : radianFourier V (level 0 v) = level 0 v := by
  have hd : derivCLM ℂ V (level 0 v) = -coordinate (level 0 v) := by
    ext x
    rw [neg_apply,coordinate_apply,level_apply,wave_zero]
    change deriv (fun t => gaussian t • v) x = _
    rw [((derivative_zero x).smul_const v).deriv,mul_smul,neg_smul]
  let F := radianFourier V (level 0 v)
  have hF (x : ℝ) : HasDerivAt F ((-x) • F x) x := by
    have hd' := radian_of_derivative (level 0 v) x
    rw [hd,map_neg,neg_apply,neg_eq_iff_eq_neg] at hd'
    have h := (F.differentiable x).hasDerivAt
    convert h using 1
    unfold F
    rw [derivative_of_radian,hd',smul_neg,smul_smul,neg_mul,← mul_assoc,
      Complex.I_mul_I,neg_one_mul,neg_neg,Complex.coe_smul,neg_smul]
  have he (x : ℝ) : HasDerivAt (fun t => Real.exp (t^2/2) • F t) 0 x := by
    have ht : HasDerivAt (fun t => t^2/2) x x := by
      convert! ((hasDerivAt_id' x).pow 2).div_const 2 using 1
      ring
    have hu := ht.exp.smul (hF x)
    convert! hu using 1
    simp only [neg_smul,smul_neg,smul_smul,neg_add_cancel]
  ext x
  have hc := isOpen_univ.is_const_of_deriv_eq_zero (f:=fun t => Real.exp (t^2/2) • F t)
    isPreconnected_univ (fun s _ => (he s).differentiableAt.differentiableWithinAt)
    (fun s _ => (he s).deriv) (Set.mem_univ x) (Set.mem_univ 0)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,Real.exp_zero,one_smul,
    F,radian_vacuum_zero] at hc
  rw [level_apply,wave_zero,gaussian,show -(x^2)/2 = -(x^2/2) by ring,Real.exp_neg,mul_comm,mul_smul,← hc,
    inv_smul_smul₀ (Real.exp_pos _).ne']

omit [CompleteSpace V] in
theorem ladder (n : ℕ) (v : V) :
    ((√2 * √((n:ℝ)+1):ℝ) : ℂ) • level (n+1) v =
      coordinate (level n v) - derivCLM ℂ V (level n v) := by
  ext x
  rw [smul_apply,sub_apply,coordinate_apply,level_apply,level_apply,Complex.coe_smul]
  change _ = _ - deriv (fun t => wave n t • v) x
  rw [((HermiteState.derivative n x).smul_const v).deriv,smul_smul,smul_smul,← sub_smul]
  congr 1
  rw [mul_assoc,HermiteState.next]
  linear_combination (x * wave n x) * (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2))

theorem radian_level (n : ℕ) (v : V) :
    radianFourier V (level n v) = (-Complex.I)^n • level n v := by
  induction n with
  | zero => simp [radian_vacuum]
  | succ n ih =>
    apply smul_right_injective (M:=𝓢(ℝ,V))
      (show ((√2 * √((n:ℝ)+1):ℝ) : ℂ) ≠ 0 by exact_mod_cast (by positivity : √2 * √((n:ℝ)+1) ≠ 0))
    dsimp only
    rw [← map_smul,ladder,smul_comm _ ((-Complex.I)^_),ladder,map_sub]
    ext x
    have hd := derivative_of_radian (level n v) x
    rw [ih] at hd
    change derivCLM ℂ V ((-Complex.I)^n • level n v) x = _ at hd
    rw [map_smul,smul_apply] at hd
    rw [sub_apply,radian_of_derivative,ih,smul_apply,smul_apply,sub_apply,coordinate_apply]
    rw [show radianFourier V (coordinate (level n v)) x =
      Complex.I • ((-Complex.I)^n • derivCLM ℂ V (level n v) x) by
      rw [hd,smul_smul];simp]
    rw [smul_sub,← Complex.coe_smul x,pow_succ]
    simp only [smul_smul]
    rw [show Complex.I * (-Complex.I)^n = -((-Complex.I)^n * -Complex.I) by ring,
        show Complex.I * x * (-Complex.I)^n = -((-Complex.I)^n * -Complex.I * x) by ring]
    simp only [neg_smul]
    abel

end FourierSchur.PulseGrid

end
end

-- Fock Coordinate
section

/-! # Coordinate form of the oscillator generators
The wavefunction of any finite superposition is differentiable along each
coordinate. Multiplication by the coordinate and −i∂ give the exact actions
of the Fock operators on that domain.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockCoordinate

open FourierSchur.HermiteState FourierSchur.Fock
open FourierSchur.Oscillator FourierSchur.FockFields
open scoped Real Classical

variable {X M : Type*} [Fintype M]

def readout (x : X) (q : M → ℝ) : Vec (Joint X M) →ₗ[ℂ] ℂ :=
  Finsupp.lift ℂ ℂ _ (fun z => if x = z.1 then ∏ i, (wave (z.2 i) (q i) : ℂ) else 0)

theorem readout_basis (x y : X) (q : M → ℝ) (n : M → ℕ) :
    readout x q (basis (y,n)) = if x = y then ∏ i, (wave (n i) (q i) : ℂ) else 0 := by
  simp [readout, basis]

/-- The zero occupation wavefunction is the product Gaussian of §7.1. -/
theorem vacuum_wave (x : X) (q : M → ℝ) :
    readout x q (basis (x,0)) =
      ∏ i, ((Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(q i ^ 2)/2) : ℝ) : ℂ) := by
  simp [readout_basis, wave_zero, gaussian]

variable [DecidableEq M]

def rest (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) : ℂ :=
  if x = y then ∏ i ∈ Finset.univ.erase m, (wave (n i) (q i) : ℂ) else 0

theorem separate (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) (t : ℝ) (l : ℕ) :
    readout x (Function.update q m t) (basis (y,Function.update n m l)) =
      (wave l t : ℂ) * rest x y q n m := by
  rw [readout_basis, rest]
  by_cases h : x = y
  · rw [if_pos h, if_pos h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
      Function.update_self, Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · rw [if_neg h, if_neg h, mul_zero]

theorem separate_mode (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) (t : ℝ) :
    readout x (Function.update q m t) (basis (y,n)) =
      (wave (n m) t : ℂ) * rest x y q n m := by
  simpa using separate x y q n m t (n m)

theorem separate_level (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) (l : ℕ) :
    readout x q (basis (y,Function.update n m l)) =
      (wave l (q m) : ℂ) * rest x y q n m := by
  simpa using separate x y q n m (q m) l

theorem position_basis (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) :
    readout x q (act (position m) (basis (y,n))) = (q m : ℂ) * readout x q (basis (y,n)) := by
  have hc : readout x q (basis (y,n)) = (wave (n m) (q m) : ℂ) * rest x y q n m :=
    by simpa using separate_mode x y q n m (q m)
  have he := congrArg Complex.ofReal (position_identity (n m) (q m))
  push_cast at he
  simp only [position, act_smul, act_add, create_basis, annihilate_basis, up, down,
    map_smul, map_add, smul_eq_mul, separate_level, hc, normFactor, Nat.cast_one, mul_one]
  rw [← mul_assoc (q m : ℂ), ← he]
  ring

theorem momentum_basis (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) :
    HasDerivAt (fun t => readout x (Function.update q m t) (basis (y,n)))
      (Complex.I * readout x q (act (momentum m) (basis (y,n)))) (q m) := by
  simp only [separate_mode]
  have hd := ((derivative (n m) (q m)).ofReal_comp).mul_const (rest x y q n m)
  rw [← momentum_identity] at hd
  push_cast at hd
  convert! hd using 1
  simp only [momentum, act_smul, act_sub, create_basis, annihilate_basis, up, down,
    map_smul, map_sub, smul_eq_mul, separate_level, normFactor, Nat.cast_one, mul_one]
  rw [mul_left_comm Complex.I, ← mul_assoc Complex.I, Complex.I_mul_I]
  ring

theorem position_action (x : X) (q : M → ℝ) (v : Vec (Joint X M)) (m : M) :
    readout x q (act (position m) v) = (q m : ℂ) * readout x q v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, mul_add]
  | single z c =>
    obtain ⟨y,n⟩ := z
    rw [← Finsupp.smul_single_one]
    change readout x q (act (position m) (c • basis (y,n))) = _ * readout x q (c • basis (y,n))
    rw [map_smul, map_smul, map_smul, position_basis, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem partial_derivative (x : X) (q : M → ℝ) (v : Vec (Joint X M)) (m : M) :
    HasDerivAt (fun t => readout x (Function.update q m t) v)
      (Complex.I * readout x q (act (momentum m) v)) (q m) := by
  induction v using Finsupp.induction_linear with
  | zero => simpa using hasDerivAt_const (q m) (0:ℂ)
  | add u v hu hv => simpa only [map_add, mul_add] using! hu.add hv
  | single z c =>
    obtain ⟨y,n⟩ := z
    rw [← Finsupp.smul_single_one]
    simpa only [map_smul, smul_eq_mul, basis, mul_left_comm] using
      (momentum_basis x y q n m).const_mul c

theorem momentum_action (x : X) (q : M → ℝ) (v : Vec (Joint X M)) (m : M) :
    readout x q (act (momentum m) v) =
      -Complex.I * deriv (fun t => readout x (Function.update q m t) v) (q m) := by
  rw [(partial_derivative x q v m).deriv, ← mul_assoc, neg_mul,
    Complex.I_mul_I, neg_neg, one_mul]

end FourierSchur.FockCoordinate

end
end

-- Fock Coupling
section

/-! # The fourfold commutator on the full data and oscillator domain

One Fock mode for each Cartesian coordinate, two families of entries,
and two disjoint finite sets of sites. All sums and substitutions take
place on the algebraic common domain. No occupation truncation is used.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockCoupling

open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields
open FourierSchur.FockWords FourierSchur.Collective
open scoped Real Classical

variable {g r : ℕ} {S : Type*}

abbrev Entry (g r : ℕ) := ((Letters g r) × Fin r) ⊕ (Fin r × (Letters g r))
abbrev Occupation (g r : ℕ) := (Entry g r × Bool) → ℕ
abbrev Data (S : Type*) (g r : ℕ) := S → Letters g r ⊕ Letters g r
abbrev Register (S : Type*) (g r : ℕ) := Data S g r × Occupation g r

/-- Walsh entries. Bits above the binary length of the label contribute zero. -/
def walsh (u v : Fin g) : ℂ :=
  (-1 : ℂ) ^ (∑ j ∈ Finset.range g, if u.val.testBit j && v.val.testBit j then 1 else 0 : ℕ) *
    (↑(√(g : ℝ)) : ℂ)⁻¹

theorem walsh_modulus (u v : Fin g) : star (walsh u v) * walsh u v = (g : ℂ)⁻¹ := by
  have hx (n : ℕ) : (-1:ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  have hs : star (walsh u v) = walsh u v := by simp [walsh]
  rw [hs, walsh, mul_mul_mul_comm, hx, one_mul, ← mul_inv, coeff_square (by positivity)]
  simp

def first (S : Type*) (u : Letters g r) (k : Fin r) : Op (Register S g r) :=
  circular r (Sum.inl (u,k) : Entry g r)

def second (S : Type*) (k : Fin r) (v : Letters g r) : Op (Register S g r) :=
  circular r (Sum.inr (k,v) : Entry g r)

def upper (S : Type*) (u v : Letters g r) : Op (Register S g r) :=
  upperBlock (first S) u v

def lower (S : Type*) (u v : Letters g r) : Op (Register S g r) :=
  lowerBlock walsh (second S) u v

def incoming (S : Type*) (g r : ℕ) : Op (Register S g r) :=
  vacuum (Entry g r × Bool) clean

theorem entry_separation (S : Type*) (u i : Letters g r) (k l m : Fin r) (v : Letters g r) :
    Commute (star (first S u k) * first S i l) (second S m v) := by
  exact (adjoint_commute r (by simp : (Sum.inl (u,k) : Entry g r) ≠ Sum.inr (m,v))).mul_left
    (circular_commute r _ _)

theorem independent_entries (S : Type*) (g r : ℕ) :
    Independent (upper (g := g) (r := r) S) (lower S) := by
  intro u v i j
  rw [upper, lower, upperBlock, lowerBlock]
  split
  · exact (circular_commute r _ _).smul_right _
  · exact Commute.zero_left _

theorem incoming_fixed (S : Type*) (g r : ℕ) :
    P S (Letters g r) (Occupation g r) * incoming S g r = incoming S g r := by
  apply op_ext
  rintro ⟨w,n⟩
  rw [act_mul, incoming, vacuum_basis]
  split
  · next h => exact (P_basis _).trans (if_pos h.1)
  · exact map_zero _

theorem incoming_embed (v : WordSpace S (Letters g r)) :
    act (incoming S g r) (embed (0 : Occupation g r) v) = embed (0 : Occupation g r) v := by
  have he : (act (incoming S g r)).comp (embed (0 : Occupation g r)) =
      embed (0 : Occupation g r) := by
    apply embed_ext
    intro x
    have h : clean ((Sum.inl ∘ x) : Data S g r) := fun a => ⟨x a,rfl⟩
    rw [LinearMap.comp_apply, embed_ket, incoming, vacuum_basis, if_pos ⟨h,rfl⟩]
  exact LinearMap.congr_fun he v

theorem projector_entry (S : Type*) (e : Entry g r) :
    Commute (P S (Letters g r) (Occupation g r)) (circular r e) := by
  apply commutes_circular
  intro b
  apply op_ext
  rintro ⟨w,n⟩
  by_cases hw : clean w <;> simp [act_mul, P_basis, create_basis, hw]

theorem projector_upper (S : Type*) (u v : Letters g r) :
    Commute (P S (Letters g r) (Occupation g r)) (upper S u v) := by
  rw [upper, upperBlock]
  split
  · exact projector_entry S _
  · exact Commute.zero_right _

theorem projector_lower (S : Type*) (u v : Letters g r) :
    Commute (P S (Letters g r) (Occupation g r)) (lower S u v) :=
  (projector_entry S _).smul_right _

variable [DecidableEq S]

theorem word_entry (a : S) (u v : Letters g r ⊕ Letters g r) (e : Entry g r) :
    Commute (wordSite (Occupation g r) a u v) (circular r e) := by
  apply commutes_circular
  intro b
  apply op_ext
  rintro ⟨w,n⟩
  by_cases hw : v = w a <;> simp [act_mul, site_basis, create_basis, hw]

theorem word_upper (a : S) (u v : Letters g r ⊕ Letters g r) (i j : Letters g r) :
    Commute (wordSite (Occupation g r) a u v) (upper S i j) := by
  rw [upper, upperBlock]
  split
  · exact word_entry a u v _
  · exact Commute.zero_right _

theorem word_lower (a : S) (u v : Letters g r ⊕ Letters g r) (i j : Letters g r) :
    Commute (wordSite (Occupation g r) a u v) (lower S i j) :=
  (word_entry a u v _).smul_right _

abbrev Units (S : Type*) (g r : ℕ) :=
  Letters g r ⊕ Letters g r → Letters g r ⊕ Letters g r → Op (Register S g r)

def generator (A : Units S g r) : Op (Register S g r) :=
  pulsePair A (upper S) (lower S)

def interaction (A B : Units S g r) : Op (Register S g r) :=
  hermitianPart (bracket (star (generator A)) (generator B))

omit [DecidableEq S] in
theorem concrete_vacuum (hr : r ≠ 0) (A B : Units S g r)
    (ha : InputBlock A (upper S) (lower S) (P S (Letters g r) (Occupation g r)))
    (hb : InputBlock B (upper S) (lower S) (P S (Letters g r) (Occupation g r)))
    (hab : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl)) :
    interaction A B * incoming S g r = ((g : ℂ) * r)⁻¹ •
      (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl) * incoming S g r) := by
  refine grouped_commutator hr walsh walsh_modulus (first S) (second S) _ (incoming S g r)
    ?_ ?_ ?_ (fun u k i l m v => entry_separation S u i k l m v) A B ha hb hab
    (independent_entries S g r) (P_star _ _ _) (incoming_fixed S g r)
  · intro u k
    exact vacuum_zero clean r (Sum.inl (u,k) : Entry g r)
  · intro u k i l
    simp only [first, incoming, vacuum_pair, Sum.inl.injEq, Prod.mk.injEq]
  · intro k v l j
    simp only [second, incoming, vacuum_pair, Sum.inr.injEq, Prod.mk.injEq]

omit [DecidableEq S] in
theorem concrete_action (hr : r ≠ 0) (A B : Units S g r)
    (ha : InputBlock A (upper S) (lower S) (P S (Letters g r) (Occupation g r)))
    (hb : InputBlock B (upper S) (lower S) (P S (Letters g r) (Occupation g r)))
    (hab : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
    (v : WordSpace S (Letters g r)) :
    act (interaction A B) (embed (0 : Occupation g r) v) = ((g : ℂ) * r)⁻¹ •
      act (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
        (embed (0 : Occupation g r) v) := by
  have h := congrArg (fun Z => act Z (embed (0 : Occupation g r) v))
    (concrete_vacuum hr A B ha hb hab)
  simpa only [act_mul, act_smul, incoming_embed] using h

theorem ordinary_block (s : Finset S) (g r : ℕ) :
    InputBlock (wordUnits (Occupation g r) s) (upper S) (lower S)
      (P S (Letters g r) (Occupation g r)) :=
  word_input s word_upper word_lower (projector_upper S) (projector_lower S)

theorem contragredient_block (s : Finset S) (g r : ℕ) :
    InputBlock (dual (wordUnits (Occupation g r) s)) (upper S) (lower S)
      (P S (Letters g r) (Occupation g r)) :=
  dual_input s word_upper word_lower (projector_upper S) (projector_lower S)

/-- Equation (7.5), defining action on both words. -/
theorem fourfold_swap (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t)
    (v : WordSpace S (Letters g r)) :
    act (interaction (wordUnits (Occupation g r) s) (wordUnits (Occupation g r) t))
        (embed (0 : Occupation g r) v) =
      embed (0 : Occupation g r) (((g : ℂ) * r)⁻¹ • (swapSum (units s) (units t) v)) := by
  have hind := independent_words (I := Letters g r) (Occupation g r) s t hst
  rw [concrete_action hr _ _ (ordinary_block s g r) (ordinary_block t g r)
      (fun _ _ _ _ => hind _ _ _ _) v, swap_embed, map_smul]

/-- Equation (7.5), contragredient action on the second word. -/
theorem fourfold_contraction (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t)
    (v : WordSpace S (Letters g r)) :
    act (interaction (wordUnits (Occupation g r) s) (dual (wordUnits (Occupation g r) t)))
        (embed (0 : Occupation g r) v) =
      embed (0 : Occupation g r) (((g : ℂ) * r)⁻¹ • (-(contractSum (units s) (units t) v))) := by
  have hind := independent_dual_words (I := Letters g r) (Occupation g r) s t hst
  rw [concrete_action hr _ _ (ordinary_block s g r) (contragredient_block t g r)
      (fun _ _ _ _ => hind _ _ _ _) v, contraction_embed, map_smul]

end FourierSchur.FockCoupling

end
end

-- Fock Faithful
section

/-! # Faithfulness of the position representation
A function identically zero is annihilated by all coordinate derivatives.
Lowering the occupation bound then reduces injectivity to the vacuum.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockFaithful

open FourierSchur.HermiteState FourierSchur.Fock FourierSchur.Oscillator
open FourierSchur.FockFields FourierSchur.FockCoordinate
open scoped Real Classical

variable {X M : Type*}

theorem pair_single (x : X) (c : ℂ) (v : Vec X) :
    pairing (c • basis x) v = star c * v x := by
  rw [basis, Finsupp.smul_single_one, pairing, Finsupp.sum_single_index]
  simp

variable [Fintype M] [DecidableEq M]

omit [Fintype M] in
theorem lowered (m : M) (v : Vec (Joint X M)) (x : X) (n : M → ℕ) :
    act (star (create m)) v (x,n) =
      (↑(√((n m : ℝ)+1)) : ℂ) * v (x,up m n) := by
  have h := adjoint_pairing (create m) (basis (x,n)) v
  rw [create_basis, pair_single, show basis (x,n) = (1 : ℂ) • basis (x,n) from (one_smul _ _).symm,
    pair_single] at h
  simpa using h.symm

omit [Fintype M] in
theorem lowering_operator (m : M) :
    star (create (X := X) m) = normFactor 1 • (position m + Complex.I • momentum m) := by
  have h := congrArg star (recover (X := X) m)
  rw [star_smul, normFactor_real, star_sub, position_self, star_smul,
    show star Complex.I = -Complex.I from Complex.conj_I, momentum_self, neg_smul, sub_neg_eq_add] at h
  exact h.symm

theorem lowering_zero (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0) (m : M)
    (x : X) (q : M → ℝ) : readout x q (act (star (create m)) v) = 0 := by
  rw [lowering_operator, act_smul, act_add, act_smul, map_smul, map_add, map_smul,
    position_action, momentum_action, hv]
  simp only [hv]
  simp

omit [DecidableEq M] in
theorem vacuum_nonzero (q : M → ℝ) : (∏ i, (wave 0 (q i) : ℂ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [wave_zero, gaussian]
  exact_mod_cast (by positivity : Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(q i ^ 2)/2) ≠ 0)

omit [DecidableEq M] in
theorem ground_detect (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0)
    (h : ∀ x n, n ≠ 0 → v (x,n) = 0) : v = 0 := by
  apply Finsupp.ext
  rintro ⟨x,n⟩
  by_cases hn : n = 0
  · subst n
    have hx := hv x 0
    rw [readout, Finsupp.lift_apply, Finsupp.sum, Finset.sum_eq_single (x,0)] at hx
    · simp only [if_true, Pi.zero_apply, smul_eq_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_right (vacuum_nonzero (0 : M → ℝ))
    · rintro ⟨y,k⟩ hy hne
      by_cases hxy : x = y
      · subst y
        exact (Finsupp.mem_support_iff.mp hy (h x k (by simpa using hne))).elim
      · simp [hxy]
    · intro hx
      simp [Finsupp.notMem_support_iff.mp hx]
  · exact h x n hn

theorem ground (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0)
    (h : ∀ m, act (star (create m)) v = 0) : v = 0 := by
  apply ground_detect v hv
  intro x n hn
  obtain ⟨m, hm⟩ : ∃ m, n m ≠ 0 := by
    by_contra! e
    exact hn (funext e)
  have he := lowered m v x (down m n)
  rw [h, Finsupp.zero_apply, raise_down m n hm] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_cast; positivity)

theorem occupation_up (m : M) (n : M → ℕ) :
    (∑ i, up m n i) = (∑ i, n i) + 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
    ← Finset.add_sum_erase Finset.univ n (Finset.mem_univ m)]
  have he : (∑ i ∈ Finset.univ.erase m, up m n i) = ∑ i ∈ Finset.univ.erase m, n i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  rw [he, up, Function.update_self]
  omega

omit [DecidableEq M] in
theorem injective_deg (N : ℕ) (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0)
    (hN : ∀ x n, N < ∑ i, n i → v (x,n) = 0) : v = 0 := by
  classical
  induction N generalizing v with
  | zero =>
    apply ground v hv
    intro m
    apply Finsupp.ext
    rintro ⟨x,n⟩
    rw [lowered, hN x (up m n) (by rw [occupation_up]; omega), mul_zero]
    rfl
  | succ N ih =>
    apply ground v hv
    intro m
    apply ih _ (lowering_zero v hv m)
    intro x n hn
    rw [lowered, hN x (up m n) (by rw [occupation_up]; omega), mul_zero]

omit [DecidableEq M] in
theorem faithful (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0) : v = 0 := by
  apply injective_deg (v.support.sup fun z => ∑ i, z.2 i) v hv
  intro x n hn
  by_contra h
  exact hn.not_ge (Finset.le_sup (f := fun z : Joint X M => ∑ i, z.2 i)
    (Finsupp.mem_support_iff.mpr h))

omit [DecidableEq M] in
theorem readout_ext (v w : Vec (Joint X M)) (h : ∀ x q, readout x q v = readout x q w) :
    v = w := by
  exact sub_eq_zero.mp (faithful (v-w) (fun x q => by rw [map_sub, h, sub_self]))

end FourierSchur.FockFaithful

end
end

-- Fock Inner
section

/-! # Tensorization of the oscillator inner product
Factorization of the joint integral is applied only to individual pairs
of basis vectors. The finite sums may then be interchanged with integration.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockInner

open FourierSchur.HermiteState FourierSchur.Fock FourierSchur.Oscillator
open FourierSchur.FockCoordinate MeasureTheory
open scoped Classical

variable {X M : Type*} [Fintype M]

def productWave (n m : M → ℕ) (q : M → ℝ) : ℝ := ∏ i, wave (n i) (q i) * wave (m i) (q i)

theorem product_integrable
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x)) (n m : M → ℕ) :
    Integrable (productWave n m) := by
  exact Integrable.fintype_prod (μ := fun _ : M => volume)
    (f := fun i x => wave (n i) x * wave (m i) x) (fun i => hi _ _)

theorem product_inner
    (ho : ∀ n m, (∫ x, wave n x * wave m x) = if n = m then 1 else 0)
    (n m : M → ℕ) : (∫ q, productWave n m q) = if n = m then 1 else 0 := by
  rw [show (∫ q, productWave n m q) = ∏ i, ∫ t, wave (n i) t * wave (m i) t from
    integral_fintype_prod_volume_eq_prod (E := fun _ : M => ℝ)
      (fun i t => wave (n i) t * wave (m i) t)]
  simp only [ho]
  by_cases h : n = m
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, n i ≠ m i := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem basis_product (x : X) (z w : Joint X M) (q : M → ℝ) :
    star (readout x q (basis z)) * readout x q (basis w) =
      if x = z.1 ∧ x = w.1 then (productWave z.2 w.2 q : ℂ) else 0 := by
  obtain ⟨y,n⟩ := z
  obtain ⟨u,m⟩ := w
  rw [readout_basis, readout_basis]
  by_cases h : x = y ∧ x = u
  · simp only [if_pos h, if_pos h.1, if_pos h.2]
    simp [productWave, Finset.prod_mul_distrib]
  · simp only [if_neg h]
    by_cases hy : x = y
    · rw [if_neg (show x ≠ u from fun hu => h ⟨hy, hu⟩), mul_zero]
    · rw [if_neg hy, star_zero, zero_mul]

theorem basis_integrable
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x)) (x : X) (z w : Joint X M) :
    Integrable (fun q => star (readout x q (basis z)) * readout x q (basis w)) := by
  simp only [basis_product]
  by_cases h : x = z.1 ∧ x = w.1
  · simp only [if_pos h]
    exact (product_integrable hi _ _).ofReal
  · simp only [if_neg h]
    exact integrable_zero _ _ _

theorem basis_inner
    (ho : ∀ n m, (∫ x, wave n x * wave m x) = if n = m then 1 else 0)
    (x : X) (z w : Joint X M) :
    (∫ q, star (readout x q (basis z)) * readout x q (basis w)) =
      if x = z.1 ∧ z = w then 1 else 0 := by
  simp only [basis_product]
  by_cases h : x = z.1 ∧ x = w.1
  · simp only [if_pos h]
    rw [integral_complex_ofReal, product_inner ho, h.1]
    have he : z = w ↔ z.2 = w.2 := by
      exact ⟨congrArg Prod.snd, Prod.ext (h.1.symm.trans h.2)⟩
    simp [he, apply_ite]
  · have hh : ¬ (x = z.1 ∧ z = w) := fun ⟨hz,hw⟩ => h ⟨hz, hw ▸ hz⟩
    simp [h, hh]

theorem expand_readout (x : X) (v : Vec (Joint X M)) (q : M → ℝ) :
    readout x q v = ∑ z ∈ v.support, v z * readout x q (basis z) := by
  rw [readout, Finsupp.lift_apply, Finsupp.sum]
  simp only [basis, Finsupp.lift_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun z _ => by simp

theorem column_integrable
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x))
    (x : X) (z : Joint X M) (w : Vec (Joint X M)) :
    Integrable (fun q => star (readout x q (basis z)) * readout x q w) := by
  simp only [expand_readout x w, Finset.mul_sum]
  refine integrable_finsetSum _ fun u _ => ?_
  simp_rw [mul_left_comm _ (w u)]
  exact (basis_integrable hi x z u).const_mul _

theorem column_inner
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x))
    (ho : ∀ n m, (∫ x, wave n x * wave m x) = if n = m then 1 else 0)
    (x : X) (z : Joint X M) (w : Vec (Joint X M)) :
    (∫ q, star (readout x q (basis z)) * readout x q w) =
      if x = z.1 then w z else 0 := by
  simp only [expand_readout x w, Finset.mul_sum]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single z]
    · simp_rw [mul_left_comm _ (w z)]
      rw [integral_const_mul, basis_inner ho]
      simp [mul_ite]
    · intro u _ hne
      simp_rw [mul_left_comm _ (w u)]
      rw [integral_const_mul, basis_inner ho]
      simp [Ne.symm hne]
    · intro hz
      simp [Finsupp.notMem_support_iff.mp hz]
  · intro u _
    simp_rw [mul_left_comm _ (w u)]
    exact (basis_integrable hi x z u).const_mul _

theorem joint_inner [Fintype X]
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x))
    (ho : ∀ n m, (∫ x, wave n x * wave m x) = if n = m then 1 else 0)
    (v w : Vec (Joint X M)) :
    (∑ x, ∫ q, star (readout x q v) * readout x q w) = pairing v w := by
  have he (x : X) : (∫ q, star (readout x q v) * readout x q w) =
      ∑ z ∈ v.support, star (v z) * (if x = z.1 then w z else 0) := by
    simp only [expand_readout x v, star_sum, star_mul, Finset.sum_mul]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun z _ => ?_
      simp_rw [mul_comm _ (star (v z)), mul_assoc (star (v z))]
      rw [integral_const_mul, column_inner hi ho]
    · intro z _
      simp_rw [mul_comm _ (star (v z)), mul_assoc (star (v z))]
      exact (column_integrable hi x z w).const_mul _
  simp only [he]
  rw [Finset.sum_comm]
  simp [pairing, Finsupp.sum]

open FourierSchur.HermiteIntegral FourierSchur.FockDomain

theorem integrable_coordinates (x : X) (v w : Vec (Joint X M)) :
    Integrable (fun q => star (readout x q v) * readout x q w) := by
  simp only [expand_readout x v, star_sum, star_mul, Finset.sum_mul]
  refine integrable_finsetSum _ fun z _ => ?_
  simp_rw [mul_comm _ (star (v z)), mul_assoc (star (v z))]
  exact (column_integrable integrable_wave x z w).const_mul _

theorem coordinate_isometry [Fintype X] (v w : Vec (Joint X M)) :
    (∑ x, ∫ q, star (readout x q v) * readout x q w) = inner ℂ (inclusion _ v) (inclusion _ w) := by
  rw [joint_inner integrable_wave wave_inner, hilbert_pairing]

theorem coordinate_adjoint [Fintype X] (a : Op (Joint X M)) (v w : Vec (Joint X M)) :
    (∑ x, ∫ q, star (readout x q (act a v)) * readout x q w) =
      ∑ x, ∫ q, star (readout x q v) * readout x q (act (star a) w) := by
  rw [joint_inner integrable_wave wave_inner, joint_inner integrable_wave wave_inner, adjoint_pairing]

end FourierSchur.FockInner

end
end

-- Fock Basis
section

/-! # The two changes of basis in (7.4)
Matrices have entries in a possibly noncommutative algebra. The scalar
Walsh entries act via the algebra map. The two summands of the matrix
index are the two sets, and each letter records its group and offset. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockBasis

open FourierSchur.Collective FourierSchur.FockCoupling
open scoped Matrix

variable {I R : Type*} {g r : ℕ}

abbrev Alphabet (g r : ℕ) := Letters g r ⊕ Letters g r
abbrev Full (R : Type*) (g r : ℕ) := Matrix (Alphabet g r) (Alphabet g r) R

section Blocks
variable [Ring R]

/-- A single directed block from set one to set zero. -/
def up (F : I → I → R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  Matrix.fromBlocks 0 (Matrix.of F) 0 0

/-- A single directed block from set zero to set one. -/
def down (F : I → I → R) : Matrix (I ⊕ I) (I ⊕ I) R :=
  Matrix.fromBlocks 0 0 (Matrix.of F) 0

/-- Group-local entries of the second field before the Walsh transform. -/
def local₂ (G : Fin r → Letters g r → R) (u v : Letters g r) : R :=
  if u.1 = v.1 then G u.2 v else 0

/-- Both original fields have support in the (1,0) block. -/
def raw₁ (F : Letters g r → Fin r → R) : Full R g r := down (upperBlock F)
def raw₂ (G : Fin r → Letters g r → R) : Full R g r := down (local₂ G)

def M₁ (R : Type*) [Ring R] (g r : ℕ) : Full R g r :=
  Matrix.fromBlocks 0 1 1 0

/-- The matrix W = W_g ⊗ I_r on one set. -/
def W (R : Type*) [Ring R] [Algebra ℂ R] (g r : ℕ) :
    Matrix (Letters g r) (Letters g r) R :=
  Matrix.of fun i j => if i.2 = j.2 then algebraMap ℂ R (walsh i.1 j.1) else 0

def M₂ (R : Type*) [Ring R] [Algebra ℂ R] [StarRing R] (g r : ℕ) : Full R g r :=
  Matrix.fromBlocks 1 0 0 (W R g r)ᴴ

variable [Algebra ℂ R]

theorem W_local₂ (G : Fin r → Letters g r → R) :
    W R g r * Matrix.of (local₂ G) = Matrix.of (lowerBlock walsh G) := by
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single (v.1,u.2)]
  · simp [W,local₂,lowerBlock,Algebra.smul_def]
  · intro k _ hk
    by_cases he : u.2 = k.2
    · have hn : k.1 ≠ v.1 := fun h => hk (Prod.ext h he.symm)
      simp [local₂,hn]
    · simp [W,he]
  · simp

end Blocks

section Transform
variable [Ring R] [StarRing R] [Fintype I]

def change (M X : Matrix I I R) : Matrix I I R := Mᴴ * X * M

theorem change_add (M X Y : Matrix I I R) :
    change M (X + Y) = change M X + change M Y := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]

theorem change_star (M X : Matrix I I R) :
    change M Xᴴ = (change M X)ᴴ := by
  simp [change, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem M₁_unitary (R : Type*) [Ring R] [StarRing R] (g r : ℕ) :
    (M₁ R g r)ᴴ * M₁ R g r = 1 ∧ M₁ R g r * (M₁ R g r)ᴴ = 1 := by
  simp [M₁,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]

theorem change₁ (F : Letters g r → Fin r → R) :
    change (M₁ R g r) (raw₁ F) = up (upperBlock F) := by
  simp [change, M₁, raw₁, up, down, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

variable [Algebra ℂ R]

theorem change₂ (G : Fin r → Letters g r → R) :
    change (M₂ R g r) (raw₂ G) = down (lowerBlock walsh G) := by
  simp [change, M₂, raw₂, down, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, W_local₂]

theorem change_smul (M X : Matrix I I R) (c : ℂ) :
    change M (c • X) = c • change M X := by
  simp [change, Matrix.mul_smul, Matrix.smul_mul]

def phase (c : ℂ) (X : Matrix I I R) : Matrix I I R := c • X + (c • X)ᴴ

theorem change_phase (M X : Matrix I I R) (c : ℂ) :
    change M (phase c X) = phase c (change M X) := by
  rw [phase,change_add,change_star,change_smul,phase]

theorem phase₁ (F : Letters g r → Fin r → R) (c : ℂ) :
    change (M₁ R g r) (phase c (raw₁ F)) =
      c • up (upperBlock F) + (c • up (upperBlock F))ᴴ := by
  rw [change_phase,change₁,phase]

theorem phase₂ (G : Fin r → Letters g r → R) (c : ℂ) :
    change (M₂ R g r) (phase c (raw₂ G)) =
      c • down (lowerBlock walsh G) + (c • down (lowerBlock walsh G))ᴴ := by
  rw [change_phase,change₂,phase]

end Transform

section Pairing
variable [Ring R] [Fintype I]

theorem J_up (A : I ⊕ I → I ⊕ I → R) (F : I → I → R) :
    J A (up F) = J (block A Sum.inl Sum.inr) F := by
  simp [J, up, Fintype.sum_sum_type, block]

theorem J_down (A : I ⊕ I → I ⊕ I → R) (F : I → I → R) :
    J A (down F) = J (block A Sum.inr Sum.inl) F := by
  simp [J, down, Fintype.sum_sum_type, block]

omit [Fintype I] in
theorem independent_up {A : I ⊕ I → I ⊕ I → R} {F : I → I → R}
    (hf : ∀ i j k l, Commute (A i j) (F k l)) : Independent A (up F) := by
  rintro i j (k|k) (l|l) <;> simp [up,hf,Commute.zero_right]

omit [Fintype I] in
theorem independent_down {A : I ⊕ I → I ⊕ I → R} {F : I → I → R}
    (hf : ∀ i j k l, Commute (A i j) (F k l)) : Independent A (down F) := by
  rintro i j (k|k) (l|l) <;> simp [down,hf,Commute.zero_right]

theorem J_add (A : I → I → R) (X Y : Matrix I I R) :
    J A (X + Y) = J A X + J A Y := by
  simp [J, mul_add, Finset.sum_add_distrib]

variable [Algebra ℂ R]

theorem J_smul (A : I → I → R) (X : Matrix I I R) (c : ℂ) :
    J A (c • X) = c • J A X := by
  simp [J, Finset.smul_sum]

variable [StarRing R]

omit [Algebra ℂ R] in
theorem J_star {A : I → I → R} {X : Matrix I I R}
    (ha : AdjointUnits A) (hx : Independent A X) :
    J A Xᴴ = star (J A X) := by
  rw [adjoint_J ha hx, Finset.sum_comm]
  rfl

theorem J_phase {A : I → I → R} {X : Matrix I I R}
    (ha : AdjointUnits A) (hx : Independent A X) (c : ℂ) :
    J A (phase c X) = c • J A X + star (c • J A X) := by
  have hc : Independent A (c • X : Matrix I I R) := fun i j k l => (hx i j k l).smul_right c
  rw [phase, J_add, J_star ha hc, J_smul]

theorem pulse_up {A : I ⊕ I → I ⊕ I → R} (X : I → I → R)
    (hx : ∀ i j k l, Commute (A i j) (X k l)) (ha : AdjointUnits A) (c : ℂ) :
    (-Complex.I) • J A (c • up X + (c • up X)ᴴ) =
      fieldPulse c (J (block A Sum.inl Sum.inr) X) := by
  rw [← phase, J_phase ha (independent_up hx), J_up, fieldPulse]

theorem pulse_down {A : I ⊕ I → I ⊕ I → R} (X : I → I → R)
    (hx : ∀ i j k l, Commute (A i j) (X k l)) (ha : AdjointUnits A) (c : ℂ) :
    (-Complex.I) • J A (c • down X + (c • down X)ᴴ) =
      fieldPulse c (J (block A Sum.inr Sum.inl) X) := by
  rw [← phase, J_phase ha (independent_down hx), J_down, fieldPulse]

theorem pulse₁ {A : Alphabet g r → Alphabet g r → R} (F : Letters g r → Fin r → R)
    (hf : ∀ i j k l, Commute (A i j) (upperBlock F k l)) (ha : AdjointUnits A) (c : ℂ) :
    (-Complex.I) • J A (change (M₁ R g r) (phase c (raw₁ F))) =
      fieldPulse c (J (block A Sum.inl Sum.inr) (upperBlock F)) := by
  rw [phase₁, pulse_up _ hf ha]

theorem pulse₂ {A : Alphabet g r → Alphabet g r → R} (G : Fin r → Letters g r → R)
    (hg : ∀ i j k l, Commute (A i j) (lowerBlock walsh G k l)) (ha : AdjointUnits A) (c : ℂ) :
    (-Complex.I) • J A (change (M₂ R g r) (phase c (raw₂ G))) =
      fieldPulse c (J (block A Sum.inr Sum.inl) (lowerBlock walsh G)) := by
  rw [phase₂, pulse_down _ hg ha]

end Pairing

end FourierSchur.FockBasis

end
end

-- Pulse Coordinate Phase
section

/-! # The two quadrature bases used in Algorithm 7.2

The momentum readout carries a factor (-i)^n on each occupied Hermite
mode. Both representations diagonalize the selected real quadrature.
The phase fixes the vacuum and does not depend on the data register.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.PulseCoordinate
open Fock Oscillator FockFields FockCoordinate HaarQuadrature MeasureTheory
open scoped Classical Real
variable {M : Type} [Fintype M]

def rotor (q : Bool) (n : M → ℕ) : ℂ :=
  (if q then -Complex.I else 1) ^ (∑ i, n i)

theorem rotor_unit (q : Bool) (n : M → ℕ) :
    rotor q n * star (rotor q n) = 1 := by
  unfold rotor
  rw [star_pow,← mul_pow]
  cases q <;> simp

def turn (q : Bool) : Op (Joint Unit M) :=
  ⟨columns (fun z => rotor q z.2 • basis z),
   columns (fun z => star (rotor q z.2) • basis z), by
    intro x y
    rw [columns_basis,columns_basis]
    by_cases h : x = y
    · subst y; simp [basis]
    · simp [basis,h,Ne.symm h]⟩

theorem turn_basis (q : Bool) (z : Joint Unit M) :
    act (turn q) (basis z) = rotor q z.2 • basis z :=
  columns_basis _ _

theorem turn_cancel (q : Bool) :
    star (turn (M:=M) q) * turn q = 1 := by
  apply op_ext
  intro z
  have ha : act (star (turn q)) (basis z) = star (rotor q z.2) • basis z := by
    ext x
    rw [act_star,turn_basis]
    by_cases he : x = z
    · subst x; simp [basis]
    · simp [basis,he,Ne.symm he]
  rw [act_mul,turn_basis,map_smul,ha,smul_smul,rotor_unit,one_smul,act_one]

def eval (q : Bool) (u : M → ℝ) : Vec (Joint Unit M) →ₗ[ℂ] ℂ :=
  (readout () u).comp (act (turn q))

theorem eval_vacuum (q : Bool) (u : M → ℝ) :
    eval q u (basis ((),0)) = ∏ i, (HermiteState.gaussian (u i) : ℂ) := by
  simp [eval,turn_basis,rotor,readout_basis,HermiteState.wave_zero]

theorem eval_continuous (q : Bool) (v : Vec (Joint Unit M)) :
    Continuous (fun u => eval q u v) := by
  change Continuous (fun u => readout () u (act (turn q) v))
  simp_rw [FockInner.expand_readout () (act (turn q) v)]
  apply continuous_finsetSum
  rintro ⟨x,n⟩ _
  apply continuous_const.mul
  simp only [readout_basis,Subsingleton.elim () x,if_true]
  apply continuous_finsetProd
  intro i _
  exact Complex.continuous_ofReal.comp
    ((continuous_iff_continuousAt.mpr fun t =>
      (HermiteState.derivative (n i) t).continuousAt).comp (continuous_apply i))

theorem eval_inner (q : Bool) (v w : Vec (Joint Unit M)) :
    (∫ u, star (eval q u v) * eval q u w) =
      inner ℂ (FockDomain.inclusion _ v) (FockDomain.inclusion _ w) := by
  have ht := FockInner.coordinate_isometry (act (turn q) v) (act (turn q) w)
  rw [FockDomain.hilbert_pairing,adjoint_pairing,← act_mul,turn_cancel,act_one] at ht
  rw [FockDomain.hilbert_pairing]
  simpa only [eval,LinearMap.comp_apply,Fintype.sum_unique] using ht

variable [DecidableEq M]

theorem rotor_up (m : M) (n : M → ℕ) :
    rotor true (up m n) = rotor true n * (-Complex.I) := by
  simp [rotor,FockFaithful.occupation_up,pow_succ]

theorem rotor_down (m : M) (n : M → ℕ) (hn : n m ≠ 0) :
    rotor true (down m n) = rotor true n * Complex.I := by
  have e := rotor_up m (down m n)
  rw [raise_down m n hn] at e
  rw [e,mul_assoc]
  simp

theorem turn_Q (q : Bool) (m : M) :
    turn q * Q (X:=Unit) q m = position m * turn q := by
  apply op_ext
  rintro ⟨x,n⟩
  cases q
  · simp only [Q,Bool.false_eq_true,if_false,act_mul,position,act_smul,act_add,
      create_basis,annihilate_basis,map_smul,map_add,turn_basis,rotor,one_pow,one_smul]
  · simp only [Q,if_true,act_mul,position,momentum,act_smul,act_add,act_sub,
      create_basis,annihilate_basis,turn_basis,map_smul,map_sub]
    by_cases hn : n m = 0
    · simp only [rotor_up,hn,Nat.cast_zero,Real.sqrt_zero,Complex.ofReal_zero,zero_smul,
        zero_mul,sub_zero,add_zero,smul_smul]
      apply congrArg (fun z : ℂ => z • basis (x,up m n))
      linear_combination -(normFactor 1 * (↑(√((0:ℝ)+1)) : ℂ) * rotor true n) * Complex.I_mul_I
    · simp only [rotor_up,rotor_down m n hn,smul_add,smul_smul,sub_eq_add_neg,
        ← neg_smul]
      apply congrArg₂ (· + ·)
      · apply congrArg (fun z : ℂ => z • basis (x,up m n))
        linear_combination -(normFactor 1 * (↑(√((n m:ℝ)+1)) : ℂ) * rotor true n) * Complex.I_mul_I
      · apply congrArg (fun z : ℂ => z • basis (x,down m n))
        linear_combination -(normFactor 1 * (↑(√(n m:ℝ)) : ℂ) * rotor true n) * Complex.I_mul_I

theorem eval_Q (q : Bool) (u : M → ℝ) (m : M) (v : Vec (Joint Unit M)) :
    eval q u (act (Q q m) v) = (u m : ℂ) * eval q u v := by
  rw [eval,LinearMap.comp_apply,← act_mul,turn_Q,act_mul,position_action]
  rfl

end FourierSchur.PulseCoordinate

end
end

-- Fock Walsh
section

/-! # Unitarity of the explicit Walsh change of basis in (7.4)
For g a power of two, a single-bit translation pairs cancelling terms
of the inner product of any two distinct Walsh rows. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockWalsh
open FourierSchur.Collective FourierSchur.FockCoupling FourierSchur.FockBasis
open scoped Matrix

variable {g b j : ℕ}

theorem walsh_real (x y : Fin g) : star (walsh x y) = walsh x y := by
  simp [walsh]

theorem walsh_symm (x y : Fin g) : walsh x y = walsh y x := by
  simp only [walsh, Bool.and_comm]

def flip (hj : j < b) : Equiv.Perm (Fin (2 ^ b)) :=
  let f : Fin (2 ^ b) → Fin (2 ^ b) := fun x =>
    ⟨x.val ^^^ (2 ^ j),Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) hj)⟩
  have hi : Function.Involutive f := fun x => Fin.ext (by simp [f,Nat.xor_assoc])
  ⟨f,f,hi,hi⟩

def bitExponent (x y : Fin g) (j : ℕ) : ℕ :=
  if x.val.testBit j && y.val.testBit j then 1 else 0

theorem walsh_flip (hj : j < b) (x y : Fin (2 ^ b)) :
    walsh x (flip hj y) = if x.val.testBit j then -walsh x y else walsh x y := by
  have hmem : j ∈ Finset.range (2 ^ b) :=
    Finset.mem_range.mpr (hj.trans Nat.lt_two_pow_self)
  have he : (∑ i ∈ (Finset.range (2 ^ b)).erase j, bitExponent x (flip hj y) i) =
      ∑ i ∈ (Finset.range (2 ^ b)).erase j, bitExponent x y i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne := (Finset.mem_erase.mp hi).1
    simp only [bitExponent, show (flip hj y).val = y.val ^^^ 2 ^ j from rfl,
      Nat.testBit_xor, Nat.testBit_two_pow_of_ne hne.symm, Bool.bne_false]
  have heq (z : Fin (2 ^ b)) : walsh x z =
      ((-1 : ℂ) ^ (∑ i ∈ (Finset.range (2 ^ b)).erase j, bitExponent x z i) *
        (-1) ^ bitExponent x z j) * (↑(Real.sqrt ((2 ^ b : ℕ) : ℝ)) : ℂ)⁻¹ := by
    rw [← pow_add,Finset.sum_erase_add _ _ hmem]
    rfl
  rw [heq,heq y,he]
  generalize (∑ i ∈ (Finset.range (2 ^ b)).erase j, bitExponent x y i) = n
  cases hx : x.val.testBit j <;> cases hy : y.val.testBit j <;>
    simp [bitExponent,show (flip hj y).val = y.val ^^^ 2 ^ j from rfl,Nat.testBit_xor,
      hx,hy]

theorem different_bit (x y : Fin (2 ^ b)) (hxy : x ≠ y) :
    ∃ j, j < b ∧ x.val.testBit j ≠ y.val.testBit j := by
  by_contra! h
  refine hxy (Fin.ext (Nat.eq_of_testBit_eq fun i => ?_))
  by_cases hi : i < b
  · exact h i hi
  have hle : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hle),Nat.testBit_lt_two_pow (y.isLt.trans_le hle)]

theorem walsh_orthogonal (x y : Fin (2 ^ b)) :
    (∑ z, walsh x z * walsh y z) = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst y
    have hs (z : Fin (2 ^ b)) : walsh x z * walsh x z = ((2 ^ b : ℕ) : ℂ)⁻¹ :=
      by rw [← walsh_modulus x z,walsh_real]
    rw [if_pos rfl]
    simp [hs, Finset.sum_const]
  rw [if_neg hxy]
  obtain ⟨j,hj,h⟩ := different_bit x y hxy
  let f (z : Fin (2 ^ b)) := walsh x z * walsh y z
  have hf (z) : f (flip hj z) = -(f z) := by
    unfold f
    rw [walsh_flip,walsh_flip]
    cases hx : x.val.testBit j <;> cases hy : y.val.testBit j <;> simp [hx,hy] at h ⊢
  have hz : (∑ z, f z) = -(∑ z, f z) := by
    calc
      _ = ∑ z, f (flip hj z) := (Equiv.sum_comp (flip hj) f).symm
      _ = _ := by simp only [hf,Finset.sum_neg_distrib]
  have ht : (2 : ℂ) * (∑ z, f z) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hz
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

section Lift
variable (R : Type*) [Ring R] [Algebra ℂ R]

theorem W_square (b r : ℕ) : W R (2 ^ b) r * W R (2 ^ b) r = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  by_cases h : k = l
  · subst l
    have he (u : Fin (2 ^ b)) :
        (∑ v : Fin r, W R (2 ^ b) r (i,k) (u,v) * W R (2 ^ b) r (u,v) (j,k)) =
          algebraMap ℂ R (walsh i u * walsh j u) := by
      rw [Finset.sum_eq_single k]
      · simp [W, walsh_symm u j]
      · intro v _ hv
        simp [W,hv]
      · simp
    simp only [he, ← map_sum,walsh_orthogonal,Prod.mk.injEq,and_true]
    split <;> simp
  · rw [if_neg (fun he => h (congrArg Prod.snd he))]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : k = v
    · subst v
      simp [W,h]
    · simp [W,hv]

variable [StarRing R] [StarModule ℂ R]

theorem W_selfAdjoint (g r : ℕ) : (W R g r)ᴴ = W R g r := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases he : k = l
  · subst l
    simp only [Matrix.conjTranspose_apply,W,Matrix.of_apply,if_true,
      ← algebraMap_star_comm,walsh_real,walsh_symm j i]
  · simp [W,he,Ne.symm he]

theorem W_unitary (b r : ℕ) :
    (W R (2 ^ b) r)ᴴ * W R (2 ^ b) r = 1 ∧
      W R (2 ^ b) r * (W R (2 ^ b) r)ᴴ = 1 := by
  rw [W_selfAdjoint,W_square]
  exact ⟨rfl,rfl⟩

theorem M₂_unitary (b r : ℕ) :
    (M₂ R (2 ^ b) r)ᴴ * M₂ R (2 ^ b) r = 1 ∧
      M₂ R (2 ^ b) r * (M₂ R (2 ^ b) r)ᴴ = 1 := by
  simp [M₂,Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    W_selfAdjoint, W_square, Matrix.fromBlocks_one]

end Lift
end FourierSchur.FockWalsh

end
end

-- Pulse Coordinate L2
section

/-! # Isometric readout of the actual data and oscillator Hilbert space
All data amplitudes remain vector valued. We extend the isometry only,
without assuming that a position or momentum operator is bounded.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.PulseCoordinate
open HaarLoops FockDomain MeasureTheory UniformSpace
open scoped TensorProduct Classical InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g r : ℕ}

abbrev Axis (g r : ℕ) := Mode g r × Bool
abbrev Point (g r : ℕ) := Axis g r → ℝ
abbrev Waves (H : Type) [NormedAddCommGroup H] (g r : ℕ) :=
  Lp H 2 (volume : Measure (Point g r))

def functional (q : Bool) (u : Point g r) : domain (Joint g r) →ₗ[ℂ] ℂ :=
  (eval q u).comp (ontoDomain _).symm.toLinearMap

def read (q : Bool) (u : Point g r) : Domain H g r →ₗ[ℂ] H :=
  TensorProduct.lift
    { toFun := fun x : H => (functional q u).smulRight x
      map_add' := by intros; ext; simp [smul_add]
      map_smul' := by
        intro z x
        apply LinearMap.ext
        intro v
        exact smul_comm (functional q u v) z x }

theorem read_tmul (q : Bool) (u : Point g r) (x : H) (v : Fock.Vec (Joint g r)) :
    read q u (x ⊗ₜ[ℂ] ontoDomain _ v) = (eval q u v) • x := by
  simp [read, functional, TensorProduct.lift.tmul]

theorem read_continuous (q : Bool) (v : Domain H g r) :
    Continuous (fun u => read q u v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | tmul x b =>
    obtain ⟨w,rfl⟩ := (ontoDomain _).surjective b
    simp only [read_tmul]
    exact (eval_continuous q w).smul continuous_const

theorem raw_inner (q : Bool) (v w : Domain H g r) :
    Integrable (fun u => ⟪read q u v,read q u w⟫_ℂ) ∧
    (∫ u, ⟪read q u v,read q u w⟫_ℂ) = ⟪v,w⟫_ℂ := by
  have la (x y z : Domain H g r) :
      ⟪x+y,z⟫_ℂ = ⟪x,z⟫_ℂ + ⟪y,z⟫_ℂ := inner_add_left (𝕜:=ℂ) x y z
  have ra (x y z : Domain H g r) :
      ⟪x,y+z⟫_ℂ = ⟪x,y⟫_ℂ + ⟪x,z⟫_ℂ := inner_add_right (𝕜:=ℂ) x y z
  have lz (x : Domain H g r) : ⟪0,x⟫_ℂ = 0 := inner_zero_left (𝕜:=ℂ) x
  have rz (x : Domain H g r) : ⟪x,0⟫_ℂ = 0 := inner_zero_right (𝕜:=ℂ) x
  induction v using TensorProduct.induction_on with
  | zero => simp [lz]
  | add x y hx hy =>
    simp only [map_add,inner_add_left,la]
    exact ⟨hx.1.add hy.1,by rw [integral_add hx.1 hy.1,hx.2,hy.2]⟩
  | tmul x b =>
    obtain ⟨a,rfl⟩ := (ontoDomain _).surjective b
    induction w using TensorProduct.induction_on with
    | zero => simp [rz]
    | add v w hv hw =>
      simp only [map_add,inner_add_right,ra]
      exact ⟨hv.1.add hw.1,by rw [integral_add hv.1 hw.1,hv.2,hw.2]⟩
    | tmul y d =>
      obtain ⟨c,rfl⟩ := (ontoDomain _).surjective d
      simp only [read_tmul,inner_smul_left,inner_smul_right,← mul_assoc,
        TensorProduct.inner_tmul]
      have hi : Integrable (fun u => star (eval q u a) * eval q u c) :=
        FockInner.integrable_coordinates () (Fock.act (turn q) a) (Fock.act (turn q) c)
      simp_rw [mul_comm (eval q _ c) (starRingEnd ℂ _)]
      refine ⟨hi.mul_const (⟪x,y⟫_ℂ),?_⟩
      change (∫ u, star (eval q u a) * eval q u c * ⟪x,y⟫_ℂ) = _
      rw [integral_mul_const,eval_inner,mul_comm]
      rfl

theorem read_mem (q : Bool) (v : Domain H g r) : MemLp (fun u => read q u v) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (read_continuous q v).aestronglyMeasurable).mpr
  simpa only [inner_self_eq_norm_sq] using
    (raw_inner q v v).1.re

def waves (q : Bool) : Domain H g r →ₗ[ℂ] Waves H g r where
  toFun v := (read_mem q v).toLp _
  map_add' v w := by
    simp only [map_add]
    exact MemLp.toLp_add (read_mem q v) (read_mem q w)
  map_smul' c v := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul c (read_mem q v)

theorem waves_ae (q : Bool) (v : Domain H g r) :
    ⇑(waves q v) =ᵐ[volume] fun u => read q u v := (read_mem q v).coeFn_toLp

theorem waves_inner (q : Bool) (v w : Domain H g r) :
    ⟪waves q v,waves q w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [L2.inner_def,← (raw_inner q v w).2]
  apply integral_congr_ae
  filter_upwards [waves_ae q v,waves_ae q w] with u hv hw
  rw [hv,hw]

def measureBasis (q : Bool) : Domain H g r →ₗᵢ[ℂ] Waves H g r :=
  { waves q with
    norm_map' := by
      intro x
      have h := congrArg RCLike.re (waves_inner q x x)
      have he : RCLike.re ⟪x,x⟫_ℂ = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x
      rw [he,inner_self_eq_norm_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }

variable [CompleteSpace H]

variable {E B : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

def extendIso (T : E →ₗᵢ[ℂ] B) : Completion E →L[ℂ] B :=
  T.toContinuousLinearMap.extend (Completion.toComplₗᵢ (𝕜:=ℂ) (E:=E)).toContinuousLinearMap

theorem extendIso_coe (T : E →ₗᵢ[ℂ] B) (v : E) :
    extendIso T (v : Completion E) = T v :=
  ContinuousLinearMap.extend_eq T.toContinuousLinearMap
    (e:=(Completion.toComplₗᵢ (𝕜:=ℂ) (E:=E)).toContinuousLinearMap) Completion.denseRange_coe
    (Completion.toComplₗᵢ (𝕜:=ℂ) (E:=E)).isometry.isUniformInducing v

theorem extendIso_norm (T : E →ₗᵢ[ℂ] B) (v : Completion E) :
    ‖extendIso T v‖ = ‖v‖ := by
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v => rw [extendIso_coe,Completion.norm_coe,T.norm_map]

def image (T : E →ₗᵢ[ℂ] B) (v : Completion E) : B := extendIso T v

theorem continuous_image (T : E →ₗᵢ[ℂ] B) : Continuous (image T) :=
  (extendIso T).continuous

theorem image_coe (T : E →ₗᵢ[ℂ] B) (v : E) : image T (v : Completion E) = T v :=
  extendIso_coe T v

theorem image_norm (T : E →ₗᵢ[ℂ] B) (v : Completion E) : ‖image T v‖ = ‖v‖ :=
  extendIso_norm T v

end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Graph
section

/-! # Closed estimates on the common invariant graph domain
Although the tested polynomial may be unbounded, both graph coordinates
are continuous in the product topology. The spectral projection is bounded.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary MeasureTheory UniformSpace
variable {X E B : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

def seen (F : Family E) (T : E →ₗᵢ[ℂ] B) : F.V →ₗᵢ[ℂ] B where
  toFun x := image T x.val
  map_add' x y := (extendIso T).map_add x.val y.val
  map_smul' z x := (extendIso T).map_smul z x.val
  norm_map' x := image_norm T x.val

theorem seen_incl (F : Family E) (T : E →ₗᵢ[ℂ] B) (x : E) :
    seen F T (F.incl x) = T x := image_coe T x

theorem graph_bound (F : Family E) (T : E →ₗᵢ[ℂ] B)
    (P : F.poly) (A : B →L[ℂ] B) (m : ℝ)
    (he : ∀ x : E, m * ‖A (T x)‖ ≤ ‖P.val x‖) (v : F.V) :
    m * ‖A (seen F T v)‖ ≤ ‖F.lift P v‖ := by
  have h := Family.on_graph (F.graph_coords v)
    (P:=fun w => m * ‖A (image T (w 1))‖ ≤ ‖w P‖)
    (isClosed_le (continuous_const.mul
      (A.continuous.comp ((continuous_image T).comp (continuous_apply _))).norm)
      (continuous_apply _).norm)
    (fun x => by rw [F.jet_one,F.jet_apply,image_coe,Completion.norm_coe]; exact he x)
  simp only [F.coords_one,← F.lift_coe] at h
  exact h

theorem graph_intertwine (F : Family E) (T : E →ₗᵢ[ℂ] B)
    (P : F.poly) (A C : B →L[ℂ] B)
    (he : ∀ x : E, A (T (P.val x)) = C (T x)) (v : F.V) :
    A (seen F T (F.lift P v)) = C (seen F T v) := by
  have h := Family.on_graph (F.graph_coords v)
    (P:=fun w => A (image T (w P)) = C (image T (w 1)))
    (isClosed_eq (A.continuous.comp ((continuous_image T).comp (continuous_apply _)))
      (C.continuous.comp ((continuous_image T).comp (continuous_apply _))))
    (fun x => by rw [F.jet_one,F.jet_apply,image_coe,image_coe]; exact he x)
  simp only [F.coords_one,← F.lift_coe] at h
  exact h

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Fourier Hermite
section

/-! Exact angular eigenphase of a tensor product of Hermite wavefunctions. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SchwartzBounds
open HermiteState MeasureTheory PulseCoordinate
open scoped Classical Real
variable {A : Type} [Fintype A]

def shape (n : A → ℕ) (x : A → ℝ) : ℂ := ∏ i, (wave (n i) (x i) : ℂ)

theorem complex_level (k : ℕ) (x : ℝ) :
    PulseGrid.level k (1:ℂ) x = (wave k x : ℂ) := by
  rw [PulseGrid.level_apply,← Complex.coe_smul,smul_eq_mul,mul_one]

theorem shape_integrable (n : A → ℕ) : Integrable (shape n) := by
  have h (k : ℕ) : Integrable (fun x => (wave k x : ℂ)) := by
    simp_rw [← complex_level]
    exact (PulseGrid.level k (1:ℂ)).integrable
  exact Integrable.fintype_prod (μ:=fun _ : A => volume)
    (f:=fun i x => (wave (n i) x : ℂ)) (fun i => h _)

theorem one_phase (k : ℕ) (y : ℝ) :
    (((√(2*π))⁻¹ : ℝ) : ℂ) *
      (∫ x : ℝ, Complex.exp (-Complex.I * x * y) * (wave k x : ℂ)) =
    (-Complex.I)^k * (wave k y : ℂ) := by
  have h := congrArg (fun f : SchwartzMap ℝ ℂ => f y) (PulseGrid.radian_level k (1:ℂ))
  simpa only [Errors.radian_integral,complex_level,smul_apply,← Complex.coe_smul,
    smul_eq_mul] using h

theorem shape_phase (n : A → ℕ) (y : A → ℝ) :
    ((√(2*π))⁻¹ ^ Fintype.card A : ℝ) •
      (∫ x : A → ℝ, (∏ i, Complex.exp (-Complex.I * x i * y i)) * shape n x) =
    rotor true n * shape n y := by
  simp only [shape,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _ : A => ℝ)
    (fun i t => Complex.exp (-Complex.I * t * y i) * (wave (n i) t : ℂ))]
  have h := Finset.prod_congr (show (Finset.univ : Finset A) = Finset.univ from rfl)
    (fun i _ => one_phase (n i) (y i))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Finset.prod_pow_eq_pow_sum] at h
  rw [← Complex.coe_smul,smul_eq_mul,Complex.ofReal_pow]
  exact h

end FourierSchur.SchwartzBounds

end
end

-- Pulse Coordinate Local
section

/-! # Exact evolution for unbounded continuous matrix fields
On each sublevel set the evolution solves a bounded equation. Passing
through the countable exhaustion removes all cutoffs, also for states
in the invariant graph completion.
-/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCoordinate
open MeasureTheory FockUnitary
open scoped Classical Topology
variable {X H E : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M : X → H →L[ℂ] H}

def level (M : X → H →L[ℂ] H) (n : ℕ) := {x | ‖M x‖ ≤ (n:ℝ)}

omit [SecondCountableTopology X] in
theorem level_measurable (hM : Continuous M) (n : ℕ) : MeasurableSet (level M n) :=
  isClosed_le hM.norm continuous_const |>.measurableSet

def localize (μ : Measure X) (hM : Continuous M) (n : ℕ) : BoundedField X H μ where
  op := (level M n).indicator M
  measurable := hM.aestronglyMeasurable.indicator (level_measurable hM n)
  bound := n
  nonneg := Nat.cast_nonneg _
  le x := by
    by_cases h : x ∈ level M n
    · rw [Set.indicator_of_mem h]; exact h
    · rw [Set.indicator_of_notMem h,norm_zero]; exact Nat.cast_nonneg _

theorem local_eq (hM : Continuous M) (n : ℕ) (v w : Lp H 2 μ)
    (h : ∀ᵐ x ∂μ, w x = M x (v x)) :
    cutMap (level_measurable hM n) w =
      (localize μ hM n).mult (cutMap (level_measurable hM n) v) := by
  let hs := level_measurable hM n
  apply Lp.ext
  filter_upwards [h,cut_ae hs v,cut_ae hs w,
    (localize μ hM n).mult_ae (cutMap hs v)] with x hx hv hw he
  rw [hw,he,hv]
  by_cases hc : x ∈ level M n <;> simp [localize,hc,hx]

section
variable [CompleteSpace H]

theorem image_curve {V B : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {G : Module.End ℂ V} (U : Flow G) (T : V →L[ℂ] B) (A : B →L[ℂ] B)
    (h : ∀ v, T (G v) = A (T v)) (t : ℝ) (v : V) :
    T (U.U t v) = orbit A t (T v) := by
  let f := fun s : ℝ => T (U.U s v)
  have hd (s : ℝ) : HasDerivAt f (A (f s)) s := by
    unfold f
    rw [← h,U.commute]
    exact (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (U.deriv v s)
  have he := exp_curve A f hd t
  rw [show f 0 = T v by simp [f,U.zero]] at he
  exact he

theorem in_level (hM : Continuous M) (n : ℕ) (v w : Lp H 2 μ) (t : ℝ)
    (h : cutMap (level_measurable hM n) w =
      orbit (localize μ hM n).mult t (cutMap (level_measurable hM n) v)) :
    ∀ᵐ x ∂μ, x ∈ level M n → w x = orbit (M x) t (v x) := by
  let hs := level_measurable hM n
  have he := (localize μ hM n).exp_ae t (cutMap hs v)
  rw [← h] at he
  filter_upwards [cut_ae hs v,cut_ae hs w,he] with x hv hw hx hc
  rw [hw,hv,Set.indicator_of_mem hc,Set.indicator_of_mem hc] at hx
  simpa only [localize,Set.indicator_of_mem hc,orbit] using hx

theorem represented_flow (F : Family E) (P : F.poly) (U : Flow (E:=F.V) (F.lift P))
    (T : E →ₗᵢ[ℂ] Lp H 2 μ) (hM : Continuous M)
    (he : ∀ v : E, ∀ᵐ x ∂μ, (T (P.val v)) x = M x (T v x))
    (t : ℝ) (v : F.V) :
    ∀ᵐ x ∂μ, seen F T (U.U t v) x = orbit (M x) t (seen F T v x) := by
  have ha (n : ℕ) : ∀ᵐ x ∂μ, x ∈ level M n →
      seen F T (U.U t v) x = orbit (M x) t (seen F T v x) := by
    let A := cutMap (H:=H) (μ:=μ) (level_measurable hM n)
    let B := (localize μ hM n).mult
    apply in_level hM n
    exact image_curve U (A.comp (seen F T).toContinuousLinearMap) B
      (graph_intertwine F T P A (B.comp A) (fun w => local_eq hM n _ _ (he w))) t v
  filter_upwards [ae_all_iff.mpr ha] with x hx
  obtain ⟨n,hn⟩ := exists_nat_ge ‖M x‖
  exact hx n hn

end
end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Projected
section

/-! # Passing a localized norm estimate from finite occupations to the graph -/
set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary MeasureTheory
variable {E H X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [MeasurableSpace X] {μ : Measure X} {s : Set X}

def sector (F : Family E) (T : E →ₗᵢ[ℂ] Lp H 2 μ) (h : MeasurableSet s) :
    F.V →ₗ[ℂ] Lp H 2 μ where
  toFun x := cutMap h (seen (B:=Lp H 2 μ) F T x)
  map_add' := by intros; rw [map_add,map_add]
  map_smul' := by intros; rw [map_smul,map_smul,RingHom.id_apply]

theorem sector_bound (F : Family E) (T : E →ₗᵢ[ℂ] Lp H 2 μ) (h : MeasurableSet s)
    (P : F.poly) (m : ℝ) (he : ∀ x : E, m * ‖cutMap h (T x)‖ ≤ ‖P.val x‖) (v : F.V) :
    m * ‖sector F T h v‖ ≤ ‖F.lift P v‖ :=
  graph_bound (B:=Lp H 2 μ) F T P (cutMap (H:=H) (μ:=μ) h) m he v

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Fourier Kernel
section

/-! Factor the Euclidean kernel over the actual axis labels. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section
namespace FourierSchur.SchwartzBounds
open HermiteState PulseCoordinate MeasureTheory WithLp FourierTransform
open scoped Real RealInnerProductSpace
variable {A : Type} [Fintype A]

theorem exp_pairing (x y : A → ℝ) :
    Complex.exp ((↑(-2 * π * ⟪toLp 2 x,frequency A y⟫) : ℂ) * Complex.I) =
      ∏ i, Complex.exp (-Complex.I * x i * y i) := by
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  change (↑(-2 * π * (x i * ((2*π)⁻¹ * y i))) : ℂ) * Complex.I = _
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem cycles_shape (n : A → ℕ) (v : V) (y : A → ℝ) :
    ((√(2*π))⁻¹ ^ Fintype.card A : ℝ) •
      𝓕 (fun u : EuclideanSpace ℝ A => shape n (ofLp u) • v) (frequency A y) =
    (rotor true n * shape n y) • v := by
  rw [Real.fourier_eq',← (PiLp.volume_preserving_toLp A).integral_comp
    (cartesian A).symm.toHomeomorph.measurableEmbedding]
  simp only [exp_pairing,smul_smul]
  rw [integral_smul_const,← shape_phase n y,smul_assoc]

end FourierSchur.SchwartzBounds

end
end

-- Pulse Coordinate Matrix
section

/-! # Coordinate matrices of (7.3) and (7.4)
The two complex orientations use the same pair of real axes. The
matrix indices retain both sets and all groups, before any test.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.PulseCoordinate
open HaarLoops HaarPulse HaarQuadrature FockFields Finset Matrix
open scoped TensorProduct Classical Matrix.Norms.L2Operator
variable {k l g r : ℕ}

def axisEntry (u : Point g r) (b : Bool) (m : Mode g r) : ℂ :=
  normFactor r * ((u (m,false) : ℂ) + phase b * u (m,true))

theorem axisEntry_star (u : Point g r) (b : Bool) (m : Mode g r) :
    star (axisEntry u b m) = axisEntry u (!b) m := by
  cases b <;> simp [axisEntry,phase,normFactor_real,mul_comm]

def scalar (p : Pulse g r) (u : Point g r) (m : Mode g r) : ℂ :=
  select p.array p.phase m * axisEntry u false m

def coord (p : Pulse g r) (u : Point g r) : Matrix (Alphabet g r) (Alphabet g r) ℂ :=
  Matrix.of fun i j => ∑ m : Mode g r,
    ((if letterIndex i = src m ∧ letterIndex j = dst m then scalar p u m else 0) +
    (if letterIndex i = dst m ∧ letterIndex j = src m then star (scalar p u m) else 0))

theorem coord_self (p : Pulse g r) (u : Point g r) : (coord p u).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply,coord,Matrix.of_apply,Matrix.of_apply,star_sum]
  apply sum_congr rfl
  intro m _
  rw [star_add,add_comm]
  simp only [and_comm,apply_ite star,star_zero,star_star]

theorem coord_continuous (p : Pulse g r) : Continuous (coord p) := by
  apply continuous_matrix
  intro i j
  simp only [coord, Matrix.of_apply]
  apply continuous_finsetSum
  intro m _
  have hc : Continuous (fun u : Point g r => scalar p u m) := by
    unfold scalar axisEntry
    fun_prop
  apply Continuous.add
  · split <;> first | exact hc | exact continuous_const
  · split <;> first | exact hc.star | exact continuous_const

def letter (r : ℕ) (a : Fin g) : Fin (2*r) ↪ Alphabet g r where
  toFun i := let s : Fin 2 × Fin r := finProdFinEquiv.symm i
             (s.1,a,s.2)
  inj' := by
    intro i j h
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (congrArg (fun x : Alphabet g r => x.1) h)
      (congrArg (fun x : Alphabet g r => x.2.2) h)

def block (p : Pulse g r) (a : Fin g) (u : Point g r) : Matrix (Fin (2*r)) (Fin (2*r)) ℂ :=
  (coord p u).submatrix (letter r a) (letter r a)

theorem block_self (p : Pulse g r) (a : Fin g) (u : Point g r) :
    (block p a u).IsHermitian := (coord_self p u).submatrix _

theorem block_norm (p : Pulse g r) (a : Fin g) (u : Point g r) :
    ‖block p a u‖ ≤ ‖coord p u‖ := norm_restrict (letter r a) (coord p u)

theorem block_continuous (p : Pulse g r) (a : Fin g) : Continuous (block p a) :=
  continuous_matrix (fun i j => (coord_continuous p).matrix_elem (letter r a i) (letter r a j))

end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Action
section

/-! # Reading the polynomial observables of the actual Fock registers -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseCoordinate
open HaarLoops HaarPulse HaarQuadrature FockDomain Finset
open scoped TensorProduct Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g r k l : ℕ}

theorem read_axis (q : Bool) (u : Point g r) (m : Axis g r) (v : Domain H g r) :
    read q u (fockMap H g r (Q q m) v) = (u m : ℂ) • read q u v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
  | tmul x b =>
    obtain ⟨w,rfl⟩ := (ontoDomain _).surjective b
    change read q u (TensorProduct.map LinearMap.id (FockDomain.restrict (Q q m))
      (x ⊗ₜ[ℂ] ontoDomain _ w)) = _
    rw [TensorProduct.map_tmul,LinearMap.id_apply,FockDomain.restrict,LinearEquiv.conj_apply,
      LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change read q u (x ⊗ₜ[ℂ] ontoDomain (Joint g r) (Fock.act (Q q m) w)) = _
    rw [read_tmul,read_tmul,eval_Q,mul_smul]

theorem read_entry (q b : Bool) (u : Point g r) (m : Mode g r) (v : Domain H g r) :
    read q u (fockMap H g r (entry r q b m) v) = axisEntry u b m • read q u v := by
  rw [entry,map_smul,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,map_smul,map_add,map_smul,read_axis,read_axis]
  simp only [axisEntry,mul_smul,add_smul]

theorem read_Z (p : Pulse g r) (u : Point g r) (i j : Alphabet g r)
    (v : Pulse.D k l g r) :
    read p.momentum u (p.Z k l (letterIndex i) (letterIndex j) v) =
      coord p u i j • read p.momentum u v := by
  simp only [Pulse.Z,field,coord,Matrix.of_apply,LinearMap.sum_apply,LinearMap.add_apply,
    map_sum,map_add,sum_smul,add_smul]
  apply sum_congr rfl
  intro m _
  split <;> split <;>
    simp only [LinearMap.smul_apply,map_smul,read_entry,LinearMap.zero_apply,map_zero,
      zero_smul,scalar,star_mul,axisEntry_star,Bool.not_false,smul_smul]
  all_goals rw [mul_comm (axisEntry u true m)]

theorem matrix_power {ι R V E : Type} [Fintype ι] [DecidableEq ι] [Ring R]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (F : R →+* Module.End ℂ V) (T : V →ₗ[ℂ] E) (A : Matrix ι ι R)
    (B : Matrix ι ι ℂ) (h : ∀ i j v, T (F (A i j) v) = B i j • T v)
    (n : ℕ) (i j : ι) (v : V) :
    T (F ((A^n) i j) v) = (B^n) i j • T v := by
  induction n generalizing i j v with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,map_sum,
      LinearMap.sum_apply,map_sum,sum_smul]
    apply sum_congr rfl
    intro a _
    rw [map_mul,Module.End.mul_apply,ih,h,mul_smul]

theorem read_trace (p : Pulse g r) (u : Point g r) (n : ℕ) (v : Pulse.D k l g r) :
    read p.momentum u (((HaarExpand.zMatrix k l p)^n).trace.val v) =
      ((coord p u)^n).trace • read p.momentum u v := by
  let F := (Pulse.family k l g r).poly.val.toRingHom
  change read p.momentum u (F ((HaarExpand.zMatrix k l p)^n).trace v) = _
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,LinearMap.sum_apply,sum_smul]
  apply sum_congr rfl
  intro i _
  exact matrix_power F (read p.momentum u) (HaarExpand.zMatrix k l p)
    (coord p u) (fun a b w => read_Z p u a b w) n i i v

end FourierSchur.PulseCoordinate

end
end
