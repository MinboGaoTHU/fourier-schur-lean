import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Reference.Foundations.ErrorBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.Analysis.ODE.ExistUnique

-- Hermite State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Normalized real oscillator wavefunctions for (7.3)

The pair consists of the n-th Hermite function and √n times its
predecessor. The second entry vanishes in the vacuum.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HermiteState

open scoped Real

def gaussian (x : ℝ) : ℝ := Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(x^2)/2)

def state : ℕ → ℝ → ℝ × ℝ
  | 0, x => (gaussian x, 0)
  | n+1, x => ((√2 * x * (state n x).1 - (state n x).2) / √((n:ℝ)+1),
    √((n:ℝ)+1) * (state n x).1)

def wave (n : ℕ) (x : ℝ) : ℝ := (state n x).1

theorem wave_zero (x : ℝ) : wave 0 x = gaussian x := by sorry

theorem derivative_zero (x : ℝ) : HasDerivAt gaussian (-x * gaussian x) x := by sorry

theorem predecessor (n : ℕ) (x : ℝ) :
    (state n x).2 = √(n:ℝ) * wave (n-1) x := by sorry

theorem next (n : ℕ) (x : ℝ) :
    √((n:ℝ)+1) * wave (n+1) x = √2 * x * wave n x - √(n:ℝ) * wave (n-1) x := by sorry

theorem deriv_pair (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (state n t).1)
      (√2 * (state n x).2 - x * (state n x).1) x ∧
    HasDerivAt (fun t => (state n t).2)
      (x * (state n x).2 - √2 * n * (state n x).1) x := by sorry

theorem derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (wave n) (√2 * (√(n:ℝ) * wave (n-1) x) - x * wave n x) x := by sorry

theorem position_identity (n : ℕ) (x : ℝ) :
    (√2)⁻¹ * (√((n:ℝ)+1) * wave (n+1) x + √(n:ℝ) * wave (n-1) x) = x * wave n x := by sorry

theorem momentum_identity (n : ℕ) (x : ℝ) :
    -((√2)⁻¹ * (√((n:ℝ)+1) * wave (n+1) x - √(n:ℝ) * wave (n-1) x)) =
      √2 * (√(n:ℝ) * wave (n-1) x) - x * wave n x := by sorry

end FourierSchur.HermiteState

end
end

-- Pulse Coordinate Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Analysis projectors for a coordinate norm promise
These projectors only enter the estimates, never the pulse circuit.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseCoordinate
open MeasureTheory
open scoped Classical InnerProductSpace
variable {X H : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Set X}

def piece (h : MeasurableSet S) (v : Lp H 2 μ) : Lp H 2 μ :=
  ((Lp.memLp v).indicator h).toLp _

omit [InnerProductSpace ℂ H] in
theorem piece_ae (h : MeasurableSet S) (v : Lp H 2 μ) :
    ⇑(piece h v) =ᵐ[μ] S.indicator (⇑v) := by sorry

omit [InnerProductSpace ℂ H] in
theorem norm_piece (h : MeasurableSet S) (v : Lp H 2 μ) :
    ‖piece h v‖ ≤ ‖v‖ := by sorry

def cutMap (h : MeasurableSet S) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := piece h
       map_add' := by
         intro v w
         apply Lp.ext
         filter_upwards [piece_ae h (v+w),piece_ae h v,piece_ae h w,
           Lp.coeFn_add v w,Lp.coeFn_add (piece h v) (piece h w)] with x ht hv hw ha hb
         rw [ht,hb,Pi.add_apply,hv,hw]
         by_cases hx : x ∈ S
         · simp only [Set.indicator_of_mem hx,ha,Pi.add_apply]
         · simp only [Set.indicator_of_notMem hx,add_zero]
       map_smul' := by
         intro z v
         apply Lp.ext
         filter_upwards [piece_ae h (z • v),piece_ae h v,Lp.coeFn_smul z v,
           Lp.coeFn_smul z (piece h v)] with x ht hv ha hb
         rw [RingHom.id_apply,ht,hb,Pi.smul_apply,hv]
         by_cases hx : x ∈ S <;> simp [hx,ha]
     } : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ)
    1 (fun v => by rw [one_mul]; exact norm_piece h v)

theorem cut_ae (h : MeasurableSet S) (v : Lp H 2 μ) :
    ⇑(cutMap h v) =ᵐ[μ] S.indicator (⇑v) := by sorry

theorem cut_twice (h : MeasurableSet S) (v : Lp H 2 μ) :
    cutMap h (cutMap h v) = cutMap h v := by sorry

theorem cut_self (h : MeasurableSet S) (v w : Lp H 2 μ) :
    ⟪cutMap h v,w⟫_ℂ = ⟪v,cutMap h w⟫_ℂ := by sorry

theorem cut_split (h : MeasurableSet S) (v : Lp H 2 μ) :
    cutMap h v + cutMap h.compl v = v := by sorry

theorem cut_markov (h : MeasurableSet S) (v w : Lp H 2 μ) {m : ℝ} (hm : 0 ≤ m)
    (hle : ∀ᵐ x ∂μ, x ∈ S → m * ‖v x‖ ≤ ‖w x‖) :
    m * ‖cutMap h v‖ ≤ ‖w‖ := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Spectral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The spectral inequality in Appendix H.1
The norm is the operator norm on Euclidean space, including when the
multiplicity or the number of groups varies.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseCoordinate
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_even (d : ι → ℝ) {L : ℕ} (hL : 0 < L) :
    ‖diagonal (fun i => (d i : ℂ))‖ ^ (2*L) ≤
    ‖((diagonal (fun i => (d i : ℂ))) ^ (2*L)).trace‖ := by sorry

theorem hermitian_even {Z : Matrix ι ι ℂ} (hz : Z.IsHermitian) {L : ℕ} (hL : 0 < L) :
    ‖Z‖ ^ (2*L) ≤ ‖(Z ^ (2*L)).trace‖ := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A finite product of independent one-dimensional Schwartz functions
belongs to the joint Schwartz space, with the supremum norm on coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SchwartzBounds
open Finset SchwartzMap
open scoped ContDiff Classical
variable {I : Type} [Fintype I]

theorem weight_domination (x : I → ℝ) (k : ℕ) :
    ‖x‖ ^ k ≤ ∏ i, (max 1 ‖x i‖) ^ k := by sorry

def pick (i : I) : (I → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

def factorBound (k n : ℕ) (f : SchwartzMap ℝ ℂ) :=
  max (SchwartzMap.seminorm ℝ 0 n f) (SchwartzMap.seminorm ℝ k n f)

theorem factor_bound (k n : ℕ) (f : SchwartzMap ℝ ℂ) (i : I) (x : I → ℝ) :
    max 1 ‖x i‖ ^ k * ‖iteratedFDeriv ℝ n (f ∘ pick i) x‖ ≤ factorBound k n f := by sorry

theorem product_bound (f : I → SchwartzMap ℝ ℂ) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : I → ℝ,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : I → ℝ => ∏ i, f i (y i)) x‖ ≤ C := by sorry

def tensor (f : I → SchwartzMap ℝ ℂ) : SchwartzMap (I → ℝ) ℂ where
  toFun x := ∏ i, f i (x i)
  smooth' := contDiff_prod (f:=fun i => f i ∘ pick i)
    fun i _ => (f i).smooth'.comp (pick i).contDiff
  decay' := product_bound f

theorem tensor_eval (f : I → SchwartzMap ℝ ℂ) (x : I → ℝ) :
    tensor f x = ∏ i, f i (x i) := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Tube
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform control of the exponential near every generator of a group
of isometries. We pass to the interaction picture before using Gronwall. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SchwartzBounds
open NormedSpace Set
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def BoundedOrbit (x : A) : Prop := ∀ t : ℝ, ‖exp (t • x)‖ ≤ 1

theorem interaction_bound {x : A} (hx : BoundedOrbit x) (y : A) :
    ‖exp y‖ ≤ Real.exp ‖y - x‖ := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Transform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Angular Fourier transform on the coordinate Schwartz space. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace FourierSchur.SchwartzBounds
open SchwartzMap FourierTransform MeasureTheory WithLp
open scoped Real
variable (A : Type) [Fintype A] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def cartesian : EuclideanSpace ℝ A ≃L[ℝ] (A → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

def frequency : (A → ℝ) ≃L[ℝ] EuclideanSpace ℝ A where
  toFun x := toLp 2 ((2*π)⁻¹ • x)
  invFun y := (2*π) • ofLp y
  left_inv x := smul_inv_smul₀ (by positivity : 2*π ≠ 0) x
  right_inv y := by
    change toLp 2 ((2*π)⁻¹ • ((2*π) • ofLp y)) = y
    rw [inv_smul_smul₀ (by positivity : 2*π ≠ 0)]
  map_add' x y := by rw [smul_add]; rfl
  map_smul' c x := by rw [smul_comm]; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def pull :
    𝓢(A → ℝ, V) ≃L[ℂ] 𝓢(EuclideanSpace ℝ A, V) where
  toFun := compCLMOfContinuousLinearEquiv ℂ (cartesian A)
  invFun := compCLMOfContinuousLinearEquiv ℂ (cartesian A).symm
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  continuous_toFun := (compCLMOfContinuousLinearEquiv ℂ _).continuous
  continuous_invFun := (compCLMOfContinuousLinearEquiv ℂ _).continuous

def normalize :
    𝓢(EuclideanSpace ℝ A, V) ≃L[ℂ] 𝓢(A → ℝ, V) where
  toFun f := ((√(2*π))⁻¹ ^ Fintype.card A) • compCLMOfContinuousLinearEquiv ℂ (frequency A) f
  invFun f := (√(2*π) ^ Fintype.card A) • compCLMOfContinuousLinearEquiv ℂ (frequency A).symm f
  map_add' f g := by rw [map_add,smul_add]
  map_smul' c f := by rw [map_smul,smul_comm]; rfl
  left_inv f := by
    ext x
    change (√(2*π) ^ Fintype.card A) • ((√(2*π))⁻¹ ^ Fintype.card A •
      f (frequency A ((frequency A).symm x))) = f x
    rw [ContinuousLinearEquiv.apply_symm_apply,inv_pow,smul_inv_smul₀ (by positivity)]
  right_inv f := by
    ext x
    change (√(2*π))⁻¹ ^ Fintype.card A • (√(2*π) ^ Fintype.card A •
      f ((frequency A).symm (frequency A x))) = f x
    rw [ContinuousLinearEquiv.symm_apply_apply,inv_pow,inv_smul_smul₀ (by positivity)]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [CompleteSpace V]

def transform : 𝓢(A → ℝ, V) ≃L[ℂ] 𝓢(A → ℝ, V) :=
  ((pull A V).trans (fourierCLE ℂ 𝓢(EuclideanSpace ℝ A, V))).trans (normalize A V)

theorem transform_apply (f : 𝓢(A → ℝ, V)) (u : A → ℝ) :
    transform A V f u = (√(2*π))⁻¹ ^ Fintype.card A •
      (𝓕 (pull A V f)) (frequency A u) := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Lp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The Hilbert-space Fourier transform and its ordinary integral coincide for
integrable representatives. Almost-everywhere identities with a frequency
change pass to simultaneous L² limits. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SchwartzBounds
open FourierTransform MeasureTheory SchwartzMap Filter
open scoped Topology ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem lp_integral (g : Lp V 2 (volume : Measure E)) (f : E → V)
    (hf : Integrable f) (hg : ⇑g =ᵐ[volume] f) :
    (𝓕 g : Lp V 2 (volume : Measure E)) =ᵐ[volume] (𝓕 f : E → V) := by sorry

section Limit
variable {B C : Type} [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure B} {ν : Measure C}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem closed_ae {X : Type} [MetricSpace X]
    (T : X → Lp W 2 μ) (U : X → Lp W 2 ν)
    (hT : Continuous T) (hU : Continuous U)
    {s : B → C} (hs : Measure.QuasiMeasurePreserving s μ ν) (a : ℝ) :
    IsClosed {x | ∀ᵐ y ∂μ, T x y = a • U x (s y)} := by sorry

end Limit
end FourierSchur.SchwartzBounds

end
end

-- Grid Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix E.1. Integration, the L² extension and the finite grid error.
The piecewise constant reconstruction need not be Schwartz. We compare its
ordinary Fourier integral to the L² Fourier transform by testing against
smooth functions of compact support. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory FourierTransform SchwartzMap Real
open scoped RealInnerProductSpace ContDiff
namespace FourierSchur.GridFourier

open FourierSchur.Grid

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] {f g : ℝ → V}

omit [CompleteSpace V] in
theorem cycles_continuous (hf : Integrable f) : Continuous (𝓕 f) := by sorry

theorem fourier_test (g : 𝓢(ℝ, ℂ)) (hf : Integrable f) :
    (∫ x, g x • 𝓕 f x) = ∫ x, 𝓕 g x • f x := by sorry

/-- The L² Fourier transform of any integrable L² function has the ordinary
Fourier integral as a representative. No smoothness is needed. -/
theorem cycles_ae (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    (𝓕 (hf₂.toLp f) : Lp V 2 (volume : Measure ℝ)) =ᵐ[volume] (𝓕 f : ℝ → V) := by sorry

omit [CompleteSpace V] in
theorem lp_energy (u : Lp V 2 (volume : Measure ℝ)) : energy (u : ℝ → V) = ‖u‖^2 := by sorry

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem energy_ae (he : f =ᵐ[volume] g) : energy f = energy g := by sorry

theorem cycles_memLp (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume := by sorry

theorem cycles_energy (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    energy (𝓕 f) = energy f := by sorry

omit [CompleteSpace V] in
/-- Conversion between cycles and the paper's angular frequency. -/
theorem transform_value (f : ℝ → V) (ξ : ℝ) :
    transform f ξ = (√(2*π))⁻¹ • 𝓕 f (ξ / (2*π)) := by sorry

omit [CompleteSpace V] in
theorem transform_continuous (hf : Integrable f) : Continuous (transform f) := by sorry

theorem transform_memLp (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemLp (transform f) 2 volume := by sorry

/-- Angular Plancherel, including the discontinuous grid representative. -/
theorem transform_energy (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    energy (transform f) = energy f := by sorry

omit [CompleteSpace V] in
theorem transform_sub (hf : Integrable f) (hg : Integrable g) :
    transform (f-g) = transform f - transform g := by sorry

theorem transform_diff_energy (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g) (hg₂ : MemLp g 2 volume) :
    energy (transform g - transform f) = energy (f-g) := by sorry

def weighted (f : ℝ → V) : ℝ → V := fun x => x • f x

omit [CompleteSpace V] in
/-- Differentiation in angular frequency for a possibly discontinuous input. -/
theorem transform_derivative (hf : Integrable f) (hw : Integrable (weighted f)) (ξ : ℝ) :
    HasDerivAt (transform f) ((-Complex.I) • transform (weighted f) ξ) ξ := by sorry

theorem schwartz_agrees (f : 𝓢(ℝ, V)) :
    transform f = ⇑(Errors.radianFourier V f) := by sorry

theorem schwartz_unitary (f : 𝓢(ℝ, V)) :
    (Errors.radianUnitary V (f.toLp 2)) =ᵐ[volume] transform f := by sorry

theorem schwartz_moment (f : 𝓢(ℝ, V)) :
    moment (transform f) = energy (derivCLM ℂ V f) := by sorry

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem cell_regular (p : ℝ → V) (hp : Continuous p) (h : ℝ) (j : ℤ) :
    Integrable ((cell h j).indicator p) ∧ MemLp ((cell h j).indicator p) 2 volume := by sorry

omit [CompleteSpace V] in
theorem projection_regular (N : ℕ) [NeZero N] (f : ℝ → V) :
    Integrable (projected N f) ∧ MemLp (projected N f) 2 volume ∧
    Integrable (weighted (projected N f)) ∧ MemLp (weighted (projected N f)) 2 volume := by sorry

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem square_integrable (hf : MemLp f 2 volume) : Integrable (fun x => ‖f x‖^2) := by sorry

/-- The two approximation terms of (E.1), with an explicit numerical constant
and no analytic side conditions. -/
theorem schwartz_squared (N : ℕ) [NeZero N] (hN : Even N) (hsize : 16 ≤ N)
    (f : 𝓢(ℝ, V)) :
    (∑ i : ZMod N, ‖DE f i - encode (spacing N) (transform f) (signed i)‖^2)
      + energy (⇑f - projected N f) ≤
        64 * spacing N^2 * (energy f + moment f + energy (derivCLM ℂ V f)) := by sorry

theorem energy_schwartz (f : 𝓢(ℝ, V)) : energy f = ‖f.toLp 2‖^2 := by sorry

theorem schwartz_error (N : ℕ) [NeZero N] (hN : Even N) (hsize : 16 ≤ N)
    (f : 𝓢(ℝ, V)) :
    √(∑ i : ZMod N, ‖DE f i - encode (spacing N) (transform f) (signed i)‖^2)
      + √(energy (⇑f - projected N f)) ≤
      12 * spacing N * (‖f.toLp 2‖ + ‖(Errors.coordinate f).toLp 2‖ +
        ‖(derivCLM ℂ V f).toLp 2‖) := by sorry

end FourierSchur.GridFourier

end
end

-- Hermite Integral
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Orthogonality of the coordinate states of (7.3)

All polynomial moments of each product are integrable. Integration by
parts on the whole real line then identifies the raising and lowering
matrix elements, including the vacuum boundary.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HermiteIntegral
open FourierSchur.HermiteState MeasureTheory
open scoped Real

theorem vacuum_density (x : ℝ) :
    wave 0 x * wave 0 x = (√π)⁻¹ * Real.exp (-1 * x ^ 2) := by sorry

theorem vacuum_moments (k : ℕ) :
    Integrable (fun x : ℝ => x^k * wave 0 x * wave 0 x) := by sorry

theorem vacuum_inner : (∫ x, wave 0 x * wave 0 x) = 1 := by sorry

theorem raise_moments (f : ℝ → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x : ℝ => x^k * wave 0 x * f x))
    (n k : ℕ) : Integrable (fun x : ℝ => x^k * wave n x * f x) := by sorry

theorem integrable_moments (n m k : ℕ) :
    Integrable (fun x : ℝ => x^k * wave n x * wave m x) := by sorry

theorem integrable_wave (n m : ℕ) :
    Integrable (fun x => wave n x * wave m x) := by sorry

def slope (n : ℕ) (x : ℝ) : ℝ := √2 * (√(n:ℝ) * wave (n-1) x) - x * wave n x

theorem slope_integrable (n m : ℕ) : Integrable (slope n * wave m) := by sorry

theorem product_slope (n m : ℕ) (x : ℝ) :
    slope n x * wave m x + wave n x * slope m x =
    √2 * (√(m:ℝ) * (wave n x * wave (m-1) x) -
      √((n:ℝ)+1) * (wave (n+1) x * wave m x)) := by sorry

theorem ladder (n m : ℕ) :
    √((n:ℝ)+1) * (∫ x, wave (n+1) x * wave m x) =
    √(m:ℝ) * (∫ x, wave n x * wave (m-1) x) := by sorry

theorem vacuum_right (n : ℕ) : (∫ x, wave (n+1) x * wave 0 x) = 0 := by sorry

theorem wave_inner (n m : ℕ) :
    (∫ x, wave n x * wave m x) = if n = m then 1 else 0 := by sorry

end FourierSchur.HermiteIntegral

end
end

-- Pulse Coordinate Multiplier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Local bounded multiplication in a quadrature basis
Truncation is used only to solve a strong differential equation in L².
No boundedness is required of the original field on the full space.
-/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace FourierSchur.PulseCoordinate
open MeasureTheory Filter NormedSpace
open scoped Classical Topology
variable {X H : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure BoundedField (X H : Type) [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  op : X → H →L[ℂ] H
  measurable : AEStronglyMeasurable op μ
  bound : ℝ
  nonneg : 0 ≤ bound
  le : ∀ x, ‖op x‖ ≤ bound

namespace BoundedField
variable (M : BoundedField X H μ)

theorem mem (v : Lp H 2 μ) : MemLp (fun x => M.op x (v x)) 2 μ := by sorry

def action (v : Lp H 2 μ) : Lp H 2 μ := (M.mem v).toLp _

theorem action_ae (v : Lp H 2 μ) :
    ⇑(M.action v) =ᵐ[μ] fun x => M.op x (v x) := by sorry

theorem norm_action (v : Lp H 2 μ) : ‖M.action v‖ ≤ M.bound * ‖v‖ := by sorry

def mult : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  LinearMap.mkContinuous
    ({ toFun := M.action
       map_add' := by
         intro v w
         apply Lp.ext
         filter_upwards [M.action_ae (v+w),M.action_ae v,M.action_ae w,
           Lp.coeFn_add v w,Lp.coeFn_add (M.action v) (M.action w)] with x h a b c d
         rw [h,d,c,Pi.add_apply,Pi.add_apply,a,b,map_add]
       map_smul' := by
         intro z v
         apply Lp.ext
         filter_upwards [M.action_ae (z • v),M.action_ae v,Lp.coeFn_smul z v,
           Lp.coeFn_smul z (M.action v)] with x h a b c
         rw [RingHom.id_apply,h,c,b,Pi.smul_apply,Pi.smul_apply,a,map_smul]
     } : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ) M.bound M.norm_action

theorem mult_ae (v : Lp H 2 μ) :
    ⇑(M.mult v) =ᵐ[μ] fun x => M.op x (v x) := by sorry

end BoundedField
end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Compression to the actual routed group
Principal submatrices cannot increase the Euclidean operator norm. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseCoordinate
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def embedLetters (e : κ ↪ ι) : Matrix ι κ ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

theorem embed_isometry (e : κ ↪ ι) :
    (embedLetters e)ᴴ * embedLetters e = 1 := by sorry

theorem embed_restrict (e : κ ↪ ι) (Z : Matrix ι ι ℂ) :
    (embedLetters e)ᴴ * Z * embedLetters e = Z.submatrix e e := by sorry

theorem norm_restrict (e : κ ↪ ι) (Z : Matrix ι ι ℂ) : ‖Z.submatrix e e‖ ≤ ‖Z‖ := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Derivative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Holomorphic estimates in tubes around a real subspace. No bound on
the real part of the spectral parameter is used. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchwartzBounds
open NormedSpace Metric Set Function
open scoped ContDiff
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℂ A]
  [CompleteSpace A]

theorem smooth_exp {D : Type} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D] :
    ContDiff ℂ ∞ (exp : D → D) := by sorry

theorem uniform_complex {x : A} (hx : BoundedOrbit x) (n : ℕ) (z : A) (R : ℝ)
    (hz : dist z x ≤ R) :
    ‖iteratedFDeriv ℂ n exp z‖ ≤ 2^n * Real.exp (R + n) := by sorry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniform_real {x : A} (hx : BoundedOrbit x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n exp x‖ ≤ 2^n * Real.exp n := by sorry

theorem temperate (B : E →L[ℝ] A) (hB : ∀ x, BoundedOrbit (B x)) :
    HasTemperateGrowth (exp ∘ B) := by sorry

end FourierSchur.SchwartzBounds

end

/-! Invertible Schwartz multipliers for real linear fields of
skew-adjoint generators. No dimension or spectral-gap hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchwartzBounds
open NormedSpace
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem orbit_of_skew {A : H →L[ℂ] H} (h : star A = -A) : BoundedOrbit A := by sorry

variable (B : E →L[ℝ] H →L[ℂ] H) (hB : ∀ x, star (B x) = -B x)
include hB in
theorem exp_temperate (t : ℝ) :
    Function.HasTemperateGrowth (fun x => exp (t • B x)) := by sorry

def multiply (t : ℝ) : SchwartzMap E H →L[ℂ] SchwartzMap E H :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.apply ℂ H) (exp_temperate B hB t)

theorem multiply_at (t : ℝ) (f : SchwartzMap E H) (x : E) :
    multiply B hB t f x = exp (t • B x) (f x) := by sorry

theorem cancel (t : ℝ) (f : SchwartzMap E H) :
    multiply B hB (-t) (multiply B hB t f) = f := by sorry

def automorphism (t : ℝ) : SchwartzMap E H ≃L[ℂ] SchwartzMap E H where
  toLinearMap := (multiply B hB t).toLinearMap
  invFun := multiply B hB (-t)
  left_inv := cancel B hB t
  right_inv f := by
    have h := cancel B hB (-t) f
    rw [neg_neg] at h
    exact h
  continuous_toFun := (multiply B hB t).continuous
  continuous_invFun := (multiply B hB (-t)).continuous

theorem automorphism_at (t : ℝ) (f : SchwartzMap E H) (x : E) :
    automorphism B hB t f x = exp (t • B x) (f x) := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An almost-everywhere relation on the two L² sections. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace FourierSchur.SchwartzBounds
open SchwartzMap FourierTransform MeasureTheory WithLp
open scoped Real
variable {A : Type} [Fintype A] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [CompleteSpace V]

theorem frequency_qmp (A : Type) [Fintype A] :
    Measure.QuasiMeasurePreserving (frequency A) volume volume := by sorry

theorem frequency_symm_qmp (A : Type) [Fintype A] :
    Measure.QuasiMeasurePreserving (frequency A).symm volume volume := by sorry

def cycles (A : Type) [Fintype A] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] :
    Lp V 2 (volume : Measure (A → ℝ)) →ₗᵢ[ℂ] Lp V 2 (volume : Measure (EuclideanSpace ℝ A)) :=
  (Lp.fourierTransformₗᵢ _ _).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ ofLp (PiLp.volume_preserving_ofLp A))

def Paired (g h : Lp V 2 (volume : Measure (A → ℝ))) : Prop :=
  ∀ᵐ u ∂volume, h u = ((√(2*π))⁻¹ ^ Fintype.card A : ℝ) • cycles A V g (frequency A u)

theorem paired_zero : Paired (0 : Lp V 2 (volume : Measure (A → ℝ))) 0 := by sorry

theorem Paired.add {g h g' h' : Lp V 2 (volume : Measure (A → ℝ))}
    (h₁ : Paired g h) (h₂ : Paired g' h') : Paired (g + g') (h + h') := by sorry

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem pull_ae (g : Lp V 2 (volume : Measure (A → ℝ))) :
    ⇑(Lp.compMeasurePreserving ofLp (PiLp.volume_preserving_ofLp A) g) =ᵐ[volume] g ∘ ofLp := by sorry

theorem Paired.transform_iff {g h : Lp V 2 (volume : Measure (A → ℝ))}
    (hp : Paired g h) (f : 𝓢(A → ℝ,V)) :
    (∀ᵐ u ∂volume, g u = f u) ↔ (∀ᵐ u ∂volume, h u = transform A V f u) := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Isometry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unitarity of the angular transform including the case of no modes. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory FourierTransform SchwartzMap WithLp
open scoped Real InnerProductSpace
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem pull_norm (f : 𝓢(A → ℝ, V)) : ‖(pull A V f).toLp 2‖ = ‖f.toLp 2‖ := by sorry

theorem normalize_norm (f : 𝓢(EuclideanSpace ℝ A,V)) :
    ‖(normalize A V f).toLp 2‖ = ‖f.toLp 2‖ := by sorry

variable [CompleteSpace V]

theorem transform_norm (f : 𝓢(A → ℝ,V)) :
    ‖(transform A V f).toLp 2‖ = ‖f.toLp 2‖ := by sorry

def angular (A V : Type) [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] :
    Lp (α:=A → ℝ) V 2 ≃ₗᵢ[ℂ] Lp (α:=A → ℝ) V 2 :=
  (transform A V).toLinearEquiv.extendOfIsometry
    (toLpCLM ℂ (E:=A → ℝ) V 2 volume) (toLpCLM ℂ (E:=A → ℝ) V 2 volume)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    transform_norm

theorem angular_toLp (f : 𝓢(A → ℝ,V)) :
    angular A V (f.toLp 2) = (transform A V f).toLp 2 := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Grid Operators
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Operators in Appendix E.1, including arbitrary Hilbert-valued fibers. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory SchwartzMap Finset
open scoped ComplexConjugate InnerProductSpace Real
namespace FourierSchur.GridOperators

open FourierSchur.Grid FourierSchur.GridFourier

abbrev Data (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure ℝ)
abbrev Samples (N : ℕ) (V : Type*) := Errors.Register (ZMod N) V

variable {N : ℕ} [NeZero N] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def applyKernel (K : ZMod N → ZMod N → ℂ) (x : Samples N V) : Samples N V :=
  WithLp.toLp 2 (fun i => ∑ j, K i j • x j)

theorem applyKernel_eval (K : ZMod N → ZMod N → ℂ) (x : Samples N V) (i : ZMod N) :
    applyKernel K x i = ∑ j, K i j • x j := by sorry

theorem applyKernel_inverse (A B : ZMod N → ZMod N → ℂ)
    (hab : ∀ i k, ∑ j, A i j * B j k = if i = k then 1 else 0)
    (x : Samples N V) : applyKernel A (applyKernel B x) = x := by sorry

def inverseKernel (i j : ZMod N) : ℂ := conj (gridDFT j i)

theorem inverse_left (x : Samples N V) : applyKernel inverseKernel (applyKernel gridDFT x) = x := by sorry

theorem inverse_right (x : Samples N V) : applyKernel gridDFT (applyKernel inverseKernel x) = x := by sorry

theorem inner_kernel (x y : Samples N V) :
    ⟪applyKernel gridDFT x, y⟫_ℂ = ⟪x, applyKernel inverseKernel y⟫_ℂ := by sorry

/-- The centered finite Fourier transform is unitary, also for Hilbert-valued
samples. The inverse is the explicit conjugate-transposed kernel. -/
def D (N : ℕ) [NeZero N] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Samples N V ≃ₗᵢ[ℂ] Samples N V where
  toFun := applyKernel gridDFT
  invFun := applyKernel inverseKernel
  left_inv := inverse_left
  right_inv := inverse_right
  map_add' x y := by
    ext i
    simp only [applyKernel_eval, PiLp.add_apply, smul_add, sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [applyKernel_eval, PiLp.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl (fun j _ => smul_comm _ _ _)
  norm_map' x := by
    change ‖applyKernel gridDFT x‖ = ‖x‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_kernel, inverse_left,
      ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

theorem D_unitary (x y : Samples N V) : ⟪D N V x, D N V y⟫_ℂ = ⟪x,y⟫_ℂ := by sorry

omit [InnerProductSpace ℂ V] in
theorem on_cell {f : ℝ → V} (hf : MemLp f 2 volume) (h : ℝ) (j : ℤ) :
    IntegrableOn f (cell h j) volume := by sorry

theorem encode_congr {f g : ℝ → V} (hf : f =ᵐ[volume] g) (h : ℝ) (j : ℤ) :
    encode h f j = encode h g j := by sorry

def sampleLinear (N : ℕ) [NeZero N] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Data V →ₗ[ℂ] Samples N V where
  toFun u := WithLp.toLp 2 (fun i => encode (spacing N) u (signed i))
  map_add' u v := by
    ext i
    change encode (spacing N) (u+v : Data V) (signed i) =
      encode (spacing N) u (signed i) + encode (spacing N) v (signed i)
    rw [encode_congr (Lp.coeFn_add u v)]
    unfold encode
    simp only [Pi.add_apply]
    rw [integral_add (on_cell (Lp.memLp u) _ _) (on_cell (Lp.memLp v) _ _), smul_add]
  map_smul' c u := by
    ext i
    change encode (spacing N) (c • u : Data V) (signed i) = c • encode (spacing N) u (signed i)
    rw [encode_congr (Lp.coeFn_smul c u)]
    unfold encode
    simp only [Pi.smul_apply]
    rw [integral_smul, smul_comm]

theorem sample_bound (N : ℕ) [NeZero N] (u : Data V) : ‖sampleLinear N V u‖ ≤ ‖u‖ := by sorry

/-- Normalized cell averaging on L². -/
def E (N : ℕ) [NeZero N] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Data V →L[ℂ] Samples N V :=
  (sampleLinear N V).mkContinuous 1 (by intro x; rw [one_mul]; exact sample_bound N x)

theorem E_contraction (N : ℕ) [NeZero N] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : ‖E N V‖ ≤ 1 := by sorry

theorem E_eval (N : ℕ) [NeZero N] (u : Data V) (i : ZMod N) :
    E N V u i = encode (spacing N) u (signed i) := by sorry

variable [CompleteSpace V]

/-- Piecewise constant reconstruction as an L² vector. -/
def projectionLp (N : ℕ) [NeZero N] (f : ℝ → V) : Data V :=
  (projection_regular N f).2.1.toLp (projected N f)

theorem projectionLp_inner (N : ℕ) [NeZero N] (f : ℝ → V) (u : Data V) :
    ⟪projectionLp N f, u⟫_ℂ =
      ∑ i : ZMod N, ⟪Grid.average (spacing N) f (signed i),
        ∫ x in cell (spacing N) (signed i), u x⟫_ℂ := by sorry

omit [CompleteSpace V] in
theorem cell_inner (h : ℝ) (hh : 0 < h) (f g : ℝ → V) (j : ℤ) :
    ⟪encode h f j, encode h g j⟫_ℂ =
      ⟪Grid.average h f j, ∫ x in cell h j, g x⟫_ℂ := by sorry

/-- The actual Hilbert adjoint composite E†E is exactly the piecewise constant
function that occurs in the grid estimate. -/
theorem adjoint_composite (N : ℕ) [NeZero N] (u : Data V) :
    ContinuousLinearMap.adjoint (E N V) (E N V u) = projectionLp N u := by sorry

omit [CompleteSpace V] in
theorem E_representative (N : ℕ) [NeZero N] (u : Data V) {f : ℝ → V}
    (he : (u : ℝ → V) =ᵐ[volume] f) (i : ZMod N) :
    E N V u i = encode (spacing N) f (signed i) := by sorry

theorem adjoint_representative (N : ℕ) [NeZero N] (u : Data V) {f : ℝ → V}
    (he : (u : ℝ → V) =ᵐ[volume] f) :
    (ContinuousLinearMap.adjoint (E N V) (E N V u) : ℝ → V) =ᵐ[volume] projected N f := by sorry

theorem reconstruction_norm (N : ℕ) [NeZero N] (u : Data V) {f : ℝ → V}
    (he : (u : ℝ → V) =ᵐ[volume] f) :
    ‖ContinuousLinearMap.adjoint (E N V) (E N V u) - u‖ = √(energy (f - projected N f)) := by sorry

theorem fourier_norm (N : ℕ) [NeZero N] (f : 𝓢(ℝ, V)) :
    ‖D N V (E N V (f.toLp 2 volume)) - E N V (Errors.radianUnitary V (f.toLp 2 volume))‖ =
      √(∑ i : ZMod N, ‖DE f i - encode (spacing N) (transform f) (signed i)‖^2) := by sorry

/-- Lemma E.1, equation (E.1), literally in L² and finite Hilbert-sum norms.
The constant applies uniformly to all complex Hilbert spaces of values. -/
theorem operator_error (N : ℕ) [NeZero N] (hN : Even N) (hsize : 16 ≤ N)
    (f : 𝓢(ℝ, V)) :
    ‖D N V (E N V (f.toLp 2 volume)) - E N V (Errors.radianUnitary V (f.toLp 2 volume))‖ +
      ‖ContinuousLinearMap.adjoint (E N V) (E N V (f.toLp 2 volume)) - f.toLp 2 volume‖ ≤
      12 * spacing N * (‖f.toLp 2 volume‖ + ‖(Errors.coordinate f).toLp 2 volume‖ +
        ‖(derivCLM ℂ V f).toLp 2 volume‖) := by sorry

/-- The grid size and quantifier in the manuscript. -/
theorem lemma_E_1_approximation (κ : ℕ) (hκ : 2 ≤ κ) (f : 𝓢(ℝ, V)) :
    let N : ℕ := 2^(2*κ)
    ‖D N V (E N V (f.toLp 2 volume)) - E N V (Errors.radianUnitary V (f.toLp 2 volume))‖ +
      ‖ContinuousLinearMap.adjoint (E N V) (E N V (f.toLp 2 volume)) - f.toLp 2 volume‖ ≤
      12 * spacing N * (‖f.toLp 2 volume‖ + ‖(Errors.coordinate f).toLp 2 volume‖ +
        ‖(derivCLM ℂ V f).toLp 2 volume‖) := by sorry

end FourierSchur.GridOperators

end
end

-- Fock Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The set-zero projector of §7.1, collective letter operators and
their duals on the algebraic tensor product with an auxiliary space. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Collective
namespace FourierSchur.FockWords

section Assemble

variable {I R : Type*} [DecidableEq I] [Ring R] [StarRing R]

/-- Relations of a letter action and its set-zero projector before
choosing the auxiliary creation operators. -/
structure Sector (A : I ⊕ I → I ⊕ I → R) (P : R) : Prop where
  law : UnitsLaw A
  adj : AdjointUnits A
  preserves : ∀ u v, Commute P (A (.inl u) (.inl v))
  vanishesL : ∀ u v, P * A (.inr u) (.inr v) = 0
  vanishesR : ∀ u v, A (.inr u) (.inr v) * P = 0

theorem sector_dual {A : I ⊕ I → I ⊕ I → R} {P : R} (h : Sector A P) :
    Sector (dual A) P := by sorry

omit [DecidableEq I] [StarRing R] in
theorem independent_dual {A B : I → I → R} (h : Independent A B) :
    Independent A (dual B) := by sorry

variable [Fintype I]

/-- Assemble a collective block from the primitive entry commutations. -/
theorem assemble {A : I ⊕ I → I ⊕ I → R} {F G : I → I → R} {P : R}
    (h : Sector A P)
    (hf : ∀ u v i j, Commute (A u v) (F i j))
    (hg : ∀ u v i j, Commute (A u v) (G i j))
    (hpf : ∀ i j, Commute P (F i j))
    (hpg : ∀ i j, Commute P (G i j)) : InputBlock A F G P := by sorry

end Assemble

open FourierSchur.Fock
section Words

abbrev Space (S I Y : Type*) := (S → I ⊕ I) × Y

variable {S I Y : Type*} [DecidableEq S] [DecidableEq I]

/-- Matrix unit on a particular occupied site, identity on auxiliary labels. -/
def replacement (Y : Type*) (a : S) (u v : I ⊕ I) : Lin (Space S I Y) :=
  columns fun x => if v = x.1 a then basis (Function.update x.1 a u, x.2) else 0

theorem adj_replacement (Y : Type*) (a : S) (u v : I ⊕ I) :
    Adj (replacement Y a u v) (replacement Y a v u) := by sorry

def wordSite (Y : Type*) (a : S) (u v : I ⊕ I) : Op (Space S I Y) :=
  ⟨_,_,adj_replacement Y a u v⟩

theorem site_basis (a : S) (u v : I ⊕ I) (x : Space S I Y) :
    act (wordSite Y a u v) (basis x) =
      if v = x.1 a then basis (Function.update x.1 a u, x.2) else 0 := by sorry

theorem site_star (Y : Type*) (a : S) (u v : I ⊕ I) :
    star (wordSite Y a u v) = wordSite Y a v u := by sorry

theorem replacement_mul (Y : Type*) (a : S) (u v i j : I ⊕ I) :
    wordSite Y a u v * wordSite Y a i j =
      if v = i then wordSite Y a u j else 0 := by sorry

theorem replacement_commute (Y : Type*) {a b : S} (hab : a ≠ b) (u v i j : I ⊕ I) :
    Commute (wordSite Y a u v) (wordSite Y b i j) := by sorry

def wordUnits (Y : Type*) (t : Finset S) (u v : I ⊕ I) : Op (Space S I Y) :=
  ∑ a ∈ t, wordSite Y a u v

theorem wordUnits_law (Y : Type*) (t : Finset S) :
    UnitsLaw (wordUnits (I := I) Y t) := by sorry

theorem wordUnits_star (Y : Type*) (t : Finset S) :
    AdjointUnits (wordUnits (I := I) Y t) := by sorry

theorem independent_words (Y : Type*) (s t : Finset S) (hd : Disjoint s t) :
    Independent (wordUnits (I := I) Y s) (wordUnits Y t) := by sorry

theorem independent_dual_words (Y : Type*) (s t : Finset S) (hd : Disjoint s t) :
    Independent (wordUnits (I := I) Y s) (dual (wordUnits Y t)) := by sorry

def clean (x : S → I ⊕ I) : Prop := ∀ a, ∃ u, x a = Sum.inl u

def P (S I Y : Type*) : Op (Space S I Y) := project (fun x => clean x.1)

omit [DecidableEq S] [DecidableEq I] in
theorem P_basis (x : Space S I Y) :
    act (P S I Y) (basis x) = if clean x.1 then basis x else 0 := by sorry

theorem P_star (S I Y : Type*) : star (P S I Y) = P S I Y := by sorry

omit [DecidableEq S] [DecidableEq I] in
theorem P_idem (S I Y : Type*) : P S I Y * P S I Y = P S I Y := by sorry

omit [DecidableEq I] in
theorem update_clean (x : S → I ⊕ I) (a : S) (u v : I) (hv : Sum.inl v = x a) :
    clean (Function.update x a (Sum.inl u)) ↔ clean x := by sorry

omit [DecidableEq S] [DecidableEq I] in
theorem dirty (x : S → I ⊕ I) (a : S) (u : I) (h : Sum.inr u = x a) :
    ¬clean x := by sorry

theorem active_site (Y : Type*) (a : S) (u v : I) :
    Commute (P S I Y) (wordSite Y a (Sum.inl u) (Sum.inl v)) := by sorry

theorem inactive_site_left (Y : Type*) (a : S) (u v : I) :
    P S I Y * wordSite Y a (Sum.inr u) (Sum.inr v) = 0 := by sorry

theorem inactive_site_right (Y : Type*) (a : S) (u v : I) :
    wordSite Y a (Sum.inr u) (Sum.inr v) * P S I Y = 0 := by sorry

theorem word_sector (Y : Type*) (t : Finset S) :
    Sector (wordUnits Y t) (P S I Y) := by sorry

variable [Fintype I]

/-- The input block needed by the grouped commutator for an ordinary word.
Only the commutations of the auxiliary operators with letter replacements
and with the data projector are required. -/
theorem word_input (t : Finset S) {F G : I → I → Op (Space S I Y)}
    (hf : ∀ a u v i j, Commute (wordSite Y a u v) (F i j))
    (hg : ∀ a u v i j, Commute (wordSite Y a u v) (G i j))
    (hpf : ∀ i j, Commute (P S I Y) (F i j))
    (hpg : ∀ i j, Commute (P S I Y) (G i j)) :
    InputBlock (wordUnits Y t) F G (P S I Y) := by sorry

/-- The same block, with the negative transpose on the alphabet. -/
theorem dual_input (t : Finset S) {F G : I → I → Op (Space S I Y)}
    (hf : ∀ a u v i j, Commute (wordSite Y a u v) (F i j))
    (hg : ∀ a u v i j, Commute (wordSite Y a u v) (G i j))
    (hpf : ∀ i j, Commute (P S I Y) (F i j))
    (hpg : ∀ i j, Commute (P S I Y) (G i j)) :
    InputBlock (dual (wordUnits Y t)) F G (P S I Y) := by sorry

end Words

section Embedding
variable {S I Y : Type*}

/-- Place all data in set zero and append the specified auxiliary basis state. -/
def embed (y : Y) : WordSpace S I →ₗ[ℂ] Vec (Space S I Y) :=
  Finsupp.lift (Vec (Space S I Y)) ℂ _ fun x => basis ((Sum.inl ∘ x),y)

theorem embed_ket (y : Y) (x : S → I) : embed y (ket x) = basis (Sum.inl ∘ x,y) := by sorry

theorem embed_ext {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (a b : WordSpace S I →ₗ[ℂ] V) (h : ∀ x, a (ket x) = b (ket x)) : a = b := by sorry

theorem P_embed (y : Y) (v : WordSpace S I) :
    act (P S I Y) (embed y v) = embed y v := by sorry

variable [DecidableEq S] [DecidableEq I]

theorem site_embed (y : Y) (v : WordSpace S I) (a : S) (u w : I) :
    act (wordSite Y a (.inl u) (.inl w)) (embed y v) = embed y (site a u w v) := by sorry

theorem units_embed (y : Y) (v : WordSpace S I) (t : Finset S) (u w : I) :
    act (wordUnits Y t (.inl u) (.inl w)) (embed y v) = embed y (units t u w v) := by sorry

variable [Fintype I]

theorem swap_embed (y : Y) (v : WordSpace S I) (s t : Finset S) :
    act (swapSum (block (wordUnits Y s) Sum.inl Sum.inl)
      (block (wordUnits Y t) Sum.inl Sum.inl)) (embed y v) =
      embed y (swapSum (units s) (units t) v) := by sorry

theorem contraction_embed (y : Y) (v : WordSpace S I) (s t : Finset S) :
    act (swapSum (block (wordUnits Y s) Sum.inl Sum.inl)
      (block (dual (wordUnits Y t)) Sum.inl Sum.inl)) (embed y v) =
      embed y (-(contractSum (units s) (units t) v)) := by sorry

end Embedding

end FourierSchur.FockWords

end
end

-- Haar Final Param Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # H.1. Explicit tail estimates for the two pulse promises

The factor exp(4aL) and the exponent degree c are exactly those of
the even moments in (7.8). The two exceptional sets need not be disjoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.HaarFinalParam
variable {L c b M : ℕ} {A a : ℝ}

/-- A fixed polynomial threshold suffices simultaneously for every target
exponential rate A, once L is past the displayed constant. -/
theorem tail_exp (hL : 240 ≤ L) (hl : Real.exp (A+4*a) ≤ L) (c : ℕ) :
    Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L / ((L:ℝ)^(degree c))^(2*L) ≤
      Real.exp (-(A*L)) := by sorry

/-- Markov's inequality for an orthogonal family, with the same moment
bound for the width and coordinate observables. -/
theorem sector_tail {ι E : Type*} [NormedAddCommGroup E]
    (hL : 240 ≤ L) (hl : Real.exp (A+4*a) ≤ L)
    (B S : Finset ι) (x : ι → E) (y : ι → ℝ) (bad : E)
    (hB : B ⊆ S) (he : ‖bad‖^2 = ∑ i ∈ B, ‖x i‖^2)
    (hy : ∀ i ∈ B, (L:ℝ)^(degree c) ≤ y i)
    (hm : (∑ i ∈ S, (y i ^ (2*L) * ‖x i‖)^2) ≤
      (Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L)^2) :
    ‖bad‖ ≤ Real.exp (-(A*L)) := by sorry

/-- Four times the per-sector bound covers both bad components, each
acted on by the difference of two isometries. Allow the same budget once
more for the good-region error, then sum over all pulses. -/
theorem two_sector_budget (hL : 240 ≤ L) (hM : M ≤ L^b) (A : ℝ) :
    (M:ℝ) * (5 * Real.exp (-((A+b+1)*L))) ≤ Real.exp (-(A*L)) := by sorry

theorem two_sector_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : 240 ≤ L) (hM : M ≤ L^b) (A : ℝ)
    (ideal compiled : ℕ → E →ₗᵢ[ℝ] E)
    (v u good width coordinate : ℕ → E)
    (hinit : u 0 = v 0)
    (hv : ∀ i < M, v (i+1) = ideal i (v i))
    (hu : ∀ i < M, u (i+1) = compiled i (u i))
    (hsplit : ∀ i < M, v i = good i + (width i + coordinate i))
    (hg : ∀ i < M, ‖compiled i (good i) - ideal i (good i)‖ ≤ Real.exp (-((A+b+1)*L)))
    (hw : ∀ i < M, ‖width i‖ ≤ Real.exp (-((A+b+1)*L)))
    (hz : ∀ i < M, ‖coordinate i‖ ≤ Real.exp (-((A+b+1)*L))) :
    ‖u M - v M‖ ≤ Real.exp (-(A*L)) := by sorry

end FourierSchur.HaarFinalParam

end
end

-- Pulse Coordinate Exponential
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exponentiating a bounded field on vector-valued L²
The series converges in L². A subsequence of its partial sums identifies
the result with the fibrewise exponential almost everywhere.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 380000
noncomputable section
namespace FourierSchur.PulseCoordinate
open MeasureTheory Filter NormedSpace
open scoped Classical Topology
variable {X H : Type} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem exp_partials [CompleteSpace H] (A : H →L[ℂ] H) (w : H) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • ((A ^ i) w))
      atTop (𝓝 ((exp A) w)) := by sorry

theorem exp_curve [CompleteSpace H] (A : H →L[ℂ] H) (f : ℝ → H)
    (hd : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    f t = exp (t • A) (f 0) := by sorry

def orbit (A : H →L[ℂ] H) (t : ℝ) (v : H) : H := exp (t • A) v

namespace BoundedField
variable (M : BoundedField X H μ)

theorem powers_ae (t : ℝ) (v : Lp H 2 μ) (i : ℕ) :
    ⇑(((t • M.mult)^i) v) =ᵐ[μ] fun x => ((t • M.op x)^i) (v x) := by sorry

theorem exp_ae [CompleteSpace H] (t : ℝ) (v : Lp H 2 μ) :
    ⇑(orbit M.mult t v) =ᵐ[μ] fun x => exp (t • M.op x) (v x) := by sorry

end BoundedField
end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Extend
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unitary transport of a Schwartz automorphism to the position basis. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory SchwartzMap

section Basis
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

def switch (A V : Type) [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (q : Bool) : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V :=
  if q then transform A V else ContinuousLinearEquiv.refl ℂ _

theorem switch_norm (q : Bool) (f : SchwartzMap (A → ℝ) V) :
    ‖(switch A V q f).toLp 2‖ = ‖f.toLp 2‖ := by sorry

variable (q : Bool) (T : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V)

def transport : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V :=
  ((switch A V q).trans T).trans (switch A V q).symm

theorem transport_read (f : SchwartzMap (A → ℝ) V) :
    switch A V q (transport q T f) = T (switch A V q f) := by sorry

theorem transport_norm (hT : ∀ f, ‖(T f).toLp 2‖ = ‖f.toLp 2‖) (f : SchwartzMap (A → ℝ) V) :
    ‖(transport q T f).toLp 2‖ = ‖f.toLp 2‖ := by sorry

end Basis

section Extension
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]
  (T : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V)
  (hT : ∀ f, ‖(T f).toLp 2‖ = ‖f.toLp 2‖)

def extendUnitary : Lp (α:=A → ℝ) V 2 ≃ₗᵢ[ℂ] Lp (α:=A → ℝ) V 2 :=
  T.toLinearEquiv.extendOfIsometry
    (toLpCLM ℂ (E:=A → ℝ) V 2 volume) (toLpCLM ℂ (E:=A → ℝ) V 2 volume)
    (denseRange_toLpCLM (p:=2) (E:=A → ℝ) (F:=V) (μ:=volume) ENNReal.ofNat_ne_top)
    (denseRange_toLpCLM (p:=2) (E:=A → ℝ) (F:=V) (μ:=volume) ENNReal.ofNat_ne_top) hT

theorem extendUnitary_toLp (f : SchwartzMap (A → ℝ) V) :
    extendUnitary T hT (f.toLp 2) = (T f).toLp 2 := by sorry

end Extension

section Model
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Joint specification on Schwartz functions and all of Hilbert space. -/
structure Realization (q : Bool) (B T : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V)
    (U : Lp (α:=A → ℝ) V 2 ≃ₗᵢ[ℂ] Lp (α:=A → ℝ) V 2) : Prop where
  conjugates : ∀ f, switch A V q (T f) = B (switch A V q f)
  exact_action : ∀ f, U (SchwartzMap.toLp f 2) = (T f).toLp 2
  preserves_norm : ∀ f, ‖(T f).toLp 2‖ = ‖f.toLp 2‖
  invariant :
    let S := Set.range (fun f : SchwartzMap (A → ℝ) V => f.toLp 2)
    U '' S = S

variable (q : Bool) (T : SchwartzMap (A → ℝ) V ≃L[ℂ] SchwartzMap (A → ℝ) V)
  (hT : ∀ f, ‖(T f).toLp 2‖ = ‖f.toLp 2‖)

def unitaryTransport : Lp (α:=A → ℝ) V 2 ≃ₗᵢ[ℂ] Lp (α:=A → ℝ) V 2 :=
  extendUnitary (transport q T) (transport_norm q T hT)

theorem transport_realization :
    Realization q T (transport q T) (unitaryTransport q T hT) := by sorry

end Model

end FourierSchur.SchwartzBounds

end
end

-- Schwartz Bounds Fourier Paired
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The almost-everywhere relation is exactly the graph of the angular unitary. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory SchwartzMap FourierTransform WithLp
open scoped Real
variable {A V : Type} [Fintype A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

theorem angular_paired (g : Lp V 2 (volume : Measure (A → ℝ))) :
    Paired g (angular A V g) := by sorry

theorem Paired.eq_angular {g h : Lp V 2 (volume : Measure (A → ℝ))}
    (hp : Paired g h) : h = angular A V g := by sorry

end FourierSchur.SchwartzBounds

end
end
