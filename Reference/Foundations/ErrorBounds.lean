import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- Errors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Clean-workspace error, hybrid arguments, direct sums and channel estimates.
The space of allowed inputs is itself the domain of a linear isometry. This
retains the entire ancilla state and makes restriction to a promise subspace
explicit. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Errors
open ContinuousLinearMap

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- ι includes the initialization of all workspace, and v includes the
required final workspace. The physical circuit acts on the ambient space. -/
def Implements (u : H ≃ₗᵢ[ℂ] H) (ι v : E →ₗᵢ[ℂ] H) (δ : ℝ) : Prop :=
  ∀ x, ‖x‖ = 1 → ‖u (ι x) - v x‖ ≤ δ

theorem implements_iff_norm (u : H ≃ₗᵢ[ℂ] H) (ι v : E →ₗᵢ[ℂ] H)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Implements u ι v δ ↔
      ‖(u.toLinearIsometry.comp ι).toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ := by sorry

/-- Reversal starts on the ideal image, even for inexact implementations. -/
theorem implements_inverse (u : H ≃ₗᵢ[ℂ] H) (ι v : E →ₗᵢ[ℂ] H) (δ : ℝ) :
    Implements u ι v δ ↔ Implements u.symm v ι δ := by sorry

/-- One hybrid step. The local discrepancy is evaluated only on the ideal
trajectory, while the actual gate must be a contraction on the whole space. -/
theorem hybrid (u v : F →L[ℂ] H) (a b : E →L[ℂ] F) (hu : ‖u‖ ≤ 1) :
    ‖u.comp a - v.comp b‖ ≤ ‖a - b‖ + ‖(u - v).comp b‖ := by sorry

/-- Equation (A.1) for any number of gates, on the sequence of promised states.
The initial map may include the zero-ancilla embedding. -/
theorem telescoping (u v : ℕ → H →L[ℂ] H) (a b : ℕ → E →L[ℂ] H)
    (δ : ℕ → ℝ) (n : ℕ) (h₀ : a 0 = b 0)
    (ha : ∀ i < n, a (i+1) = (u i).comp (a i))
    (hb : ∀ i < n, b (i+1) = (v i).comp (b i))
    (hu : ∀ i < n, ‖u i‖ ≤ 1)
    (hδ : ∀ i < n, ‖(u i - v i).comp (b i)‖ ≤ δ i) :
    ‖a n - b n‖ ≤ ∑ i ∈ Finset.range n, δ i := by sorry

/-- Equation (A.2). No spectral hypothesis on the cutoff is needed. -/
theorem exceptional (a b : F →L[ℂ] H) (π : F →L[ℂ] F) (v : E →L[ℂ] F)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(a - b).comp v‖ ≤ ‖(a - b).comp (π.comp v)‖ +
      2 * ‖(ContinuousLinearMap.id ℂ F - π).comp v‖ := by sorry

section Reference
variable {ι : Type*} [Fintype ι]

abbrev Register (ι E : Type*) := PiLp 2 (fun _ : ι => E)

def blockLinear (t : ι → E →L[ℂ] F) : Register ι E →ₗ[ℂ] Register ι F where
  toFun x := WithLp.toLp 2 (fun i => t i (x i))
  map_add' x y := by ext i; exact map_add (t i) (x i) (y i)
  map_smul' c x := by ext i; exact map_smul (t i) c (x i)

theorem block_bound (t : ι → E →L[ℂ] F) {d : ℝ} (hd : 0 ≤ d) (ht : ∀ i, ‖t i‖ ≤ d)
    (x : Register ι E) : ‖blockLinear t x‖ ≤ d * ‖x‖ := by sorry

/-- The retained classical label is a coherent direct sum in the ℓ² norm. -/
def block (t : ι → E →L[ℂ] F) : Register ι E →L[ℂ] Register ι F :=
  (blockLinear t).mkContinuous (∑ i, ‖t i‖)
    (block_bound t (by positivity) fun i =>
      Finset.single_le_sum (f := fun j => ‖t j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i))

theorem block_apply (t : ι → E →L[ℂ] F) (x : Register ι E) (i : ι) :
    block t x i = t i (x i) := by sorry

theorem block_norm_le_iff (t : ι → E →L[ℂ] F) {d : ℝ} (hd : 0 ≤ d) :
    ‖block t‖ ≤ d ↔ ∀ i, ‖t i‖ ≤ d := by sorry

theorem block_sub (t s : ι → E →L[ℂ] F) :
    block t - block s = block (fun i => t i - s i) := by sorry

theorem reference_norm (ι : Type*) [Fintype ι] [Nonempty ι] (t : E →L[ℂ] F) :
    ‖block (fun _ : ι => t)‖ = ‖t‖ := by sorry

end Reference

section Channels

variable [CompleteSpace E] [CompleteSpace F]

/-- Observable action of an isometry in the Heisenberg picture. -/
def pull (u : E →L[ℂ] F) (x : F →L[ℂ] F) : E →L[ℂ] E :=
  (adjoint u).comp (x.comp u)

theorem pull_error (u v : E →L[ℂ] F) (x : F →L[ℂ] F)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖pull u x - pull v x‖ ≤ 2 * ‖u - v‖ := by sorry

/-- Diamond distance of the induced channels in the dual norm definition:
the completely bounded operator norm on observables, taking all finite
reference dimensions. The test observable need not be self-adjoint. -/
def diamondDistance (u v : E →L[ℂ] F) : ℝ :=
  sSup {d : ℝ | ∃ (r : ℕ) (x : Register (Fin r) F →L[ℂ] Register (Fin r) F), ‖x‖ ≤ 1 ∧
    d = ‖pull (block (fun _ : Fin r => u)) x - pull (block (fun _ : Fin r => v)) x‖}

set_option maxHeartbeats 1000000 in
/-- Lemma A.11, using trace/operator duality in the definition of the norm. -/
theorem induced_channel_error (u v : E →ₗᵢ[ℂ] F) {δ : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ) :
    diamondDistance u.toContinuousLinearMap v.toContinuousLinearMap ≤ 2 * δ := by sorry

end Channels

section Synthesis
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The SU embedding for synthesis with the phase retained on flag zero. -/
def flagged (u : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks u 0 0 uᴴ

theorem flagged_special_unitary (u : Matrix ι ι ℂ)
    (hl : uᴴ * u = 1) (hr : u * uᴴ = 1) :
    (flagged u)ᴴ * flagged u = 1 ∧ (flagged u).det = 1 := by sorry

omit [DecidableEq ι] in
theorem flagged_zero (u : Matrix ι ι ℂ) (x : ι → ℂ) :
    flagged u *ᵥ Sum.elim x 0 = Sum.elim (u *ᵥ x) 0 := by sorry

/-- Synthesis errors are on the ideal states with flags initialized. -/
theorem synthesis_error (u v : ℕ → H →L[ℂ] H) (a b : ℕ → E →L[ℂ] H)
    (δ : ℝ) (n : ℕ) (hn : 0 < n) (h₀ : a 0 = b 0)
    (ha : ∀ i < n, a (i+1) = (u i).comp (a i))
    (hb : ∀ i < n, b (i+1) = (v i).comp (b i))
    (hu : ∀ i < n, ‖u i‖ ≤ 1)
    (hδ : ∀ i < n, ‖(u i - v i).comp (b i)‖ ≤ δ / n) :
    ‖a n - b n‖ ≤ δ := by sorry

end Synthesis

section Amplification

open Real
open scoped InnerProductSpace

/-- The input reflection conjugated by preparation, with the sign fixed to
be positive on the prepared ray. -/
def rayReflection (v x : H) : H := (2 * ⟪v, x⟫_ℂ) • v - x

def superposition (a b : H) (θ : ℝ) : H :=
  (sin θ : ℂ) • a + (cos θ : ℂ) • b

def amplificationRound (a b : H) (θ : ℝ) (s : H →ₗ[ℂ] H) : H → H :=
  rayReflection (superposition a b θ) ∘ s

theorem round_action (a b : H) (θ t : ℝ) (s : H →ₗ[ℂ] H)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hs : s a = -a) (ht : s b = b) :
    amplificationRound a b θ s (superposition a b t) = superposition a b (t + 2*θ) := by sorry

/-- The global sign is fixed, as witnessed by both coefficients after r rounds. -/
theorem amplitude_amplification (a b : H) (θ : ℝ) (s : H →ₗ[ℂ] H)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0)
    (hs : s a = -a) (ht : s b = b) (r : ℕ) :
    (amplificationRound a b θ s)^[r] (superposition a b θ) =
      superposition a b ((2*(r:ℝ) + 1)*θ) := by sorry

theorem conjugate_reflection (u : H ≃ₗᵢ[ℂ] H) (v x : H) :
    u (rayReflection v (u.symm x)) = rayReflection (u v) x := by sorry

inductive Pulse where
  | prepare | unprepare | input | success
deriving DecidableEq

def applyPulse (u : H ≃ₗᵢ[ℂ] H) (v : H) (s : H →ₗ[ℂ] H) (x : H) : Pulse → H
  | .prepare => u x
  | .unprepare => u.symm x
  | .input => rayReflection v x
  | .success => s x

def amplificationProgram : ℕ → List Pulse
  | 0 => [.prepare]
  | n+1 => amplificationProgram n ++ [.success, .unprepare, .input, .prepare]

theorem program_correct (u : H ≃ₗᵢ[ℂ] H) (v a b : H) (θ : ℝ) (s : H →ₗ[ℂ] H)
    (hv : u v = superposition a b θ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫_ℂ = 0) (hs : s a = -a) (ht : s b = b) (r : ℕ) :
    (amplificationProgram r).foldl (applyPulse u v s) v =
      superposition a b ((2 * (r:ℝ) + 1)*θ) := by sorry

theorem program_cost (r : ℕ) :
    (amplificationProgram r).count .prepare + (amplificationProgram r).count .unprepare =
    2*r+1 ∧
    (amplificationProgram r).count .input + (amplificationProgram r).count .success = 2*r := by sorry

end Amplification

section ContinuousFourier

open Real MeasureTheory FourierTransform SchwartzMap
open scoped InnerProductSpace

/-- Frequency change from cycles to radians. -/
def radians : ℝ ≃L[ℝ] ℝ where
  toFun ξ := ξ / (2 * π)
  invFun ξ := ξ * (2 * π)
  left_inv x := div_mul_cancel₀ x (by positivity)
  right_inv x := mul_div_cancel_right₀ x (by positivity)
  map_add' _ _ := add_div _ _ _
  map_smul' c x := by simp [mul_div_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def radianDilation (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    𝓢(ℝ, F) ≃ₗ[ℂ] 𝓢(ℝ, F) where
  toFun f := (√(2 * π))⁻¹ • compCLMOfContinuousLinearEquiv ℂ radians f
  invFun f := √(2 * π) • compCLMOfContinuousLinearEquiv ℂ radians.symm f
  map_add' f g := by rw [map_add, smul_add]
  map_smul' c f := by rw [map_smul, smul_comm]; rfl
  left_inv f := by
    ext x
    change √(2 * π) • ((√(2 * π))⁻¹ • f (radians (radians.symm x))) = f x
    rw [ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  right_inv f := by
    ext x
    change (√(2 * π))⁻¹ • (√(2 * π) • f (radians.symm (radians x))) = f x
    rw [ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem dilation_norm (f : 𝓢(ℝ, F)) :
    ‖(radianDilation F f).toLp 2‖ = ‖f.toLp 2‖ := by sorry

variable [CompleteSpace F]

def radianFourier (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    𝓢(ℝ, F) ≃ₗ[ℂ] 𝓢(ℝ, F) :=
  (fourierEquiv ℂ 𝓢(ℝ, F)).trans (radianDilation F)

theorem radian_norm (f : 𝓢(ℝ, F)) :
    ‖(radianFourier F f).toLp 2‖ = ‖f.toLp 2‖ := by sorry

def radianUnitary (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    Lp (α := ℝ) F 2 ≃ₗᵢ[ℂ] Lp (α := ℝ) F 2 :=
  (radianFourier F).extendOfIsometry
    (toLpCLM ℂ (E := ℝ) F 2 volume) (toLpCLM ℂ (E := ℝ) F 2 volume)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    radian_norm

set_option maxHeartbeats 700000 in
theorem radianUnitary_eq (f : 𝓢(ℝ, F)) :
    radianUnitary F (f.toLp 2) = (radianFourier F f).toLp 2 := by sorry

theorem radian_value (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    radianFourier F f ξ = (√(2 * π))⁻¹ • 𝓕 (f : ℝ → F) (ξ / (2*π)) := by sorry

theorem radian_integral (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    radianFourier F f ξ = (√(2*π))⁻¹ •
      ∫ x : ℝ, Complex.exp (-Complex.I * x * ξ) • f x := by sorry

theorem radian_of_derivative (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    radianFourier F (derivCLM ℂ F f) ξ = (Complex.I * ξ) • radianFourier F f ξ := by sorry

/-- Multiplication by the real spatial coordinate. -/
def coordinate (f : 𝓢(ℝ, F)) : 𝓢(ℝ, F) := smulLeftCLM F (fun x : ℝ => x) f

omit [CompleteSpace F] in
theorem coordinate_apply (f : 𝓢(ℝ, F)) (x : ℝ) : coordinate f x = x • f x := by sorry

theorem derivative_of_radian (f : 𝓢(ℝ, F)) (ξ : ℝ) :
    deriv (radianFourier F f) ξ = (-Complex.I) • radianFourier F (coordinate f) ξ := by sorry

end ContinuousFourier

section Binary

open Real
/-- Positive phase in the exact binary transform on p bits. -/
def phase (p j k : ℕ) : ℂ :=
  Complex.exp (2 * (π:ℂ) * Complex.I * j * k / (2:ℂ)^p)

def kernel (p j k : ℕ) : ℂ :=
  phase p j k / (Real.sqrt 2 : ℂ)^p

/-- Each nonterminal gate acts on the retained bit and one output bit. -/
def twiddle : ℕ → ℕ → ℕ → ℂ
  | 0, _, _ => 1
  | p+1, b, k => phase (p+2) b (k%2) * twiddle p b (k/2)

theorem twiddle_eq (p b k : ℕ) (hk : k < 2^p) :
    twiddle p b k = phase (p+1) b k := by sorry

/-- Column recursion. The least significant input bit b is left alone by
the p-bit transform, then controls p phases and a Hadamard with output c.
The placement of c at the top accounts for the final wire permutation. -/
theorem kernel_succ (p j k b c : ℕ) (hk : k < 2^p) :
    kernel (p+1) (2*j+b) (k+2^p*c) =
      kernel p j k * twiddle p b k * ((-1:ℂ)^(b*c) / Real.sqrt 2) := by sorry

def binaryGates : ℕ → ℕ
  | 0 => 0
  | p+1 => binaryGates p + p + 1

theorem quadratic_gates (p : ℕ) : binaryGates p ≤ p^2 := by sorry

def positiveQFT (p : ℕ) (x : ZMod (2^p) → ℂ) : ZMod (2^p) → ℂ :=
  ((Real.sqrt 2 : ℂ)^p) • ZMod.dft.symm x

def negativeQFT (p : ℕ) (x : ZMod (2^p) → ℂ) : ZMod (2^p) → ℂ :=
  ((Real.sqrt 2 : ℂ)^p)⁻¹ • ZMod.dft x

theorem binary_inverse (p : ℕ) (x : ZMod (2^p) → ℂ) :
    negativeQFT p (positiveQFT p x) = x ∧ positiveQFT p (negativeQFT p x) = x := by sorry

theorem binary_kernel (p : ℕ) (x : ZMod (2^p) → ℂ) (k : ZMod (2^p)) :
    positiveQFT p x k = ∑ j : ZMod (2^p), kernel p j.val k.val * x j := by sorry

theorem negative_kernel (p : ℕ) (x : ZMod (2^p) → ℂ) (k : ZMod (2^p)) :
    negativeQFT p x k = ∑ j : ZMod (2^p),
      (Complex.exp (-(2 * (π:ℂ) * Complex.I * j.val * k.val / (2:ℂ)^p)) /
        (Real.sqrt 2 : ℂ)^p) * x j := by sorry

/-- Center both grid axes at the midpoint. For p+1 bits this takes only
a parity phase on either side and a retained global sign. -/
theorem centered_kernel (p j k : ℕ) :
    Complex.exp (2 * (π:ℂ) * Complex.I * ((j:ℂ) - 2^p) * ((k:ℂ) - 2^p) /
      (2:ℂ)^(p+1)) / (Real.sqrt 2 : ℂ)^(p+1) =
    ((-1:ℂ)^j) * kernel (p+1) j k * ((-1:ℂ)^k) * ((-1:ℂ)^(2^p : ℕ)) := by sorry

/-- A radix-two circuit syntax. The inner circuit acts on the p high bits.
Next a row of p two-wire controlled phases uses the outstanding low bit.
One Hadamard changes that bit into the high output bit. The other outputs
are lower in significance. This is an output wire convention. -/
inductive Radix : ℕ → Type where
  | empty : Radix 0
  | layer {p : ℕ} (inner : Radix p) (angles : Fin p → ℝ) : Radix (p+1)

def Radix.gates : {p : ℕ} → Radix p → ℕ
  | _, .empty => 0
  | p+1, .layer u _ => u.gates + p + 1

/-- Diagonal entries of the row of two-wire phases. -/
def rowEntry : (p : ℕ) → (Fin p → ℝ) → ℕ → ℕ → ℂ
  | 0, _, _, _ => 1
  | p+1, θ, b, k =>
    Complex.exp (θ 0 * Complex.I * b * (k%2 : ℕ)) *
    rowEntry p (fun i => θ i.succ) b (k/2)

/-- For specified input and output, the preserved wires uniquely determine
the digits between the inner circuit and this layer's Hadamard. -/
def Radix.entry : {p : ℕ} → Radix p → ℕ → ℕ → ℂ
  | _, .empty, _, _ => 1
  | p+1, .layer u θ, j, k =>
    u.entry (j/2) (k%2^p) * rowEntry p θ (j%2) (k%2^p) *
      ((-1:ℂ)^((j%2)*(k/2^p)) / Real.sqrt 2)

def dyadicAngles : (p : ℕ) → Fin p → ℝ
  | 0 => Fin.elim0
  | p+1 => Fin.cons (2 * π / 2^(p+2)) (dyadicAngles p)

def radixQFT : (p : ℕ) → Radix p
  | 0 => .empty
  | p+1 => .layer (radixQFT p) (dyadicAngles p)

theorem dyadic_row (p b k : ℕ) : rowEntry p (dyadicAngles p) b k = twiddle p b k := by sorry

theorem radix_entry (p j k : ℕ) (hj : j < 2^p) (hk : k < 2^p) :
    (radixQFT p).entry j k = kernel p j k := by sorry

theorem radix_cost (p : ℕ) : (radixQFT p).gates ≤ p^2 := by sorry

theorem radix_implementation (p : ℕ) :
    ∃ c : Radix p, c.gates ≤ p^2 ∧ ∀ (x : ZMod (2^p) → ℂ) (k : ZMod (2^p)),
      (∑ j : ZMod (2^p), c.entry j.val k.val * x j) = positiveQFT p x k := by sorry

end Binary

section CosetDigits

open Equiv
variable {n : ℕ}

/-- Reinsert the last image p by the contiguous cycle from p to n.
On earlier letters we skip p, preserving the relative order. -/
def insertDigit (d : Fin (n+1) × Perm (Fin n)) : Perm (Fin (n+1)) :=
  ((finSuccEquiv' (Fin.last n)).trans (optionCongr d.2)).trans (finSuccEquiv' d.1).symm

theorem insertDigit_last (d : Fin (n+1) × Perm (Fin n)) :
    insertDigit d (Fin.last n) = d.1 := by sorry

theorem insertDigit_castSucc (d : Fin (n+1) × Perm (Fin n)) (i : Fin n) :
    insertDigit d i.castSucc = d.1.succAbove (d.2 i) := by sorry

theorem insertDigit_bijective (n : ℕ) : Function.Bijective (insertDigit (n := n)) := by sorry

def removeDigit (n : ℕ) : Perm (Fin (n+1)) ≃ Fin (n+1) × Perm (Fin n) :=
  (Equiv.ofBijective insertDigit (insertDigit_bijective n)).symm

theorem removeDigit_spec (g : Perm (Fin (n+1))) :
    (removeDigit n g).1 = g (Fin.last n) ∧
      ∀ i : Fin n, g i.castSucc = (g (Fin.last n)).succAbove ((removeDigit n g).2 i) := by sorry

end CosetDigits

end FourierSchur.Errors

end
end

-- Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finite Gaussian grids, Sections E.1–E.3. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Finset AddChar ZMod
open scoped ComplexConjugate Real
namespace FourierSchur.Grid

section Discrete
variable {N : ℕ} [NeZero N]

/-- The root-of-unity sum with the sign convention of the positive DFT. -/
theorem character_sum (x : ZMod N) :
    ∑ m : ZMod N, stdAddChar (x * m) = if x = 0 then (N : ℂ) else 0 := by sorry

/-- Exact count readout in E.2. The factor 1/N includes the normalization of
both the uniform register and the positive DFT. -/
theorem count_readout (u v : ZMod N) :
    (N : ℂ)⁻¹ * ∑ m : ZMod N, stdAddChar (m*v) * stdAddChar (-(m*u)) =
      if v = u then 1 else 0 := by sorry

/-- Symmetric representatives. At even N the values range from -N/2 through N/2-1. -/
def signed (i : ZMod N) : ℤ := if i.val < N/2 then i.val else (i.val : ℤ) - N

theorem signed_cast (i : ZMod N) : (signed i : ZMod N) = i := by sorry

def spacing (N : ℕ) : ℝ := √(2 * π / N)
def center (i : ZMod N) : ℝ := ((signed i : ℝ) + 1/2) * spacing N
def gridDFT (i j : ZMod N) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * Complex.exp ((-(center i * center j) : ℝ) * Complex.I)

def phase (i : ZMod N) : ℂ :=
  Complex.exp (((-2 * π / N * ((signed i : ℝ)/2 + 1/8)) : ℝ) * Complex.I)

/-- The centered DFT really differs from an ordinary binary DFT by input/output
diagonal phases, including the half-cell offset. -/
theorem gridDFT_factor (i j : ZMod N) :
    gridDFT i j = (Real.sqrt N : ℂ)⁻¹ * (phase i * phase j * stdAddChar (-(i*j))) := by sorry

omit [NeZero N] in
theorem phase_unit (i : ZMod N) : conj (phase i) * phase i = 1 := by sorry

theorem conjugate_char (x : ZMod N) : conj (stdAddChar x) = stdAddChar (-x) := by sorry

/-- Column orthogonality with normalization, including phases. -/
theorem gridDFT_columns (j k : ZMod N) :
    ∑ i : ZMod N, conj (gridDFT i j) * gridDFT i k = if j = k then 1 else 0 := by sorry

omit [NeZero N] in
theorem gridDFT_symmetric (i j : ZMod N) : gridDFT i j = gridDFT j i := by sorry

theorem gridDFT_rows (j k : ZMod N) :
    ∑ i : ZMod N, conj (gridDFT j i) * gridDFT k i = if j = k then 1 else 0 := by sorry

end Discrete

section Averages
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a h : ℝ} {f : ℝ → E}

def cell (h : ℝ) (j : ℤ) : Set ℝ := Set.Ioc (j*h) (j*h+h)
def encode (h : ℝ) (f : ℝ → E) (j : ℤ) : E :=
  (√h)⁻¹ • ∫ x in cell h j, f x

theorem interval_volume (a : ℝ) (hh : 0 < h) :
    volume.real (Set.Ioc a (a+h)) = h := by sorry

theorem cells_disjoint (hh : 0 < h) {j k : ℤ} (hne : j ≠ k) :
    Disjoint (cell h j) (cell h k) := by sorry

omit [NormedSpace ℝ E] in
/-- Cauchy inequality for integral averages, proved by integrating the square
of the fluctuation in the scalar norm. -/
theorem norm_integral_sq (hh : 0 < h) (hf : IntegrableOn f (Set.Ioc a (a+h)))
    (hf2 : IntegrableOn (fun x => ‖f x‖ ^ 2) (Set.Ioc a (a+h))) :
    (∫ x in Set.Ioc a (a+h), ‖f x‖) ^ 2 ≤ h * ∫ x in Set.Ioc a (a+h), ‖f x‖ ^ 2 := by sorry

theorem encode_cell_bound (hh : 0 < h) (hf : MemLp f 2 volume) (j : ℤ) :
    ‖encode h f j‖^2 ≤ ∫ x in cell h j, ‖f x‖^2 := by sorry

/-- E.1. The squared norm of the grid samples never exceeds that of the input
for *any* finite selection of integer grid points, including the centered box. -/
theorem encode_contraction (hh : 0 < h) (hf : MemLp f 2 volume) (t : Finset ℤ) :
    ∑ j ∈ t, ‖encode h f j‖^2 ≤ ∫ x, ‖f x‖^2 := by sorry

end Averages

section Projection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a h : ℝ} {f g : ℝ → E}

/-- Variation across any single cell, including a half-open endpoint. -/
theorem variation (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    {x y : ℝ} (hx : x ∈ Set.Ioc a (a+h)) (hy : y ∈ Set.Ioc a (a+h)) :
    ‖f x - f y‖ ≤ ∫ z in Set.Ioc a (a+h), ‖g z‖ := by sorry

def average (h : ℝ) (f : ℝ → E) (j : ℤ) : E := h⁻¹ • ∫ x in cell h j, f x

theorem variation_average (hh : 0 < h) (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    {j : ℤ} {x : ℝ} (hx : x ∈ cell h j) :
    ‖f x - average h f j‖ ≤ ∫ z in cell h j, ‖g z‖ := by sorry

theorem projection_cell (hh : 0 < h) (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    (j : ℤ) :
    (∫ x in cell h j, ‖f x - average h f j‖^2) ≤ h^2 * ∫ z in cell h j, ‖g z‖^2 := by sorry

omit [CompleteSpace E] in
/-- Exterior truncation contribution to (E.1). -/
theorem exterior {S : Set ℝ} (hs : MeasurableSet S) {r : ℝ} (hr : 0 < r)
    (hout : ∀ x ∈ S, r ≤ |x|) (hf : Integrable (fun x => ‖f x‖ ^ 2))
    (hxf : Integrable (fun x => ‖x • f x‖ ^ 2)) :
    (∫ x in S, ‖f x‖^2) ≤ (∫ x, ‖x • f x‖^2) / r^2 := by sorry

end Projection

section FullProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {h : ℝ} {f g : ℝ → E}

def box (h : ℝ) (t : Finset ℤ) : Set ℝ := ⋃ i ∈ t, cell h i

def reconstruct (h : ℝ) (t : Finset ℤ) (f : ℝ → E) (x : ℝ) : E :=
  ∑ i ∈ t, (cell h i).indicator (fun _ => average h f i) x

omit [CompleteSpace E] in
theorem reconstruct_on (hh : 0 < h) {t : Finset ℤ} {i : ℤ} (hi : i ∈ t)
    {x : ℝ} (hx : x ∈ cell h i) :
    reconstruct h t f x = average h f i := by sorry

omit [CompleteSpace E] in
theorem reconstruct_out {t : Finset ℤ} {x : ℝ} (hx : x ∉ box h t) :
    reconstruct h t f x = 0 := by sorry

/-- Inside the centered interval of radius m·h, choose the cell by ceiling.
The strict left endpoint agrees with the half-open partition. -/
theorem centered_exterior (hh : 0 < h) (m : ℕ) {x : ℝ}
    (hx : x ∉ box h (Finset.Ico (-(m:ℤ)) (m:ℤ))) : (m:ℝ) * h ≤ |x| := by sorry

/-- The second summand of (E.1), in squared form for the exact piecewise
reconstruction. The first term is the derivative expense inside the box and
the second is the discarded tail. -/
theorem reconstruction_error (hh : 0 < h) (m : ℕ) (hπ : (m:ℝ) * h = π / h)
    (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : Integrable (fun x => ‖f x‖^2)) (hg2 : Integrable (fun x => ‖g x‖^2))
    (hxf : Integrable (fun x => ‖x • f x‖^2)) :
    (∫ x, ‖f x - reconstruct h (Finset.Ico (-(m:ℤ)) (m:ℤ)) f x‖^2)
      ≤ h^2 * (∫ x, ‖g x‖^2) + (∫ x, ‖x • f x‖^2) / (π/h)^2 := by sorry

end FullProjection

section FourierCell

/-- Exact oscillatory integral over a symmetric interval. -/
theorem sinc_interval (w h : ℝ) :
    (∫ t in -(h/2)..(h/2), Complex.exp (↑(t*w) * Complex.I)) =
      (h:ℂ) * Real.sinc (h*w/2) := by sorry

/-- Exact Fourier integral of the indicator of a single cell. -/
theorem sinc_cell (ξ : ℝ) {h : ℝ} (hh : 0 < h) (j : ℤ) :
    (∫ x in cell h j, Complex.exp (↑(x * -ξ) * Complex.I)) =
      Complex.exp (↑((((j:ℝ)+1/2)*h)* -ξ) * Complex.I) *
        (h * (Real.sinc (h*ξ/2) : ℂ)) := by sorry

theorem sinc_lower {x : ℝ} (hx : |x| ≤ π/2) : 2/π ≤ Real.sinc x := by sorry

theorem sinc_error {x : ℝ} (hx : |x| ≤ π/2) : |1 - Real.sinc x| ≤ |x| := by sorry

end FourierCell

section ExactFourier
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- Fourier convention used in E.1. -/
def transform (f : ℝ → V) (ξ : ℝ) : V :=
  (Real.sqrt (2*π) : ℂ)⁻¹ • ∫ x, Complex.exp (↑(x * -ξ) * Complex.I) • f x

/-- Exact finite summation, with no approximation of integrals by samples. -/
theorem transform_reconstruct (f : ℝ → V) (t : Finset ℤ) {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    transform (reconstruct h t f) ξ =
      (Real.sqrt (2*π) : ℂ)⁻¹ • ∑ j ∈ t,
        (Complex.exp (↑((((j:ℝ)+1/2)*h)* -ξ) * Complex.I) *
         (h * (Real.sinc (h*ξ/2) : ℂ))) • average h f j := by sorry

variable {N : ℕ} [NeZero N]

theorem spacing_pos (N : ℕ) [NeZero N] : 0 < spacing N := by sorry

theorem spacing_normalize (N : ℕ) [NeZero N] :
    (Real.sqrt (spacing N) : ℂ) * (Real.sqrt (2*π) : ℂ)⁻¹ =
      (Real.sqrt N : ℂ)⁻¹ * (Real.sqrt (spacing N) : ℂ)⁻¹ := by sorry

/-- The exact sinc identity used to compare DEf with EFf. The set of cells
is the image of the signed residue system. -/
theorem sample_identity (f : ℝ → V) (i : ZMod N) :
    (Real.sqrt (spacing N) : ℂ) • transform
      (reconstruct (spacing N) (univ.image (signed (N := N))) f) (center i)
    = (Real.sinc (spacing N * center i / 2) : ℂ) •
        ∑ j : ZMod N, gridDFT i j • encode (spacing N) f (signed j) := by sorry

end ExactFourier

section Comparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {h : ℝ} {f g : ℝ → E}

/-- Removing the sinc by using the moment of the comparison function. -/
theorem remove_sinc (a b c : E) {x : ℝ} (hx : |x| ≤ π/2) :
    ‖a - b‖^2 ≤ 12 * (‖Real.sinc x • a - c‖^2 + ‖c-b‖^2 + |x|^2 * ‖b‖^2) := by sorry

theorem weighted_encode (hh : 0 < h) (hf : MemLp f 2 volume)
    (hxf : Integrable (fun x => ‖x • f x‖^2)) (j : ℤ) :
    (((j:ℝ)+1/2)*h)^2 * ‖encode h f j‖^2 ≤
    2 * (∫ x in cell h j, ‖x • f x‖^2) + h^2 * ∫ x in cell h j, ‖f x‖^2 := by sorry

variable [CompleteSpace E]

theorem sample_error (hh : 0 < h) (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x)
    (j : ℤ) :
    ‖√h • f (((j:ℝ)+1/2)*h) - encode h f j‖^2 ≤
      h^2 * ∫ x in cell h j, ‖g x‖^2 := by sorry

end Comparison

section FourierEstimate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {N : ℕ} [NeZero N]

/-- Sampled DFT appearing on the left of E.1. -/
def DE (f : ℝ → V) (i : ZMod N) : V :=
  ∑ j : ZMod N, gridDFT i j • encode (spacing N) f (signed j)

/-- Piecewise constant truncation on the signed residue system. -/
def projected (N : ℕ) [NeZero N] (f : ℝ → V) : ℝ → V :=
  reconstruct (spacing N) (univ.image (signed (N := N))) f

omit [CompleteSpace V] in
theorem encode_difference {F G : ℝ → V} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (h : ℝ) (j : ℤ) : encode h G j - encode h F j = encode h (G-F) j := by sorry

/-- One-frequency form of the DFT error estimate, retaining the precise
moment, derivative and Plancherel terms to be summed over the box. -/
theorem fourier_cell_bound (f : ℝ → V) (i : ZMod N)
    (hi : |spacing N * center i / 2| ≤ π/2)
    (hF : MemLp (transform f) 2 volume)
    (hG : MemLp (transform (projected N f)) 2 volume)
    (hm : Integrable (fun x => ‖x • transform f x‖^2))
    {d : ℝ → V} (hd : Continuous d)
    (hD : ∀ x, HasDerivAt (transform (projected N f)) (d x) x) :
    let h := spacing N
    let S := cell h (signed i)
    let F := transform f
    let G := transform (projected N f)
    ‖DE f i - encode h F (signed i)‖^2 ≤
      12 * (h^2 * (∫ x in S, ‖d x‖^2) + (∫ x in S, ‖(G-F) x‖^2) +
        (h/2)^2 * (2 * (∫ x in S, ‖x • F x‖^2) + h^2 * (∫ x in S, ‖F x‖^2))) := by sorry

theorem signed_integral_sum {f : ℝ → ℝ} (hf : Integrable f) (hp : ∀ x, 0 ≤ f x)
    (N : ℕ) [NeZero N] :
    ∑ i : ZMod N, (∫ x in cell (spacing N) (signed i), f x) ≤ ∫ x, f x := by sorry

theorem centered_sinc_window (i : ZMod N) (hN : Even N) :
    |spacing N * center i / 2| ≤ π/2 := by sorry

/-- First summand of E.1 in squared form, expressed entirely in continuous
energies. This stage does not invoke a Fourier normalization theorem. -/
theorem discrete_error (N : ℕ) [NeZero N] (hN : Even N) (f : ℝ → V)
    (hF : MemLp (transform f) 2 volume)
    (hG : MemLp (transform (projected N f)) 2 volume)
    (hm : Integrable (fun x => ‖x • transform f x‖^2))
    {d : ℝ → V} (hd : Continuous d) (hd2 : Integrable (fun x => ‖d x‖^2))
    (hD : ∀ x, HasDerivAt (transform (projected N f)) (d x) x) :
    let h := spacing N
    let F := transform f
    let G := transform (projected N f)
    (∑ i : ZMod N, ‖DE f i - encode h F (signed i)‖^2) ≤
      12 * (h^2 * (∫ x, ‖d x‖^2) + (∫ x, ‖(G-F) x‖^2) +
        (h/2)^2 * (2 * (∫ x, ‖x • F x‖^2) + h^2 * (∫ x, ‖F x‖^2))) := by sorry

end FourierEstimate

section BoxEnergy
variable {N : ℕ} [NeZero N]

theorem signed_image (hN : Even N) :
    univ.image (signed (N := N)) = Finset.Ico (-((N/2:ℕ):ℤ)) ((N/2:ℕ):ℤ) := by sorry

theorem spacing_radius (hN : Even N) : ((N/2:ℕ):ℝ) * spacing N = π / spacing N := by sorry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℝ → V}

/-- The truncated first moment is bounded without regularity assumptions. -/
theorem projected_moment (N : ℕ) [NeZero N] (hf : MemLp f 2 volume)
    (hm : Integrable (fun x => ‖x • f x‖^2)) :
    (∫ x, ‖x • projected N f x‖^2) ≤
      4 * (∫ x, ‖x • f x‖^2) + 3 * spacing N^2 * (∫ x, ‖f x‖^2) := by sorry

end BoxEnergy

section GridEstimate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def energy (f : ℝ → V) : ℝ := ∫ x, ‖f x‖^2
def moment (f : ℝ → V) : ℝ := ∫ x, ‖x • f x‖^2

/-- E.1 in squared form. The explicit analytic premises are the Plancherel
identities with angular frequency normalization, including multiplication
and differentiation, and the integrability hypotheses for applying them.
The grid approximation estimates are proved for every even grid of size ≥16. -/
theorem finite_grid_estimate (N : ℕ) [NeZero N] (hN : Even N) (hsize : 16 ≤ N)
    {f g d : ℝ → V} (hf : MemLp f 2 volume)
    (hf' : Continuous g) (hfg : ∀ x, HasDerivAt f (g x) x)
    (hg : Integrable (fun x => ‖g x‖^2))
    (hxf : Integrable (fun x => ‖x • f x‖^2))
    (hF : MemLp (transform f) 2 volume)
    (hG : MemLp (transform (projected N f)) 2 volume)
    (hm : Integrable (fun x => ‖x • transform f x‖^2))
    (hd : Continuous d) (hd2 : Integrable (fun x => ‖d x‖^2))
    (hD : ∀ x, HasDerivAt (transform (projected N f)) (d x) x)
    (p₁ : energy (transform f) = energy f)
    (p₂ : energy (transform (projected N f) - transform f) = energy (f - projected N f))
    (p₃ : moment (transform f) = energy g)
    (p₄ : energy d = moment (projected N f)) :
    (∑ i : ZMod N, ‖DE f i - encode (spacing N) (transform f) (signed i)‖^2)
      + energy (f - projected N f) ≤
        64 * spacing N^2 * (energy f + moment f + energy g) := by sorry

end GridEstimate

section Occupation

variable {a : ℕ}

/-- Dyadic routing. At scale J this many slots suffice even on a coherent
superposition of occupation arrays. The input is indexed by all a² cells. -/
theorem scale_slots (u : Fin a × Fin a → ℕ) (hu : ∑ i, u i ≤ a^2) (J : ℕ)
    (hJ : 0 < J) :
    (univ.filter (fun i => J < 2*(u i + 1) ∧ u i + 1 ≤ J)).card ≤ 4*a^2 / J := by sorry

/-- Summed scale cost without any factor depending on the number of arrays. -/
theorem routing_cost (u : Fin a × Fin a → ℕ) (hu : ∑ i, u i ≤ a^2)
    (T : Finset ℕ) (hT : ∀ J ∈ T, 0 < J) (c : ℕ) :
    ∑ J ∈ T, (univ.filter (fun i => J < 2*(u i+1) ∧ u i+1 ≤ J)).card * J * c
      ≤ T.card * (4*a^2*c) := by sorry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Promote one-coordinate preparation errors to a coherent operator error.
The bound uses at most a²+1, as in E.2. -/
theorem single_coordinate (c : Fin (a^2+1) → ℂ) (hc : ∑ i, ‖c i‖^2 ≤ 1)
    (x y : Fin (a^2+1) → V) {δ : ℝ} (he : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖(∑ i, c i • x i) - ∑ i, c i • y i‖ ≤ ((a:ℝ)^2+1) * δ := by sorry

end Occupation

section Modular

variable {A : Type*} [AddCommGroup A]

/-- Each modular displacement depends only on the retained control. This gives
a total permutation on all inputs, even when a control is outside the promise. -/
def shear (d : A → A) : Equiv.Perm (A × A) where
  toFun p := (p.1, p.2 + d p.1)
  invFun p := (p.1, p.2 - d p.1)
  left_inv p := by simp
  right_inv p := by simp

def threeShears (d e : A → A) : Equiv.Perm (A × A) :=
  (shear d).trans ((Equiv.prodComm A A).trans
    ((shear e).trans ((Equiv.prodComm A A).trans ((shear d).trans (Equiv.prodComm A A)))))

theorem threeShears_apply (d e : A → A) (z w : A) :
    threeShears d e (z,w) = (w + d z + d (z + e (w + d z)), z + e (w + d z)) := by sorry

theorem threeShears_norm [Fintype A] (d e : A → A) (f : A × A → ℂ) :
    ∑ x, ‖f ((threeShears d e).symm x)‖^2 = ∑ x, ‖f x‖^2 := by sorry

theorem rounding (x : ℝ) {h : ℝ} (hh : 0 < h) :
    |x - round (x/h) * h| ≤ h / 2 := by sorry

end Modular

section Wraparound
variable {N : ℕ} [NeZero N]

/-- An integer different from its signed representative lies outside the box. -/
theorem outside_representative (hN : Even N) (z : ℤ) (hz : signed (z : ZMod N) ≠ z) :
    (N:ℝ) / 2 ≤ |(z:ℝ)| := by sorry

/-- For a modular shift, a disagreement with the full grid means *both*
the original destination and the missing source are outside the box. -/
theorem wrap_positions (hN : Even N) (i : ZMod N) (d : ℤ)
    (hn : signed i ≠ signed (i+(d:ZMod N)) - d) :
    (N:ℝ)/2 ≤ |((signed i + d:ℤ):ℝ)| ∧
    (N:ℝ)/2 ≤ |((signed (i+(d:ZMod N)) - d:ℤ):ℝ)| := by sorry

variable {V : Type*} [NormedAddCommGroup V]

/-- Compare modular amplitudes with the infinite-grid translate. The weighted
terms on the right count the outgoing destinations and the omitted sources.
This statement also applies to vector-valued fibers. -/
theorem wrap_energy (hN : Even N) (f : ℤ → V) (d : ℤ) :
    ((N:ℝ)/2)^2 * ∑ i : ZMod N, ‖f (signed i) - f (signed (i+(d:ZMod N)) - d)‖^2 ≤
      2 * ∑ i : ZMod N,
        (((signed i + d:ℤ):ℝ)^2 * ‖f (signed i)‖^2 +
         ((signed (i+(d:ZMod N)) - d:ℤ):ℝ)^2 * ‖f (signed (i+(d:ZMod N))-d)‖^2) := by sorry

end Wraparound

section Decoding
variable {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] [NormedSpace ℂ A] [NormedSpace ℂ B] [NormedSpace ℂ C]

/-- A bounded bilinear product covers adjoining a pure ancilla. The comparison
vectors need only have norm at most one. -/
theorem tensor_error (P : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (hp : ∀ a b, ‖P a b‖ ≤ ‖a‖ * ‖b‖)
    {x y : A} {q v : B} {δ : ℝ} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ha : ‖x - y‖ ≤ δ) (hb : ‖q - v‖ ≤ δ) :
    ‖P x q - P y v‖ ≤ 2 * δ := by sorry

/-- E.3. x,x' are the actual occupied arrays before and after the ideal action,
y,y' their cell-averaged counterparts. Decoding is an exact inverse unitary.
The conclusion includes the workspace because it holds in the ambient space. -/
theorem decode_five_delta (P : A →ₗ[ℂ] B →ₗ[ℂ] C)
    (hp : ∀ a b, ‖P a b‖ ≤ ‖a‖ * ‖b‖)
    (S J : C ≃ₗᵢ[ℂ] C) {x x' y y' : A} {q v : B} {δ : ℝ}
    (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ha : ‖x - y‖ ≤ δ) (ha' : ‖x' - y'‖ ≤ δ) (hb : ‖q - v‖ ≤ δ)
    (hs : ‖S (P y v) - P y' v‖ ≤ δ)
    {ψ φ : C} (hi : J ψ = P x q) (ho : J φ = P x' q) :
    ‖J.symm (S (J ψ)) - φ‖ ≤ 5 * δ := by sorry

end Decoding

end FourierSchur.Grid

end
end
