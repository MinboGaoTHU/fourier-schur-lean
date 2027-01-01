import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD

-- Grid Cutoff Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Derivatives of the compactly supported beta kernel

The auxiliary powers of 1 + 2t keep the differentiation recurrence closed.
Only two terms occur at each step, and their indices have bounded sum.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridCutoffKernel
open Set Filter
open scoped Topology
variable {p k n N : ℕ}

def clipped (n : ℕ) (x : ℝ) := (max 0 x)^n

theorem clipped_deriv (hn : 0 < n) (x : ℝ) :
    HasDerivAt (clipped (n+1)) ((↑(n+1 : ℕ) : ℝ) * clipped n x) x := by sorry

def u (t : ℝ) := 1 + 2*t
def q (t : ℝ) := 1 - (u t)^2
def term (k n : ℕ) (t : ℝ) := (u t)^k * clipped n (q t)

theorem u_deriv (t : ℝ) : HasDerivAt u 2 t := by sorry

theorem q_deriv (t : ℝ) : HasDerivAt q (-4*u t) t := by sorry

theorem term_deriv (k : ℕ) (hn : 0 < n) (t : ℝ) :
    HasDerivAt (term k (n+1))
      ((2*(k:ℝ)) * term (k-1) (n+1) t - (4*↑(n+1 : ℕ)) * term (k+1) n t) t := by sorry

theorem deriv_term (k : ℕ) (hn : 0 < n) :
    deriv (term k (n+1)) =
      (fun t => (2*(k:ℝ)) * term (k-1) (n+1) t) -
      (fun t => (4*↑(n+1 : ℕ)) * term (k+1) n t) := by sorry

theorem continuous_term (k n : ℕ) : Continuous (term k n) := by sorry

theorem smooth_term (hp : p < n) (k : ℕ) : ContDiff ℝ (p:ℕ) (term k n) := by sorry

theorem term_le (k : ℕ) (hn : 0 < n) (t : ℝ) : ‖term k n t‖ ≤ 1 := by sorry

theorem bound (hp : p < n) (hs : k+n ≤ N) (t : ℝ) :
    ‖iteratedDeriv p (term k n) t‖ ≤ (4*(N:ℝ))^p := by sorry

end FourierSchur.GridCutoffKernel

end
end

-- Grid Primitive Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Fourier primitives for Lemma G.3

The integrating factor separates the moving endpoint from the exponential.
The primitive commutes with differentiation for functions vanishing on
the initial half-line, including at its endpoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridPrimitive
open MeasureTheory Set
variable {f : ℝ → ℂ} {p : ℕ}

def a (ν : ℝ) : ℝ := 1 / (1 + ν)
def b (ν : ℝ) : ℝ := ν / (1 + ν)
def freq (ν : ℝ) (m : ℤ) : ℂ := (m : ℂ) * Complex.I * (ν : ℂ)
def wave (c : ℂ) (t : ℝ) : ℂ := Complex.exp (c * (t : ℂ))
def base (c : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  wave (-c) t * ∫ u in (-1:ℝ)..t, wave c u * f u

theorem diff_le {q : ℕ} (hf : ContDiff ℝ p f) (h : q ≤ p) : ContDiff ℝ q f := by sorry

theorem diff_deriv (hf : ContDiff ℝ (p+1 : ℕ) f) : ContDiff ℝ p (deriv f) := by sorry

theorem flat_deriv (hf : ∀ t ≤ -1, f t = 0) : ∀ t ≤ -1, deriv f t = 0 := by sorry

theorem flat_iterated (hf : ∀ t ≤ -1, f t = 0) (p : ℕ) :
    ∀ t ≤ -1, iteratedDeriv p f t = 0 := by sorry

theorem wave_smooth (c : ℂ) (p : ℕ) : ContDiff ℝ p (wave c) := by sorry

theorem wave_continuous (c : ℂ) : Continuous (wave c) := by sorry

theorem wave_deriv (c : ℂ) (t : ℝ) : HasDerivAt (wave c) (c * wave c t) t := by sorry

theorem wave_cancel (c : ℂ) (t : ℝ) : wave (-c) t * wave c t = 1 := by sorry

theorem prim_deriv (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ u in (-1:ℝ)..t, f u) (f t) t := by sorry

theorem prim_smooth (hf : ContDiff ℝ p f) :
    ContDiff ℝ (p+1 : ℕ) (fun t : ℝ => ∫ u in (-1:ℝ)..t, f u) := by sorry

theorem base_smooth (c : ℂ) (hf : ContDiff ℝ p f) : ContDiff ℝ (p+1 : ℕ) (base c f) := by sorry

theorem base_deriv (c : ℂ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (base c f) (f t - c * base c f t) t := by sorry

theorem base_zero (c : ℂ) (hf : ∀ t ≤ -1, f t = 0) : ∀ t ≤ -1, base c f t = 0 := by sorry

theorem base_integral (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    base c f t = ∫ u in (-1:ℝ)..t, Complex.exp (-c * (↑t - ↑u)) * f u := by sorry

theorem base_parts (c : ℂ) (hf : ContDiff ℝ 1 f) (hz : f (-1) = 0) (t : ℝ) :
    c * base c f t + base c (deriv f) t = f t := by sorry

theorem base_commute (c : ℂ) (hf : ContDiff ℝ 1 f) (hz : f (-1) = 0) :
    deriv (base c f) = base c (deriv f) := by sorry

theorem base_iterated (c : ℂ) (hf : ContDiff ℝ p f) (hz : ∀ t ≤ -1, f t = 0) :
    iteratedDeriv p (base c f) = base c (iteratedDeriv p f) := by sorry

end FourierSchur.GridPrimitive

end
end

-- Shears
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gaussian monomials and three shears (Sections 8 and E.1)

We use Lebesgue measure, conjugate-linear first arguments, and column
vectors. The conjugation on the first and third shears is important.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Shears

open MeasureTheory Matrix ComplexConjugate
open scoped InnerProductSpace

/-- Equation (8.1). -/
def occupation (u : ℕ) (z : ℂ) : ℂ :=
  z ^ u * (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) / (Real.sqrt (Real.pi * u.factorial) : ℂ)

theorem occupation_rotate (u : ℕ) {t : ℂ} (ht : ‖t‖ = 1) (z : ℂ) :
    occupation u (t * z) = t ^ u * occupation u z := by sorry

theorem radial_integral (u : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2 * u) * Real.exp (-‖z‖ ^ 2)) = Real.pi * u.factorial := by sorry

theorem occupation_norm_sq (u : ℕ) (z : ℂ) :
    ‖occupation u z‖ ^ 2 =
      ‖z‖ ^ (2 * u) * Real.exp (-‖z‖ ^ 2) / (Real.pi * u.factorial) := by sorry

theorem occupation_norm_integral (u : ℕ) :
    (∫ z : ℂ, ‖occupation u z‖ ^ 2) = 1 := by sorry

theorem occupation_orthogonal (u v : ℕ) (hne : u ≠ v) :
    (∫ z : ℂ, conj (occupation u z) * occupation v z) = 0 := by sorry

theorem occupation_inner (u v : ℕ) :
    (∫ z : ℂ, conj (occupation u z) * occupation v z) = if u = v then 1 else 0 := by sorry

variable {I : Type*} [Fintype I]

/-- Tensor product over coordinates. Use `I := Fin a × Fin a` for the whole array. -/
def array (u : I → ℕ) (z : I → ℂ) : ℂ := ∏ i, occupation (u i) (z i)

theorem array_inner [DecidableEq I] (u v : I → ℕ) :
    (∫ z : I → ℂ, conj (array u z) * array v z) = if u = v then 1 else 0 := by sorry

theorem array_memLp (u : I → ℕ) : MemLp (array u) 2 volume := by sorry

def basisWave (u : I → ℕ) : Lp ℂ 2 (volume : Measure (I → ℂ)) := (array_memLp u).toLp _

theorem array_orthonormal : Orthonormal ℂ (basisWave (I := I)) := by sorry

/-- The isometry law for all finitely supported superpositions, in particular
for those with a prescribed total occupation bound. -/
theorem occupation_isometry (x y : (I → ℕ) →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ basisWave x, Finsupp.linearCombination ℂ basisWave y⟫_ℂ =
      x.sum (fun i a => conj a * y i) := by sorry

/-! ## Linear substitutions and inverse coordinates -/

variable [DecidableEq I]

theorem unitary_norm_sq {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) (z : I → ℂ) :
    (∑ i, ‖(U *ᵥ z) i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 := by sorry

/-- The three shears followed by exchange, with an arbitrary (possibly rounded)
displacement in each direction. -/
def shear {G : Type*} [AddCommGroup G] (A B : G → G) : Equiv.Perm (G × G) where
  toFun p :=
    let w := p.2 + A p.1
    let z := p.1 - B w
    (w + A z, z)
  invFun q :=
    let w := q.1 - A q.2
    let z := q.2 + B w
    (z, w - A z)
  left_inv p := by simp
  right_inv q := by simp

/-- E.3. This works even on invalid controls. For modular arrays take
`G := ι → ZMod (2^(2*κ))` with one component per real grid coordinate. -/
theorem rounded_shears_reversible {G H : Type*} [AddCommGroup G]
    (A B : H → G → G) :
    Function.Bijective (fun p : H × (G × G) => (p.1, shear (A p.1) (B p.1) p.2)) := by sorry

def middle (U : Matrix I I ℂ) : Equiv.Perm ((I → ℂ) × (I → ℂ)) :=
  shear (U.map star).mulVec Uᵀ.mulVec

theorem transpose_pair {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) :
    Uᵀ * U.map star = 1 ∧ U.map star * Uᵀ = 1 := by sorry

theorem three_shears {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) (z w : I → ℂ) :
    middle U (z,w) = ((U.map star) *ᵥ z, -(Uᵀ *ᵥ w)) := by sorry

theorem inverse_coordinates {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) (z w : I → ℂ) :
    (middle U).symm (z,w) = (Uᵀ *ᵥ z, -(U.map star *ᵥ w)) := by sorry

/-- Vacuum `∏ i, f₀(zᵢ)`. -/
def vacuum (z : I → ℂ) : ℂ := array (fun _ => 0) z

omit [DecidableEq I] in
theorem vacuum_formula (z : I → ℂ) :
    vacuum z = (Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) : ℂ) /
      (Real.sqrt Real.pi : ℂ) ^ Fintype.card I := by sorry

theorem vacuum_unitary {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ) (z : I → ℂ) :
    vacuum (U *ᵥ z) = vacuum z := by sorry

omit [DecidableEq I] in
theorem vacuum_neg (z : I → ℂ) : vacuum (-z) = vacuum z := by sorry

theorem wave_action {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (f : (I → ℂ) → ℂ) (z w : I → ℂ) :
    let q := (middle U).symm (z,w)
    f q.1 * vacuum q.2 = f (Uᵀ *ᵥ z) * vacuum w := by sorry

/-! ## Tensor powers. We prove the substitution for arbitrary homogeneous
word sums directly. No spanning assumption on pure powers is needed. -/

variable {m : ℕ}

def tensorPower (U : Matrix I I ℂ) (x : (Fin m → I) → ℂ) (s : Fin m → I) : ℂ :=
  ∑ t : Fin m → I, (∏ j, U (s j) (t j)) * x t

def rowPolynomial (x : (Fin m → I) → ℂ) (z : I → ℂ) : ℂ :=
  ∑ t : Fin m → I, (∏ j, z (t j)) * x t

omit [DecidableEq I] in
theorem polynomial_action (U : Matrix I I ℂ) (x : (Fin m → I) → ℂ) (z : I → ℂ) :
    rowPolynomial (tensorPower U x) z = rowPolynomial x (Uᵀ *ᵥ z) := by sorry

def rowWave (x : (Fin m → I) → ℂ) (z : I → ℂ) : ℂ :=
  vacuum z * rowPolynomial x z / (Real.sqrt m.factorial : ℂ)

theorem row_action {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (x : (Fin m → I) → ℂ) (z : I → ℂ) :
    rowWave (tensorPower U x) z = rowWave x (Uᵀ *ᵥ z) := by sorry

omit [DecidableEq I] in
theorem row_pure_power (v z : I → ℂ) (k : ℕ) :
    rowWave (fun t : Fin k → I => ∏ j, v (t j)) z =
      vacuum z * (v ⬝ᵥ z) ^ k / (Real.sqrt k.factorial : ℂ) := by sorry

/-- Algorithm 8.1, the exact continuous middle operation for one row. -/
theorem ideal_middle {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (x : (Fin m → I) → ℂ) (z w : I → ℂ) :
    let q := (middle U).symm (z,w)
    rowWave x q.1 * vacuum q.2 = rowWave (tensorPower U x) z * vacuum w := by sorry

/-! ## Connection to the occupation basis

Count the permutations carrying one word to another of the same type.
Then identify the Gaussian encoding of a row with the normalized
projection onto equal-multiset words, without an appeal to Schur–Weyl.
-/

open Finset

def counts (t : Fin m → I) (i : I) : ℕ := Fintype.card {j // t j = i}

def words (m : ℕ) (u : I → ℕ) : Finset (Fin m → I) :=
  univ.filter (fun t => counts t = u)

def patterns (m : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : Finset (I → ℕ) :=
  (univ : Finset (Fin m → I)).image counts

omit [Fintype I] in
theorem counts_perm (t : Fin m → I) (p : Equiv.Perm (Fin m)) :
    counts (t ∘ p) = counts t := by sorry

theorem counts_total (t : Fin m → I) : ∑ i, counts t i = m := by sorry

omit [Fintype I] in
theorem equal_counts_perm {s t : Fin m → I} (h : counts t = counts s) :
    ∃ p : Equiv.Perm (Fin m), s ∘ p = t := by sorry

theorem perm_fiber_card {s t : Fin m → I} (h : counts t = counts s) :
    (univ.filter fun p : Equiv.Perm (Fin m) => s ∘ p = t).card =
      ∏ i, (counts s i).factorial := by sorry

/-- The exact multinomial normalization, including the empty word. -/
theorem multinomial (s : Fin m → I) :
    (words m (counts s)).card * (∏ i, (counts s i).factorial) = m.factorial := by sorry

theorem occupation_vacuum (u : ℕ) (z : ℂ) :
    occupation u z = occupation 0 z * z ^ u / (Real.sqrt u.factorial : ℂ) := by sorry

omit [DecidableEq I] in
theorem array_formula (u : I → ℕ) (z : I → ℂ) :
    array u z = vacuum z * (∏ i, z i ^ u i) / (Real.sqrt (∏ i, (u i).factorial : ℕ) : ℂ) := by sorry

theorem word_monomial (t : Fin m → I) (z : I → ℂ) :
    (∏ j, z (t j)) = ∏ i, z i ^ counts t i := by sorry

theorem word_wave (t : Fin m → I) (z : I → ℂ) :
    vacuum z * (∏ j, z (t j)) / (Real.sqrt m.factorial : ℂ) =
      array (counts t) z / (Real.sqrt (words m (counts t)).card : ℂ) := by sorry

def coefficient (x : (Fin m → I) → ℂ) (u : I → ℕ) : ℂ :=
  (∑ t ∈ words m u, x t) / (Real.sqrt (words m u).card : ℂ)

/-- The projection to occupations gives exactly the Gaussian polynomial
used in the intertwining identity. This equality holds even before restricting
to the symmetric row subspace. -/
theorem occupation_expansion (x : (Fin m → I) → ℂ) (z : I → ℂ) :
    rowWave x z = ∑ u ∈ patterns m I, array u z * coefficient x u := by sorry

def SymmetricRow (x : (Fin m → I) → ℂ) : Prop :=
  ∀ t (p : Equiv.Perm (Fin m)), x (t ∘ p) = x t

theorem symmetric_coefficient {x : (Fin m → I) → ℂ} (hx : SymmetricRow x) (s : Fin m → I) :
    coefficient x (counts s) = (Real.sqrt (words m (counts s)).card : ℂ) * x s := by sorry

omit [DecidableEq I] in
theorem tensor_symmetric (U : Matrix I I ℂ) {x : (Fin m → I) → ℂ} (hx : SymmetricRow x) :
    SymmetricRow (tensorPower U x) := by sorry

theorem occupation_action {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (x : (Fin m → I) → ℂ) (z : I → ℂ) :
    (∑ u ∈ patterns m I, array u z * coefficient (tensorPower U x) u) =
      ∑ u ∈ patterns m I, array u (Uᵀ *ᵥ z) * coefficient x u := by sorry

/-- Equality of inner products for the normalized multiset readout. -/
theorem coefficients_inner {x y : (Fin m → I) → ℂ}
    (hx : SymmetricRow x) (hy : SymmetricRow y) :
    (∑ u ∈ patterns m I, conj (coefficient x u) * coefficient y u) =
      ∑ t, conj (x t) * y t := by sorry

/-- Simultaneous Gaussian action on rows of possibly different lengths. -/
theorem ideal_rows {R : Type*} [Fintype R] {length : R → ℕ}
    {U : Matrix I I ℂ} (hU : U ∈ unitaryGroup I ℂ)
    (x : (r : R) → (Fin (length r) → I) → ℂ) (z w : R → I → ℂ) :
    (∏ r, let q := (middle U).symm (z r,w r)
          rowWave (x r) q.1 * vacuum q.2) =
      (∏ r, rowWave (tensorPower U (x r)) (z r)) * (∏ r, vacuum (w r)) := by sorry

/-! ## Algorithm 8.1, bypassing the tableau

Fix a shape. In Schur coordinates, `P` is the standard-tableau set and
`E` the space on which the letter group acts. The only hypotheses about the
change of basis in the next results are that it is invertible and that it
intertwines the operator with a block independent of the tableau index.
-/

section Bypass

variable {W P E : Type*} [DecidableEq P] [Zero E]

def encodeRows (B : W ≃ (P → E)) (row : P) (x : W) (p : P) : W :=
  B.symm (fun i => if i = row then B x p else 0)

def decodeRows (B : W ≃ (P → E)) (row : P) (y : P → W) : W :=
  B.symm (fun p => B (y p) row)

theorem row_support (B : W ≃ (P → E)) (row : P) (x : W) (p i : P) :
    B (encodeRows B row x p) i = if i = row then B x p else 0 := by sorry

theorem rows_clean (B : W ≃ (P → E)) (row : P) (x : W) :
    decodeRows B row (encodeRows B row x) = x := by sorry

theorem row_intertwine (B : W ≃ (P → E)) (row : P) (U : W → W) (D : E → E)
    (hD : D 0 = 0) (hB : ∀ x i, B (U x) i = D (B x i)) (x : W) :
    U ∘ encodeRows B row x = encodeRows B row (U x) := by sorry

theorem bypass_four_calls (B : W ≃ (P → E)) (row : P) (U : W → W) (D : E → E)
    (hD : D 0 = 0) (hB : ∀ x i, B (U x) i = D (B x i)) (x : W) :
    decodeRows B row (U ∘ encodeRows B row x) = U x := by sorry

end Bypass

/-! ## E.3. An exact radius estimate on arbitrary coherent inputs -/

theorem occupation_raise (u : ℕ) (z : ℂ) :
    z * occupation u z = (Real.sqrt ((u : ℝ) + 1) : ℂ) * occupation (u+1) z := by sorry

def raiseAt (i : I) (u : I → ℕ) : I → ℕ := fun j => u j + if j = i then 1 else 0

omit [Fintype I] in
theorem raiseAt_injective (i : I) : Function.Injective (raiseAt i) := by sorry

theorem coordinate_raise (i : I) (u : I → ℕ) (z : I → ℂ) :
    z i * array u z = (Real.sqrt ((u i : ℝ) + 1) : ℂ) * array (raiseAt i u) z := by sorry

def shiftedWave (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    Lp ℂ 2 (volume : Measure (I → ℂ)) :=
  ∑ u ∈ s, (x u * (Real.sqrt ((u i : ℝ) + 1) : ℂ)) • basisWave (raiseAt i u)

theorem shifted_representative (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ⇑(shiftedWave i s x) =ᵐ[volume] (fun z => z i * ∑ u ∈ s, x u * array u z) := by sorry

theorem shifted_norm (i : I) (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) :
    ‖shiftedWave i s x‖ ^ 2 = ∑ u ∈ s, ‖x u‖ ^ 2 * ((u i : ℝ) + 1) := by sorry

theorem radius_bound (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    ∑ i, ‖shiftedWave i s x‖ ^ 2 ≤ (Fintype.card I : ℝ) + l := by sorry

/-! ## Algorithm 8.1. Taylor truncation and arithmetic perturbations -/

section Taylor

open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

def taylor (X : A) (d : ℕ) : A :=
  ∑ n ∈ range d, ((n.factorial : ℂ)⁻¹) • X ^ n

omit [CompleteSpace A] in
theorem taylor_term {X : A} (hx : ‖X‖ ≤ 1) (n : ℕ) :
    ‖((n + 1).factorial : ℂ)⁻¹ • X ^ (n + 1)‖ ≤ (2 : ℝ)⁻¹ ^ n := by sorry

theorem taylor_error {X : A} (hx : ‖X‖ ≤ 1) (d : ℕ) :
    ‖exp X - taylor X (d + 2)‖ ≤ (2 : ℝ)⁻¹ ^ d := by sorry

open scoped Matrix.Norms.L2Operator

theorem taylor_control {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Matrix I I ℂ) (hH : IsSelfAdjoint H) (h : ‖H‖ ≤ 1) (κ : ℕ) :
    exp (Complex.I • H) ∈ Matrix.unitaryGroup I ℂ ∧
    ‖taylor (Complex.I • H) (2 * κ + 2) - exp (Complex.I • H)‖ ≤
      (2 : ℝ)⁻¹ ^ (2 * κ) := by sorry

def term (X : A) (n : ℕ) : A := ((n.factorial : ℂ)⁻¹) • X ^ n

def nextTerm (X : A) (n : ℕ) (y : A) : A := (((n + 1 : ℕ) : ℂ)⁻¹) • (y * X)

omit [CompleteSpace A] [NormOneClass A] in
theorem exact_step (X : A) (n : ℕ) : term X (n+1) = nextTerm X n (term X n) := by sorry

omit [CompleteSpace A] [NormOneClass A] in
theorem step_lipschitz {X : A} (hx : ‖X‖ ≤ 1) (n : ℕ) (y z : A) :
    ‖nextTerm X n y - nextTerm X n z‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖y - z‖ := by sorry

omit [CompleteSpace A] [NormOneClass A] in
/-- Errors are in operator norm at each rounded multiplication and division.
The contractive factorial recurrence prevents growth with the term index. -/
theorem rounded_term {X : A} (hx : ‖X‖ ≤ 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (T : ℕ → A) (h0 : T 0 = 1) (n : ℕ)
    (hT : ∀ i < n, ‖T (i+1) - nextTerm X i (T i)‖ ≤ ξ) :
    ‖T n - term X n‖ ≤ 2 * ξ := by sorry

theorem rounded_sum {X : A} (hx : ‖X‖ ≤ 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (T : ℕ → A) (h0 : T 0 = 1) (d : ℕ)
    (hT : ∀ i < d+1, ‖T (i+1) - nextTerm X i (T i)‖ ≤ ξ) :
    ‖(∑ i ∈ range (d+2), T i) - exp X‖ ≤ (d+2 : ℝ) * (2 * ξ) + (2 : ℝ)⁻¹ ^ d := by sorry

end Taylor
end FourierSchur.Shears

end
end

-- Init Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. The least number of halvings and the initial digit width -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.InitSchedule
open Real

variable {M d r q : ℕ} {A L : ℝ}

def size (r j : ℕ) := 2^j*r
def fits (M q d : ℕ) := M / Real.sqrt d ≤ ((2:ℝ)^q)⁻¹
def cap (M q : ℕ) := 2*(Nat.clog 2 M + q)
def bits (M r q : ℕ) := cap M q + Nat.clog 2 r + 1

theorem iff_fits (hd : 0 < d) : fits M q d ↔ (M * 2^q)^2 ≤ d := by sorry

theorem sufficient (M q : ℕ) (hr : 0 < r) :
    fits M q (size r (cap M q)) := by sorry

theorem large (hd : 0 < d) (h : fits M q d) : M ≤ d := by sorry

theorem schedule (M q : ℕ) (hr : 0 < r) :
    ∃ J : ℕ, (∀ j < J, ¬ fits M q (size r j)) ∧ fits M q (size r J) ∧
      J ≤ cap M q ∧ M ≤ size r J ∧ size r J + M ≤ 2^bits M r q := by sorry

def precision (A L : ℝ) := ⌈2*(A+2)*L⌉₊

theorem accuracy (hL : 1 ≤ L) (hf : fits M (precision A L) d) :
    3*(M:ℝ)/Real.sqrt d ≤ Real.exp (-A*L)/2 := by sorry

end FourierSchur.InitSchedule

end
end

-- Odd Division
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact recovery of a signed integer after clearing fixed denominators in Lemma 8.2.
The multiplication is a fixed-width multiplication, so no full quotient circuit
is needed in this step. -/

set_option autoImplicit false
namespace FourierSchur.OddDivision

theorem shrink {p w : ℕ} (h : p ≤ w) (z : ℤ) :
    (BitVec.ofInt w z).setWidth p = BitVec.ofInt p z := by sorry

theorem unshift {w s p : ℕ} (h : s + p ≤ w) (x : BitVec w) :
    BitVec.extractLsb' s p (x <<< s) = x.setWidth p := by sorry

theorem extract_pow_two {w s p : ℕ} (h : s + p ≤ w) (z : ℤ) :
    BitVec.extractLsb' s p (BitVec.ofInt w ((2:ℤ)^s * z)) = BitVec.ofInt p z := by sorry

theorem odd_multiplier {m : ℕ} (hm : Odd m) (k w : ℕ) :
    ∃ b : BitVec w, b * BitVec.ofInt w ((m:ℤ)^k) = BitVec.ofNat w 1 := by sorry

/-- Recover the low p bits of every integer z from the low p+Dk bits of D^k z.
The constant multiplier and the slice depend on D,k,p only. -/
theorem recover {D : ℕ} (hD : 0 < D) (k p : ℕ) :
    ∃ b : BitVec (p+D*k), ∃ shift : ℕ, shift + p ≤ p+D*k ∧
      ∀ z : ℤ, BitVec.extractLsb' shift p
        (b * BitVec.ofInt (p+D*k) ((D:ℤ)^k * z)) = BitVec.ofInt p z := by sorry

/-- Exact signed recovery when the quotient fits the destination width. -/
theorem recover_signed {D : ℕ} (hD : 0 < D) (k p : ℕ) (hp : 0 < p) :
    ∃ b : BitVec (p+D*k), ∃ shift : ℕ, shift + p ≤ p+D*k ∧
      ∀ z : ℤ, -2^(p-1) ≤ z → z < 2^(p-1) →
        (BitVec.extractLsb' shift p
          (b * BitVec.ofInt (p+D*k) ((D:ℤ)^k * z))).toInt = z := by sorry

end FourierSchur.OddDivision

end
