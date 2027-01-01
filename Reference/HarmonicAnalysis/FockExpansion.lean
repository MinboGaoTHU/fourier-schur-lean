import Reference.MainResults.TransformDefinitions
import Reference.MatrixMultiplication.RationalRank
import Reference.Fourier.CosetCircuits
import Reference.CircuitPrimitives.ElementarySeries
import Reference.HarmonicAnalysis.HermiteState
import Reference.Interactions.PhaseLogBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Reference.Foundations.FreeWords
import Reference.Discretization.GridGroverInput
import Reference.Foundations.Encodings
import Reference.Synthesis.EffectiveLibrary
import Reference.Interactions.TwistSites

-- Fock Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Term count and real coefficients of the commutator in Lemma 7.2
Multiplicity is retained in this expansion, including possible cancellations.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockExpansion

open FourierSchur.Fock FourierSchur.Collective FourierSchur.FockCoupling FourierSchur.FockLie

section General
variable {R : Type*} [Ring R]

/-- A single Lie monomial in the permitted generator family. -/
inductive Monomial (P : R → Prop) : ℕ → R → Prop
  | gen {x : R} (h : P x) : Monomial P 1 x
  | comm {x y : R} {d e : ℕ} (h : Monomial P d x) (k : Monomial P e y) :
      Monomial P (d + e) (bracket x y)

def Signed (P : R → Prop) (d : ℕ) (x : R) : Prop :=
  Monomial P d x ∨ Monomial P d (-x)

variable {P : R → Prop} {d e m n : ℕ} {x y : R}

theorem Signed.neg (h : Signed P d x) : Signed P d (-x) := by sorry

theorem Signed.comm (h : Signed P d x) (k : Signed P e y) :
    Signed P (d + e) (bracket x y) := by sorry

variable [Algebra ℂ R]

def Expansion (P : R → Prop) (d n : ℕ) (x : R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → R),
    Fintype.card I = n ∧ (∀ i, Signed P d (f i)) ∧ x = (κ ^ d) • ∑ i, f i

theorem Expansion.gen (h : P x) : Expansion P 1 1 (κ • x) := by sorry

theorem Expansion.add (h : Expansion P d m x) (k : Expansion P d n y) :
    Expansion P d (m+n) (x+y) := by sorry

theorem Expansion.neg (h : Expansion P d m x) : Expansion P d m (-x) := by sorry

theorem Expansion.sub (h : Expansion P d m x) (k : Expansion P d n y) :
    Expansion P d (m+n) (x-y) := by sorry

theorem Expansion.comm (h : Expansion P d m x) (k : Expansion P e n y) :
    Expansion P (d+e) (m*n) (bracket x y) := by sorry

end General

variable {S : Type*} {g r : ℕ}

def Allowed (A B : FockCoupling.Units S g r) (x : Op (Register S g r)) : Prop :=
  ∃ a p c, x = pulse A a p c ∨ x = pulse B a p c

theorem quadratic {A : FockCoupling.Units S g r} {P : Op (Register S g r) → Prop}
    (h : ∀ a p c, P (pulse A a p c)) :
    Expansion P 2 8
      (bracket (realPart A false) (realPart A true) - bracket (imagPart A false) (imagPart A true)) ∧
    Expansion P 2 8
      (bracket (realPart A false) (imagPart A true) + bracket (imagPart A false) (realPart A true)) := by sorry

theorem quartic_expansion (A B : FockCoupling.Units S g r) :
    Expansion (Allowed A B) 4 128 ((-Complex.I) • interaction A B) := by sorry

/-- The number 128 is independent of the group size, word lengths and alphabet.
Each signed term is a fourfold Lie monomial with coefficient ±1/64. -/
theorem bounded_real_combination (A B : FockCoupling.Units S g r) :
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Register S g r)),
      Fintype.card I = 128 ∧ (∀ i, Signed (Allowed A B) 4 (f i)) ∧
      (-Complex.I) • interaction A B = (64:ℂ)⁻¹ • ∑ i, f i := by sorry

end FourierSchur.FockExpansion

end
end

-- Numerical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Numerical corollaries in §1.1. The construction of the uniform circuit
families remains an explicit hypothesis. The rational rank bound is proved. -/
set_option autoImplicit false
open FourierSchur.GateBounds FourierSchur.Tableaux FourierSchur.Recursion
open FourierSchur.Main
namespace FourierSchur.Numerical

theorem numerical_bounds (h : Theorem_1_1)
    {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
      2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε ≤ 1/10 →
        (full data n).both ((n:ℝ)^(9/8 + η) * (C * Real.log (2*n/ε)^c)) ε ∧
        (narrow data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (short data n w).both (weight (1/4+η) n w * (C * Real.log (2*n/ε)^c)) ε ∧
        (schur data n d).both (((n:ℝ)*bits d + weight (1/4+η) n d) *
          (C * Real.log (2*n/ε)^c)) ε := by sorry

end FourierSchur.Numerical

end

-- Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Relating Definition 2.1 to the actual encoded Schur task and composing
the three stages on its precise input support. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.GateBounds
open FourierSchur.Physical FourierSchur.Recursion
namespace FourierSchur.Bridge

variable {n d a : ℕ} {b g ε : ℝ}

def ideal (n d : ℕ) : Source n d →ₗᵢ[ℂ] Register n d :=
  (Target n d).subtypeₗᵢ.comp (Physical.unitary n d).toLinearIsometry

theorem encoded (x : Source n d) : (schur Main.data n d).valid x.val (ideal n d x) := by sorry

theorem clean_iff (C : Circuit ((SchurCode.code n d).wires + a)) :
    CleanImplements C (Source n d) (ideal n d) ε ↔
    ∀ x y : Register n d, (schur Main.data n d).valid x y → ‖x‖ = 1 →
      ‖run C (clean _ a x) - clean _ a y‖ ≤ ε := by sorry

theorem schur_iff :
    (schur Main.data n d).has b ε ↔
    ∃ a : ℕ, ∃ C : Circuit ((SchurCode.code n d).wires + a),
      (C.length : ℝ) ≤ b ∧ CleanImplements C (Source n d) (ideal n d) ε := by sorry

theorem algorithm_4_1 {b₁ b₂ : ℝ}
    (J F : Source n d →ₗᵢ[ℂ] Space ((SchurCode.code n d).wires + a))
    (C : Circuit ((SchurCode.code n d).wires + a))
    (hJ : Within ((clean _ a).comp (Source n d).subtypeₗᵢ) J b₁ (ε/3))
    (hF : Implements C J F (ε/3))
    (hD : Within F ((clean _ a).comp (ideal n d)) b₂ (ε/3)) :
    (schur Main.data n d).both ((C.length : ℝ) + (b₁+b₂)) ε := by sorry

/-- The sufficient hypotheses are the node compiler, two parity circuits
and a one-call Schur decoder. Only the numerical composition is automatic. -/
theorem combine {p B : ℝ}
    (nodes : Reduces (fun m v => (narrow Main.data m v).has) n p B (localError n ε p))
    (parity : SignReduction.SignedCircuits (FourierCode.code n) (n * B))
    (decode : ∀ d g, 2 ≤ d → (short Main.data n d).has g (ε/3) →
      (schur Main.data n d).has (g + n*(bits d:ℝ)*B) ε) :
    Local Main.data n p ε B := by sorry

end FourierSchur.Bridge

end
end

-- Refinement Pad Coeff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. Invariance of positive refinement coefficients under padding

Only equality of the original letters, and the original axial distances,
enter the conditional probabilities. Each fresh letter forms a singleton
strip. The argument includes the empty prefix. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux StripLaw Finset

variable {k n d : ℕ} {s : Shape k} {u : Shape n}
  {G : SSYT s d} {G' : SSYT u (d+n)} {T : SYT s} {T' : SYT u}

theorem beyond (hn : k ≤ n) (j : Fin n) (hj : j ∉ Set.range (Fin.castLE hn)) :
    k ≤ j.val := by sorry

theorem tails_singleton (hunique : ∀ i j : Fin n, k ≤ i.val →
    letters G' i = letters G' j → i = j) (i : Fin n) (hi : k ≤ i.val) :
    tails G' i = {i} := by sorry

theorem step_singleton (hT : Refines G' T') (hunique : ∀ i j : Fin n, k ≤ i.val →
    letters G' i = letters G' j → i = j) (i : Fin n) (hi : k ≤ i.val) : step G' T' i = 1 := by sorry

theorem prefix_separate (hn : k ≤ n)
    (hunique : ∀ i j : Fin n, k ≤ i.val → letters G' i = letters G' j → i = j)
    (i : Fin k) (j : Fin n) (hj : k ≤ j.val) :
    letters G' (Fin.castLE hn i) ≠ letters G' j := by sorry

theorem tails_image (hn : k ≤ n)
    (heq : ∀ i j : Fin k, letters G' (Fin.castLE hn i) =
      letters G' (Fin.castLE hn j) ↔ letters G i = letters G j)
    (hunique : ∀ i j : Fin n, k ≤ i.val → letters G' i = letters G' j → i = j)
    (i : Fin k) : tails G' (Fin.castLE hn i) = (tails G i).image (Fin.castLE hn) := by sorry

theorem step_prefix (hn : k ≤ n) (hT : Refines G T) (hT' : Refines G' T')
    (heq : ∀ i j : Fin k, letters G' (Fin.castLE hn i) =
      letters G' (Fin.castLE hn j) ↔ letters G i = letters G j)
    (hunique : ∀ i j : Fin n, k ≤ i.val → letters G' i = letters G' j → i = j)
    (haxial : ∀ i j : Fin k, axial T' (Fin.castLE hn i) (Fin.castLE hn j) = axial T i j)
    (i : Fin k) : step G T i = step G' T' (Fin.castLE hn i) := by sorry

theorem coeff_general {R : YoungSystem k} {R' : YoungSystem n} (hn : k ≤ n)
    {G : SSYT s d} {G' : SSYT u (d+n)} {T : SYT s} {T' : SYT u}
    (v : Positive R G) (w : Positive R' G') (href : Refines G T ↔ Refines G' T')
    (heq : ∀ i j : Fin k, letters G' (Fin.castLE hn i) =
      letters G' (Fin.castLE hn j) ↔ letters G i = letters G j)
    (hunique : ∀ i j : Fin n, k ≤ i.val → letters G' i = letters G' j → i = j)
    (haxial : ∀ i j : Fin k, axial T' (Fin.castLE hn i) (Fin.castLE hn j) = axial T i j) :
    w.coeff T' = v.coeff T := by sorry

end FourierSchur.RefinementPad

end
end

-- Gaussian Deficit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Loss of norm under the Gaussian encoder -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory
open scoped Real
namespace FourierSchur.GaussianDeficit
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridOperators
open FourierSchur.GridFourier FourierSchur.MPSCoordinates

theorem derivative (x : ℝ) : HasDerivAt gaussian (-(x • gaussian x)) x := by sorry

theorem continuous_gaussian : Continuous gaussian := by sorry

theorem gaussian_integrable : Integrable (fun x => ‖gaussian x‖^2) := by sorry

theorem gaussian_lp : MemLp gaussian 2 volume := by sorry

theorem moment_bound (x : ℝ) : ‖x • gaussian x‖^2 ≤ 2 * reference x := by sorry

theorem moment_integral :
    Integrable (fun x : ℝ => ‖x • gaussian x‖^2) ∧
      (∫ x : ℝ, ‖x • gaussian x‖^2) ≤ 4 := by sorry

theorem projection_error (N : ℕ) [NeZero N] (hN : Even N) :
    √(energy (gaussian - projected N gaussian)) ≤ 3 * spacing N := by sorry

theorem sample_norm (N : ℕ) [NeZero N] (hN : Even N) :
    |1 - ‖E N ℂ (gaussian_lp.toLp gaussian)‖| ≤ 3 * spacing N := by sorry

theorem lineSample_eq (m : ℕ) (h : ℝ) (j : ℕ) :
    GridWindow.lineSample m h j = encode h gaussian ((j:ℤ) - m) := by sorry

/-- Signed residues and consecutive cell labels differ only by the
physical high-bit flip. -/
theorem line_deficit (p : ℕ) (hp : 0 < p) :
    |1 - ‖line p (GridWindow.lineSample (2^p/2) (spacing (2^p)))‖| ≤ 3 * spacing (2^p) := by sorry

theorem spacing_parameters (κ : ℕ) (hκ : 2 ≤ κ) :
    tolerance κ ≤ spacing (2^(2*κ)) ∧ spacing (2^(2*κ)) ≤ 1 := by sorry

end FourierSchur.GaussianDeficit

end
end

-- MPS
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.1. State preparation for truncated polynomial grids

The compiler produces a circuit over one- and two-qubit unitaries only.
It has no ancillas. The error estimates charge normalization as well as
the discrete approximation. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.MPS
open FourierSchur.Model FourierSchur.MPSCore FourierSchur.MPSCoordinates Polynomial
open FourierSchur.ExactThree (ket zeroBits)

def lineCost (p d : ℕ) := (p+1) * (4*(3*(d+1)+2))^8

def planeCost (p d : ℕ) := (p+p+1) * (4*(3*(d+1)^2+2))^8

def linePoly (a b : ℕ) (P : ℂ[X]) (j : ℕ) : ℂ :=
  if a ≤ j ∧ j < b then P.eval (j:ℂ) else 0

def planePoly (a b : ℕ) (P : (ℂ[X])[X]) (j k : ℕ) : ℂ :=
  if a ≤ j ∧ j < b ∧ a ≤ k ∧ k < b then (P.eval (C (j:ℂ))).eval (k:ℂ) else 0

theorem planeCost_mono (p : ℕ) : Monotone (planeCost p) := by sorry

theorem lineCost_mono (p : ℕ) : Monotone (lineCost p) := by sorry

theorem prepare_line (p d a b : ℕ) (hp : 0 < p) (P : ℂ[X]) (hP : P.natDegree ≤ d)
    (hne : line p (linePoly a b P) ≠ 0) :
    ∃ c : Circuit p, c.length ≤ lineCost p d ∧
      run c (ket (zeroBits p)) = ‖line p (linePoly a b P)‖⁻¹ • line p (linePoly a b P) := by sorry

theorem prepare_plane (p d a b : ℕ) (hp : 0 < p) (P : (ℂ[X])[X])
    (hP : P.natDegree ≤ d) (hQ : ∀ i, (P.coeff i).natDegree ≤ d)
    (hne : plane p (planePoly a b P) ≠ 0) :
    ∃ c : Circuit (p+p), c.length ≤ planeCost p d ∧
      run c (ket (zeroBits (p+p))) =
        ‖plane p (planePoly a b P)‖⁻¹ • plane p (planePoly a b P) := by sorry

theorem approximate_line (p d a b : ℕ) (hp : 0 < p) (P : ℂ[X]) (hP : P.natDegree ≤ d)
    (g : ℕ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∑ i : Fin (2^p), ‖g i - linePoly a b P i‖^2 ≤ δ^2) :
    ∃ c : Circuit p, c.length ≤ lineCost p d ∧
      ‖run c (ket (zeroBits p)) - line p g‖ ≤ 2*δ + |1 - ‖line p g‖| := by sorry

theorem approximate_plane (p d a b : ℕ) (hp : 0 < p) (P : (ℂ[X])[X])
    (hP : P.natDegree ≤ d) (hQ : ∀ i, (P.coeff i).natDegree ≤ d)
    (g : ℕ → ℕ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∑ ij : Fin (2^p) × Fin (2^p), ‖g ij.1 ij.2 - planePoly a b P ij.1 ij.2‖^2 ≤ δ^2) :
    ∃ c : Circuit (p+p), c.length ≤ planeCost p d ∧
      ‖run c (ket (zeroBits (p+p))) - plane p g‖ ≤ 2*δ + |1 - ‖plane p g‖| := by sorry

end FourierSchur.MPS

end
end

-- Duhamel Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.4. Choosing the small amplitude after all polynomial losses -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelBudget

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelEndpoint
open FourierSchur.DuhamelPower FourierSchur.DuhamelRemainder FourierSchur.DuhamelQuartic
open FourierSchur.FreeWords

/-- Finite inequalities used in both branches. B bounds the absolute
charge of the pulse word and the target coefficients. -/
structure Admissible (L : ℕ) (B M W K ρ r s A Z : ℝ) : Prop where
  b₀ : 0 ≤ B
  m₀ : 0 ≤ M
  w₀ : 0 ≤ W
  k₀ : 0 ≤ K
  ρ₀ : 0 < ρ
  r₀ : 0 < r
  hm : M ≤ K*ρ
  hc : (B+3)*M ≤ K
  hσ : (B+3)*ρ ≤ 1/8
  hb : 4*ρ^4*B ≤ 1/3
  hs : |s| * K ≤ r
  hr : r*L ≤ 1
  hrL : r^L ≤ 1/4
  herr : ((L:ℝ)^(2*L))⁻¹ ≤ r^L/2
  hz : 2*W*(20+1) ≤ Real.exp (Z*L)
  ha : r ≤ Real.exp (-A-Z)

theorem budgets {L : ℕ} (b m d : ℕ) {Z A s : ℝ} (hl : 4 ≤ L)
    (ha : Real.exp (A+(Z+11)) ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(b+d+3+m+2))⁻¹) :
    let x := (L:ℝ)
    let ρ := (x^(b+d+3))⁻¹
    let K := x^(b+d+3+m)
    Admissible L (x^b) (x^m) (Real.exp (Z*x)) K ρ (2/x^2) s A (Z+11) ∧
      ρ ≤ (x^d)⁻¹ ∧ |s| * x^b ≤ (x^m)⁻¹ := by sorry

end FourierSchur.DuhamelBudget

end
end

-- Duhamel Comparison
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.4. Comparing two pulse products on an invariant subspace
The comparison is independent of the number of pulses in either word.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelComparison

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords FourierSchur.DuhamelEvaluation FourierSchur.DuhamelEndpoint
open FourierSchur.DuhamelRemainder FourierSchur.DuhamelTransfer
open FourierSchur.DuhamelPower FourierSchur.DuhamelSeries FourierSchur.DuhamelQuartic
open Finset PowerSeries

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : ι → End E} {F : Flow X} {L : ℕ} {s W M K ρ r Z A : ℝ}

theorem derivative_word (F : Flow X) (w : Word ι) (u : ℝ) (v : E) :
    HasDerivAt (fun a => evolve F w a v)
      (logarithm F w u (evolve F w u v)) u := by sorry

theorem pulse_weight (hL : 1 ≤ L) (ρ : ℝ) (i : ι) (b : ℝ) :
    weight L ρ (DuhamelSeries.slope i b) = |b| * ρ := by sorry

theorem near_pulse (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (i : ι) (b : ℝ) (hb : |b| * ρ ≤ 1/3) :
    weight L ρ (1 - pulseSeries i b) ≤ 2 * (|b| * ρ) := by sorry

theorem near_series (hL : 1 ≤ L) (hρ : 0 ≤ ρ)
    (w : Word ι) (hb : charge id w * ρ ≤ 1/8) :
    weight L ρ (1 - series w) ≤ 4 * (charge id w * ρ) := by sorry

def Uniform (X : ι → End E) (L : ℕ) (W M : ℝ) : Prop :=
  ∀ v : E, ‖v‖ = 1 → ∀ p j, p.length ≤ L → ‖nest X p j v‖ ≤ W*M^(p.length+1)

theorem compare (F : Flow X) (hL : 1 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (w a : Word ι) (hc : charge id w * M ≤ K) (ha : charge id a * M ≤ K)
    (hb : charge id a * ρ ≤ 1/8)
    (he : weight L ρ (series w - series a) ≤ 1/4)
    (hmass : weight L ρ (series w - series a) ≤ r^L)
    (v : E) (hv : ‖v‖ = 1) (h : Uniform X L W M) :
    ‖evolve F w s v - evolve F a s v‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.DuhamelComparison

end
end

-- Duhamel Approx
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Common pulse approximants for the k=1 target
The time-dependent generator may vary arbitrarily fast. No modulus
of continuity occurs in the total pulse duration estimate.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelApprox

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet FourierSchur.DuhamelPower
open FourierSchur.DuhamelRemainder FourierSchur.DuhamelClosure FourierSchur.FreeWords
open FourierSchur.DuhamelTangent Finset PowerSeries Filter Topology Set

variable {ι E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing R] [NormedAlgebra ℂ R]
variable {L : ℕ} {ρ B : ℝ}

theorem small {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} {v : H} (h : HasDerivAt f v 0) (h₀ : f 0 = 0) (hb : ‖v‖ < B) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ‖f a‖ ≤ B*a := by sorry

variable (T : Series ι →ₐ[ℂ] R) {Y : ι → End E} (F : Flow Y) (s : ℝ)

theorem norm_linear (hL : 1 ≤ L) (_hρ : 0 ≤ ρ) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : Word ι) : ‖T (linear generator w)‖ ≤ charge id w * ρ := by sorry

def joint (w : Word ι) (x : E × R) : E × R :=
  (evolve F w s x.1, T (series w) * x.2)

theorem joint_append (w v : Word ι) (x : E × R) :
    joint T F s (w++v) x = joint T F s v (joint T F s w x) := by sorry

theorem joint_deriv (hL : 1 ≤ L) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : Word ι) (x : E × R) :
    HasDerivAt (fun a => joint T F s (scaled a w) x)
      (s • linear Y w x.1, T (linear generator w) * x.2) 0 := by sorry

theorem joint_zero (w : Word ι) (x : E × R) : joint T F s (scaled 0 w) x = x := by sorry

variable [NormOneClass R]

theorem joint_lipschitz (w : Word ι) {d : ℝ} (hd : 0 ≤ d) (hw : ‖T (series w) - 1‖ ≤ d)
    (x z : E × R) :
    ‖joint T F s w x - joint T F s w z‖ ≤ (1+d)*‖x-z‖ := by sorry

theorem tangent_steps (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (y : ℝ → E × R) (w : ℝ → Word ι) (hB : 0 ≤ B)
    (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ B)
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y
      (s • linear Y (w t) (y t).1, T (linear generator (w t)) * (y t).2) t) :
    Steps (joint T F s) y B (B*ρ+1) := by sorry

end FourierSchur.DuhamelApprox

end
end

-- Grid Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Projection onto the actual word degree -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords DuhamelDynkin PowerSeries
variable {ι : Type*} {n : ℕ} {u : Poly ι}

def select (n : ℕ) : Poly ι →ₗ[ℂ] Poly ι where
  toFun u := coeff n (grade u)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [map_smul,coeff_smul]; rfl

theorem select_pure (n : ℕ) (u : Poly ι) : Pure n (select n u) := by sorry

theorem select_mass (n : ℕ) (u : Poly ι) : mass (select n u) ≤ mass u := by sorry

theorem select_fixed (h : Pure n u) : select n u = u := by sorry

end FourierSchur.GridSymbol

end
end

-- Free Words Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. From the two local estimates to the signed grid word

All seed factors are supplied as units of the truncated algebra, so the
algorithm's reversed words act by their actual inverses. There are three
analytic inputs: majorants on the two endpoint expansions, one-step
translation defects and small seed norms. The grid truncation, product
and inverse stability, signed cancellation and all numerical constants
are derived below.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse

variable {ι : Type*} {L N : ℕ} {ρ δ M K C₀ : ℝ}

theorem endpoint_ratio_approx (hL : 0 < L) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (g₁ g₀ : (Jet ι L)ˣ) (hδ : δ ≤ 1/4)
    (he₁ : jetMass ρ (eval N z a - (g₁ : Jet ι L)) ≤ δ)
    (he₀ : jetMass ρ (eval N z b - (g₀ : Jet ι L)) ≤ δ) :
    jetMass ρ ((↑(g₁ * g₀⁻¹) : Jet ι L) - eval (N+L*N) z (a*geometric L b)) ≤ 16 * δ := by sorry

abbrev SeedTable (ι : Type*) (L : ℕ) := ℕ → ℕ → (Jet ι L)ˣ

def loop (k : ℕ) (z : ℝ) (S : SeedTable ι L) (i : ℕ) : (Jet ι L)ˣ :=
  ordered (S i) (steps L k z)

theorem ordered_val {R : Type*} [Monoid R] (S : ℕ → Rˣ) (n : ℕ) :
    (↑(ordered S n) : R) = ordered (fun j => (S j : R)) n := by sorry

def gridUnit (k : ℕ) (z : ℝ) (S₁ S₀ : SeedTable ι L) (i : ℕ) : (Jet ι L)ˣ :=
  loop k z S₁ i * (loop k z S₀ i)⁻¹

/-- G.1, lines 3 through 13, in the truncated algebra. -/
def gridProduct (k : ℕ) (z : ℝ) (S₁ S₀ : SeedTable ι L) : Jet ι L :=
  signedGrid (fun i => ↑(gridUnit k z S₁ S₀ i)) (fun i => ↑(gridUnit k z S₁ S₀ i)⁻¹)

/-- One endpoint of the regularized translation problem. `E` is a family
of formal solutions sampled on the shifted grid. -/
def GridLocal (hρ : 0 < ρ) (N k : ℕ) (z ν K C₀ : ℝ) (a : PowerSeries (Jet ι L))
    (S : SeedTable ι L) (E : ℕ → ℕ → Jet ι L) : Prop :=
  let _ := jetNormedRing ι L hρ
  ∀ i < 2*L-1, E i 0 = eval N (sampled L z i) a ∧
    Local (steps L k z) (spacing k ν (scale L (i+1) z)) K
      (C₀*(scale L (i+1) z)^(2*L)) (fun j => (S i j : Jet ι L)) (E i)

theorem GridLocal.approx {z ν : ℝ} {hρ : 0 < ρ} {k : ℕ} {a : PowerSeries (Jet ι L)}
    {S : SeedTable ι L} {E : ℕ → ℕ → Jet ι L}
    (h : GridLocal hρ N k z ν K C₀ a S E)
    (hL : 4 ≤ L) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) {i : ℕ} (hi : i < 2*L-1) :
    jetMass ρ (eval N (sampled L z i) a - (↑(loop k z S i) : Jet ι L)) ≤ localError L K C₀ z := by sorry

/-- Complete algebraic and numerical reduction in G.1/G.3. The hypotheses
remain local in grid spacing or coefficient order. There is no assumption
on the accuracy of an entire grid, its inverse or the extrapolated word. -/
theorem grid_product_bound {z ν : ℝ} {k : ℕ} (hρ : 0 < ρ) (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (S₁ S₀ : SeedTable ι L) (E₁ E₀ : ℕ → ℕ → Jet ι L)
    (hl₁ : GridLocal hρ N k z ν K C₀ a S₁ E₁)
    (hl₀ : GridLocal hρ N k z ν K C₀ b S₀ E₀)
    (hsmall : 16 * localError L K C₀ z ≤ 1/6) :
    jetMass ρ (gridProduct k z S₁ S₀ - constantCoeff (a*geometric L b)) ≤
      extrapolationError L ρ z (16 * localError L K C₀ z) := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Explicit choices of the extrapolation exponent

Write ρ=L⁻ᴰ, z=L⁻ᴮ. The coefficient of zᴸ in each endpoint error is
bounded by L^(cL). The exponents D and c can be rounded up independently
of L and the oscillation frequency. B≥D+5 and B≥c+13 then suffice for
the target accuracy L^(-2L).
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

variable {L D B c : ℕ} {ρ z C₀ K : ℝ}

theorem absorb (L : ℕ) (hL : 0 < L) {s a f : ℝ} (hs : 0 ≤ s) (hf : 1 ≤ 2*f)
    (ha : 2*f*s ≤ a) : f*s^L ≤ a^L/2 := by sorry

theorem decay_error (hL : 4 ≤ L) (hz : 0 ≤ z) (hρ : 0 < ρ) {ε t b : ℝ}
    (ht : t ≤ 1) (hb : 0 ≤ b) (he : 0 ≤ ε) (he' : ε ≤ b^L)
    (hfirst : 2*2*(9*(z/ρ)) ≤ t)
    (hsecond : 2*(576*L)*(36*b) ≤ t) :
    16*ε ≤ 1/6 ∧ extrapolationError L ρ z (16*ε) ≤ t^L := by sorry

/-- Sufficient exponent gaps for Theorem G.1. -/
theorem rate (hL : 4 ≤ L) (hD : D+5 ≤ B) (hc : c+13 ≤ B)
    (hC : 0 ≤ C₀) (hm : 4*Real.exp (4*K)*C₀ ≤ (L : ℝ)^(c*L)) :
    let ρ := ((L : ℝ)^D)⁻¹
    let z := ((L : ℝ)^B)⁻¹
    let ε := localError L K C₀ z
    16*ε ≤ 1/6 ∧ extrapolationError L ρ z (16*ε) ≤ ((L : ℝ)^(2*L))⁻¹ := by sorry

end FourierSchur.FreeWords

end
end

-- Query Coefficients
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Actual three-mode coefficients for Theorem G.1 -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryCoefficients
open Set
open GridSymbol (phase)
variable {q L p : ℕ} {a t : ℝ} {g : Profile}

theorem mode_norm (g : Profile) (m : ℤ) : ‖mode g m‖ ≤ 1 := by sorry

theorem phase_plus (m : ℤ) (x y : ℝ) : phase m x * phase m y = phase m (x+y) := by sorry

theorem interpolate (x θ φ : ℝ) :
    (Transport.weight (x+θ) φ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * (phase m (x-φ)/3) := by sorry

theorem reconstruction (g : Profile) (a t θ : ℝ) :
    ((a*value g t θ : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * coefficient a g m t := by sorry

theorem coefficient_smooth (hg : Valid g) (N : ℕ) (a : ℝ) (m : ℤ) :
    ContDiffOn ℝ N (coefficient a g m) segment := by sorry

theorem coefficient_bound (hg : Valid g) (ha : |a| ≤ 1) (m : ℤ) {j N : ℕ} (hj : j ≤ N)
    (ht : t ∈ segment) :
    ‖iteratedDerivWithin j (coefficient a g m) segment t‖ ≤ 2*(3*((N:ℝ)+1))^j := by sorry

theorem coefficients (g : Fin q → Profile) (hg : ∀ i, Valid (g i)) (α : Fin q → ℝ)
    (ha : ∀ i, |α i| ≤ 1) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p) :
    ∃ f : Fin q → ℤ → ℝ → ℂ,
      (∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1)) ∧
      (∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, ((α i * value (g i) t θ:ℝ):ℂ) =
        ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t) ∧
      ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
        ∑ m ∈ Finset.Icc (-1:ℤ) 1, ∑ i, ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤
          ((L:ℝ)^(p+4))^(j+1) := by sorry

end FourierSchur.QueryCoefficients

end
end

-- Grid Cutoff Real
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix G. Reality of the extension of a trigonometric sum

All the extensions preserve homogeneous linear relations among the
coefficients at each fixed angle. Apply this to the vanishing of the
imaginary part of the synthesized signal.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridCutoff
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*} {s : Finset I} {F : I → E →L[ℝ] ℝ}
variable {f : I → ℝ → E} {L p n : ℕ} {P t : ℝ}

theorem relation_deriv (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (hp : p ≤ n) (ht : t ∈ Icc 0 1) :
    ∑ i ∈ s, F i (iteratedDerivWithin p (f i) (Icc 0 1) t) = 0 := by sorry

theorem relation_poly (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (t : ℝ) :
    ∑ i ∈ s, F i (poly n (f i) t) = 0 := by sorry

theorem relation_extend (hf : ∀ i ∈ s, ContDiffOn ℝ (4*L:ℕ) (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (P : ℝ) (ht : t ≤ 1) :
    ∑ i ∈ s, F i (extend L P (f i) t) = 0 := by sorry

theorem relation_below (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (ht : t ≤ 1) :
    ∑ i ∈ s, F i (GridSeed.below n (f i) t) = 0 := by sorry

theorem relation_globalRep (hf : ∀ i ∈ s, ContDiffOn ℝ n (f i) (Icc (-1) 1))
    (hz : ∀ t ∈ Icc (-1:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (t : ℝ) :
    ∑ i ∈ s, F i (GridSeed.globalRep n (f i) t) = 0 := by sorry

theorem relation_globalExt (hP : 0 < P)
    (hf : ∀ i ∈ s, ContDiffOn ℝ (4*L:ℕ) (f i) (Icc 0 1))
    (hz : ∀ t ∈ Icc (0:ℝ) 1, ∑ i ∈ s, F i (f i t) = 0) (t : ℝ) :
    ∑ i ∈ s, F i (globalExt L P (f i) t) = 0 := by sorry

open GridSymbol
def imaginary (z : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z)

variable {a : ℤ → ℝ → ℂ} {c : ℝ → ℝ → ℝ}

theorem modes_real (hP : 0 < P)
    (hf : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ContDiffOn ℝ (4*L:ℕ) (a m) (Icc 0 1))
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x)
    (t θ : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * globalExt L P (a m) t).im = 0 := by sorry

theorem modes_real_rep
    (hf : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ContDiffOn ℝ n (a m) (Icc (-1) 1))
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x)
    (t θ : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * GridSeed.globalRep n (a m) t).im = 0 := by sorry

end FourierSchur.GridCutoff

end
end

-- Modular Shear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.3, finite error of a single modular shear -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ModularShear

open Finset MeasureTheory Shears ShearGradient ShearTranslation ShearCells CellPermutation
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem normalized (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) :
    MemLp (wave s x) 2 volume ∧ (∫ z, energy (wave s x) z) = 1 := by sorry

theorem mean_size (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    Integrable (weighted size (wave s x)) ∧
    (∫ z, weighted size (wave s x) z) ≤ (Fintype.card I : ℝ) + l := by sorry

theorem changed_size (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {R : Pair I → Phase I} (hR : MeasurePreserving R volume volume)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hr : ∀ p, size p.1 + size p.2 ≤ C * size (R p)) :
    Integrable (weighted (moment δ) (wave s x ∘ R)) ∧
    (∫ p, weighted (moment δ) (wave s x ∘ R) p) ≤
      δ + C * ((Fintype.card (I ⊕ I) : ℝ) + l) := by sorry

omit [DecidableEq I] in
theorem size_join (p : Pair I) : size (join p) = size p.1 + size p.2 := by sorry

omit [DecidableEq I] in
theorem size_pushed {A : (I → ℂ) → I → ℂ} (ha : ∀ z, size (A z) ≤ size z) (p : Pair I) :
    size p.1 + size p.2 ≤ 3 * size (pushed A p) := by sorry

omit [DecidableEq I] in
theorem size_approx {A B : (I → ℂ) → I → ℂ} (ha : ∀ z, size (A z) ≤ size z)
    {δ : ℝ} (hab : ∀ z, size (B z - A z) ≤ δ) (z : I → ℂ) :
    size (B z) ≤ 2 * (δ + size z) := by sorry

def state (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (T : Phase I →ₗ[ℝ] Phase I) (p : Pair I) := wave s x (T (join p))

def shifted (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (T : Phase I →ₗ[ℝ] Phase I) (A : (I → ℂ) → I → ℂ)
    (p : Pair I) := wave s x (T (pushed A p))

def error (h δ C m : ℝ) := C * δ * (4 * m) + 2 * (4*h^2) * ((δ+C*m) + (δ+(3*C)*m))

variable {N : ℕ} [NeZero N]

theorem one_step (hn : 4 ≤ N) (he : Even N)
    (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {A : (I → ℂ) → I → ℂ} (ha : Measurable A) (hu : ∀ y, size (A y) ≤ size y)
    (d : Code N I → Delta I) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdisp : ∀ k, ∀ y ∈ boxC k, size (liftDelta (Grid.spacing N) (d k) - A y) ≤ δ)
    (T : Phase I →ₗ[ℝ] Phase I) (ht : MeasurePreserving T volume volume)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ z, size (T z) ≤ C * size z)
    (hiT : ∀ z, size z ≤ C * size (T z)) :
    ∑ p, ‖amplitude (permute d p) (state s x T) - amplitude p (shifted s x T A)‖ ^ 2 ≤
      error (Grid.spacing N) δ C ((Fintype.card (I ⊕ I) : ℝ) + l) := by sorry

end FourierSchur.ModularShear

end
end

-- Design Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Fixed vectors for the balanced representation

A balanced action on two words is conjugation of the corresponding
kernel. An injective word determines its commutant in the stable range.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignFixed
open DesignWalk
open DesignGram (e e_apply scale)
open Haar (power Word Kernel Intertwines rotate left right)
open scoped Classical

variable {d t : ℕ}

def unpack (x : Space t d) : Kernel t d ℂ := fun i j => x (i,j)

theorem unpack_injective : Function.Injective (unpack (t:=t) (d:=d)) := by sorry

theorem unpack_rep (U : Haar.Group d) (x : Space t d) :
    unpack (rep t d U x) = rotate U (unpack x) := by sorry

theorem mem_iff (x : Space t d) :
    x ∈ fixed (rep t d) ↔ ∀ U : Haar.Group d, Intertwines (unpack x) U.val := by sorry

theorem relabel (U : Haar.Mat d) (π : Equiv.Perm (Fin t)) (i k : Word t d) :
    power U i (k ∘ π) = power U (i ∘ π.symm) k := by sorry

theorem mem_fixed (π : Equiv.Perm (Fin t)) : e d t π ∈ fixed (rep t d) := by sorry

theorem scale_ne (ht : t ≤ d) : (scale d t : ℂ) ≠ 0 := by sorry

theorem decompose (ht : t ≤ d) {x : Space t d} (hx : x ∈ fixed (rep t d)) :
    ∃ c : Equiv.Perm (Fin t) → ℂ, x = ∑ π, c π • e d t π := by sorry

theorem stable (ht : t ≤ d) :
    fixed (rep t d) = Submodule.span ℂ (Set.range (e d t)) := by sorry

end FourierSchur.DesignFixed

end
end

-- Design Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Product rule for permutation states under a register split -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignGram
open scoped Classical
variable {d f g t : ℕ}

theorem scale_split (s : Fin d ≃ Fin f × Fin g) :
    scale d t = scale f t * scale g t := by sorry

theorem e_split (s : Fin d ≃ Fin f × Fin g) (π : Equiv.Perm (Fin t))
    (w : DesignWalk.Ind t d) :
    e d t π w =
      e f t π (fun u => (s (w.1 u)).1,fun u => (s (w.2 u)).1) *
      e g t π (fun u => (s (w.1 u)).2,fun u => (s (w.2 u)).2) := by sorry

end FourierSchur.DesignGram

end
end

-- Design Walk Coordinates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. The qubit and matrix alphabets use the same binary coordinates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open MPSCoordinates (index)
open Model (Bits UnitaryOn)
open scoped Matrix.Norms.L2Operator Classical

def coordinate (b : ℕ) : Model.Space b ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2^b)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (index b)

def conjugate {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    (E ≃ₗᵢ[ℂ] E) ≃* (F ≃ₗᵢ[ℂ] F) where
  toFun U := e.symm.trans (U.trans e)
  invFun V := e.trans (V.trans e.symm)
  left_inv U := by ext x; simp
  right_inv V := by ext x; simp
  map_mul' U V := by ext x; simp

def asMatrix (b : ℕ) : UnitaryOn b ≃* Haar.Group (2^b) :=
  (conjugate (coordinate b)).trans (matrixEquiv (Fin (2^b))).symm

variable {b : ℕ}

theorem coordinate_apply (x : Model.Space b) (i : Bits b) :
    coordinate b x (index b i) = x i := by sorry

theorem coordinate_single (j : Bits b) :
    coordinate b (EuclideanSpace.single j 1) = EuclideanSpace.single (index b j) 1 := by sorry

theorem coordinate_action (U : UnitaryOn b) (x : Model.Space b) :
    matrixEquiv _ (asMatrix b U) (coordinate b x) = coordinate b (U x) := by sorry

theorem entry (U : UnitaryOn b) (i j : Bits b) :
    (asMatrix b U).val (index b i) (index b j) = U (EuclideanSpace.single j 1) i := by sorry

end FourierSchur.DesignWalk

end
end

-- Design Walk Haar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Haar averaging is the projection onto the fixed space -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignWalk
open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator Classical
attribute [local instance] Haar.compact_group Haar.groupMeasurable Haar.groupBorel
  Haar.probability Haar.left_invariant

variable {t d : ℕ}

theorem rep_continuous (x : Space t d) : Continuous (fun U => rep t d U x) := by sorry

variable [NeZero d]

theorem integrable_rep (x : Space t d) :
    Integrable (fun U => rep t d U x) (Haar.measure d) := by sorry

theorem haar_mem (x : Space t d) :
    (∫ U, rep t d U x ∂Haar.measure d) ∈ fixed (rep t d) := by sorry

theorem inner_average (x y : Space t d) :
    ⟪y,∫ U, rep t d U x ∂Haar.measure d⟫_ℂ =
      ∫ U, ⟪y,rep t d U x⟫_ℂ ∂Haar.measure d := by sorry

theorem haar_projection (x : Space t d) :
    (fixed (rep t d)).starProjection x = ∫ U, rep t d U x ∂Haar.measure d := by sorry

theorem haar_coeff (i j : Ind t d) :
    ⟪basis i,(fixed (rep t d)).starProjection (basis j)⟫_ℂ =
      ∫ U, Haar.balanced i.1 i.2 j.1 j.2 U ∂Haar.measure d := by sorry

end FourierSchur.DesignWalk

end
end

-- Exterior Power Moment Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordered exterior moments. A bracket identifies one outgoing endpoint
and removes an occurrence, leaving the other endpoint at the same position. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
open scoped Classical
variable {V G : Type} [DecidableEq V] [DecidableEq G] {N : ℕ}

abbrev Reg (G : Type) (N r : ℕ) := States (G × Fin r) N
structure Model (G : Type) [DecidableEq G] (A : Type) [Ring A] [Algebra ℂ A] (r : ℕ)
    {N : ℕ} (I : Finset (Fin N)) where
  op : G → Fin N → Fin N → A
  ev : A →ₗ[ℂ] ℂ
  unit : ev 1 = 1
  bracket : ∀ g h u v a b,
    op g u v * op h a b - op h a b * op g u v =
      (r : ℂ)⁻¹ • ((if g = h ∧ u = b then op h a v else 0) -
        (if g = h ∧ a = v then op h u b else 0))
  left : ∀ g u v, v ∉ I ∨ u ∈ I → ∀ B, ev (op g u v * B) =
      if u = v ∧ v ∈ I then ev B else 0
  right : ∀ g u v, u ∉ I → ∀ B, ev (B * op g u v) = 0

def occupation (G : Type) [DecidableEq G] {r : ℕ} (hr : 0 < r) (I : Finset (Fin N)) :
    Model G (End (Reg G N r)) r I where
  op := entry r
  ev := {
    toFun := fun A => A (ket _ I) (fun _ => I)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  unit := by change ket (G × Fin r) I (fun _ => I) = 1; simp [ket]
  bracket := entry_lie r
  left := fun g u v h B => entry_bra hr _ _ h _
  right := by
    intro g u v h B
    change B (entry r g u v (ket _ I)) (fun _ => I) = 0
    rw [entry_ket r g _ h,map_zero]
    rfl

variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {I : Finset (Fin N)}

def word (R : Model G A r I) (g : V → G) (x y : V → Fin N) (L : List V) : A :=
  (L.map fun j => R.op (g j) (x j) (y j)).prod

omit [DecidableEq V] in
theorem word_cons (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i : V) (L : List V) :
    word R g x y (i::L) = R.op (g i) (x i) (y i) * word R g x y L := by sorry

theorem word_update (R : Model G A r I) (g : V → G) (x y : V → Fin N) {i : V} {L : List V}
    (hi : i ∉ L) (u v : Fin N) :
    word R g (Function.update x i u) (Function.update y i v) L = word R g x y L := by sorry

def merge (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i j : V) (L : List V) :
    A :=
  (r : ℂ)⁻¹ • ((if g i = g j ∧ x i = y j then word R g x (Function.update y j (y i)) L else 0)
    - (if g i = g j ∧ x j = y i then word R g (Function.update x j (x i)) y L else 0))

theorem merge_head (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i j : V) {L : List V}
    (hj : j ∉ L) :
    merge R g x y i j (j::L) = (R.op (g i) (x i) (y i) * R.op (g j) (x j) (y j)
      - R.op (g j) (x j) (y j) * R.op (g i) (x i) (y i)) * word R g x y L := by sorry

theorem merge_cons (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i j k : V) (L : List V)
    (hne : k ≠ j) :
    merge R g x y i j (k::L) = R.op (g k) (x k) (y k) * merge R g x y i j L := by sorry

theorem commute_word (R : Model G A r I) (g : V → G) (x y : V → Fin N) (i : V) {L : List V}
    (hl : L.Nodup) :
    R.op (g i) (x i) (y i) * word R g x y L -
      word R g x y L * R.op (g i) (x i) (y i) =
        ∑ j ∈ L.toFinset, merge R g x y i j L := by sorry

end FourierSchur.ExteriorPowerMoment

end
end

-- Query Segments Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact three-point residue recovery including the constant spectral component -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Transport QueryCoefficients

def sample (j : Fin 3) := (j.val:ℝ) * angle

variable {R : Type*} [CStarAlgebra R]

theorem field_chart (B P Q : R) (x : ℝ) :
    Infinity.field B P Q x =
      B + Real.cos x • (P+Q) + Real.sin x • (Complex.I • (P-Q)) := by sorry

theorem interpolate (B P Q : R) (x : ℝ) :
    Infinity.field B P Q x =
      ∑ i : Fin 3, weight x (sample i) • Infinity.field B P Q (sample i) := by sorry

theorem average (B P Q : R) :
    B = ∑ i : Fin 3, (1/3:ℝ) • Infinity.field B P Q (sample i) := by sorry

variable {q : ℕ}

def Signal (Z : Fin q → R) (ε : ℝ) (H : ℝ → R) : Prop :=
  ∃ (g : Fin q → Profile) (α : Fin q → ℝ) (ν s : ℝ),
    (∀ i, Valid (g i)) ∧ (∀ i, |α i| ≤ 1) ∧ 0 ≤ ν ∧ |s| ≤ ε ∧
    ∀ t : ℝ, H t = s • ∑ i, (α i * value (g i) t (ν*t)) • Z i

theorem constant_signal {Z : Fin q → R} {ε s : ℝ}
    (α : Fin q → ℝ) (hα : ∀ i, |α i| ≤ 1) (hs : |s| ≤ ε) :
    Signal Z ε (fun _ => s • ∑ i, α i • Z i) := by sorry

end FourierSchur.QuerySegments

end
end

-- Query Segments Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Geometric subdivision of (6.3) with explicit frequency and offset -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set NormedSpace Filter Topology Connection ConnectionCommute

variable {A : Type*} [CStarAlgebra A] {B P Q W : A} {T δ : ℝ} {n : ℕ}

def oscillatory (B P Q : A) (x d t : ℝ) : A :=
  (d/(1+d*t)) • Infinity.field B P Q (x*(1+d*t))

inductive SplitOK (B P Q : A) (T δ : ℝ) : (ℝ → A) → Prop
| first {a : ℝ} (ha : |a| ≤ δ) : SplitOK B P Q T δ (fun _ => a • (B+P+Q))
| last {a : ℝ} (ha : |a| ≤ δ) : SplitOK B P Q T δ (fun _ => a • B)
| interior {x d : ℝ} (hx : x ∈ Ioc (0:ℝ) (Real.exp T)) (hd : d ∈ Icc (0:ℝ) δ) :
    SplitOK B P Q T δ (oscillatory B P Q x d)

theorem oscillatory_deriv {U : ℝ → A} {x d t : ℝ} (hx : 0 < x)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : ∀ y > 0, HasDerivAt U (twist B P Q y * U y) y) :
    HasDerivAt (fun s => U (x*(1+d*s)))
      (oscillatory B P Q x d t * U (x*(1+d*t))) t := by sorry

def start (T : ℝ) (n i : ℕ) := cutoff T * (1 + stretch T n)^i

theorem Mesh.start_pos (h : Mesh T δ n) (i : ℕ) : 0 < start T n i := by sorry

theorem Mesh.start_mem (h : Mesh T δ n) (i : ℕ) (hi : i < 2*n) :
    start T n i ∈ Ioc (0:ℝ) (Real.exp T) := by sorry

theorem split_interior (h : Mesh T δ n) {U : ℝ → A}
    (hu : ∀ x > 0, U x ∈ unitary A)
    (hd : ∀ y > 0, HasDerivAt U (twist B P Q y * U y) y) :
    Uses (SplitOK B P Q T δ) (2*n) (U (cutoff T)⁻¹ * star (U (cutoff T))) := by sorry

theorem split (h : Mesh T δ n) (hw : Split B P Q W) :
    ∃ V, Uses (SplitOK B P Q T δ) (4*n) V ∧ ‖V-W‖ ≤ twistCost B P Q * cutoff T := by sorry

end FourierSchur.QuerySegments

end
end

-- Twist Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Bounds for the regularized edge generators -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSignal

open Set FourierSchur.TwistData FourierSchur.Connection
open FourierSchur.Transport FourierSchur.Infinity

variable {A : Type*} [CStarAlgebra A] (X Y : Signal A)

def cost (X : Signal A) : ℝ := ‖X.b‖+‖X.p‖+‖X.q‖

theorem nonneg : 0 ≤ cost X := by sorry

theorem value_add : (combine X Y).value = X.value + Y.value := by sorry

theorem wave_add (t : ℝ) : (combine X Y).wave t = X.wave t + Y.wave t := by sorry

theorem coeff_add (t : ℝ) : (combine X Y).coeff t = X.coeff t + Y.coeff t := by sorry

theorem wave_zero : X.wave 0 = X.value := by sorry

theorem value_skew : star X.value = -X.value := by sorry

theorem coeff_skew (x : ℝ) : star (X.coeff x) = -X.coeff x := by sorry

theorem smooth : ContDiffOn ℝ 1 X.coeff (Ioi 0) := by sorry

theorem zerobound : ‖X.b‖ ≤ cost X := by sorry

theorem wave_bound (x : ℝ) : ‖X.wave x‖ ≤ cost X := by sorry

theorem coeff_bound {x : ℝ} (hx : 0 < x) : ‖X.coeff x‖ ≤ x⁻¹ * cost X := by sorry

theorem remainder_bound {x : ℝ} (hx : 0 < x) :
    ‖X.coeff x - x⁻¹ • X.value‖ ≤ cost X := by sorry

theorem cis_lipschitz (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by sorry

theorem wave_lipschitz (x y : ℝ) : ‖X.wave x - X.wave y‖ ≤ |x-y| * cost X := by sorry

theorem shift_bound {x b : ℝ} (hb : 0 < b) (hx : b < x) :
    ‖X.coeff (x-b) - X.coeff x‖ ≤
      ((x-b)⁻¹*b + (x-b)⁻¹*x⁻¹*b)*cost X := by sorry

end FourierSchur.TwistSignal

end
end

-- Query Segments Finite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Subdividing the two-pole transport (6.2) in the logistic coordinate -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set NormedSpace Filter Topology Connection ConnectionCommute QueryCoefficients

variable {A : Type*} [CStarAlgebra A] {X Y W : A} {T δ : ℝ} {n : ℕ}

def logisticField (X Y : A) (u d t : ℝ) : A :=
  d • ((1-logistic (u+d*t)) • X + (-logistic (u+d*t)) • Y)

inductive FiniteOK (X Y : A) (T δ : ℝ) : (ℝ → A) → Prop
| first {a : ℝ} (ha : |a| ≤ δ) : FiniteOK X Y T δ (fun _ => a • X)
| last {a : ℝ} (ha : |a| ≤ δ) : FiniteOK X Y T δ (fun _ => a • Y)
| interior {u d : ℝ} (hu : |u| ≤ T) (hd : |d| ≤ δ) :
    FiniteOK X Y T δ (logisticField X Y u d)

theorem logistic_mem (u : ℝ) : logistic u ∈ Ioo (0:ℝ) 1 := by sorry

theorem logistic_derivative {U : ℝ → A} (u d t : ℝ)
    (hu : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y y * U y) y) :
    HasDerivAt (fun s => U (logistic (u+d*s)))
      (logisticField X Y u d t * U (logistic (u+d*t))) t := by sorry

def location (T : ℝ) (n i : ℕ) := -edge T + (2*edge T/n)*i

theorem Mesh.location_bound (h : Mesh T δ n) (i : ℕ) (hi : i < n) :
    |location T n i| ≤ T := by sorry

theorem finite_interior (h : Mesh T δ n) {U : ℝ → A}
    (hu : ∀ x ∈ Ioo (0:ℝ) 1, U x ∈ unitary A)
    (hd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y y * U y) y) :
    Uses (FiniteOK X Y T δ) n (U (1-cutoff T) * star (U (cutoff T))) := by sorry

theorem finite (h : Mesh T δ n) (hw : Phi X Y W) :
    ∃ V, Uses (FiniteOK X Y T δ) (3*n) V ∧ ‖V-W‖ ≤ (2*‖Y‖+2*‖X‖) * cutoff T := by sorry

end FourierSchur.QuerySegments

end
end
