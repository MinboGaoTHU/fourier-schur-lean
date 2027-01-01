import Reference.HarmonicAnalysis.Oscillator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Reference.Interactions.CollectiveOperators
import Reference.Foundations.Encodings
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Matrix.Basic
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Reference.Foundations.RegisterBlocks
import Mathlib.Data.Finset.Sort

-- Haar Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Replacing the Haar integral by the entrywise design of Lemma 7.3. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
attribute [local instance] compact_group groupMeasurable groupBorel probability left_invariant
variable {s b t : ℕ} {δ : ℝ} {E : Type*}

structure Design (s : ℕ) where
  n : ℕ
  p : Fin n → ℝ
  U : Fin n → Group s
  nonneg : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1

def balanced (i k x y : Word b s) (U : Group s) : ℂ :=
  ∏ a, U.val (i a) (x a) * star (U.val (k a) (y a))

theorem balanced_eq (i k x y : Word b s) (U : Group s) :
    balanced i k x y U = power U.val i x * power (star U.val) y k := by sorry

theorem balanced_continuous (i k x y : Word b s) : Continuous (balanced i k x y) := by sorry

variable [NeZero s]

/-- Exactly the balanced-entry test, allowing repeated indices. -/
def Design.Good (D : Design s) (t : ℕ) (δ : ℝ) : Prop :=
  ∀ (b : ℕ), b ≤ t → ∀ i k x y : Word b s,
    ‖(∑ j, (D.p j : ℂ) * balanced i k x y (D.U j)) -
      (∫ U, balanced i k x y U ∂measure s)‖ ≤ δ

variable [NormedRing E] [NormedAlgebra ℂ E]

def Design.moment (D : Design s) (T : Factors b s E) (i k : Word b s) : E :=
  ∑ j, (D.p j : ℂ) • ordered (fun a => conjugateBlock (D.U j) (T a) (i a) (k a))

omit [NeZero s] in
theorem expand_rotated (T : Factors b s E) (i k : Word b s) (U : Group s) :
    ordered (fun j => conjugateBlock U (T j) (i j) (k j)) =
      ∑ z : Word b s × Word b s, balanced i k z.1 z.2 U • kernelOf T z.1 z.2 := by sorry

omit [NeZero s] in
theorem Design.expand (D : Design s) (T : Factors b s E) (i k : Word b s) :
    D.moment T i k = ∑ z : Word b s × Word b s,
      (∑ j, (D.p j : ℂ) * balanced i k z.1 z.2 (D.U j)) • kernelOf T z.1 z.2 := by sorry

variable [CompleteSpace E]

theorem expand_haar (T : Factors b s E) (i k : Word b s) :
    moment T i k = ∑ z : Word b s × Word b s,
      (∫ U, balanced i k z.1 z.2 U ∂measure s) • kernelOf T z.1 z.2 := by sorry

/-- The full coefficient mass is bounded using the number s^(2b) of
pairs of alphabet assignments and a bound on the original entry products. -/
theorem Design.error {D : Design s} (hD : D.Good t δ) (hbt : b ≤ t)
    (T : Factors b s E) {K : ℝ} (hT : ∀ x y, ‖kernelOf T x y‖ ≤ K)
    (hδ : 0 ≤ δ) (i k : Word b s) :
    ‖D.moment T i k - Haar.moment T i k‖ ≤
      (s:ℝ)^(2*b) * (δ*K) := by sorry

end FourierSchur.Haar

end
end

-- Haar Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Extracting norm estimates for operator-valued Haar coefficients
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
attribute [local instance] compact_group groupMeasurable groupBorel probability left_invariant

variable {b s a : ℕ}

section Bound
variable [NeZero s] {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

/-- The Haar integral is an average, including for noncommuting coefficients. -/
theorem coefficient_bound (T : Factors b s E) (e : Fin b × Fin a ↪ Fin s)
    (π : Perm b) (v : E) {B : ℝ}
    (h : (∫ U, cycleSum T e π U ∂measure s) = (a^b) • v)
    (hB : ∀ U, ‖cycleSum T e π U‖ ≤ B) :
    (a:ℝ)^b * ‖v‖ ≤ B := by sorry

/-- Normalization by a^b and restoring the r^{-b} from T = S/r.
The input is a pointwise cycle-sum estimate on the unscaled S. -/
theorem scaled_coefficients (S : Factors b s E)
    (hb : 0 < b) (hbs : b ≤ s) (length : Perm b → ℕ)
    (hlen : ∀ π, length π ≤ b) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hcyc : ∀ π U, ‖cycleSum S (testSets b s) π U‖ ≤
      C * (s:ℝ)^b * r^(b - length π)) :
    ∃ c : Perm b → E,
      (∀ i k, moment S i k = Moments.permutationExpansion c i k) ∧
      ∀ π, (‖c π‖ / r^b) * r^(length π) ≤ C * (2 * b : ℝ)^b := by sorry

end Bound

end FourierSchur.Haar

end
end

-- Haar Leibniz
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Removing a single quadrature from a differentiated ordered string -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Haar Collective Finset
variable {I R : Type*} [Ring R] [Algebra ℂ R]

def derive (H X : R) := Complex.I • bracket H X

theorem derive_mul (H A B : R) :
    derive H (A*B) = derive H A * B + A * derive H B := by sorry

theorem derive_term (H : R) (Q : I → R)
    (h : ∀ i j, Commute (derive H (Q i)) (Q j)) (d : ℕ) (a : Fin (d+1) → I) :
    derive H (ordered (fun i => Q (a i))) = ∑ i, derive H (Q (a i)) *
      ordered (fun j => Q (a (i.succAbove j))) := by sorry

end FourierSchur.HaarPulse

end
end

-- Haar Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Transport the collective norm estimates to all Haar rotations. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open FourierSchur.HaarTrace Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def mix (U : Mat s) (v : Fin s → H) (i : Fin s) : H := ∑ j, U i j • v j

def pairing (v w : Fin s → H) : ℂ := ∑ i, inner ℂ (v i) (w i)

theorem mix_mul (A B : Mat s) (v : Fin s → H) :
    mix A (mix B v) = mix (A*B) v := by sorry

theorem mix_one (v : Fin s → H) : mix 1 v = v := by sorry

theorem mix_adjoint (A : Mat s) (v w : Fin s → H) :
    pairing (mix A v) w = pairing v (mix (star A) w) := by sorry

theorem pairing_energy (v : Fin s → H) : (pairing v v).re = energy v := by sorry

theorem mix_energy (U : Mat s) (hu : U ∈ unitary (Mat s)) (v : Fin s → H) :
    energy (mix U v) = energy v := by sorry

def rotated (U : Group s) (A : Matrix (Fin s) (Fin s) (Op H)) :=
  Matrix.of (conjugateBlock U A)

theorem rotate_run (U : Group s) (A : Matrix (Fin s) (Fin s) (Op H)) (v : Fin s → H) :
    run (rotated U A) v = mix U.val (run A (mix (star U.val) v)) := by sorry

theorem rotate_bound (U : Group s) {A : Matrix (Fin s) (Fin s) (Op H)} {K : ℝ}
    (h : BlockBound A K) : BlockBound (rotated U A) K := by sorry

theorem rotate_end (U : Group s) {A : Matrix (Fin s) (Fin s) (Op H)} {R : ℝ}
    (h : EndBound A R) : EndBound (rotated U A) R := by sorry

variable [CompleteSpace H]

theorem rotate_star (U : Group s) (A : Matrix (Fin s) (Fin s) (Op H)) :
    (rotated U A)ᴴ = rotated U (Aᴴ) := by sorry

end FourierSchur.Haar

end
end

-- Haar CCR
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The entrywise canonical relations underlying (H.3) -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarQuadrature
open Fock FockFields Collective Oscillator
variable {X M : Type*} [DecidableEq M]

theorem split_entry (r : ℕ) (q b : Bool) (m : M) :
    entry (X:=X) r q b m = lower r q b m + star (lower r q (!b) m) := by sorry

theorem star_entry (r : ℕ) (q b : Bool) (m : M) :
    star (entry (X:=X) r q (!b) m) = entry r q b m := by sorry

def orientation (q : Bool) := if q then -Complex.I else Complex.I

theorem difference (r : ℕ) (q t : Bool) :
    factor r q t - star (factor r q t) =
      if q = t then 0 else orientation q * (r:ℂ)⁻¹ := by sorry

theorem canonical (r : ℕ) (q t b c : Bool) (m n : M) :
    bracket (entry (X:=X) r q b m) (entry r t c n) =
      (if m = n ∧ b ≠ c ∧ q ≠ t then orientation q * (r:ℂ)⁻¹ else 0) •
        (1 : Op (States X M)) := by sorry

end FourierSchur.HaarQuadrature

end
end

-- Haar Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The full vacuum pairing estimate for an ordered list of (7.3) entries. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarQuadrature
open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields FourierSchur.HaarWick
open Finset
variable {X M V : Type*} [DecidableEq M] [Fintype M] (p : X → Prop) [DecidablePred p]

def rule (r : ℕ) (q b : V → Bool) (m : V → M) : Rule V (Op (States X M)) where
  bra := vacuum (M × Bool) p
  ket := vacuum (M × Bool) p
  field i := entry r (q i) (b i) (m i)
  lower i := lower r (q i) (b i) (m i)
  cov i j := if m i = m j ∧ b i ≠ b j then factor r (q i) (q j) else 0
  init i := bra _ _ _ _ _
  last i := ket _ _ _ _ _
  move i j := by
    have he := contraction (X:=X) r (q i) (q j) (b i) (b j) (m i) (m j)
    unfold Collective.bracket at he
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

variable {b r : ℕ}

def ordered (r : ℕ) (q t : Fin b → Bool) (m : Fin b → M) : Op (States X M) :=
  (List.ofFn fun i => entry r (q i) (t i) (m i)).prod

/-- Neither the choice of permutation nor its coefficient depends on
the mode labels. This is essential before summing over the endpoints. -/
theorem vacuum_moment (hr : 0 < r) (q t : Fin b → Bool) :
    ∃ n, n ≤ b.factorial ∧ ∃ ν : Fin n → Equiv.Perm (Fin b), ∃ c : Fin n → ℂ,
      (∀ a i, ν a i ≠ i ∧ ν a (ν a i) = i) ∧
      (∀ a, ‖c a‖ * (r:ℝ)^(HaarOrder.distance (ν a)) ≤ 1) ∧
      ∀ m : Fin b → M,
        vacuum (M × Bool) p * ordered r q t m * vacuum (M × Bool) p =
        (∑ a, if ∀ i, m i = m (ν a i) ∧ t i ≠ t (ν a i) then c a else 0) •
          vacuum (M × Bool) p := by sorry

variable {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]

/-- The physical mode for the original or adjoint entry. -/
def mode (a t : Bool) (g : G) (x y : P) : Bool × G × (P × P) :=
  (a,g,if t then (y,x) else (x,y))

omit [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P] in
theorem reverse_match (a a' t t' : Bool) (g g' : G) (x y x' y' : P) :
    (mode a t g x y = mode a' t' g' x' y' ∧ t ≠ t') ↔
    (a = a' ∧ g = g' ∧ t ≠ t' ∧ x = y' ∧ y = x') := by sorry

omit [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P] in
theorem physical_match (ν : Equiv.Perm (Fin b)) (hν : ∀ i, ν (ν i) = i)
    (a t : Fin b → Bool) (g : Fin b → G) (x y : Fin b → P) :
    (∀ i, mode (a i) (t i) (g i) (x i) (y i) =
        mode (a (ν i)) (t (ν i)) (g (ν i)) (x (ν i)) (y (ν i)) ∧ t i ≠ t (ν i)) ↔
    (∀ i, a i = a (ν i) ∧ g i = g (ν i) ∧ t i ≠ t (ν i) ∧ x i = y (ν i)) := by sorry

/-- The two independent arrays, group indices, and directed endpoints.
Each matched pair forces equal groups and opposite orientations. -/
theorem vacuum_matching (hr : 0 < r) (q t a : Fin b → Bool) :
    ∃ n, n ≤ b.factorial ∧ ∃ ν : Fin n → Equiv.Perm (Fin b), ∃ c : Fin n → ℂ,
      (∀ z i, ν z i ≠ i ∧ ν z (ν z i) = i) ∧
      (∀ z, ‖c z‖ * (r:ℝ)^(HaarOrder.distance (ν z)) ≤ 1) ∧
      ∀ (g : Fin b → G) (x y : Fin b → P),
        let Ω := vacuum ((Bool × G × (P × P)) × Bool) p
        Ω * ordered r q t (fun i => mode (a i) (t i) (g i) (x i) (y i)) * Ω =
          (∑ z, if ∀ i, a i = a (ν z i) ∧ g i = g (ν z i) ∧ t i ≠ t (ν z i) ∧
            x i = y (ν z i) then c z else 0) • Ω := by sorry

end FourierSchur.HaarQuadrature

end
end

-- Haar Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two-set unitary and conjugate letter actions of (7.6) -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open Finset Matrix
open scoped Classical ComplexConjugate
variable {s : ℕ}

def bar (U : Mat s) : Mat s := Matrix.of fun i j => star (U i j)

theorem bar_eq (U : Mat s) (i j : Fin s) : bar U i j = star (U i j) := by sorry

theorem bar_unitary (U : Group s) : bar U.val ∈ unitary (Mat s) := by sorry

def onSets (U : Mat s) : Mat (2*s) :=
  Matrix.of fun x y => if (finProdFinEquiv.symm x : Fin 2 × Fin s).1 =
      (finProdFinEquiv.symm y : Fin 2 × Fin s).1 then
    U (finProdFinEquiv.symm x : Fin 2 × Fin s).2 (finProdFinEquiv.symm y : Fin 2 × Fin s).2 else 0

theorem onSets_eq (U : Mat s) (a b : Fin 2) (i j : Fin s) :
    onSets U (finProdFinEquiv (a,i)) (finProdFinEquiv (b,j)) =
      if a = b then U i j else 0 := by sorry

theorem onSets_one : onSets (1 : Mat s) = 1 := by sorry

theorem onSets_mul (U T : Mat s) : onSets (U*T) = onSets U * onSets T := by sorry

theorem onSets_star (U : Mat s) : onSets Uᴴ = (onSets U)ᴴ := by sorry

theorem onSets_unitary {U : Mat s} (h : U ∈ unitary (Mat s)) :
    onSets U ∈ unitary (Mat (2*s)) := by sorry

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

theorem onSets_expansion (U : Mat s) (a b : Fin 2) (i j : Fin s)
    (f : Fin (2*s) → Fin (2*s) → H) :
    (∑ x, ∑ y, ((onSets U)ᴴ x (finProdFinEquiv (a,i)) *
        onSets U (finProdFinEquiv (b,j)) y) • f x y) =
    ∑ x, ∑ y, (star (U i x) * U j y) • f (finProdFinEquiv (a,x)) (finProdFinEquiv (b,y)) := by sorry

end FourierSchur.Haar

end
end

-- Haar Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two choices of data matrix in §7.1. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open FourierSchur.Collective
variable {s : ℕ} {W D I E : Type*} [Ring E]

def oriented (b : Bool) (A : I → I → E) : I → I → E :=
  if b then dual A else A

def letters (ι : D × Fin s ↪ I) (b : W → Bool) (A : W → I → I → E) : Data W D s E :=
  fun w a c i j => oriented (b w) (A w) (ι (c,j)) (ι (a,i))

theorem oriented_independent {A B : I → I → E} (h : Independent A B) (b c : Bool) :
    Independent (oriented b A) (oriented c B) := by sorry

variable [DecidableEq I]

theorem oriented_law {A : I → I → E} (h : UnitsLaw A) (b : Bool) :
    UnitsLaw (oriented b A) := by sorry

theorem letters_law [DecidableEq W] [DecidableEq D] {R : Type*} [NormedRing R]
    (ι : D × Fin s ↪ I) (b : W → Bool) (A : W → I → I → R)
    (h : ∀ w, UnitsLaw (A w)) (hc : ∀ w v, w ≠ v → Independent (A w) (A v)) :
    DataLaw (letters ι b A) := by sorry

end FourierSchur.Haar

end
end

-- Haar Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Haar coefficient decay in Appendix H.2

For each data factor fix the word and the incoming and outgoing set
indices. All factors are conjugated by the same Haar unitary. Matrix
units for the two words commute across words. We use the transposed
matrix-unit relations and the three collective norm estimates.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open FourierSchur.HaarOrder FourierSchur.HaarTrace Finset
open scoped Matrix Matrix.Norms.L2Operator
attribute [local instance] compact_group groupMeasurable groupBorel probability left_invariant

variable {s b a : ℕ} {W D E : Type*}

def factor (S : Data W D s E) (w : Fin b → W) (l h : Fin b → D) : Factors b s E :=
  fun i => S (w i) (l i) (h i)

/-- The set index at the right endpoint travels with its matched vertex. -/
def edges (S : Data W D s E) (w : Fin b → W) (l h : Fin b → D)
    (e : Fin b × Fin a ↪ Fin s) (π : Perm b) : Blocks (Fin b) (Fin a) E :=
  fun i j x y => S (w i) (l i) (h (π j)) (e (i,x)) (e (j,y))

theorem cycle_edges [NormedRing E] [NormedAlgebra ℂ E] (U : Group s)
    (S : Data W D s E) (w : Fin b → W) (l h : Fin b → D)
    (e : Fin b × Fin a ↪ Fin s) (π : Perm b) :
    cycleSum (factor S w l h) e π U =
      tour (edges (rotateData U S) w l h e π) π⁻¹ (List.finRange b) := by sorry

variable [DecidableEq W] [DecidableEq D]

theorem edge_exchange [NormedRing E] [NormedAlgebra ℂ E] {S : Data W D s E}
    (hs : DataLaw S) (w : Fin b → W) (l h : Fin b → D)
    (e : Fin b × Fin a ↪ Fin s) (π : Perm b) :
    Exchange (edges S w l h e π) (fun i j => w i = w j ∧ l i = h (π i)) := by sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- The three pointwise collective bounds on rotated blocks. The last
is the one-edge sum over a partial matching of the alphabet. -/
def Estimates (S : Data W D s (Op H)) (r : ℝ) : Prop :=
  ∀ (U : Group s) w l h,
    let R := Matrix.of (rotateData U S w l h)
    BlockBound R (3*s) ∧ BlockBound (Rᴴ) (3*s) ∧
    EndBound R (r*(3*s)^2) ∧ EndBound (Rᴴ) (r*(3*s)^2) ∧
    ∀ (m : ℕ) (i j : Fin m ↪ Fin s), ‖Matrix.trace (R.submatrix i j)‖ ≤ 3*s*r

def testEmbedding (e : Fin b × Fin a ↪ Fin s) (j : Fin b) : Fin a ↪ Fin s :=
  ⟨fun x => e (j,x), fun _ _ h => congrArg Prod.snd (e.injective h)⟩

omit [DecidableEq W] [DecidableEq D] [Nontrivial H] in
theorem edge_norm {S : Data W D s (Op H)} {r : ℝ} (hs : Estimates S r)
    (U : Group s) (w : Fin b → W) (l h : Fin b → D)
    (e : Fin b × Fin a ↪ Fin s) (π : Perm b) (i j : Fin b) :
    Segment r (3*s) (Matrix.of (edges (rotateData U S) w l h e π i j)) := by sorry

theorem cycle_pointwise {S : Data W D s (Op H)} {r : ℝ} (hr : 1 ≤ r)
    (hS : DataLaw S) (hs : Estimates S r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) (π : Perm b) (U : Group s) :
    ‖cycleSum (factor S w l h) (testSets b s) π U‖ ≤
      (3*(1+2*(b:ℝ)^2))^b * (s:ℝ)^b * r^(b - distance π) := by sorry

variable [NeZero s]

theorem coefficient_decay {S : Data W D s (Op H)} {r : ℝ} (hr : 1 ≤ r)
    (hS : DataLaw S) (hs : Estimates S r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) :
    ∃ c : Perm b → Op H,
      (∀ i k, moment (factor S w l h) i k = Moments.permutationExpansion c i k) ∧
      ∀ π, (‖c π‖ / r^b) * r^(distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b := by sorry

omit [CompleteSpace H] [Nontrivial H] in
theorem moment_scaling (T : Factors b s (Op H)) (z : ℂ) (i k : Word b s) :
    moment (fun j x y => z • T j x y) i k = z^b • moment T i k := by sorry

/-- Data-factor conclusion of H.2, with exactly the scaled factors T = S/r.
The polynomial prefactor is explicit and independent of s,r. -/
theorem normalized_coefficients {S : Data W D s (Op H)} {r : ℝ} (hr : 1 ≤ r)
    (hS : DataLaw S) (hs : Estimates S r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) :
    ∃ c : Perm b → Op H,
      (∀ i k, moment (fun j x y => (r:ℂ)⁻¹ • S (w j) (l j) (h j) x y) i k =
        Moments.permutationExpansion c i k) ∧
      ∀ π, ‖c π‖ * r^(distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b := by sorry

end FourierSchur.Haar

end
end

-- Haar Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Infinitesimal Heisenberg formulas at a pulse, H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective Finset HaarQuadrature
variable {I R : Type*} [DecidableEq I] [Fintype I] [Ring R] [Algebra ℂ R]
variable {A Z : I → I → R}

/-- Matrix of transposed collective entries scaled as in §7.1. -/
def T (r : ℕ) (A : I → I → R) (i j : I) := (r:ℂ)⁻¹ • A j i

/-- The pulse has been expressed in its moving basis. -/
theorem data (hA : UnitsLaw A) (hZ : Independent A Z) (r : ℕ) (i j : I) :
    bracket (J A Z) (T r A i j) = compose (T r A) Z i j - compose Z (T r A) i j := by sorry

theorem quadrature (r : ℕ) (i j : I) (X : R) (c : ℂ)
    (hA : ∀ x y, Commute (A x y) X)
    (hZ : ∀ x y, bracket (Z x y) X =
      if x = j ∧ y = i then (c * (r:ℂ)⁻¹) • (1:R) else 0) :
    bracket (J A Z) X = c • T r A i j := by sorry

omit [DecidableEq I] [Algebra ℂ R] in
theorem fixed (X : R) (hA : ∀ x y, Commute (A x y) X)
    (hZ : ∀ x y, Commute (Z x y) X) : bracket (J A Z) X = 0 := by sorry

end FourierSchur.HaarPulse

end
end

-- Haar Idle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Identity occurrences at arbitrary cuts in a numerical string

An identity has both endpoints but contributes no field to a vacuum
expectation. Its position delta is encoded by a fixed point of the same
Wick permutation. This permits pinching at either side of any numerical
factor, including inside a longer string.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarQuadrature
open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields FourierSchur.HaarWick
open Finset
variable {X M V G P E : Type*} {b r : ℕ} [DecidableEq M] [Fintype M]
  [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P] (p : X → Prop) [DecidablePred p]

omit [Fintype P] in
theorem skip_product [MonoidWithZero E] (f : V → E) (idle : V → Bool)
    (x y : V → P) (L : List V) :
    (L.map (fun i => if idle i then if x i = y i then 1 else 0 else f i)).prod =
    if ∀ i ∈ L, idle i = true → x i = y i then
      ((L.filter (fun i => !(idle i))).map f).prod else 0 := by sorry

def padded (r : ℕ) (q t a idle : Fin b → Bool) (g : Fin b → G) (x y : Fin b → P) :
    Op (States X (Bool × G × (P × P))) :=
  (List.ofFn (fun i => if idle i then if x i = y i then 1 else 0 else
    entry r (q i) (t i) (mode (a i) (t i) (g i) (x i) (y i)))).prod

omit [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P] in
theorem padded_match (idle : Fin b → Bool) (ν : Equiv.Perm (Fin b))
    (hf : ∀ i, idle i = true → ν i = i)
    (hi : ∀ i, idle i = false → ν (ν i) = i)
    (a t : Fin b → Bool) (g : Fin b → G) (x y : Fin b → P) :
    ((∀ i, idle i = true → x i = y i) ∧
      ∀ i, idle i = false → mode (a i) (t i) (g i) (x i) (y i) =
        mode (a (ν i)) (t (ν i)) (g (ν i)) (x (ν i)) (y (ν i)) ∧ t i ≠ t (ν i)) ↔
      ((∀ i, g i = g (ν i) ∧ x i = y (ν i)) ∧
      ∀ i, idle i = false → a i = a (ν i) ∧ t i ≠ t (ν i)) := by sorry

theorem padded_matching (hr : 0 < r) (q t a idle : Fin b → Bool) :
    ∃ n, n ≤ b.factorial ∧ ∃ ν : Fin n → Equiv.Perm (Fin b), ∃ c : Fin n → ℂ,
      (∀ z, ‖c z‖ * (r:ℝ)^(HaarOrder.distance (ν z)) ≤ 1) ∧
      ∀ (g : Fin b → G) (x y : Fin b → P),
        let Ω := vacuum ((Bool × G × (P × P)) × Bool) p
        Ω * padded r q t a idle g x y * Ω =
          (∑ z, if ∀ i, g i = g (ν z i) ∧ x i = y (ν z i) then
            if ∀ i, idle i = false → a i = a (ν z i) ∧ t i ≠ t (ν z i) then c z else 0
            else 0) • Ω := by sorry

end FourierSchur.HaarQuadrature

end
end

-- Haar Match
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The singleton estimate and the data moment before choosing a basis. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open FourierSchur.HaarOrder FourierSchur.HaarTrace Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {s m b : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def matchMatrix (U : Group s) (e f : Fin m ↪ Fin s) : Mat s :=
  Matrix.of fun i j => ∑ a, U.val (e a) i * star (U.val (f a) j)

def IsContraction (B : Mat s) : Prop := ∀ v : Fin s → ℂ, energy (mix B v) ≤ energy v

/-- An independent matching of the rows and columns is a partial isometry.
Rotating both sides preserves the contraction bound. -/
theorem match_contraction (U : Group s) (e f : Fin m ↪ Fin s) :
    IsContraction (matchMatrix U e f) := by sorry

/-- The one-edge estimate is an estimate on testing against scalar contractions. -/
def TestBound (A : Matrix (Fin s) (Fin s) (Op H)) (R : ℝ) : Prop :=
  ∀ B : Mat s, IsContraction B → ‖∑ i, ∑ j, B i j • A i j‖ ≤ R

theorem rotate_trace {A : Matrix (Fin s) (Fin s) (Op H)} {R : ℝ} (h : TestBound A R)
    (U : Group s) (e f : Fin m ↪ Fin s) :
    ‖Matrix.trace ((rotated U A).submatrix e f)‖ ≤ R := by sorry

variable {W D : Type*} [CompleteSpace H]

/-- All hypotheses on entries in the original basis. No quantification over
Haar rotations or test sets occurs in this condition. -/
def InputBounds (S : Data W D s (Op H)) (r : ℝ) : Prop :=
  ∀ w l h,
    let R := Matrix.of (S w l h)
    BlockBound R (3*s) ∧ BlockBound (Rᴴ) (3*s) ∧
    EndBound R (r*(3*s)^2) ∧ EndBound (Rᴴ) (r*(3*s)^2) ∧ TestBound R (3*s*r)

theorem InputBounds.estimates {S : Data W D s (Op H)} {r : ℝ} (h : InputBounds S r) :
    Estimates S r := by sorry

variable [DecidableEq W] [DecidableEq D] [Nontrivial H] [NeZero s]

/-- Main data coefficient bound of H.2. The factors may be noncommuting
and choose arbitrary pairs of set indices at each position. -/
theorem data_moment {S : Data W D s (Op H)} {r : ℝ} (hr : 1 ≤ r)
    (hS : DataLaw S) (hs : InputBounds S r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) :
    ∃ c : Perm b → Op H,
      (∀ i k, moment (fun j x y => (r:ℂ)⁻¹ • S (w j) (l j) (h j) x y) i k =
        Moments.permutationExpansion c i k) ∧
      ∀ π, ‖c π‖ * r^(distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b := by sorry

end FourierSchur.Haar

end
end

-- Haar Response
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Heisenberg derivatives of a full sparse quadrature block, H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective Finset HaarQuadrature Fock FockFields
variable {I M X R : Type*} [DecidableEq I] [Fintype I]
  [DecidableEq M] [Fintype M] [Ring R] [Algebra ℂ R]

/-- The endpoint maps specify one coordinate for each nonzero position
in the (1,0) block of the chosen array. -/
def field (r : ℕ) (q : Bool) (a : M → ℂ) (src dst : M → I)
    (ι : Op (States X M) →ₐ[ℂ] R) (i j : I) :=
  ∑ m, ((if i = src m ∧ j = dst m then a m • ι (entry r q false m) else 0) +
        (if i = dst m ∧ j = src m then star (a m) • ι (entry r q true m) else 0))

omit [Fintype M] in
theorem scalar_relation (r : ℕ) (q t b c : Bool) (m n : M)
    (ι : Op (States X M) →ₐ[ℂ] R) :
    bracket (ι (entry r q b m)) (ι (entry r t c n)) =
      (if m = n ∧ b ≠ c ∧ q ≠ t then orientation q * (r:ℂ)⁻¹ else 0) • (1 : R) := by sorry

omit [Fintype I] in
theorem field_relation (r : ℕ) (q t : Bool) (a : M → ℂ) (src dst : M → I)
    (ι : Op (States X M) →ₐ[ℂ] R) (n : M) (i j : I) :
    bracket (field r q a src dst ι i j) (ι (entry r t false n)) =
      if i = dst n ∧ j = src n then
        ((if q = t then 0 else star (a n) * orientation q) * (r:ℂ)⁻¹) • (1:R) else 0 := by sorry

theorem field_deriv (r : ℕ) (q t : Bool) (a : M → ℂ) (src dst : M → I)
    (ι : Op (States X M) →ₐ[ℂ] R) (n : M) (A : I → I → R)
    (hA : ∀ x y, Commute (A x y) (ι (entry r t false n))) :
    Complex.I • bracket (J A (field r q a src dst ι)) (ι (entry r t false n)) =
      (if q = t then 0 else if q then star (a n) else -star (a n)) • T r A (src n) (dst n) := by sorry

end FourierSchur.HaarPulse

end
end

-- Haar Taylor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # All formal data-pulse coefficients, on a common invariant domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective Finset
variable {R : Type*} [Ring R] [Algebra ℂ R]

def ad (H : R) : Module.End ℂ R :=
  LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H

def sandwich (Z : R) : Module.End ℂ R :=
  LinearMap.mulLeft ℂ (-Z) + LinearMap.mulRight ℂ Z

theorem ad_apply (H X : R) : ad H X = H*X - X*H := by sorry

theorem sandwich_apply (Z X : R) : sandwich Z X = X*Z - Z*X := by sorry

theorem ad_comm {H Z : R} (h : Commute H Z) : Commute (ad H) (sandwich Z) := by sorry

theorem repeated {H Z X : R} (h : Commute H Z) (he : ad H X = X*Z - Z*X) (n : ℕ) :
    (ad H ^ n) X = (sandwich Z ^ n) X := by sorry

theorem binomial (Z X : R) (n : ℕ) :
    (sandwich Z ^ n) X =
      ∑ m ∈ antidiagonal n, n.choose m.1 • ((-Z)^m.1 * (X * Z^m.2)) := by sorry

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem scalar_ad (H : R) (X : Matrix I I R) (i j : I) :
    (ad (Matrix.scalar I H) X) i j = bracket H (X i j) := by sorry

theorem matrix_expansion {H : R} {Z X : Matrix I I R}
    (hz : ∀ i j, bracket H (Z i j) = 0)
    (hx : ∀ i j, bracket H (X i j) = compose X Z i j - compose Z X i j)
    (n : ℕ) :
    (ad (Matrix.scalar I H) ^ n) X =
      ∑ m ∈ antidiagonal n, n.choose m.1 • ((-Z)^m.1 * (X * Z^m.2)) := by sorry

end FourierSchur.HaarPulse

end
end

-- Haar Diagram
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Index expansion of a trace of data and auxiliary entries

Vertices are the nonlinear factors, in two classes. A numerical transition
runs from each outgoing endpoint to the incoming endpoint of its successor
τ. A diagram is indexed by its start and first vertex after its end.
A pinch in K relates the incoming label of its first vertex to the
outgoing label of its last vertex, before the next numerical transition.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops

open FourierSchur.Haar Finset
open scoped Matrix.Norms.L2Operator Classical
variable {b c g r n : ℕ}

abbrev Ports (b c : ℕ) := Fin b ⊕ Fin c
abbrev Labels (b c g r : ℕ) := (Ports b c → Fin g) × (Ports b c → Fin r)
abbrev Pins (b c : ℕ) := List (Ports b c × Ports b c)

inductive Diagram (τ : Equiv.Perm (Ports b c)) (K : Pins b c) :
    Ports b c → Ports b c → ℕ → List (Ports b c) → Prop where
  | empty (i) : Diagram τ K i i 0 []
  | data (i : Fin b) : Diagram τ K (.inl i) (τ (.inl i)) 1 [.inl i]
  | auxiliary (i : Fin c) : Diagram τ K (.inr i) (τ (.inr i)) 0 [.inr i]
  | product {i j k} {a b : ℕ} {P Q} :
      Diagram τ K i j a P → Diagram τ K j k b Q → Diagram τ K i k (a+b) (P++Q)
  | pinch {i j} {a : ℕ} {P} :
      Diagram τ K i j a P → a ≤ 1 → (i,τ.symm j) ∈ K → Diagram τ K i j 0 P

def ties (K : Pins b c) (p : Equiv.Perm (Ports b c)) : Pins b c :=
  K.map (fun t => (p t.1,t.2)) ++ (List.finRange c).map (fun i => (p (.inr i),.inr i))

theorem Diagram.walk {τ : Equiv.Perm (Ports b c)} {K : Pins b c} {x y L}
    (h : Diagram τ K x y n L) (p : Equiv.Perm (Ports b c)) :
    Walk τ p (ties K p) x y n L := by sorry

def relabel (p : Equiv.Perm (Ports b c)) (o : Labels b c g r) : Labels b c g r :=
  (o.1 ∘ p,o.2 ∘ p)

def valid (K : Pins b c) (i o : Labels b c g r) : Prop :=
  (∀ e ∈ K, i.1 e.1 = o.1 e.2) ∧ ∀ j, i.1 (.inr j) = o.1 (.inr j)

theorem valid_iff (K : Pins b c) (p : Equiv.Perm (Ports b c)) (o : Labels b c g r) :
    valid K (relabel p o) o ↔ agrees (ties K p) o.1 := by sorry

def dataMatch (π : Perm b) (i o : Labels b c g r) : Prop :=
  ∀ j, (i.1 (.inl j), i.2 (.inl j)) = (o.1 (.inl (π j)),o.2 (.inl (π j)))

def auxMatch (ν : Perm c) (i o : Labels b c g r) : Prop :=
  ∀ j, o.1 (.inr j) = o.1 (.inr (ν j)) ∧ i.2 (.inr j) = o.2 (.inr (ν j))

theorem unique_labels {K : Pins b c} {i o : Labels b c g r} {π : Perm b} {ν : Perm c}
    (h : valid K i o) (hd : dataMatch π i o) (ha : auxMatch ν i o) :
    i = relabel (Equiv.sumCongr π ν) o := by sorry

theorem aux_relabel {K : Pins b c} {o : Labels b c g r} {π : Perm b} {ν : Perm c}
    (h : valid K (relabel (Equiv.sumCongr π ν) o) o) :
    auxMatch ν (relabel (Equiv.sumCongr π ν) o) o := by sorry

def edge (A : Ports b c → Mat g) (τ : Equiv.Perm (Ports b c))
    (z z' : Ports b c → Fin g) := ∏ x, A x (z x) (z' (τ x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The group pinches, numerical transitions, auxiliary vacuum expectation
and the ordered data moment, summed over all endpoint labels. -/
def raw (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (D : Labels b c g r → Labels b c g r → E)
    (F : Labels b c g r → Labels b c g r → ℂ) : E :=
  ∑ o, ∑ i, if valid K i o then
      (edge A τ o.1 i.1 * edge B τ o.2 i.2 * F i o) • D i o else 0

def dataTerm (π : Perm b) (C : E) (i o : Labels b c g r) : E :=
  if dataMatch π i o then C else 0

def auxTerm (ν : Perm c) (a : ℂ) (i o : Labels b c g r) : ℂ :=
  if auxMatch ν i o then a else 0

theorem separate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (D : ι → Labels b c g r → Labels b c g r → E)
    (F : κ → Labels b c g r → Labels b c g r → ℂ) :
    raw τ K A B (fun i o => ∑ x, D x i o) (fun i o => ∑ y, F y i o) =
      ∑ x, ∑ y, raw τ K A B (D x) (F y) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Loops
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Scalar loops of numerical contractions in Appendix H.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator
variable {V W : Type*} [Fintype V] [Fintype W] {s : ℕ}

theorem diagonal {A : Mat s} (h : IsContraction A) (i : Fin s) : ‖A i i‖ ≤ 1 := by sorry

theorem trace {A : Mat s} (h : IsContraction A) : ‖Matrix.trace A‖ ≤ s := by sorry

theorem comp {A B : Mat s} (hA : IsContraction A) (hB : IsContraction B) :
    IsContraction (A*B) := by sorry

variable [DecidableEq V]

def network (A : V → Mat s) (p : Equiv.Perm V) : ℂ :=
  ∑ z : V → Fin s, ∏ i, A i (z i) (z (p i))

variable [NeZero s]

theorem scalar_order (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    (p : Equiv.Perm V) (L : List V) (hl : Valid p L) :
    (s:ℝ)^(distance p) * ‖tour (blocks A) p L‖ ≤ (s:ℝ)^(Fintype.card V) := by sorry

theorem network_bound (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    (p : Equiv.Perm V) :
    ‖network A p‖ ≤ (s:ℝ)^(Nat.card (OrbitOf p)) := by sorry

/-- One initial position loop. Independent data and oscillator permutations
may reconnect it. This gives the exact power needed to cancel both costs. -/
theorem position [DecidableEq W] (A : V ⊕ W → Mat s) (ha : ∀ i, IsContraction (A i))
    (τ : Equiv.Perm (V ⊕ W)) (ht : Nat.card (OrbitOf τ) ≤ 1)
    (π : Equiv.Perm V) (ν : Equiv.Perm W) :
    ‖network A (τ * Equiv.sumCongr π ν)‖ ≤
      (s:ℝ)^(distance π) * (s:ℝ)^(distance ν) * s := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Numerical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Combining the prescribed seed-independent numerical matrices -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {s g r : ℕ}

theorem adjoint_bound {A : Mat s} (h : IsContraction A) : IsContraction (star A) := by sorry

abbrev Alphabet (g r : ℕ) := Fin 2 × Fin g × Fin r

/-- A missing transition is encoded by a zero matrix on that row of sets.
The partial permutation on two sets is completed on unused rows. -/
structure Numerical (g r : ℕ) where
  next : Equiv.Perm (Fin 2)
  A : Fin 2 → Mat g
  B : Fin 2 → Mat r
  ha : ∀ i, IsContraction (A i)
  hb : ∀ i, IsContraction (B i)

namespace Numerical

def matrix (N : Numerical g r) : Matrix (Alphabet g r) (Alphabet g r) ℂ :=
  Matrix.of fun x y => if N.next x.1 = y.1 then
    N.A x.1 x.2.1 y.2.1 * N.B x.1 x.2.2 y.2.2 else 0

def unit (g r : ℕ) : Numerical g r :=
  ⟨1,fun _ => 1,fun _ => 1,fun _ v => by rw [mix_one],fun _ v => by rw [mix_one]⟩

theorem unit_matrix : (unit g r).matrix = 1 := by sorry

def append (N M : Numerical g r) : Numerical g r where
  next := M.next * N.next
  A i := N.A i * M.A (N.next i)
  B i := N.B i * M.B (N.next i)
  ha i := comp (N.ha i) (M.ha _)
  hb i := comp (N.hb i) (M.hb _)

theorem append_matrix (N M : Numerical g r) :
    (N.append M).matrix = N.matrix * M.matrix := by sorry

def dagger (N : Numerical g r) : Numerical g r where
  next := N.next⁻¹
  A i := star (N.A (N.next⁻¹ i))
  B i := star (N.B (N.next⁻¹ i))
  ha i := adjoint_bound (N.ha (N.next⁻¹ i))
  hb i := adjoint_bound (N.hb (N.next⁻¹ i))

theorem dagger_matrix (N : Numerical g r) : N.dagger.matrix = N.matrixᴴ := by sorry

def collapse : List (Numerical g r) → Numerical g r
  | [] => unit g r
  | M::L => M.append (collapse L)

theorem collapse_matrix (L : List (Numerical g r)) :
    (collapse L).matrix = (L.map matrix).prod := by sorry

end Numerical
end FourierSchur.HaarLoops

end
end

-- Haar Signs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A shared diagonal sign enforces a repeated group label. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical
variable {V : Type} [Fintype V] [DecidableEq V] {s n : ℕ}

abbrev Signs (s : ℕ) := Fin s → Bool

def sign (σ : Signs s) (i : Fin s) : ℂ := Moments.signAt σ i

theorem sign_norm (σ : Signs s) (i : Fin s) : ‖sign σ i‖ = 1 := by sorry

theorem sign_identity (i j : Fin s) :
    ∑ σ : Signs s, sign σ i * sign σ j = if i = j then (Fintype.card (Signs s) : ℂ) else 0 := by sorry

def tagged (A : V → Mat s) (a : V) (σ : Signs s) : V → Mat s :=
  fun i => Matrix.of fun x y => (if i = a then sign σ x else 1) * A i x y

theorem tag_bound (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    (a : V) (σ : Signs s) (i : V) : IsContraction (tagged A a σ i) := by sorry

def eval (A : V → Mat s) (p : Equiv.Perm V) (z : V → Fin s) :=
  ∏ i, A i (z i) (z (p i))

def constrained (A : V → Mat s) (p : Equiv.Perm V) (T : List (V × V)) : ℂ :=
  ∑ z : V → Fin s, if agrees T z then eval A p z else 0

theorem tag_eval (A : V → Mat s) (p : Equiv.Perm V) (a : V) (σ : Signs s) (z : V → Fin s) :
    eval (tagged A a σ) p z = sign σ (z a) * eval A p z := by sorry

theorem enforce (A : V → Mat s) (p : Equiv.Perm V) (T : List (V × V)) (a b : V) :
    (∑ σ : Signs s, constrained (tagged (tagged A a σ) b σ) p T) =
      (Fintype.card (Signs s):ℂ) * constrained A p ((a,b)::T) := by sorry

variable [NeZero s]

theorem constrained_bound (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    (p : Equiv.Perm V) (T : List (V × V)) :
    ‖constrained A p T‖ ≤ (s:ℝ)^(Nat.card (OrbitOf p)) := by sorry

theorem equivalent_value (A : V → Mat s) {p q : Equiv.Perm V}
    {T : List (V × V)} (h : Equivalent T q p) :
    constrained A p T = constrained A q T := by sorry

/-- Every pinched interval allows at most one exposed data factor.
For n external data factors, at most n+1 group loops survive. -/
theorem group_bound (A : V → Mat s) (ha : ∀ i, IsContraction (A i))
    {τ p : Equiv.Perm V} {T : List (V × V)} {x y : V} {L : List V}
    (h : Walk τ p T x y n L) (hall : ∀ i, i ∈ L) :
    ‖constrained A (p * τ) T‖ ≤ (s:ℝ)^(n+1) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Outside
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Numerical factors to the left and right of an open product -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix Classical

variable {s g r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem mix_finite [FiniteDimensional ℂ H] {A : Mat s} (ha : IsContraction A)
    (v : Fin s → H) : energy (mix A v) ≤ energy v := by sorry

theorem mix_arbitrary {A : Mat s} (ha : IsContraction A)
    (v : Fin s → H) : energy (mix A v) ≤ energy v := by sorry

theorem transpose_bound {A : Mat s} (ha : IsContraction A) : IsContraction Aᵀ := by sorry

namespace Numerical

def transpose (N : Numerical g r) : Numerical g r where
  next := N.next⁻¹
  A i := (N.A (N.next⁻¹ i))ᵀ
  B i := (N.B (N.next⁻¹ i))ᵀ
  ha _ := transpose_bound (N.ha _)
  hb _ := transpose_bound (N.hb _)

theorem transpose_matrix (N : Numerical g r) : N.transpose.matrix = N.matrixᵀ := by sorry

def run (N : Numerical g r) (v : Alphabet g r → H) (i : Alphabet g r) :=
  ∑ j, N.matrix i j • v j

theorem run_eq (N : Numerical g r) (v : Alphabet g r → H) (a : Fin 2) (x : Fin g) (i : Fin r) :
    N.run v (a,x,i) = mix (N.A a) (fun y => mix (N.B a) (fun j => v (N.next a,y,j)) i) x := by sorry

theorem run_bound (N : Numerical g r) (v : Alphabet g r → H) :
    energy (N.run v) ≤ energy v := by sorry

def sandwich {I : Type*} (A B : Numerical g r) (M : Alphabet g r → Alphabet g r → I → H)
    (x y : Alphabet g r) (z : I) :=
  ∑ i, ∑ j, (A.matrix x i * B.matrix j y) • M i j z

theorem sandwich_one (A B : Numerical g r) (M : Alphabet g r → Alphabet g r → H) :
    (∑ x, ∑ y, ‖∑ i, ∑ j, (A.matrix x i * B.matrix j y) • M i j‖ ^ 2) ≤
      ∑ x, ∑ y, ‖M x y‖ ^ 2 := by sorry

theorem sandwich_bound {I : Type*} [Fintype I] (A B : Numerical g r)
    (M : Alphabet g r → Alphabet g r → I → H) :
    (∑ x, ∑ y, ∑ z, ‖sandwich A B M x y z‖ ^ 2) ≤ ∑ x, ∑ y, ∑ z, ‖M x y z‖ ^ 2 := by sorry

end Numerical
end FourierSchur.HaarLoops

end
end

-- Haar Collapse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Applying the permutation deltas and summing the numerical indices -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder Finset
open scoped Matrix.Norms.L2Operator Classical

variable {b c n g r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem collapse_sum (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (π : Perm b) (ν : Perm c) (C : E) (a : ℂ) :
    let p := Equiv.sumCongr π ν
    raw τ K A B (dataTerm π C) (auxTerm ν a) =
      (constrained A (p*τ) (ties K p) * network B (p*τ) * a) • C := by sorry

theorem positions [NeZero r] (B : Ports b c → Mat r) (hb : ∀ i, IsContraction (B i))
    (τ : Equiv.Perm (Ports b c)) (ht : Nat.card (OrbitOf τ) ≤ 1)
    (π : Perm b) (ν : Perm c) :
    ‖network B (Equiv.sumCongr π ν * τ)‖ ≤
      (r:ℝ)^(distance π) * (r:ℝ)^(distance ν) * r := by sorry

theorem term_bound [NeZero r] [NeZero g]
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (ha : ∀ i, IsContraction (A i)) (hb : ∀ i, IsContraction (B i))
    {τ : Equiv.Perm (Ports b c)} {K : Pins b c} {x y L} (ht : Nat.card (OrbitOf τ) ≤ 1)
    (h : Diagram τ K x y n L) (hall : ∀ i, i ∈ L) (π : Perm b) (ν : Perm c)
    {C : E} {a : ℂ} {D : ℝ} (hc : ‖C‖ * (r:ℝ)^(distance π) ≤ D)
    (hd : ‖a‖ * (r:ℝ)^(distance ν) ≤ 1) :
    ‖raw τ K A B (dataTerm π C) (auxTerm ν a)‖ ≤ (g:ℝ)^(n+1) * r * D := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Action Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Matrix action on the columns of an evaluated open product

A column carries one copy of the alphabet sum on which the matrix flow
acts. The outer Hilbert sum retains both the design seed and the column.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops FockUnitary Finset

abbrev Space (g r n : ℕ) (W : Type) [NormedAddCommGroup W] :=
  Multi (Fin n × Alphabet g r) (Multi (Alphabet g r) W)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {g r : ℕ}

abbrev Mat (g r : ℕ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :=
  Matrix (Alphabet g r) (Alphabet g r) (Module.End ℂ W)

def onColumns (n : ℕ) (A : Mat g r W) : Module.End ℂ (Space g r n W) where
  toFun x := WithLp.toLp 2 fun h => matrix (fun i j => A i j) (x h)
  map_add' x y := by
    apply PiLp.ext
    intro h
    exact map_add (matrix (fun i j => A i j)) (x h) (y h)
  map_smul' z x := by
    apply PiLp.ext
    intro h
    exact map_smul (matrix (fun i j => A i j)) z (x h)

theorem columns_apply (n : ℕ) (A : Mat g r W) (x : Space g r n W)
    (h : Fin n × Alphabet g r) (i : Alphabet g r) :
    onColumns n A x h i = ∑ j, A i j (x h j) := by sorry

theorem columns_add (n : ℕ) (A B : Mat g r W) :
    onColumns n (A+B) = onColumns n A + onColumns n B := by sorry

theorem columns_smul (n : ℕ) (z : ℂ) (A : Mat g r W) :
    onColumns n (z • A) = z • onColumns n A := by sorry

def linear (n : ℕ) : Mat g r W →ₗ[ℂ] Module.End ℂ (Space g r n W) where
  toFun := onColumns n
  map_add' := columns_add n
  map_smul' := columns_smul n

theorem columns_one (n : ℕ) :
    onColumns n (1 : Mat g r W) = 1 := by sorry

theorem columns_mul (n : ℕ) (A B : Mat g r W) :
    onColumns n (A * B) = onColumns n A * onColumns n B := by sorry

def act (n : ℕ) : Mat g r W →ₐ[ℂ] Module.End ℂ (Space g r n W) :=
  AlgHom.ofLinearMap (linear n) (columns_one n) (columns_mul n)

theorem act_apply (n : ℕ) (A : Mat g r W) (x : Space g r n W) (h : Fin n × Alphabet g r) :
    act n A x h = matrix (fun i j => A i j) (x h) := by sorry

theorem act_entry (n : ℕ) (A : Mat g r W) (x : Space g r n W)
    (h : Fin n × Alphabet g r) (i : Alphabet g r) :
    act n A x h i = ∑ j, A i j (x h j) := by sorry

omit [InnerProductSpace ℂ W] in
theorem norm_sq {n : ℕ} (x : Space g r n W) :
    ‖x‖^2 = ∑ h : Fin n × Alphabet g r, ∑ i, ‖x h i‖^2 := by sorry

def num (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (N : Numerical g r) : Mat g r W :=
  Matrix.of fun i j => N.matrix i j • 1

theorem act_num (n : ℕ) (N : Numerical g r) (x : Space g r n W)
    (h : Fin n × Alphabet g r) (i : Alphabet g r) :
    act n (num W N) x h i = N.run (fun j => x h j) i := by sorry

theorem num_bound (n : ℕ) (N : Numerical g r) (x : Space g r n W) :
    ‖act n (num W N) x‖ ≤ ‖x‖ := by sorry

end FourierSchur.HaarAction

end
end

-- Word Casimir
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
The collective units in (2.8) are the differential of the letter action on
words. Compressing a collective unit to a fixed standard tableau gives the
corresponding infinitesimal matrix of the Schur representation. In particular
the partial trace of the square in (F.3) is diagonal in the actual Schur basis.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open Matrix Finset
namespace FourierSchur.WordCasimir
open Tableaux SlotBlocks HighestWeight Casimir Collective

variable {k d : ℕ} {s : Shape k}

abbrev V (k d : ℕ) := WordSpace (Fin k) (Fin d)
abbrev vec (k d : ℕ) : V k d ≃ₗ[ℂ] words k d := Finsupp.linearEquivFunOnFinite ℂ ℂ _
abbrev E (k : ℕ) (i j : Fin d) : Module.End ℂ (V k d) := Collective.units univ i j

theorem site_entry (i j : Fin d) (x y : Word k d) (a : Fin k) :
    (∏ b ∈ univ.erase a, (1 : Mat d) (y b) (x b)) * Matrix.single i j (1 : ℂ) (y a) (x a) =
      vec k d (site a i j (ket x)) y := by sorry

theorem ket_derivative (i j : Fin d) (x : Word k d) :
    HasDerivAt (fun t => tensor k (curve (Matrix.single i j 1) t) (vec k d (ket x)))
      (vec k d (E k i j (ket x))) 0 := by sorry

theorem derivative (i j : Fin d) (v : V k d) :
    HasDerivAt (fun t => tensor k (curve (Matrix.single i j 1) t) (vec k d v))
      (vec k d (E k i j v)) 0 := by sorry

def component (d : ℕ) (P : SYT s) : words k d →ₗ[ℂ] Space s d where
  toFun v G := S k d v ⟨s,G,P⟩
  map_add' x y := by funext G; simp
  map_smul' c v := by funext G; simp

theorem components (P : SYT s) (U : Mat d) (v : words k d) :
    component d P (tensor k U v) = monoidRep s d U (component d P v) := by sorry

theorem intertwine (P : SYT s) (i j : Fin d) (v : V k d) :
    component d P (vec k d (E k i j v)) =
      Casimir.unit s i j (component d P (vec k d v)) := by sorry

theorem trace_square (P : SYT s) (hd : height s ≤ d) (v : V k d) :
    component d P (vec k d ((∑ i : Fin d, ∑ j, E k i j * E k j i) v)) =
      Branching.casimirScalar (shapeIntegral s d) • component d P (vec k d v) := by sorry

theorem row_width (s : Shape k) (i : Fin d) : shapeWeight s d i ≤ width s := by sorry

def scalar (s : Shape k) (d : ℕ) : ℝ :=
  ∑ i : Fin d, (shapeWeight s d i : ℝ) *
    (shapeWeight s d i + (d : ℝ) + 1 - 2 * (i.val + 1 : ℝ))

theorem scalar_eq (s : Shape k) (d : ℕ) :
    Branching.casimirScalar (shapeIntegral s d) = (scalar s d : ℂ) := by sorry

theorem scalar_bound (s : Shape k) (hd : height s ≤ d) {w : ℕ} (hw : width s ≤ w) :
    scalar s d ≤ ((d : ℝ) + w) * k := by sorry

def trSq (k d : ℕ) : Module.End ℂ (V k d) := ∑ i : Fin d, ∑ j, E k i j * E k j i

theorem action (v : V k d) (l : SchurLabel k d) :
    Canonical.transform (vec k d (trSq k d v)) l =
      (scalar l.1 d : ℂ) * Canonical.transform (vec k d v) l := by sorry

/-- Third inequality in (F.3) as a quadratic-form bound on the width subspace. -/
theorem trace_bound (v : V k d) (w : ℕ)
    (hw : ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (vec k d v) l = 0) :
    (Coset.ip (vec k d v) (vec k d (trSq k d v))).re ≤
      ((d : ℝ) + w) * k * (Coset.ip (vec k d v) (vec k d v)).re := by sorry

end FourierSchur.WordCasimir

end
end

-- Site Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.6, growth of width under a one-site operator

A state has width at most w iff, in every common orthonormal letter basis,
each word in its support contains each letter at most w times. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SiteWidth
open Tableaux SlotBlocks HighestWeight Collective WordCasimir
open scoped Classical Matrix

variable {k d w : ℕ} {s : Shape k}

def Width (w : ℕ) (v : V k d) : Prop :=
  ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (vec k d v) l = 0

def count (y : Word k d) (i : Fin d) := (Finset.univ.filter fun b => y b = i).card

theorem count_basis (G : SSYT s d) (P : SYT s) (y : Word k d)
    (hy : Canonical.basis ⟨s,G,P⟩ y ≠ 0) (i : Fin d) :
    count y i = weight G i := by sorry

theorem weight_le_width (G : SSYT s d) (i : Fin d) : weight G i ≤ width s := by sorry

theorem heavy_zero (x : words k d) (hx : ∀ l : SchurLabel k d,
    w < width l.1 → Canonical.transform x l = 0) (y : Word k d) (i : Fin d)
    (hi : w < count y i) : x y = 0 := by sorry

theorem heavy_row (s : Shape k) (hd : height s ≤ d) (hw : w < width s) :
    ∃ i : Fin d, w < shapeWeight s d i := by sorry

theorem highest_zero (x : words k d) (hd : height s ≤ d) (hw : w < width s)
    (hx : ∀ y : Word k d, ∀ i, w < count y i → x y = 0) (P : SYT s) :
    S k d x ⟨s,highest s hd,P⟩ = 0 := by sorry

theorem width_iff (w : ℕ) (v : V k d) :
    Width w v ↔ ∀ (U : unitary (Mat d)) (y : Word k d) (i : Fin d),
      w < count y i → tensor k U.val (vec k d v) y = 0 := by sorry

def probe (r : Fin k → Fin d → ℂ) (v : V k d) : ℂ :=
  ∑ y : Word k d, (∏ a, r a (y a)) * vec k d v y

theorem probe_ket (r : Fin k → Fin d → ℂ) (x : Word k d) :
    probe r (ket x) = ∏ a, r a (x a) := by sorry

theorem probe_site (r : Fin k → Fin d → ℂ) (v : V k d) (a : Fin k) (i j : Fin d) :
    probe r (site a i j v) =
      r a i * probe (Function.update r a (Pi.single j 1)) v := by sorry

theorem probe_expand (v : V k d) (r : Fin k → Fin d → ℂ)
    (U : Mat d) (c : Fin k → Fin d → ℂ)
    (hc : ∀ a j, ∑ i, c a i * U i j = r a j) :
    probe r v = ∑ y : Word k d, (∏ a, c a (y a)) * tensor k U (vec k d v) y := by sorry

theorem probe_zero {v : V k d} (hv : Width w v) (U : unitary (Mat d))
    (r : Fin k → Fin d → ℂ) (A : Finset (Fin k)) (i : Fin d)
    (ha : w < A.card) (hr : ∀ a ∈ A, r a = U.val i) : probe r v = 0 := by sorry

theorem site_width {v : V k d} (hv : Width w v) (a : Fin k) (i j : Fin d) :
    Width (w+1) (site a i j v) := by sorry

theorem masked_width {v : V k d} (hv : Width w v) (p : Fin k → ℂ) (i j : Fin d) :
    Width (w+1) ((∑ a, p a • site a i j) v) := by sorry

section Restriction

abbrev Outside (s : Finset (Fin k)) (d : ℕ) := ↥(sᶜ : Finset (Fin k)) → Fin d

def wordEquiv (s : Finset (Fin k)) : Word k d ≃ Outside s d × Word s.card d where
  toFun y := (fun a => y a.val,fun i => y (s.orderIsoOfFin rfl i).val)
  invFun z a := if h : a ∈ s then z.2 ((s.orderIsoOfFin rfl).symm ⟨a,h⟩)
    else z.1 ⟨a,Finset.mem_compl.mpr h⟩
  left_inv y := by
    funext a
    dsimp only
    split
    · rw [OrderIso.apply_symm_apply]
    · rfl
  right_inv z := by
    apply Prod.ext
    · funext a
      exact dif_neg (Finset.mem_compl.mp a.property)
    · funext i
      dsimp only
      rw [dif_pos (s.orderIsoOfFin rfl i).property]
      exact congrArg z.2 ((s.orderIsoOfFin rfl).symm_apply_apply i)

def subword (s : Finset (Fin k)) (v : V k d) (x : Outside s d) : V s.card d :=
  (vec s.card d).symm (fun z => vec k d v ((wordEquiv s).symm (x,z)))

theorem subword_apply (s : Finset (Fin k)) (v : V k d) (x : Outside s d)
    (z : Word s.card d) :
    vec s.card d (subword s v x) z = vec k d v ((wordEquiv s).symm (x,z)) := by sorry

def restricted (s : Finset (Fin k)) (x : Outside s d) (r : Fin s.card → Fin d → ℂ)
    (a : Fin k) : Fin d → ℂ :=
  if h : a ∈ s then r ((s.orderIsoOfFin rfl).symm ⟨a,h⟩)
  else Pi.single (x ⟨a,Finset.mem_compl.mpr h⟩) 1

theorem restricted_at (s : Finset (Fin k)) (x : Outside s d)
    (r : Fin s.card → Fin d → ℂ) (i : Fin s.card) :
    restricted s x r (s.orderIsoOfFin rfl i).val = r i := by sorry

theorem restricted_prod (s : Finset (Fin k)) (x : Outside s d)
    (r : Fin s.card → Fin d → ℂ) (y : Word k d) :
    (∏ a, restricted s x r a (y a)) =
      if (wordEquiv s y).1 = x then ∏ i, r i ((wordEquiv s y).2 i) else 0 := by sorry

theorem probe_subword (s : Finset (Fin k)) (v : V k d) (x : Outside s d)
    (r : Fin s.card → Fin d → ℂ) :
    probe (restricted s x r) v = probe r (subword s v x) := by sorry

theorem subword_width {v : V k d} (hv : Width w v) (s : Finset (Fin k)) (x : Outside s d) :
    Width w (subword s v x) := by sorry

end Restriction
end FourierSchur.SiteWidth

end
end
