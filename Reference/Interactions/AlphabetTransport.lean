import Reference.RepresentationTheory.YoungClassification
import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.Interactions.PhaseLogarithm
import Reference.Discretization.GridGroverInput
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.Hecke.InitialState
import Reference.Interactions.TwoGroupLaplacian
import Reference.Hecke.SuccessiveMeasurements
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Reference.Fourier.RestrictedTransform
import Mathlib.Data.List.Induction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Reference.Uniformity.GeneratedCircuits
import Reference.HarmonicAnalysis.FockExpansion
import Reference.ExteriorPowers.MomentEstimates
import Reference.Synthesis.EffectiveLibrary
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Calculus

-- Transport Alphabet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma F.6 for a level of disjoint alphabet bisections. Each rectangle
has up to four oriented parts, with arbitrary complementary workspace. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportAlphabet
open Collective WordCasimir TransportBracket TransportNorm TransportWords TransportBlocks
open TransportEstimate TransportRectangles BlockWidth

variable {A J : Type} [Fintype A] {k d w : ℕ} {T : A → Finset (Fin k)} {b : A → Bool}

theorem mask_preserves (hT : Separate T) (p : A → ℂ) (i j : Fin d)
    {v : V k d} (hv : v ∈ familySpace T d w) :
    mask (parts T b) Finset.univ p i j v ∈ familySpace T d w := by sorry

theorem invariant (hT : Separate T) {δ : ℂ} {x : Op (V k d)}
    (hx : Generator (parts T b) δ x) {v : V k d} (hv : v ∈ familySpace T d w) :
    x v ∈ familySpace T d w := by sorry

open scoped Classical in
def restrictTo (T : A → Finset (Fin k)) (P : Finset A) (a : A) :=
  if a ∈ P then T a else ∅

theorem separate_restrict (hT : Separate T) (P : Finset A) : Separate (restrictTo T P) := by sorry

theorem bound_empty (v : V k d) (w : ℕ) : Bound ∅ w v := by sorry

theorem family_restrict {P : Finset A} {v : V k d} (hv : v ∈ familySpace T d w) :
    v ∈ familySpace (restrictTo T P) d w := by sorry

theorem restrict_generator {P : Finset A} {X : Set (Fin d)} {δ : ℂ} {x : Op (V k d)}
    (h : Piece (parts T b) δ P X x) :
    Generator (parts (restrictTo T P) b) δ x := by sorry

theorem one_rectangle {P : Finset A} {X : Set (Fin d)} (hT : Separate T)
    (hP : P.card ≤ 4) {D : ℝ} {L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : Piece (parts T b) (D : ℂ)⁻¹ P X x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Piece (parts T b) (D : ℂ)⁻¹ P X y)
    (hn : l.length ≤ L) {v : V k d} (hv : v ∈ familySpace T d w) :
    word k d (nested x l v) ≤ bound d D L l.length * word k d v := by sorry

variable [Fintype J]

theorem level_invariant {P : J → Finset A} {X : J → Set (Fin d)} (hT : Separate T)
    {δ : ℂ} {x : Op (V k d)} (hx : TransportRectangles.Group (parts T b) δ P X x)
    {v : V k d} (hv : v ∈ familySpace T d w) : x v ∈ familySpace T d w := by sorry

theorem level {P : J → Finset A} {X : J → Set (Fin d)} (hT : Separate T)
    (hp : partitioned P X) (hP : ∀ j, (P j).card ≤ 4) {D : ℝ} {L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X x)
    (l : List (Op (V k d)))
    (hl : ∀ y ∈ l, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X y)
    (hn : l.length ≤ L) {v : V k d} (hv : v ∈ familySpace T d w) :
    word k d (nested x l v) ≤ Fintype.card J * (bound d D L l.length * word k d v) := by sorry

end FourierSchur.TransportAlphabet

end
end

-- Grid Quartic Dyson
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The constant quartic Dyson solution of Theorem G.1 -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords DuhamelJet PowerSeries Finset
variable {ι : Type}

def quarticFlow (Y : Poly ι) (t : ℝ) : Series ι := PowerSeries.mk fun n =>
  if n % 4 = 0 then (factor t (n/4) : ℂ) • Y^(n/4) else 0

theorem quarticFlow_initial (Y : Poly ι) : quarticFlow Y 0 = 1 := by sorry

theorem quarticFlow_term (Y : Poly ι) (n : ℕ) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (T : Poly ι →ₗ[ℂ] V) (t : ℝ) :
    HasDerivAt (fun x => T (coeff n (quarticFlow Y x)))
      (T (coeff n (C Y * X^4 * quarticFlow Y t))) t := by sorry

theorem cut_homogeneous (L : ℕ) (u : Series ι) :
    cut L u = ∑ n ∈ range (L+1), monoJet L n (coeff n u) := by sorry

theorem quarticFlow_deriv (Y : Poly ι) {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) (t : ℝ) :
    let _ := jetNormedRing ι L hρ
    let _ := jetNormedAlgebra ι L hρ
    HasDerivAt (fun x => cut L (quarticFlow Y x))
      (cut L (C Y * X^4) * cut L (quarticFlow Y t)) t := by sorry

theorem quartic_dyson (l : List (ℝ × Pulse.Tree ι)) {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) :
    ∃ U, Dyson L hρ (quarticGenerator l) U ∧ U 1 = DuhamelQuartic.ideal (GridSeed.quarticY l) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Radius
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Restriction of the formal ODE to a smaller word radius

Lemma G.4 decreases the auxiliary radius after measuring endpoint
accuracy. The coefficientwise norm comparison preserves differentiability
of the very same formal path.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords DuhamelTangent DuhamelRates DuhamelPower Pulse PowerSeries Set Filter

variable {ι : Type} {L : ℕ} {Y U : ℝ → Series ι} {ρ r : ℝ}

theorem mass_mono (hr : 0 ≤ r) (h : r ≤ ρ) (v : Jet ι L) :
    jetMass r v ≤ jetMass ρ v := by sorry

theorem Dyson.restrict {hρ : 0 < ρ} (h : Dyson L hρ Y U) (hr : 0 < r) (hle : r ≤ ρ) :
    Dyson L hr Y U := by sorry

def linearWord (l : List ι) (c : ι → ℝ → ℝ → ℝ) (ν t : ℝ) : Word ι :=
  l.map fun i => (i,c i t (ν*t))

theorem linear_eq (l : List ι) (c : ι → ℝ → ℝ → ℝ) (ν t : ℝ) :
    linear generator (linearWord l c ν t) = linearGenerator l c ν t := by sorry

theorem Dyson.formal {hρ : 0 < ρ} {l : List ι} {c : ι → ℝ → ℝ → ℝ} {ν : ℝ}
    (h : Dyson L hρ (linearGenerator l c ν) U) :
    FormalSolution hρ (linearWord l c ν) (fun x => cut L (U x)) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Interval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Linear branch with coefficients given only on the closed interval -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol

open Pulse FreeWords Set
variable {ι : Type} {L p D H : ℕ} {ν P : ℝ}

theorem linear_on_interval (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hD : 2*(2*p+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*p+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1)) :
    Result L 1 (2*p+25) D H ν (linearGenerator l c ν) (linearSeed (GridCutoff.g L) c l) := by sorry

theorem SameSeed.word {S T : Seed ι} (h : SameSeed S T) (hν : 0 ≤ ν)
    {z : ℝ} (hz : 0 ≤ z) (L k : ℕ) :
    pulseWord S L k ν z = pulseWord T L k ν z := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem G.1. Number and total absolute duration of the implemented pulses -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridCost
open Pulse GridSeed FreeWords
variable {ι : Type*} {L p : ℕ} {ν P : ℝ}

theorem seed_price (hL : 4 ≤ L) {n : ℕ} (hl : (n:ℝ) ≤ (L:ℝ)^p)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p) :
    128*n*P ≤ (L:ℝ)^(2*p+5) := by sorry

theorem linear (H : ℕ) (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, GridSymbol.phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv j (f i m) t‖ ≤ P^(j+1)) :
    let w := (pulseWord (linearSeed (GridCutoff.g L) c l) L 1 ν ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H + 2*p + 18) ∧ charge id w ≤ (L:ℝ)^(5*H + 2*p + 18) ∧
    ∀ t ∈ Set.Ico (0:ℝ) 1, charge id (l.map fun i => (i,c i t (ν*t))) ≤
      (L:ℝ)^(5*H + 2*p + 18) := by sorry

theorem quartic (H : ℕ) (hL : 4 ≤ L)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P) :
    let w := (pulseWord (bracketSeed (GridCutoff.g L) l) L 4 0 ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H + 2*p + 18) ∧ charge id w ≤ (L:ℝ)^(5*H + 2*p + 18) := by sorry

end FourierSchur.GridCost

end
end

-- Twist Tree Comb Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. The defining comb and the reversed dual comb -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open PrefixCoordinates HilbertConnection MixedConnection

inductive Sibling {S : Type*} (a b : S) : Site S → Prop where
  | here : Sibling a b (.node (.leaf a) (.leaf b))
  | left {l r} (h : Sibling a b l) : Sibling a b (.node l r)
  | right {l r} (h : Sibling a b r) : Sibling a b (.node l r)

variable {S α : Type*}

def attach (b : Bool) (t : Site S) (x : S) : Site S :=
  if b then .node (.leaf x) t else .node t (.leaf x)

def arm (b : Bool) (xs : List S) (t : Site S) := xs.foldl (attach b) t
def half (b : Bool) (xs : List S) : Site S := arm b xs .empty

theorem arm_append (b : Bool) (xs ys : List S) (t : Site S) :
    arm b (xs ++ ys) t = arm b ys (arm b xs t) := by sorry

theorem half_append (b : Bool) (xs ys : List S) :
    half b (xs ++ ys) = arm b ys (half b xs) := by sorry

theorem arm_leaves (b : Bool) (xs : List S) (t : Site S) :
    (arm b xs t).leaves = if b then xs.reverse ++ t.leaves else t.leaves ++ xs := by sorry

theorem half_leaves (b : Bool) (xs : List S) :
    (half b xs).leaves = if b then xs.reverse else xs := by sorry

theorem half_valid (b : Bool) {xs : List S} (hx : xs.Nodup) : (half b xs).Valid := by sorry

theorem Sibling.arm {x y : S} {t : Site S} (hs : Sibling x y t) (b : Bool) (xs : List S) :
    Sibling x y (TwistTree.arm b xs t) := by sorry

variable [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

theorem Move.arm {d : S → Bool} {I : Finset α} {h : ℝ} {X : Op (Space S α)}
    {s t : Site S} (hm : Move d I h s t X) (b : Bool) (xs : List S) :
    Move d I h (TwistTree.arm b xs s) (TwistTree.arm b xs t) X := by sorry

def word (k : ℕ) (b : Bool) : List (Sites k) := (List.finRange k).map (Prod.mk b)

def comb (k : ℕ) : Site (Sites k) :=
  .node (half false (word k false)) (half true (word k true))

theorem comb_leaves (k : ℕ) : (comb k).leaves =
    ((List.finRange k).map (Prod.mk false)) ++ ((List.finRange k).reverse.map (Prod.mk true)) := by sorry

theorem word_nodup (k : ℕ) (b : Bool) : (word k b).Nodup := by sorry

theorem comb_valid (k : ℕ) : (comb k).Valid := by sorry

theorem comb_support (k : ℕ) : (comb k).support = Finset.univ := by sorry

end FourierSchur.TwistTree

end
end

-- Query Capacity Mask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Masks in the two kinds of reassociation pulses

These are the actual masks of DyadicPrefix.regroup. The disjointness
arguments tolerate arbitrary signs, blank positions and empty blocks.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset DyadicPrefix

variable {S α J : Type} [Fintype S] [DecidableEq S] {n : ℕ}

def mask (I : Finset α) (p q : J → S → ℂ) (j : J) : Rect S α :=
  ⟨univ.filter (fun i => p j i ≠ 0),univ.filter (fun i => q j i ≠ 0),I⟩

theorem mask_pulse (I : Finset α) (p q : J → S → ℂ)
    (hp : ∀ i j s, p i s ≠ 0 → p j s ≠ 0 → i = j)
    (hq : ∀ i j s, q i s ≠ 0 → q j s ≠ 0 → i = j)
    (hd : ∀ i j s, p i s * q j s = 0) : Pulse (mask I p q) := by sorry

theorem siblings (I : Finset α) (f : S → Fin (2^n)) (x y : S → ℂ)
    (hd : ∀ i, x i * y i = 0) :
    Pulse (mask I (oneBlock f x) (oneBlock f y)) := by sorry

theorem dyadic (I : Finset α) (f : S → Fin (2^n)) (u x : S → ℂ) (l : Fin n) :
    Pulse (mask I (leftHalf f u l) (rightHalf f x l)) := by sorry

end FourierSchur.QueryCapacity

end
end

-- Query Segments Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exponential truncation budgets from the site and letter dimensions -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsTail
open QueryCapacity TwoGroupsBounds MixedConnection Connection Finset

variable {S α ι : Type*} [Fintype S] [Fintype α] [Fintype ι]
  [DecidableEq S] [DecidableEq α]

omit [DecidableEq α] in
theorem pulse_card (z : ι → Rect S α) (hp : Pulse z)
    (hl : ∀ i, (z i).sites.Nonempty ∧ (z i).I.Nonempty) :
    Fintype.card ι ≤ Fintype.card α * Fintype.card S := by sorry

def volume (S α : Type*) [Fintype S] [Fintype α] :=
  (Fintype.card α:ℝ) * Fintype.card S

theorem nonnegative (S α : Type*) [Fintype S] [Fintype α] : 0 ≤ volume S α := by sorry

theorem pole_bound (o : S → Bool) (A B : ι → Finset S) (I : Finset α) {h : ℝ}
    (hh : |h| ≤ 1) (hn : (Fintype.card ι:ℝ) ≤ volume S α) :
    ‖∑ i, TwistSites.pole o (A i) (B i) I h‖ ≤ volume S α ^ 3 := by sorry

theorem split_bound {R : Type*} [CStarAlgebra R] {B P Q : R} {p : ℝ}
    (hp : 1 ≤ p) (hb : ∀ t, ‖Infinity.field B P Q t‖ ≤ p^3) :
    twistCost B P Q ≤ 14*p^6 := by sorry

omit [DecidableEq S] [DecidableEq α] in
theorem budget {C : ℝ} {L : ℕ} (hC : 0 ≤ C) (hL : 4 ≤ L)
    (hs : (Fintype.card S:ℝ) ≤ Real.exp (C*L))
    (ha : (Fintype.card α:ℝ) ≤ Real.exp (C*L)) :
    volume S α ≤ Real.exp (2*C*L) ∧ 1 ≤ Real.exp (2*C*L) ∧
      14 * (Real.exp (2*C*L))^6 ≤ Real.exp ((1 + 12*C)*L) := by sorry

end FourierSchur.QuerySegmentsTail

end
end

-- Transport Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Counting non-empty disjoint rectangles and converting the explicit
norm bound to the exponential/polynomial form of (G.2). -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportCount
open TransportEstimate TransportRectangles TransportBlocks
variable {A Z : Type} [Fintype Z] {k d L : ℕ}

theorem count {T : A → Finset (Fin k)} {P : Z → Finset A} {X : Z → Set (Fin d)}
    (hT : Separate T) (hp : partitioned P X)
    (hne : ∀ z, ∃ a ∈ P z, (T a).Nonempty ∧ (X z).Nonempty) :
    Fintype.card Z ≤ k*d := by sorry

theorem coefficient {D C : ℝ} (hL : 4 ≤ L) (hD : 1 ≤ D) (hC : D ≤ Real.exp (C*L))
    {a : ℝ} (ha : a ≤ 2*D^5) :
    a ≤ Real.exp ((5*C+1)*L) := by sorry

theorem reassociation {D C : ℝ} (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L)) (n : ℕ) :
    bound d D L n ≤ Real.exp ((5*C+1)*L) * (L : ℝ)^(9*(n+1)) := by sorry

theorem alphabet {D C : ℝ} (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L)) (hk : (k : ℝ) ≤ 2*D^2)
    {z : ℕ} (hz : z ≤ k*d) (n : ℕ) :
    z * bound d D L n ≤ Real.exp ((5*C+1)*L) * (L : ℝ)^(9*(n+1)) := by sorry

end FourierSchur.TransportCount

end
end

-- Transport Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reference space can have any orthonormal index set. A joint
state is a square-summable family of word vectors. The same nested
bracket acts on every component. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportReference

open TransportWords TransportNorm TransportBracket WordCasimir TransportEstimate

variable {k d : ℕ} {J : Type}

def sqSum (u : J → V k d) : Prop := Summable (fun i => word k d (u i) ^ 2)

def length (u : J → V k d) : ℝ := Real.sqrt (∑' i, word k d (u i) ^ 2)

def lift (J : Type) (x : Op (V k d)) : Op (J → V k d) where
  toFun v i := x (v i)
  map_add' v w := by funext i; simp
  map_smul' a v := by funext i; simp

theorem lift_bracket (x y : Op (V k d)) :
    Collective.bracket (lift J x) (lift J y) = lift J (Collective.bracket x y) := by sorry

theorem lift_nested (J : Type) (x : Op (V k d)) (l : List (Op (V k d))) :
    nested (lift J x) (l.map (lift J)) = lift J (nested x l) := by sorry

theorem amplify {u v : J → V k d} (hu : sqSum u) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, word k d (v i) ≤ B * word k d (u i)) :
    sqSum v ∧ length v ≤ B * length u := by sorry

theorem lift_estimate (x : Op (V k d)) (l : List (Op (V k d))) {u : J → V k d}
    (hu : sqSum u) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, word k d (nested x l (u i)) ≤ B * word k d (u i)) :
    sqSum (nested (lift J x) (l.map (lift J)) u) ∧
    length (nested (lift J x) (l.map (lift J)) u) ≤ B * length u := by sorry

theorem two_words_reference {b : Fin k → Bool} {D : ℝ} {w L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : Generator (letters b) (D : ℂ)⁻¹ x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Generator (letters b) (D : ℂ)⁻¹ y)
    (hn : l.length ≤ L) {u : J → V k d} (hu : sqSum u) {s : Finset (Fin k)}
    (hs : ∀ i, BlockWidth.Bound s w (u i)) (ht : ∀ i, BlockWidth.Bound sᶜ w (u i)) :
    sqSum (nested (lift J x) (l.map (lift J)) u) ∧
    length (nested (lift J x) (l.map (lift J)) u) ≤
      bound d D L l.length * length u := by sorry

open TransportRectangles TransportBlocks

theorem alphabet_reference {A Z : Type} [Fintype A] [Fintype Z] {T : A → Finset (Fin k)}
    {b : A → Bool} {P : Z → Finset A} {X : Z → Set (Fin d)} {w : ℕ} (hT : Separate T)
    (hp : partitioned P X) (hP : ∀ j, (P j).card ≤ 4) {D : ℝ} {L : ℕ} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    {x : Op (V k d)} (hx : TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X x)
    (l : List (Op (V k d)))
    (hl : ∀ y ∈ l, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X y)
    (hn : l.length ≤ L) {u : J → V k d} (hu : sqSum u)
    (hs : ∀ i, u i ∈ familySpace T d w) :
    sqSum (nested (lift J x) (l.map (lift J)) u) ∧
    length (nested (lift J x) (l.map (lift J)) u) ≤
      (Fintype.card Z * bound d D L l.length) * length u := by sorry

end FourierSchur.TransportReference

end
end

-- Grid Short Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem G.1, the time-dependent linear case

The declared pulse word is in execution order. The interval hypothesis
is exactly a bound on the sum of coordinate derivative norms over the
three modes. The theorem simultaneously proves the pulse count, total
unscaled duration, and strong vector error.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse Duhamel DuhamelTangent DuhamelPower DuhamelComparison Set

variable {ι : Type} {L p D H : ℕ} {ν P : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {X : ι → End E}

theorem linear_cost (H : ℕ) (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1)) :
    let w := (pulseWord (linearSeed (GridCutoff.g L) c l) L 1 ν ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H+2*p+18) ∧ charge id w ≤ (L:ℝ)^(5*H+2*p+18) ∧
    ∀ t ∈ Ico (0:ℝ) 1, charge id (linearWord l c ν t) ≤ (L:ℝ)^(5*H+2*p+18) := by sorry

/-- The same fixed schedule exponent works uniformly for all nonnegative
frequencies. The list l gives the generator ordering of the pulse seed. -/
theorem short_linear [Fintype ι] (F : Flow X) (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hD : 2*(2*p+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*p+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, ∑ i, ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1))
    (m : ℕ) (A Z s : ℝ)
    (ha : |s| ≤ ((L:ℝ)^(DuhamelAllL.exponent (5*H+2*p+18) m D A Z))⁻¹)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear X (linearWord l c ν t) (y t)) t)
    (hv : ‖y 0‖ = 1) (h : Uniform X L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    let w := (pulseWord (linearSeed (GridCutoff.g L) c l) L 1 ν ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H+2*p+18) ∧ charge id w ≤ (L:ℝ)^(5*H+2*p+18) ∧
      ‖evolve F w s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Short Quartic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem G.1, constant sums of four-generator commutators -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse Duhamel DuhamelTangent DuhamelPower DuhamelRemainder
universe v
variable {ι : Type} {L p D H : ℕ} {P : ℝ} {E : Type v} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {X : ι → End E}

/-- Four-leaf trees may have either bracketing and may use repeated
letters. The continuation condition is imposed only on the ideal
orbit and on the inverse pulse continuations used by the remainder. -/
theorem short_quartic (F : Flow X) (hL : 4 ≤ L)
    (hD : 2*(4*p+31)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(4*p+31)+41 ≤ H)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, GridSeed.leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P)
    (m : ℕ) (A Z s : ℝ)
    (ha : |s| ≤ ((L:ℝ)^(DuhamelAllL.exponent (5*H+2*p+18) m D A Z))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (quarticEval l X (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^(5*H+2*p+18)) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    let w := (pulseWord (bracketSeed (GridCutoff.g L) l) L 4 0 ((L:ℝ)^H)⁻¹).reverse
    w.length ≤ L^(5*H+2*p+18) ∧ charge id w ≤ (L:ℝ)^(5*H+2*p+18) ∧
      ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.GridSymbol

end
end

-- Twist Tree Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Simultaneous site rotations

An earlier rotation acts on a subset of the prefix used by the next
rotation. It commutes with that prefix's total matrix units, and with
the units on the two remaining blocks. This applies to the reflected
schedule as well.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites SiteConnection ConnectionCommute Finset
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {A B D E : Finset S}
  {X Y : Op (Space S α)}

theorem Motion.external (hm : Motion d I h E X) (hd : Disjoint E A) (i j : α) :
    Commute X (block d A i j) := by sorry

theorem Motion.pole_commute (hm : Motion d I h E X)
    (ha : E ⊆ A ∨ Disjoint E A) (hb : E ⊆ B ∨ Disjoint E B) :
    Commute X (pole d A B I h) := by sorry

theorem Motion.phi_commute (hm : Motion d I h E X)
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hs : E ⊆ A ∨ E ⊆ D) (hf : reassociate d A B D I h Y) : Commute X Y := by sorry

/-- The rotation is the actual associator of three disjoint site blocks
or its inverse. The path witness will specify their exact locations. -/
def Rotation (d : S → Bool) (I : Finset α) (h : ℝ) (X : Op (Space S α)) : Prop :=
  ∃ A B D : Finset S, Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
    (reassociate d A B D I h X ∨ reassociate d A B D I h (star X))

def Layer (d : S → Bool) (I : Finset α) (h : ℝ) (xs : List (Op (Space S α))) : Prop :=
  (∀ X ∈ xs, Rotation d I h X) ∧ xs.Pairwise Commute

def Schedule (d : S → Bool) (I : Finset α) (h : ℝ) (n : ℕ) (s t : Site S) : Prop :=
  ∃ layers : List (List (Op (Space S α))), layers.length ≤ n ∧
    (∀ l ∈ layers, Layer d I h l) ∧ Move d I h s t layers.flatten.reverse.prod

variable {s u t : Site S} {n m : ℕ}

theorem Schedule.refl (s : Site S) : Schedule d I h n s s := by sorry

theorem Schedule.single {xs : List (Op (Space S α))}
    (hx : Layer d I h xs) (hm : Move d I h s t xs.reverse.prod) :
    Schedule d I h 1 s t := by sorry

theorem Schedule.trans (h₁ : Schedule d I h n s u) (h₂ : Schedule d I h m u t) :
    Schedule d I h (n+m) s t := by sorry

theorem Schedule.left (hs : Schedule d I h n s t) (u : Site S) :
    Schedule d I h n (s.node u) (t.node u) := by sorry

theorem Schedule.right (hs : Schedule d I h n s t) (u : Site S) :
    Schedule d I h n (u.node s) (u.node t) := by sorry

theorem Schedule.valid (hs : Schedule d I h n s t) (hv : s.Valid) : t.Valid := by sorry

theorem Schedule.leaves (hs : Schedule d I h n s t) : s.leaves = t.leaves := by sorry

end FourierSchur.TwistTree

end
end

-- Transport G2
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma F.6 in the precise form of condition (G.2). The exponent in
the polynomial factor is 9 per letter. The leading exponential is
uniform in the bracket length, the input and the reference dimension. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportG2
open TransportWords TransportNorm TransportBlocks TransportBracket TransportRectangles
open WordCasimir TransportReference

variable {k d w L : ℕ} {D C : ℝ} {J : Type}

def G2 (C : ℝ) (L : ℕ) (x : Op (V k d)) (l : List (Op (V k d))) (u : J → V k d) : Prop :=
  sqSum (nested (lift J x) (l.map (lift J)) u) ∧
  length (nested (lift J x) (l.map (lift J)) u) ≤
    Real.exp ((5*C+1)*L) * (L : ℝ)^(9*(l.length+1))

theorem lemma_F_6_rotations {b : Fin k → Bool} (hL : 4 ≤ L)
    (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L))
    {x : Op (V k d)} (hx : Generator (letters b) (D : ℂ)⁻¹ x)
    (l : List (Op (V k d))) (hl : ∀ y ∈ l, Generator (letters b) (D : ℂ)⁻¹ y)
    (hn : l.length ≤ L) {u : J → V k d} (hu : sqSum u) (hu₁ : length u = 1)
    {s : Finset (Fin k)} (hs : ∀ i, BlockWidth.Bound s w (u i))
    (ht : ∀ i, BlockWidth.Bound sᶜ w (u i)) :
    G2 C L x l u := by sorry

theorem lemma_F_6_alphabet {A Z : Type} [Fintype A] [Fintype Z] {T : A → Finset (Fin k)}
    {b : A → Bool} {P : Z → Finset A} {X : Z → Set (Fin d)} (hT : Separate T)
    (hp : partitioned P X) (hP : ∀ z, (P z).card ≤ 4)
    (hne : ∀ z, ∃ a ∈ P z, (T a).Nonempty ∧ (X z).Nonempty)
    (hL : 4 ≤ L) (hD : 1 ≤ D) (hd : (d : ℝ) ≤ D) (hw : (w : ℝ) ≤ D)
    (hC : D ≤ Real.exp (C*L)) (hk : (k : ℝ) ≤ 2*D^2)
    {x : Op (V k d)} (hx : TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X x)
    (l : List (Op (V k d)))
    (hl : ∀ y ∈ l, TransportRectangles.Group (parts T b) (D : ℂ)⁻¹ P X y)
    (hn : l.length ≤ L) {u : J → V k d} (hu : sqSum u) (hu₁ : length u = 1)
    (hs : ∀ i, u i ∈ familySpace T d w) :
    G2 C L x l u ∧ (∀ v : V k d, v ∈ familySpace T d w → x v ∈ familySpace T d w) := by sorry

end FourierSchur.TransportG2

end
end

-- Grid Evolution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Theorem G.1. Explicit choices in the two short-evolution theorems

The polynomial exponent p bounds the input data. The grid and pulse
exponents below depend only on p. The moment exponent m and desired
accuracy A enter exclusively through the final amplitude restriction.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse Duhamel DuhamelTangent DuhamelPower DuhamelComparison
  DuhamelRemainder Set

variable {ι : Type} {L p : ℕ} {ν P : ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {X : ι → End E}

def radiusExponent (p : ℕ) := 8*p+74
def gridExponent (p : ℕ) := 16*p+165
def pulseExponent (p : ℕ) := 5*gridExponent p + 2*p + 18

def indices (q : ℕ) := List.ofFn (id : Fin q → Fin q)

theorem theorem_G_1_linear {q : ℕ} {Y : Fin q → End E} (F : Flow Y) (hL : 4 ≤ L) (hν : 0 ≤ ν)
    (hq : (q:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : Fin q → ℝ → ℝ → ℝ) (f : Fin q → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 →
      ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc (-1) 1))
    (hc : ∀ i, ∀ t ∈ Icc (-1:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ j ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, ∑ i, ‖iteratedDerivWithin j (f i m) (Icc (-1) 1) t‖ ≤ P^(j+1))
    (m : ℕ) (A Z s : ℝ)
    (ha : |s| ≤ ((L:ℝ)^(DuhamelAllL.exponent (pulseExponent p) m (radiusExponent p) A Z))⁻¹)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (linearWord (indices q) c ν t) (y t)) t)
    (hv : ‖y 0‖ = 1) (h : Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    let w := (pulseWord (linearSeed (GridCutoff.g L) c (indices q)) L 1 ν ((L:ℝ)^(gridExponent p))⁻¹).reverse
    w.length ≤ L^(pulseExponent p) ∧ charge id w ≤ (L:ℝ)^(pulseExponent p) ∧
      ‖evolve F w s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by sorry

theorem theorem_G_1_quartic (F : Flow X) (hL : 4 ≤ L)
    (l : List (ℝ × Pulse.Tree ι)) (hl : (l.length:ℝ) ≤ (L:ℝ)^p)
    (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (ht : ∀ r ∈ l, GridSeed.leaves r.2 = 4) (hb : ∀ r ∈ l, |r.1| ≤ P)
    (m : ℕ) (A Z s : ℝ)
    (ha : |s| ≤ ((L:ℝ)^(DuhamelAllL.exponent (pulseExponent p) m (radiusExponent p) A Z))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (quarticEval l X (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^(pulseExponent p)) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    let w := (pulseWord (bracketSeed (GridCutoff.g L) l) L 4 0 ((L:ℝ)^(gridExponent p))⁻¹).reverse
    w.length ≤ L^(pulseExponent p) ∧ charge id w ≤ (L:ℝ)^(pulseExponent p) ∧
      ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.GridSymbol

end
end

-- Twist Tree Balance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Pairing successive chunks of either site comb -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection

variable {S α : Type*}

def height : Site S → ℕ
  | .empty | .leaf _ => 0
  | .node l r => max (height l) (height r) + 1

def joinSide (b : Bool) (p x : Site S) := if b then x.node p else p.node x

def stem (b : Bool) (xs : List (Site S)) (p : Site S) := xs.foldl (joinSide b) p

def pairSites (b : Bool) : List (Site S) → List (Site S)
  | [] => []
  | [x] => [x]
  | x :: y :: xs => joinSide b x y :: pairSites b xs

theorem stem_leaves (b : Bool) (xs : List S) (p : Site S) :
    stem b (xs.map Site.leaf) p = arm b xs p := by sorry

theorem pair_count (b : Bool) (xs : List (Site S)) :
    (pairSites b xs).length = (xs.length + 1) / 2 := by sorry

theorem join_height (b : Bool) (p x : Site S) :
    height (joinSide b p x) = max (height p) (height x) + 1 := by sorry

theorem pair_height (b : Bool) {xs : List (Site S)} {n : ℕ}
    (hh : ∀ x ∈ xs, height x ≤ n) : ∀ x ∈ pairSites b xs, height x ≤ n + 1 := by sorry

variable [DecidableEq S]

theorem stem_valid (b : Bool) (xs : List (Site S)) (p : Site S)
    (hv : (stem b xs p).Valid) : p.Valid := by sorry

theorem join_support (b : Bool) (p x : Site S) :
    p.support ⊆ (joinSide b p x).support := by sorry

variable [Fintype S] [Fintype α] [DecidableEq α]

theorem Move.stem {d : S → Bool} {I : Finset α} {h : ℝ} {X : Op (Space S α)}
    {s t : Site S} (hm : Move d I h s t X) (b : Bool) (xs : List (Site S)) :
    Move d I h (TwistTree.stem b xs s) (TwistTree.stem b xs t) X := by sorry

end FourierSchur.TwistTree
end

/-! # Lemma 6.3. A full round of commuting rotations -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites ConnectionCommute Finset

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem pair_one (b : Bool) (p x y : Site S)
    (hv : (joinSide b (joinSide b p x) y).Valid) :
    ∃ F, Move d I h (joinSide b (joinSide b p x) y) (joinSide b p (joinSide b x y)) F ∧
      Rotation d I h F ∧ ∀ Y, Motion d I h p.support Y → Commute Y F := by sorry

theorem pair_round (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid) :
    ∃ fs : List (Op (Space S α)), fs.length = xs.length / 2 ∧
      Move d I h (stem b xs p) (stem b (pairSites b xs) p) fs.reverse.prod ∧
      Layer d I h fs ∧ ∀ F ∈ fs, ∀ Y, Motion d I h p.support Y → Commute Y F := by sorry

theorem pair_layer (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid) :
    Schedule d I h 1 (stem b xs p) (stem b (pairSites b xs) p) := by sorry

end FourierSchur.TwistTree
end

/-! # Lemma 6.3. Logarithmically many commuting rotation levels

Pairing successive chunks halves the number of chunks up to a ceiling.
An unpaired last chunk advances unchanged. The argument applies to
both orientations, including empty words and lengths off powers of two.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open PrefixCoordinates HilbertConnection MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem balance_stem (b : Bool) (n : ℕ) {xs : List (Site S)} {u : ℕ}
    (hl : xs.length ≤ 2^n) (hx : ∀ x ∈ xs, height x ≤ u)
    (hv : (stem b xs .empty).Valid) :
    ∃ s, Schedule d I h n (stem b xs .empty) s ∧ height s ≤ u+n+1 := by sorry

theorem balance_half (b : Bool) {xs : List S} (hv : (half b xs).Valid)
    (n : ℕ) (hn : xs.length ≤ 2^n) :
    ∃ s, Schedule d I h n (half b xs) s ∧ height s ≤ n+1 := by sorry

theorem balance_comb (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ s, Schedule Prod.fst I h (2 * Nat.clog 2 k) (comb k) s ∧
      height s ≤ Nat.clog 2 k + 2 := by sorry

theorem balanced_action (k : ℕ) (I : Finset α) (h : ℝ) :
    ∃ (s : Site (Sites k)) (layers : List (List (Op (Space (Sites k) α)))),
      s.Valid ∧ s.leaves = (comb k).leaves ∧ height s ≤ Nat.clog 2 k + 2 ∧
      layers.length ≤ 2 * Nat.clog 2 k ∧ (∀ l ∈ layers, Layer Prod.fst I h l) ∧
      ∀ t : Tree I, eval Prod.fst h t s * layers.flatten.reverse.prod =
        eval Prod.fst h t (comb k) := by sorry

end FourierSchur.TwistTree

end
end

-- Query Flow Space
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The Hilbert realization of a physical word sector -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportWords TransportAdjoint TransportNorm
open scoped InnerProductSpace
variable {k d : ℕ}

abbrev Sector (S : Submodule ℂ (V k d)) := ↥(S.map (wordMap k d))

theorem complete (S : Submodule ℂ (V k d)) : CompleteSpace (Sector S) := by sorry

theorem injective (k d : ℕ) : Function.Injective (wordMap k d) := by sorry

def chart (S : Submodule ℂ (V k d)) : S ≃ₗ[ℂ] Sector S :=
  Submodule.equivMapOfInjective (wordMap k d) (injective k d) S

variable {S : Submodule ℂ (V k d)}

def coord (S : Submodule ℂ (V k d)) : Sector S →ₗ[ℂ] V k d :=
  S.subtype.comp (chart S).symm.toLinearMap

theorem coord_mem (v : Sector S) : coord S v ∈ S := by sorry

theorem coord_chart (v : S) : coord S (chart S v) = v.val := by sorry

theorem coord_norm (v : Sector S) : word k d (coord S v) = ‖v‖ := by sorry

theorem coord_inner (v u : Sector S) : form (coord S v) (coord S u) = ⟪v,u⟫_ℂ := by sorry

def Preserves (S : Submodule ℂ (V k d)) (H : Op (V k d)) : Prop :=
  ∀ v, v ∈ S → H v ∈ S

def skewOp (H : Op (V k d)) (h : Preserves S H) : Sector S →L[ℂ] Sector S :=
  LinearMap.toContinuousLinearMap (Complex.I •
    ((chart S).toLinearMap.comp ((H.restrict h).comp (chart S).symm.toLinearMap)))

theorem coord_skew (H : Op (V k d)) (h : Preserves S H) (v : Sector S) :
    coord S (skewOp H h v) = Complex.I • H (coord S v) := by sorry

theorem skew_inner (H : Op (V k d)) (h : Preserves S H) (ha : Adj H H)
    (v u : Sector S) : ⟪v,skewOp H h u⟫_ℂ = ⟪-(skewOp H h v),u⟫_ℂ := by sorry

end FourierSchur.QueryFlow

end
end

-- Transport Level
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concrete fixed generators for the two kinds of levels in Lemma F.6.
The two rotation residues share n+1 generators for 2^n padded pairs.
The bisection generators are phase conjugates supported on rectangles. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportLevel
open WordCasimir TransportBracket TransportWords TransportBlocks TransportNorm TransportAdjoint
open DyadicPrefix BlockWidth

variable {k d n : ℕ} {J : Type} [Fintype J]
  {s : Finset (Fin k)} {b : Fin k → Bool} {δ : ℂ}

def pairSpace (s : Finset (Fin k)) (d w : ℕ) :=
  localSpace s d w ⊓ localSpace sᶜ d w

def Fixed (s : Finset (Fin k)) (b : Fin k → Bool) (δ : ℂ) (X : Op (V k d)) : Prop :=
  Adj X X ∧ Adj (Complex.I • X) (-(Complex.I • X)) ∧
  Generator (letters b) δ (Complex.I • X) ∧
  ∀ w v, v ∈ pairSpace s d w → (Complex.I • X) v ∈ pairSpace s d w

theorem fixed_sum (hδ : star δ = δ) (hb : ∀ i ∈ s, ∀ j ∈ s, b i = b j)
    (p q : J → Fin k → ℂ) (hp : ∀ j, Signed (p j)) (hq : ∀ j, Signed (q j))
    (hd : ∀ j i, p j i * q j i = 0)
    (hs : ∀ j i, p j i ≠ 0 → i ∈ s) (ht : ∀ j i, q j i ≠ 0 → i ∈ s)
    (hg : Generator (letters (d := d) b) δ (∑ j, ham (letters b) δ (p j) (q j) 1 1)) :
    Fixed s b δ (∑ j, ham (letters (d := d) b) δ (p j) (q j) 1 1) := by sorry

theorem one_small (d : ℕ) : Small (1 : Fin d → ℂ) := by sorry

set_option maxHeartbeats 1200000 in
theorem rotations (hδ : star δ = δ) (hb : ∀ i ∈ s, ∀ j ∈ s, b i = b j)
    (d : ℕ) (f : Fin k → Fin (2^n)) {u x y : Fin k → ℂ}
    (hu : Signed u) (hx : Signed x) (hy : Signed y) (hd : ∀ i, x i * y i = 0)
    (hu' : ∀ i, u i ≠ 0 → i ∈ s) (hx' : ∀ i, x i ≠ 0 → i ∈ s)
    (hy' : ∀ i, y i ≠ 0 → i ∈ s) :
    ∃ H : Fin (n+1) → Op (V k d), (∀ j, Fixed s b δ (H j)) ∧
      (∑ j, ham (letters b) δ (preceding f u j) (oneBlock f x j) 1 1) =
        ∑ l : Fin n, H l.succ ∧
      (∑ j, ham (letters b) δ (oneBlock f x j) (oneBlock f y j) 1 1) = H 0 := by sorry

theorem bisections {A : Type} [Fintype A] {T : A → Finset (Fin k)} (hT : Separate T)
    (b : A → Bool) (P : J → Finset A) (X : J → Set (Fin d))
    (hδ : star δ = δ) (p q : J → A → ℂ) (a : J → Fin d → ℂ)
    (hp : ∀ j, Signed (p j)) (hq : ∀ j, Signed (q j)) (ha : ∀ j, Small (a j))
    (hd : ∀ j i, p j i * q j i = 0)
    (hs : ∀ j i, i ∉ P j → p j i = 0 ∧ q j i = 0)
    (ht : ∀ j i, i ∉ X j → a j i = 0) :
    let H := ∑ j, ham (parts T b) δ (p j) (q j) (a j) (star (a j))
    Adj H H ∧ Adj (Complex.I • H) (-(Complex.I • H)) ∧
    TransportRectangles.Group (parts T b) δ P X (Complex.I • H) := by sorry

end FourierSchur.TransportLevel

end
end

-- Query Pulse Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.1. Pulse programs for a single regularized segment

All controls share the same list of generator indices. A short segment
is compiled in execution order, with its scale absorbed in the angles.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

def expn (p : ℕ) := pulseExponent (p+4)

def small (p m : ℕ) (A Z : ℝ) := DuhamelAllL.exponent (expn p) m (radiusExponent (p+4)) A Z

def signal (g : Fin q → QueryCoefficients.Profile) (α : Fin q → ℝ) (i : Fin q) (t θ : ℝ) :=
  α i * value (g i) t θ

def velocity (Y : Fin q → End E) (g : Fin q → QueryCoefficients.Profile) (α : Fin q → ℝ)
    (ν t : ℝ) : End E :=
  ∑ i, ((α i * value (g i) t (ν*t) : ℝ) : ℂ) • Y i

def word (L p : ℕ) (g : Fin q → QueryCoefficients.Profile) (α : Fin q → ℝ) (ν s : ℝ) :
    Pulse.Word (Fin q) :=
  scaled s (pulseWord (linearSeed (GridCutoff.g L) (signal g α) (indices q))
    L 1 ν ((L:ℝ)^(gridExponent (p+4)))⁻¹).reverse

theorem velocity_eq (Y : Fin q → End E) (g : Fin q → QueryCoefficients.Profile)
    (α : Fin q → ℝ) (ν t : ℝ) :
    linear Y (linearWord (indices q) (signal g α) ν t) = velocity Y g α ν t := by sorry

theorem angle_le {ι : Type*} (v : Pulse.Word ι) (a : ι × ℝ) (ha : a ∈ v) :
    |a.2| ≤ charge id v := by sorry

theorem short_angles {ι : Type*} (hL : 4 ≤ L) (hs : |s| ≤ ((L:ℝ)^small p m A Z)⁻¹)
    (v : Pulse.Word ι) (hc : charge id v ≤ (L:ℝ)^expn p) :
    ∀ a ∈ scaled s v, |a.2| ≤ 1 := by sorry

/-- The same positions and generator labels work coherently for every choice of
the retained amplitude, shifts, profile and oscillation frequency. -/
theorem schedule (L p : ℕ) (g g' : Fin q → QueryCoefficients.Profile)
    (α α' : Fin q → ℝ) (ν ν' s s' : ℝ) :
    (word L p g α ν s).map Prod.fst = (word L p g' α' ν' s').map Prod.fst := by sorry

end FourierSchur.QueryPulse

end
end

-- Query Capacity Pairs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The disjoint pairs underlying one comb rotation level

Recording just the unitaries would lose the difference between the
prefix and the fresh pair. This proof keeps the two sides separately
and identifies the prefix at every step of the rotation list.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset TwistTree TwistSites HilbertConnection MixedConnection ConnectionCommute

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {I : Finset α} {h : ℝ} {b : Bool} {n : ℕ} {E P : Finset S}

def before (P : Finset S) (A B : Fin n → Finset S) (i : Fin n) : Finset S :=
  univ.filter fun s => s ∈ P ∨ ∃ j, j < i ∧ s ∈ A j ∪ B j

theorem before_zero (P U V : Finset S) (A B : Fin n → Finset S) :
    before P (Fin.cons U A) (Fin.cons V B) 0 = P := by sorry

theorem before_succ (P U V : Finset S) (A B : Fin n → Finset S) (i : Fin n) :
    before P (Fin.cons U A) (Fin.cons V B) i.succ = before (P ∪ (U ∪ V)) A B i := by sorry

def Rot (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool)
    (P U V : Finset S) (F : Op (Space S α)) : Prop :=
  if b then reassociate d V U P I h (star F) else reassociate d P U V I h F

def Steps (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool) (E P : Finset S)
    (fs : List (Op (Space S α))) : Prop :=
  ∃ A B : Fin fs.length → Finset S,
    (∀ i, Disjoint (A i) (B i)) ∧ (∀ i, Disjoint P (A i ∪ B i)) ∧
    (∀ i, A i ∪ B i ⊆ E) ∧ Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)) ∧
    ∀ i, Rot d I h b (before P A B i) (A i) (B i) (fs.get i)

theorem steps_nil (d : S → Bool) (I : Finset α) (h : ℝ) (b : Bool) (E P : Finset S) :
    Steps d I h b E P [] := by sorry

theorem steps_cons {U V : Finset S} {F : Op (Space S α)} {fs : List (Op (Space S α))}
    (hd : Disjoint U V) (hp : Disjoint P (U ∪ V)) (he : U ∪ V ⊆ E)
    (hf : Rot d I h b P U V F) (hs : Steps d I h b E (P ∪ (U ∪ V)) fs) :
    Steps d I h b E P (F :: fs) := by sorry

theorem stem_cover (b : Bool) (xs : List (Site S)) (p : Site S) :
    p.support ⊆ (stem b xs p).support := by sorry

theorem join_union (b : Bool) (x y : Site S) :
    (joinSide b x y).support = x.support ∪ y.support := by sorry

variable [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem step_one (b : Bool) (p x y : Site S)
    (hv : (joinSide b (joinSide b p x) y).Valid) :
    Disjoint x.support y.support ∧ Disjoint p.support (x.support ∪ y.support) ∧
    ∃ F, Move d I h (joinSide b (joinSide b p x) y) (joinSide b p (joinSide b x y)) F ∧
      Rotation d I h F ∧ Rot d I h b p.support x.support y.support F ∧
      ∀ Y, Motion d I h p.support Y → Commute Y F := by sorry

theorem step_round (b : Bool) (xs : List (Site S)) (p : Site S) (hv : (stem b xs p).Valid)
    (he : (stem b xs p).support ⊆ E) :
    ∃ fs : List (Op (Space S α)), fs.length = xs.length / 2 ∧
      Move d I h (stem b xs p) (stem b (pairSites b xs) p) fs.reverse.prod ∧
      Layer d I h fs ∧ Steps d I h b E p.support fs ∧
      ∀ F ∈ fs, ∀ Y, Motion d I h p.support Y → Commute Y F := by sorry

end FourierSchur.QueryCapacity

end
end

-- Query Flow Moment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Transporting (G.2) to the unit sphere of a word sector

Every nested bracket acquires exactly one factor of i per generator.
The reference estimate specializes to a single coordinate without any
change of its constant.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryFlow
open WordCasimir TransportWords TransportNorm TransportBracket TransportReference
  TransportG2 Duhamel DuhamelComparison

variable {k d L : ℕ} {ι : Type} {C : ℝ} {S : Submodule ℂ (V k d)}
  (H : ι → Op (V k d)) (hi : ∀ i, Preserves S (H i))

def Y : ι → End (Sector S) := fun i => (skewOp (H i) (hi i)).toLinearMap

theorem coord_bracket (p : List ι) (j : ι) (v : Sector S) :
    coord S (nest (Y H hi) p j v) =
      Complex.I^(p.length+1) • nested (H j) (p.map H) (coord S v) := by sorry

theorem nest_norm (p : List ι) (j : ι) (v : Sector S) :
    ‖nest (Y H hi) p j v‖ = word k d (nested (H j) (p.map H) (coord S v)) := by sorry

theorem singleton_length (v : V k d) :
    TransportReference.length (fun _ : Unit => v) = word k d v := by sorry

theorem uniform_of_g2
    (h : ∀ v, v ∈ S → word k d v = 1 → ∀ j l, (l : List ι).length ≤ L →
      G2 C L (H j) (l.map H) (fun _ : Unit => v)) :
    Uniform (Y H hi) L (Real.exp ((5*C+1)*L)) ((L:ℝ)^9) := by sorry

end FourierSchur.QueryFlow

end
end

-- Query Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Applying Theorem G.1 to a transport segment -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

theorem word_bounds (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (g : Fin q → QueryCoefficients.Profile) (hg : ∀ i, Valid (g i))
    (α : Fin q → ℝ) (ha : ∀ i, |α i| ≤ 1)
    (hν : 0 ≤ ν) (hs : |s| ≤ ((L:ℝ)^small p m A Z)⁻¹) :
    (word L p g α ν s).length ≤ L^expn p ∧ ∀ a ∈ word L p g α ν s, |a.2| ≤ 1 := by sorry

theorem piece (F : Flow Y) (hL : 4 ≤ L) (hq : (q:ℝ) ≤ (L:ℝ)^p)
    (g : Fin q → QueryCoefficients.Profile) (hg : ∀ i, Valid (g i))
    (α : Fin q → ℝ) (ha : ∀ i, |α i| ≤ 1)
    (hν : 0 ≤ ν) (hs : |s| ≤ ((L:ℝ)^small p m A Z)⁻¹)
    (y : ℝ → E) (cy : ContinuousOn y (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • velocity Y g α ν t (y t)) t)
    (hv : ‖y 0‖ = 1) (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m)) :
    let w := word L p g α ν s
    w.length ≤ L^(expn p) ∧ (∀ a ∈ w, |a.2| ≤ 1) ∧
      ‖evolve F w 1 (y 0) - y 1‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.QueryPulse

end
end

-- Query Pulse Digital
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Uniform angle stability and the inverse pulse list -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

open QueryPrecision

theorem one_lipschitz {W M : ℝ} (F : Flow Y) (h : DuhamelComparison.Uniform Y L W M)
    (i : Fin q) (v : E) (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖F.P i b v - F.P i a v‖ ≤ W*M*|b-a| := by sorry

def quantize (b : ℕ) (w : Pulse.Word (Fin q)) : Pulse.Word (Fin q) :=
  w.map fun a => (a.1, time b a.2)

theorem quantize_schedule (b : ℕ) (w : Pulse.Word (Fin q)) :
    (quantize b w).map Prod.fst = w.map Prod.fst := by sorry

theorem quantize_angles (b : ℕ) (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) :
    ∀ a ∈ quantize b w, |a.2| ≤ 1 := by sorry

theorem quantize_error (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) (B : ℝ) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (quantize (bits B L) w) 1 v - evolve F w 1 v‖ ≤
      w.length * (Real.exp (Z*L) * (L:ℝ)^m * Real.exp (-B*L)) := by sorry

theorem power_cost (L d : ℕ) :
    (L:ℝ)^d ≤ Real.exp ((d:ℝ)*L) := by sorry

def angleBits (L d m : ℕ) (A Z : ℝ) := bits (A + Z + m + d) L

theorem digital_error (F : Flow Y)
    (h : DuhamelComparison.Uniform Y L (Real.exp (Z*L)) ((L:ℝ)^m))
    (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1)
    (d : ℕ) (hl : w.length ≤ L^d) (A : ℝ) (v : E) (hv : ‖v‖ = 1) :
    ‖evolve F (quantize (angleBits L d m A Z) w) 1 v - evolve F w 1 v‖ ≤
      Real.exp (-A*L) := by sorry

theorem inverse_angles (w : Pulse.Word (Fin q)) (hw : ∀ a ∈ w, |a.2| ≤ 1) :
    ∀ a ∈ reverseWord w, |a.2| ≤ 1 := by sorry

theorem inverse_evolve (F : Flow Y) (w : Pulse.Word (Fin q)) :
    evolve F (reverseWord w) 1 = pull F w 1 := by sorry

end FourierSchur.QueryPulse

end
end

-- Query Pulse Restrict
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Restricting a unitary segment to the promised subspace -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.QueryPulse

open GridSymbol QueryCoefficients Pulse Duhamel DuhamelTangent Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {q L p m : ℕ}
  {Y : Fin q → End E} {A Z ν s : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {R : Type*}
  [CStarAlgebra R] (ρ : R →ₐ[ℂ] (U →L[ℂ] U)) (e : E →ₗᵢ[ℂ] U)

def ok (Y : Fin q → End E) (L p m : ℕ) (A Z : ℝ) (H : ℝ → R) : Prop :=
  ∃ (g : Fin q → QueryCoefficients.Profile) (α : Fin q → ℝ) (ν s : ℝ),
    (∀ i, Valid (g i)) ∧ (∀ i, |α i| ≤ 1) ∧ 0 ≤ ν ∧
    |s| ≤ ((L:ℝ)^small p m A Z)⁻¹ ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ v : E, ρ (H t) (e v) = e (s • velocity Y g α ν t v)

open scoped InnerProductSpace
open QuerySegments
local instance realActionInner : InnerProductSpace ℝ U := InnerProductSpace.rclikeToReal ℂ U

variable {H V : ℝ → R} {t : ℝ}

theorem action_deriv (hρ : Continuous ρ)
    (hd : HasDerivAt V (H t * V t) t) (x : U) :
    HasDerivAt (fun u => ρ (V u) x) (ρ (H t) (ρ (V t) x)) t := by sorry

theorem action_skew (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (hu : ∀ u ∈ Icc (0:ℝ) 1, V u ∈ unitary R) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : HasDerivAt V (H t * V t) t) (x : U) :
    2 * inner ℝ x (ρ (H t) x) = 0 := by sorry

variable [CompleteSpace U] [CompleteSpace E]

def pin : U →L[ℂ] E := e.toContinuousLinearMap.adjoint

theorem pin_left (v : E) : pin e (e v) = v := by sorry

theorem pin_perp (x : U) (v : E) :
    inner ℝ (x - e (pin e x)) (e v) = 0 := by sorry

theorem restricted_orbit (hρ : Continuous ρ)
    (hn : ∀ W ∈ unitary R, ∀ x : U, ‖ρ W x‖ = ‖x‖)
    (h0 : V 0 = 1) (hu : ∀ t ∈ Icc (0:ℝ) 1, V t ∈ unitary R)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (H t * V t) t)
    {B : ℝ → End E} (hi : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ρ (H t) (e v) = e (B t v))
    (v : E) :
    let y := fun t => pin e (ρ (V t) (e v))
    y 0 = v ∧ (∀ t ∈ Icc (0:ℝ) 1, e (y t) = ρ (V t) (e v)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivAt y (B t (y t)) t) := by sorry

end FourierSchur.QueryPulse

end
end

-- Query Segments Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform polynomial mesh depth and endpoint tolerance for Lemma 6.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open QueryPulse

def depth (p m r : ℕ) (A C : ℝ) := small p m (A+1) C + r + 1
def meshSize (L p m r : ℕ) (A C : ℝ) := L^(depth p m r A C + 2)
def stepSize (L p m r : ℕ) (A C : ℝ) := ((L:ℝ)^depth p m r A C)⁻¹
def horizon (L : ℕ) (A K : ℝ) := (A + 1 + K)*L

variable {p m r L : ℕ} {A C K b : ℝ}

theorem mesh (p m r : ℕ) (C : ℝ) (hL : 4 ≤ L) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hl : 2*(A + 1 + K) ≤ L) :
    Mesh (horizon L A K) (stepSize L p m r A C) (meshSize L p m r A C) := by sorry

theorem scaled (hL : 4 ≤ L) (hb : |b| ≤ (L:ℝ)^r) (p m : ℕ) (A C : ℝ) :
    stepSize L p m r A C * |b| ≤ ((L:ℝ)^small p m (A+1) C)⁻¹ := by sorry

theorem tail_error {x : ℝ} (hx : x ≤ Real.exp (K*L)) (A : ℝ) :
    x * cutoff (horizon L A K) ≤ Real.exp (-(A+1)*L) := by sorry

theorem count (p m r : ℕ) (A C : ℝ) (hL : 4 ≤ L) {j : ℕ} (hj : j ≤ 4) :
    j * meshSize L p m r A C ≤ L^(depth p m r A C + 3) := by sorry

end FourierSchur.QuerySegments

end
end
