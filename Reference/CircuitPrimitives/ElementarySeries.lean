import Reference.MatrixMultiplication.RationalRank
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Reference.Foundations.ErrorBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Reference.RepresentationTheory.TableauTransposition
import Reference.Foundations.GateBounds
import Reference.Interactions.PhaseLogCalls
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.SimpleModule.Basic

-- Elementary Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Quantitative polynomial approximations on the required domains -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementarySeries
open Finset Polynomial FourierSchur.GridGaussian

def expTerms (p R : ℕ) := 4*R + p + 2

def expPoly (n : ℕ) (a : ℂ) (L : ℂ →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ i ∈ range n, C (L (a^i / (i.factorial:ℂ))) * X^i

theorem degree_exp {n : ℕ} (hn : 0 < n) (a : ℂ) (L : ℂ →ₗ[ℝ] ℝ) :
    (expPoly n a L).natDegree < n := by sorry

theorem exp_eval (n : ℕ) (a : ℂ) (L : ℂ →ₗ[ℝ] ℝ) (x : ℝ) :
    (expPoly n a L).eval x = L (∑ i ∈ range n, (a*x)^i / (i.factorial:ℂ)) := by sorry

theorem complex_exp_error (p R : ℕ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    let n := expTerms p R
    ‖Complex.exp z - ∑ i ∈ range n, z^i / (i.factorial:ℂ)‖ ≤ ((2:ℝ)^(p+1))⁻¹ := by sorry

theorem projection_error (p R : ℕ) (a : ℂ) (L : ℂ →ₗ[ℝ] ℝ)
    (hL : ∀ z, |L z| ≤ ‖z‖) {x : ℝ} (hx : ‖a*x‖ ≤ R) :
    |(expPoly (expTerms p R) a L).eval x - L (Complex.exp (a*x))| ≤ ((2:ℝ)^(p+1))⁻¹ := by sorry

def logPoly (n : ℕ) (L : ℝ) : ℝ[X] :=
  C (Real.log L) - ∑ i ∈ range n, C (((i:ℝ)+1)⁻¹) * (1 - C L⁻¹ * X)^(i+1)

theorem degree_log (n : ℕ) (L : ℝ) : (logPoly n L).natDegree < n+1 := by sorry

theorem log_error (p : ℕ) {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Icc (L/2) L) :
    |(logPoly (p+1) L).eval x - Real.log x| ≤ ((2:ℝ)^(p+1))⁻¹ := by sorry

def primitive (P : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ range (P.natDegree+1), C (P.coeff i / ((i:ℝ)+1)) * X^(i+1)

theorem primitive_eval (P : ℝ[X]) (x : ℝ) :
    (primitive P).eval x = ∫ t in (0:ℝ)..x, P.eval t := by sorry

theorem primitive_degree (P : ℝ[X]) :
    (primitive P).natDegree ≤ P.natDegree+1 := by sorry

def slope (n m : ℕ) : ℝ[X] :=
  C (m:ℝ)⁻¹ * ∑ i ∈ range n, (1 - C (m:ℝ)⁻¹ * (1 + X^2))^i

theorem slope_degree (n m : ℕ) : (slope n m).natDegree ≤ n*2 := by sorry

theorem slope_error (k m : ℕ) {x : ℝ} (hm : 1+x^2 ≤ m) :
    |(slope (m*k) m).eval x - (1 + x^2)⁻¹| ≤ tolerance k := by sorry

def arcLength (p R : ℕ) : ℕ := (1+R^2) * (p+1+R)
def arcPoly (p R : ℕ) : ℝ[X] := primitive (slope (arcLength p R) (1+R^2))

theorem degree_arc (p R : ℕ) : (arcPoly p R).natDegree < arcLength p R * 2 + 2 := by sorry

theorem arc_error (p R : ℕ) {x : ℝ} (hx : |x| ≤ R) :
    |(arcPoly p R).eval x - Real.arctan x| ≤ ((2:ℝ)^(p+1))⁻¹ := by sorry

end FourierSchur.ElementarySeries

end
end

-- Grid Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A cell-aligned truncation interval and pointwise Gaussian estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset Polynomial
open scoped Real
namespace FourierSchur.GridWindow
open FourierSchur.Grid FourierSchur.GridGaussian

def halfWidth (κ u : ℕ) (h : ℝ) : ℕ := ⌈√(4 * (budget κ u:ℝ))/h⌉₊

def lower (κ u m : ℕ) (h : ℝ) : ℕ := m - halfWidth κ u h

def upper (κ u m : ℕ) (h : ℝ) : ℕ := m + halfWidth κ u h

def index (m j : ℕ) : ℤ := (j:ℤ) - m

def Inside (κ u m : ℕ) (h : ℝ) (j : ℕ) : Prop :=
  lower κ u m h ≤ j ∧ j < upper κ u m h

instance (κ u m : ℕ) (h : ℝ) (j : ℕ) : Decidable (Inside κ u m h j) :=
  inferInstanceAs (Decidable (lower κ u m h ≤ j ∧ j < upper κ u m h))

theorem window_radius (κ u : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    4 * (budget κ u:ℝ) ≤ ((halfWidth κ u h:ℝ)*h)^2 ∧
    ((halfWidth κ u h:ℝ)*h)^2 ≤ 10 * (budget κ u:ℝ) := by sorry

theorem inside_sq {κ u m j : ℕ} {h x : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hx : x ∈ cell h (index m j)) (hi : Inside κ u m h j) :
    x^2 ≤ 10 * (budget κ u : ℝ) := by sorry

theorem outside_sq {κ u m j : ℕ} {h x : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hx : x ∈ cell h (index m j)) (hi : ¬ Inside κ u m h j) :
    4 * (budget κ u : ℝ) ≤ x^2 := by sorry

def rectangle (m : ℕ) (h : ℝ) (j k : ℕ) : Set (ℝ × ℝ) :=
  (cell h (index m j)) ×ˢ (cell h (index m k))

def lineSample (m : ℕ) (h : ℝ) (j : ℕ) : ℂ :=
  (√h : ℂ)⁻¹ * ∫ x in cell h (index m j), gaussian x

def planeSample (u m : ℕ) (h : ℝ) (j k : ℕ) : ℂ :=
  (h:ℂ)⁻¹ * ∫ x in rectangle m h j k, wave u x

def linePiece (κ m : ℕ) (h : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  if Inside κ 0 m h j then (linePolynomial κ).eval (x:ℂ) else 0

def planePiece (κ u m : ℕ) (h : ℝ) (j k : ℕ) (p : ℝ × ℝ) : ℂ :=
  if Inside κ u m h j ∧ Inside κ u m h k then planePolynomial κ u p else 0

theorem line_piece_estimate (κ m j : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    {x : ℝ} (hx : x ∈ cell h (index m j)) :
    ‖gaussian x - linePiece κ m h j x‖^2 ≤ majorant κ gaussian reference x := by sorry

theorem plane_piece_estimate (κ u m j k : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    {x : ℝ × ℝ} (hx : x ∈ rectangle m h j k) :
    ‖wave u x - planePiece κ u m h j k x‖^2 ≤ majorant κ (wave u) planeRef x := by sorry

end FourierSchur.GridWindow

end
end

-- Shear Displacement
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.3, displacement error of a single shear -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearDisplacement

open Finset Matrix Grid RoundedTaylor
open scoped Matrix.Norms.L2Operator Real

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

def position (k : ZMod N × ZMod N) : ℂ := Complex.mk (center k.1) (center k.2)

def inCell (k : ZMod N × ZMod N) (z : ℂ) : Prop :=
  z.re ∈ cell (spacing N) (signed k.1) ∧ z.im ∈ cell (spacing N) (signed k.2)

omit [NeZero N] in
theorem cell_center (k : ZMod N) {x : ℝ} (hx : x ∈ cell (spacing N) (signed k)) :
    |center k - x| ≤ spacing N / 2 := by sorry

omit [NeZero N] in
theorem cell_position (k : ZMod N × ZMod N) {z : ℂ} (hz : inCell k z) :
    ‖position k - z‖ ≤ spacing N := by sorry

theorem position_radius (k : ZMod N × ZMod N) (hN : Even N) :
    spacing N * ‖position k‖ ≤ 2 * π := by sorry

def shift (h : ℝ) (z : ℂ) : ℂ := h * nearest 0 (z / (h : ℂ))

theorem shift_error {h : ℝ} (hh : 0 < h) (z : ℂ) : ‖shift h z - z‖ ≤ h := by sorry

theorem square_sum (A : Matrix I I ℂ) (x : I → ℂ) :
    ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖x i‖ ^ 2 := by sorry

theorem square_error (x y z w : ℂ) :
    ‖x - w‖ ^ 2 ≤ 3 * (‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 + ‖z - w‖ ^ 2) := by sorry

theorem row_error (hN : Even N) {U A : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (ha : ‖A - U‖ ≤ spacing N ^ 2) (k : I → ZMod N × ZMod N) (x : I → ℂ)
    (hx : ∀ j, inCell (k j) (x j)) :
    ∑ i, ‖shift (spacing N) ((A *ᵥ (position ∘ k)) i) - (U *ᵥ x) i‖ ^ 2 ≤
      (Fintype.card I : ℝ) * (3 * (2 + (2 * π) ^ 2)) * spacing N ^ 2 := by sorry

theorem array_error (hN : Even N) {U A : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (ha : ‖A - U‖ ≤ spacing N ^ 2) (k : I → I → ZMod N × ZMod N) (x : I → I → ℂ)
    (hx : ∀ r j, inCell (k r j) (x r j)) :
    ∑ r, ∑ i, ‖shift (spacing N) ((A *ᵥ (position ∘ k r)) i) - (U *ᵥ x r) i‖ ^ 2 ≤
      (3 * (2 + (2 * π) ^ 2)) * ((Fintype.card I : ℝ) * spacing N) ^ 2 := by sorry

theorem control_spacing [Nonempty I] (κ : ℕ) (H : Matrix I I ℂ) (hH : ‖H‖ ≤ 1) :
    ‖control κ H - NormedSpace.exp (Complex.I • H)‖ ≤ spacing (2 ^ (2*κ)) ^ 2 := by sorry

theorem controlled_array_error [Nonempty I] {κ : ℕ} (hκ : 0 < κ)
    (H : Matrix I I ℂ) (hH : IsSelfAdjoint H) (hm : ‖H‖ ≤ 1)
    (k : I → I → ZMod (2 ^ (2*κ)) × ZMod (2 ^ (2*κ))) (x : I → I → ℂ)
    (hx : ∀ r j, inCell (k r j) (x r j)) :
    ∑ r, ∑ i, ‖shift (spacing (2 ^ (2*κ))) ((control κ H *ᵥ (position ∘ k r)) i) -
      (NormedSpace.exp (Complex.I • H) *ᵥ x r) i‖ ^ 2 ≤
      (3 * (2 + (2 * π) ^ 2)) * ((Fintype.card I : ℝ) * spacing (2 ^ (2*κ))) ^ 2 := by sorry

/-! ## Joint modular shift and omitted sources

Work on all target coordinates at once. The directions may depend on the
retained controls, and the amplitudes may lie in a reference space.
-/

variable {J : Type*} [Fintype J]

def radiusSq (k : J → ℤ) : ℝ := ∑ j, (k j : ℝ) ^ 2

def liftGrid (i : J → ZMod N) : J → ℤ := signed ∘ i

def missing (i : J → ZMod N) (d : J → ℤ) : J → ℤ :=
  fun j => signed (i j + (d j : ZMod N)) - d j

theorem wraps_outside (hN : Even N) (i : J → ZMod N) (d : J → ℤ)
    (hn : liftGrid i ≠ missing i d) :
    ((N:ℝ) / 2)^2 ≤ radiusSq (liftGrid i + d) ∧
    ((N:ℝ) / 2)^2 ≤ radiusSq (missing i d) := by sorry

theorem wrap_energy_array [DecidableEq J] {V : Type*} [NormedAddCommGroup V]
    (hN : Even N) (f : (J → ℤ) → V) (d : J → ℤ) :
    ((N:ℝ)/2)^2 * ∑ i : J → ZMod N, ‖f (liftGrid i) - f (missing i d)‖^2 ≤
      2 * ∑ i : J → ZMod N,
        (radiusSq (liftGrid i + d) * ‖f (liftGrid i)‖^2 +
         radiusSq (missing i d) * ‖f (missing i d)‖^2) := by sorry

end FourierSchur.ShearDisplacement

end
end

-- Shear Translation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.3, variable translations of occupation functions

An affine segment may depend measurably on the input. If every intermediate
map preserves volume and the squared displacement is at most ε, the
squared L² error on degree-l occupations is at most 4 ε (d + l).
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearTranslation

open MeasureTheory Finset Shears ShearGradient
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

def segment (z v : I → ℂ) (t : ℝ) : I → ℂ := fun i => z i + t * v i

theorem occupation_at (u : ℕ) (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => occupation u (z + r * v))
      (v * (Real.sqrt (u : ℝ) : ℂ) * occupation (u-1) (z + t * v) -
      (⟪z + t*v,v⟫_ℝ : ℂ) * occupation u (z + t*v)) t := by sorry

theorem array_at (u : I → ℕ) (z v : I → ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => array u (segment z v r))
      (∑ i, (v i * (Real.sqrt (u i : ℝ) : ℂ) * array (lowerAt i u) (segment z v t) -
        (⟪segment z v t i, v i⟫_ℝ : ℂ) * array u (segment z v t))) t := by sorry

def directional (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (v z : I → ℂ) : ℂ :=
  ∑ i, (v i * lowerWave i s x z - (⟪z i, v i⟫_ℝ : ℂ) * wave s x z)

theorem wave_at (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z v : I → ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => wave s x (segment z v r))
      (directional s x v (segment z v t)) t := by sorry

def weight (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (i : I) (z : I → ℂ) : ℝ :=
  2 * (‖lowerWave i s x z‖ ^ 2 + ‖z i * wave s x z‖ ^ 2)

def budget (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z : I → ℂ) : ℝ :=
  ∑ i, weight s x i z

theorem directional_bound (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (v z : I → ℂ) :
    ‖directional s x v z‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * budget s x z := by sorry

theorem weight_integral (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (i : I) :
    Integrable (weight s x i) ∧ (∫ z, weight s x i z) ≤ 4 * ‖shiftedWave i s x‖ ^ 2 := by sorry

theorem budget_integral (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l) :
    Integrable (budget s x) ∧ (∫ z, budget s x z) ≤ 4 * ((Fintype.card I : ℝ) + l) := by sorry

def interval : Set ℝ := Set.Ioc 0 1

theorem step_bound (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ) (z v : I → ℂ)
    (ε : ℝ) (hv : ∑ i, ‖v i‖ ^ 2 ≤ ε) :
    ‖wave s x (z + v) - wave s x z‖ ^ 2 ≤
      ε * ∫ t in interval, budget s x (segment z v t) := by sorry

omit [DecidableEq I] in
theorem integrated_path {Ω : Type*} [MeasureSpace Ω] [SigmaFinite (volume : Measure Ω)]
    (P : Ω → ℝ → I → ℂ) (hP : Measurable (Function.uncurry P))
    (hp : ∀ t, MeasurePreserving (fun z => P z t) volume volume)
    (g : (I → ℂ) → ℝ) (hg : Continuous g) (hi : Integrable g) :
    Integrable (fun z => ∫ t in interval, g (P z t)) ∧
      (∫ z, ∫ t in interval, g (P z t)) = ∫ w, g w := by sorry

theorem variable_translation {Ω : Type*} [MeasureSpace Ω] [SigmaFinite (volume : Measure Ω)]
    (s : Finset (I → ℕ)) (x : (I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    (Z V : Ω → I → ℂ) (hZ : Measurable Z) (hV : Measurable V)
    (hp : ∀ t, MeasurePreserving (fun z => segment (Z z) (V z) t) volume volume)
    {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ z, ∑ i, ‖V z i‖ ^ 2 ≤ ε) :
    (∫ z, ‖wave s x (Z z + V z) - wave s x (Z z)‖ ^ 2) ≤
      ε * (4 * ((Fintype.card I : ℝ) + l)) := by sorry

/-! ## Interpolating between two measurable shears -/

abbrev Pair (I : Type*) := (I → ℂ) × (I → ℂ)

def join : Pair I → (I ⊕ I → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => ℂ)).symm

omit [DecidableEq I] in
theorem join_volume : MeasurePreserving (join (I := I)) volume volume := by sorry

def pushed (A : (I → ℂ) → I → ℂ) (p : Pair I) := join (p.1, p.2 + A p.1)

omit [DecidableEq I] in
theorem pushed_volume (A : (I → ℂ) → I → ℂ) (hA : Measurable A) :
    MeasurePreserving (pushed A) volume volume := by sorry

def velocity (A B : (I → ℂ) → I → ℂ) (p : Pair I) :=
  join (0, B p.1 - A p.1)

omit [DecidableEq I] in
theorem velocity_measurable {A B : (I → ℂ) → I → ℂ} (ha : Measurable A) (hb : Measurable B) :
    Measurable (velocity A B) := by sorry

omit [DecidableEq I] in
theorem velocity_square (A B : (I → ℂ) → I → ℂ) (p : Pair I) :
    ∑ i, ‖velocity A B p i‖ ^ 2 = ∑ i, ‖B p.1 i - A p.1 i‖ ^ 2 := by sorry

omit [DecidableEq I] [Fintype I] in
theorem pushed_difference (A B : (I → ℂ) → I → ℂ) (p : Pair I) :
    pushed A p + velocity A B p = pushed B p := by sorry

omit [DecidableEq I] [Fintype I] in
theorem pushed_segment (A B : (I → ℂ) → I → ℂ) (p : Pair I) (t : ℝ) :
    segment (pushed A p) (velocity A B p) t = pushed (fun y => A y + t • (B y - A y)) p := by sorry

theorem comparison (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {A B : (I → ℂ) → I → ℂ} (ha : Measurable A) (hb : Measurable B)
    {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ y, ∑ i, ‖B y i - A y i‖ ^ 2 ≤ ε) :
    (∫ p : Pair I, ‖wave s x (pushed B p) - wave s x (pushed A p)‖ ^ 2) ≤
      ε * (4 * ((Fintype.card (I ⊕ I) : ℝ) + l)) := by sorry

/-! ## The same estimate after linear changes of coordinates -/

abbrev Phase (I : Type*) := I ⊕ I → ℂ

omit [DecidableEq I] [Fintype I] in
theorem map_segment (T : Phase I →ₗ[ℝ] Phase I) (p v : Phase I) (t : ℝ) :
    segment (T p) (T v) t = T (segment p v t) := by sorry

theorem transformed (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {A B : (I → ℂ) → I → ℂ} (ha : Measurable A) (hb : Measurable B)
    {ε : ℝ} (hε : 0 ≤ ε) (hv : ∀ y, ∑ i, ‖B y i - A y i‖ ^ 2 ≤ ε)
    (T : Phase I →ₗ[ℝ] Phase I) (ht : MeasurePreserving T volume volume)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ z, ∑ i, ‖T z i‖ ^ 2 ≤ C * ∑ i, ‖z i‖ ^ 2) :
    (∫ p : Pair I, ‖wave s x (T (pushed B p)) - wave s x (T (pushed A p))‖ ^ 2) ≤
      C * ε * (4 * ((Fintype.card (I ⊕ I) : ℝ) + l)) := by sorry

def split : Phase I → Pair I :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => ℂ)

def linearShear (A : (I → ℂ) →ₗ[ℝ] I → ℂ) : Phase I →ₗ[ℝ] Phase I where
  toFun z := pushed A (split z)
  map_add' z w := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      change z (.inr i) + w (.inr i) + A ((split z).1 + (split w).1) i =
        z (.inr i) + A (split z).1 i + (w (.inr i) + A (split w).1 i)
      rw [map_add, Pi.add_apply]; ring
  map_smul' c z := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      change c • z (.inr i) + A (c • (split z).1) i = c • (z (.inr i) + A (split z).1 i)
      rw [map_smul, Pi.smul_apply, smul_add]

omit [DecidableEq I] in
theorem linearShear_volume (A : (I → ℂ) →ₗ[ℝ] I → ℂ) :
    MeasurePreserving (linearShear A) volume volume := by sorry

omit [DecidableEq I] in
theorem linearShear_bound (A : (I → ℂ) →ₗ[ℝ] I → ℂ)
    (ha : ∀ z, ∑ i, ‖A z i‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2) (z : Phase I) :
    ∑ j, ‖linearShear A z j‖ ^ 2 ≤ 3 * ∑ j, ‖z j‖ ^ 2 := by sorry

end FourierSchur.ShearTranslation

end
end

-- Wave Derivative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Occupation functions on the real plane (Appendix E)

Second moment and squared partial derivative estimates for the
two-dimensional grid, in the actual coordinates of the grid.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.WaveDerivative

open MeasureTheory GridGaussian Shears
open scoped InnerProductSpace

theorem moment_identity (u : ℕ) (p : ℝ × ℝ) :
    (p.1 ^ 2 + p.2 ^ 2) * ‖wave u p‖ ^ 2 =
      ((u : ℝ) + 1) * ‖wave (u + 1) p‖ ^ 2 := by sorry

theorem wave_moment (u : ℕ) :
    (∫ p : ℝ × ℝ, (p.1 ^ 2 + p.2 ^ 2) * ‖wave u p‖ ^ 2) = (u : ℝ) + 1 := by sorry

theorem wave_moment_integrable (u : ℕ) :
    Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) * ‖wave u p‖ ^ 2) := by sorry

def directional (u : ℕ) (v : ℂ) (p : ℝ × ℝ) : ℂ :=
  v * (Real.sqrt (u : ℝ) : ℂ) * wave (u - 1) p -
    (⟪Complex.mk p.1 p.2, v⟫_ℝ : ℂ) * wave u p

theorem directional_continuous (u : ℕ) (v : ℂ) :
    Continuous (directional u v) := by sorry

theorem directional_x (u : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => wave u (t,y)) (directional u 1 (x,y)) x := by sorry

theorem directional_y (u : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => wave u (x,t)) (directional u Complex.I (x,y)) y := by sorry

theorem directional_pointwise (u : ℕ) {v : ℂ} (hv : ‖v‖ = 1) (p : ℝ × ℝ) :
    ‖directional u v p‖ ^ 2 ≤
      2 * (u * ‖wave (u - 1) p‖ ^ 2 + (p.1 ^ 2 + p.2 ^ 2) * ‖wave u p‖ ^ 2) := by sorry

theorem directional_integrable (u : ℕ) {v : ℂ} (hv : ‖v‖ = 1) :
    Integrable (fun p => ‖directional u v p‖ ^ 2) ∧
    (∫ p, ‖directional u v p‖ ^ 2) ≤ 4 * ((u : ℝ) + 1) := by sorry

theorem wave_derivative (u : ℕ) :
    ∃ dx dy : ℝ × ℝ → ℂ, Continuous dx ∧ Continuous dy ∧
      (∀ x y : ℝ, HasDerivAt (fun s => wave u (s,y)) (dx (x,y)) x) ∧
      (∀ x y : ℝ, HasDerivAt (fun s => wave u (x,s)) (dy (x,y)) y) ∧
      Integrable (fun p => ‖dx p‖^2) ∧ Integrable (fun p => ‖dy p‖^2) ∧
      (∫ p, ‖dx p‖^2) + (∫ p, ‖dy p‖^2) ≤ 16 * ((u:ℝ)+1) := by sorry

end FourierSchur.WaveDerivative

end
end

-- Padded Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.1. Choosing a single subdivision count

The division by D matters. Even for an exponentially large padded
alphabet, the rescaled time is polynomially bounded. The count is fixed
before seeing the time, also for a coherent time register.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.PaddedTime
open HaarFinalParam
variable {L c D s : ℕ} {x y : ℝ}

def rounds (L c q : ℕ) : ℕ := L^(c+4+q*4)
def scale (y : ℝ) (N : ℕ) : ℝ := Real.sqrt (Real.sqrt (|y|/N))

theorem padded_ratio (hL : 240 ≤ L) (hD : 1 ≤ D) (hs : s = 2^bits L c D) :
    (s:ℝ)/D ≤ (L:ℝ)^(c+4) := by sorry

theorem rescale (hx : |x| ≤ 1) (s D : ℕ) :
    |x * s / D| ≤ (s:ℝ)/D := by sorry

theorem scale_fourth (y : ℝ) (N : ℕ) : scale y N ^ 4 = |y|/N := by sorry

theorem scale_bound (hL : 240 ≤ L) (hD : 1 ≤ D) (hs : s = 2^bits L c D)
    (hy : |y| ≤ (s:ℝ)/D) (q : ℕ) :
    |scale y (rounds L c q)| ≤ ((L:ℝ)^q)⁻¹ := by sorry

theorem fixed_subdivision (hL : 240 ≤ L) (hD : 1 ≤ D) (hs : s = 2^bits L c D)
    (q : ℕ) :
    let N := rounds L c q
    0 < N ∧ ∀ y : ℝ, |y| ≤ (s:ℝ)/D →
      |scale y N| ≤ ((L:ℝ)^q)⁻¹ ∧
      (N:ℝ) * ((if y < 0 then (-1:ℝ) else 1) * scale y N ^ 4) = y := by sorry

theorem power_exp {e : ℕ} (hL : 1 ≤ L) (he : (2*e)^2 ≤ L) :
    (L:ℝ)^e ≤ Real.exp L := by sorry

/-- One fixed extra unit in the error exponent absorbs every round. -/
theorem rounds_error (A : ℝ) (q : ℕ) (hL : 1 ≤ L) (he : (2*(c+4+q*4))^2 ≤ L) :
    (rounds L c q:ℝ) * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

theorem pulse_count (q n : ℕ) (hn : n ≤ cap L c) :
    rounds L c q * n ≤ L^(c+4+q*4+c) := by sorry

end FourierSchur.PaddedTime

end
end

-- Sign Reduction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The height-to-width rule at complex coherent lengths. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux FourierSchur.GateBounds FourierSchur.Model
open FourierSchur.Transpose
namespace FourierSchur.SignReduction

variable {n w : ℕ}

def pre (x : Images n → ℂ) (i : Images n) : ℂ := (sign i.2 : ℂ) * x i

def post (y : Pairs n → ℂ) (l : Pairs n) : ℂ :=
  ((sigma l.2.2.1 * sigma l.2.2.2 : ℝ) : ℂ) *
    y ⟨l.1,shape l.2.1,tableau _ l.2.2.1,tableau _ l.2.2.2⟩

theorem twice (x : Images n → ℂ) : pre (pre x) = x := by sorry

theorem identity (R : ∀ k, YoungSystem k) (x : Images n → ℂ) :
    qft R x = post (qft R (pre x)) := by sorry

theorem cut (R : ∀ k, YoungSystem k) (x : Images n → ℂ) :
    (∀ l : Pairs n, ¬height l.2.1 ≤ w → qft R x l = 0) ↔
    (∀ l : Pairs n, ¬width l.2.1 ≤ w → qft R (pre x) l = 0) := by sorry

/-- Exact signed permutations of the physical registers, at any workspace size. -/
def SignedCircuits (E : Code (Images n) (Pairs n)) (b : ℝ) : Prop :=
  ∀ a : ℕ, ∃ A B : Circuit (E.wires + a),
    (A.length : ℝ) + B.length ≤ b ∧
    (∀ x, run A (clean E.wires a (load E.input x)) = clean _ a (load E.input (pre x))) ∧
    (∀ y, run B (clean E.wires a (load E.output y)) = clean _ a (load E.output (post y)))

theorem reduce {D : Data} {b g ε : ℝ} (hs : SignedCircuits (D.F n) b)
    (h : (narrow D n w).has g ε) : (short D n w).has (g + b) ε := by sorry

end FourierSchur.SignReduction

end
end

-- Phase Taylor Real
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Positive Fourier modes of the real part of a holomorphic function

Averaging the conjugate term against a strictly positive frequency gives zero.
Consequently the coefficients of the imaginary half of the logarithm satisfy
the paper's radius ratio 2/3 with a bound on its real part alone.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTaylorReal

open FourierSchur.PhaseTaylor Real Metric Set Filter Topology
open scoped ComplexConjugate

variable {c r R M : ℝ} {L : ℂ → ℂ}

theorem average_bound {f : ℂ → ℂ} (hr : 0 < r)
    (hf : ∀ z ∈ sphere (c:ℂ) r, ‖f z‖ ≤ M) :
    ‖circleAverage f (c:ℂ) r‖ ≤ M := by sorry

theorem positive_coefficient (hr : 0 < r) (n : ℕ)
    (hL : DiffContOnCl ℂ L (ball (c:ℂ) r)) :
    circleAverage (fun z => (z-(c:ℂ))⁻¹ ^ n * L z) (c:ℂ) r = coefficient L c n := by sorry

def mirror (L : ℂ → ℂ) (c r : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((z-c)/(r:ℂ)^2)^n * L z

theorem mirror_zero (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (hL : DifferentiableOn ℂ L (closedBall (c:ℂ) r)) :
    circleAverage (fun z => conj (mirror L c r n z)) (c:ℂ) r = 0 := by sorry

theorem mirror_sphere (hr : 0 < r) (n : ℕ) (z : ℂ) (hz : z ∈ sphere (c:ℂ) r) :
    conj (mirror L c r n z) = (z-c)⁻¹^n * conj (L z) := by sorry

theorem real_coefficient (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (hL : DifferentiableOn ℂ L (closedBall (c:ℂ) r)) :
    circleAverage (fun z => (z-(c:ℂ))⁻¹ ^ n * ((2*(L z).re : ℝ) : ℂ)) (c:ℂ) r =
      coefficient L c n := by sorry

theorem coefficient_bound_re (hr : 0 < R)
    (hL : DifferentiableOn ℂ L (ball (c:ℂ) R))
    (hb : ∀ z ∈ ball (c:ℂ) R, |(L z).re| ≤ M) {n : ℕ} (hn : 0 < n) :
    ‖coefficient L c n‖ * R^n ≤ 2*M := by sorry

theorem taylor_phase_re {θ a b : ℝ} (hr : 0 < R) (hm : 0 ≤ M)
    (hL : DifferentiableOn ℂ L (ball (c:ℂ) R))
    (hb : ∀ z ∈ ball (c:ℂ) R, |(L z).re| ≤ M)
    (ha : |a-c| ≤ (2/3)*R) (ha' : |b-c| ≤ (2/3)*R) (p : ℕ) (hp : 0 < p) :
    Transport.LocalApprox (fun x : ℝ => θ + (L x).im/2) p (3*M*(2/3)^p) a b := by sorry

end FourierSchur.PhaseTaylorReal

end
end

-- Phase Taylor Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Dyadic pieces and call budget of Lemma 6.4

The first piece starts at zero. The remaining pieces double the distance
from zero. The final query bound includes the trailing application of S(h).
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTaylorSchedule

open Set

theorem depth {K : ℝ} (hK : 2 ≤ K) :
    ∃ n : ℕ, 32*K ≤ (2:ℝ)^n ∧ ((n+1:ℕ):ℝ) ≤ 10 + 2*Real.log K := by sorry

def cuts (h : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => h / 2^(n-i)

theorem cut_mem {h : ℝ} (hn : h < 0) (n i : ℕ) :
    cuts h n i ∈ Icc h 0 := by sorry

theorem next_cut {i n : ℕ} (hi : i < n) (h : ℝ) :
    cuts h n (i+1+1) = 2*cuts h n (i+1) := by sorry

theorem dyadic {h K : ℝ} (hh : h ∈ Icc (-1:ℝ) 0) (hn : h < 0) (hK : 2 ≤ K) :
    ∃ m : ℕ, ∃ t : ℕ → ℝ, t 0 = 0 ∧ t m = h ∧ (∀ i, t i ∈ Icc h 0) ∧
      (m:ℝ) ≤ 10 + 2*Real.log K ∧ ∀ i < m, ∃ a : ℝ, a < 0 ∧
        ((t i = 0 ∧ t (i+1) = a ∧ |a| ≤ 1/(32*K)) ∨
         (t i = a ∧ t (i+1) = 2*a ∧ |a| ≤ 1/2)) := by sorry

theorem choose_budget {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ (m : ℕ) (K M : ℝ),
        (m:ℝ) ≤ 10 + 2*Real.log K → 2 ≤ K → K ≤ Real.exp (C*L) →
        0 ≤ M → M ≤ Real.exp (C*L) →
          (2*m*(p:ℝ)+1 ≤ B*L^2 ∧ 2 * (m:ℝ) * p * (5*(10*M)*(4/5)^p) ≤
            Real.exp (-A*L)) := by sorry

end FourierSchur.PhaseTaylorSchedule

end
end

-- Bottom Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Moving bottom-row steps to the end in Lemma D.5

Indices of rows, columns and entries start at zero. The inversion set
keeps the identities of the crossed cells fixed while labels move. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomSort
open Tableaux

variable {k : ℕ} {s : Shape k}

def rowAt (P : SYT s) (i : Fin k) : ℕ := (row (P.val.symm i)).val

def last (d : ℕ) (P : SYT s) : Prop :=
  ∀ i j : Fin k, i < j → rowAt P i = d → rowAt P j = d

def count (d : ℕ) (s : Shape k) : ℕ :=
  (Finset.univ.filter (fun a : Cell s => (row a).val = d)).card

def inversions (d : ℕ) (P : SYT s) : Finset (Cell s × Cell s) :=
  Finset.univ.filter fun p => (row p.1).val = d ∧ (row p.2).val < d ∧ P.val p.1 < P.val p.2

def inv (d : ℕ) (P : SYT s) : ℕ := (inversions d P).card

def gap (d : ℕ) (P : SYT s) (i j : Fin k) : ℕ :=
  d - rowAt P j + (col (P.val.symm j)).val - (col (P.val.symm i)).val

theorem row_bound (P : SYT s) (i : Fin k) : rowAt P i < height s := by sorry

theorem swap_ok (P : SYT s) {d : ℕ} {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d) :
    CanSwap P i j := by sorry

theorem col_strict (P : SYT s) {d : ℕ} {i j : Fin k}
    (h : i < j) (hi : rowAt P i = d) (hj : rowAt P j < d) :
    col (P.val.symm i) < col (P.val.symm j) := by sorry

theorem crossing (P : SYT s) {d : ℕ} {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d) :
    YoungIrrep.colVal P j - YoungIrrep.colVal P i = (gap d P i j : ℤ) ∧
      d - rowAt P j + 1 ≤ gap d P i j := by sorry

theorem mem_inversions (d : ℕ) (P : SYT s) (p : Cell s × Cell s) :
    p ∈ inversions d P ↔
      (row p.1).val = d ∧ (row p.2).val < d ∧ P.val p.1 < P.val p.2 := by sorry

/-- A legal bottom crossing deletes exactly the pair of cells that crossed. -/
theorem erase_pair (P U : SYT s) {d : ℕ} {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (_hj : rowAt P j < d)
    (hU : U.val = P.val.trans (Equiv.swap i j)) :
    inversions d U = (inversions d P).erase (P.val.symm i,P.val.symm j) := by sorry

theorem inv_drop (P U : SYT s) {d : ℕ} {i j : Fin k}
    (h : i.val+1 = j.val) (hi : rowAt P i = d) (hj : rowAt P j < d)
    (hU : U.val = P.val.trans (Equiv.swap i j)) :
    inv d U + 1 = inv d P := by sorry

theorem step (d : ℕ) (P : SYT s) (hs : height s ≤ d+1) (h : ¬ last d P) :
    ∃ i j : Fin k, ∃ U : SYT s, i.val+1 = j.val ∧ rowAt P i = d ∧ rowAt P j < d ∧
      U.val = P.val.trans (Equiv.swap i j) ∧ inv d U < inv d P := by sorry

theorem count_positions (d : ℕ) (P : SYT s) :
    count d s = (Finset.univ.filter (fun i => rowAt P i = d)).card := by sorry

theorem count_le (d : ℕ) (P : SYT s) : count d s ≤ k := by sorry

theorem suffix (d : ℕ) (P : SYT s) (h : last d P) (i : Fin k) :
    rowAt P i = d ↔ k - count d s ≤ i.val := by sorry

theorem empty (d : ℕ) (P : SYT s) (hs : height s ≤ d) :
    count d s = 0 ∧ last d P ∧ ∀ i, rowAt P i < d := by sorry

theorem last_iff_zero (d : ℕ) (P : SYT s) (hs : height s ≤ d+1) :
    last d P ↔ inv d P = 0 := by sorry

/-- Induction on bottom-row crossings. The step transports the result
from the tableau in which the bottom entry occurs one position later. -/
theorem sort_induction (d : ℕ) (hs : height s ≤ d+1) (p : SYT s → Prop)
    (base : ∀ P, last d P → p P)
    (cross : ∀ (P U : SYT s) (i j : Fin k), i.val+1 = j.val → rowAt P i = d → rowAt P j < d →
      U.val = P.val.trans (Equiv.swap i j) → p U → p P)
    (P : SYT s) : p P := by sorry

end FourierSchur.BottomSort

end
end

-- Hecke Classification
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
Lemma D.1. Classification of all simple modules over a finite product of full
matrix algebras. The column module is pulled back along an arbitrary ring
equivalence, allowing direct application to a presentation of the Hecke algebra.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open Matrix
namespace FourierSchur.HeckeClassification
open Tableaux

variable {S : Type} (I : S → Type) [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    {A : Type*} [Ring A]

abbrev Blocks := ∀ s, Matrix (I s) (I s) ℂ

variable (E : A ≃+* Blocks I)

/-- The simple module candidate at a coordinate of the product. -/
@[instance_reducible] def coordinate (s : S) : Module A (I s → ℂ) where
  smul a x := E a s *ᵥ x
  one_smul x := by change E 1 s *ᵥ x = x; simp
  mul_smul a b x := by
    change E (a * b) s *ᵥ x = E a s *ᵥ (E b s *ᵥ x)
    simp [mulVec_mulVec]
  smul_add a x y := mulVec_add _ _ _
  smul_zero a := mulVec_zero _
  add_smul a b x := by
    change E (a + b) s *ᵥ x = E a s *ᵥ x + E b s *ᵥ x
    simp [add_mulVec]
  zero_smul x := by change E 0 s *ᵥ x = 0; simp

theorem coordinate_action (s : S) (a : A) (x : I s → ℂ) :
    letI := coordinate I E s
    a • x = E a s *ᵥ x := by sorry

/-- A vector placed in a single column of the regular module. -/
def place (s : S) (j : I s) (x : I s → ℂ) : Blocks I :=
  Pi.single s (Matrix.of fun a b => if b = j then x a else 0)

theorem place_mul (s : S) (j : I s) (x : I s → ℂ) (M : Blocks I) :
    place I s j (M s *ᵥ x) = M * place I s j x := by sorry

def column (s : S) (j : I s) :
    letI := coordinate I E s
    (I s → ℂ) →ₗ[A] A :=
  let := coordinate I E s
  { toFun x := E.symm (place I s j x)
    map_add' := by
      intro x y
      rw [← map_add]
      apply congrArg E.symm
      funext t
      by_cases ht : t = s
      · subst t
        ext a b
        by_cases hb : b = j <;> simp [place, hb]
      · simp [place, Pi.single_eq_of_ne ht]
    map_smul' := by
      intro a x
      change E.symm (place I s j (E a s *ᵥ x)) = a * E.symm (place I s j x)
      rw [place_mul, map_mul, E.symm_apply_apply] }

theorem simple (s : S) [Nonempty (I s)] :
    letI := coordinate I E s
    IsSimpleModule A (I s → ℂ) := by sorry

/-- Decompose the unit into diagonal matrix units, including the block label. -/
theorem unit_decomposition [Fintype S] :
    (∑ s, ∑ j : I s, place I s j (Pi.single j 1)) = 1 := by sorry

variable (V : Type*) [AddCommGroup V] [Module A V]

def HasType (s : S) : Prop :=
  let := coordinate I E s
  Nonempty ((I s → ℂ) ≃ₗ[A] V)

/-- This central idempotent acts as the scalar 1 on its own coordinate,
and as zero on all other coordinates. -/
theorem projector (s t : S) (hs : HasType I E V s) (v : V) :
    E.symm (Pi.single t 1) • v = if s = t then v else 0 := by sorry

theorem unique [Nontrivial V] (s t : S) (hs : HasType I E V s) (ht : HasType I E V t) :
    s = t := by sorry

theorem classification [Fintype S] [∀ s, Nonempty (I s)] [IsSimpleModule A V] :
    ∃! s, HasType I E V s := by sorry

theorem inequivalent (s t : S) [Nonempty (I t)] (h : s ≠ t) :
    letI := coordinate I E t
    ¬ HasType I E (I t → ℂ) s := by sorry

section Hecke
variable {k : ℕ} (e : A ≃+* (∀ s : Shape k, Matrix (SYT s) (SYT s) ℂ))

theorem hecke_simple (s : Shape k) :
    letI := coordinate SYT e s
    IsSimpleModule A (SYT s → ℂ) := by sorry

theorem hecke_inequivalent (s t : Shape k) (h : s ≠ t) :
    letI := coordinate SYT e t
    ¬ HasType SYT e (SYT t → ℂ) s := by sorry

theorem hecke_classification [IsSimpleModule A V] : ∃! s, HasType SYT e V s := by sorry

end Hecke
end FourierSchur.HeckeClassification

end
end
