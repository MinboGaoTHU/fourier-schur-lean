import Reference.Uniformity.GeneratedCircuits
import Reference.RepresentationTheory.YoungClassification
import Reference.Fourier.CosetCircuits
import Reference.Discretization.GridGroverInput
import Reference.CircuitPrimitives.ElementarySeries
import Reference.HarmonicAnalysis.HaarDesign
import Reference.Foundations.CircuitModel
import Mathlib.Analysis.CStarAlgebra.Matrix

-- Free Words Homogeneous
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Homogeneous representatives of the actual pulse expansions

The derivative argument keeps central amplitude coefficients separate.
Every actual pulse series is homogeneous in word length at each order.
Summing its coefficients up to L therefore realizes the same element
of A_L and the same weighted norm as the amplitude jet.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse DuhamelDynkin DuhamelSeries DuhamelPower

variable {ι : Type*} {L : ℕ} {ρ : ℝ}

def Homogeneous (u : Series ι) : Prop := ∀ n, DuhamelDynkin.Pure n (coeff n u)

theorem Homogeneous.mul {u v : Series ι} (hu : Homogeneous u) (hv : Homogeneous v) :
    Homogeneous (u*v) := by sorry

theorem homogeneous_one : Homogeneous (1 : Series ι) := by sorry

theorem homogeneous_pulse (i : ι) (b : ℝ) : Homogeneous (pulseSeries i b) := by sorry

theorem homogeneous_series (v : Word ι) : Homogeneous (series v) := by sorry

def representative (L : ℕ) (u : Series ι) : Poly ι :=
  ∑ i ∈ range (L+1), coeff i u

theorem Homogeneous.representative_eq {u : Series ι} (hu : Homogeneous u) :
    project L (representative L u) = cut L u := by sorry

theorem series_wordNorm (v : Word ι) :
    wordNorm L ρ (representative L (series v)) = weight L ρ (series v) := by sorry

theorem series_difference (v : Word ι) {u : Series ι} (hu : Homogeneous u) :
    wordNorm L ρ (representative L (series v) - representative L u) =
      weight L ρ (series v-u) := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Signed grid extrapolation in the truncated algebra

The hypotheses for the endpoints are uniform aggregate coefficient bounds
by central and word degree. A separate error controls the values from the
actual grid at each of the sample points. The conclusion separates the
Cauchy tail from the propagated grid errors. It needs no analytic continuation
or bound on inverse series beyond the initial coefficient estimate.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse

variable {ι : Type*} {L N : ℕ} {ρ δ M : ℝ}

def sampled (L : ℕ) (z : ℂ) (i : ℕ) : ℂ := z * node L (i+1)

theorem sampled_norm {z : ℂ} (hz : ‖z‖ ≤ ρ) (i : ℕ) :
    ‖sampled L z i‖ ≤ ρ := by sorry

theorem sampled_scale (z : ℝ) (i : ℕ) : sampled L z i = (scale L (i+1) z : ℂ) := by sorry

/-- Signed endpoint quotient sampled on the sine-squared grid of G.1.
Indices start at zero, so i denotes the (i+1)st node. -/
def signedGrid (G Gi : ℕ → Jet ι L) : Jet ι L :=
  ordered (fun i => if (i+1)%2 = 0 then Gi i else G i) (2*L-1)

/-- The two error terms in the proof of Theorem G.1 with explicit constants. -/
def extrapolationError (L : ℕ) (ρ : ℝ) (z : ℂ) (δ : ℝ) : ℝ :=
  (‖z‖ / ρ)^L * (3^(2*L-1)+3) + ((2*L-1 : ℕ) : ℝ) * 6^(2*L-1) * (18*δ)

theorem grid_extrapolation (hL : 0 < L) (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) {a b : PowerSeries (Jet ι L)}
    (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : ∀ j ≤ N, Majorized M j (coeff j (1-a)))
    (hB : ∀ j ≤ N, Majorized M j (coeff j (1-b)))
    (G Gi : ℕ → Jet ι L) (hGi : ∀ i < 2*L-1, G i * Gi i = 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/6)
    (hG : ∀ i < 2*L-1, jetMass ρ (G i -
      eval (N+L*N) (sampled L z i) (a*geometric L b)) ≤ δ) :
    jetMass ρ (signedGrid G Gi - constantCoeff (a*geometric L b)) ≤
      extrapolationError L ρ z δ := by sorry

end FourierSchur.FreeWords

end
end

-- Grid Endpoint Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. A common polynomial at an endpoint of the grid

First evaluate the profile and the Fourier character of each atom.
Collect the coefficients separately at each word length. The largest
degree over the retained lengths is a common truncation index.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Finset PowerSeries
variable {ι : Type*} {N n L : ℕ} {B C r M t : ℝ} {flat : Prop} {f : Field ι}

theorem unit_phase (m : ℤ) (θ : ℝ) : ‖phase m θ‖ = 1 := by sorry

theorem Expansion.coefficients (h : Expansion N B r n flat C f)
    (hr : 0 < r) (ht : t ≤ 1) (θ : ℝ) :
    ∃ (d : ℕ) (a : ℕ → Poly ι), (∀ j, mass (a j)*r^j ≤ C) ∧
      ∀ k ≥ d, ∀ w : ℂ, ∑ j ∈ range (k+1), w^j • a j = f t θ w := by sorry

theorem unweight (hr : 0 < r) (hrM : 1 ≤ r*M) (j n : ℕ) {u : Poly ι}
    (h : mass u*r^j ≤ M^n) : mass u ≤ M^(j+n) := by sorry

theorem endpoint {E : ℕ → Field ι} (hr : 0 < r) (hrM : 1 ≤ r*M) (h0 : E 0 = 1)
    (h : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (ht : t ≤ 1) (θ : ℝ) :
    ∃ (N : ℕ) (a : PowerSeries (Jet ι L)), Bounded N a ∧
      (∀ j ≤ N, Majorized M j (coeff j (1-a))) ∧
      ∀ w : ℂ, FreeWords.eval N w a = cut L (PowerSeries.mk fun n => E n t θ w) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Cutoff Global
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.1. Derivative bounds for globally smooth representatives

Only the interval from −1 to 1 enters the estimates. The restriction of the
extension to [0,1] agrees with the original function and all its one-sided jets.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridCutoff
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {L p : ℕ} {P t : ℝ}

def globalExt (L : ℕ) (P : ℝ) (f : ℝ → E) := GridSeed.globalRep (4*L) (extend L P f)

theorem global_eq (L : ℕ) (P : ℝ) (f : ℝ → E) : EqOn (globalExt L P f) f (Icc 0 1) := by sorry

theorem global_smooth (hP : 0 < P) (hf : ContDiffOn ℝ (4*L:ℕ) f (Icc 0 1)) :
    ContDiff ℝ (4*L:ℕ) (globalExt L P f) := by sorry

theorem global_derivative (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ∈ Icc 0 1)
    (hf : ContDiffOn ℝ (4*L:ℕ) f (Icc 0 1)) :
    iteratedDeriv p (globalExt L P f) t = iteratedDerivWithin p f (Icc 0 1) t := by sorry

theorem global_bound (hL : 4 ≤ L) (hp : p ≤ 4*L) (hP : 0 < P) (ht : t ∈ Icc (-1) 1)
    (hf : ContDiffOn ℝ (4*L:ℕ) f (Icc 0 1))
    (hb : ∀ j ≤ 4*L, ∀ x ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin j f (Icc 0 1) x‖ ≤ P^(j+1)) :
    ‖iteratedDeriv p (globalExt L P f) t‖ ≤ (P*(L:ℝ)^8)^(p+1) := by sorry

end FourierSchur.GridCutoff

end
end

-- Grid Scalar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Taylor solution by inversion of one-step averaging

The forward mean is solved by the truncated Fourier primitive.
Repeated differentiation of the normalized remainder functional
implements χ(hD) and simultaneously bounds the final error.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.GridSymbol

open GridPrimitive FreeWords Finset

variable {ι : Type*} {B C ν r : ℝ} {L n j k d : ℕ} {m : ℤ} {f : ℝ → ℂ}
  {u : Poly ι}

theorem Expansion.sum {α : Type*} {N : ℕ} (s : Finset α) (F : α → Field ι) (D : α → ℝ)
    (h : ∀ i ∈ s, Expansion N B r n True (D i) (F i)) :
    Expansion N B r n True (∑ i ∈ s, D i) (∑ i ∈ s, F i) := by sorry

theorem Params.small' (h : Params L k ν B r) (j : ℕ) :
    24 * (↑(4*L-2*j:ℕ)*B)^2 * r ≤ 1 := by sorry

theorem primitive_expansion (h : Params L k ν B r) (hd : j+d ≤ 2*L)
    (hf : Profile (4*L-2*j) B True C f) (hm : m.natAbs ≤ n) (hu : mass u ≤ 1) :
    Expansion (4*L) B r n True (24*(C*r^j))
      (fun t θ w => (w^j * (phase m θ * partialSum ν m d f w t)) • u) := by sorry

theorem solve_mean (h : Params L k ν B r) (hj : j < 2*L)
    (hf : Profile (4*L-2*j) B True C f) (hm : m.natAbs ≤ n) (hu : mass u ≤ 1) :
    ScalarSolve L k n ν B r (24*(C*r^j)) (C*r^j) u (observe Probe.mean ν k m j f) := by sorry

theorem Params.charge (h : Params L k ν B r) (hc : 0 ≤ C) (j : ℕ) :
    16*(2*(↑(4*L:ℕ)*B)*C*r^(j+k) + (↑(4*L:ℕ)*B)*C*r^(j+k+1)) ≤ C*r^j := by sorry

theorem solve_observation {j : ℕ} {C : ℝ} {f : ℝ → ℂ} (h : Params L k ν B r) (hn : n ≤ L)
    (hm : m.natAbs ≤ n) (hu : mass u ≤ 1) (P : Probe)
    (hf : Profile (4*L-2*j) B True C f) :
    ScalarSolve L k n ν B r (48*(C*r^j)) (4*(C*r^j)) u (observe P ν k m j f) := by sorry

end FourierSchur.GridSymbol

end
end

-- Shear Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.3, modular cells in many complex coordinates -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearCells

open MeasureTheory Finset Grid ShearDisplacement ShearTranslation CellPermutation
open scoped Real

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

abbrev Code (N : ℕ) (I : Type*) := I → ZMod N × ZMod N
abbrev Delta (I : Type*) := I → ℤ × ℤ

def boxC (k : Code N I) : Set (I → ℂ) := Set.univ.pi fun i => {z | inCell (k i) z}

def tile (k : Code N I × Code N I) : Set (Pair I) := boxC k.1 ×ˢ boxC k.2

omit [Fintype I] [DecidableEq I] [NeZero N] in
theorem mem_box {k : Code N I} {z : I → ℂ} : z ∈ boxC k ↔ ∀ i, inCell (k i) (z i) := by sorry

omit [DecidableEq I] [NeZero N] in
theorem measurable_box (k : Code N I) : MeasurableSet (boxC k) := by sorry

omit [NeZero N] in
theorem volume_coordinate (k : ZMod N × ZMod N) :
    volume {z | inCell k z} = ENNReal.ofReal (spacing N) ^ 2 := by sorry

omit [DecidableEq I] [NeZero N] in
theorem volume_box (k : Code N I) :
    volume (boxC k) = (ENNReal.ofReal (spacing N) ^ 2) ^ Fintype.card I := by sorry

omit [DecidableEq I] [NeZero N] in
theorem tile_finite (k : Code N I × Code N I) : volume (tile k) ≠ ⊤ := by sorry

omit [DecidableEq I] in
theorem tile_volume (k : Code N I × Code N I) :
    volume.real (tile k) = ((spacing N ^ 2) ^ Fintype.card I) ^ 2 := by sorry

omit [Fintype I] [DecidableEq I] in
theorem box_unique {k l : Code N I} {z : I → ℂ} (hk : z ∈ boxC k) (hl : z ∈ boxC l) : k = l := by sorry

omit [Fintype I] [DecidableEq I] in
theorem tile_disjoint :
    Pairwise (Function.onFun Disjoint (tile (I := I) (N := N))) := by sorry

def encodeDelta (N : ℕ) (d : Delta I) : Code N I :=
  fun i => ((d i).1, (d i).2)

def liftDelta (h : ℝ) (d : Delta I) : I → ℂ :=
  fun i => Complex.mk ((d i).1 * h) ((d i).2 * h)

def Good (k : Code N I) (d : Delta I) : Prop :=
  ∀ i, signed (k i).1 = signed ((k i).1 + ((d i).1 : ZMod N)) - (d i).1 ∧
    signed (k i).2 = signed ((k i).2 + ((d i).2 : ZMod N)) - (d i).2

theorem translate_cell (h : ℝ) (k d : ℤ) (x : ℝ) :
    x + d * h ∈ cell h (k + d) ↔ x ∈ cell h k := by sorry

omit [Fintype I] [DecidableEq I] [NeZero N] in
theorem good_shift {k : Code N I} {d : Delta I} (hg : Good k d) (z : I → ℂ) :
    z + liftDelta (spacing N) d ∈ boxC (k + encodeDelta N d) ↔ z ∈ boxC k := by sorry

def size (z : I → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

omit [DecidableEq I] in
theorem size_nonneg (z : I → ℂ) : 0 ≤ size z := by sorry

omit [DecidableEq I] in
theorem size_sub (z w : I → ℂ) :
    size (z - w) ≤ 2 * (size z + size w) := by sorry

theorem tail_coordinate (hN : 4 ≤ N) (k : ℤ) (hk : (N:ℝ) / 2 ≤ |(k:ℝ)|)
    {x : ℝ} (hx : x ∈ cell (spacing N) k) : 1 ≤ spacing N * |x| := by sorry

theorem pair_outside (hn : 4 ≤ N) (he : Even N)
    (k : ZMod N) (d : ℤ) {x y : ℝ}
    (hx : x ∈ cell (spacing N) (signed k))
    (hy : y ∈ cell (spacing N) (signed (k + (d:ZMod N))))
    (hb : signed k ≠ signed (k + (d:ZMod N)) - d) :
    1 ≤ spacing N * |x + d * spacing N| ∧ 1 ≤ spacing N * |y - d * spacing N| := by sorry

omit [DecidableEq I] in
theorem bad_outside (hn : 4 ≤ N) (he : Even N) {k : Code N I} {d : Delta I}
    (hb : ¬Good k d) {z w : I → ℂ} (hz : z ∈ boxC k)
    (hw : w ∈ boxC (k + encodeDelta N d)) :
    1 ≤ spacing N ^ 2 * size (z + liftDelta (spacing N) d) ∧
    1 ≤ spacing N ^ 2 * size (w - liftDelta (spacing N) d) := by sorry

def moment (δ : ℝ) (p : Pair I) := δ + size p.1 + size p.2

omit [DecidableEq I] in
theorem size_add (z w : I → ℂ) : size (z + w) ≤ 2 * (size z + size w) := by sorry

omit [DecidableEq I] in
theorem bad_source (hn : 4 ≤ N) (he : Even N) {k : Code N I} {d : Delta I}
    (hb : ¬Good k d) (y : I → ℂ) {δ : ℝ}
    (hd : size (liftDelta (spacing N) d) ≤ 2 * (δ + size y))
    {z w : I → ℂ} (hz : z ∈ boxC k) (hw : w ∈ boxC (k + encodeDelta N d)) :
    1 ≤ 4 * spacing N ^ 2 * moment δ (y,z) ∧
    1 ≤ 4 * spacing N ^ 2 * moment δ (y,w) := by sorry

omit [Fintype I] [DecidableEq I] in
theorem center_in_box (k : Code N I) : position ∘ k ∈ boxC k := by sorry

def realShear (B : (I → ℂ) → I → ℂ) (hB : Measurable B) : Pair I ≃ᵐ Pair I where
  toFun p := (p.1, p.2 + B p.1)
  invFun p := (p.1, p.2 - B p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hB.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hB.comp measurable_fst))

omit [DecidableEq I] in
theorem realShear_volume {B : (I → ℂ) → I → ℂ} (hB : Measurable B) :
    MeasurePreserving (realShear B hB) volume volume := by sorry

def permute (d : Code N I → Delta I) : Equiv.Perm (Code N I × Code N I) :=
  Grid.shear fun k => encodeDelta N (d k)

omit [DecidableEq I] in
theorem cell_dichotomy (hn : 4 ≤ N) (he : Even N)
    (d : Code N I → Delta I) {B : (I → ℂ) → I → ℂ} (hB : Measurable B)
    (ht : ∀ k, ∀ y ∈ boxC k, B y = liftDelta (spacing N) (d k)) {δ : ℝ}
    (hd : ∀ y, size (B y) ≤ 2 * (δ + size y)) (p : Code N I × Code N I) :
    (realShear B hB) ⁻¹' tile (permute d p) = tile p ∨
      ((∀ x ∈ tile p, 1 ≤ 4 * spacing N ^ 2 * moment δ x) ∧
       (∀ x ∈ tile (permute d p), 1 ≤ 4 * spacing N ^ 2 * moment δ x)) := by sorry

def amplitude (k : Code N I × Code N I) (f : Pair I → ℂ) :=
  sample ((spacing N ^ 2) ^ Fintype.card I) (tile k) f

theorem finite_bound (hn : 4 ≤ N) (he : Even N)
    (d : Code N I → Delta I) {B : (I → ℂ) → I → ℂ} (hB : Measurable B)
    (ht : ∀ k, ∀ y ∈ boxC k, B y = liftDelta (spacing N) (d k)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ y, size (B y) ≤ 2 * (δ + size y))
    {f g : Pair I → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hf' : Integrable (weighted (moment δ) f)) (hg' : Integrable (weighted (moment δ) g)) :
    ∑ p, ‖amplitude (permute d p) f - amplitude p g‖ ^ 2 ≤
    (∫ x, energy (f ∘ realShear B hB - g) x) + 2 * (4 * spacing N ^ 2) *
      ((∫ x, weighted (moment δ) f x) + ∫ x, weighted (moment δ) g x) := by sorry

open scoped Classical in
def extend (d : Code N I → Delta I) (A : (I → ℂ) → I → ℂ) (y : I → ℂ) : I → ℂ :=
  A y + ∑ k, (boxC k).indicator (fun w => liftDelta (spacing N) (d k) - A w) y

theorem extend_cell (d : Code N I → Delta I) (A : (I → ℂ) → I → ℂ)
    (k : Code N I) {y : I → ℂ} (hy : y ∈ boxC k) :
    extend d A y = liftDelta (spacing N) (d k) := by sorry

theorem extend_measurable (d : Code N I → Delta I)
    {A : (I → ℂ) → I → ℂ} (ha : Measurable A) : Measurable (extend d A) := by sorry

theorem extend_bound (d : Code N I → Delta I) {A : (I → ℂ) → I → ℂ}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ k, ∀ y ∈ boxC k, size (liftDelta (spacing N) (d k) - A y) ≤ δ)
    (y : I → ℂ) : size (extend d A y - A y) ≤ δ := by sorry

end FourierSchur.ShearCells

end
end

-- Grid Deficit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Norm deficit for the occupation state on the finite grid, Appendix E.1. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset
open scoped Real
namespace FourierSchur.GridDeficit
open FourierSchur.Grid FourierSchur.GridWindow FourierSchur.GridAverages
open FourierSchur.GridVariance FourierSchur.GridGaussian FourierSchur.WaveDerivative

def square (m : ℕ) (h : ℝ) : Set (ℝ × ℝ) :=
  ⋃ ij ∈ (univ : Finset (Fin (2*m) × Fin (2*m))), rectangle m h ij.1 ij.2

theorem square_measurable (m : ℕ) (h : ℝ) : MeasurableSet (square m h) := by sorry

theorem square_exterior (m : ℕ) {h : ℝ} (hh : 0 < h) {p : ℝ × ℝ} (hp : p ∉ square m h) :
    ((m:ℝ) * h)^2 ≤ p.1^2 + p.2^2 := by sorry

theorem plane_integrable (u : ℕ) : Integrable (fun p => ‖wave u p‖^2) := by sorry

theorem discarded_mass (m u : ℕ) {h : ℝ} (hh : 0 < h) (hπ : (m:ℝ)*h = π/h) :
    (∫ p in (square m h)ᶜ, ‖wave u p‖^2) ≤ h^2 * ((u:ℝ)+1) := by sorry

theorem inside_mass (m u : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ p in square m h, ‖wave u p‖^2) ≤
      (∑ ij : Fin (2*m) × Fin (2*m), ‖planeSample u m h ij.1 ij.2‖^2) +
      32*h^2 * ((u:ℝ)+1) := by sorry

theorem plane_contraction (N m u : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ ij : Fin N × Fin N, ‖planeSample u m h ij.1 ij.2‖^2) ≤ 1 := by sorry

theorem plane_deficit (m u : ℕ) {h : ℝ} (hh : 0 < h) (hπ : (m:ℝ)*h = π/h) :
    |1 - Real.sqrt (∑ ij : Fin (2*m) × Fin (2*m), ‖planeSample u m h ij.1 ij.2‖^2)| ≤
      40*h^2*((u:ℝ)+1) := by sorry

end FourierSchur.GridDeficit

end
end

-- Design Walk Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. The balanced tensor representation and its matrix elements -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignWalk
open Haar (Word balanced power)
open scoped InnerProductSpace Matrix.Norms.L2Operator Classical

abbrev Ind (t d : ℕ) := Word t d × Word t d
abbrev Space (t d : ℕ) := EuclideanSpace ℂ (Ind t d)

def matrixEquiv (J : Type) [Fintype J] [DecidableEq J] :
    unitary (Matrix J J ℂ) ≃* (EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) :=
  let e := Matrix.toEuclideanCLM (n:=J) (𝕜:=ℂ)
  let m : Matrix J J ℂ ≃⋆* (EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul' := map_mul e
      map_star' := map_star e }
  (Unitary.mapEquiv m).toMulEquiv.trans Unitary.linearIsometryEquiv

variable {t d : ℕ}

def matrix (t : ℕ) (U : Haar.Group d) : Matrix (Ind t d) (Ind t d) ℂ :=
  Matrix.of fun i j => balanced i.1 i.2 j.1 j.2 U

theorem matrix_one (t d : ℕ) : matrix t (1 : Haar.Group d) = 1 := by sorry

theorem matrix_mul (t : ℕ) (U V : Haar.Group d) :
    matrix t (U*V) = matrix t U * matrix t V := by sorry

theorem matrix_inv (t : ℕ) (U : Haar.Group d) :
    matrix t U⁻¹ = star (matrix t U) := by sorry

theorem matrix_unitary (t : ℕ) (U : Haar.Group d) :
    matrix t U ∈ unitary (Matrix (Ind t d) (Ind t d) ℂ) := by sorry

def matrixRep (t d : ℕ) : Haar.Group d →* unitary (Matrix (Ind t d) (Ind t d) ℂ) where
  toFun U := ⟨matrix t U,matrix_unitary _ _⟩
  map_one' := Subtype.ext (matrix_one _ _)
  map_mul' _ _ := Subtype.ext (matrix_mul _ _ _)

def rep (t d : ℕ) : Haar.Group d →* (Space t d ≃ₗᵢ[ℂ] Space t d) :=
  (matrixEquiv (Ind t d)).toMonoidHom.comp (matrixRep t d)

theorem rep_apply (U : Haar.Group d) (x : Space t d) (i : Ind t d) :
    rep t d U x i = ∑ j, balanced i.1 i.2 j.1 j.2 U * x j := by sorry

def basis (i : Ind t d) : Space t d := EuclideanSpace.single i 1

theorem norm_basis (i : Ind t d) : ‖basis i‖ = 1 := by sorry

theorem coeff (U : Haar.Group d) (i j : Ind t d) :
    ⟪basis i,rep t d U (basis j)⟫_ℂ = balanced i.1 i.2 j.1 j.2 U := by sorry

end FourierSchur.DesignWalk

end
end
