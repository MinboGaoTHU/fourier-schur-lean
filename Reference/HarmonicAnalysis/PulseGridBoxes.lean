import Reference.HarmonicAnalysis.HermiteState
import Mathlib.MeasureTheory.Integral.Pi
import Reference.HarmonicAnalysis.Oscillator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Matrix.Block
import Reference.HarmonicAnalysis.HaarBound
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Reference.HarmonicAnalysis.HaarPolyWeight

-- Pulse Grid Boxes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem cube_measurable (z : M → ZMod N) : MeasurableSet (cube z) := by sorry

theorem cube_measure (z : M → ZMod N) :
    volume (cube z) = ENNReal.ofReal (spacing N ^ Fintype.card M) := by sorry

theorem cube_volume (z : M → ZMod N) :
    volume.real (cube z) = spacing N ^ Fintype.card M := by sorry

omit [Fintype M] in
theorem cube_disjoint {z w : M → ZMod N} (h : z ≠ w) : Disjoint (cube z) (cube w) := by sorry

def average (f : (M → ℝ) → V) (z : M → ZMod N) : V :=
  ((√(spacing N))⁻¹)^Fintype.card M • ∫ x in cube z, f x

omit [NeZero N] in
theorem avg_ae {f g : (M → ℝ) → V} (he : f =ᵐ[volume] g) (z : M → ZMod N) :
    average f z = average g z := by sorry

omit [InnerProductSpace ℂ V] in
theorem on_cube {f : (M → ℝ) → V} (hf : MemLp f 2 volume) (z : M → ZMod N) :
    IntegrableOn f (cube z) := by sorry

theorem cube_bound {f : (M → ℝ) → V} (hf : MemLp f 2 volume) (z : M → ZMod N) :
    ‖average f z‖^2 ≤ ∫ x in cube z, ‖f x‖^2 := by sorry

def averages (N : ℕ) [NeZero N] (f : (M → ℝ) → V) : SamplesOn M N V :=
  WithLp.toLp 2 (average f)

variable [DecidableEq M]

theorem averages_bound (N : ℕ) [NeZero N] {f : (M → ℝ) → V} (hf : MemLp f 2 volume) :
    ‖averages N f‖^2 ≤ ∫ x, ‖f x‖^2 := by sorry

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

theorem field_energy (u : Field M V) : (∫ x, ‖u x‖^2) = ‖u‖^2 := by sorry

theorem box_bound (N : ℕ) [NeZero N] (u : Field M V) : ‖boxLinear M N V u‖ ≤ ‖u‖ := by sorry

def boxE (M : Type) [Fintype M] [DecidableEq M] (N : ℕ) [NeZero N]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    Field M V →L[ℂ] SamplesOn M N V :=
  (boxLinear M N V).mkContinuous 1 (by intro u; rw [one_mul]; exact box_bound N u)

theorem boxE_apply (N : ℕ) [NeZero N] (u : Field M V)
    {f : (M → ℝ) → V} (he : ⇑u =ᵐ[volume] f) (z : M → ZMod N) :
    boxE M N V u z = average f z := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Hermite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem GaussianSpan.smooth {f : ℝ → V} (hf : GaussianSpan f) : ContDiff ℝ ∞ f := by sorry

theorem GaussianSpan.slope {f : ℝ → V} (hf : GaussianSpan f) : GaussianSpan (deriv f) := by sorry

theorem gaussian_decay (k : ℕ) (x : ℝ) :
    |x|^k * |gaussian x| ≤ k.factorial * (Real.exp 1 * Real.pi ^ (-(1:ℝ)/4)) := by sorry

theorem GaussianSpan.bound {f : ℝ → V} (hf : GaussianSpan f) (k : ℕ) :
    ∃ C : ℝ, ∀ x, ‖x‖^k * ‖f x‖ ≤ C := by sorry

def GaussianSpan.schwartz {f : ℝ → V} (hf : GaussianSpan f) : 𝓢(ℝ,V) where
  toFun := f
  smooth' := hf.smooth
  decay' k n := by
    have h : GaussianSpan (iteratedDeriv n f) := by
      induction n with
      | zero => simpa using hf
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.slope
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h.bound k

theorem wave_span (n : ℕ) (v : V) : GaussianSpan (fun x => wave n x • v) := by sorry

def level (n : ℕ) (v : V) : 𝓢(ℝ,V) := (wave_span n v).schwartz

theorem level_apply (n : ℕ) (v : V) (x : ℝ) : level n v x = wave n x • v := by sorry

end FourierSchur.PulseGrid

end
end

-- Haar Final Trace Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖A x‖^2 ≤ ‖x‖ * ‖A (A x)‖ := by sorry

theorem lower_step (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    {x : U} (hx : M * ‖x‖ ≤ ‖A x‖) : M * ‖A x‖ ≤ ‖A (A x)‖ := by sorry

theorem lower_power (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    {x : U} (hm : 0 ≤ M) (hx : M * ‖x‖ ≤ ‖A x‖) (L : ℕ) :
    M^L * ‖x‖ ≤ ‖(A^L) x‖ := by sorry

theorem power_pair (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    (L : ℕ) (x y : U) : ⟪(A^L) x,y⟫_ℂ = ⟪x,(A^L) y⟫_ℂ := by sorry

theorem square_moment (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    (L : ℕ) (x : U) : ‖(A^L) x‖^2 = (⟪x,(A^(2*L)) x⟫_ℂ).re := by sorry

theorem moment_of_diagonal (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ)
    {x : U} (hm : 0 ≤ M) (hx : M * ‖x‖^2 ≤ ‖⟪x,A x⟫_ℂ‖) (L : ℕ) :
    M^(2*L) * ‖x‖^2 ≤ (⟪x,(A^(2*L)) x⟫_ℂ).re := by sorry

variable [Fintype I] [DecidableEq I] {Y : Mat I U}

/-- Entrywise symmetry on the same invariant domain. -/
def Paired (Y : Mat I U) : Prop :=
  ∀ i j x y, ⟪Y i j x,y⟫_ℂ = ⟪x,Y j i y⟫_ℂ

theorem Paired.action (hy : Paired Y) (x y : Multi I U) :
    ⟪act Y x,y⟫_ℂ = ⟪x,act Y y⟫_ℂ := by sorry

def column (i : I) (x : U) : Multi I U :=
  WithLp.toLp 2 fun j => if j = i then x else 0

omit [InnerProductSpace ℂ U] in
theorem column_norm (i : I) (x : U) : ‖column i x‖ = ‖x‖ := by sorry

theorem column_inner (Y : Mat I U) (i : I) (x : U) :
    ⟪column i x,act Y (column i x)⟫_ℂ = ⟪x,Y i i x⟫_ℂ := by sorry

theorem Paired.diagonal (hy : Paired Y) (L : ℕ) (i : I) (x : U) :
    0 ≤ (⟪x,(Y^(2*L)) i i x⟫_ℂ).re := by sorry

theorem Paired.trace_lower (hy : Paired Y) (L : ℕ) (i : I) {x : U}
    (hm : 0 ≤ M) (hx : M * ‖x‖^2 ≤ ‖⟪x,Y i i x⟫_ℂ‖) :
    M^(2*L) * ‖x‖^2 ≤ (⟪x,(Y^(2*L)).trace x⟫_ℂ).re := by sorry

theorem Paired.average_lower (hy : Paired Y) (L : ℕ) {x : U} {S : Finset I}
    (hs : S.Nonempty) (hm : 0 ≤ M)
    (hx : S.card * (M * ‖x‖^2) ≤ ‖⟪x,(∑ i ∈ S, Y i i) x⟫_ℂ‖) :
    M^(2*L) * ‖x‖^2 ≤ (⟪x,(Y^(2*L)).trace x⟫_ℂ).re := by sorry

/-- The absolute value covers the ordinary and contragredient actions.
An entire group may be used, or just one highest-weight coordinate. -/
theorem Paired.sector_lower (hy : Paired Y) (L : ℕ) {x : U} {S : Finset I}
    (hs : S.Nonempty) (hm : 0 ≤ M) {z : ℂ} (hz : S.card * M ≤ ‖z‖)
    (hx : (∑ i ∈ S, Y i i) x = z • x) :
    M^(2*L) * ‖x‖^2 ≤ (⟪x,(Y^(2*L)).trace x⟫_ℂ).re := by sorry

theorem lower_norm {x y : U} {b : ℝ}
    (hf : b * ‖x‖^2 ≤ (⟪x,y⟫_ℂ).re) : b * ‖x‖ ≤ ‖y‖ := by sorry

theorem Paired.sector_norm (hy : Paired Y) (L : ℕ) {x : U} {S : Finset I}
    (hs : S.Nonempty) (hm : 0 ≤ M) {z : ℂ} (hz : S.card * M ≤ ‖z‖)
    (hx : (∑ i ∈ S, Y i i) x = z • x) :
    M^(2*L) * ‖x‖ ≤ ‖(Y^(2*L)).trace x‖ := by sorry

theorem Paired.projected_bound (hy : Paired Y) (L : ℕ) {x : U} {S : Finset I}
    (hs : S.Nonempty) (hm : 0 ≤ M) {z : ℂ} (hz : S.card * M ≤ ‖z‖)
    (P : Module.End ℂ U) (hc : ∀ y, ‖P y‖ ≤ ‖y‖) (hp : Commute P (Y^(2*L)).trace)
    (hx : (∑ i ∈ S, Y i i) (P x) = z • P x) :
    M^(2*L) * ‖P x‖ ≤ ‖(Y^(2*L)).trace x‖ := by sorry

end FourierSchur.HaarTail

end
end

-- Pulse Grid Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem join_self (m : M) {B : Type} (x : B) (u : Off m → B) : join m x u m = x := by sorry

omit [Fintype M] in
theorem join_off (m : M) {B : Type} (x : B) (u : Off m → B) (i : Off m) :
    join m x u i = u i := by sorry

theorem prod_single {A : Type*} [CommMonoid A] (m : M) (f : M → A) :
    ∏ i, f i = f m * ∏ i : Off m, f i := by sorry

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
      s m ×ˢ (Set.univ.pi fun i : Off m => s i) := by sorry

theorem join_preserving (m : M) :
    MeasurePreserving (splitPoint m).symm (volume.prod volume) volume := by sorry

theorem average_split [CompleteSpace V] (m : M) (z : M → ZMod N)
    {f : (M → ℝ) → V} (hf : MemLp f 2 volume) :
    average f z = encode (spacing N)
      (fun x => average (fun u => f (join m x u)) (fun i : Off m => z i)) (signed (z m)) := by sorry

end FourierSchur.PulseGrid

end
end

-- Pulse Grid Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    radianFourier V (level 0 v) 0 = (π ^ (-(1:ℝ)/4)) • v := by sorry

theorem radian_vacuum (v : V) : radianFourier V (level 0 v) = level 0 v := by sorry

omit [CompleteSpace V] in
theorem ladder (n : ℕ) (v : V) :
    ((√2 * √((n:ℝ)+1):ℝ) : ℂ) • level (n+1) v =
      coordinate (level n v) - derivCLM ℂ V (level n v) := by sorry

theorem radian_level (n : ℕ) (v : V) :
    radianFourier V (level n v) = (-Complex.I)^n • level n v := by sorry

end FourierSchur.PulseGrid

end
end

-- Fock Coordinate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    readout x q (basis (y,n)) = if x = y then ∏ i, (wave (n i) (q i) : ℂ) else 0 := by sorry

/-- The zero occupation wavefunction is the product Gaussian of §7.1. -/
theorem vacuum_wave (x : X) (q : M → ℝ) :
    readout x q (basis (x,0)) =
      ∏ i, ((Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(q i ^ 2)/2) : ℝ) : ℂ) := by sorry

variable [DecidableEq M]

def rest (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) : ℂ :=
  if x = y then ∏ i ∈ Finset.univ.erase m, (wave (n i) (q i) : ℂ) else 0

theorem separate (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) (t : ℝ) (l : ℕ) :
    readout x (Function.update q m t) (basis (y,Function.update n m l)) =
      (wave l t : ℂ) * rest x y q n m := by sorry

theorem separate_mode (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) (t : ℝ) :
    readout x (Function.update q m t) (basis (y,n)) =
      (wave (n m) t : ℂ) * rest x y q n m := by sorry

theorem separate_level (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) (l : ℕ) :
    readout x q (basis (y,Function.update n m l)) =
      (wave l (q m) : ℂ) * rest x y q n m := by sorry

theorem position_basis (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) :
    readout x q (act (position m) (basis (y,n))) = (q m : ℂ) * readout x q (basis (y,n)) := by sorry

theorem momentum_basis (x y : X) (q : M → ℝ) (n : M → ℕ) (m : M) :
    HasDerivAt (fun t => readout x (Function.update q m t) (basis (y,n)))
      (Complex.I * readout x q (act (momentum m) (basis (y,n)))) (q m) := by sorry

theorem position_action (x : X) (q : M → ℝ) (v : Vec (Joint X M)) (m : M) :
    readout x q (act (position m) v) = (q m : ℂ) * readout x q v := by sorry

theorem partial_derivative (x : X) (q : M → ℝ) (v : Vec (Joint X M)) (m : M) :
    HasDerivAt (fun t => readout x (Function.update q m t) v)
      (Complex.I * readout x q (act (momentum m) v)) (q m) := by sorry

theorem momentum_action (x : X) (q : M → ℝ) (v : Vec (Joint X M)) (m : M) :
    readout x q (act (momentum m) v) =
      -Complex.I * deriv (fun t => readout x (Function.update q m t) v) (q m) := by sorry

end FourierSchur.FockCoordinate

end
end

-- Fock Coupling
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem walsh_modulus (u v : Fin g) : star (walsh u v) * walsh u v = (g : ℂ)⁻¹ := by sorry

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
    Commute (star (first S u k) * first S i l) (second S m v) := by sorry

theorem independent_entries (S : Type*) (g r : ℕ) :
    Independent (upper (g := g) (r := r) S) (lower S) := by sorry

theorem incoming_fixed (S : Type*) (g r : ℕ) :
    P S (Letters g r) (Occupation g r) * incoming S g r = incoming S g r := by sorry

theorem incoming_embed (v : WordSpace S (Letters g r)) :
    act (incoming S g r) (embed (0 : Occupation g r) v) = embed (0 : Occupation g r) v := by sorry

theorem projector_entry (S : Type*) (e : Entry g r) :
    Commute (P S (Letters g r) (Occupation g r)) (circular r e) := by sorry

theorem projector_upper (S : Type*) (u v : Letters g r) :
    Commute (P S (Letters g r) (Occupation g r)) (upper S u v) := by sorry

theorem projector_lower (S : Type*) (u v : Letters g r) :
    Commute (P S (Letters g r) (Occupation g r)) (lower S u v) := by sorry

variable [DecidableEq S]

theorem word_entry (a : S) (u v : Letters g r ⊕ Letters g r) (e : Entry g r) :
    Commute (wordSite (Occupation g r) a u v) (circular r e) := by sorry

theorem word_upper (a : S) (u v : Letters g r ⊕ Letters g r) (i j : Letters g r) :
    Commute (wordSite (Occupation g r) a u v) (upper S i j) := by sorry

theorem word_lower (a : S) (u v : Letters g r ⊕ Letters g r) (i j : Letters g r) :
    Commute (wordSite (Occupation g r) a u v) (lower S i j) := by sorry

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
      (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl) * incoming S g r) := by sorry

omit [DecidableEq S] in
theorem concrete_action (hr : r ≠ 0) (A B : Units S g r)
    (ha : InputBlock A (upper S) (lower S) (P S (Letters g r) (Occupation g r)))
    (hb : InputBlock B (upper S) (lower S) (P S (Letters g r) (Occupation g r)))
    (hab : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
    (v : WordSpace S (Letters g r)) :
    act (interaction A B) (embed (0 : Occupation g r) v) = ((g : ℂ) * r)⁻¹ •
      act (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
        (embed (0 : Occupation g r) v) := by sorry

theorem ordinary_block (s : Finset S) (g r : ℕ) :
    InputBlock (wordUnits (Occupation g r) s) (upper S) (lower S)
      (P S (Letters g r) (Occupation g r)) := by sorry

theorem contragredient_block (s : Finset S) (g r : ℕ) :
    InputBlock (dual (wordUnits (Occupation g r) s)) (upper S) (lower S)
      (P S (Letters g r) (Occupation g r)) := by sorry

/-- Equation (7.5), defining action on both words. -/
theorem fourfold_swap (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t)
    (v : WordSpace S (Letters g r)) :
    act (interaction (wordUnits (Occupation g r) s) (wordUnits (Occupation g r) t))
        (embed (0 : Occupation g r) v) =
      embed (0 : Occupation g r) (((g : ℂ) * r)⁻¹ • (swapSum (units s) (units t) v)) := by sorry

/-- Equation (7.5), contragredient action on the second word. -/
theorem fourfold_contraction (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t)
    (v : WordSpace S (Letters g r)) :
    act (interaction (wordUnits (Occupation g r) s) (dual (wordUnits (Occupation g r) t)))
        (embed (0 : Occupation g r) v) =
      embed (0 : Occupation g r) (((g : ℂ) * r)⁻¹ • (-(contractSum (units s) (units t) v))) := by sorry

end FourierSchur.FockCoupling

end
end

-- Fock Faithful
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pairing (c • basis x) v = star c * v x := by sorry

variable [Fintype M] [DecidableEq M]

omit [Fintype M] in
theorem lowered (m : M) (v : Vec (Joint X M)) (x : X) (n : M → ℕ) :
    act (star (create m)) v (x,n) =
      (↑(√((n m : ℝ)+1)) : ℂ) * v (x,up m n) := by sorry

omit [Fintype M] in
theorem lowering_operator (m : M) :
    star (create (X := X) m) = normFactor 1 • (position m + Complex.I • momentum m) := by sorry

theorem lowering_zero (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0) (m : M)
    (x : X) (q : M → ℝ) : readout x q (act (star (create m)) v) = 0 := by sorry

omit [DecidableEq M] in
theorem vacuum_nonzero (q : M → ℝ) : (∏ i, (wave 0 (q i) : ℂ)) ≠ 0 := by sorry

omit [DecidableEq M] in
theorem ground_detect (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0)
    (h : ∀ x n, n ≠ 0 → v (x,n) = 0) : v = 0 := by sorry

theorem ground (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0)
    (h : ∀ m, act (star (create m)) v = 0) : v = 0 := by sorry

theorem occupation_up (m : M) (n : M → ℕ) :
    (∑ i, up m n i) = (∑ i, n i) + 1 := by sorry

omit [DecidableEq M] in
theorem injective_deg (N : ℕ) (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0)
    (hN : ∀ x n, N < ∑ i, n i → v (x,n) = 0) : v = 0 := by sorry

omit [DecidableEq M] in
theorem faithful (v : Vec (Joint X M)) (hv : ∀ x q, readout x q v = 0) : v = 0 := by sorry

omit [DecidableEq M] in
theorem readout_ext (v w : Vec (Joint X M)) (h : ∀ x q, readout x q v = readout x q w) :
    v = w := by sorry

end FourierSchur.FockFaithful

end
end

-- Fock Inner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Integrable (productWave n m) := by sorry

theorem product_inner
    (ho : ∀ n m, (∫ x, wave n x * wave m x) = if n = m then 1 else 0)
    (n m : M → ℕ) : (∫ q, productWave n m q) = if n = m then 1 else 0 := by sorry

theorem basis_product (x : X) (z w : Joint X M) (q : M → ℝ) :
    star (readout x q (basis z)) * readout x q (basis w) =
      if x = z.1 ∧ x = w.1 then (productWave z.2 w.2 q : ℂ) else 0 := by sorry

theorem basis_integrable
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x)) (x : X) (z w : Joint X M) :
    Integrable (fun q => star (readout x q (basis z)) * readout x q (basis w)) := by sorry

theorem basis_inner
    (ho : ∀ n m, (∫ x, wave n x * wave m x) = if n = m then 1 else 0)
    (x : X) (z w : Joint X M) :
    (∫ q, star (readout x q (basis z)) * readout x q (basis w)) =
      if x = z.1 ∧ z = w then 1 else 0 := by sorry

theorem expand_readout (x : X) (v : Vec (Joint X M)) (q : M → ℝ) :
    readout x q v = ∑ z ∈ v.support, v z * readout x q (basis z) := by sorry

theorem column_integrable
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x))
    (x : X) (z : Joint X M) (w : Vec (Joint X M)) :
    Integrable (fun q => star (readout x q (basis z)) * readout x q w) := by sorry

theorem column_inner
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x))
    (ho : ∀ n m, (∫ x, wave n x * wave m x) = if n = m then 1 else 0)
    (x : X) (z : Joint X M) (w : Vec (Joint X M)) :
    (∫ q, star (readout x q (basis z)) * readout x q w) =
      if x = z.1 then w z else 0 := by sorry

theorem joint_inner [Fintype X]
    (hi : ∀ n m, Integrable (fun x => wave n x * wave m x))
    (ho : ∀ n m, (∫ x, wave n x * wave m x) = if n = m then 1 else 0)
    (v w : Vec (Joint X M)) :
    (∑ x, ∫ q, star (readout x q v) * readout x q w) = pairing v w := by sorry

open FourierSchur.HermiteIntegral FourierSchur.FockDomain

theorem integrable_coordinates (x : X) (v w : Vec (Joint X M)) :
    Integrable (fun q => star (readout x q v) * readout x q w) := by sorry

theorem coordinate_isometry [Fintype X] (v w : Vec (Joint X M)) :
    (∑ x, ∫ q, star (readout x q v) * readout x q w) = inner ℂ (inclusion _ v) (inclusion _ w) := by sorry

theorem coordinate_adjoint [Fintype X] (a : Op (Joint X M)) (v w : Vec (Joint X M)) :
    (∑ x, ∫ q, star (readout x q (act a v)) * readout x q w) =
      ∑ x, ∫ q, star (readout x q v) * readout x q (act (star a) w) := by sorry

end FourierSchur.FockInner

end
end

-- Fock Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    W R g r * Matrix.of (local₂ G) = Matrix.of (lowerBlock walsh G) := by sorry

end Blocks

section Transform
variable [Ring R] [StarRing R] [Fintype I]

def change (M X : Matrix I I R) : Matrix I I R := Mᴴ * X * M

theorem change_add (M X Y : Matrix I I R) :
    change M (X + Y) = change M X + change M Y := by sorry

theorem change_star (M X : Matrix I I R) :
    change M Xᴴ = (change M X)ᴴ := by sorry

theorem M₁_unitary (R : Type*) [Ring R] [StarRing R] (g r : ℕ) :
    (M₁ R g r)ᴴ * M₁ R g r = 1 ∧ M₁ R g r * (M₁ R g r)ᴴ = 1 := by sorry

theorem change₁ (F : Letters g r → Fin r → R) :
    change (M₁ R g r) (raw₁ F) = up (upperBlock F) := by sorry

variable [Algebra ℂ R]

theorem change₂ (G : Fin r → Letters g r → R) :
    change (M₂ R g r) (raw₂ G) = down (lowerBlock walsh G) := by sorry

theorem change_smul (M X : Matrix I I R) (c : ℂ) :
    change M (c • X) = c • change M X := by sorry

def phase (c : ℂ) (X : Matrix I I R) : Matrix I I R := c • X + (c • X)ᴴ

theorem change_phase (M X : Matrix I I R) (c : ℂ) :
    change M (phase c X) = phase c (change M X) := by sorry

theorem phase₁ (F : Letters g r → Fin r → R) (c : ℂ) :
    change (M₁ R g r) (phase c (raw₁ F)) =
      c • up (upperBlock F) + (c • up (upperBlock F))ᴴ := by sorry

theorem phase₂ (G : Fin r → Letters g r → R) (c : ℂ) :
    change (M₂ R g r) (phase c (raw₂ G)) =
      c • down (lowerBlock walsh G) + (c • down (lowerBlock walsh G))ᴴ := by sorry

end Transform

section Pairing
variable [Ring R] [Fintype I]

theorem J_up (A : I ⊕ I → I ⊕ I → R) (F : I → I → R) :
    J A (up F) = J (block A Sum.inl Sum.inr) F := by sorry

theorem J_down (A : I ⊕ I → I ⊕ I → R) (F : I → I → R) :
    J A (down F) = J (block A Sum.inr Sum.inl) F := by sorry

omit [Fintype I] in
theorem independent_up {A : I ⊕ I → I ⊕ I → R} {F : I → I → R}
    (hf : ∀ i j k l, Commute (A i j) (F k l)) : Independent A (up F) := by sorry

omit [Fintype I] in
theorem independent_down {A : I ⊕ I → I ⊕ I → R} {F : I → I → R}
    (hf : ∀ i j k l, Commute (A i j) (F k l)) : Independent A (down F) := by sorry

theorem J_add (A : I → I → R) (X Y : Matrix I I R) :
    J A (X + Y) = J A X + J A Y := by sorry

variable [Algebra ℂ R]

theorem J_smul (A : I → I → R) (X : Matrix I I R) (c : ℂ) :
    J A (c • X) = c • J A X := by sorry

variable [StarRing R]

omit [Algebra ℂ R] in
theorem J_star {A : I → I → R} {X : Matrix I I R}
    (ha : AdjointUnits A) (hx : Independent A X) :
    J A Xᴴ = star (J A X) := by sorry

theorem J_phase {A : I → I → R} {X : Matrix I I R}
    (ha : AdjointUnits A) (hx : Independent A X) (c : ℂ) :
    J A (phase c X) = c • J A X + star (c • J A X) := by sorry

theorem pulse_up {A : I ⊕ I → I ⊕ I → R} (X : I → I → R)
    (hx : ∀ i j k l, Commute (A i j) (X k l)) (ha : AdjointUnits A) (c : ℂ) :
    (-Complex.I) • J A (c • up X + (c • up X)ᴴ) =
      fieldPulse c (J (block A Sum.inl Sum.inr) X) := by sorry

theorem pulse_down {A : I ⊕ I → I ⊕ I → R} (X : I → I → R)
    (hx : ∀ i j k l, Commute (A i j) (X k l)) (ha : AdjointUnits A) (c : ℂ) :
    (-Complex.I) • J A (c • down X + (c • down X)ᴴ) =
      fieldPulse c (J (block A Sum.inr Sum.inl) X) := by sorry

theorem pulse₁ {A : Alphabet g r → Alphabet g r → R} (F : Letters g r → Fin r → R)
    (hf : ∀ i j k l, Commute (A i j) (upperBlock F k l)) (ha : AdjointUnits A) (c : ℂ) :
    (-Complex.I) • J A (change (M₁ R g r) (phase c (raw₁ F))) =
      fieldPulse c (J (block A Sum.inl Sum.inr) (upperBlock F)) := by sorry

theorem pulse₂ {A : Alphabet g r → Alphabet g r → R} (G : Fin r → Letters g r → R)
    (hg : ∀ i j k l, Commute (A i j) (lowerBlock walsh G k l)) (ha : AdjointUnits A) (c : ℂ) :
    (-Complex.I) • J A (change (M₂ R g r) (phase c (raw₂ G))) =
      fieldPulse c (J (block A Sum.inr Sum.inl) (lowerBlock walsh G)) := by sorry

end Pairing

end FourierSchur.FockBasis

end
end

-- Pulse Coordinate Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    rotor q n * star (rotor q n) = 1 := by sorry

def turn (q : Bool) : Op (Joint Unit M) :=
  ⟨columns (fun z => rotor q z.2 • basis z),
   columns (fun z => star (rotor q z.2) • basis z), by
    intro x y
    rw [columns_basis,columns_basis]
    by_cases h : x = y
    · subst y; simp [basis]
    · simp [basis,h,Ne.symm h]⟩

theorem turn_basis (q : Bool) (z : Joint Unit M) :
    act (turn q) (basis z) = rotor q z.2 • basis z := by sorry

theorem turn_cancel (q : Bool) :
    star (turn (M:=M) q) * turn q = 1 := by sorry

def eval (q : Bool) (u : M → ℝ) : Vec (Joint Unit M) →ₗ[ℂ] ℂ :=
  (readout () u).comp (act (turn q))

theorem eval_vacuum (q : Bool) (u : M → ℝ) :
    eval q u (basis ((),0)) = ∏ i, (HermiteState.gaussian (u i) : ℂ) := by sorry

theorem eval_continuous (q : Bool) (v : Vec (Joint Unit M)) :
    Continuous (fun u => eval q u v) := by sorry

theorem eval_inner (q : Bool) (v w : Vec (Joint Unit M)) :
    (∫ u, star (eval q u v) * eval q u w) =
      inner ℂ (FockDomain.inclusion _ v) (FockDomain.inclusion _ w) := by sorry

variable [DecidableEq M]

theorem rotor_up (m : M) (n : M → ℕ) :
    rotor true (up m n) = rotor true n * (-Complex.I) := by sorry

theorem rotor_down (m : M) (n : M → ℕ) (hn : n m ≠ 0) :
    rotor true (down m n) = rotor true n * Complex.I := by sorry

theorem turn_Q (q : Bool) (m : M) :
    turn q * Q (X:=Unit) q m = position m * turn q := by sorry

theorem eval_Q (q : Bool) (u : M → ℝ) (m : M) (v : Vec (Joint Unit M)) :
    eval q u (act (Q q m) v) = (u m : ℂ) * eval q u v := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Fock Walsh
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unitarity of the explicit Walsh change of basis in (7.4)
For g a power of two, a single-bit translation pairs cancelling terms
of the inner product of any two distinct Walsh rows. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockWalsh
open FourierSchur.Collective FourierSchur.FockCoupling FourierSchur.FockBasis
open scoped Matrix

variable {g b j : ℕ}

theorem walsh_real (x y : Fin g) : star (walsh x y) = walsh x y := by sorry

theorem walsh_symm (x y : Fin g) : walsh x y = walsh y x := by sorry

def flip (hj : j < b) : Equiv.Perm (Fin (2 ^ b)) :=
  let f : Fin (2 ^ b) → Fin (2 ^ b) := fun x =>
    ⟨x.val ^^^ (2 ^ j),Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) hj)⟩
  have hi : Function.Involutive f := fun x => Fin.ext (by simp [f,Nat.xor_assoc])
  ⟨f,f,hi,hi⟩

def bitExponent (x y : Fin g) (j : ℕ) : ℕ :=
  if x.val.testBit j && y.val.testBit j then 1 else 0

theorem walsh_flip (hj : j < b) (x y : Fin (2 ^ b)) :
    walsh x (flip hj y) = if x.val.testBit j then -walsh x y else walsh x y := by sorry

theorem different_bit (x y : Fin (2 ^ b)) (hxy : x ≠ y) :
    ∃ j, j < b ∧ x.val.testBit j ≠ y.val.testBit j := by sorry

theorem walsh_orthogonal (x y : Fin (2 ^ b)) :
    (∑ z, walsh x z * walsh y z) = if x = y then 1 else 0 := by sorry

section Lift
variable (R : Type*) [Ring R] [Algebra ℂ R]

theorem W_square (b r : ℕ) : W R (2 ^ b) r * W R (2 ^ b) r = 1 := by sorry

variable [StarRing R] [StarModule ℂ R]

theorem W_selfAdjoint (g r : ℕ) : (W R g r)ᴴ = W R g r := by sorry

theorem W_unitary (b r : ℕ) :
    (W R (2 ^ b) r)ᴴ * W R (2 ^ b) r = 1 ∧
      W R (2 ^ b) r * (W R (2 ^ b) r)ᴴ = 1 := by sorry

theorem M₂_unitary (b r : ℕ) :
    (M₂ R (2 ^ b) r)ᴴ * M₂ R (2 ^ b) r = 1 ∧
      M₂ R (2 ^ b) r * (M₂ R (2 ^ b) r)ᴴ = 1 := by sorry

end Lift
end FourierSchur.FockWalsh

end
end

-- Pulse Coordinate L2
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    read q u (x ⊗ₜ[ℂ] ontoDomain _ v) = (eval q u v) • x := by sorry

theorem read_continuous (q : Bool) (v : Domain H g r) :
    Continuous (fun u => read q u v) := by sorry

theorem raw_inner (q : Bool) (v w : Domain H g r) :
    Integrable (fun u => ⟪read q u v,read q u w⟫_ℂ) ∧
    (∫ u, ⟪read q u v,read q u w⟫_ℂ) = ⟪v,w⟫_ℂ := by sorry

theorem read_mem (q : Bool) (v : Domain H g r) : MemLp (fun u => read q u v) 2 volume := by sorry

def waves (q : Bool) : Domain H g r →ₗ[ℂ] Waves H g r where
  toFun v := (read_mem q v).toLp _
  map_add' v w := by
    simp only [map_add]
    exact MemLp.toLp_add (read_mem q v) (read_mem q w)
  map_smul' c v := by
    simp only [map_smul]
    exact MemLp.toLp_const_smul c (read_mem q v)

theorem waves_ae (q : Bool) (v : Domain H g r) :
    ⇑(waves q v) =ᵐ[volume] fun u => read q u v := by sorry

theorem waves_inner (q : Bool) (v w : Domain H g r) :
    ⟪waves q v,waves q w⟫_ℂ = ⟪v,w⟫_ℂ := by sorry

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
    extendIso T (v : Completion E) = T v := by sorry

theorem extendIso_norm (T : E →ₗᵢ[ℂ] B) (v : Completion E) :
    ‖extendIso T v‖ = ‖v‖ := by sorry

def image (T : E →ₗᵢ[ℂ] B) (v : Completion E) : B := extendIso T v

theorem continuous_image (T : E →ₗᵢ[ℂ] B) : Continuous (image T) := by sorry

theorem image_coe (T : E →ₗᵢ[ℂ] B) (v : E) : image T (v : Completion E) = T v := by sorry

theorem image_norm (T : E →ₗᵢ[ℂ] B) (v : Completion E) : ‖image T v‖ = ‖v‖ := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Graph
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    seen F T (F.incl x) = T x := by sorry

theorem graph_bound (F : Family E) (T : E →ₗᵢ[ℂ] B)
    (P : F.poly) (A : B →L[ℂ] B) (m : ℝ)
    (he : ∀ x : E, m * ‖A (T x)‖ ≤ ‖P.val x‖) (v : F.V) :
    m * ‖A (seen F T v)‖ ≤ ‖F.lift P v‖ := by sorry

theorem graph_intertwine (F : Family E) (T : E →ₗᵢ[ℂ] B)
    (P : F.poly) (A C : B →L[ℂ] B)
    (he : ∀ x : E, A (T (P.val x)) = C (T x)) (v : F.V) :
    A (seen F T (F.lift P v)) = C (seen F T v) := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Fourier Hermite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    PulseGrid.level k (1:ℂ) x = (wave k x : ℂ) := by sorry

theorem shape_integrable (n : A → ℕ) : Integrable (shape n) := by sorry

theorem one_phase (k : ℕ) (y : ℝ) :
    (((√(2*π))⁻¹ : ℝ) : ℂ) *
      (∫ x : ℝ, Complex.exp (-Complex.I * x * y) * (wave k x : ℂ)) =
    (-Complex.I)^k * (wave k y : ℂ) := by sorry

theorem shape_phase (n : A → ℕ) (y : A → ℝ) :
    ((√(2*π))⁻¹ ^ Fintype.card A : ℝ) •
      (∫ x : A → ℝ, (∏ i, Complex.exp (-Complex.I * x i * y i)) * shape n x) =
    rotor true n * shape n y := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Pulse Coordinate Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem level_measurable (hM : Continuous M) (n : ℕ) : MeasurableSet (level M n) := by sorry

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
      (localize μ hM n).mult (cutMap (level_measurable hM n) v) := by sorry

section
variable [CompleteSpace H]

theorem image_curve {V B : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {G : Module.End ℂ V} (U : Flow G) (T : V →L[ℂ] B) (A : B →L[ℂ] B)
    (h : ∀ v, T (G v) = A (T v)) (t : ℝ) (v : V) :
    T (U.U t v) = orbit A t (T v) := by sorry

theorem in_level (hM : Continuous M) (n : ℕ) (v w : Lp H 2 μ) (t : ℝ)
    (h : cutMap (level_measurable hM n) w =
      orbit (localize μ hM n).mult t (cutMap (level_measurable hM n) v)) :
    ∀ᵐ x ∂μ, x ∈ level M n → w x = orbit (M x) t (v x) := by sorry

theorem represented_flow (F : Family E) (P : F.poly) (U : Flow (E:=F.V) (F.lift P))
    (T : E →ₗᵢ[ℂ] Lp H 2 μ) (hM : Continuous M)
    (he : ∀ v : E, ∀ᵐ x ∂μ, (T (P.val v)) x = M x (T v x))
    (t : ℝ) (v : F.V) :
    ∀ᵐ x ∂μ, seen F T (U.U t v) x = orbit (M x) t (seen F T v x) := by sorry

end
end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Projected
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    m * ‖sector F T h v‖ ≤ ‖F.lift P v‖ := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Schwartz Bounds Fourier Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∏ i, Complex.exp (-Complex.I * x i * y i) := by sorry

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem cycles_shape (n : A → ℕ) (v : V) (y : A → ℝ) :
    ((√(2*π))⁻¹ ^ Fintype.card A : ℝ) •
      𝓕 (fun u : EuclideanSpace ℝ A => shape n (ofLp u) • v) (frequency A y) =
    (rotor true n * shape n y) • v := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Pulse Coordinate Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    star (axisEntry u b m) = axisEntry u (!b) m := by sorry

def scalar (p : Pulse g r) (u : Point g r) (m : Mode g r) : ℂ :=
  select p.array p.phase m * axisEntry u false m

def coord (p : Pulse g r) (u : Point g r) : Matrix (Alphabet g r) (Alphabet g r) ℂ :=
  Matrix.of fun i j => ∑ m : Mode g r,
    ((if letterIndex i = src m ∧ letterIndex j = dst m then scalar p u m else 0) +
    (if letterIndex i = dst m ∧ letterIndex j = src m then star (scalar p u m) else 0))

theorem coord_self (p : Pulse g r) (u : Point g r) : (coord p u).IsHermitian := by sorry

theorem coord_continuous (p : Pulse g r) : Continuous (coord p) := by sorry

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
    (block p a u).IsHermitian := by sorry

theorem block_norm (p : Pulse g r) (a : Fin g) (u : Point g r) :
    ‖block p a u‖ ≤ ‖coord p u‖ := by sorry

theorem block_continuous (p : Pulse g r) (a : Fin g) : Continuous (block p a) := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Pulse Coordinate Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    read q u (fockMap H g r (Q q m) v) = (u m : ℂ) • read q u v := by sorry

theorem read_entry (q b : Bool) (u : Point g r) (m : Mode g r) (v : Domain H g r) :
    read q u (fockMap H g r (entry r q b m) v) = axisEntry u b m • read q u v := by sorry

theorem read_Z (p : Pulse g r) (u : Point g r) (i j : Alphabet g r)
    (v : Pulse.D k l g r) :
    read p.momentum u (p.Z k l (letterIndex i) (letterIndex j) v) =
      coord p u i j • read p.momentum u v := by sorry

theorem matrix_power {ι R V E : Type} [Fintype ι] [DecidableEq ι] [Ring R]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (F : R →+* Module.End ℂ V) (T : V →ₗ[ℂ] E) (A : Matrix ι ι R)
    (B : Matrix ι ι ℂ) (h : ∀ i j v, T (F (A i j) v) = B i j • T v)
    (n : ℕ) (i j : ι) (v : V) :
    T (F ((A^n) i j) v) = (B^n) i j • T v := by sorry

theorem read_trace (p : Pulse g r) (u : Point g r) (n : ℕ) (v : Pulse.D k l g r) :
    read p.momentum u (((HaarExpand.zMatrix k l p)^n).trace.val v) =
      ((coord p u)^n).trace • read p.momentum u v := by sorry

end FourierSchur.PulseCoordinate

end
end
