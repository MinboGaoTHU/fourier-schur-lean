import Reference.RepresentationTheory.YoungClassification
import Reference.Interactions.TwistSites
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Reference.Interactions.PhaseLogCalls
import Reference.CircuitPrimitives.ElementarySeries
import Reference.RepresentationTheory.CharacterIsomorphism
import Reference.MainResults.TransformDefinitions
import Reference.Synthesis.DenseLibrary
import Reference.Interactions.PhaseLogBounds
import Reference.HarmonicAnalysis.PulseGridBoxes

-- Exterior Power Moment Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Vacuum boundary on either end of an ordered word of exterior entries. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
open scoped Classical
variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {N r : ℕ}

def ket (κ : Type) (I : Finset (Fin N)) : States κ N :=
  fun x => if x = (fun _ => I) then 1 else 0

theorem site_ket (i : κ) (I : Finset (Fin N)) {u : Fin N} (hu : u ∉ I) (v : Fin N) :
    site i (E u v) (ket κ I) = 0 := by sorry

theorem entry_ket (r : ℕ) (g : G) (I : Finset (Fin N)) {u : Fin N} (hu : u ∉ I)
    (v : Fin N) : entry r g u v (ket _ I) = 0 := by sorry

theorem site_bra (i : κ) (I : Finset (Fin N)) {u v : Fin N} (h : v ∉ I ∨ u ∈ I)
    (f : States κ N) :
    site i (E u v) f (fun _ => I) = if u = v ∧ v ∈ I then f (fun _ => I) else 0 := by sorry

theorem entry_bra (hr : 0 < r) (g : G) (I : Finset (Fin N)) {u v : Fin N}
    (h : v ∉ I ∨ u ∈ I) (f : States (G × Fin r) N) :
    entry r g u v f (fun _ => I) = if u = v ∧ v ∈ I then f (fun _ => I) else 0 := by sorry

end FourierSchur.ExteriorPowerMoment

end
end

-- Connection Scalar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Triviality on commuting residues and same-level commutation

This includes the singleton-alphabet base case of Lemma 6.3. The
solution stripped of both endpoint factors is constant whenever the
two residues commute.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ConnectionScalar
open Set Filter Connection ConnectionCommute NormedSpace
open scoped Topology

variable {A : Type*} [CStarAlgebra A]

def folded (X Y : A) (U : ℝ → A) : ℝ → A :=
  stripped Y (fun t => stripped X U (1-t))

theorem folded_deriv {X Y : A} (hc : Commute X Y) {U : ℝ → A}
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (folded X Y U) 0 t := by sorry

theorem reflected_frame (X : A) :
    Tendsto (fun t : ℝ => exp ((-Real.log (1-t)) • X)) (𝓝[>] 0) (𝓝 1) := by sorry

theorem trivial_phi {X Y W : A} (hc : Commute X Y) (h : Phi X Y W) : W = 1 := by sorry

open CombCommute TransportBracket

/-- Exact commutation of the two regularized rotations, including the
    endpoint counterterms and the common real deformation. -/
theorem rotations_commute {S I : Type} [Fintype S] [Fintype I] [DecidableEq I]
    {R : Type} [CStarAlgebra R] {E : S → I → I → R} (hE : Laws E) {n : ℕ}
    (f : S → Fin (2^n)) {x y : S → ℂ} (hd : ∀ s, x s * y s = 0)
    {i j : Fin (2^n)} (hij : i < j) (δ : ℂ) (h : ℝ) {V W : R}
    (hv : Phi (residue h (ham E δ (left f x i false) (right f x y i false) 1 1))
      (residue h (ham E δ (left f x i true) (right f x y i true) 1 1)) V)
    (hw : Phi (residue h (ham E δ (left f x j false) (right f x y j false) 1 1))
      (residue h (ham E δ (left f x j true) (right f x y j true) 1 1)) W) :
    Commute V W := by sorry

end FourierSchur.ConnectionScalar

end
end

-- Query Segments
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Chaining short unitary propagation segments in the proof of Lemma 6.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set NormedSpace Filter Topology Connection ConnectionCommute
variable {A : Type*} [CStarAlgebra A]

inductive Uses (ok : (ℝ → A) → Prop) : ℕ → A → Prop
| empty : Uses ok 0 1
| one (H V : ℝ → A) (hk : ok H) (h0 : V 0 = 1)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, V t ∈ unitary A)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt V (H t * V t) t) :
    Uses ok 1 (V 1)
| join {n m : ℕ} {U V : A} (hu : Uses ok n U) (hv : Uses ok m V) : Uses ok (n+m) (U*V)

variable {ok : (ℝ → A) → Prop} {n : ℕ} {X Y W : A}

theorem Uses.unit (h : Uses ok n W) : W ∈ unitary A := by sorry

theorem Uses.mono {ok' : (ℝ → A) → Prop} (h : Uses ok n W)
    (hk : ∀ H, ok H → ok' H) : Uses ok' n W := by sorry

theorem Uses.orbit {U H : ℝ → A} (hk : ok H)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, U t ∈ unitary A)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt U (H t * U t) t) :
    Uses ok 1 (U 1 * star (U 0)) := by sorry

theorem Uses.subdivision (U : ℕ → ℝ → A) (H : ℕ → ℝ → A)
    (hk : ∀ i < n, ok (H i))
    (hu : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, U i t ∈ unitary A)
    (hd : ∀ i < n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (U i) (H i t * U i t) t)
    (hc : ∀ i, U i 1 = U (i+1) 0) :
    Uses ok n (U n 0 * star (U 0 0)) := by sorry

theorem Uses.constant (hX : star X = -X) (hk : ok (fun _ => X)) :
    Uses ok 1 (exp X) := by sorry

theorem Uses.repeat_frame (hX : star X = -X) {r : ℝ} (hk : ok (fun _ => r • X))
    (n : ℕ) : Uses ok n (exp (((n:ℝ)*r) • X)) := by sorry

theorem Uses.frame (hn : 0 < n) (hX : star X = -X) {r : ℝ}
    (hk : ok (fun _ => (r / n) • X)) : Uses ok n (exp (r • X)) := by sorry

theorem strip_star (hX : star X = -X) (U : ℝ → A) (x : ℝ) :
    star (stripped X U x) = star (U x) * exp (Real.log x • X) := by sorry

theorem regularized_value {F G : ℝ → A} {K t : ℝ} (hr : Regularized F G K)
    (hl : Tendsto (transport F G) (𝓝[>] 0) (𝓝 W)) (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    ‖transport F G t - W‖ ≤ K*t := by sorry

end FourierSchur.QuerySegments

end
end

-- Twist Flat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # F.2. A unitary parallel frame for a flat connection on an open rectangle -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFlat
open Set Filter Connection
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable {I J : Set ℝ} {x y t s : ℝ}
variable {F G H U : ℝ → ℝ → A}

/-- Compare the exact transverse evolution at y with the linearized step
from x, after pulling both back to the initial point. -/
def variation (U G : ℝ → ℝ → A) (x y t : ℝ) : A :=
  star (U y t) * (U x t + (y-x) • (G x t * U x t))

theorem variation_norm (h : U y t ∈ unitary A) :
    ‖U y t - U x t - (y-x) • (G x t * U x t)‖ = ‖variation U G x y t - 1‖ := by sorry

theorem variation_deriv
    (hux : HasDerivAt (U x) (F x t * U x t) t)
    (huy : HasDerivAt (U y) (F y t * U y t) t)
    (hg : HasDerivAt (G x) (H x t) t)
    (hs : star (F y t) = -F y t)
    (hc : Commute (F x t) (G x t)) :
    HasDerivAt (variation U G x y) (star (U y t) * (defect F G H x y t * U x t)) t := by sorry

theorem variation_bound (hJ : IsPreconnected J) (hs : s ∈ J) (ht : t ∈ J)
    (hux : ∀ u ∈ J, U x u ∈ unitary A ∧ HasDerivAt (U x) (F x u * U x u) u)
    (huy : ∀ u ∈ J, U y u ∈ unitary A ∧ HasDerivAt (U y) (F y u * U y u) u)
    (hg : ∀ u ∈ J, HasDerivAt (G x) (H x u) u)
    (hsk : ∀ u ∈ J, star (F y u) = -F y u)
    (hc : ∀ u ∈ J, Commute (F x u) (G x u))
    {M : ℝ} (hm : ∀ u ∈ uIcc s t, ‖defect F G H x y u‖ ≤ M) :
    ‖U y t - U x t - (y-x) • (G x t * U x t)‖ ≤
      M * ‖t-s‖ + ‖U y s - U x s - (y-x) • (G x s * U x s)‖ := by sorry

theorem exchange (hoi : IsOpen I) (hoj : IsOpen J) (hcj : IsPreconnected J)
    (hx : x ∈ I) (hs : s ∈ J) (ht : t ∈ J)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ J))
    (hh : ContinuousOn (Function.uncurry H) (I ×ˢ J))
    (h : ∀ y ∈ I, ∀ u ∈ J, star (F y u) = -F y u ∧ star (G y u) = -G y u ∧
      Commute (F y u) (G y u) ∧ HasDerivAt (fun r => F r u) (H y u) y ∧
      HasDerivAt (G y) (H y u) u)
    (hu : ∀ y ∈ I, ∀ u ∈ J, U y u ∈ unitary A ∧ HasDerivAt (U y) (F y u * U y u) u)
    (h0 : HasDerivAt (fun r => U r s) (G x s * U x s) x) :
    HasDerivAt (fun r => U r t) (G x t * U x t) x := by sorry

theorem cover (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (ht : t ∈ I) :
    ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ I := by sorry

theorem flat [Nontrivial A] (hoi : IsOpen I) (hoj : IsOpen J)
    (hci : IsPreconnected I) (hcj : IsPreconnected J)
    {x₀ t₀ : ℝ} (hx : x₀ ∈ I) (ht : t₀ ∈ J) (F G H : ℝ → ℝ → A)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ J))
    (hg : ContinuousOn (Function.uncurry G) (I ×ˢ J))
    (hh : ContinuousOn (Function.uncurry H) (I ×ˢ J))
    (h : ∀ x ∈ I, ∀ t ∈ J, star (F x t) = -F x t ∧ star (G x t) = -G x t ∧
      Commute (F x t) (G x t) ∧ HasDerivAt (fun r => F r t) (H x t) x ∧
      HasDerivAt (G x) (H x t) t) :
    ∃ U : ℝ → ℝ → A, ∀ x ∈ I, ∀ t ∈ J, U x t ∈ unitary A ∧
      HasDerivAt (U x) (F x t * U x t) t ∧ HasDerivAt (fun r => U r t) (G x t * U x t) x := by sorry

end FourierSchur.TwistFlat

end
end

-- Twist Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Comparison of unitary evolutions on a compact segment -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFlow
open Set FourierSchur.TwistNear FourierSchur.Connection

variable {A : Type*} [CStarAlgebra A] {U V F G : ℝ → A} {a b C : ℝ} {S : Set ℝ}

structure Flow (S : Set ℝ) (F U : ℝ → A) : Prop where
  unit : ∀ x ∈ S, U x ∈ unitary A
  ode : ∀ x ∈ S, HasDerivAt U (F x * U x) x
  skew : ∀ x ∈ S, star (F x) = -F x

theorem Flow.restrict {T : Set ℝ} (h : Flow S F U) (ht : T ⊆ S) : Flow T F U := by sorry

theorem Flow.seg (h : Flow S F U) (ha : a ∈ S) (hb : b ∈ S) : TwistNear.seg U a b ∈ unitary A := by sorry

theorem Flow.gram (hu : Flow S F U) (hv : Flow S G V) (x : ℝ) (hx : x ∈ S) :
    HasDerivAt (fun t => star (V t)*U t) (star (V x)*(F x - G x)*U x) x := by sorry

theorem Flow.compare (hu : Flow (Icc a b) F U) (hv : Flow (Icc a b) G V)
    (hab : a ≤ b) (he : ∀ x ∈ Icc a b, ‖F x-G x‖ ≤ C) :
    ‖TwistNear.seg U a b - TwistNear.seg V a b‖ ≤ C*(b-a) := by sorry

theorem Flow.reverse (hu : Flow S F U) (r : ℝ) {T : Set ℝ}
    (h : ∀ x ∈ T, r-x ∈ S) : Flow T (fun x => -F (r-x)) (fun x => U (r-x)) := by sorry

theorem Flow.conjugate (hu : Flow S F U) {X : A} (hx : X ∈ unitary A) :
    Flow S (fun x => star X * F x * X) (fun x => star X * U x) := by sorry

theorem conjugate_seg (U : ℝ → A) (X : A) (a b : ℝ) :
    seg (fun x => star X * U x) a b = star X * seg U a b * X := by sorry

theorem conjugate_distance {X G F : A} (hx : X ∈ unitary A) (hg : Commute G X) :
    ‖star X * F * X - G‖ = ‖F-G‖ := by sorry

end FourierSchur.TwistFlow

end
end

-- Phase Log Derivative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Quantitative phase differentiation on real interpolation centers

The logarithmic derivative controls the velocity of the actual phase.
The bounds use only the real-part estimate, so no a priori bound on the
winding number enters.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogDerivative
open PhaseLogBounds PhaseLog PhaseTaylor PhaseTaylorReal Transport Set Metric

variable {K M R c : ℝ} {f L : ℂ → ℂ}

theorem complex_derivative_bound (h : Branch K M f L) (hr : 0 < R)
    (hd : ball (c:ℂ) R ⊆ Ω K) : ‖deriv L (c:ℂ)‖ * R ≤ 2*M := by sorry

theorem logarithmic_derivative (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (hr : 0 < R) (hd : ball (c:ℂ) R ⊆ Ω K) :
    ‖deriv f (c:ℂ) / f c‖ ≤ 2*M/R := by sorry

theorem imaginary_on_interval (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (hk : 0 < K) (hc : c ∈ Ioo (-1:ℝ) 0) : (deriv f (c:ℂ) / f c).re = 0 := by sorry

theorem real_phase_derivative (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (hc : (c:ℂ) ∈ Ω K) : HasDerivAt (phase L) ((deriv f (c:ℂ) / f c).im / 2) c := by sorry

theorem real_phase_bound (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (hr : 0 < R) (hd : ball (c:ℂ) R ⊆ Ω K) : |deriv (phase L) c| ≤ M/R := by sorry

open Matrix PhaseLogLine
variable {ι : Type*} [Fintype ι]
  {S : ℂ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ}

/-- The scalar quadratic is exactly v-transpose times Q times v.
    The form is bilinear so it preserves holomorphic dependence. -/
theorem bilinear (S : ℂ → Matrix ι ι ℂ) (v : ι → ℂ) (z : ℂ) :
    quadratic S v z = v ⬝ᵥ (Q (S z) *ᵥ v) := by sorry

variable [DecidableEq ι]

theorem eigenvalue (hK : 0 < K) (hs : AnalyticPath K M S) (g : Line S v w)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 0) : Q (S x) *ᵥ v = quadratic S v x • v := by sorry

end FourierSchur.PhaseLogDerivative

end
end

-- Phase Log Operator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Passing from the operator norm in F.4 to the scalar bound in 6.4
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogOperator
open Transport PhaseLogLine Set Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : ℝ} {S : ℂ → Matrix ι ι ℂ}

/-- The entrywise analytic assumptions and sum-of-squares estimate follow
    from holomorphy and the ordinary Hilbert-space operator norm bound. -/
theorem from_operator (hs : DifferentiableOn ℂ S (Ω K))
    (hb : ∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp M)
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) (h₀ : S 0 = 1) :
    AnalyticPath K (2*M) S := by sorry

/-- Absorb the doubling of the growth exponent in the fixed large-L
    constant. -/
theorem twice_growth {C L : ℝ} (hL : 1 ≤ L) (hm : M ≤ Real.exp (C*L)) :
    2*M ≤ Real.exp ((C+1)*L) := by sorry

end FourierSchur.PhaseLogOperator

end
end

-- Phase Log Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Uniform phase correction from the hypotheses of Lemmas 6.3 and F.4

The degree is independent of the phase and the retained real parameter.
The cut depth depends only on K. In particular the zero-length interval
uses the same list structure, with all query times set to zero.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogResult
open Transport PhaseLogBounds PhaseLogLine PhaseLogCalls PhaseTaylorSchedule
open Set Finset Matrix
variable {K M h : ℝ} {p n : ℕ}

def program (n p : ℕ) (h : ℝ) : List Query := script (cuts h n) (n+1) p

theorem end_cut (h : ℝ) (n : ℕ) : cuts h n (n+1) = h := by sorry

theorem cut_interval (hh : h ≤ 0) (n i : ℕ) : cuts h n i ∈ Icc h 0 := by sorry

theorem parameters (hh : h ≤ 0) (n p : ℕ) : Inside h (program n p h) := by sorry

theorem cut_domain (hh : h ∈ Icc (-1:ℝ) 0) (n i : ℕ) : cuts h n i ∈ Icc (-1:ℝ) 0 := by sorry

theorem local_all {f L : ℂ → ℂ} (g : Branch K M f L) (hk : 0 < K) (hm : 0 ≤ M)
    (hh : h ∈ Icc (-1:ℝ) 0) (hn : 32*K ≤ (2:ℝ)^n) (hp : 0 < p) :
    ∀ i < n+1, LocalApprox (phase L) p (3*M*(2/3)^p) (cuts h n i) (cuts h n (i+1)) := by sorry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : ℂ → Matrix ι ι ℂ} {v : ι → ℂ} {w : ℝ → ι → ℂ}

/-- Interval version of (6.5). The line identities are only used at
    the interpolation nodes and the terminal point. -/
theorem action (hh : h ∈ Icc (-1:ℝ) 0) (hs : AnalyticPath K M S) (g : Line S v w)
    {f : ℝ → ℝ} (hf : ∀ a ∈ Icc (-1:ℝ) 0, S a *ᵥ v = cis (f a) • w a) (n p : ℕ) :
    run (fun a : ℝ => S a) (program n p h) *ᵥ v =
      cis (f (cuts h n (n+1)) +
        ∑ i ∈ range (n+1), increment f (cuts h n i) (cuts h n (i+1)) p) • w h := by sorry

theorem error (hk : 0 < K) (hm : 0 ≤ M) (hh : h ∈ Icc (-1:ℝ) 0)
    (hn : 32*K ≤ (2:ℝ)^n) (hp : Odd p) (hs : AnalyticPath K M S) (g : Line S v w) :
    ∃ z : ℂ, run (fun a : ℝ => S a) (program n p h) *ᵥ v = z • w h ∧
      ‖z - 1‖ ≤ 2 * ((n+1:ℕ):ℝ) * p * (3*M*(2/3)^p) := by sorry

theorem tail_budget (m p : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    2 * (m:ℝ) * p * (3*M*(2/3)^p) ≤ 2 * (m:ℝ) * p * (5*(10*M)*(4/5)^p) := by sorry

/-- A single depth and order work for every column of every family
    meeting these bounds. The list itself is independent of the input. -/
theorem uniform {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ K : ℝ, 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ n : ℕ, ∀ h ∈ Icc (-1:ℝ) 0,
          Inside h (program n p h) ∧ ((program n p h).length : ℝ) ≤ B*L^2 ∧
          ∀ M : ℝ, 0 ≤ M → M ≤ Real.exp (C*L) →
          ∀ (J : Type) [Fintype J] [DecidableEq J] (S : ℂ → Matrix J J ℂ), AnalyticPath K M S →
          ∀ v w, Line S v w → ∃ z : ℂ,
            run (fun a : ℝ => S a) (program n p h) *ᵥ v = z • w h ∧
            ‖z - 1‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PhaseLogResult

end
end

-- Routing Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Fan-in two circuits for a comparison and an arbitrary controlled
record selection. The domain X below is only a parameter for specifying a
relation on encoded inputs, so its values need not be finite or encoded. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit
namespace FourierSchur.RoutingCircuit

variable {A B C X Y ι : Type} [Encoding A] [Encoding B] [Encoding C] [Fintype ι]
  {n m k w s t : ℕ}

/-- A circuit computing a specified output from an input register on all
states indexed by X. In particular, there is one shared circuit for all x. -/
def From (a : X → A) (b : X → B) (s : ℕ) : Prop :=
  ∃ f : A → B, HasCost f s ∧ ∀ x, f (a x) = b x

variable {a : X → A} {b : X → B} {c : X → C}

theorem From.self (a : X → A) : From a a 0 := by sorry

theorem From.weaken (h : From a b s) (hle : s ≤ t) : From a b t := by sorry

theorem From.restrict (h : From a b s) (e : Y → X) :
    From (fun y => a (e y)) (fun y => b (e y)) s := by sorry

theorem From.map (h : From a b s) {g : B → C} (hg : HasCost g t) :
    From a (fun x => g (b x)) (s+t) := by sorry

theorem From.trans (h : From a b s) (h' : From b c t) : From a c (s+t) := by sorry

theorem From.pair (h : From a b s) (h' : From a c t) :
    From a (fun x => (b x, c x)) (s+t) := by sorry

theorem From.fst {z : X → B × C} (h : From a z s) :
    From a (fun x => (z x).1) s := by sorry

theorem From.snd {z : X → B × C} (h : From a z s) :
    From a (fun x => (z x).2) s := by sorry

theorem From.get {z : X → ι → B} (h : From a z s) (i : ι) :
    From a (fun x => z x i) s := by sorry

theorem From.tab {z : X → Fin n → B} (h : ∀ i, From a (fun x => z x i) s) :
    From a z (n*s) := by sorry

theorem From.wires {z : X → Fin n → B} (h : ∀ i, From a (fun x => z x i) 0) :
    From a z 0 := by sorry

theorem From.bit (h : From a b s) (i : Fin (width B)) :
    From a (fun x => code (b x) i) s := by sorry

/-- Assemble a coded value from circuits for its individual bits. -/
theorem ofCode {f : A → B}
    (h : ∀ i, HasCost (fun x => code (f x) i) s) : HasCost f (width B*s) := by sorry

theorem select (B : Type) [Encoding B] :
    HasCost (fun z : Bool × B × B => if z.1 then z.2.1 else z.2.2) (width B * 3) := by sorry

theorem From.select {flag : X → Bool} {d : X → B}
    (h : From a flag s) (hx : From a b 0) (hy : From a d 0) :
    From a (fun x => if flag x then b x else d x) (s + width B * 3) := by sorry

section Ordered
variable [LinearOrder B]

def Compare (B : Type) [Encoding B] [LinearOrder B] (k : ℕ) : Prop :=
  HasCost (fun z : B × B => decide (z.2 < z.1)) k

theorem From.compare {d : X → B} (hb : From a b 0) (hd : From a d 0) (h : Compare B k) :
    From a (fun x => decide (d x < b x)) k := by sorry

theorem From.min {d : X → B} (hb : From a b 0) (hd : From a d 0) (h : Compare B k) :
    From a (fun x => Min.min (b x) (d x)) (k + width B * 3) := by sorry

theorem From.max {d : X → B} (hb : From a b 0) (hd : From a d 0) (h : Compare B k) :
    From a (fun x => Max.max (b x) (d x)) (k + width B * 3) := by sorry

end Ordered

theorem carry (w i : ℕ) (hi : i ≤ w) :
    HasCost (fun z : BitVec w × BitVec w => BitVec.carry i z.2 (~~~z.1) true) (4*i+2) := by sorry

theorem unsigned (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.2.ult z.1) (4*w+5) := by sorry

def toBits (i : Fin n) : BitVec (Nat.clog 2 n) := BitVec.ofNat _ i.val

theorem toBits_val (i : Fin n) : (toBits i).toNat = i.val := by sorry

instance (n : ℕ) : Encoding (Fin n) where
  width := Nat.clog 2 n
  code i := code (toBits i)
  inj := by
    intro i j h
    have he : toBits i = toBits j := Encoding.inj h
    exact Fin.ext (by rw [← toBits_val i,he,toBits_val])

theorem fin_compare (n : ℕ) : Compare (Fin n) (4*Nat.clog 2 n+5) := by sorry

end FourierSchur.RoutingCircuit

end
end

-- Integer Gates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 8.2. Exact reversible matrix multiplication

All costs here refer to circuits. The size estimate includes the input and
output wires of the Boolean circuit. The reversible statement bounds the
length of an explicit gate list and the number of ancillas.
-/
set_option autoImplicit false
namespace FourierSchur.IntegerGates

open FourierSchur.Rank FourierSchur.ModularProduct FourierSchur.MatrixCircuit
open FourierSchur.BitCircuit FourierSchur.FanInTwo FourierSchur.NandCompiler FourierSchur.Model

def wordCost (w : ℕ) := 16*(w+1)^3

theorem arithmetic_gates (w : ℕ) : Arithmetic w (wordCost w) := by sorry

theorem word_le (w : ℕ) : w ≤ wordCost w := by sorry

theorem width_words (n p : ℕ) : width (Words n p) = n^2*p := by sorry

theorem width_inputs (n p : ℕ) : width (Inputs n p) = n^2*p + n^2*p := by sorry

theorem charge {v R n p : ℕ} (d : ℕ) (hv : 2 ≤ v) (hr : v^2 ≤ R) :
    width (Inputs n p) + width (Words n (outWidth n p)) +
      192*(8 * arithmetic v R (extra v R) (Nat.clog v n) * wordCost (fullWidth v d n p)) ≤
        1539 * arithmetic v R (extra v R) (Nat.clog v n) * wordCost (fullWidth v d n p) := by sorry

theorem charge_real {v R d n p : ℕ} {C τ : ℝ} (hv : 2 ≤ v) (hp : 1 ≤ p)
    (ha : (arithmetic v R (extra v R) (Nat.clog v n) : ℝ) ≤ C * (n:ℝ)^τ) :
    ((1539 * arithmetic v R (extra v R) (Nat.clog v n) * wordCost (fullWidth v d n p) : ℕ) : ℝ)
      ≤ (1539 * C * 16 * (5 + (d:ℝ))^3) * (n:ℝ)^τ * ((p:ℝ) + (Nat.clog 2 n:ℝ))^3 := by sorry

theorem boolean_bound {τ : ℝ} (hτ : omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      ∃ s : ℕ, HasCost (product (n:=n) (p:=p)) s ∧
        ((width (Inputs n p) + width (Words n (outWidth n p)) + 192*s : ℕ) : ℝ) ≤
          C * (n:ℝ)^τ * ((p:ℝ) + (Nat.clog 2 n:ℝ))^3 := by sorry

theorem reversible_matrix_products {τ : ℝ} (hτ : omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      ∃ t, ∃ dag : CircuitDAG (width (Inputs n p)) (width (Words n (outWidth n p))) t,
        (∀ x : Inputs n p, dag.eval (code x) = code (product x) ∧
          signed (product x) = signed x.1 * signed x.2) ∧
        ∃ u, u ≤ 16*t ∧
          ∃ c : Circuit (width (Inputs n p) + width (Words n (outWidth n p)) + u),
            (c.length : ℝ) ≤ C * (n:ℝ)^τ * ((p:ℝ) + (Nat.clog 2 n:ℝ))^3 ∧
            Bennett.BothWays c (xorPerm dag.eval) ∧
            ∀ S : Submodule ℂ (Space (width (Inputs n p) + width (Words n (outWidth n p)))),
              CleanImplements c S ((quantum (xorPerm dag.eval)).toLinearIsometry.comp S.subtypeₗᵢ) 0 := by sorry

theorem fresh_result {τ : ℝ} (hτ : omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
      ∃ u : ℕ, ∃ c : Circuit (width (Inputs n p) + width (Words n (outWidth n p)) + u),
        (c.length : ℝ) ≤ C * (n:ℝ)^τ * ((p:ℝ) + (Nat.clog 2 n:ℝ))^3 ∧
        ∀ x : Inputs n p,
          run c (ket (join (join (code x) (zeros (width (Words n (outWidth n p))))) (zeros u))) =
          ket (join (join (code x) (code (product x))) (zeros u)) ∧
          signed (product x) = signed x.1 * signed x.2 := by sorry

end FourierSchur.IntegerGates

end

-- Effective Library
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A.6 with a hypothesis of efficient access to the fixed gate matrices

The request contains an encoded problem instance and a binary integer r.
The desired error is 1/(r+3). The independent precision argument p of
Generation.Uniform specifies the number of fractional bits in every
output matrix entry.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.EffectiveLibrary
open Model Library Computability

def canonical {k : ℕ} (hk : k = 1 ∨ k = 2) (U : UnitaryOn k) : Gate k :=
  ⟨k,hk,0,Equiv.sumEmpty (Fin k) (Fin 0),U⟩

/-- One polynomial-time Turing machine for each constant library matrix. -/
def Efficient (G : Alphabet) : Prop :=
  ∀ (k : ℕ) (hk : k = 1 ∨ k = 2) (U : UnitaryOn k), U ∈ G k →
    Generation.Uniform FlipTM.unitParams (fun _ => k) (fun _ => [canonical hk U])

def Good (G : Alphabet) : Prop :=
  SynthesisFailure.Supported G ∧ Closed G ∧ Universal G ∧ Efficient G

/-- Tag each instance bit with zero, insert a one delimiter, then write r in binary. -/
def pairBits : List Bool → List Bool → List Bool
  | [], ys => true :: ys
  | x :: xs, ys => false :: x :: pairBits xs ys

def readBits : List Bool → List Bool × List Bool
  | true :: ys => ([],ys)
  | false :: x :: xs => (x :: (readBits xs).1, (readBits xs).2)
  | _ => ([],[])

theorem read_pair (xs ys : List Bool) : readBits (pairBits xs ys) = (xs,ys) := by sorry

theorem pair_length (xs ys : List Bool) :
    (pairBits xs ys).length = 2 * xs.length + 1 + ys.length := by sorry

def requests {ι : Type} (params : Encoding ι Bool) : Encoding (ι × ℕ) Bool where
  encode t := pairBits (params.encode t.1) (encodeNat t.2)
  decode bs := (params.decode (readBits bs).1).map (fun x => (x, decodeNat (readBits bs).2))
  decode_encode t := by simp [read_pair]

def Witness {n : ℕ} (G : Alphabet) (c d r : ℕ) (C : Circuit n) (D : Circuit (n+1)) : Prop :=
  Allowed G D ∧ C.length ≤ D.length ∧
  D.length ≤ C.length * (c * (1 + Nat.log 2 (C.length * (r+3)))^d) ∧
  Model.Implements D (clean n 1) ((clean n 1).comp (run C).toLinearIsometry) (1 / ((r:ℝ)+3))

/-- The individual existence and length part of the assertion. -/
def GateBound (G : Alphabet) : Prop :=
  ∃ c d : ℕ, ∀ (n r : ℕ) (C : Circuit n), ∃ D : Circuit (n+1), Witness G c d r C D

/-- Constants independent of the target family and the requested accuracy. -/
def RevisedA6 (G : Alphabet) : Prop :=
  ∃ c d : ℕ, ∀ (ι : Type) (params : Encoding ι Bool) (width : ι → ℕ)
    (C : ∀ i, Circuit (width i)), Generation.Uniform params width C →
    ∃ D : ∀ t : ι × ℕ, Circuit (width t.1 + 1),
      Generation.Uniform (requests params) (fun t => width t.1 + 1) D ∧
      ∀ t, Witness G c d t.2 (C t.1) (D t)

/-- The full revised statement of Lemma A.6. -/
def Claim : Prop := ∀ G : Alphabet, Good G → RevisedA6 G

end FourierSchur.EffectiveLibrary

end
end

-- C Build Blank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The global system for independent lists, including exact
correspondence of the inverse entries queried by C.2. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}
open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

variable [Fintype ι] [DecidableEq ι] (A : Bands s ι) {L : ℕ}

theorem full_bounds {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ b p U J, Interval J → Bounds (full (A b) p U J) B)
    (p : Bits m) (U J : Finset (Fin m)) (hJ : Interval J) :
    Bounds (full (fuse s A) p U J) B := by sorry

theorem full_inverse (h : ∀ b, Stable (A b) L)
    (p : Bits m) (U J : Finset (Fin m)) (hJ : Interval J) :
    IsUnit (full (fuse s A) p U J).det ∧
      ((full (fuse s A) p U J)⁻¹).submatrix (layout s J ι) (layout s J ι) =
        blockDiagonal' (fun b => (segment s A p U J b)⁻¹) := by sorry

theorem stable (h : ∀ b, Stable (A b) L) : Stable (fuse s A) L := by sorry

def corner (M : Band m ι) (p : Bits m) (U J : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ J) (u v : ι) :=
  (full M p U J)⁻¹ (⟨i,hi⟩,u) (⟨i,hi⟩,v)

theorem corner_eq (h : ∀ b, Stable (A b) L) (p : Bits m) (U J : Finset (Fin m))
    (hJ : Interval J) (b : Fin s.count) (i : Fin (s.len b)) (hi : s.ix ⟨b,i⟩ ∈ J)
    (u v : ι) :
    corner (fuse s A) p U J (s.ix ⟨b,i⟩) hi u v =
      corner (A b) (s.read p b) (cut s U b) (cut s J b) i ((cut_mem s J b i).mpr hi) u v := by sorry

theorem output_eq (h : ∀ b, Stable (A b) L) (p : Bits m)
    (b : Fin s.count) (i : Fin (s.len b)) (u v : ι) :
    CTwoSystem.output (fuse s A) p (s.ix ⟨b,i⟩) u v =
      CTwoSystem.output (A b) (s.read p b) i u v := by sorry

end FourierSchur.CBuildBlank

end
end

-- C Four Bits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. A common dyadic denominator and bit bounds for every coefficient
of every interval system. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourBits
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer CFour

variable {m L : ℕ} {x : ℝ}

def Dyadic (L : ℕ) (x : ℝ) :=
  ∃ z : ℤ, |(z:ℝ)| ≤ budget L^2 ∧ x = (z:ℝ)/budget L

theorem budget_eq (L : ℕ) : budget L = (2:ℝ)^(500*L^2) := by sorry

theorem neg (h : Dyadic L x) : Dyadic L (-x) := by sorry

theorem basic (hN : 32 ≤ size L) (x : ℝ) (h : |x| ≤ budget L)
    (hi : ∃ z : ℤ, (z:ℝ) = 2*x) : Dyadic L x := by sorry

theorem power_bits (A : Sites m L) (b : Bool) (i : Fin m) (a : Deg L) :
    Dyadic L (power A b i a) := by sorry

theorem diagonal_bits (A : Sites m L) (i : Fin m) (c : Bool) :
    Dyadic L (CFourCoeff.diagonal A i c) := by sorry

theorem read_bits (A : Sites m L) (i : Fin m) (c b : Bool) (s : Code L) (a : Deg L) :
    Dyadic L (CFourTransfer.read A i c b s a) := by sorry

theorem all_bits (A : Sites m L) (J : Finset (Fin m)) (p : Bits m) (U : Finset (Fin m))
    (i j : Vars J L) : Dyadic L (matrix A J p U i j) := by sorry

theorem coefficient_bits (A : Sites m L) (J : Finset (Fin m)) (p : Bits m)
    (U : Finset (Fin m)) (i j : Vars J L) :
    ∃ z : ℤ, |(z:ℝ)| ≤ 2^(1000*L^2) ∧ matrix A J p U i j = (z:ℝ)/2^(500*L^2) := by sorry

end FourierSchur.CFourBits

namespace FourierSchur.CFourBits
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer CFour

local instance {m : ℕ} (J : Finset (Fin m)) (L : ℕ) : DecidableEq (Vars J L) :=
  blockDecEq J (Memory J L)

/-- The size, coefficient and norm claims of C.4 on every whole-site interval.
The matrix is obtained by actual restriction from the same full system. -/
theorem lemma_C_4_numeric {m L : ℕ} (A : Sites m L) (p : Bits m) (U J : Finset (Fin m))
    (h : Interval J) :
    Fintype.card (Vars J L) = J.card * width L ∧
    EuclideanLE (rounded A - E A.x (shiftScale (size L))) (1/size L^80) ∧
    matrix A J p U = (matrix A univ p U).submatrix (embed J) (embed J) ∧
    (∀ i j, ∃ z : ℤ, |(z:ℝ)| ≤ 2^(1000*L^2) ∧ matrix A J p U i j = (z:ℝ)/2^(500*L^2)) ∧
    IsUnit (matrix A J p U).det ∧
    EuclideanLE (matrix A J p U) ((2:ℝ)^(7500*L^2)) ∧
    EuclideanLE (matrix A J p U)⁻¹ ((2:ℝ)^(7500*L^2)) := by sorry

end FourierSchur.CFourBits

end
end

-- Fock Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The polynomial times Gaussian domain of §7.1
Finite occupation vectors have precisely the wavefunctions in the
complex linear span of data basis vectors times coordinate monomials
times the Gaussian vacuum.  Both directions use the position action.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockPolynomial

open FourierSchur.HermiteState FourierSchur.Fock FourierSchur.FockCoordinate
open FourierSchur.Oscillator FourierSchur.FockFields
open scoped Real Classical

abbrev Coordinate (X M : Type*) := X → (M → ℝ) → ℂ

variable {X M : Type*} [Fintype M]

def transform (X M : Type*) [Fintype M] : Vec (Joint X M) →ₗ[ℂ] Coordinate X M where
  toFun v x q := readout x q v
  map_add' a b := by funext x q; exact map_add (readout x q) a b
  map_smul' c a := by funext x q; exact map_smul (readout x q) c a

theorem transform_apply (v : Vec (Joint X M)) (x : X) (q : M → ℝ) :
    transform X M v x q = readout x q v := by sorry

def vacuumFunction (q : M → ℝ) : ℂ :=
  ∏ i, ((Real.pi ^ (-(1:ℝ)/4) * Real.exp (-(q i ^ 2)/2) : ℝ) : ℂ)

def monomial (x : X) (n : M → ℕ) : Coordinate X M :=
  fun y q => if y = x then (∏ i, (q i : ℂ) ^ n i) * vacuumFunction q else 0

def domain (X M : Type*) [Fintype M] : Submodule ℂ (Coordinate X M) :=
  Submodule.span ℂ (Set.range fun z : Joint X M => monomial z.1 z.2)

theorem monomial_mem (x : X) (n : M → ℕ) : monomial x n ∈ domain X M := by sorry

theorem vacuum_transform (x : X) :
    transform X M (basis (x,0)) = monomial x 0 := by sorry

def multiply (m : M) : Module.End ℂ (Coordinate X M) where
  toFun f x q := (q m : ℂ) * f x q
  map_add' f g := by funext x q; exact mul_add _ _ _
  map_smul' c f := by funext x q; exact mul_left_comm _ _ _

omit [Fintype M] in
theorem multiply_apply (m : M) (f : Coordinate X M) (x : X) (q : M → ℝ) :
    multiply m f x q = (q m : ℂ) * f x q := by sorry

variable [DecidableEq M]

theorem transform_position (v : Vec (Joint X M)) (m : M) :
    transform X M (act (position m) v) = multiply m (transform X M v) := by sorry

theorem multiply_monomial (x : X) (n : M → ℕ) (m : M) :
    multiply m (monomial x n) = monomial x (up m n) := by sorry

theorem domain_multiply (m : M) (f : Coordinate X M) (h : f ∈ domain X M) :
    multiply m f ∈ domain X M := by sorry

omit [Fintype M] in
theorem lower_le (m : M) (n : M → ℕ) (i : M) : down m n i ≤ n i := by sorry

theorem lower_sum (m : M) (n : M → ℕ) (hn : n m ≠ 0) :
    (∑ i, down m n i) < ∑ i, n i := by sorry

/-- Raising an occupation may use both the previous state and its
lowering. No nonempty-mode assumption is needed. -/
theorem level_induction (P : (M → ℕ) → Prop) (hz : P 0)
    (hs : ∀ n m, P n → P (down m n) → P (up m n)) (n : M → ℕ) : P n := by sorry

theorem monomial_range (x : X) (n : M → ℕ) :
    monomial x n ∈ LinearMap.range (transform X M) := by sorry

theorem transform_raise (x : X) (n : M → ℕ) (m : M)
    (hn : transform X M (basis (x,n)) ∈ domain X M)
    (hd : transform X M (basis (x,down m n)) ∈ domain X M) :
    transform X M (basis (x,up m n)) ∈ domain X M := by sorry

theorem basis_domain (x : X) (n : M → ℕ) :
    transform X M (basis (x,n)) ∈ domain X M := by sorry

theorem transform_mem (v : Vec (Joint X M)) : transform X M v ∈ domain X M := by sorry

omit [DecidableEq M] in
/-- Exact characterization of the finite occupation domain in coordinates. -/
theorem range_transform (X M : Type*) [Fintype M] :
    LinearMap.range (transform X M) = domain X M := by sorry

omit [DecidableEq M] in
theorem transform_injective (X M : Type*) [Fintype M] :
    Function.Injective (transform X M) := by sorry

/-- The same transformation with codomain restricted to polynomial
times Gaussian functions is a linear equivalence. -/
def coordinateEquiv (X M : Type*) [Fintype M] :
    Vec (Joint X M) ≃ₗ[ℂ] domain X M :=
  LinearEquiv.ofBijective ((transform X M).codRestrict (domain X M) transform_mem) (by
    constructor
    · exact fun v w h => transform_injective X M (congrArg Subtype.val h)
    · intro f
      have h : f.val ∈ LinearMap.range (transform X M) := by
        rw [range_transform]
        exact f.property
      obtain ⟨v,hv⟩ := h
      exact ⟨v,Subtype.ext hv⟩)

omit [DecidableEq M] in
theorem coordinateEquiv_apply (v : Vec (Joint X M)) (x : X) (q : M → ℝ) :
    (coordinateEquiv X M v).val x q = readout x q v := by sorry

/-- The coordinate momentum operator also preserves the polynomial domain. -/
theorem domain_momentum (m : M) (f : Coordinate X M) (hf : f ∈ domain X M) :
    (fun x q => -Complex.I * deriv (fun t => f x (Function.update q m t)) (q m)) ∈
      domain X M := by sorry

end FourierSchur.FockPolynomial

end
end
