import Reference.Interactions.TwoGroupLaplacian
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Reference.Interactions.CollectiveOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Operator.Banach

-- Twist Sites Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Simultaneous conjugation of the three braid relations -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open NormedSpace FourierSchur.ModeDecomposition

variable {R : Type*} [CStarAlgebra R]

def turn (N : R) (x : ℝ) (X : R) : R := rotation N x * X * rotation N (-x)

theorem rot_cancel (N : R) (x : ℝ) : rotation N (-x) * rotation N x = 1 := by sorry

theorem rot_add (N : R) (x y : ℝ) : rotation N (x + y) = rotation N x * rotation N y := by sorry

theorem rot_sum {N M : R} (h : Commute N M) (x : ℝ) :
    rotation (N + M) x = rotation N x * rotation M x := by sorry

theorem turn_add (N : R) (x : ℝ) (X Y : R) :
    turn N x (X + Y) = turn N x X + turn N x Y := by sorry

theorem turn_mul (N : R) (x : ℝ) (X Y : R) :
    turn N x (X * Y) = turn N x X * turn N x Y := by sorry

theorem turn_comp (N : R) (x y : ℝ) (X : R) :
    turn N x (turn N y X) = turn N (x + y) X := by sorry

theorem turn_commute {X Y : R} (h : Commute X Y) (N : R) (x : ℝ) :
    Commute (turn N x X) (turn N x Y) := by sorry

theorem turn_fixed {N X : R} (h : Commute N X) (x : ℝ) : turn N x X = X := by sorry

theorem turn_sum {N M : R} (h : Commute N M) (x : ℝ) (X : R) :
    turn (N + M) x X = turn N x (turn M x X) := by sorry

theorem turn_other {N M X : R} (h : Commute N M) (hx : Commute M X) (x y : ℝ) :
    turn M x (turn N y X) = turn N y X := by sorry

theorem turn_difference {N M Y : R} (h : Commute N M) (hy : Commute (N + M) Y) (x y : ℝ) :
    turn M x (turn N y Y) = turn M (x-y) Y := by sorry

theorem turn_merge {N M X Z : R} (h : Commute N M)
    (hx : Commute M X) (hz : Commute N Z) (t : ℝ) :
    turn (N + M) t (X + Z) = turn N t X + turn M t Z := by sorry

/-- Independent absolute angles at B and C produce the relative angle on BC. -/
theorem turn_braid {N M X Y Z : R} (h : Commute N M)
    (hx : Commute M X) (hy : Commute (N+M) Y) (hz : Commute N Z)
    (hab : Commute X (Y+Z)) (hac : Commute Z (X+Y)) (x y : ℝ) :
    Commute (turn N y X) (turn M (x-y) Y + turn M x Z) ∧
      Commute (turn M x Z) (turn N y X + turn M (x-y) Y) := by sorry

end FourierSchur.TwistSites

end
end

-- Two Groups Factor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The integrating factor on a horizontal Laplace ray

Factoring out s^(ipu) at infinity gives a factor tending to one.
On a ray through the j-th frequency, factoring out s^(imⱼu)
at zero gives the exponential of a signed argument sum.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsFactor
open Filter Topology Complex TwoGroups TwoGroupsIntegral

variable {ι : Type*} [Fintype ι]

def factor (d : ι → ℤ) (a u s : ℝ) :=
  Complex.exp (I * u * ∑ l, Complex.log (pole d a l s))

def Adjacent (d : ι → ℤ) := ∀ j l, d j - d l = 0 ∨ d j - d l = 1 ∨ d j - d l = -1

def balance (d : ι → ℤ) (j : ι) : ℝ := ∑ l, ((d j - d l : ℤ):ℝ)

omit [Fintype ι] in
theorem slit (d : ι → ℤ) (a : ℝ) (l : ι) {s : ℝ} (hs : 0 < s) :
    pole d a l s ∈ slitPlane := by sorry

theorem factor_deriv (d : ι → ℤ) (a u : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (factor d a u) (factor d a u s *
      (I*u * ∑ l, 1 / pole d a l s)) s := by sorry

omit [Fintype ι] in
theorem log_infty (d : ι → ℤ) (a : ℝ) (l : ι) :
    Tendsto (fun s : ℝ => Complex.log (pole d a l s) - (Real.log s:ℂ)) atTop (𝓝 0) := by sorry

theorem factor_infty (d : ι → ℤ) (a u : ℝ) :
    Tendsto (fun s => factor d a u s * osc (-(Fintype.card ι * u)) s) atTop (𝓝 1) := by sorry

omit [Fintype ι] in
theorem log_zero {d : ι → ℤ} (hd : Adjacent d) (j l : ι) :
    Tendsto (fun s : ℝ => Complex.log (pole d (d j) l s) -
      if d l = d j then (Real.log s:ℂ) else 0) (𝓝[>] 0)
      (𝓝 ((Real.pi / 2 : ℂ) * I * (↑(d j - d l):ℂ))) := by sorry

theorem factor_zero {d : ι → ℤ} (hd : Adjacent d) (u : ℝ) (j : ι) :
    Tendsto (fun s => factor d (d j) u s * osc (-(mult d j * u)) s) (𝓝[>] 0)
      (𝓝 (Complex.exp (-(Real.pi:ℂ)*u/2 * balance d j))) := by sorry

end FourierSchur.TwoGroupsFactor

end
end

-- Connection Commute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Commuting regularized transport (Lemmas 6.3 and F.6)

The coefficients of the differential equation control the commutant
of the fundamental solution. The same statement survives removal of
the endpoint frames and passage to the limit in operator norm.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ConnectionCommute
open Set Filter Connection Transport
open scoped Topology

variable {A : Type*} [CStarAlgebra A]

theorem flow {U H : ℝ → A} {S : Set ℝ} (ho : IsOpen S)
    (hc : IsPreconnected S) (hH : ∀ t ∈ S, star (H t) = -H t)
    (hU : ∀ t ∈ S, HasDerivAt U (H t * U t) t)
    {s : ℝ} (hs : s ∈ S) (hs₀ : U s = 1)
    {Z : A} (hZ : ∀ t ∈ S, Commute (H t) Z) (t : ℝ) (ht : t ∈ S) : Commute (U t) Z := by sorry

theorem commute_inverse {X Z : A} (h : Commute X Z) (hu : X ∈ unitary A) :
    Commute (star X) Z := by sorry

theorem limit_closed {Z W : A} {F : ℝ → A}
    (ht : Tendsto F (𝓝[>] 0) (𝓝 W)) (hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), Commute (F t) Z) :
    Commute W Z := by sorry

/-- The actual connection matrix in (6.2), using skew residues. -/
def Phi (X Y W : A) : Prop :=
  star X = -X ∧ star Y = -Y ∧ W ∈ unitary A ∧
    ∃ U : ℝ → A, U (1/2) = 1 ∧
      (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t) ∧
      Tendsto (transport (stripped X U) (stripped Y (fun t => U (1-t)))) (𝓝[>] 0) (𝓝 W)

/-- The actual connection matrix in (6.3), using its three Fourier modes. -/
def Split (B P Q W : A) : Prop :=
  star B = -B ∧ star P = -Q ∧ W ∈ unitary A ∧
    ∃ U : ℝ → A, U 1 = 1 ∧
      (∀ t > (0:ℝ), HasDerivAt U (twist B P Q t * U t) t) ∧
      Tendsto (transport (stripped (B+P+Q) U) (Infinity.framed B U)) (𝓝[>] 0) (𝓝 W)

theorem exists_phi [Nontrivial A] {X Y : A} (hX : star X = -X) (hY : star Y = -Y) :
    ∃ W, Phi X Y W := by sorry

theorem exists_split [Nontrivial A] {B P Q : A} (hB : star B = -B) (hP : star P = -Q) :
    ∃ W, Split B P Q W := by sorry

theorem Phi.invariant {X Y W Z : A} (h : Phi X Y W) (hx : Commute X Z) (hy : Commute Y Z) :
    Commute W Z := by sorry

theorem Phi.commute {X Y W X' Y' W' : A} (h : Phi X Y W) (g : Phi X' Y' W')
    (hxx : Commute X X') (hxy : Commute X Y') (hyx : Commute Y X') (hyy : Commute Y Y') :
    Commute W W' := by sorry

theorem Split.invariant {B P Q W Z : A} (h : Split B P Q W)
    (hb : Commute B Z) (hp : Commute P Z) (hq : Commute Q Z) : Commute W Z := by sorry

theorem Split.commute {B P Q W B' P' Q' W' : A} (h : Split B P Q W) (g : Split B' P' Q' W')
    (hc : ∀ x ∈ ({B,P,Q} : Set A), ∀ y ∈ ({B',P',Q'} : Set A), Commute x y) :
    Commute W W' := by sorry

end FourierSchur.ConnectionCommute

end
end

-- Site Connection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Specializing the endpoint theorem to Definition 6.2
The block generators need satisfy only the matrix-unit commutator, adjoint and
disjointness identities. We derive the allowed transitions and identify the
infinite endpoint frame with the sum of the two child couplings.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SiteConnection

open FourierSchur.Collective FourierSchur.ModeDecomposition FourierSchur.Connection
open Finset

variable {A α ι : Type*} [CStarAlgebra A]

def omega (F G : α → α → A) (I : Finset α) : A := ∑ u ∈ I, ∑ v ∈ I, F u v * G v u

def count (G : α → α → A) (J : Finset α) : A := ∑ i ∈ J, G i i

theorem omega_self {F G : α → α → A} (hf : AdjointUnits F) (hg : AdjointUnits G)
    (hc : Independent F G) (I : Finset α) : IsSelfAdjoint (omega F G I) := by sorry

variable [DecidableEq α]

def charge (J : Finset α) (v : α) : ℤ := if v ∈ J then 1 else 0

theorem number_bracket {G : α → α → A} (hg : UnitsLaw G)
    (J : Finset α) (u v : α) :
    bracket (count G J) (G v u) = (((charge J v - charge J u : ℤ) : ℂ)) • G v u := by sorry

theorem term_bracket {F G : α → α → A} (hg : UnitsLaw G) (hc : Independent F G)
    (J : Finset α) (u v : α) :
    bracket (count G J) (F u v * G v u) =
      (((charge J v - charge J u : ℤ) : ℂ)) • (F u v * G v u) := by sorry

variable [Fintype ι]

theorem mul_number {E : ι → A} (hE : Resolution E) (n : ι → ℤ) (i : ι) :
    E i * number E n = (n i : ℂ) • E i := by sorry

theorem off_mode {E : ι → A} (hE : Resolution E) (n : ι → ℤ)
    {X : A} {d : ℤ} (hX : bracket (number E n) X = (d : ℂ) • X)
    (i j : ι) (hne : n i - n j ≠ d) : E i * X * E j = 0 := by sorry

theorem mode_project {E : ι → A} (hE : Resolution E) (n : ι → ℤ)
    {X : A} {d : ℤ} (hX : bracket (number E n) X = (d : ℂ) • X) (k : ℤ) :
    mode E n X k = if d = k then X else 0 := by sorry

theorem omega_adjacent {F G : α → α → A} (hg : UnitsLaw G) (hc : Independent F G)
    (I J : Finset α) {E : ι → A} (hE : Resolution E) {n : ι → ℤ} (hn : number E n = count G J) :
    Adjacent E n (omega F G I) := by sorry

theorem mode_add (E : ι → A) (n : ι → ℤ) (X Y : A) (k : ℤ) :
    mode E n (X+Y) k = mode E n X k + mode E n Y k := by sorry

theorem mode_terms {β : Type*} (E : ι → A) (n : ι → ℤ) (f : β → A) (s : Finset β) (k : ℤ) :
    mode E n (∑ i ∈ s, f i) k = ∑ i ∈ s, mode E n (f i) k := by sorry

theorem mode_residue (E : ι → A) (n : ι → ℤ) (H : A) (h : ℝ) (k : ℤ) :
    mode E n (residue h H) k = residue h (mode E n H k) := by sorry

theorem omega_children {F G : α → α → A} (hg : UnitsLaw G) (hc : Independent F G)
    (I J : Finset α) {E : ι → A} (hE : Resolution E) {n : ι → ℤ} (hn : number E n = count G J) :
    mode E n (omega F G I) 0 =
      omega F G (I.filter fun u => u ∉ J) + omega F G (I.filter fun u => u ∈ J) := by sorry

/-- Theorem F.1 for the exact alphabet bisection (6.3), including the
    identification of the outgoing frame with the two child couplings. -/
theorem alphabet_connection [Nontrivial A] {F G : α → α → A} (hg : UnitsLaw G)
    (hc : Independent F G) (hf : AdjointUnits F) (hg' : AdjointUnits G)
    (I J : Finset α) {E : ι → A} (hE : Resolution E) {n : ι → ℤ}
    (hn : number E n = count G J) (h : ℝ) :
    ∃ U : ℝ → A, U 1 = 1 ∧ (∀ t > (0:ℝ), U t ∈ unitary A) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (count G J) t * residue h (omega F G I) *
        rotation (count G J) (-t) * U t)) t) ∧
      Regularized (stripped (residue h (omega F G I)) U)
        (Infinity.framed (residue h
          (omega F G (I.filter fun u => u ∉ J) + omega F G (I.filter fun u => u ∈ J))) U)
        (2*(|h| * ‖omega F G I‖)*(3+4*(|h| * ‖omega F G I‖))) := by sorry

end FourierSchur.SiteConnection

end
end

-- Two Groups Equation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The exact Laplace transform in F.3

The incoming asymptotic determines the constants of integration despite
the oscillation of s^(ipu). All derivatives use the real coordinate s
of a horizontal ray. Taking the ray height as a free parameter gives
the formula on the entire right half-plane.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsEquation
open Filter Topology Complex TwoGroups TwoGroupsIntegral TwoGroupsAbel TwoGroupsFactor
open TwoGroupsLaplace

variable {ι : Type*} [Fintype ι] {d : ι → ℤ} {u : ℝ} {f : ι → ℝ → ℂ}

theorem incoming (h : Solution d u f) (a : ℝ) (j : ι) :
    Tendsto (fun x => osc (-(Fintype.card ι * u)) x * gauged a f j x) (𝓝[>] 0) (𝓝 1) := by sorry

theorem leading (h : Solution d u f) (a : ℝ) (j : ι) :
    Tendsto (fun s => osc (Fintype.card ι * u) s * product d a f j s)
      atTop (𝓝 (gamma (Fintype.card ι * u))) := by sorry

theorem products_equal (h : Solution d u f) (a : ℝ) (j l : ι) {s : ℝ} (hs : 0 < s) :
    product d a f j s = product d a f l s := by sorry

theorem common (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    (∑ l, 1 / pole d a l s) * product d a f j s = ∑ l, lap (gauged a f l) s := by sorry

theorem conserved (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r => factor d a u r * product d a f j r) 0 s := by sorry

theorem laplace (h : Solution d u f) (a : ℝ) (j : ι) {s : ℝ} (hs : 0 < s) :
    factor d a u s * product d a f j s = gamma (Fintype.card ι * u) := by sorry

end FourierSchur.TwoGroupsEquation

end
end

-- Twist Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Three-frequency coupling data for the flat connection -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistData

open FourierSchur.ConnectionCommute

structure Signal (A : Type*) [CStarAlgebra A] where
  b : A
  p : A
  q : A
  hb : star b = -b
  hp : star p = -q

variable {A : Type*} [CStarAlgebra A]

def Signal.value (X : Signal A) : A := X.b+X.p+X.q

def Signal.wave (X : Signal A) : ℝ → A := Infinity.field X.b X.p X.q

def Signal.coeff (X : Signal A) : ℝ → A := Connection.twist X.b X.p X.q

def Signal.limit (X : Signal A) (W : A) : Prop := Split X.b X.p X.q W

def combine (X Y : Signal A) : Signal A where
  b := X.b+Y.b
  p := X.p+Y.p
  q := X.q+Y.q
  hb := by rw [star_add,X.hb,Y.hb]; abel
  hp := by rw [star_add,X.hp,Y.hp]; abel

structure Relations (X Y Z : Signal A) : Prop where
  ab : ∀ x y : ℝ, Commute (X.wave y) (Y.wave (x-y) + Z.wave x)
  ac : ∀ x y : ℝ, Commute (Z.wave x) (X.wave y + Y.wave (x-y))

def Binary (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ (X Y Z : Signal A) (F G U V W T : A), Relations X Y Z →
    Phi X.value Y.value F → Phi X.b Y.b G →
    X.limit U → Y.limit V → (combine X Z).limit W → (combine Y Z).limit T →
    V * W * F = G * U * T

end FourierSchur.TwistData

end
end

-- Twist Sites Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The product rule for regularized two-pole transports
The product solution is normalized at the same base point. The endpoint
frames split because both residues of one equation commute with both of
the other. The finite cutoff identity is passed to the regularized limit.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open Filter Topology Set NormedSpace FourierSchur.Connection FourierSchur.Transport
open FourierSchur.ConnectionCommute

variable {R : Type*} [CStarAlgebra R]

structure Solution (X Y : R) (U : ℝ → R) : Prop where
  skewX : star X = -X
  skewY : star Y = -Y
  base : U (1/2) = 1
  deriv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt U (phi X Y t * U t) t

variable {X Y P Q Z F G : R} {U V : ℝ → R}

theorem Solution.skew (h : Solution X Y U) (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) :
    star (phi X Y t) = -phi X Y t := by sorry

theorem half_mem : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by sorry

theorem Solution.unit (h : Solution X Y U) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    U t ∈ unitary R := by sorry

theorem Solution.invariant (h : Solution X Y U) (hx : Commute X Z) (hy : Commute Y Z)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : Commute (U t) Z := by sorry

theorem Solution.product (h : Solution X Y U) (k : Solution P Q V)
    (hxp : Commute X P) (hxq : Commute X Q) (hyp : Commute Y P) (hyq : Commute Y Q) :
    Solution (X+P) (Y+Q) (fun t => U t * V t) := by sorry

theorem strip_mul (hx : Commute X P) (t : ℝ) (hu : Commute (U t) P) (V : ℝ → R) :
    stripped (X+P) (fun r => U r * V r) t = stripped X U t * stripped P V t := by sorry

theorem strip_invariant (hx : Commute X Z) (t : ℝ) (hu : Commute (U t) Z) :
    Commute (stripped X U t) Z := by sorry

theorem product_reorder {a b c e : R} (hac : Commute a c) (hae : Commute a e)
    (ha : a ∈ unitary R) (hc : c ∈ unitary R) :
    b * star a * (e * star c) = b * e * star (a * c) := by sorry

theorem finite_product (h : Solution X Y U) (k : Solution P Q V)
    (hxp : Commute X P) (hxq : Commute X Q) (hyp : Commute Y P) (hyq : Commute Y Q)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    transport (stripped X U) (stripped Y (fun r => U (1-r))) t *
      transport (stripped P V) (stripped Q (fun r => V (1-r))) t =
    transport (stripped (X+P) (fun r => U r * V r))
      (stripped (Y+Q) (fun r => U (1-r) * V (1-r))) t := by sorry

theorem phi_product (hxp : Commute X P) (hxq : Commute X Q) (hyp : Commute Y P) (hyq : Commute Y Q)
    (hf : Phi X Y F) (hg : Phi P Q G) : Phi (X+P) (Y+Q) (F*G) := by sorry

end FourierSchur.TwistSites

end
end

-- Two Groups Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A solution-level characterization of the regularized half-line transport

The comparison works in every C*-algebra. The test solution need not be
unitary, so in matrix algebras it can encode just a column.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsFrame
open Filter Topology Set Connection ConnectionCommute NormedSpace Transport TwoGroups

variable {A : Type*} [CStarAlgebra A]

theorem orbit {B : A} (hB : star B = -B) {V : ℝ → A}
    (hd : ∀ t : ℝ, HasDerivAt V (B * V t) t) (t : ℝ) : exp (t • B) * V 0 = V t := by sorry

theorem eigen {B X : A} (hB : star B = -B) {b : ℝ} (hx : B * X = (Complex.I*b) • X)
    (t : ℝ) : exp (t • B) * X = cis (b*t) • X := by sorry

theorem frame_eigen {B X : A} (hB : star B = -B) {b : ℝ}
    (hx : B * X = (Complex.I*b) • X) (x : ℝ) : Infinity.frame B x * X = osc b x • X := by sorry

theorem remove (B : A) (U : ℝ → A) (t : ℝ) :
    Infinity.frame B t * stripped B U t = U t := by sorry

theorem unframe_iff {B X : A} (hB : star B = -B) (U : ℝ → A) {L : Filter ℝ} :
    Tendsto (stripped B U) L (𝓝 X) ↔
      Tendsto (fun x => U x - Infinity.frame B x * X) L (𝓝 0) := by sorry

theorem carries {B P Q W X Y : A} (h : Split B P Q W) {V : ℝ → A}
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt V (twist B P Q t * V t) t)
    (hx : Tendsto (fun t => V t - Infinity.frame (B+P+Q) t * X) (𝓝[>] 0) (𝓝 0))
    (hy : Tendsto (fun t => V t - Infinity.frame B t * Y) atTop (𝓝 0)) :
    W * X = Y := by sorry

theorem fixed {B P Q W X : A} (h : Split B P Q W) {b : ℝ}
    (hb : B * X = (Complex.I*b) • X) (hp : P * X = 0) (hq : Q * X = 0) :
    W * X = X := by sorry

end FourierSchur.TwoGroupsFrame

end
end

-- Hilbert Connection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.1 on finite-dimensional complex Hilbert spaces
Use the finite spectral theorem to construct the required projectors. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HilbertConnection

open FourierSchur.Collective FourierSchur.ModeDecomposition FourierSchur.Connection
open FourierSchur.SiteConnection InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

abbrev Op (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] := V →L[ℂ] V

def proj [Fintype ι] (b : OrthonormalBasis ι ℂ V) (i : ι) : Op V :=
  rankOne ℂ (b i) (b i)

theorem resolution_of_basis [Fintype ι] (b : OrthonormalBasis ι ℂ V) :
    Resolution (proj b) := by sorry

theorem basis_representation [Fintype ι] (b : OrthonormalBasis ι ℂ V)
    (N : Op V) (n : ι → ℤ) (he : ∀ i, N (b i) = (n i : ℂ) • b i) :
    number (proj b) n = N := by sorry

variable {α : Type*}

theorem count_self {G : α → α → Op V} (hg : AdjointUnits G) (J : Finset α) :
    IsSelfAdjoint (SiteConnection.count G J) := by sorry

/-- The two-pole connection with the exact couplings from Definition 6.2. -/
theorem lemma_F_1_Phi [Nontrivial V] {F G H : α → α → Op V}
    (hf : AdjointUnits F) (hg : AdjointUnits G) (hh : AdjointUnits H)
    (hfg : Independent F G) (hgh : Independent G H) (I : Finset α) (h : ℝ) :
    ∃ U : ℝ → Op V, U (1/2) = 1 ∧ (∀ t ∈ Set.Ioo (0:ℝ) 1, U t ∈ unitary (Op V)) ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt U (phi (residue h (omega F G I))
        (residue h (omega G H I)) t * U t) t) ∧
      Regularized (stripped (residue h (omega F G I)) U)
        (stripped (residue h (omega G H I)) (fun t => U (1-t)))
        (2*|h| * (‖omega F G I‖ + ‖omega G H I‖)) := by sorry

variable [FiniteDimensional ℂ V]

def IntegerSpectrum (N : Op V) : Prop :=
  ∀ z : ℂ, Module.End.HasEigenvalue N.toLinearMap z → ∃ m : ℤ, z = (m : ℂ)

theorem resolution_of_integer_spectrum (N : Op V)
    (hN : IsSelfAdjoint N) (hi : IntegerSpectrum N) :
    ∃ (E : Fin (Module.finrank ℂ V) → Op V) (n : Fin (Module.finrank ℂ V) → ℤ),
      Resolution E ∧ number E n = N := by sorry

/-- The half-line part of F.1 under the stated hypotheses of Definition 6.2.
    Neither spectral projectors, a selection rule, nor a propagator are given. -/
theorem lemma_F_1_C [DecidableEq α] [Nontrivial V] {F G : α → α → Op V} (hg : UnitsLaw G)
    (hc : Independent F G) (hf : AdjointUnits F) (hg' : AdjointUnits G)
    (I J : Finset α) (hn : IntegerSpectrum (SiteConnection.count G J)) (h : ℝ) :
    ∃ U : ℝ → Op V, U 1 = 1 ∧ (∀ t > (0:ℝ), U t ∈ unitary (Op V)) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (SiteConnection.count G J) t *
        residue h (omega F G I) * rotation (SiteConnection.count G J) (-t) * U t)) t) ∧
      Regularized (stripped (residue h (omega F G I)) U)
        (Infinity.framed (residue h
          (omega F G (I.filter fun u => u ∉ J) + omega F G (I.filter fun u => u ∈ J))) U)
        (2*(|h| * ‖omega F G I‖)*(3+4*(|h| * ‖omega F G I‖))) := by sorry

end FourierSchur.HilbertConnection

end
end

-- Two Groups Asymptotic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.3 and equation (F.2)

Equating the Laplace limits on the ray through each frequency determines
the outgoing constants, including their phases. The hypotheses of the
main statement are just the two integer levels, the equation, and the
prescribed incoming asymptotic.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsAsymptotic
open Filter Topology Complex Transport TwoGroups TwoGroupsWave TwoGroupsIntegral
open TwoGroupsAbel TwoGroupsFactor TwoGroupsEquation

variable {ι : Type*} [Fintype ι] {d : ι → ℤ} {u : ℝ} {f : ι → ℝ → ℂ}

def coefficient (d : ι → ℤ) (u : ℝ) (j : ι) :=
  gamma (Fintype.card ι * u) / gamma (mult d j * u) *
    Complex.exp ((Real.pi:ℂ)*u/2 * balance d j)

theorem gamma_ne (b : ℝ) : gamma b ≠ 0 := by sorry

theorem identify (hd : Adjacent d) (h : Solution d u f) (j : ι) {c : ℂ}
    (hc : Tendsto (amp d u f j j) atTop (𝓝 c)) :
    c = coefficient d u j := by sorry

theorem amplitude (hd : Adjacent d) (h : Solution d u f) (j : ι) :
    Tendsto (amp d u f j j) atTop (𝓝 (coefficient d u j)) := by sorry

theorem expansion (hd : Adjacent d) (h : Solution d u f) (j : ι) :
    Tendsto (fun x => f j x - cis (d j*x) * osc (mult d j*u) x * coefficient d u j)
      atTop (𝓝 0) := by sorry

theorem osc_power (b : ℝ) {x : ℝ} (hx : 0 < x) :
    osc b x = (x:ℂ) ^ (I*b) := by sorry

theorem balance_sign (hd : Adjacent d) (j : ι) :
    (balance d j:ℂ) = ∑ l, (↑(Int.sign (d j - d l)):ℂ) := by sorry

theorem eq_F_2 (hd : Adjacent d) (h : Solution d u f) (j : ι) :
    Tendsto (fun x : ℝ => f j x -
      Complex.exp (I*d j*x) * (x:ℂ) ^ (I*mult d j*u) *
        (Complex.Gamma (1+I*Fintype.card ι*u) / Complex.Gamma (1+I*mult d j*u)) *
        Complex.exp ((Real.pi:ℂ)*u/2 * ∑ l, (↑(Int.sign (d j - d l)):ℂ))) atTop (𝓝 0) := by sorry

theorem lemma_F_3 (hd : ∃ r : ℤ, ∀ j, d j = r ∨ d j = r+1)
    (hf : ∀ j x, 0 < x → HasDerivAt (f j)
      (I*d j*f j x + I*u/x * ∑ l, f l x) x)
    (h0 : ∀ j, Tendsto (fun x : ℝ => f j x - (x:ℂ) ^ (I*Fintype.card ι*u))
      (𝓝[>] 0) (𝓝 0)) (j : ι) :
    Tendsto (fun x : ℝ => f j x -
      Complex.exp (I*d j*x) * (x:ℂ) ^ (I*mult d j*u) *
        (Complex.Gamma (1+I*Fintype.card ι*u) / Complex.Gamma (1+I*mult d j*u)) *
        Complex.exp ((Real.pi:ℂ)*u/2 * ∑ l, (↑(Int.sign (d j - d l)):ℂ))) atTop (𝓝 0) := by sorry

end FourierSchur.TwoGroupsAsymptotic

end
end

-- Two Groups Existence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Existence in Lemma F.3

Solve a skew-adjoint matrix equation with a simple pole at zero. Its
incoming frame limit is unitary, so prescribing the all-ones column at
the pole gives an actual solution for every frequency list.
-/
set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace FourierSchur.TwoGroupsExistence
open Filter Topology Set Connection TwoGroups TwoGroupsFrame Matrix Complex

theorem regular {A : Type*} [CStarAlgebra A] [Nontrivial A] {B D : A}
    (hb : star B = -B) (hd : star D = -D) (X : A) :
    ∃ F : ℝ → A, (∀ t : ℝ, 0 < t → HasDerivAt F ((t⁻¹ • B + D) * F t) t) ∧
      Tendsto (fun t => F t - Infinity.frame B t * X) (𝓝[>] 0) (𝓝 0) := by sorry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def allOnes (ι : Type*) : Matrix ι ι ℂ := Matrix.of fun _ _ => 1

def rankOne (ι : Type*) (u : ℝ) := (I*u) • allOnes ι

def frequencies (d : ι → ℤ) := diagonal (fun j => I * d j)

omit [Fintype ι] [DecidableEq ι] in
theorem rankOne_skew (u : ℝ) : star (rankOne ι u) = -(rankOne ι u) := by sorry

omit [Fintype ι] in
theorem frequencies_skew (d : ι → ℤ) : star (frequencies d) = -frequencies d := by sorry

omit [DecidableEq ι] in
theorem incoming_vector (u : ℝ) :
    rankOne ι u * allOnes ι = (I*(↑(Fintype.card ι * u:ℝ))) • allOnes ι := by sorry

theorem entries (d : ι → ℤ) (u : ℝ) (X : Matrix ι ι ℂ) (x : ℝ) (j l : ι) :
    ((x⁻¹ • rankOne ι u + frequencies d) * X) j l =
      I * d j * X j l + I * u / x * ∑ k, X k l := by sorry

theorem exists_solution [Nonempty ι] (d : ι → ℤ) (u : ℝ) :
    ∃ f : ι → ℝ → ℂ, Solution d u f := by sorry

end FourierSchur.TwoGroupsExistence

end
end

-- Holomorphic Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4, holomorphic propagation on regular intervals

Volterra iteration gives a majorant with a factorial denominator.
It yields normal convergence in the complex parameter on every disc
and locally uniform convergence of the time derivatives.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.HolomorphicFlow
open Set Filter MeasureTheory
open scoped Topology

variable {A : Type*} [CStarAlgebra A]
variable {K : ℝ} {D : ℝ → A}

/-- Unscaled time-ordered integrals, with the later coefficient on the left. -/
def coeff (D : ℝ → A) : ℕ → ℝ → A
  | 0 => fun _ => 1
  | n+1 => fun s => ∫ t in (0:ℝ)..s, D t * coeff D n t

theorem coeff_continuous (hc : Continuous D) (n : ℕ) : Continuous (coeff D n) := by sorry

theorem coeff_deriv (hc : Continuous D) (n : ℕ) (s : ℝ) :
    HasDerivAt (coeff D (n+1)) (D s * coeff D n s) s := by sorry

def term (D : ℝ → A) (n : ℕ) (s : ℝ) (z : ℂ) : A := z^n • coeff D n s

theorem term_deriv (hc : Continuous D) (n : ℕ) (s : ℝ) (z : ℂ) :
    HasDerivAt (fun t => term D (n+1) t z) ((z • D s) * term D n s z) s := by sorry

variable [Nontrivial A]

theorem coeff_bound (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K) (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ‖coeff D n s‖ ≤ (K*s)^n / n.factorial := by sorry

def solution (D : ℝ → A) (s : ℝ) (z : ℂ) : A := ∑' n, term D n s z

theorem majorant (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s T R : ℝ} {z : ℂ} (hs : 0 ≤ s) (hst : s ≤ T) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖term D n s z‖ ≤ (R*K*T)^n / n.factorial := by sorry

theorem exponential (r : ℝ) :
    HasSum (fun n : ℕ => r^n / n.factorial) (Real.exp r) := by sorry

theorem summable (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s : ℝ} (hs : 0 ≤ s) (z : ℂ) : Summable (fun n => term D n s z) := by sorry

theorem norm_bound (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s : ℝ} (hs : 0 ≤ s) (z : ℂ) : ‖solution D s z‖ ≤ Real.exp (‖z‖*K*s) := by sorry

theorem initial (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K) (z : ℂ) :
    solution D 0 z = 1 := by sorry

theorem entire (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s : ℝ} (hs : 0 ≤ s) : Differentiable ℂ (solution D s) := by sorry

theorem continuous_time (hc : Continuous D) (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    (z : ℂ) : ContinuousOn (fun s => solution D s z) (Ici 0) := by sorry

theorem time_deriv (hc : Continuous D) (hK : 0 ≤ K) (hb : ∀ s ≥ 0, ‖D s‖ ≤ K)
    {s : ℝ} (hs : 0 < s) (z : ℂ) :
    HasDerivAt (fun t => solution D t z) ((z • D s) * solution D s z) s := by sorry

theorem flow (D : ℝ → A) (hc : ContinuousOn D (Ici 0)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ s ≥ 0, ‖D s‖ ≤ K) :
    ∃ U : ℝ → ℂ → A, (∀ z, U 0 z = 1) ∧ (∀ s ≥ 0, Differentiable ℂ (U s)) ∧
      (∀ z, ContinuousOn (fun s => U s z) (Ici 0)) ∧
      (∀ s > 0, ∀ z, HasDerivAt (fun t => U t z) ((z • D s) * U s z) s) ∧
      (∀ s ≥ 0, ∀ z, ‖U s z‖ ≤ Real.exp (‖z‖*K*s)) := by sorry

end FourierSchur.HolomorphicFlow

end
end

-- Holomorphic Resolvent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4. Resolvent of a commutator

The C*-norm estimate uses a norming functional and differentiates its real
part on a unitary conjugacy orbit. In particular there is no dimension loss
from repeatedly converting the operator norm to a Hilbert–Schmidt norm.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicResolvent

open FourierSchur.Transport FourierSchur.ModeDecomposition NormedSpace
open scoped Ring

variable {A : Type*} [CStarAlgebra A] {K j : ℝ} {H : A} {z : ℂ}

def ad (H : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A H - (ContinuousLinearMap.mul ℂ A).flip H

theorem ad_apply (H x : A) : ad H x = H*x - x*H := by sorry

theorem ad_bound (H x : A) : ‖ad H x‖ ≤ 2*‖H‖*‖x‖ := by sorry

def orbit (H x : A) (t : ℝ) : A := rotation H t * x * star (rotation H t)

theorem orbit_zero (H x : A) : orbit H x 0 = x := by sorry

theorem orbit_derivative (hH : IsSelfAdjoint H) (x : A) :
    HasDerivAt (orbit H x) (Complex.I • ad H x) 0 := by sorry

theorem norm_support {g : A →L[ℂ] ℂ} (hg : ‖g‖ = 1) (y : A) : ‖g y‖ ≤ ‖y‖ := by sorry

theorem ad_real (hH : IsSelfAdjoint H) (x : A) {g : A →L[ℂ] ℂ}
    (hg : ‖g‖ = 1) (hx : g x = (‖x‖:ℂ)) : (g (ad H x)).im = 0 := by sorry

def pencil (H : A) (j : ℝ) (z : ℂ) : A →L[ℂ] A :=
  (j:ℂ) • (1 : A →L[ℂ] A) + (Complex.I * z) • ad H

theorem pencil_apply (H : A) (j : ℝ) (z : ℂ) (x : A) :
    pencil H j z x = (j:ℂ) • x + (Complex.I * z) • ad H x := by sorry

theorem lower (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) (hz : z ∈ Ω K) (x : A) :
    (j/2)*‖x‖ ≤ ‖pencil H j z x‖ := by sorry

variable [FiniteDimensional ℂ A]

theorem pencil_unit (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) (hz : z ∈ Ω K) : IsUnit (pencil H j z) := by sorry

def solve (H : A) (j : ℝ) (z : ℂ) : A →L[ℂ] A := (pencil H j z)⁻¹ʳ

theorem solves (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) (hz : z ∈ Ω K) (y : A) :
    pencil H j z (solve H j z y) = y := by sorry

theorem solve_bound (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) (hz : z ∈ Ω K) (y : A) :
    ‖solve H j z y‖ ≤ 2/j*‖y‖ := by sorry

theorem solve_diff (hK : 0 < K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (hj : 1 ≤ j) : DifferentiableOn ℂ (solve H j) (Ω K) := by sorry

end FourierSchur.HolomorphicResolvent

end
end

-- Mixed Connection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Definition 6.2 and Lemma F.1 on words with mixed defining and dual sites

Each occupied site has its own polarity. A defining site contributes |u⟩⟨v|,
a dual site contributes −|v⟩⟨u|. In particular blocks may straddle the
boundary between the defining word and the reversed dual word.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.MixedConnection

open FourierSchur.Collective FourierSchur.SiteConnection FourierSchur.HilbertConnection
open FourierSchur.Connection FourierSchur.ModeDecomposition

abbrev Space (S α : Type*) [Fintype S] [Fintype α] [DecidableEq S] :=
  EuclideanSpace ℂ (S → α)

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

def entry (a : S) (u v : α) : Matrix (S → α) (S → α) ℂ := Matrix.of fun x y =>
  if x a = u ∧ y = Function.update x a v then 1 else 0

def letter (a : S) (u v : α) : Op (Space S α) :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=S → α) (entry a u v)

theorem letter_apply (a : S) (u v : α) (f : Space S α) (x : S → α) :
    letter a u v f x = if x a = u then f (Function.update x a v) else 0 := by sorry

theorem letter_star (a : S) : AdjointUnits (letter (α:=α) a) := by sorry

theorem letter_product (a : S) (i j k l : α) :
    letter a i j * letter a k l = if j = k then letter a i l else 0 := by sorry

theorem letter_commute {a b : S} (hab : a ≠ b) (i j k l : α) :
    Commute (letter a i j) (letter b k l) := by sorry

def oriented (d : S → Bool) (a : S) : α → α → Op (Space S α) :=
  if d a then dual (letter a) else letter a

theorem oriented_law (d : S → Bool) (a : S) : UnitsLaw (oriented (α:=α) d a) := by sorry

theorem oriented_star (d : S → Bool) (a : S) : AdjointUnits (oriented (α:=α) d a) := by sorry

theorem oriented_commute (d : S → Bool) {a b : S} (hab : a ≠ b) :
    Independent (oriented (α:=α) d a) (oriented d b) := by sorry

def block (d : S → Bool) (A : Finset S) (u v : α) : Op (Space S α) :=
  ∑ a ∈ A, oriented d a u v

theorem block_law (d : S → Bool) (A : Finset S) : UnitsLaw (block (α:=α) d A) := by sorry

theorem block_star (d : S → Bool) (A : Finset S) : AdjointUnits (block (α:=α) d A) := by sorry

theorem block_commute (d : S → Bool) {A B : Finset S} (hab : Disjoint A B) :
    Independent (block (α:=α) d A) (block d B) := by sorry

def weight (d : S → Bool) (a : S) (u : α) (x : S → α) : ℤ :=
  if x a = u then if d a then -1 else 1 else 0

theorem oriented_diag (d : S → Bool) (a : S) (u : α) (f : Space S α) (x : S → α) :
    oriented d a u u f x = (weight d a u x : ℂ) * f x := by sorry

def total (d : S → Bool) (A : Finset S) (J : Finset α) (x : S → α) : ℤ :=
  ∑ i ∈ J, ∑ a ∈ A, weight d a i x

theorem count_apply (d : S → Bool) (A : Finset S) (J : Finset α)
    (f : Space S α) (x : S → α) :
    SiteConnection.count (block d A) J f x = (total d A J x : ℂ) * f x := by sorry

theorem integer_spectrum (d : S → Bool) (A : Finset S) (J : Finset α) :
    IntegerSpectrum (SiteConnection.count (block d A) J) := by sorry

def coupling (d : S → Bool) (A B : Finset S) (I : Finset α) : Op (Space S α) :=
  omega (block d A) (block d B) I

def numberOp (d : S → Bool) (A : Finset S) (J : Finset α) : Op (Space S α) :=
  SiteConnection.count (block d A) J

variable [Nonempty α]

theorem lemma_F_1_Phi (d : S → Bool) {A B C : Finset S}
    (hab : Disjoint A B) (hbc : Disjoint B C) (I : Finset α) (h : ℝ) :
    ∃ U : ℝ → Op (Space S α), U (1/2) = 1 ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, U t ∈ unitary (Op (Space S α))) ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt U (phi (residue h (coupling d A B I))
        (residue h (coupling d B C I)) t * U t) t) ∧
      Regularized (stripped (residue h (coupling d A B I)) U)
        (stripped (residue h (coupling d B C I)) (fun t => U (1-t)))
        (2*|h| * (‖coupling d A B I‖ + ‖coupling d B C I‖)) := by sorry

theorem lemma_F_1_C (d : S → Bool) {A B : Finset S} (hab : Disjoint A B)
    (I J : Finset α) (h : ℝ) :
    ∃ U : ℝ → Op (Space S α), U 1 = 1 ∧
      (∀ t > (0:ℝ), U t ∈ unitary (Op (Space S α))) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (numberOp d B J) t *
        residue h (coupling d A B I) * rotation (numberOp d B J) (-t) * U t)) t) ∧
      Regularized (stripped (residue h (coupling d A B I)) U)
        (Infinity.framed (residue h
          (coupling d A B (I.filter fun u => u ∉ J) + coupling d A B (I.filter fun u => u ∈ J))) U)
        (2*(|h| * ‖coupling d A B I‖)*(3+4*(|h| * ‖coupling d A B I‖))) := by sorry

theorem phi_truncation (d : S → Bool) {A B C : Finset S}
    (hab : Disjoint A B) (hbc : Disjoint B C) (I : Finset α) {h c L : ℝ}
    (hA : ‖residue h (coupling d A B I)‖ ≤ Real.exp (c*L))
    (hB : ‖residue h (coupling d B C I)‖ ≤ Real.exp (c*L)) :
    ∃ U : ℝ → Op (Space S α), U (1/2) = 1 ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, U t ∈ unitary (Op (Space S α))) ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt U (phi (residue h (coupling d A B I))
        (residue h (coupling d B C I)) t * U t) t) ∧
      Regularized (stripped (residue h (coupling d A B I)) U)
        (stripped (residue h (coupling d B C I)) (fun t => U (1-t)))
        (4*Real.exp (c*L)) := by sorry

theorem twist_truncation (d : S → Bool) {A B : Finset S} (hab : Disjoint A B)
    (I J : Finset α) {h c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hA : ‖residue h (coupling d A B I)‖ ≤ Real.exp (c*L)) :
    ∃ U : ℝ → Op (Space S α), U 1 = 1 ∧
      (∀ t > (0:ℝ), U t ∈ unitary (Op (Space S α))) ∧
      (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (rotation (numberOp d B J) t *
        residue h (coupling d A B I) * rotation (numberOp d B J) (-t) * U t)) t) ∧
      Regularized (stripped (residue h (coupling d A B I)) U)
        (Infinity.framed (residue h
          (coupling d A B (I.filter fun u => u ∉ J) + coupling d A B (I.filter fun u => u ∈ J))) U)
        (14*Real.exp (2*c*L)) := by sorry

end FourierSchur.MixedConnection

end
end

-- Two Groups Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A rank-one coupling inside an ambient C*-algebra

A family X of columns, possibly with other spectator registers, is
specified by the action of the field on each column. No independence
or normalization of this family is required.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsPacket
open Filter Topology Set Finset Transport TwoGroups TwoGroupsFactor TwoGroupsFrame
open TwoGroupsAsymptotic Complex

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι]

def packet (X : ι → A) (z : ι → ℂ) := ∑ j, z j • X j

def phases (d : ι → ℤ) (x : ℝ) (j l : ι) := cis (((d l:ℝ)-d j)*x)

def Columns (B P Q : A) (d : ι → ℤ) (u v : ℝ) (X : ι → A) : Prop :=
  ∀ (x : ℝ) (l : ι), Infinity.field B P Q x * X l =
    (I*v) • X l + (I*u) • packet X (fun j => phases d x j l)

variable {B P Q : A} {d : ι → ℤ} {u v : ℝ} {X : ι → A}

theorem packet_add (X : ι → A) (z w : ι → ℂ) :
    packet X (fun j => z j + w j) = packet X z + packet X w := by sorry

theorem packet_smul (X : ι → A) (a : ℂ) (z : ι → ℂ) :
    packet X (fun j => a * z j) = a • packet X z := by sorry

theorem packet_apply (C : A) (X : ι → A) (z : ι → ℂ) :
    C * packet X z = ∑ l, z l • (C * X l) := by sorry

theorem Columns.action (h : Columns B P Q d u v X) (x : ℝ) (z : ι → ℂ) :
    Infinity.field B P Q x * packet X z =
      packet X (fun j => I*v*z j + I*u * ∑ l, phases d x j l * z l) := by sorry

theorem Columns.initial (h : Columns B P Q d u v X) (z : ℂ) :
    (B+P+Q) * packet X (fun _ => z) =
      packet X (fun _ => I * ((Fintype.card ι * u+v : ℝ):ℂ) * z) := by sorry

omit [Fintype ι] in
theorem phases_pi (hd : Adjacent d) (j l : ι) :
    phases d Real.pi j l = if d l = d j then 1 else -1 := by sorry

theorem average (hd : Adjacent d) (j : ι) (z : ι → ℂ)
    (hz : ∀ l, d l = d j → z l = z j) :
    (∑ l, z l) + (∑ l, phases d Real.pi j l * z l) = 2 * mult d j * z j := by sorry

theorem Columns.out (h : Columns B P Q d u v X) (hd : Adjacent d) (z : ι → ℂ)
    (hz : ∀ j l, d l = d j → z l = z j) :
    B * packet X z = packet X (fun j => I * ((mult d j * u + v : ℝ):ℂ) * z j) := by sorry

theorem frame_packet {C : A} (hc : star C = -C) (X : ι → A) (a : ι → ℝ) (z : ι → ℂ)
    (h : ∀ y : ℝ, C * packet X (fun j => cis (a j*y)*z j) =
      packet X (fun j => I*a j * (cis (a j*y)*z j))) (x : ℝ) :
    Infinity.frame C x * packet X z = packet X (fun j => osc (a j) x * z j) := by sorry

end FourierSchur.TwoGroupsPacket

end
end

-- Holomorphic Boundary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Regular half-line evolution with skew-adjoint generators

At zero only continuity is assumed. The Gram identity on the open ray
extends to zero by its right-hand limit. Connectedness then upgrades a
one-sided isometry to a unitary even for an infinite-dimensional algebra.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicBoundary
open Set Filter Topology Connection Transport ModeDecomposition

variable {A : Type*} [CStarAlgebra A] {U V G : ℝ → A} {N : A}

theorem gram (hg : ∀ t > 0, star (G t) = -G t)
    (hu : ∀ t > 0, HasDerivAt U (G t * U t) t)
    (hv : ∀ t > 0, HasDerivAt V (G t * V t) t)
    (hU : ContinuousOn U (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (u₀ : U 0 = 1) (v₀ : V 0 = 1) (s : ℝ) (hs : 0 ≤ s) : star (U s) * V s = 1 := by sorry

theorem unit (hg : ∀ t > 0, star (G t) = -G t)
    (hu : ∀ t > 0, HasDerivAt U (G t * U t) t)
    (hU : ContinuousOn U (Ici 0)) (u₀ : U 0 = 1)
    (s : ℝ) (hs : 0 ≤ s) : U s ∈ unitary A := by sorry

theorem unique (hg : ∀ t > 0, star (G t) = -G t)
    (hu : ∀ t > 0, HasDerivAt U (G t * U t) t)
    (hv : ∀ t > 0, HasDerivAt V (G t * V t) t)
    (hU : ContinuousOn U (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (u₀ : U 0 = 1) (v₀ : V 0 = 1)
    (s : ℝ) (hs : 0 ≤ s) : U s = V s := by sorry

theorem rotation_star (hN : IsSelfAdjoint N) (s : ℝ) :
    star (rotation N s) = rotation N (-s) := by sorry

theorem rotation_inv (hN : IsSelfAdjoint N) (s : ℝ) :
    rotation N (-s) * rotation N s = 1 := by sorry

theorem rotation_continuous (N : A) : Continuous (rotation N) := by sorry

theorem rotation_left (N : A) (s : ℝ) :
    HasDerivAt (rotation N) ((Complex.I • N) * rotation N s) s := by sorry

theorem turn_norm (hN : IsSelfAdjoint N) (x : A) (s : ℝ) :
    ‖rotation N s * x * rotation N (-s)‖ = ‖x‖ := by sorry

theorem turn_skew (hN : IsSelfAdjoint N) (x : A) (hx : star x = -x) (s : ℝ) :
    star (rotation N s * x * rotation N (-s)) = -(rotation N s * x * rotation N (-s)) := by sorry

end FourierSchur.HolomorphicBoundary

end
end

-- Holomorphic Limit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Exponentially accurate endpoint corrections in Lemma F.4

Logarithmic distance s tends to infinity at either kind of endpoint. A
derivative bound C exp(−s) gives convergence uniformly in the complex
coupling z. It is enough to bound the corrected solution at one finite s.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicLimit

open Set Filter Topology FourierSchur.Transport FourierSchur.PhaseLog
open scoped ComplexConjugate

variable {A : Type*} [CStarAlgebra A] {K C D : ℝ}

structure Bounded (K C : ℝ) (F : ℂ → A) : Prop where
  diff : DifferentiableOn ℂ F (Ω K)
  bound : ∀ z ∈ Ω K, ‖F z‖ ≤ Real.exp C

theorem Bounded.mono {F : ℂ → A} (hf : Bounded K C F) (h : C ≤ D) : Bounded K D F := by sorry

theorem Bounded.mul {F G : ℂ → A} (hf : Bounded K C F) (hg : Bounded K D G) :
    Bounded K (C+D) (fun z => F z * G z) := by sorry

theorem Bounded.reflection {F : ℂ → A} (hf : Bounded K C F) :
    Bounded K C (fun z => star (F (conj z))) := by sorry

theorem omega_norm {z : ℂ} (hK : 2 ≤ K) (hz : z ∈ Ω K) : ‖z‖ ≤ 2 := by sorry

structure FastLimit (K C : ℝ) (U : ℝ → ℂ → A) : Prop where
  diff : ∀ s > 0, DifferentiableOn ℂ (U s) (Ω K)
  start : ∀ z ∈ Ω K, ‖U 1 z‖ ≤ Real.exp C
  decay : ∀ z ∈ Ω K, ∀ s > 0, ∃ v, HasDerivAt (fun r => U r z) v s ∧
    ‖v‖ ≤ Real.exp C * Real.exp (-s)

theorem FastLimit.point {U : ℝ → ℂ → A} (hu : FastLimit K C U) {z : ℂ}
    (hz : z ∈ Ω K) :
    ∃ u : A, ‖u‖ ≤ Real.exp (C+1) ∧
      ∀ s ≥ 1, ‖U s z - u‖ ≤ Real.exp C * Real.exp (-s) := by sorry

theorem FastLimit.exists_limit {U : ℝ → ℂ → A} (hu : FastLimit K C U) :
    ∃ F : ℂ → A, Bounded K (C+1) F ∧
      ∀ z ∈ Ω K, Tendsto (fun s => U s z) atTop (𝓝 (F z)) := by sorry

end FourierSchur.HolomorphicLimit

end
end

-- Twist Sites Algebra
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Infinitesimal braid and charge relations on mixed words -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open FourierSchur.Collective (bracket bracket_sum_left bracket_mul_right UnitsLaw Independent)
open FourierSchur.SiteConnection FourierSchur.HilbertConnection FourierSchur.MixedConnection
open FourierSchur.Connection Finset

variable {R α : Type*} [CStarAlgebra R] [DecidableEq α]

theorem diag_term {F G : α → α → R} (hf : UnitsLaw F) (hg : UnitsLaw G)
    (hc : Independent F G) (i j u v : α) :
    bracket (F u v * G v u) (F i j + G i j) =
      ((if v = i then F u j * G v u else 0) - (if j = u then F i v * G v u else 0)) +
      ((if u = i then F u v * G v j else 0) - (if j = v then F u v * G i u else 0)) := by sorry

theorem matrix_invariant {F G : α → α → R} (hf : UnitsLaw F) (hg : UnitsLaw G)
    (hc : Independent F G) (I : Finset α) (i j : α) (hij : i ∈ I ↔ j ∈ I) :
    Commute (omega F G I) (F i j + G i j) := by sorry

omit [DecidableEq α] in
theorem omega_symm {F G : α → α → R} (hc : Independent F G) (I : Finset α) :
    omega F G I = omega G F I := by sorry

omit [DecidableEq α] in
theorem omega_other {F G H : α → α → R} (hfh : Independent F H) (hgh : Independent G H)
    (I : Finset α) (i j : α) : Commute (omega F G I) (H i j) := by sorry

variable {S : Type*} [Fintype S] [Fintype α] [DecidableEq S] (d : S → Bool)

def pole (A B : Finset S) (I : Finset α) (h : ℝ) : Op (Space S α) :=
  residue h (coupling d A B I)

theorem letters {I J : Finset α} (hIJ : Disjoint I J) (A B : Finset S)
    {i j u v : α} (hi : i ∈ I) (hj : j ∈ I) (hu : u ∈ J) (hv : v ∈ J) :
    Commute (block d A i j) (block d B u v) := by sorry

theorem pole_disjoint {I J : Finset α} (hIJ : Disjoint I J)
    (A B D E : Finset S) (h k : ℝ) :
    Commute (pole d A B I h) (pole d D E J k) := by sorry

variable {A B D : Finset S}

theorem pole_union_left (hab : Disjoint A B) (D : Finset S) (I : Finset α) (h : ℝ) :
    pole d (A ∪ B) D I h = pole d A D I h + pole d B D I h := by sorry

theorem pole_union_right (hbd : Disjoint B D) (A : Finset S) (I : Finset α) (h : ℝ) :
    pole d A (B ∪ D) I h = pole d A B I h + pole d A D I h := by sorry

theorem number_union (hab : Disjoint A B) (J : Finset α) :
    numberOp d (A ∪ B) J = numberOp d A J + numberOp d B J := by sorry

theorem number_commute (hab : Disjoint A B) (J : Finset α) :
    Commute (numberOp d A J) (numberOp d B J) := by sorry

theorem number_total (hab : Disjoint A B) (I J : Finset α) (h : ℝ) :
    Commute (numberOp d A J + numberOp d B J) (pole d A B I h) := by sorry

theorem untouched (had : Disjoint A D) (hbd : Disjoint B D) (I J : Finset α) (h : ℝ) :
    Commute (numberOp d D J) (pole d A B I h) := by sorry

theorem pole_symm (hab : Disjoint A B) (I : Finset α) (h : ℝ) :
    pole d A B I h = pole d B A I h := by sorry

/-- The infinitesimal braid relation holds for the unrotated poles. -/
theorem braid (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (I : Finset α) (h : ℝ) :
    Commute (pole d A B I h) (pole d A D I h + pole d B D I h) := by sorry

end FourierSchur.TwistSites

end
end
