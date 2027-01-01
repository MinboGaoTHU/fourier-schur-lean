import Reference.Interactions.TwistSites

-- Two Groups Coupling
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Passage from (F.2) to exact half-line transport on a rank-one block

The scalar part of the pole is allowed to be nonzero. Its factor is
retained in both endpoint frames and thus cancels, including its phase.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsCoupling
open Filter Topology Set Finset Transport TwoGroups TwoGroupsFactor TwoGroupsFrame
open TwoGroupsAsymptotic TwoGroupsPacket Connection ConnectionCommute Complex

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι]
variable {B P Q W : A} {d : ι → ℤ} {u v : ℝ} {X : ι → A} {f : ι → ℝ → ℂ}

def lifted (d : ι → ℤ) (v : ℝ) (f : ι → ℝ → ℂ) (j : ι) (x : ℝ) :=
  osc v x * gauged (d j) f j x

omit [Fintype ι] in
theorem combine (d : ι → ℤ) (v : ℝ) (f : ι → ℝ → ℂ) (j l : ι) (x : ℝ) :
    phases d x j l * lifted d v f l x = osc v x * gauged (d j) f l x := by sorry

theorem lifted_deriv (v : ℝ) (h : Solution d u f) (j : ι) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lifted d v f j)
      ((x:ℂ)⁻¹ * (I*v*lifted d v f j x + I*u * ∑ l, phases d x j l * lifted d v f l x)) x := by sorry

theorem packet_deriv (hc : Columns B P Q d u v X) (h : Solution d u f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => packet X (fun j => lifted d v f j y))
      (twist B P Q x * packet X (fun j => lifted d v f j x)) x := by sorry

omit [Fintype ι] in
theorem lift_limit (d : ι → ℤ) (v : ℝ) (f : ι → ℝ → ℂ) (j : ι) {L : Filter ℝ} {b : ℝ} {c : ℂ}
    (hd : Tendsto (fun x => osc (-b) x * gauged (d j) f j x) L (𝓝 c)) :
    Tendsto (fun x => lifted d v f j x - osc (b+v) x*c) L (𝓝 0) := by sorry

theorem approach (X : ι → A) (g w : ι → ℝ → ℂ) {L : Filter ℝ}
    (hg : ∀ j, Tendsto (fun x => g j x - w j x) L (𝓝 0)) :
    Tendsto (fun x => packet X (fun j => g j x) - packet X (fun j => w j x)) L (𝓝 0) := by sorry

theorem columns (hs : Split B P Q W) (hd : Adjacent d) (hc : Columns B P Q d u v X) :
    W * (∑ j, X j) = packet X (coefficient d u) := by sorry

end FourierSchur.TwoGroupsCoupling

end
end

-- Holomorphic Gauge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.4. Passing from finite endpoint corrections to real frames

For either endpoint, a logarithmic coordinate s tends to infinity.  The
uncorrected equation has at worst exponential growth in s.  Correcting the
left frame to an order exceeding that growth gives a uniform holomorphic
limit.  Unitarity on the real axis identifies this limit with the prescribed
regularization.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicGauge

open Set Filter Topology NormedSpace
open FourierSchur.Transport FourierSchur.ModeDecomposition FourierSchur.PhaseLog
open FourierSchur.HolomorphicLimit

variable {A : Type*} [CStarAlgebra A] {K C : ℝ} {B : A}

def Z (B : A) (z : ℂ) : A := (Complex.I*z) • B

def anchor (B : A) (s : ℝ) (z : ℂ) : A := exp (s • Z B z)

theorem Zdiff (B : A) : Differentiable ℂ (Z B) := by sorry

theorem Znorm (B : A) (z : ℂ) : ‖Z B z‖ = ‖z‖*‖B‖ := by sorry

theorem Zbound (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) {z : ℂ} (hz : z ∈ Ω K) : ‖Z B z‖ ≤ 2*K := by sorry

theorem anchor_unit (hB : IsSelfAdjoint B) (s h : ℝ) : anchor B s h ∈ unitary A := by sorry

theorem anchor_deriv (B : A) (s : ℝ) (z : ℂ) :
    HasDerivAt (fun t => anchor B t z) (anchor B s z * Z B z) s := by sorry

theorem anchor_diff (B : A) (s : ℝ) : Differentiable ℂ (anchor B s) := by sorry

variable [Nontrivial A]

theorem norm_exp (X : A) : ‖exp X‖ ≤ Real.exp ‖X‖ := by sorry

theorem anchor_bound (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) {s : ℝ} (hs : 0 ≤ s)
    {z : ℂ} (hz : z ∈ Ω K) : ‖anchor B s z‖ ≤ Real.exp (2*K*s) := by sorry

structure Radial (K : ℝ) (G U : ℝ → ℂ → A) : Prop where
  diff : ∀ s > 0, DifferentiableOn ℂ (U s) (Ω K)
  ode : ∀ s > 0, ∀ z ∈ Ω K, HasDerivAt (fun t => U t z) (G s z * U s z) s
  bound : ∀ s > 0, ∀ z ∈ Ω K, ‖U s z‖ ≤ Real.exp (6*K*s)
  unit : ∀ s > 0, ∀ h ∈ Icc (-1:ℝ) 0, U s h ∈ unitary A

structure Expansion (K C : ℝ) (B : A) (G R : ℝ → ℂ → A) : Prop where
  diff : ∀ s > 0, DifferentiableOn ℂ (R s) (Ω K)
  start : ∀ z ∈ Ω K, ‖R 1 z‖ ≤ Real.exp C
  decay : ∀ s > 0, ∀ z ∈ Ω K, ∃ e,
    HasDerivAt (fun t => R t z) (e - Z B z * R s z - R s z * G s z) s ∧
      ‖e‖ ≤ Real.exp (C - (8*K+1)*s)
  vanish : ∀ z ∈ Ω K, Tendsto (fun s => R s z) atTop (𝓝 1)

variable {G R U : ℝ → ℂ → A}

theorem Expansion.fast (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) (hr : Expansion K C B G R)
    (hu : Radial K G U) :
    FastLimit K (C+8*K) (fun s z => anchor B s z * R s z * U s z) := by sorry

theorem Expansion.endpoint (hK : 2 ≤ K) (hB : IsSelfAdjoint B) (hb : ‖B‖ ≤ K)
    (hr : Expansion K C B G R) (hu : Radial K G U) :
    ∃ F : ℂ → A, Bounded K (C+8*K+1) F ∧ ∀ h ∈ Icc (-1:ℝ) 0,
      Tendsto (fun s => anchor B s h * U s h) atTop (𝓝 (F h)) := by sorry

end FourierSchur.HolomorphicGauge

end
end

-- Holomorphic Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.4. Common majorant for the two finite recursions -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicSeries

open Filter Topology
open FourierSchur.HolomorphicResolvent FourierSchur.HolomorphicLimit FourierSchur.Transport

def order (K : ℝ) : ℕ := ⌈16*K⌉₊

def majorant (K : ℝ) (p : ℕ) : ℝ := Real.exp (50*K*((p:ℝ)+1))

def budget (K : ℝ) : ℝ := 1000*K^2

def weight (p : ℕ) (s : ℝ) : ℝ := Real.exp (-(p:ℝ)*s)

variable {K s : ℝ} {p : ℕ}

theorem order_lower (hK : 2 ≤ K) : (8*K+1) ≤ (order K : ℝ) := by sorry

theorem order_upper (hK : 2 ≤ K) : (order K : ℝ) ≤ 17*K := by sorry

theorem majorant_pos (K : ℝ) (p : ℕ) : 0 < majorant K p := by sorry

theorem majorant_zero (hK : 2 ≤ K) : 4*K ≤ majorant K 0 := by sorry

theorem majorant_succ (K : ℝ) (p : ℕ) :
    majorant K (p+1) = Real.exp (50*K) * majorant K p := by sorry

theorem majorant_final (hK : 2 ≤ K) : 2*majorant K (order K) ≤ Real.exp (budget K) := by sorry

theorem weight_pos (p : ℕ) (s : ℝ) : 0 < weight p s := by sorry

theorem weight_le (p : ℕ) (hs : 0 ≤ s) : weight p s ≤ 1 := by sorry

theorem weight_zero (s : ℝ) : weight 0 s = 1 := by sorry

theorem weight_succ (p : ℕ) (s : ℝ) : weight (p+1) s = weight p s * Real.exp (-s) := by sorry

theorem weight_deriv (p : ℕ) (s : ℝ) :
    HasDerivAt (weight p) (weight p s * (-(p:ℝ))) s := by sorry

theorem weight_limit (p : ℕ) : Tendsto (weight (p+1)) atTop (𝓝 0) := by sorry

theorem weight_final (hK : 2 ≤ K) (hs : 0 ≤ s) :
    weight (order K) s * (2*majorant K (order K)) ≤ Real.exp (budget K - (8*K+1)*s) := by sorry

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] {H : A} {z : ℂ}

theorem pencil_succ (p : ℕ) : (1:ℝ) ≤ ((p+1:ℕ):ℝ) := by sorry

theorem solve_le (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hN : ‖H‖ ≤ K)
    (p : ℕ) (hz : z ∈ Ω K) (x : A) :
    ‖solve H (p+1:ℕ) z x‖ ≤ 2*‖x‖ := by sorry

end FourierSchur.HolomorphicSeries

end
end

-- Twist Sites Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Three-frequency fields from actual word-site operators -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open FourierSchur.SiteConnection FourierSchur.HilbertConnection FourierSchur.MixedConnection
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.TwistData

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  (d : S → Bool)

def left (I J : Finset α) : Finset α := I.filter fun u => u ∉ J

def right (I J : Finset α) : Finset α := I.filter fun u => u ∈ J

omit [Fintype α] in
theorem disjoint_children (I J : Finset α) : Disjoint (left I J) (right I J) := by sorry

def children (A B : Finset S) (I J : Finset α) (h : ℝ) : Op (Space S α) :=
  pole d A B (left I J) h + pole d A B (right I J) h

structure Models (A B : Finset S) (I J : Finset α) (h : ℝ)
    (X : Signal (Op (Space S α))) : Prop where
  value : X.value = pole d A B I h
  constant : X.b = children d A B I J h
  rotated : ∀ t : ℝ, X.wave t = turn (numberOp d B J) t (pole d A B I h)

variable {A B D : Finset S}

theorem pole_skew (hab : Disjoint A B) (I : Finset α) (h : ℝ) :
    star (pole d A B I h) = -pole d A B I h := by sorry

theorem models_exist (hab : Disjoint A B) (I J : Finset α) (h : ℝ) :
    ∃ X : Signal (Op (Space S α)), Models d A B I J h X := by sorry

theorem combined_value {R : Type*} [CStarAlgebra R] (X Y : Signal R) :
    (combine X Y).value = X.value + Y.value := by sorry

theorem combined_wave {R : Type*} [CStarAlgebra R] (X Y : Signal R) (t : ℝ) :
    (combine X Y).wave t = X.wave t + Y.wave t := by sorry

variable {d} {I J : Finset α} {h : ℝ} {X Y Z : Signal (Op (Space S α))}

theorem merge_right (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hx : Models d A B I J h X) (hz : Models d A D I J h Z) :
    Models d A (B ∪ D) I J h (combine X Z) := by sorry

theorem merge_left (hab : Disjoint A B)
    (hy : Models d B D I J h Y) (hz : Models d A D I J h Z) :
    Models d (A ∪ B) D I J h (combine Y Z) := by sorry

/-- Flatness relations after rotation of all three couplings by the actual site charges. -/
theorem relations (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hx : Models d A B I J h X) (hy : Models d B D I J h Y) (hz : Models d A D I J h Z) :
    Relations X Y Z := by sorry

end FourierSchur.TwistSites

end
end

-- Holomorphic Connection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4. Real-axis connections

Only the defining real differential equations and regularized limits are
used as input to analytic continuation.  Existence follows from Lemma F.1.
Unitarity and normalization at zero follow directly from these definitions.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicConnection

open Set Filter Topology
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.HolomorphicGauge

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι] {F : ℝ → A}
variable {H D N B : A} {K h : ℝ} {V : ℝ → A}

structure PhiODE (H D : A) (h : ℝ) (V : ℝ → A) : Prop where
  center : V (1/2) = 1
  unit : ∀ t ∈ Ioo (0:ℝ) 1, V t ∈ unitary A
  equation : ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt V (phi (residue h H) (residue h D) t * V t) t

structure TwistODE (H N : A) (h : ℝ) (V : ℝ → A) : Prop where
  center : V 1 = 1
  unit : ∀ t > (0:ℝ), V t ∈ unitary A
  equation : ∀ t > (0:ℝ), HasDerivAt V
    (t⁻¹ • (rotation N t * residue h H * rotation N (-t) * V t)) t

def Phi (H D : A) (F : ℝ → A) : Prop :=
  ∀ h ∈ Ioo (-2:ℝ) 2, ∃ V, PhiODE H D h V ∧
    Tendsto (transport (stripped (residue h H) V)
      (stripped (residue h D) (fun t => V (1-t)))) (𝓝[>] 0) (𝓝 (F h))

def Twist (H N B : A) (F : ℝ → A) : Prop :=
  ∀ h ∈ Ioo (-2:ℝ) 2, ∃ V, TwistODE H N h V ∧
    Tendsto (transport (stripped (residue h H) V)
      (framed (residue h B) V)) (𝓝[>] 0) (𝓝 (F h))

theorem phi_exists [Nontrivial A] (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D) :
    ∃ F, Phi H D F := by sorry

theorem twist_exists [Nontrivial A] {E : ι → A} {n : ι → ℤ} (hE : Resolution E)
    (hH : IsSelfAdjoint H) (ha : Adjacent E n H) :
    ∃ F, Twist H (number E n) (mode E n H 0) F := by sorry

theorem PhiODE.reflected (hv : PhiODE H D h V) : PhiODE D H h (fun t => V (1-t)) := by sorry

theorem Phi.unit (hf : Phi H D F) (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
    (hh : h ∈ Ioo (-2:ℝ) 2) : F h ∈ unitary A := by sorry

theorem Twist.unit (hf : Twist H N B F) (hH : IsSelfAdjoint H) (hB : IsSelfAdjoint B)
    (hh : h ∈ Ioo (-2:ℝ) 2) : F h ∈ unitary A := by sorry

theorem Phi.zero (hf : Phi H D F) : F 0 = 1 := by sorry

theorem Twist.zero (hf : Twist H N B F) : F 0 = 1 := by sorry

theorem phi_of_commute (hf : ∀ h ∈ Ioo (-2:ℝ) 2,
    ConnectionCommute.Phi (residue h H) (residue h D) (F h)) : Phi H D F := by sorry

theorem twist_of_commute {E : ι → A} {n : ι → ℤ} (hE : Resolution E) (ha : Adjacent E n H)
    (hf : ∀ h ∈ Ioo (-2:ℝ) 2, ConnectionCommute.Split (mode E n (residue h H) 0)
      (mode E n (residue h H) 1) (mode E n (residue h H) (-1)) (F h)) :
    Twist H (number E n) (mode E n H 0) F := by sorry

end FourierSchur.HolomorphicConnection

end
end

-- Holomorphic Spin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.4. Time-dependent conjugations at infinity -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicSpin

open Set Filter Topology NormedSpace
open FourierSchur.ModeDecomposition FourierSchur.HolomorphicResolvent

variable {A : Type*} [CStarAlgebra A] {N X : A}

def spin (N : A) (s : ℝ) (X : A) : A :=
  rotation N (Real.exp s) * X * rotation N (-Real.exp s)

theorem cancel (N : A) (x : ℝ) : rotation N (-x) * rotation N x = 1 := by sorry

theorem fixed (hX : N * X = X * N) (s : ℝ) : spin N s X = X := by sorry

theorem mul (N : A) (s : ℝ) (X Y : A) : spin N s (X*Y) = spin N s X * spin N s Y := by sorry

theorem sub (N : A) (s : ℝ) (X Y : A) : spin N s (X-Y) = spin N s X - spin N s Y := by sorry

theorem add (N : A) (s : ℝ) (X Y : A) : spin N s (X+Y) = spin N s X + spin N s Y := by sorry

theorem smul (N : A) (s c : ℝ) (X : A) : spin N s (c • X) = c • spin N s X := by sorry

theorem norm (hN : IsSelfAdjoint N) (s : ℝ) (X : A) : ‖spin N s X‖ = ‖X‖ := by sorry

theorem diff {F : ℂ → A} {S : Set ℂ} (hF : DifferentiableOn ℂ F S) (N : A) (s : ℝ) :
    DifferentiableOn ℂ (fun z => spin N s (F z)) S := by sorry

theorem rotation_deriv' (N : A) (x : ℝ) :
    HasDerivAt (rotation N) ((Complex.I • N) * rotation N x) x := by sorry

theorem derivative (N X : A) (s : ℝ) :
    HasDerivAt (fun t => spin N t X) (Real.exp s • spin N s (Complex.I • ad N X)) s := by sorry

end FourierSchur.HolomorphicSpin

end
end

-- Twist Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2 on mixed words
The alphabet is cut at an arbitrary subset J. The site sets need only be
pairwise disjoint. The half-line transport here is defined with the original
rotations and endpoint frames of Definition 6.2.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSites

open Filter Topology FourierSchur.Connection FourierSchur.Transport
open FourierSchur.ConnectionCommute FourierSchur.TwistData
open FourierSchur.HilbertConnection FourierSchur.MixedConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

def C (d : S → Bool) (A B : Finset S) (I J : Finset α) (h : ℝ) (W : Op (Space S α)) : Prop :=
  W ∈ unitary (Op (Space S α)) ∧
  ∃ U : ℝ → Op (Space S α), U 1 = 1 ∧
    (∀ t > (0:ℝ), HasDerivAt U (t⁻¹ • (turn (numberOp d B J) t (pole d A B I h) * U t)) t) ∧
    Tendsto (transport (stripped (pole d A B I h) U) (Infinity.framed (children d A B I J h) U))
      (𝓝[>] 0) (𝓝 W)

def reassociate (d : S → Bool) (A B D : Finset S) (I : Finset α) (h : ℝ)
    (W : Op (Space S α)) : Prop :=
  Phi (pole d A B I h) (pole d B D I h) W

variable {d : S → Bool} {A B D : Finset S} {I J : Finset α} {h : ℝ}
  {X : Signal (Op (Space S α))} {F G H U V W T : Op (Space S α)}

theorem Models.limit_iff (hx : Models d A B I J h X) :
    X.limit W ↔ C d A B I J h W := by sorry

theorem exists_C [Nonempty α] (d : S → Bool) (hab : Disjoint A B) (I J : Finset α) (h : ℝ) :
    ∃ W, C d A B I J h W := by sorry

theorem exists_reassociate [Nonempty α] (d : S → Bool) (hab : Disjoint A B) (hbd : Disjoint B D)
    (I : Finset α) (h : ℝ) : ∃ W, reassociate d A B D I h W := by sorry

/-- The two child associators multiply on the same mixed word space. -/
theorem child_product
    (hg : reassociate d A B D (left I J) h G) (hh : reassociate d A B D (right I J) h H) :
    Phi (children d A B I J h) (children d B D I J h) (G * H) := by sorry

/-- The mixed-site twist identity from the abstract three-frequency identity. -/
theorem lemma_F_2
    (hBinary : Binary (Op (Space S α)))
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hf : reassociate d A B D I h F)
    (hg : reassociate d A B D (left I J) h G) (hh : reassociate d A B D (right I J) h H)
    (hu : C d A B I J h U) (hv : C d B D I J h V)
    (hw : C d A (B ∪ D) I J h W) (ht : C d (A ∪ B) D I J h T) :
    V * W * F = (G * H) * U * T := by sorry

/-- Existence of all seven regularized transports with the claimed identity.
No connection matrices or propagators are supplied. -/
theorem lemma_F_2_exists [Nonempty α] (hBinary : Binary (Op (Space S α)))
    (d : S → Bool) (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (I J : Finset α) (h : ℝ) :
    ∃ F G H U V W T : Op (Space S α),
      reassociate d A B D I h F ∧
      reassociate d A B D (left I J) h G ∧ reassociate d A B D (right I J) h H ∧
      C d A B I J h U ∧ C d B D I J h V ∧
      C d A (B ∪ D) I J h W ∧ C d (A ∪ B) D I J h T ∧
      V * W * F = (G * H) * U * T := by sorry

end FourierSchur.TwistSites

end
end

-- Holomorphic Endpoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4. Changing variables in the prescribed real limits

At a pair of regular poles the center 1/2 contributes a constant
normalization.  At the incoming pole on the half-line the gauge used in
the radial equation tends to one.  The outgoing gauge gives exactly the
reciprocal frame in the definition.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicEndpoint

open Set Filter Topology NormedSpace
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.HolomorphicGauge FourierSchur.HolomorphicLimit
open FourierSchur.HolomorphicSeries FourierSchur.HolomorphicConnection

variable {A : Type*} [CStarAlgebra A] {K h : ℝ} {B H D N : A}
variable {U : ℝ → ℂ → A} {V : ℝ → A} {W : A}

theorem residue_Z (h : ℝ) (H : A) : residue h H = Z (-H) h := by sorry

theorem phi_normalize (H : A) (V : ℝ → A) (h s : ℝ) :
    stripped (residue h H) V (Real.exp (-s)/2) =
    anchor (-H) (Real.log 2) h * (anchor (-H) s h * V (Real.exp (-s)/2)) := by sorry

theorem small_time : Tendsto (fun s => Real.exp (-s)) atTop (𝓝[>] 0) := by sorry

theorem half_time : Tendsto (fun s => Real.exp (-s)/2) atTop (𝓝[>] 0) := by sorry

theorem phi_limit (ha : Tendsto (fun s => anchor (-H) s h * U s h) atTop (𝓝 W))
    (he : ∀ s > 0, U s h = V (Real.exp (-s)/2)) :
    Tendsto (fun s => stripped (residue h H) V (Real.exp (-s)/2)) atTop
      (𝓝 (anchor (-H) (Real.log 2) h * W)) := by sorry

theorem twist_incoming (hH : IsSelfAdjoint H) (hv : TwistODE H N h V)
    (ha : Tendsto (fun s => anchor (-H) s h * U s h) atTop (𝓝 W))
    (he : ∀ s > 0, U s h = rotation N (-Real.exp (-s)) * V (Real.exp (-s))) :
    Tendsto (fun s => stripped (residue h H) V (Real.exp (-s))) atTop (𝓝 W) := by sorry

theorem twist_outgoing (ha : Tendsto (fun s => anchor B s h * U s h) atTop (𝓝 W))
    (he : ∀ s > 0, U s h = V (Real.exp s)) :
    Tendsto (fun s => framed (residue h B) V (Real.exp (-s))) atTop (𝓝 W) := by sorry

theorem normalize_bound [Nontrivial A] (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) :
    Bounded K (2*K) (anchor B (Real.log 2)) := by sorry

end FourierSchur.HolomorphicEndpoint

end
end

-- Two Groups Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Compression of Definition 6.2 to (F.2)

Only the unrotated pole and the actual signed letter count need be
checked on the selected vectors. They may be embedded in an arbitrary
larger word.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsTurn
open Finset Transport TwoGroups TwoGroupsFactor TwoGroupsFrame TwoGroupsAsymptotic
open TwoGroupsPacket Connection ConnectionCommute Complex ModeDecomposition
open TwistSites HilbertConnection MixedConnection InnerProductSpace

variable {R : Type*} [CStarAlgebra R] {ι : Type*} [Fintype ι]
variable {B P Q W H N : R} {d : ι → ℤ} {u v : ℝ} {X : ι → R}

theorem rotation_eigen (hn : IsSelfAdjoint N) {Y : R} {a : ℤ}
    (he : N * Y = -(a:ℂ) • Y) (x : ℝ) :
    rotation N x * Y = cis (-(a:ℝ)*x) • Y := by sorry

theorem turn_column (hn : IsSelfAdjoint N)
    (he : ∀ j, N * X j = -(d j:ℂ) • X j)
    (hh : ∀ l, H * X l = (I*v) • X l + (I*u) • (∑ j, X j))
    (x : ℝ) (l : ι) :
    turn N x H * X l = (I*v) • X l + (I*u) • packet X (fun j => phases d x j l) := by sorry

theorem rank_one (hs : Split B P Q W) (hd : Adjacent d) (hn : IsSelfAdjoint N)
    (hw : ∀ x, Infinity.field B P Q x = turn N x H)
    (he : ∀ j, N * X j = -(d j:ℂ) • X j)
    (hh : ∀ l, H * X l = (I*v) • X l + (I*u) • (∑ j, X j)) :
    W * (∑ j, X j) = packet X (coefficient d u) := by sorry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem rank_one_vec {B P Q W H N : Op V} {X : ι → V}
    (hs : Split B P Q W) (hd : Adjacent d) (hn : IsSelfAdjoint N)
    (hw : ∀ x, Infinity.field B P Q x = turn N x H)
    (he : ∀ j, N (X j) = -(d j:ℂ) • X j)
    (hh : ∀ l, H (X l) = (I*v) • X l + (I*u) • (∑ j, X j)) :
    W (∑ j, X j) = ∑ j, coefficient d u j • X j := by sorry

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {A D : Finset S} {K J : Finset α} {h : ℝ}

theorem split {W : Op (Space S α)} {X : ι → Space S α}
    (had : Disjoint A D) (hc : C o A D K J h W) (hd : Adjacent d)
    (he : ∀ j, numberOp o D J (X j) = -(d j:ℂ) • X j)
    (hh : ∀ l, pole o A D K h (X l) = (I*v) • X l + (I*u) • (∑ j, X j)) :
    W (∑ j, X j) = ∑ j, coefficient d u j • X j := by sorry

end FourierSchur.TwoGroupsTurn

end
end
