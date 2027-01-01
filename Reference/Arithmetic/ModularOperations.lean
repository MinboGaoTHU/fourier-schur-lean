import Reference.HarmonicAnalysis.FockExpansion
import Reference.Foundations.Encodings
import Reference.Fourier.CosetCircuits
import Reference.Discretization.GridGroverInput
import Reference.Synthesis.EffectiveLibrary
import Reference.Interactions.TwistSites
import Reference.Interactions.PhaseLogCalls
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Uniformity.ReversibleEvaluation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Reference.Fourier.BinaryTransform
import Reference.MainResults.TransformDefinitions
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Order.Interval.Finset.Fin

-- Three Modular
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Composition of the three modular shears in Appendix E.3 -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ThreeModular

open MeasureTheory Finset ShearGradient ShearTranslation ShearCells ModularShear

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

abbrev Map (I : Type*) := (I → ℂ) →ₗ[ℝ] (I → ℂ)
abbrev Point (N : ℕ) (I : Type*) := Code N I × Code N I

def Transform (T : Phase I →ₗ[ℝ] Phase I) (C : ℝ) : Prop :=
  MeasurePreserving T volume volume ∧ 0 ≤ C ∧
  (∀ z, size (T z) ≤ C * size z) ∧ (∀ z, size z ≤ C * size (T z))

omit [DecidableEq I] in
theorem identity (I : Type*) [Fintype I] : Transform (I := I) LinearMap.id 1 := by sorry

omit [DecidableEq I] in
theorem composed {T U : Phase I →ₗ[ℝ] Phase I} {C D : ℝ}
    (ht : Transform T C) (hu : Transform U D) :
    Transform (T.comp U) (C*D) := by sorry

def turn (A : Map I) : Phase I →ₗ[ℝ] Phase I where
  toFun z := pushed A (ShearTranslation.split z).swap
  map_add' z w := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      let p := ShearTranslation.split z
      let q := ShearTranslation.split w
      change p.1 i + q.1 i + A (p.2 + q.2) i = p.1 i + A p.2 i + (q.1 i + A q.2 i)
      rw [map_add, Pi.add_apply]
      ring
  map_smul' c z := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      let p := ShearTranslation.split z
      change c • p.1 i + A (c • p.2) i = c • (p.1 i + A p.2 i)
      rw [map_smul, Pi.smul_apply, smul_add]

omit [Fintype I] [DecidableEq I] in
theorem turn_join (A : Map I) (p : Pair I) :
    turn A (join p) = join (p.2, p.1 + A p.2) := by sorry

omit [DecidableEq I] in
theorem turn_control {A : Map I} (hA : ∀ z, size (A z) ≤ size z) :
    Transform (turn A) 3 := by sorry

def rotate (d : Code N I → Delta I) : Equiv.Perm (Point N I) :=
  (Equiv.prodComm _ _).trans (permute d)

omit [DecidableEq I] [NeZero N] in
theorem amplitude_swap (k : Point N I) (f : Pair I → ℂ) :
    amplitude k.swap f = amplitude k (f ∘ Prod.swap) := by sorry

def Accurate (A : Map I) (d : Code N I → Delta I) (δ : ℝ) : Prop :=
  (∀ y, size (A y) ≤ size y) ∧
  ∀ k, ∀ y ∈ boxC k, size (liftDelta (Grid.spacing N) (d k) - A y) ≤ δ

theorem rotate_error (hn : 4 ≤ N) (he : Even N)
    (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {δ : ℝ} (hδ : 0 ≤ δ) {A : Map I} {d : Code N I → Delta I} (ha : Accurate A d δ)
    {T : Phase I →ₗ[ℝ] Phase I} {C : ℝ} (ht : Transform T C) :
    ∑ p, ‖amplitude (rotate d p) (state s x T) -
      amplitude p (state s x (T.comp (turn A)))‖ ^ 2 ≤
      error (Grid.spacing N) δ C ((Fintype.card (I ⊕ I) : ℝ) + l) := by sorry

def chain (A B : Map I) : Phase I →ₗ[ℝ] Phase I :=
  ((LinearMap.id.comp (turn A)).comp (turn B)).comp (turn A)

def action (d e : Code N I → Delta I) : Equiv.Perm (Point N I) :=
  ((rotate d).trans (rotate e)).trans (rotate d)

def total (h δ m : ℝ) := 3 * (error h δ 1 m + error h δ 3 m + error h δ 9 m)

theorem compose_three {ι : Type*} [Fintype ι] (P Q : Equiv.Perm ι)
    (u v w y : ι → ℂ) {a b c : ℝ}
    (hu : ∑ i, ‖u (P i) - v i‖ ^ 2 ≤ a)
    (hv : ∑ i, ‖v (Q i) - w i‖ ^ 2 ≤ b)
    (hw : ∑ i, ‖w (P i) - y i‖ ^ 2 ≤ c) :
    ∑ i, ‖u (P (Q (P i))) - y i‖ ^ 2 ≤ 3 * (a + b + c) := by sorry

theorem three_steps (hn : 4 ≤ N) (he : Even N)
    (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {δ : ℝ} (hδ : 0 ≤ δ) {A B : Map I} {d e : Code N I → Delta I}
    (ha : Accurate A d δ) (hb : Accurate B e δ) :
    ∑ p, ‖amplitude (action d e p) (state s x LinearMap.id) -
      amplitude p (state s x (chain A B))‖ ^ 2 ≤
      total (Grid.spacing N) δ ((Fintype.card (I ⊕ I) : ℝ) + l) := by sorry

omit [Fintype I] [DecidableEq I] in
theorem chain_apply (A B : Map I) (p : Pair I) :
    chain A B (join p) =
      join (p.2 + B (p.1 + A p.2), p.1 + A p.2 + A (p.2 + B (p.1 + A p.2))) := by sorry

omit [Fintype I] [DecidableEq I] [NeZero N] in
theorem action_apply (d e : Code N I → Delta I) (p : Point N I) :
    action d e p =
      (p.2 + encodeDelta N (e (p.1 + encodeDelta N (d p.2))),
      p.1 + encodeDelta N (d p.2) +
        encodeDelta N (d (p.2 + encodeDelta N (e (p.1 + encodeDelta N (d p.2)))))) := by sorry

end FourierSchur.ThreeModular

end
end

-- Design Fixed Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. The invariant subspace with untreated external registers -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.DesignInterval
open DesignWalk

variable {J R : Type} [Fintype J] {t d : ℕ}
  (q : J ≃ Ind t d × R)
  (ρ : Haar.Group d →* (EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J))

def actsInside : Prop := ∀ U x r, slice q r (ρ U x) = rep t d U (slice q r x)

theorem fixed_iff (h : actsInside q ρ) (x : EuclideanSpace ℂ J) :
    x ∈ fixed ρ ↔ ∀ r, slice q r x ∈ fixed (rep t d) := by sorry

theorem fixed_eq (h : actsInside q ρ) :
    fixed ρ = slices q (fixed (rep t d)) := by sorry

theorem stable_slice (ht : t ≤ d) (h : actsInside q ρ) :
    fixed ρ = slices q (Submodule.span ℂ (Set.range (DesignGram.e d t))) := by sorry

theorem decompose_slice (ht : t ≤ d) (h : actsInside q ρ)
    {x : EuclideanSpace ℂ J} (hx : x ∈ fixed ρ) :
    ∃ c : R → Equiv.Perm (Fin t) → ℂ, ∀ r,
      slice q r x = ∑ π, c r π • DesignGram.e d t π := by sorry

theorem expand_iff (ht : t ≤ d) (h : actsInside q ρ) (x : EuclideanSpace ℂ J) :
    x ∈ fixed ρ ↔ ∃ c : R → Equiv.Perm (Fin t) → ℂ, ∀ i r,
      x (q.symm (i,r)) = ∑ π, c r π * DesignGram.e d t π i := by sorry

end FourierSchur.DesignInterval

end
end

-- Design Interval Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Reindexing all positive and conjugate copies by a wire layout -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model Control
open MPSCoordinates (index)

abbrev Ix (t n : ℕ) := DesignWalk.Ind t (2^n)
abbrev Vec (t n : ℕ) := DesignWalk.Space t (2^n)

variable {t n k a b c : ℕ}

def bitBlock (e : Layout n k a) : Fin (2^n) ≃ Fin (2^k) × Fin (2^a) :=
  (index n).symm.trans ((splitBits e).trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (index k) (index a)))))

theorem bitBlock_symm (e : Layout n k a) (p : Fin (2^k)) (r : Fin (2^a)) :
    (bitBlock e).symm (p,r) = index n (pack e ((index a).symm r) ((index k).symm p)) := by sorry

theorem bitBlock_left (e : Layout n k a) (x : Fin (2^n)) (j : Fin k) :
    (index k).symm (bitBlock e x).1 j = (index n).symm x (e (.inl j)) := by sorry

theorem bitBlock_right (e : Layout n k a) (x : Fin (2^n)) (j : Fin a) :
    (index a).symm (bitBlock e x).2 j = (index n).symm x (e (.inr j)) := by sorry

def wordBlock (t : ℕ) (e : Layout n k a) :
    Haar.Word t (2^n) ≃ Haar.Word t (2^k) × Haar.Word t (2^a) where
  toFun x := (fun p => (bitBlock e (x p)).1,fun p => (bitBlock e (x p)).2)
  invFun y p := (bitBlock e).symm (y.1 p,y.2 p)
  left_inv x := by funext p; exact (bitBlock e).symm_apply_apply (x p)
  right_inv y := by
    apply Prod.ext <;> funext p <;> simp only [Equiv.apply_symm_apply]

def block (t : ℕ) (e : Layout n k a) : Ix t n ≃ Ix t k × Ix t a where
  toFun x := (((wordBlock t e x.1).1,(wordBlock t e x.2).1),
    ((wordBlock t e x.1).2,(wordBlock t e x.2).2))
  invFun y := ((wordBlock t e).symm (y.1.1,y.2.1),(wordBlock t e).symm (y.1.2,y.2.2))
  left_inv x := by simp only [Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv y := by simp only [Prod.mk.eta,Equiv.apply_symm_apply]

theorem bit_nest (e : Layout n k a) (f : Layout k b c) (r : Fin (2^a)) (z : Fin (2^c))
    (u : Fin (2^b)) : (bitBlock (nest e f)).symm (u,(bitBlock (flat c a)).symm (z,r)) =
    (bitBlock e).symm ((bitBlock f).symm (u,z),r) := by sorry

theorem block_nest (e : Layout n k a) (f : Layout k b c) (r : Ix t a) (z : Ix t c)
    (i : Ix t b) : (block t (nest e f)).symm (i,(block t (flat c a)).symm (z,r)) =
    (block t e).symm ((block t f).symm (i,z),r) := by sorry

theorem nested_slice (e : Layout n k a) (f : Layout k b c)
    (u : Vec t n) (K : Submodule ℂ (Vec t b)) :
    (∀ r, slice (block t (nest e f)) r u ∈ K) ↔
    ∀ r z, slice (block t f) z (slice (block t e) r u) ∈ K := by sorry

end FourierSchur.DesignInterval

end
end

-- Design Walk Distribution
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. The uniform product distribution, including multiplicities -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignWalk
open Model (UnitaryOn)
open scoped InnerProductSpace Matrix.Norms.L2Operator Classical

abbrev qubit (t b : ℕ) := (rep t (2^b)).comp (asMatrix b).toMonoidHom

theorem fixed_qubit (t b : ℕ) : fixed (qubit t b) = fixed (rep t (2^b)) := by sorry

variable {I : Type} [Fintype I] [Nonempty I] {b t : ℕ}

def design (S : I → UnitaryOn b) (n : ℕ) : Haar.Design (2^b) where
  n := Fintype.card (Fin n → I)
  p _ := (Fintype.card (Fin n → I) : ℝ)⁻¹
  U j := asMatrix b (walk S ((Fintype.equivFin (Fin n → I)).symm j))
  nonneg _ := by positivity
  total := by
    have h : (Fintype.card (Fin n → I):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ h]

theorem design_coeff (S : I → UnitaryOn b) (n : ℕ) (i j : Ind t (2^b)) :
    (∑ k, ((design S n).p k : ℂ) *
      Haar.balanced i.1 i.2 j.1 j.2 ((design S n).U k)) =
      ⟪basis i,(step (qubit t b) S ^ n) (basis j)⟫_ℂ := by sorry

end FourierSchur.DesignWalk

end
end

-- Exterior Power Moment Recurrence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shortening recursion is uniform in the group names and the position
indices. Only the two set bits at each occurrence affect the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
open scoped Classical
variable {V G : Type} [DecidableEq V] [DecidableEq G] {N r : ℕ}

def occ (I : Finset (Fin N)) (x : V → Fin N) : V → Bool := fun i => decide (x i ∈ I)

def coefficient (r : ℕ) (a b : V → Bool) (i j : V) (s : Bool) : ℂ :=
  if j = i then if s ∧ a i ∧ b i then 1 else 0
  else if ¬a i ∧ b i then if s then (r : ℂ)⁻¹ else -(r : ℂ)⁻¹ else 0

variable {A : Type} [Ring A] [Algebra ℂ A] {I : Finset (Fin N)}

def moment (R : Model G A r I) (g : V → G) (x y : V → Fin N) (L : List V) : ℂ :=
  R.ev (word R g x y L)

def step (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i j : V) (L : List V) (s : Bool) : ℂ :=
  if accept g x y i j s then coefficient r (occ I x) (occ I y) i j s *
    moment R g (changeX x i j s) (changeY y i j s) L else 0

theorem step_diagonal (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i : V) (L : List V) :
    (∑ s, step R g x y i i L s) = if x i = y i ∧ y i ∈ I then moment R g x y L else 0 := by sorry

theorem step_vanish (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i j : V) (L : List V) (h : y i ∉ I ∨ x i ∈ I) (hne : j ≠ i) :
    (∑ s, step R g x y i j L s) = 0 := by sorry

theorem step_merge (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i j : V) (L : List V) (hx : x i ∉ I) (hy : y i ∈ I) (hne : j ≠ i) :
    (∑ s, step R g x y i j L s) = R.ev (merge R g x y i j L) := by sorry

theorem recurrence (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i : V) {L : List V} (hi : i ∉ L) (hl : L.Nodup) :
    moment R g x y (i::L) =
      ∑ j ∈ (i::L).toFinset, ∑ s, step R g x y i j L s := by sorry

end FourierSchur.ExteriorPowerMoment

end
end

-- Twist Commute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Flatness and the commuting endpoint frames -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistCommute

open Set Filter Topology
open FourierSchur.ConnectionCommute FourierSchur.Connection
open FourierSchur.Transport FourierSchur.TwistData FourierSchur.TwistSignal

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A} {U D : A}

def Balanced (X Y Z : Signal A) : Prop :=
  ∀ x y : ℝ, Commute (X.wave y) (Y.wave (x-y)+Z.wave x)

theorem exchange {P Q R : A} (hp : Commute P (Q+R)) (hr : Commute R (P+Q)) :
    Commute Q (P+R) := by sorry

theorem balanced_left (hr : Relations X Y Z) : Balanced X Y Z := by sorry

theorem balanced_right (hr : Relations X Y Z) : Balanced Y X Z := by sorry

theorem flat (hr : Relations X Y Z) {x y : ℝ} (hy : 0 < y) (hx : y < x) :
    Commute (X.coeff y - Y.coeff (x-y)) (Z.coeff x + Y.coeff (x-y)) := by sorry

theorem average (X : Signal A) (t : ℝ) : X.wave t + X.wave (t+Real.pi) = (2:ℝ) • X.b := by sorry

theorem halve {P Q R : A} (hp : Commute P D) (hq : Commute Q D)
    (he : P+Q = (2:ℝ) • R) : Commute R D := by sorry

theorem Balanced.value (hr : Balanced X Y Z) (x : ℝ) :
    Commute X.value ((combine Y Z).wave x) := by sorry

theorem Balanced.sum (hr : Balanced X Y Z) : Commute X.value (Y.value+Z.value) := by sorry

theorem Balanced.coeff (hr : Balanced X Y Z) (x : ℝ) :
    Commute ((combine Y Z).coeff x) X.value := by sorry

theorem Balanced.constant (hr : Balanced X Y Z) (y : ℝ) :
    Commute (X.wave y) (Y.b+Z.b) := by sorry

theorem Balanced.zero (hr : Balanced X Y Z) : Commute X.b (Y.b+Z.b) := by sorry

theorem Balanced.invariant (hr : Balanced X Y Z) (hx : X.limit U) : Commute U (Y.b+Z.b) := by sorry

theorem total {P Q R : A} (hp : Commute P (Q+R)) (hq : Commute Q (P+R))
    (hf : Phi P Q U) : Commute U (P+Q+R) := by sorry

end FourierSchur.TwistCommute

end
end

-- Twist Middle Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # F.2. Oscillatory correction on the large transverse segment -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistMiddle
open Set TwistFlow TwistData TwistSignal

variable {A : Type*} [CStarAlgebra A]
variable {S : Set ℝ} {F G U V P D : ℝ → A} {R T x : ℝ}

def modified (P U V : ℝ → A) (x : ℝ) :=
  star (V x) * U x - star (V x) * P x * U x

theorem derivative (hu : Flow S F U) (hv : Flow S G V) (hx : x ∈ S)
    (hp : HasDerivAt P (F x - G x - D x) x) :
    HasDerivAt (modified P U V)
      (star (V x) * (D x + G x * P x - P x * F x) * U x) x := by sorry

theorem correction (hu : Flow S F U) (hv : Flow S G V) (hx : x ∈ S) :
    ‖star (V x) * U x - modified P U V x‖ = ‖P x‖ := by sorry

def fixed (X : Signal A) (t : ℝ) := t⁻¹ • X.b

def anti (X : Signal A) (t : ℝ) := t⁻¹ • Infinity.primitive X.p X.q t

def tail (X : Signal A) (t : ℝ) := (t^2)⁻¹ • Infinity.primitive X.p X.q t

theorem anti_deriv (X : Signal A) (hx : 0 < x) :
    HasDerivAt (anti X) (X.coeff x - fixed X x - tail X x) x := by sorry

theorem primitive_le (X : Signal A) (x : ℝ) :
    ‖Infinity.primitive X.p X.q x‖ ≤ cost X := by sorry

theorem fixed_le (X : Signal A) (hx : 0 < x) : ‖fixed X x‖ ≤ x⁻¹ * cost X := by sorry

theorem anti_le (X : Signal A) (hx : 0 < x) : ‖anti X x‖ ≤ x⁻¹ * cost X := by sorry

theorem tail_le (X : Signal A) (x : ℝ) : ‖tail X x‖ ≤ (x^2)⁻¹ * cost X := by sorry

def full (X Y : Signal A) (R x : ℝ) := X.coeff x - Y.coeff (R-x)
def base (X Y : Signal A) (R x : ℝ) := fixed X x - fixed Y (R-x)
def shift (X Y : Signal A) (R x : ℝ) := anti X x + anti Y (R-x)
def rem (X Y : Signal A) (R x : ℝ) := tail X x - tail Y (R-x)

theorem shift_deriv (X Y : Signal A) (hx : 0 < x) (hr : 0 < R-x) :
    HasDerivAt (shift X Y R) (full X Y R x - base X Y R x - rem X Y R x) x := by sorry

def scale (R x : ℝ) := x⁻¹ + (R-x)⁻¹
def weight (R x : ℝ) := (x^2)⁻¹ + ((R-x)^2)⁻¹

theorem product_bound {a b m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    a*m + b*n ≤ (a+b)*(m+n) := by sorry

theorem bounds (X Y : Signal A) (hx : 0 < x) (hr : 0 < R-x) :
    ‖full X Y R x‖ ≤ scale R x * (cost X+cost Y) ∧
    ‖base X Y R x‖ ≤ scale R x * (cost X+cost Y) ∧
    ‖shift X Y R x‖ ≤ scale R x * (cost X+cost Y) ∧
    ‖rem X Y R x‖ ≤ weight R x * (cost X+cost Y) := by sorry

def rate (L : ℝ) := L + 4*L^2

theorem derivative_bound (X Y : Signal A) (hx : 0 < x) (hr : 0 < R-x) :
    ‖rem X Y R x + base X Y R x * shift X Y R x - shift X Y R x * full X Y R x‖ ≤
      rate (cost X+cost Y) * weight R x := by sorry

end FourierSchur.TwistMiddle

end
end

-- Twist Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # F.2. A single cofinal family of four cutoff scales -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistScale
open Set Filter Topology TwistSignal TwistData

def a (t : ℝ) := t⁻¹
def r (t : ℝ) := t^2
def b (t : ℝ) := (t^5)⁻¹

theorem bounds {t : ℝ} (ht : 4 ≤ t) :
    0 < b t ∧ 2*b t < a t ∧ a t ≤ r t ∧ b t ≤ t ∧ 2*t < r t := by sorry

theorem a_small : Tendsto a atTop (𝓝[>] 0) := by sorry

theorem r_large : Tendsto r atTop atTop := by sorry

theorem b_small : Tendsto b atTop (𝓝[>] 0) := by sorry

theorem ba_small : Tendsto (fun t => b t / a t) atTop (𝓝[>] 0) := by sorry

theorem tr_small : Tendsto (fun t => t / r t) atTop (𝓝[>] 0) := by sorry

variable {A : Type*} [CStarAlgebra A] (X : Signal A)

theorem shift {t x : ℝ} (ht : 4 ≤ t) (hx : x ∈ Icc (a t) (r t)) :
    ‖X.coeff (x-b t)-X.coeff x‖ ≤ 4*cost X*(t^3)⁻¹ := by sorry

theorem long {t : ℝ} (ht : 4 ≤ t) : 4*cost X*(t^3)⁻¹*(r t-a t) ≤ (4*cost X)*t⁻¹ := by sorry

theorem short {t : ℝ} (ht : 4 ≤ t) : (r t-t)⁻¹*cost X*(t-b t) ≤ (2*cost X)*t⁻¹ := by sorry

end FourierSchur.TwistScale

end
end

-- Query Segments Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Scaling every piece to the hypotheses on the symbol in Theorem G.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set Transport QueryCoefficients

variable {R : Type*} [CStarAlgebra R] {H : ℝ → R} {X Y B P Q : R}
  {r : ℕ} {T b ε δ : ℝ}

theorem scale_bound {a : ℝ} (ha : |a| ≤ δ) (hδ : δ*|b| ≤ ε) : |a*b| ≤ ε := by sorry

theorem FiniteOK.signal {Z : Fin (r+1) → R}
    (hX : X = b • ∑ i : Fin r, Z i.succ) (hY : Y = b • Z 0)
    (hs : δ ≤ 1/2) (hδ : δ*|b| ≤ ε) (h : FiniteOK X Y T δ H) : Signal Z ε H := by sorry

theorem SplitOK.signal {Z : Fin 3 → R}
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i)
    (hs : δ ≤ 1/2) (hδ : δ*|b| ≤ ε) (h : SplitOK B P Q T δ H) : Signal Z ε H := by sorry

end FourierSchur.QuerySegments

end
end

-- Holomorphic Modes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4. Solving the off-diagonal commutator equation

The projection P keeps equal-charge blocks.  The multiplier J divides each
off-diagonal block by its nonzero integer gap times i.  Both are bounded
by the square of the number of projections, which suffices because the
logarithmic dimension is bounded.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicModes

open FourierSchur.ModeDecomposition FourierSchur.SiteConnection
open FourierSchur.HolomorphicResolvent

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι]

def multiplier (E : ι → A) (a : ι → ι → ℂ) : A →L[ℂ] A :=
  ∑ i, ∑ j, a i j • ((ContinuousLinearMap.mul ℂ A).flip (E j)).comp
    (ContinuousLinearMap.mul ℂ A (E i))

def P (E : ι → A) (n : ι → ℤ) : A →L[ℂ] A :=
  multiplier E (fun i j => if n i = n j then 1 else 0)

def J (E : ι → A) (n : ι → ℤ) : A →L[ℂ] A :=
  multiplier E (fun i j => (Complex.I * ((n i : ℂ) - n j))⁻¹)

theorem eval (E : ι → A) (a : ι → ι → ℂ) (X : A) :
    multiplier E a X = ∑ i, ∑ j, a i j • (E i * X * E j) := by sorry

theorem P_mode (E : ι → A) (n : ι → ℤ) (X : A) : P E n X = mode E n X 0 := by sorry

variable {E : ι → A} {n : ι → ℤ} {K : ℝ}

theorem proj_norm (hE : Resolution E) (i : ι) : ‖E i‖ ≤ 1 := by sorry

theorem block_norm (hE : Resolution E) (X : A) (i j : ι) : ‖E i * X * E j‖ ≤ ‖X‖ := by sorry

theorem multiplier_norm (hE : Resolution E) (hc : (Fintype.card ι : ℝ) ≤ Real.exp K)
    (a : ι → ι → ℂ) (ha : ∀ i j, ‖a i j‖ ≤ 1) (X : A) :
    ‖multiplier E a X‖ ≤ Real.exp (2*K)*‖X‖ := by sorry

theorem P_norm (hE : Resolution E) (hc : (Fintype.card ι : ℝ) ≤ Real.exp K)
    (n : ι → ℤ) (X : A) : ‖P E n X‖ ≤ Real.exp (2*K)*‖X‖ := by sorry

theorem J_norm (hE : Resolution E) (hc : (Fintype.card ι : ℝ) ≤ Real.exp K)
    (n : ι → ℤ) (X : A) : ‖J E n X‖ ≤ Real.exp (2*K)*‖X‖ := by sorry

theorem ad_block (hE : Resolution E) (n : ι → ℤ) (X : A) (i j : ι) :
    ad (number E n) (E i * X * E j) = ((n i : ℂ) - n j) • (E i*X*E j) := by sorry

theorem block_ad (hE : Resolution E) (n : ι → ℤ) (X : A) (i j : ι) :
    E i * ad (number E n) X * E j = ((n i : ℂ) - n j) • (E i*X*E j) := by sorry

theorem P_comm (hE : Resolution E) (n : ι → ℤ) (X : A) :
    number E n * P E n X = P E n X * number E n := by sorry

theorem P_ad (hE : Resolution E) (n : ι → ℤ) (X : A) :
    P E n (ad (number E n) X) = 0 := by sorry

theorem ad_J (hE : Resolution E) (n : ι → ℤ) (X : A) :
    Complex.I • ad (number E n) (J E n X) = X - P E n X := by sorry

theorem P_fixed (hE : Resolution E) {X : A} (hX : number E n * X = X * number E n) :
    P E n X = X := by sorry

theorem P_mul_left (hE : Resolution E) {X : A} (hX : number E n * X = X * number E n)
    (Y : A) : P E n (X*Y) = X * P E n Y := by sorry

theorem P_mul_right (hE : Resolution E) {Y : A} (hY : number E n * Y = Y * number E n)
    (X : A) : P E n (X*Y) = P E n X * Y := by sorry

theorem P_star (hE : Resolution E) (n : ι → ℤ) (X : A) :
    star (P E n X) = P E n (star X) := by sorry

end FourierSchur.HolomorphicModes

end
end

-- Exterior Power Moment Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! I.1 propagator on actual mixed word registers. Each exterior copy
occupies r physical sites and each group uses r copies. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Flow
open MixedConnection HilbertConnection Finset
open scoped Matrix.Norms.Operator Classical
variable {S I G W : Type} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]

def units (I : Type) [Fintype I] [DecidableEq I] (d : S → Bool) (A : Finset S) :
    Matrix I I (Op (Space S I)) := Matrix.of fun i j => block d A j i

theorem units_law (d : S → Bool) (A : Finset S) : Law (units I d A) := by sorry

theorem units_separate (d : S → Bool) {A B : Finset S} (h : Disjoint A B) :
    Separate (units I d A) (units I d B) := by sorry

abbrev Addresses (W G : Type) (r : ℕ) := W ⊕ (G × Fin (r*r))
abbrev Letters (G : Type) (r : ℕ) := G × Fin (r+r)

def polarity (G : Type) (r : ℕ) (d : W → Bool) : Addresses W G r → Bool :=
  Sum.elim d (fun _ => false)

def data (G : Type) [DecidableEq G] (r : ℕ) (A : Finset W) : Finset (Addresses W G r) := A.image Sum.inl

def group (W : Type) [DecidableEq W] (r : ℕ) (g : G) : Finset (Addresses W G r) :=
  univ.image fun p => Sum.inr (g,p)

omit [Fintype G] [Fintype W] in
theorem group_disjoint (r : ℕ) (g h : G) (he : g ≠ h) :
    Disjoint (group W r g) (group W r h) := by sorry

omit [Fintype G] [Fintype W] in
theorem data_disjoint (r : ℕ) (g : G) (A : Finset W) :
    Disjoint (data G r A) (group W r g) := by sorry

/-- Exact conservation and both propagated observables, for every pulse
time and every unitary mixing M, including the four set phases. -/
theorem physical_propagation (r : ℕ) (d : W → Bool) (A : Finset W)
    (M : unitary (Matrix (Letters G r) (Letters G r) ℂ)) (t : ℝ)
    (i j : Letters G r) :
    let f : Letters G r → G := Prod.fst
    let U := units (Letters G r) (polarity G r d)
    let D := rotate M.val (U (data G r A))
    let E := blocks f (fun g => U (group W r g))
    let X := (r : ℂ)⁻¹ • coupling D E
    let T := (r : ℂ)⁻¹ • D
    let C := (r : ℂ)⁻¹ • E
    let P := pinch f T
    let K := P + C
    let z := Complex.I * t
    turn z X (K i j) = K i j ∧ turn z X (C i j) = turn (-z) K C i j ∧
    turn z X (T i j) = turn (-z) K (turn z P T) i j := by sorry

/-- The actual pulse is the coefficientwise controlled limit. Each
finite order has no open data entry for C, one for T, and growth
at most exp(6 ‖i t‖ v) even before degree truncation. -/
theorem physical_expansion (r : ℕ) (d : W → Bool) (A : Finset W)
    (M : unitary (Matrix (Letters G r) (Letters G r) ℂ)) (t : ℝ)
    (i j : Letters G r) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    let f : Letters G r → G := Prod.fst
    let U := units (Letters G r) (polarity G r d)
    let D := rotate M.val (U (data G r A))
    let E := blocks f (fun g => U (group W r g))
    let X := (r : ℂ)⁻¹ • coupling D E
    let T := (r : ℂ)⁻¹ • D
    let C := (r : ℂ)⁻¹ • E
    let P := pinch f T
    let K := P + C
    let z := Complex.I * t
    turn z X (K i j) = K i j ∧
    Packet.controlled v w z P C T ∧
    Packet.realizes z P C T i j (turn z X (C i j)) (turn z X (T i j)) := by sorry

end FourierSchur.ExteriorPowerMoment.Flow

end
end

-- Twist Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Independent endpoint cutoffs for the three-frequency equation -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSplit

open Set Filter Topology
open FourierSchur.Connection FourierSchur.ConnectionCommute FourierSchur.Infinity
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear
open FourierSchur.TwistData FourierSchur.TwistSignal

variable {A : Type*} [CStarAlgebra A] {X : Signal A} {U : ℝ → A} {F : A}
  {s r : ℝ → ℝ}

theorem long_limit (h : Flow (Ioi 0) X.coeff U)
    (hl : Tendsto (transport (stripped X.value U) (framed X.b U)) (𝓝[>] 0) (𝓝 F))
    (hs : Tendsto s atTop (𝓝[>] 0)) (hr : Tendsto r atTop atTop) :
    Tendsto (fun t => star (frame X.b (r t)) * seg U (s t) (r t) * frame X.value (s t))
      atTop (𝓝 F) := by sorry

theorem split (hf : X.limit F) (hs : Tendsto s atTop (𝓝[>] 0))
    (hr : Tendsto r atTop atTop) :
    ∃ U, Flow (Ioi 0) X.coeff U ∧
      Near (fun t => seg U (s t) (r t))
        (fun t => frame X.b (r t) * F * star (frame X.value (s t))) := by sorry

end FourierSchur.TwistSplit

end
end

-- Twist Transverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Scaling the two-pole model in Lemma F.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTransverse

open Set Filter Topology
open FourierSchur.Connection FourierSchur.ConnectionCommute FourierSchur.Infinity
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear

variable {A : Type*} [CStarAlgebra A] {X Y F : A} {U : ℝ → A}
  {s r : ℝ → ℝ} {a : ℝ}

def model (X Y : A) (a y : ℝ) : A := y⁻¹ • X - (a-y)⁻¹ • Y

def rescale (U : ℝ → A) (a y : ℝ) : A := U (y/a)

theorem scaled (hu : Flow (Ioo (0:ℝ) 1) (phi X Y) U) (ha : 0 < a) :
    Flow (Ioo 0 a) (model X Y a) (rescale U a) := by sorry

theorem normalize (hx : star X = -X) (hy : star Y = -Y) (U : ℝ → A)
    {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    trim X Y (seg (rescale U a) b (a-b)) b =
      trim X Y (transport (stripped X U) (stripped Y (fun v => U (1-v))) (b/a)) a := by sorry

theorem transverse (hf : Phi X Y F)
    (hp : ∀ᶠ t in atTop, 0 < s t ∧ 2*s t < r t)
    (ht : Tendsto (fun t => s t/r t) atTop (𝓝[>] 0)) :
    ∃ V : ℝ → ℝ → A,
      (∀ᶠ t in atTop, Flow (Icc (s t) (r t - s t)) (model X Y (r t)) (V t)) ∧
      Near (fun t => trim X Y (seg (V t) (s t) (r t-s t)) (s t))
        (fun t => trim X Y F (r t)) := by sorry

end FourierSchur.TwistTransverse

end
end

-- C One Tree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. Conditional probabilities, prefix masses and branch coefficients. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneTree
open Model NandCompiler Finset

variable {m k : ℕ}

def extend (x : Bits k) : Bits m := fun i => if h : i.val < k then x ⟨i.val,h⟩ else false

def snoc (k : ℕ) : Bits k × Bool ≃ Bits (k+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Bool))

theorem init_snoc (x : Bits k) (b : Bool) : Fin.init (snoc k (x,b)) = x := by sorry

theorem last_snoc (x : Bits k) (b : Bool) : snoc k (x,b) (Fin.last k) = b := by sorry

theorem extend_last (x : Bits k) (hk : k < m) : extend x (⟨k,hk⟩ : Fin m) = false := by sorry

theorem extend_full (x : Bits m) : extend x = x := by sorry

theorem extend_empty (x : Bits 0) : extend x = zeros m := by sorry

theorem extend_snoc (x : Bits k) (b : Bool) (hk : k < m) :
    extend (snoc k (x,b)) = Function.update (extend x) (⟨k,hk⟩ : Fin m) b := by sorry

def branch (f : Bits m → Fin m → Bool → ℂ) : (k : ℕ) → Bits k → ℂ
  | 0, _ => 1
  | k+1, x => if h : k < m then branch f k (Fin.init x) *
      f (extend (Fin.init x)) ⟨k,h⟩ (x (Fin.last k)) else 0

theorem branch_snoc (f : Bits m → Fin m → Bool → ℂ) (x : Bits k) (b : Bool) (hk : k < m) :
    branch f (k+1) (snoc k (x,b)) = branch f k x * f (extend x) ⟨k,hk⟩ b := by sorry

def mass (q : Bits m → ℝ) (x : Bits k) : ℝ :=
  ∑ y : Bits m with ∀ j : Fin m, j.val < k → y j = extend x j, q y

def chance (q : Bits m → ℝ) (z : Bits m) (i : Fin m) : ℝ :=
  (∑ y : Bits m with (∀ j < i, y j = z j) ∧ y i = false, q y) /
  (∑ y : Bits m with ∀ j < i, y j = z j, q y)

theorem mass_nonneg {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (x : Bits k) :
    0 ≤ mass q x := by sorry

theorem mass_empty {q : Bits m → ℝ} (hq : ∑ y, q y = 1) (x : Bits 0) :
    mass q x = 1 := by sorry

theorem mass_full (q : Bits m → ℝ) (x : Bits m) : mass q x = q x := by sorry

theorem mass_snoc (q : Bits m → ℝ) (x : Bits k) (b : Bool) (hk : k < m) :
    mass q (snoc k (x,b)) = ∑ y : Bits m with
      (∀ j : Fin m, j.val < k → y j = extend x j) ∧ y ⟨k,hk⟩ = b, q y := by sorry

theorem mass_split (q : Bits m → ℝ) (x : Bits k) (hk : k < m) :
    mass q (snoc k (x,false)) + mass q (snoc k (x,true)) = mass q x := by sorry

theorem mass_sum {q : Bits m → ℝ} (hq : ∑ y, q y = 1) (hk : k ≤ m) :
    ∑ x : Bits k, mass q x = 1 := by sorry

theorem chance_eq (q : Bits m → ℝ) (x : Bits k) (hk : k < m) :
    chance q (extend x) ⟨k,hk⟩ = mass q (snoc k (x,false)) / mass q x := by sorry

theorem chance_bounds {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (x : Bits k) (hk : k < m) :
    0 ≤ chance q (extend x) ⟨k,hk⟩ ∧ chance q (extend x) ⟨k,hk⟩ ≤ 1 := by sorry

theorem mass_child {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (x : Bits k) (hk : k < m) (b : Bool) :
    mass q (snoc k (x,b)) =
      mass q x * (if b then 1-chance q (extend x) ⟨k,hk⟩ else chance q (extend x) ⟨k,hk⟩) := by sorry

end FourierSchur.COneTree

end
end

-- C Two Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Specification of a sequential conditional-probability algorithm -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open BitCircuit COneFlow Model

def CTwoResult {X I : Type} [Encoding I] {m : ℕ} (input : X → I)
    (cond : X → Bits m → Fin m → ℝ) (L G : ℕ) : Prop :=
  ∃ (B S : Type) (_ : Encoding B) (_ : Encoding S)
    (out : X → Bits m → Fin m → Prob L) (s t : ℕ),
    Nonempty (Plan input out s t B S) ∧ s ≤ (m+1)*G ∧ t ≤ G ∧
      width B ≤ (m+1)*G ∧ width S ≤ G ∧
      ∀ x z i, |val (out x z i) - cond x z i| ≤ ((2:ℝ)^L)⁻¹ ^ 12

end FourierSchur

end
end

-- C Build Cell Level
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Selecting a scale from binary coordinates
Shifts at fixed scales use static bit addresses. Two additional bits in
the comparison registers prevent overflow for every input word.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildCell

open FourierSchur.BitCircuit FourierSchur.Interpolation

abbrev Input (L : ℕ) := BitVec (L+2) × BitVec (L+2)

theorem shift (n k : ℕ) : HasCost (fun x : BitVec n => x >>> k) (n*2) := by sorry

def offset (L k c : ℕ) (x : BitVec (L+2)) : BitVec (L+4) :=
  (x >>> k).setWidth (L+4) + BitVec.ofNat (L+4) c

theorem offset_val (L k : ℕ) {c : ℕ} (hc : c ≤ 3) (x : BitVec (L+2)) :
    (offset L k c x).toNat = x.toNat / 2^k + c := by sorry

def offsetCost (L : ℕ) : ℕ :=
  ((L+2)*2+(L+4)*2)+2+8*((L+4)+1)^2

def testCost (L : ℕ) : ℕ :=
  offsetCost L + offsetCost L + (4*(L+4)+5)

theorem addition_cost (n w k : ℕ) (c : BitVec w) :
    HasCost (fun x : BitVec n => (x >>> k).setWidth w + c)
      ((n*2+w*2)+2+8*(w+1)^2) := by sorry

theorem offset_cost (L k c : ℕ) : HasCost (offset L k c) (offsetCost L) := by sorry

theorem less {A : Type} [Encoding A] (L k : ℕ) {c d : ℕ} (hc : c ≤ 3) (hd : d ≤ 3)
    {f g : A → BitVec (L+2)} (hf : HasCost f 0) (hg : HasCost g 0) :
    HasCost (fun a => decide ((f a).toNat / 2^k + c < (g a).toNat / 2^k + d)) (testCost L) := by sorry

theorem test_cost (L k : ℕ) :
    HasCost (fun p : Input L => decide (eligible p.1.toNat p.2.toNat (k+1))) (testCost L) := by sorry

/-- A scan over all possible levels, returning the last eligible result.
Only the fixed index k is used by the subcircuits. -/
theorem scan {B : Type} [Encoding B] (L n : ℕ) (f : ℕ → Input L → B)
    {s : ℕ} (hf : ∀ k, HasCost (f k) s) :
    HasCost (fun p : Input L => f (level n p.1.toNat p.2.toNat) p)
      (s + n*(testCost L + s + width B * 3)) := by sorry

end FourierSchur.CBuildCell

end
end

-- C Two Det Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.2. Division-free simultaneous determinant and adjugate,
with a common positive factorial scaling. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoDet

abbrev Words (ι : Type) (w : ℕ) := ι → ι → BitVec w

def digits (r w : ℕ) := (r+1)*(w+2*r+5)+2

def fee (r w : ℕ) := 100000*(r+1)^8*(digits r w+1)^3

variable {ι : Type} {w : ℕ}

def decode (M : Words ι w) : Matrix ι ι ℤ := Matrix.of (fun i j => (M i j).toInt)

def encode (p : ℕ) (M : Matrix ι ι ℤ) : Words ι p := fun i j => (M i j : BitVec p)

variable [Fintype ι] [DecidableEq ι]

def recur (M : Matrix ι ι ℤ) : ℕ → Matrix ι ι ℤ
  | 0 => 1
  | k+1 =>
    let X := recur M k * M
    X.trace • (1 : Matrix ι ι ℤ) - ((k:ℤ)+1) • X

def numerator (M : Matrix ι ι ℤ) :=
  (Fintype.card ι : ℤ) • recur M (Fintype.card ι - 1)

def denominator (M : Matrix ι ι ℤ) :=
  if Fintype.card ι = 0 then (1 : ℤ) else (recur M (Fintype.card ι - 1) * M).trace

def compute (M : Words ι w) :
    Words ι (digits (Fintype.card ι) w) × BitVec (digits (Fintype.card ι) w) :=
  (encode _ (numerator (decode M)), (denominator (decode M) : BitVec _))

end FourierSchur.CTwoDet

end
end

-- Elementary Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.2. Signed fixed-point arithmetic over Boolean circuits

A word has p fractional bits, p integer bits and four guard/sign bits. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ElementaryFixed
open FourierSchur.BitCircuit FourierSchur.ElementaryBits

abbrev W (p : ℕ) := BitVec (2*p+4)
abbrev C (p : ℕ) := W p × W p

variable {p : ℕ}

def val (x : W p) : ℝ := (x.toInt:ℝ) / 2^p
def cv (z : C p) : ℂ := Complex.mk (val z.1) (val z.2)
def quant (p : ℕ) (x : ℝ) : W p := BitVec.ofInt (2*p+4) ⌊x*2^p⌋

def ofNatWord (p : ℕ) {n : ℕ} (x : BitVec n) : W p :=
  x.setWidth (2*p+4) * BitVec.ofInt _ (2^p)

def mul (x y : W p) : W p :=
  BitVec.ofInt _ ((x.toInt * y.toInt) >>> p)

def cmul (x y : C p) : C p :=
  (mul x.1 y.1 - mul x.2 y.2, mul x.1 y.2 + mul x.2 y.1)

def cost (p : ℕ) : ℕ := 100000 * (p+1)^4

theorem scale (p : ℕ) : (2:ℝ)^(2*p+4-1) = 8 * 2^p * 2^p := by sorry

theorem val_int {x : ℤ} (hx : |(x:ℝ)/2^p| ≤ 4*2^p) :
    val (p:=p) (BitVec.ofInt _ x) = (x:ℝ)/2^p := by sorry

theorem val_quant' (p : ℕ) {x : ℝ} (hx : |x| ≤ 2*2^p) :
    |val (quant p x)-x| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem val_quant (p : ℕ) {x : ℝ} (hx : |x| ≤ (2:ℝ)^p) :
    |val (quant p x)-x| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem val_add {x y : W p} (h : |val x + val y| ≤ 4*2^p) :
    val (x+y) = val x + val y := by sorry

theorem val_sub {x y : W p} (h : |val x - val y| ≤ 4*2^p) :
    val (x-y) = val x - val y := by sorry

theorem mul_eq (x y : W p) : mul x y = quant p (val x * val y) := by sorry

theorem val_mul {x y : W p} (h : |val x * val y| ≤ 2^p) :
    |val (mul x y) - val x * val y| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem val_ofNatWord {n : ℕ} (hn : n ≤ p) (x : BitVec n) :
    val (ofNatWord p x) = (x.toNat:ℝ) := by sorry

theorem cv_re (x : C p) : (cv x).re = val x.1 := by sorry

theorem cv_im (x : C p) : (cv x).im = val x.2 := by sorry

theorem cv_cmul {x y : C p} (h : ‖cv x‖ * ‖cv y‖ ≤ 2^p) :
    ‖cv (cmul x y) - cv x * cv y‖ ≤ 4*((2:ℝ)^p)⁻¹ := by sorry

theorem add_cost (p : ℕ) :
    HasCost (fun z : W p × W p => z.1 + z.2) (cost p) := by sorry

theorem sub_cost (p : ℕ) :
    HasCost (fun z : W p × W p => z.1 - z.2) (cost p) := by sorry

theorem lt_cost (p : ℕ) :
    HasCost (fun z : W p × W p => decide (val z.1 < val z.2)) (cost p) := by sorry

theorem ofNatWord_cost (p n : ℕ) (_hn : n ≤ p) :
    HasCost (fun x : BitVec n => ofNatWord p x) (cost p) := by sorry

theorem mul_charge (p : ℕ) :
    HasCost (fun z : W p × W p => mul z.1 z.2) (16*(4*p+11)^3) := by sorry

theorem mul_cost (p : ℕ) :
    HasCost (fun z : W p × W p => mul z.1 z.2) (cost p) := by sorry

theorem cmul_cost (p : ℕ) :
    HasCost (fun z : C p × C p => cmul z.1 z.2) (cost p) := by sorry

end FourierSchur.ElementaryFixed

end
end

-- SK Evaluate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Evaluation of an allowed gate word to dyadic precision

Only local gate numerators and the locations of active wires are used.
The entrywise error estimate applies to the full complex matrix.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluate
open Model Model.Generation SKEvaluateCore

variable {n : ℕ}

def precision (p m : ℕ) : ℕ := p + 6*m + 2

/-- The scaled identity contributes one extra factor of the common scale. -/
def shift (p m : ℕ) : ℕ := (precision p m + 6)*m + 2

theorem scale (p m : ℕ) : precision p m * (m+1) = p + shift p m := by sorry

/-- Add half the denominator before arithmetic right shift. -/
def nearest (s : ℕ) (z : ℤ) : ℤ := (z + 2^s) >>> (s+1)

theorem nearest_accurate (p s : ℕ) (x : ℝ) (z : ℤ)
    (h : |(z:ℝ) - x*2^(p+(s+1))| ≤ 2^s) : AccurateReal x (nearest s z) p := by sorry

def rounded (s : ℕ) (x : Gaussian) : Gaussian :=
  (nearest s x.1, nearest s x.2)

def eval (num : ∀ g : Gate n, ℕ → Numerators g.active) (C : Circuit n) (p : ℕ) :
    Numerators n :=
  let q := precision p C.length
  let A := raw num q C
  cache fun i j => rounded ((q+6)*C.length+1) (A i j)

theorem accurate (hn : n ≤ 3) (num : ∀ g : Gate n, ℕ → Numerators g.active)
    (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (precision p C.length)) (precision p C.length)) :
    Accurate (run C) (eval num C p) p := by sorry

end FourierSchur.SKEvaluate

end
end

-- Refine Denominator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Normalization on consecutive equal-letter positions -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineDenominator

open Finset Tableaux RefineCode
variable {n d : ℕ}

abbrev group (l : Label n d) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, letters l.2 (σ i) = letters l.2 i}

theorem factorial (S : Finset (Fin n)) :
    (∏ i ∈ S, (S.filter (i ≤ ·)).card) = S.card.factorial := by sorry

theorem card_nat (l : Label n d) :
    Fintype.card (group l) = ∏ i, (StripLaw.tails l.2 i).card := by sorry

theorem card (l : Label n d) : (Fintype.card (group l):ℝ) = StripLaw.denominator l.2 := by sorry

theorem interval (i : Fin n) (S : Finset (Fin n))
    (h : ∀ j ∈ S, i < j ∧ ∀ k, i < k → k < j → k ∈ S) :
    (∏ j ∈ S, (1 + ((j.val:ℝ)-i.val)⁻¹)) = (S.card : ℝ)+1 := by sorry

theorem prod (l : Label n d) :
    (∏ i, ∏ j ∈ Ioi i, if letters l.2 i = letters l.2 j then
      1 + ((j.val:ℝ)-i.val)⁻¹ else 1) = StripLaw.denominator l.2 := by sorry

end FourierSchur.RefineDenominator

end
end

-- Refine Injective
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Injectivity of the retained and prepared records in Algorithm 4.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineCode
open Tableaux SchurCode

variable {n : ℕ}

theorem tab_injective (s : Shape n) : Function.Injective (tab (s:=s)) := by sorry

theorem records_shape {d : ℕ} (l : Label n d) (p : Fin n × Fin n) :
    p ∈ l.1.val ↔ ∃ i, (data l i).1 = p := by sorry

theorem data_injective (n d : ℕ) : Function.Injective (data (n:=n) (d:=d)) := by sorry

end FourierSchur.RefineCode

end
end

-- Refine Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The probability of a complete binary key assignment

The pair contribution depends on the first strict bit difference.
A tied pair contributes one throughout the entire process.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefineKeys
open RefineCode Model Finset Tableaux
variable {n d h : ℕ}

def good (l : Label n d) (K : Keys n h) : Prop :=
  ∀ i j, i < j → letters l.2 i = letters l.2 j → K i < K j

def pair (A : Sites n d) (K : Keys n h) (i j : Fin n) : ℝ :=
  if A.letter i = A.letter j then
    if K i < K j then 1 + ((A.pos j:ℝ) - A.pos i)⁻¹
    else if K j < K i then 1 + ((A.pos i:ℝ) - A.pos j)⁻¹
    else 1
  else 1

def weight (A : Sites n d) (K : Keys n h) : ℝ :=
  Refinement.uniform K * ∏ i, ∏ j ∈ Ioi i, pair A K i j

def append (K : Keys n h) (z : Bits n) : Keys n (h+1) :=
  fun i => ⟨2*(K i).val + (z i).toNat,by
    rw [pow_succ]
    have := (K i).isLt
    cases z i <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩

theorem append_val (K : Keys n h) (z : Bits n) (i : Fin n) :
    (append K z i).val = 2*(K i).val + (z i).toNat := by sorry

theorem append_inj : Function.Injective
    (fun x : Keys n h × Bits n => append x.1 x.2) := by sorry

def extend (n h : ℕ) : Keys n h × Bits n ≃ Keys n (h+1) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨append_inj,by
    simp [Keys,Bits,pow_succ,mul_pow]⟩)

theorem pair_swap (A : Sites n d) (K : Keys n h) (i j : Fin n) :
    pair A K i j = pair A K j i := by sorry

theorem sorted_weight (A : Sites n d) (K : Keys n h) (σ : Equiv.Perm (Fin n))
    (hs : ∀ i j, i < j → A.letter (σ i) = A.letter (σ j) → K (σ i) < K (σ j)) :
    weight A K = Refinement.uniform K * ∏ i, ∏ j ∈ Ioi i,
      if A.letter (σ i) = A.letter (σ j) then 1 + ((A.pos (σ j):ℝ) - A.pos (σ i))⁻¹
      else 1 := by sorry

end FourierSchur.RefineKeys

end
end

-- Refine Lists
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. A single key bit on the entire tableau

Each prefix class is one consecutive list after sorting by letter, prefix
and column. The layer law is stated in the original cell order. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RefineLists
open RefineCode
variable {n d h : ℕ}

def group (A : Sites n d) (K : Keys n h) (i : Fin n) :=
  toLex (A.letter (order A K i),K (order A K i))

theorem group_eq (A : Sites n d) (K : Keys n h) (i j : Fin n) :
    group A K i = group A K j ↔
      A.letter (order A K i) = A.letter (order A K j) ∧
      K (order A K i) = K (order A K j) := by sorry

theorem group_mono (A : Sites n d) (K : Keys n h) : Monotone (group A K) := by sorry

theorem group_strict (A : Sites n d) (K : Keys n h) (i j : Fin n)
    (h : i < j) (he : group A K i = group A K j) :
    A.pos (order A K i) < A.pos (order A K j) := by sorry

def lists (A : Sites n d) (K : Keys n h) : COneLaw.Lists n n :=
  grouped (group A K) (group_mono A K) (A.pos ∘ order A K) (group_strict A K)
    (fun i => A.bound (order A K i))

theorem coord (A : Sites n d) (K : Keys n h) (i : Fin n) :
    (lists A K).coord i = A.pos (order A K i) := by sorry

theorem block (A : Sites n d) (K : Keys n h) (i j : Fin n) :
    (lists A K).block i = (lists A K).block j ↔
      A.letter (order A K i) = A.letter (order A K j) ∧
      K (order A K i) = K (order A K j) := by sorry

theorem ratio_symm (a b x y : ℝ) : (b-a)/(y-x) = (a-b)/(x-y) := by sorry

theorem factor_symm (A : Sites n d) (K : Keys n h) (z : Model.Bits n) (i j : Fin n) :
    factor A K z i j = factor A K z j i := by sorry

theorem layer_formula (A : Sites n d) (K : Keys n h) (z : Model.Bits n) :
    COneLaw.P (lists A K) (z ∘ order A K) = RefineCode.layer A K z := by sorry

theorem layer_nonneg (A : Sites n d) (K : Keys n h) (z : Model.Bits n) :
    0 ≤ layer A K z := by sorry

theorem layer_sum (A : Sites n d) (K : Keys n h) : ∑ z, layer A K z = 1 := by sorry

end FourierSchur.RefineLists

end
end

-- Refine Match Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Matching a sorted key record with a standard refinement

The permutation sends each position of the standard tableau to its
row-major input address. Its inverse assigns the prescribed sorted keys to
the input cells, even when different letters use the same key. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset

variable {n d h : ℕ}

def route (l : Label n d) (T : SYT l.1) : Equiv.Perm (Fin n) :=
  T.val.symm.trans (SchurCode.rowMajor l.1).symm

def unsort (l : Label n d) (T : SYT l.1) (K : Keys n h) : Keys n h :=
  K ∘ (route l T).symm

theorem route_cell (l : Label n d) (T : SYT l.1) (i : Fin n) :
    SchurCode.rowMajor l.1 (route l T i) = T.val.symm i := by sorry

theorem route_key (l : Label n d) (T : SYT l.1) (K : Keys n h) (i : Fin n) :
    unsort l T K (route l T i) = K i := by sorry

theorem route_letter (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (i : Fin n) :
    (sites l).letter (route l T i) = letters l.2 i := by sorry

theorem route_pos (l : Label n d) (T : SYT l.1) (i : Fin n) :
    (sites l).pos (route l T i) = content (T.val.symm i) := by sorry

theorem route_tab (l : Label n d) (T : SYT l.1) :
    Prod.fst ∘ data l ∘ route l T = tab T := by sorry

theorem order_of_sorted (A : Sites n d) (K : Keys n h) (σ : Equiv.Perm (Fin n))
    (hm : Monotone (A.letter ∘ σ))
    (hs : ∀ i j, i < j → A.letter (σ i) = A.letter (σ j) → K (σ i) < K (σ j)) :
    order A K = σ := by sorry

theorem sorted_route (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : ∀ i j, i < j → letters l.2 i = letters l.2 j → K i < K j) :
    ∀ i j, i < j → (sites l).letter (route l T i) = (sites l).letter (route l T j) →
      unsort l T K (route l T i) < unsort l T K (route l T j) := by sorry

theorem sorted_order (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : ∀ i j, i < j → letters l.2 i = letters l.2 j → K i < K j) :
    order (sites l) (unsort l T K) = route l T := by sorry

theorem route_mass (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) :
    (∏ i, ∏ j ∈ Ioi i,
      if (sites l).letter (route l T i) = (sites l).letter (route l T j)
      then 1 + (((sites l).pos (route l T j):ℝ) - (sites l).pos (route l T i))⁻¹
      else 1) = Strip.mass l.2 T := by sorry

theorem mass_coefficient (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) :
    Strip.mass l.2 T = (Canonical.vectors l.1 l.2).coeff T ^ 2 * StripLaw.denominator l.2 := by sorry

end FourierSchur.RefineMatch

end
end

-- Refine Match Overlap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. From matching basis records to a distance bound

Two injectively encoded unit vectors with nonnegative real amplitudes
have squared distance at most twice the missing matched probability.
This allows all unmatched records to have arbitrary overlaps. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace FourierSchur.RefineMatch
open Model NandCompiler Finset
variable {α β : Type} [Fintype α] [Fintype β] {w : ℕ}

def vec (x : α → Bits w) (a : α → ℝ) : Space w :=
  ∑ i, (a i : ℂ) • ket (x i)

theorem re_vec (x : α → Bits w) (a : α → ℝ) (y : β → Bits w) (b : β → ℝ) :
    (⟪vec x a,vec y b⟫_ℂ).re =
      ∑ j, ∑ i, if x i = y j then a i * b j else 0 := by sorry

theorem vec_norm (x : α → Bits w) (a : α → ℝ) (hx : Function.Injective x) :
    ‖vec x a‖^2 = ∑ i, a i^2 := by sorry

theorem matched_inner (x : α → Bits w) (a : α → ℝ) (y : β → Bits w) (b : β → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (P : β → Prop) [DecidablePred P]
    (hm : ∀ j, P j → b j ≠ 0 → ∃ i, x i = y j ∧ a i = b j) :
    ∑ j with P j, b j^2 ≤ (⟪vec x a,vec y b⟫_ℂ).re := by sorry

theorem matched_distance (x : α → Bits w) (a : α → ℝ) (y : β → Bits w) (b : β → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hA : ∑ i, a i^2 = 1)
    (hB : ∑ j, b j^2 = 1) (P : β → Prop) [DecidablePred P]
    (hm : ∀ j, P j → b j ≠ 0 → ∃ i, x i = y j ∧ a i = b j)
    (δ : ℝ) (hδ : 0 ≤ δ) (he : 1 - δ^2/2 ≤ ∑ j with P j, b j^2) :
    ‖vec x a - vec y b‖ ≤ δ := by sorry

end FourierSchur.RefineMatch

end
end

-- Physical Routing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Clean physical circuits for reversible embeddings. There need not
be a total bijection onto the output type, which permits unequal register
widths and redundant output such as a sorting trace. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.RoutingCircuit
open FourierSchur.BitCircuit
namespace FourierSchur.PhysicalRouting

variable {A B X : Type} [Encoding A] [Encoding B] {n m s t u : ℕ}

def before (x : Bits n) (m t : ℕ) := ket (join (join x (zeros m)) (zeros t))
def after (y : Bits m) (n t : ℕ) := ket (join (join (zeros n) y) (zeros t))

/-- Compute the output by XOR and use the reverse DAG on that output
to clear the original register. No wire containing the input is retained. -/
theorem transfer (p : Program n m t) (q : Program m n u)
    (input : X → Bits n) (output : X → Bits m)
    (hp : ∀ z, p.eval (input z) = output z) (hq : ∀ z, q.eval (output z) = input z) :
    ∃ c : Circuit (n+m+(t+u)), c.length ≤ 12*(t+u) + n + m ∧
      ∀ z, run c (before (input z) m (t+u)) = after (output z) n (t+u) := by sorry

/-- Specifications for both the circuit and its adjoint on arbitrary
superpositions, including all comparison wires in the output. -/
def Reversible (input : X → A) (output : X → B) (G : ℕ) : Prop :=
  ∃ u, u ≤ G ∧ ∃ c : Circuit (width A+width B+u), c.length ≤ G ∧ (dagger c).length ≤ G ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → X) (v : ι → ℂ),
      let src := ∑ i, v i • before (code (input (x i))) (width B) u
      let dst := ∑ i, v i • after (code (output (x i))) (width A) u
      run c src = dst ∧ run (dagger c) dst = src

theorem realize {input : X → A} {output : X → B} (f : From input output s)
    (g : From output input t) (G : ℕ) (hG : 192*(s+t)+width A+width B ≤ G) :
    Reversible input output G := by sorry

theorem compiler [LinearOrder B] (net : Primitives.Net n) (h : Compare B s) :
    Reversible (fun x : ℕ → B => RoutingNetwork.take n x)
      (fun x => (RoutingNetwork.take n (net.run x),net.trace x))
      (192 * net.cost * (5*s+27*width B) + 2*n*width B + net.cost) := by sorry

end FourierSchur.PhysicalRouting

end
end

-- Routing Record
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Records carrying a key, a stable tie-breaking position, and a payload.
The highest sentinel is distinguished from every occupied value, including
a record whose key and payload consist entirely of one-bits. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit
namespace FourierSchur.RoutingRecord

variable {A B X : Type} [Encoding A] [Encoding B] {k l m n a b : ℕ}

instance : Encoding (A ×ₗ B) where
  width := width (A × B)
  code x := code (ofLex x)
  inj := by
    intro x y h
    exact ofLex.injective (Encoding.inj h)

theorem asLex (A B : Type) [Encoding A] [Encoding B] :
    HasCost (fun x : A × B => toLex x) 0 := by sorry

theorem asPair (A B : Type) [Encoding A] [Encoding B] :
    HasCost (fun x : A ×ₗ B => ofLex x) 0 := by sorry

omit [Encoding A] [Encoding B] in
theorem lex_order [LinearOrder A] [LinearOrder B] (x y : A ×ₗ B) :
    decide (x < y) =
    (decide ((ofLex x).1 < (ofLex y).1) ||
      (!decide ((ofLex y).1 < (ofLex x).1) && decide ((ofLex x).2 < (ofLex y).2))) := by sorry

theorem lex_compare [LinearOrder A] [LinearOrder B] (h : Compare A k) (g : Compare B l) :
    Compare (A ×ₗ B) (2*k+l+2) := by sorry

section Sentinel
variable [Inhabited A]

def unpack (x : WithTop A) : Bool ×ₗ A :=
  WithTop.recTopCoe (toLex (true,default)) (fun a => toLex (false,a)) x

omit [Encoding A] in
theorem unpack_inj : Function.Injective (unpack (A := A)) := by sorry

instance : Encoding (WithTop A) where
  width := width (Bool ×ₗ A)
  code x := code (unpack x)
  inj := fun _ _ h => unpack_inj (Encoding.inj h)

omit [Encoding A] in
theorem unpack_lt [LinearOrder A] (x y : WithTop A) :
    unpack x < unpack y ↔ x < y := by sorry

theorem unpack_cost (A : Type) [Encoding A] [Inhabited A] :
    HasCost (fun x : WithTop A => unpack x) 0 := by sorry

theorem top_compare [LinearOrder A] (h : Compare A k) :
    Compare (WithTop A) (2*1+k+2) := by sorry

theorem withTop_cost (A : Type) [Encoding A] [Inhabited A] :
    HasCost (fun x : A => (x : WithTop A)) 2 := by sorry

end Sentinel

abbrev Word (a : ℕ) := Fin (2^a)
abbrev Cell (a b m : ℕ) := Word a ×ₗ (Fin (m+1) ×ₗ Word b)
abbrev Data (a b m : ℕ) := Fin m → Word a × Word b

def tag (x : Data a b m) (i : ℕ) : Cell a b m :=
  if hi : i < m then
    toLex ((x ⟨i,hi⟩).1, toLex (⟨i,by omega⟩,(x ⟨i,hi⟩).2))
  else default

def padded (x : Data a b m) := Primitives.pad m (tag x)

theorem cell_compare (a b m : ℕ) :
    Compare (WithTop (Cell a b m)) (2*1+(2*(4*a+5)+(2*(4*Nat.clog 2 (m+1)+5)+(4*b+5)+2)+2)+2) := by sorry

theorem cell_width (a b m : ℕ) :
    width (WithTop (Cell a b m)) = 1+(a+(Nat.clog 2 (m+1)+b)) := by sorry

theorem input_width (a b m : ℕ) : width (Data a b m) = m*(a+b) := by sorry

theorem tag_cost (i : Fin m) : HasCost (fun x : Data a b m => padded x i.val) 4 := by sorry

theorem pad_cost (a b m n : ℕ) :
    From (fun x : Data a b m => x) (fun x => RoutingNetwork.take n (padded x)) (n*4) := by sorry

theorem untag_cost (a b m : ℕ) :
    HasCost (fun z : WithTop (Cell a b m) =>
      ((ofLex (ofLex (unpack z)).2).1,(ofLex (ofLex (ofLex (unpack z)).2).2).2)) 0 := by sorry

theorem unpad_cost (a b m n : ℕ) (hn : m ≤ n) :
    From (fun x : Data a b m => RoutingNetwork.take n (padded x)) (fun x => x) 0 := by sorry

end FourierSchur.RoutingRecord

end
end
