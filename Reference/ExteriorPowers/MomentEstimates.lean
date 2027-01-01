import Reference.Arithmetic.ModularOperations
import Reference.Interactions.TwistSites
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.RepresentationTheory.YoungClassification
import Mathlib.Analysis.CStarAlgebra.Matrix
import Reference.Fourier.BinaryTransform
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Reference.Synthesis.EffectiveLibrary
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Reference.Interactions.TwoGroupLaplacian
import Reference.Synthesis.DenseLibrary
import Reference.RepresentationTheory.SchurEncoding
import Mathlib.Data.BitVec
import Reference.QueryCircuits.QueryKeyBase

-- Exterior Power Moment Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The expansion is constructed without access to any position, group or
array labels. Each term is charged by the transposition distance of its
endpoint permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer HaarOrder Finset
open scoped Classical
variable {V G : Type} [DecidableEq V] [DecidableEq G] {N r : ℕ}

theorem occ_X (I : Finset (Fin N)) (x : V → Fin N) (i j : V) (s : Bool) :
    occ I (changeX x i j s) = changeX (occ I x) i j s := by sorry

theorem occ_Y (I : Finset (Fin N)) (x : V → Fin N) (i j : V) (s : Bool) :
    occ I (changeY x i j s) = changeY (occ I x) i j s := by sorry

variable [Fintype V] {A : Type} [Ring A] [Algebra ℂ A] {I : Finset (Fin N)}

theorem coefficient_bound (hr : 0 < r) (a b : V → Bool) (i j : V) (s : Bool)
    (p : Equiv.Perm V) (c : ℂ) (hc : ‖c‖ * (r:ℝ) ^ distance p ≤ 1) :
    ‖coefficient r a b i j s * c‖ * (r:ℝ) ^ distance (join i j s p) ≤ 1 := by sorry

omit [Fintype V] in
theorem step_expand (R : Model G A r I) (g : V → G) (x y : V → Fin N) {L : List V}
    {i j : V} (hi : i ∉ L) (hj : j ∈ i::L) (s : Bool) {n : ℕ}
    (p : Fin n → Equiv.Perm V) (c : Fin n → (V → Bool) → (V → Bool) → ℂ)
    (hp : ∀ z, p z i = i)
    (hm : ∀ u v : V → Fin N, moment R g u v L = ∑ z,
      if Matches L (p z) g u v then c z (occ I u) (occ I v) else 0) :
    step R g x y i j L s = ∑ z, if Matches (i::L) (join i j s (p z)) g x y
      then coefficient r (occ I x) (occ I y) i j s *
        c z (changeX (occ I x) i j s) (changeY (occ I y) i j s) else 0 := by sorry

theorem expansion (hr : 0 < r) {L : List V} (hl : L.Nodup) :
    ∃ n, n = 2^L.length * L.length.factorial ∧ ∃ p : Fin n → Equiv.Perm V,
      ∃ c : Fin n → (V → Bool) → (V → Bool) → ℂ,
        (∀ z k, k ∉ L → p z k = k) ∧
        (∀ z a b, ‖c z a b‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
        ∀ (I : Finset (Fin N)) (R : Model G A r I) (g : V → G) (x y : V → Fin N),
          moment R g x y L = ∑ z,
            if Matches L (p z) g x y then c z (occ I x) (occ I y) else 0 := by sorry

/-- The permutation family is chosen before any letters or array/group
indices. The order is the original order of the v matrix entries. -/
theorem ordered_expansion (hr : 0 < r) (v : ℕ) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v),
      ∃ c : Fin n → (Fin v → Bool) → (Fin v → Bool) → ℂ,
        (∀ z a b, ‖c z a b‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
        ∀ (J : Finset (Fin N)) (R : Model G A r J) (g : Fin v → G) (x y : Fin v → Fin N),
          R.ev (List.ofFn fun i => R.op (g i) (x i) (y i)).prod =
            ∑ z, if ∀ i, g i = g (p z i) ∧ x i = y (p z i)
              then c z (occ J x) (occ J y) else 0 := by sorry

/-- Exact I.1 moment expansion on the tensor product of signed occupation
registers. The only data used by c are the occupied/empty set bits. -/
theorem occupation_estimate (G : Type) [DecidableEq G] (hr : 0 < r) (v : ℕ) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v),
      ∃ c : Fin n → (Fin v → Bool) → (Fin v → Bool) → ℂ,
        (∀ z a b, ‖c z a b‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
        ∀ (J : Finset (Fin N)) (g : Fin v → G) (x y : Fin v → Fin N),
          (List.ofFn fun i => entry r (g i) (x i) (y i)).prod (ket _ J) (fun _ => J) =
            ∑ z, if ∀ i, g i = g (p z i) ∧ x i = y (p z i)
              then c z (occ J x) (occ J y) else 0 := by sorry

end FourierSchur.ExteriorPowerMoment

end
end

-- Query Segments Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reduction of a commuting rectangle level to one three-frequency transport -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsProduct
open Set Filter Topology Connection ConnectionCommute TwistSites TwistData TwistSignal
open Infinity

variable {R : Type*} [CStarAlgebra R] {X Y : Signal R} {U V : ℝ → R} {F G Z : R}

structure Solves (X : Signal R) (U : ℝ → R) : Prop where
  base : U 1 = 1
  deriv : ∀ t > 0, HasDerivAt U (X.coeff t * U t) t

def Separate (X Y : Signal R) : Prop := ∀ s t, Commute (X.wave s) (Y.wave t)

theorem Solves.unit (hu : Solves X U) (t : ℝ) (ht : 0 < t) : U t ∈ unitary R := by sorry

theorem Solves.invariant (hu : Solves X U) (hc : ∀ s, Commute (X.wave s) Z)
    (t : ℝ) (ht : 0 < t) : Commute (U t) Z := by sorry

theorem Solves.left (hu : Solves X U) (hc : ∀ s, Commute (X.wave s) Z)
    (t : ℝ) (ht : 0 < t) : Commute (stripped X.value U t) Z := by sorry

theorem Solves.right (hu : Solves X U) (hc : ∀ s, Commute (X.wave s) Z)
    (t : ℝ) (ht : 0 < t) : Commute (framed X.b U t) Z := by sorry

theorem Separate.symm (h : Separate X Y) : Separate Y X := by sorry

theorem Separate.constant (h : Separate X Y) (t : ℝ) : Commute (X.wave t) Y.b := by sorry

theorem Solves.mul (hu : Solves X U) (hv : Solves Y V) (hc : Separate X Y) :
    Solves (combine X Y) (fun t => U t * V t) := by sorry

theorem Solves.transport_mul (hu : Solves X U) (hv : Solves Y V) (hc : Separate X Y)
    (t : ℝ) (ht : 0 < t) :
    transport (stripped X.value U) (framed X.b U) t *
      transport (stripped Y.value V) (framed Y.b V) t =
      transport (stripped (combine X Y).value (fun s => U s * V s))
        (framed (combine X Y).b (fun s => U s * V s)) t := by sorry

theorem product (hx : X.limit F) (hy : Y.limit G) (hc : Separate X Y) :
    (combine X Y).limit (F*G) := by sorry

end FourierSchur.QuerySegmentsProduct

end
end

-- Twist Cancel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Exact cancellation of the endpoint frames
The norm of the discrepancy between the two regularized paths is unchanged
when their common outer frames are removed. No asymptotic estimate enters
this algebraic step.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistCancel

open FourierSchur.ConnectionCommute FourierSchur.Infinity FourierSchur.TwistData
open FourierSchur.TwistCommute FourierSchur.TwistFrame FourierSchur.TwistSignal

variable {A : Type*} [CStarAlgebra A] {X Y Z F : A}

theorem skew_add (hx : star X = -X) (hy : star Y = -Y) : star (X+Y) = -(X+Y) := by sorry

theorem trim_left (hx : Commute X (Y+Z)) (hy : Commute Y (X+Z))
    (hf : Phi X Y F) (t : ℝ) :
    trim X Y F t * frame (Y+Z) t = frame (X+Z) t * F := by sorry

theorem trim_right (hx : Commute X (Y+Z)) (hy : Commute Y (X+Z)) (hz : star Z = -Z)
    (hf : Phi X Y F) (t : ℝ) :
    star (frame (X+Z) t) * trim X Y F t = F * star (frame (Y+Z) t) := by sorry

theorem first {L W : A} (hx : Commute X (Y+Z)) (hy : Commute Y (X+Z)) (hz : star Z = -Z)
    (hf : Phi X Y F) (t : ℝ) :
    (L * W * star (frame (X+Z) t)) * trim X Y F t =
      L * (W * F) * star (frame (Y+Z) t) := by sorry

theorem second {U V T S : A} (hx : Commute X (Y+Z)) (hy : Commute Y (X+Z))
    (hf : Phi X Y F) (hu : Commute U (Y+Z)) (hv : Commute V (X+Z))
    (hv' : V ∈ unitary A) (t : ℝ) :
    (star V * trim X Y F t * U) * (frame (Y+Z) t * T * S) =
      frame (X+Z) t * (star V * (F * U * T)) * S := by sorry

theorem remove {L P Q V S : A} (hl : L ∈ unitary A) (hs : S ∈ unitary A)
    (hv : V ∈ unitary A) :
    ‖L * P * S - L * (star V * Q) * S‖ = ‖V * P - Q‖ := by sorry

/-- The discrepancy after substituting the four asymptotic edges equals
the discrepancy in the binary identity at every pair of scales. -/
theorem distance (X Y Z : Signal A) (F G U V W T : A) (hr : Relations X Y Z)
    (hf : Phi X.value Y.value F) (hg : Phi X.b Y.b G)
    (hx : X.limit U) (hy : Y.limit V) (a R : ℝ) :
    ‖(frame (X.b+Z.b) R * W * star (frame (X.value+Z.value) a)) * trim X.value Y.value F a -
      (star V * trim X.b Y.b G R * U) *
        (frame (Y.b+Z.b) R * T * star (frame (Y.value+Z.value) a))‖ = ‖V * W * F - G * U * T‖ := by sorry

end FourierSchur.TwistCancel

end
end

-- Twist Rectangle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.2. Truncated flat rectangles in the rotated gauge -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistRectangle

open Set Filter Topology
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistCommute
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear
open FourierSchur.Infinity

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A}
variable {a b r : ℝ} {U : ℝ → ℝ → A}

def across (X Y : Signal A) (x y : ℝ) : A := X.coeff y - Y.coeff (x-y)

def along (X Z : Signal A) (b x : ℝ) : A := X.coeff (x-b) + Z.coeff x

def lower (U : ℝ → ℝ → A) (b x : ℝ) : A := U x b

def upper (U : ℝ → ℝ → A) (b x : ℝ) : A := U x (x-b)

def side (X : Signal A) (W : ℝ → A) (a r b : ℝ) : A :=
  trim X.value X.value (seg W a r) b

def cut (X Y : Signal A) (V : ℝ → A) (x b : ℝ) : A :=
  trim X.value Y.value (seg V b (x-b)) b

structure Chart (X Y Z : Signal A) (a r b : ℝ) (U : ℝ → ℝ → A) : Prop where
  cross : ∀ x ∈ Icc a r, Flow (Icc b (x-b)) (across X Y x) (U x)
  bot : Flow (Icc a r) (along Y Z b) (lower U b)
  top : Flow (Icc a r) (along X Z b) (upper U b)

theorem chart [Nontrivial A] (hr : Relations X Y Z)
    (hb : 0 < b) (ha : 2*b < a) (har : a ≤ r) :
    ∃ U, Chart X Y Z a r b U := by sorry

theorem compose {P Q R S W : A} (hq : Q ∈ unitary A) (hr : R ∈ unitary A) :
    (S * (W * star R) * Q) * (star Q * (R * star P)) = S * W * star P := by sorry

theorem shifted {f g x y l m : A}
    (hf : f ∈ unitary A) (hg : g ∈ unitary A) (hx : x ∈ unitary A) (hy : y ∈ unitary A) :
    (star g * (m * star y) * g) * (star g * (y * star l) * f) =
      (star g * (m * star x) * f) * (star f * (x * star l) * f) := by sorry

theorem paths (hu : Chart X Y Z a r b U) (har : a ≤ r) :
    side Y (upper U b) a r b * cut X Y (U a) a b =
      cut X Y (U r) r b * side X (lower U b) a r b := by sorry

end FourierSchur.TwistRectangle

end
end

-- Twist Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # F.2. Uniform comparison with the constant-mode middle evolution -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistMiddle
open Set TwistFlow TwistData TwistSignal TwistNear

variable {A : Type*} [CStarAlgebra A]
variable {R T x D : ℝ}

theorem interior (hT : 0 < T) (hx : x ∈ Icc T (R-T)) :
    0 < x ∧ 0 < R-x := by sorry

theorem integral_bound (hT : 0 < T) (hR : 2*T ≤ R) (hD : 0 ≤ D) (f f' : ℝ → A)
    (hf : ∀ x ∈ Icc T (R-T), HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Icc T (R-T), ‖f' x‖ ≤ D * weight R x) :
    ‖f (R-T) - f T‖ ≤ 2*D*T⁻¹ := by sorry

theorem variation (X Y : Signal A) (hT : 0 < T) (hR : 2*T ≤ R) {U V : ℝ → A}
    (hu : Flow (Icc T (R-T)) (full X Y R) U)
    (hv : Flow (Icc T (R-T)) (base X Y R) V) :
    ‖modified (shift X Y R) U V (R-T) - modified (shift X Y R) U V T‖ ≤
      2*rate (cost X+cost Y)*T⁻¹ := by sorry

theorem boundary (X Y : Signal A) (hT : 0 < T) {U V : ℝ → A}
    (hu : Flow (Icc T (R-T)) (full X Y R) U)
    (hv : Flow (Icc T (R-T)) (base X Y R) V) (hx : x ∈ Icc T (R-T)) :
    ‖star (V x) * U x - modified (shift X Y R) U V x‖ ≤
      2*(cost X+cost Y)*T⁻¹ := by sorry

theorem compare (X Y : Signal A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R T : ℝ, 0 < T → 2*T ≤ R → ∀ U V : ℝ → A,
      Flow (Icc T (R-T)) (fun y => X.coeff y - Y.coeff (R-y)) U →
      Flow (Icc T (R-T)) (fun y => y⁻¹ • X.b - (R-y)⁻¹ • Y.b) V →
      ‖seg U T (R-T) - seg V T (R-T)‖ ≤ C*T⁻¹ := by sorry

end FourierSchur.TwistMiddle

end
end

-- Holomorphic Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Passing from a bounded holomorphic operator family to the phase-log path -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicPath
open Set Matrix HolomorphicLimit
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K M : ℝ}

theorem analytic (F : ℂ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι))
    (hf : Bounded K M F) (hu : ∀ a ∈ Icc (-1:ℝ) 0, F a ∈ unitary _)
    (h0 : F 0 = 1) :
    PhaseLogLine.AnalyticPath K (2*M)
      (fun z => (Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)).symm (F z)) := by sorry

end FourierSchur.HolomorphicPath

end
end

-- C One Mask Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.1. Tensor law with arbitrary disabled blocks
An inactive block has the point mass at the zero word. The conditional
is required only at a prefix of strictly positive probability.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.COneMaskLaw
open Finset Model
open NandCompiler (zeros)
open COneLaw (Lists)

variable {m n N : ℕ} (s : Lists m n) (keep : Fin s.count → Bool)

/-- The exact, possibly singular, target factor on one block. -/
def first (b : Fin s.count) (v : Bits (s.len b)) : ℝ :=
  if keep b then Refinement.prob (s.nodes b) 1 v else if v = zeros _ then 1 else 0

/-- The corresponding softened factor on this block. -/
def second (N : ℕ) (b : Fin s.count) (v : Bits (s.len b)) : ℝ :=
  if keep b then Interpolation.law (s.nodes b) (Interpolation.shiftScale N) v
  else if v = zeros _ then 1 else 0

def P (z : Bits m) : ℝ := ∏ b, first s keep b (s.read z b)
def Q (N : ℕ) (z : Bits m) : ℝ := ∏ b, second s keep N b (s.read z b)

theorem normalized (f : ∀ b, Bits (s.len b) → ℝ) (hf : ∀ b, ∑ v, f b v = 1) :
    ∑ z, (∏ b, f b (s.read z b)) = 1 := by sorry

theorem P_sum : ∑ z, P s keep z = 1 := by sorry

theorem Q_sum (N : ℕ) : ∑ z, Q s keep N z = 1 := by sorry

theorem first_nonneg (b : Fin s.count) (v : Bits (s.len b)) : 0 ≤ first s keep b v := by sorry

theorem P_nonneg (z : Bits m) : 0 ≤ P s keep z := by sorry

theorem second_nonneg (h : 0 < N) (b : Fin s.count) (v : Bits (s.len b)) :
    0 ≤ second s keep N b v := by sorry

theorem Q_nonneg (h : 0<N) (z : Bits m) : 0 ≤ Q s keep N z := by sorry

theorem domination (h : 0<N) (z : Bits m) :
    (1-1/(N:ℝ)^12)^n.choose 2 * P s keep z ≤ Q s keep N z := by sorry

theorem overlap (h : 0<N) :
    (1-1/(N:ℝ)^12)^n.choose 2 ≤ ∑ z, Real.sqrt (P s keep z) * Real.sqrt (Q s keep N z) := by sorry

theorem distance (h : 0<N) :
    ∑ z, (Real.sqrt (P s keep z)-Real.sqrt (Q s keep N z))^2 ≤ ((n:ℝ)/(N:ℝ)^6)^2 := by sorry

open Interpolation (compatible estimate mass estimate_eq)
open COneLaw (free compatible_iff read_insert free_insert free_oi free_other read_other)

def weight (N : ℕ) (z : Bits m) (U : Finset (Fin m)) (b : Fin s.count) : ℝ :=
  ∑ r ∈ compatible (s.read z b) (free s U b), second s keep N b r

theorem factor (N : ℕ) (z : Bits m) (U : Finset (Fin m)) :
    (∑ y ∈ compatible z U, Q s keep N y) =
      ∏ b, weight s keep N z U b := by sorry

theorem cancel {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (i : ι)
    (h : ∀ j, j ≠ i → f j = g j) (hp : 0 < ∏ j, g j) :
    (∏ j, f j) / (∏ j, g j) = f i / g i := by sorry

theorem inactive (N : ℕ) (i : Fin m) (hi : keep (s.block i) ≠ true) (y : Bits m)
    (hy : y i ≠ false) : Q s keep N y = 0 := by sorry

theorem conditional (hN : 32*n ≤ N) (z : Bits m) (i : Fin m)
    (h : 0 < (∑ y : Bits m with ∀ j < i, y j = z j, Q s keep N y)) :
    COneTree.chance (Q s keep N) z i =
      if keep (s.block i) then COneLaw.cond s N z i else 1 := by sorry

end FourierSchur.COneMaskLaw

end
end

-- C Build Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. One-hot cell and lower dyadic endpoint from dynamic inputs
The promise on the coordinates is used for the correctness theorem only.
The Boolean circuits act on every pair of words of the indicated width.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildCell

open FourierSchur.Interpolation FourierSchur.BitCircuit
open FourierSchur.CFourSlots (Code)

def mark (L k : ℕ) (p : Input L) : Code L → Bool
  | none => false
  | some (e,a) => decide (e.val = k) &&
    decide (p.1.toNat / 2^e.val = p.2.toNat / 2^e.val + (a.val+1))

def hot (L : ℕ) (p : Input L) : Code L → Bool :=
  mark L (level L p.1.toNat p.2.toNat) p

def lower (L k : ℕ) (p : Input L) : BitVec (L+2) := (p.2 >>> k) <<< k

def base (L : ℕ) (p : Input L) : BitVec (L+2) :=
  lower L (level L p.1.toNat p.2.toNat) p

theorem hot_eq {L : ℕ} (p : Input L) (hj : p.2.toNat < p.1.toNat)
    (hi : p.1.toNat ≤ 2^L) (s : Code L) :
    hot L p s = decide (s = CFourSlots.code L p.1.toNat p.2.toNat hj hi) := by sorry

theorem base_value {L : ℕ} (p : Input L) :
    (base L p).toNat = CFourKernel.left L p.1.toNat p.2.toNat := by sorry

theorem base_eq {L : ℕ} (p : Input L) (_hj : p.2.toNat < p.1.toNat)
    (_hi : p.1.toNat ≤ 2^L) :
    (base L p).toNat = CFourKernel.left L p.1.toNat p.2.toNat := by sorry

theorem equality_cost (L k c : ℕ) (hc : c ≤ 3) :
    HasCost (fun p : Input L => decide (p.1.toNat / 2^k = p.2.toNat / 2^k + c))
      (testCost L + testCost L + 1) := by sorry

def markCost (L : ℕ) : ℕ := 2 + (testCost L + testCost L + 1) + 1

theorem mark_cost (L k : ℕ) (s : Code L) :
    HasCost (fun p : Input L => mark L k p s) (markCost L) := by sorry

theorem upshift (n k : ℕ) : HasCost (fun x : BitVec n => x <<< k) (n*2) := by sorry

def lowerCost (L : ℕ) : ℕ := (L+2)*2+(L+2)*2

theorem lower_cost (L k : ℕ) : HasCost (lower L k) (lowerCost L) := by sorry

open Polynomial

def budget : Polynomial ℕ :=
  let o : Polynomial ℕ := ((X+2)*2+(X+4)*2)+2+8*((X+4)+1)^2
  let t := o + o + (4*(X+4)+5)
  let m := 2 + (t + t + 1) + 1
  let b : Polynomial ℕ := (X+2)*2+(X+2)*2
  ((X+1)*3+1)*(m + X*(t + m + 3)) + (b + X*(t + b + (X+2)*3))

def hotCost (L : ℕ) := ((L+1)*3+1)*(markCost L + L*(testCost L + markCost L + 3))
def baseCost (L : ℕ) := lowerCost L + L*(testCost L + lowerCost L + (L+2)*3)

theorem budget_eval (L : ℕ) : budget.eval L = hotCost L + baseCost L := by sorry

theorem hot_raw (L : ℕ) : HasCost (hot L) (hotCost L) := by sorry

theorem base_raw (L : ℕ) : HasCost (base L) (baseCost L) := by sorry

theorem hot_cost (L : ℕ) : HasCost (hot L) (budget.eval L) := by sorry

theorem base_cost (L : ℕ) : HasCost (base L) (budget.eval L) := by sorry

theorem both_cost (L : ℕ) : HasCost (fun p => (hot L p,base L p)) (budget.eval L) := by sorry

end FourierSchur.CBuildCell

end
end

-- C Two Det Identity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.2. A factorial-scaled Faddeev–LeVerrier recurrence.
Extract successive coefficients from adj(I + tM) and det(I + tM).
The construction needs only addition and multiplication over ℤ. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.CTwoDet
open Matrix Polynomial Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem jacobi (A : Matrix ι ι ℤ[X]) :
    derivative A.det = (A.adjugate * A.map derivative).trace := by sorry

theorem leading (A : Matrix ι ι ℤ[X]) (h : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.coeff (Fintype.card ι) = (A.map (fun f => f.coeff 1)).det := by sorry

def pencil (M : Matrix ι ι ℤ) : Matrix ι ι ℤ[X] := 1 + (X:ℤ[X]) • M.map C

def aux (M : Matrix ι ι ℤ) (k : ℕ) : Matrix ι ι ℤ :=
  (pencil M).adjugate.map (fun f => f.coeff k)

omit [Fintype ι] in
theorem pencil_entry (M : Matrix ι ι ℤ) (i j : ι) :
    pencil M i j = C ((1 : Matrix ι ι ℤ) i j) + X * C (M i j) := by sorry

omit [Fintype ι] in
theorem pencil_degree (M : Matrix ι ι ℤ) (i j : ι) :
    (pencil M i j).natDegree ≤ 1 := by sorry

theorem top_det (M : Matrix ι ι ℤ) :
    (pencil M).det.coeff (Fintype.card ι) = M.det := by sorry

theorem top_aux (M : Matrix ι ι ℤ) : aux M (Fintype.card ι) = 0 := by sorry

theorem aux_zero (M : Matrix ι ι ℤ) : aux M 0 = 1 := by sorry

theorem entry_prod (M : Matrix ι ι ℤ) (k : ℕ) (i j : ι) :
    (((pencil M).adjugate * M.map C) i j).coeff k = (aux M k * M) i j := by sorry

theorem aux_trace (M : Matrix ι ι ℤ) (k : ℕ) :
    (aux M k * M).trace = (pencil M).det.coeff (k+1) * ((k:ℤ)+1) := by sorry

theorem aux_succ (M : Matrix ι ι ℤ) (k : ℕ) :
    aux M (k+1) + aux M k * M =
      (pencil M).det.coeff (k+1) • (1 : Matrix ι ι ℤ) := by sorry

theorem recur_eq (M : Matrix ι ι ℤ) (k : ℕ) :
    recur M k = (k.factorial : ℤ) • aux M k := by sorry

theorem denominator_eq (M : Matrix ι ι ℤ) :
    denominator M = ((Fintype.card ι).factorial:ℤ) * M.det := by sorry

theorem identity (M : Matrix ι ι ℤ) :
    numerator M * M = denominator M • (1 : Matrix ι ι ℤ) := by sorry

end FourierSchur.CTwoDet

end
end

-- C Two Pack Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Exact conversion between signed fixed-point grids

First sign-extend the integer word. Then increase the number of fractional
places by a fixed left shift. The additional integer places ensure even
the most negative representable source word fits the destination.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.CTwoPackFixed
open BitCircuit ElementaryFixed
variable {p q : ℕ}

def promote (q : ℕ) (x : W p) : W q :=
  x.signExtend (2*q+4) <<< (q-p)

theorem promote_cost (p q : ℕ) : HasCost (promote (p:=p) q) ((2*q+4)*2) := by sorry

theorem pow_int (w k : ℕ) : BitVec.twoPow w k = BitVec.ofInt w ((2:ℤ)^k) := by sorry

theorem promote_int (h : p ≤ q) (x : W p) :
    (promote q x).toInt = x.toInt * (2:ℤ)^(q-p) := by sorry

theorem val_promote (h : p ≤ q) (x : W p) : val (promote q x) = val x := by sorry

end FourierSchur.CTwoPackFixed

end
end

-- Elementary Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Compiling real polynomials to Boolean circuits

The coefficients are quantized independently. Arithmetic in the evaluation
DAG is modular and the no-wrap proof is required only for the final value. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryPolynomial
open Finset Polynomial FourierSchur.BitCircuit FourierSchur.ElementaryBits
open FourierSchur.ElementaryFixed FourierSchur.IntegerGates

def precision (w n p q : ℕ) : ℕ := w*n + n + p + q + 2

def gates (w n p q : ℕ) : ℕ :=
  let T := wordCost (2*precision w n p q+4)
  2 + n*(2 + (2+n*T) + T + T)

def integerPoly (b n : ℕ) (P : ℝ[X]) (x : ℤ) : ℤ :=
  ∑ i ∈ range n, ⌊P.coeff i * 2^b⌋ * x^i

def evaluate (w n p q : ℕ) (P : ℝ[X]) (x : BitVec w) : W (precision w n p q) :=
  BitVec.ofInt _ (integerPoly (precision w n p q) n P x.toInt)

theorem power_cost (w v i : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => (x.signExtend v)^i) (2+i*wordCost v) := by sorry

theorem eval_cost (w n p q : ℕ) (hw : 1 ≤ w) (P : ℝ[X]) :
    HasCost (evaluate w n p q P) (gates w n p q) := by sorry

theorem quantization (b : ℕ) (x : ℝ) :
    |(⌊x*2^b⌋:ℝ)/2^b - x| ≤ ((2:ℝ)^b)⁻¹ := by sorry

theorem budget (w n p q : ℕ) :
    (n:ℝ) * (((2:ℝ)^(precision w n p q))⁻¹ * 2^(w*n)) ≤ ((2:ℝ)^(p+1))⁻¹ := by sorry

theorem poly_error {w n : ℕ} (p q : ℕ) {P : ℝ[X]} (hP : P.natDegree < n) (x : BitVec w) :
    let b := precision w n p q
    |(integerPoly b n P x.toInt:ℝ)/2^b - P.eval (x.toInt:ℝ)| ≤ ((2:ℝ)^(p+1))⁻¹ := by sorry

theorem eval_error {w n : ℕ} (p q : ℕ) {P : ℝ[X]} (hP : P.natDegree < n) (x : BitVec w)
    {y : ℝ} (hy : |y| ≤ 2^q) (he : |P.eval (x.toInt:ℝ)-y| ≤ ((2:ℝ)^(p+1))⁻¹) :
    |val (evaluate w n p q P x) - y| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.ElementaryPolynomial

end
end

-- Elementary Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix E.1. Fixed-point powering by a binary exponent -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryPower
open FourierSchur.BitCircuit FourierSchur.ElementaryFixed

variable {p n : ℕ}

def one (p : ℕ) : C p := (quant p 1, quant p 0)

def step (x y : C p) (b : Bool) : C p :=
  if b then cmul (cmul y y) x else cmul y y

def ladder : ℕ → C p → BitVec n → C p
  | 0, _, _ => one p
  | k+1, x, u => step x (ladder k x (u >>> 1)) (u.getLsbD 0)

def cpow (x : C p) (u : BitVec n) : C p := ladder n x u

def powerCost (p n : ℕ) : ℕ := 2 + n*(3*cost p + 20*(p+n+4))

theorem cv_one (p : ℕ) : cv (one p) = 1 := by sorry

theorem cmul_error {x y : C p} {a b : ℂ} {d e : ℝ} (hp : 4 ≤ p)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hd : d ≤ 1) (he : e ≤ 1)
    (hx : ‖cv x-a‖ ≤ d) (hy : ‖cv y-b‖ ≤ e) :
    ‖cv (cmul x y) - a*b‖ ≤ 4*((2:ℝ)^p)⁻¹ + (2*d + e) := by sorry

theorem power_bit (u : BitVec n) (z : ℂ) :
    z^u.toNat = if u.getLsbD 0 then (z^(u >>> 1).toNat * z^(u >>> 1).toNat)*z
      else z^(u >>> 1).toNat * z^(u >>> 1).toNat := by sorry

theorem ladder_error (x : C p) (u : BitVec n) {z : ℂ} {δ : ℝ} (hp : 4 ≤ p)
    (hz : ‖z‖ ≤ 1) (hx : ‖cv x-z‖ ≤ δ)
    (k : ℕ) (hu : u.toNat < 2^k) (hsmall : (δ+4*((2:ℝ)^p)⁻¹)*2^(4*k) ≤ 1) :
    ‖cv (ladder k x u) - z^u.toNat‖ ≤ (δ+4*((2:ℝ)^p)⁻¹)*2^(4*k) := by sorry

theorem cpow_error (x : C p) (u : BitVec n) {z : ℂ} {δ : ℝ} (hp : 4 ≤ p)
    (hz : ‖z‖ ≤ 1) (hx : ‖cv x-z‖ ≤ δ) (hsmall : (δ+4*((2:ℝ)^p)⁻¹)*2^(4*n) ≤ 1) :
    ‖cv (cpow x u) - z^u.toNat‖ ≤ (δ+4*((2:ℝ)^p)⁻¹)*2^(4*n) := by sorry

theorem step_cost (p : ℕ) :
    HasCost (fun z : (C p × Bool) × C p => step z.1.1 z.2 z.1.2)
      (3*cost p + (2*p+4+ (2*p+4))*3) := by sorry

theorem shift_cost (n : ℕ) : HasCost (fun x : BitVec n => x >>> 1) (n*2) := by sorry

theorem low_cost (n : ℕ) : HasCost (fun x : BitVec n => x.getLsbD 0) 2 := by sorry

theorem ladder_cost (p n k : ℕ) :
    HasCost (fun z : C p × BitVec n => ladder k z.1 z.2)
      (2+k*(3*cost p + 20*(p+n+4))) := by sorry

theorem cpow_cost (p n : ℕ) :
    HasCost (fun z : C p × BitVec n => cpow z.1 z.2) (powerCost p n) := by sorry

end FourierSchur.ElementaryPower

end
end

-- Elementary Search
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Binary search with a shared comparator circuit

Bits are decided from most significant to least significant. The running
partial result and the original input are retained through the loop. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ElementarySearch
open FourierSchur.BitCircuit

variable {A : Type} {n : ℕ}

def trial (k : ℕ) (y : BitVec n) := y + BitVec.ofNat n (2^k)

def update (f : A × BitVec n → Bool) (k : ℕ) (z : A × BitVec n) : A × BitVec n :=
  (z.1, if f (z.1,trial k z.2) then trial k z.2 else z.2)

def loop (f : A × BitVec n → Bool) : ℕ → A × BitVec n → BitVec n
  | 0, z => z.2
  | k+1, z => loop f k (update f k z)

def search (f : A × BitVec n → Bool) (x : A) := loop f n (x,0)

def charge (n s : ℕ) := 2 + n*(2*(2+8*(n+1)^2)+s+3*n)

theorem trial_val {k : ℕ} {y : BitVec n} (h : y.toNat + 2^k < 2^n) :
    (trial k y).toNat = y.toNat + 2^k := by sorry

theorem loop_exact (f : A × BitVec n → Bool) (x : A) (m : ℕ)
    (hf : ∀ t, f (x,t) = true ↔ t.toNat ≤ m)
    (k : ℕ) (y : BitVec n)
    (hl : y.toNat ≤ m) (hu : m < y.toNat + 2^k) (ht : y.toNat + 2^k ≤ 2^n) :
    (loop f k (x,y)).toNat = m := by sorry

theorem search_exact (f : A × BitVec n → Bool) (x : A) {m : ℕ}
    (hm : m < 2^n) (hf : ∀ t, f (x,t) = true ↔ t.toNat ≤ m) :
    (search f x).toNat = m := by sorry

theorem search_real (f : A × BitVec n → Bool) (x : A) {r : ℝ}
    (hr : 0 ≤ r) (hu : r < 2^n)
    (hf : ∀ t, f (x,t) = true ↔ (t.toNat:ℝ) ≤ r) :
    (search f x).toNat = ⌊r⌋₊ := by sorry

variable [Encoding A]

theorem update_cost (f : A × BitVec n → Bool) {s : ℕ} (hf : HasCost f s) (k : ℕ) :
    HasCost (update f k) (2*(2+8*(n+1)^2)+s+3*n) := by sorry

theorem loop_cost (f : A × BitVec n → Bool) {s : ℕ} (hf : HasCost f s) (k : ℕ) :
    HasCost (loop f k) (k*(2*(2+8*(n+1)^2)+s+3*n)) := by sorry

theorem search_cost (f : A × BitVec n → Bool) {s : ℕ} (hf : HasCost f s) :
    HasCost (search f) (charge n s) := by sorry

end FourierSchur.ElementarySearch

end
end

-- Query Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1 and Proposition 7.1. Precision of the retained pulse time

The norm is the operator norm in each finite-dimensional application.
The floor encoding never leaves the closed promise interval, including
at negative times and both endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QueryPrecision
open ModeDecomposition ElementaryFixed
variable {A : Type*} [CStarAlgebra A]

def evolution (H : A) (D x : ℝ) : A := rotation H (-x / D)

theorem rotation_lipschitz {H : A} (hH : IsSelfAdjoint H) (x y : ℝ) :
    ‖rotation H x - rotation H y‖ ≤ |x-y| * ‖H‖ := by sorry

theorem evolution_unitary {H : A} (hH : IsSelfAdjoint H) (D x : ℝ) :
    evolution H D x ∈ unitary A := by sorry

theorem evolution_lipschitz {H : A} (hH : IsSelfAdjoint H) {D : ℝ} (hD : 0 < D) (x y : ℝ) :
    ‖evolution H D x - evolution H D y‖ ≤ |x-y| * ‖H‖ / D := by sorry

def time (p : ℕ) (x : ℝ) : ℝ := val (quant p x)

theorem time_error (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |time p x - x| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem time_bound (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |time p x| ≤ 1 := by sorry

theorem digital_error {H : A} (hH : IsSelfAdjoint H) {D : ℝ} (hD : 0 < D)
    (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ‖evolution H D (time p x) - evolution H D x‖ ≤ ((2:ℝ)^p)⁻¹ * ‖H‖ / D := by sorry

def bits (B : ℝ) (L : ℕ) : ℕ := 2 * ⌈B⌉₊ * L

theorem precision (B : ℝ) (L : ℕ) :
    ((2:ℝ)^(bits B L))⁻¹ ≤ Real.exp (-B*L) := by sorry

theorem exp_precision {H : A} (hH : IsSelfAdjoint H) {D : ℝ} (hD : 1 ≤ D)
    (B C : ℝ) (L : ℕ) (hN : ‖H‖ ≤ Real.exp (C*L)) {x : ℝ} (hx : |x| ≤ 1) :
    ‖evolution H D (time (bits (B+C) L) x) - evolution H D x‖ ≤ Real.exp (-B*L) := by sorry

end FourierSchur.QueryPrecision

end
end

-- SK Evaluate Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Fixed-width implementation of the Gaussian integer evaluator

Products and sums use the ring of residues modulo 2^w. The only signed
read is the last shift, where the numerator including the rounding bias
is proved to fit in the word.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluateWord
open Model Model.Generation SKEvaluateCore SKEvaluate

variable {n m w : ℕ}

abbrev Coeff (w : ℕ) := BitVec w × BitVec w
abbrev Mat (n w : ℕ) := Bits n → Bits n → Coeff w

def bits (w : ℕ) (A : Numerators n) : Mat n w := fun i j => ((A i j).1,(A i j).2)

def signed (A : Mat n w) : Numerators n := fun i j => ((A i j).1.toInt,(A i j).2.toInt)

def step (x : Mat n w × Mat n w) : Mat n w := fun i j =>
  (∑ k, ((x.1 i k).1 * (x.2 k j).1 - (x.1 i k).2 * (x.2 k j).2),
   ∑ k, ((x.1 i k).1 * (x.2 k j).2 + (x.1 i k).2 * (x.2 k j).1))

theorem step_bits (A B : Numerators n) (w : ℕ) :
    step (bits w A,bits w B) = bits w (multiply A B) := by sorry

def product (n w q : ℕ) : ∀ m, (Fin m → Mat n w) → Mat n w
  | 0, _ => bits w (fun i j => if i = j then (2^q,0) else 0)
  | m+1, x => step (product n w q m (fun i => x i.succ),x 0)

def input (num : Source n) (C : Circuit n) (w q : ℕ) : Fin C.length → Mat n w :=
  fun i => bits w (place (C.get i).wires (num (C.get i) q))

theorem product_eq (num : Source n) (C : Circuit n) (w q : ℕ) :
    product n w q C.length (input num C w q) = bits w (raw num q C) := by sorry

def size (p m : ℕ) := precision p m * (m+1) + 4

def bias (p m : ℕ) := (precision p m + 6)*m + 1

def roundedWord (s : ℕ) (x : BitVec w) : BitVec w :=
  (x + BitVec.ofInt w (2^s)).sshiftRight (s+1)

def finish (s : ℕ) (A : Mat n w) : Mat n w := fun i j =>
  (roundedWord s (A i j).1, roundedWord s (A i j).2)

def machine (n p m : ℕ) (X : Fin m → Mat n (size p m)) : Mat n (size p m) :=
  finish (bias p m) (product n (size p m) (precision p m) m X)

theorem bias_le (p m : ℕ) : bias p m ≤ precision p m * (m+1) := by sorry

theorem signed_round (p m : ℕ) (x : ℤ)
    (hx : |(x:ℝ)| ≤ 2*(2:ℝ)^(precision p m*(m+1))) :
    (roundedWord (bias p m) (BitVec.ofInt (size p m) x)).toInt = nearest (bias p m) x := by sorry

theorem numerator_le (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (precision p C.length)) (precision p C.length))
    (i j : Bits n) :
    ‖value (raw num (precision p C.length) C i j)‖ ≤
      2*(2:ℝ)^(precision p C.length*(C.length+1)) := by sorry

theorem machine_eq (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (precision p C.length)) (precision p C.length)) :
    signed (machine n p C.length (input num C (size p C.length) (precision p C.length))) =
      eval num C p := by sorry

theorem machine_accurate (hn : n ≤ 3) (num : Source n) (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (precision p C.length)) (precision p C.length)) :
    Accurate (run C)
      (signed (machine n p C.length (input num C (size p C.length) (precision p C.length)))) p := by sorry

end FourierSchur.SKEvaluateWord

end
end

-- TM Eval Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Integer sizes throughout a circuit evaluation

A suffix need not have the length used to choose the working precision.
We give one bound valid for every suffix and every working precision.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMEval
open Model Model.Generation SKEvaluateCore

variable {n : ℕ}

def width (q m : ℕ) := (q+6)*(m+1)+2

theorem raw_bound (hn : n ≤ 3) (num : Source n) (C : Circuit n) (q m : ℕ)
    (hm : C.length ≤ m) (h : ∀ g ∈ C, Accurate g.U (num g q) q) (i j : Bits n) :
    ‖value (raw num q C i j)‖ < (2:ℝ)^width q m := by sorry

theorem raw_size (hn : n ≤ 3) (num : Source n) (C : Circuit n) (q m : ℕ)
    (hm : C.length ≤ m) (h : ∀ g ∈ C, Accurate g.U (num g q) q) (i j : Bits n) :
    (raw num q C i j).1.natAbs < 2^width q m ∧
    (raw num q C i j).2.natAbs < 2^width q m := by sorry

end FourierSchur.TMEval

end
end

-- Refine Denominator Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Noncollision mass for the consecutive reference state -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefineDenominator
open Finset Tableaux RefineCode
open RefineKeys (good)
variable {n d h : ℕ}

theorem preserves (l : Label n d) (K : Keys n h) (i : Fin n) :
    letters l.2 (order (consecutive l) K i) = letters l.2 i := by sorry

theorem sorted_good (l : Label n d) (K : Keys n h) (hk : Function.Injective K) :
    good l (K ∘ order (consecutive l) K) := by sorry

theorem key_count (l : Label n d) (h : ℕ) :
    (univ.filter (fun K : Keys n h => Function.Injective K)).card ≤
      Fintype.card (group l) * (univ.filter (good l : Keys n h → Prop)).card := by sorry

theorem key_mass (l : Label n d) (h : ℕ) :
    (∑ K : Keys n h with Function.Injective K, Refinement.uniform K) ≤
      ∑ K : Keys n h with good l K, StripLaw.denominator l.2 * Refinement.uniform K := by sorry

theorem mass (l : Label n d) (h : ℕ) :
    1 - (n:ℝ)^2/(2*(2:ℝ)^h) ≤
      ∑ K : Keys n h with good l K, StripLaw.denominator l.2 * Refinement.uniform K := by sorry

end FourierSchur.RefineDenominator

end
end

-- Refine Keys Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Extending all prefixes by a binary layer

A strict comparison is permanent after its first different bit. Prefixes
that remain tied have pair factor one, including at the last layer. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineKeys
open RefineCode Model Finset
variable {n d h : ℕ}

theorem pos_sub_ne (A : Sites n d) {i j : Fin n} (hne : i ≠ j)
    (he : A.letter i = A.letter j) : (A.pos j:ℝ) - A.pos i ≠ 0 := by sorry

theorem append_strict (K : Keys n h) (z : Bits n) {i j : Fin n} (h : K i < K j) :
    append K z i < append K z j := by sorry

theorem split_pair (A : Sites n d) (K : Keys n h) (z : Bits n) {i j : Fin n}
    (he : A.letter i = A.letter j) (hk : K i = K j) (hi : z i = false) (hj : z j = true) :
    pair A (append K z) i j = factor A K z i j := by sorry

theorem tied_pair (A : Sites n d) (K : Keys n h) (z : Bits n) {i j : Fin n}
    (hne : i ≠ j) (he : A.letter i = A.letter j) (hk : K i = K j) (hz : z i = z j) :
    pair A (append K z) i j = factor A K z i j := by sorry

theorem pair_append (A : Sites n d) (K : Keys n h) (z : Bits n) {i j : Fin n}
    (hne : i ≠ j) :
    pair A (append K z) i j = pair A K i j * factor A K z i j := by sorry

theorem uniform_append (K : Keys n h) (z : Bits n) :
    Refinement.uniform (append K z) = Refinement.uniform K * ((2:ℝ)^n)⁻¹ := by sorry

theorem weight_append (A : Sites n d) (K : Keys n h) (z : Bits n) :
    weight A (append K z) = weight A K * layer A K z := by sorry

theorem weight_zero (A : Sites n d) (K : Keys n 0) : weight A K = 1 := by sorry

theorem weight_sum (A : Sites n d) (h : ℕ) : ∑ K : Keys n h, weight A K = 1 := by sorry

theorem weight_nonneg (A : Sites n d) (K : Keys n h) : 0 ≤ weight A K := by sorry

end FourierSchur.RefineKeys

end
end

-- Refine Sorted Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Joint child counts in a binary split

For any statistic depending only on the number of ones in every
occupied prefix group, a binary layer has the same expectation as
independent unbiased bits. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RefineSorted
open Model Finset COneLaw
variable {n : ℕ}

def count (z : Bits n) : Fin (n+1) :=
  ⟨Refinement.ones z, by
    have he : Refinement.ones z ≤ ∑ _ : Fin n, 1 := by
      refine sum_le_sum fun i _ => ?_
      split <;> omega
    simpa using Nat.lt_succ_of_le he⟩

def profile (L : Lists n n) (z : Bits n) : ∀ b, Fin (L.len b+1) :=
  fun b => count (L.read z b)

def shifted (L : Lists n n) (t : ℝ) (z : Bits n) : ℝ :=
  ∏ b, Refinement.prob (L.nodes b) t (L.read z b)

theorem joint_binomial (L : Lists n n) (t : ℝ) (q : ∀ b, Fin (L.len b+1)) :
    (∑ z : Bits n with profile L z = q, shifted L t z) =
      ∏ b, (((L.len b).choose (q b).val:ℕ):ℝ) / 2^(L.len b) := by sorry

theorem fair (L : Lists n n) (z : Bits n) : shifted L 0 z = ((2:ℝ)^n)⁻¹ := by sorry

theorem same_profiles (L : Lists n n) (F : Bits n → ℝ)
    (hF : ∀ z y, profile L z = profile L y → F z = F y) :
    (∑ z, P L z * F z) = ∑ z, ((2:ℝ)^n)⁻¹ * F z := by sorry

end FourierSchur.RefineSorted

end
end

-- Refine Match
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Exact amplitudes on the collision-free records -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys

variable {n d h : ℕ}

def sorted (l : Label n d) (K : Keys n h) : Data n d × Keys n h × Tab n :=
  (data l,K ∘ order (sites l) K,Prod.fst ∘ data l ∘ order (sites l) K)

theorem sorted_injective (l : Label n d) (h : ℕ) :
    Function.Injective (sorted l (h := h)) := by sorry

theorem unsort_keys (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : good l K) : unsort l T K ∘ order (sites l) (unsort l T K) = K := by sorry

theorem unsort_tab (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : good l K) : Prod.fst ∘ data l ∘ order (sites l) (unsort l T K) = tab T := by sorry

theorem sorted_unsort (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : good l K) : sorted l (unsort l T K) = (data l,K,tab T) := by sorry

theorem consecutive_order (l : Label n d) (K : Keys n h) (hk : good l K) :
    order (consecutive l) K = Equiv.refl _ := by sorry

theorem unsort_weight (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : good l K) :
    weight (sites l) (unsort l T K) = (Canonical.vectors l.1 l.2).coeff T ^ 2 *
      (StripLaw.denominator l.2 * Refinement.uniform K) := by sorry

theorem consecutive_weight (l : Label n d) (K : Keys n h) (hk : good l K) :
    weight (consecutive l) K = StripLaw.denominator l.2 * Refinement.uniform K := by sorry

theorem unsort_amplitude (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T)
    (K : Keys n h) (hk : good l K) :
    Real.sqrt (weight (sites l) (unsort l T K)) =
      (Canonical.vectors l.1 l.2).coeff T * Real.sqrt (weight (consecutive l) K) := by sorry

end FourierSchur.RefineMatch

end
end

-- Fisher Parallel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Parallel placement on a coded array

All wires are actual positions in Model.Circuit. The product formula
is for transition amplitudes, including their phases.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.BitCircuit
open FourierSchur.PhysicalRouting FourierSchur.Control
namespace FourierSchur.FisherParallel
open scoped Classical

structure Raw (n : ℕ) where
  val : Bits n

instance (n : ℕ) : Encoding (Raw n) where
  width := n
  code x := x.val
  inj := by rintro ⟨x⟩ ⟨y⟩ h; exact congrArg Raw.mk h

variable {I : Type} [Fintype I] {n a u b : ℕ}

abbrev total (I : Type) [Fintype I] (n a u : ℕ) := a+width (I → Raw n)+u

def line (a u : ℕ) (i : I) (j : Fin n) : Fin (total I n a u) :=
  left _ u (right a (width (I → Raw n)) (loc I n (i,j)))

def padded (a u : ℕ) (x : I → Raw n) : Bits (total I n a u) :=
  join (join (zeros a) (code x)) (zeros u)

theorem line_inj (a u : ℕ) (i : I) : Function.Injective (line (n := n) a u i) := by sorry

theorem read_line (a u : ℕ) (x : I → Raw n) (i : I) (j : Fin n) :
    padded a u x (line a u i j) = (x i).val j := by sorry

theorem padded_inj (a u : ℕ) : Function.Injective (padded (I := I) (n := n) a u) := by sorry

theorem overwrite_outside {N : ℕ} (e : Layout N n b) (x : Bits N) (z : Bits n) (k : Fin N)
    (h : ∀ j, e (.inl j) ≠ k) : overwrite e x z k = x k := by sorry

theorem overwrite_line (x : I → Raw n) (i : I) (z : Bits n)
    (e : Layout (total I n a u) n b) (he : ∀ j, e (.inl j) = line a u i j) :
    overwrite e (padded a u x) z = padded a u (Function.update x i ⟨z⟩) := by sorry

def factor (c : Circuit n) (s : Finset I) (x y : I → Raw n) (i : I) : ℂ :=
  if i ∈ s then run c (ket (x i).val) (y i).val else if x i = y i then 1 else 0

theorem empty (a u : ℕ) (c : Circuit n) (x y : I → Raw n) :
    ket (padded a u x) (padded a u y) = ∏ i, factor c ∅ x y i := by sorry

theorem parallel_partial (a u : ℕ) (c : Circuit n) (s : Finset I) :
    ∃ C : Circuit (total I n a u), C.length = s.card*c.length ∧
      ∀ x y : I → Raw n, run C (ket (padded a u x)) (padded a u y) =
        ∏ i, factor c s x y i := by sorry

theorem parallel (I : Type) [Fintype I] (a u : ℕ) (c : Circuit n) :
    ∃ C : Circuit (total I n a u), C.length = Fintype.card I*c.length ∧
      ∀ x y : I → Raw n, run C (ket (padded a u x)) (padded a u y) =
        ∏ i, run c (ket (x i).val) (y i).val := by sorry

end FourierSchur.FisherParallel

end
end

-- Label Conversion Packing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.5. Binary packing of the Schur-label registers

The input is exactly the bit string in `SchurCode.output`. We keep the
standard tableau block unchanged and address cells in row-major order.
Static repacking costs no fan-in-two gates.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit Tableaux

variable {n d m b : ℕ} {A : Type} [Encoding A]

structure Packed (n : ℕ) (A : Type) where
  data : Fin n → A

instance : Encoding (Packed n A) where
  width := n * width A
  code x := SchurCode.pack (fun i => code (x.data i))
  inj := by
    rintro ⟨x⟩ ⟨y⟩ h
    have h' := SchurCode.pack_injective h
    congr 1
    exact funext fun i => Encoding.inj (congrFun h' i)

@[simp]
theorem packed_width : width (Packed n A) = n * width A := by sorry

theorem pack_cost_zero (n : ℕ) (A : Type) [Encoding A] :
    HasCost (fun x : Fin n → A => Packed.mk x) 0 := by sorry

theorem unpack_cost_zero (n : ℕ) (A : Type) [Encoding A] :
    HasCost (fun x : Packed n A => x.data) 0 := by sorry

theorem code_pair {B : Type} [Encoding B] (a : A) (b : B) :
    code (a,b) = SchurCode.join (code a) (code b) := by sorry

theorem code_fin (i : Fin n) : code i = SchurCode.binary i := by sorry

theorem code_position (p : Fin n × Fin n) : code p = SchurCode.address p := by sorry

abbrev Tableau (n d : ℕ) := Σ s : Shape n, SSYT s d

abbrev Record (n d : ℕ) := (Fin n × Fin n) × Fin d

def raw (t : Tableau n d) (i : Fin n) : Record n d :=
  let c := SchurCode.rowMajor t.1 i
  (c.val,t.2.val c)

def cellInput (t : Tableau n d) : Packed n (Record n d) := ⟨raw t⟩

def tableau (l : SchurLabel n d) : Tableau n d := ⟨l.1,l.2.1⟩

def standard (l : SchurLabel n d) : Packed n (Fin n × Fin n) :=
  ⟨SchurCode.position l⟩

def fullInput (l : SchurLabel n d) := (cellInput (tableau l),standard l)

theorem raw_code (l : SchurLabel n d) (i : Fin n) :
    code (raw (tableau l) i) = SchurCode.record l i := by sorry

/-- Agreement with every bit of the original physical Schur output. -/
theorem full_input_bits (l : SchurLabel n d) :
    code (fullInput l) = SchurCode.output l := by sorry

/-- The cells preceding a fixed cell in its own row are in bijection
with the columns strictly smaller than its column. -/
theorem row_earlier (s : Shape n) (i : Fin n) :
    (Finset.univ.filter (fun j => j < i ∧
      row (SchurCode.rowMajor s j) = row (SchurCode.rowMajor s i))).card =
      (col (SchurCode.rowMajor s i)).val := by sorry

end FourierSchur.LabelConversion

end
end

-- Prefix Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Prefix calculations by sharing the register for each intermediate
value. This is a gate-count construction and makes no depth claim. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting
namespace FourierSchur.PrefixCircuit

variable {A B C X : Type} [Encoding A] [Encoding B] [Encoding C]
  {n s t w : ℕ} {a : X → A}

/-- A bounded loop with a retained trace. Its next step may depend both on
the input and on the previous value. -/
theorem scan (f : X → ℕ → B) (h₀ : From a (fun x => f x 0) s)
    (h : ∀ i, i < n → From (fun x => (a x,f x i)) (fun x => f x (i+1)) t) :
    From a (fun x => take (n+1) (f x)) (s+n*t) := by sorry

/-- Produce an output by wiring up its bits, without requiring an inverse
decoder on invalid code words. -/
theorem assemble (f : A → B) (h : From (fun a : A => a) (fun a => code (f a)) s) :
    HasCost f s := by sorry

theorem gate {f g : X → Bool} (op : Bool → Bool → Bool)
    (hf : From a f s) (hg : From a g t) :
    From a (fun x => op (f x) (g x)) (s+t+1) := by sorry

/-- A ripple-carry adder with four binary gates per carry and two per sum bit. -/
theorem ripple (w : ℕ) :
    HasCost (fun x : BitVec w × BitVec w => x.1 + x.2) (6*w+2) := by sorry

abbrev Entry (w : ℕ) := Bool × BitVec w

def segStep (z : Entry w × BitVec w) : BitVec w :=
  if z.1.1 then z.1.2 else z.2 + z.1.2

theorem segStep_cost (w : ℕ) : HasCost (fun z : Entry w × BitVec w => segStep z) (9*w+2) := by sorry

def accumulated (op : A × B → B) (init : B) (x : ℕ → A) : ℕ → B
  | 0 => init
  | i+1 => op (x i, accumulated op init x i)

theorem accumulate (n : ℕ) (op : A × B → B) (init : B) (h : HasCost op s) :
    From (take n) (fun x => take (n+1) (accumulated op init x)) (2+n*s) := by sorry

theorem reversibleScan (n : ℕ) (op : A × B → B) (init : B) (h : HasCost op s) :
    Reversible (take n)
      (fun x => (take n x,take (n+1) (accumulated op init x)))
      (192*(2+n*s)+2*n*width A+(n+1)*width B) := by sorry

def segmented (x : ℕ → Entry w) := accumulated segStep 0 x

theorem segmented_circuit (n w : ℕ) :
    Reversible (take n)
      (fun x : ℕ → Entry w => (take n x,take (n+1) (segmented x)))
      (192*(2+n*(9*w+2))+2*n*(1+w)+(n+1)*w) := by sorry

def update (z : (Bool × B) × B) := if z.1.1 then z.1.2 else z.2

def recent (init : B) (x : ℕ → Bool × B) := accumulated update init x

theorem update_cost (B : Type) [Encoding B] :
    HasCost (fun z : (Bool × B) × B => update z) (width B*3) := by sorry

theorem join_circuit (n : ℕ) (init : B) :
    Reversible (take n)
      (fun x : ℕ → Bool × B => (take n x,take (n+1) (recent init x)))
      (192*(2+n*(width B*3))+2*n*(1+width B)+(n+1)*width B) := by sorry

omit [Encoding B] in
theorem recent_value (init : B) (x : ℕ → Bool × B) {i j : ℕ} (hij : i ≤ j)
    (hi : (x i).1 = true) (h : ∀ k, i < k → k ≤ j → (x k).1 = false) :
    recent init x (j+1) = (x i).2 := by sorry

theorem segmented_sum (x : ℕ → Entry w) {i j : ℕ} (hij : i ≤ j)
    (hi : (x i).1 = true) (h : ∀ k, i < k → k ≤ j → (x k).1 = false) :
    segmented x (j+1) = ∑ k ∈ Finset.Icc i j, (x k).2 := by sorry

end FourierSchur.PrefixCircuit

end
end

-- Reach From Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A wire permutation on a chosen subset is realized by at most one
physical two-qubit SWAP per selected wire. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Reach
open Model NandCompiler

variable {n m : ℕ}

def flipTwo : Equiv.Perm (Bits 2) :=
  Equiv.arrowCongr (Equiv.swap 0 1) (Equiv.refl Bool)

theorem transpose_wire (i j : Fin n) :
    ∃ c : Circuit n, c.length ≤ 1 ∧ ∀ x : Bits n,
      run c (ket x) = ket (x ∘ Equiv.swap i j) := by sorry

theorem wire_subset (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (h : ∀ i, i ∉ S → p i = i) :
    ∃ c : Circuit n, c.length ≤ S.card ∧ ∀ x : Bits n,
      run c (ket x) = ket (x ∘ p) := by sorry

theorem wire_permutation (p : Equiv.Perm (Fin n)) :
    ∃ c : Circuit n, c.length ≤ n ∧ ∀ x : Bits n,
      run c (ket x) = ket (x ∘ p) := by sorry

end FourierSchur.Reach

end
end

-- Fisher
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Products of sparse Fisher–Yates factors

Addresses are global. In increasing order of the source i, swap i with
the chosen destination t i. A factor on k consecutive sources has at
most 2k supporting addresses, including repetitions.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.Fisher

variable {w : ℕ}

def widthFlag (x : Word w) : Model.Bits w := fun j => decide (2^j.val ≤ x.val)

def gap (i x : Word w) : Word w := ⟨i.val - x.val, by omega⟩

def addr (w i : ℕ) : Word w := Fin.ofNat _ i

theorem addr_val {i : ℕ} (hi : i < 2^w) : (addr w i).val = i := by sorry

theorem addr_id (x : Word w) : addr w x.val = x := by sorry

def Valid (t : Word w → Word w) : Prop := ∀ i, t i ≤ i

variable (t : Word w → Word w) (l d : ℕ)

def digit (t : Word w → Word w) (l d : ℕ) (i : Fin (2^d)) := t (addr w (l+i.val))

def block (t : Word w → Word w) (l : ℕ) : ℕ → Equiv.Perm (Word w)
  | 0 => 1
  | k+1 => Equiv.swap (addr w (l+k)) (t (addr w (l+k))) * block t l k

def images (t : Word w → Word w) (l d : ℕ) (i : Fin (2^d)) :=
  block t l (2^d) (addr w (l+i.val))

def keys (t : Word w → Word w) (l d : ℕ) : Fin (2^d+2^d) → Word w :=
  Fin.append (fun i : Fin (2^d) => addr w (l+i.val)) (digit t l d)

def table (t : Word w → Word w) (l d : ℕ) (i : Fin (2^d+2^d)) : Word w × Word w :=
  (keys t l d i, block t l (2^d) (keys t l d i))

def step (t : Word w → Word w) (l d : ℕ) (x : Word w) : Word w :=
  if l ≤ x.val ∧ x.val < l+2^d then block t l (2^d) x else x

theorem block_add (a b : ℕ) :
    block t l (a+b) = block t (l+a) b * block t l a := by sorry

theorem block_merge (x : Word w) :
    block t l (2^(d+1)) x =
      block t (l+2^d) (2^d) (block t l (2^d) x) := by sorry

theorem block_leaf (x : Word w) :
    block t l (2^0) x = Equiv.swap (addr w l) (t (addr w l)) x := by sorry

theorem images_leaf : images t l 0 = digit t l 0 := by sorry

theorem block_fixed (k : ℕ) (x : Word w)
    (h : ∀ i : ℕ, i < k → addr w (l+i) ≠ x ∧ t (addr w (l+i)) ≠ x) :
    block t l k x = x := by sorry

theorem table_miss (x : Word w) (h : ∀ i, (table t l d i).1 ≠ x) :
    block t l (2^d) x = x := by sorry

theorem block_above (ht : Valid t) (k : ℕ) (x : Word w) (hx : l+k ≤ x.val) :
    block t l k x = x := by sorry

theorem block_below (ht : Valid t) (k : ℕ) (x : Word w) (hx : x.val < l+k) :
    (block t l k x).val < l+k := by sorry

theorem step_miss (k : ℕ) (x : Word w) (h : ∀ i : Fin (2^d), addr w (l+i.val) ≠ x) :
    (step t l d)^[k] x = x := by sorry

theorem step_hit (hl : l+2^d ≤ 2^w) (i : Fin (2^d)) :
    step t l d (addr w (l+i.val)) = images t l d i := by sorry

theorem right_image (ht : Valid t) (hl : l+2^(d+1) ≤ 2^w) (i : Fin (2^d)) :
    images t (l+2^d) d i =
      images t l (d+1) ⟨2^d+i.val,by rw [pow_succ,mul_two]; omega⟩ := by sorry

end FourierSchur.Fisher

end
end

-- Query Key Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Dynamic half-open alphabet cell extraction by bisection -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace FourierSchur.QueryKey
open BitCircuit RoutingCircuit
variable {d w : ℕ}

abbrev Reg (w : ℕ) := BitVec w × BitVec w × BitVec w
def bits (d : ℕ) := Nat.clog 2 d + 2

def reg (w x lo hi : ℕ) : Reg w :=
  (BitVec.ofNat w x,BitVec.ofNat w lo,BitVec.ofNat w hi)

def step (w : ℕ) (s : Reg w) : Reg w :=
  let mid := (s.2.1 + s.2.2) >>> 1
  if s.1.ult mid then (s.1,s.2.1,mid) else (s.1,mid,s.2.2)

def run (w : ℕ) : ℕ → Reg w → Reg w
  | 0 => id
  | k+1 => fun s => run w k (step w s)

theorem capacity (d : ℕ) : d+d < 2^bits d := by sorry

theorem step_eq {x lo hi : ℕ} (hl : lo ≤ x) (hr : x < hi) (hd : hi ≤ d) :
    step (bits d) (reg (bits d) x lo hi) =
      if x < (lo+hi)/2 then reg (bits d) x lo ((lo+hi)/2)
      else reg (bits d) x ((lo+hi)/2) hi := by sorry

theorem run_eq (k : ℕ) {x lo hi : ℕ} (hl : lo ≤ x) (hr : x < hi) (hd : hi ≤ d) :
    run (bits d) k (reg (bits d) x lo hi) =
      reg (bits d) x (locate x k lo hi).1 (locate x k lo hi).2 := by sorry

theorem half_cost (w : ℕ) : HasCost (fun x : BitVec w => x >>> 1) (w*2) := by sorry

def stageFee (w : ℕ) : ℕ := 24*(w+1)^2 + 19*w + 5

theorem step_cost (w : ℕ) : HasCost (step w) (stageFee w) := by sorry

theorem run_cost (w k : ℕ) : HasCost (run w k) (k*stageFee w) := by sorry

def registers (k : ℕ) (j : Fin d) : Reg (bits d) :=
  reg (bits d) j.val (window k j).1 (window k j).2

def tableFee (d k : ℕ) : ℕ := bits d * 2 + 2 + k * stageFee (bits d)

theorem read_cost (d : ℕ) : HasCost (fun j : Fin d => BitVec.ofNat (bits d) j.val)
    (bits d * 2) := by sorry

theorem registers_cost (d k : ℕ) : HasCost (fun j : Fin d => registers k j) (tableFee d k) := by sorry

end FourierSchur.QueryKey

end

-- Stable Routing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Reversible stable sorting of variable-size arrays of key/payload
records. Original positions ensure stability. The comparison trace is the
only additional data besides the padded, tagged array. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Primitives FourierSchur.RoutingRecord FourierSchur.PhysicalRouting
open FourierSchur.BitCircuit (Encoding)
namespace FourierSchur.StableRouting

variable {A : Type} [LinearOrder A] {a b m : ℕ}

theorem rank_lt (x : ℕ → A) (i : Fin m) (v : A) (h : v < x i.val) :
    lowCount m x v < lowCount m x (x i.val) := by sorry

theorem has_position (x : ℕ → A) (i : Fin m) (hm : 1 < m) :
    ∃ j : Fin m, (sorter (Nat.clog 2 m)).run (pad m x) j.val = ↑(x i.val) := by sorry

theorem permutation (x : ℕ → A) (hm : 1 < m)
    (hx : Function.Injective (fun i : Fin m => x i.val)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m,
      (sorter (Nat.clog 2 m)).run (pad m x) i.val = ↑(x (σ i).val) := by sorry

abbrev count (m : ℕ) := width (Nat.clog 2 m)
abbrev network (m : ℕ) := sorter (Nat.clog 2 m)

def result (x : Data a b m) :=
  (RoutingNetwork.take (count m) ((network m).run (padded x)), (network m).trace (padded x))

/-- The permutation simultaneously transports keys and payloads. Ties are
resolved in original index order. -/
theorem stable (x : Data a b m) (hm : 1 < m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i : Fin m, (result x).1 ⟨i.val, i.isLt.trans_le (width_clog m)⟩ =
        ↑(tag x (σ i).val)) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j) := by sorry

def kept (x : Data 1 b m) := ∑ i : Fin m, if (x i).1 = 0 then 1 else 0

/-- A single-bit key, zero for live records, implements stable compaction.
The unselected records still occupy the suffix and can be uncomputed. -/
theorem compact (x : Data 1 b m) (hm : 1 < m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i : Fin m, (result x).1 ⟨i.val, i.isLt.trans_le (width_clog m)⟩ =
        ↑(tag x (σ i).val)) ∧
      (∀ i, i.val < kept x ↔ (x (σ i)).1 = 0) ∧
      (∀ i j, i ≤ j → (x (σ i)).1 = (x (σ j)).1 → σ i ≤ σ j) := by sorry

def budget (a b m : ℕ) := 102000*m*(a+b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^2

theorem gate_bound (n q m r c a b K R : ℕ) (hn : n ≤ 2*K) (hq : q ≤ 2*K)
    (hm : m ≤ K) (hr : r ≤ 2*R) (hc : c ≤ 41*R) (ha : a+b ≤ R) (hR : 1 ≤ R) :
    192 * (n*4 + q*(5*(c+r*3)) + q*(4*(r*3))) + m*(a+b) + (n*r+q) ≤
      102000*K*R := by sorry

/-- The gate and workspace bound is per direction. It includes tagging,
    padding, uncomputing the original input, and all intermediate cleanup. -/
theorem physical (a b m : ℕ) (hm : 1 < m) :
    Reversible (fun x : Data a b m => x) result (budget a b m) := by sorry

end FourierSchur.StableRouting

end
end
