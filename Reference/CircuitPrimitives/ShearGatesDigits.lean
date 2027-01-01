import Reference.Interactions.CommutatorIdentity
import Mathlib.Data.BitVec
import Reference.Uniformity.ReversibleEvaluation
import Reference.Foundations.Encodings
import Reference.Fourier.CosetCircuits
import Reference.HarmonicAnalysis.FockExpansion
import Reference.ExteriorPowers.MomentEstimates
import Reference.Arithmetic.ModularOperations
import Reference.Interactions.TwistSites
import Reference.Interactions.TwoGroupCoupling
import Reference.CircuitPrimitives.ElementarySeries
import Mathlib.Analysis.Real.Sqrt
import Reference.Synthesis.DenseLibrary
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

-- Shear Gates Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary grid indices and exact dyadic rounding

An extracted bit slice of a signed word gives the low bits of Euclidean
division. Adding half the denominator before extraction implements the
nearest-integer rule, including the sign convention at ties.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearGatesDigits

variable {q w j : ℕ}

def toMod (q : ℕ) : BitVec q ≃+* ZMod (2^q) :=
  BitVec.equivFin.trans (ZMod.finEquiv _)

theorem toMod_cast (q : ℕ) (z : ℤ) : toMod q (BitVec.ofInt q z) = (z : ZMod (2^q)) := by sorry

theorem mod_val (x : BitVec q) : (toMod q x).val = x.toNat := by sorry

theorem signed_word (hq : 1 ≤ q) (x : BitVec q) : Grid.signed (toMod q x) = x.toInt := by sorry

theorem slice_int (h : j + q ≤ w) (z : ℤ) :
    BitVec.extractLsb' j q (BitVec.ofInt w z) = BitVec.ofInt q (z / 2^j) := by sorry

theorem round_div (z : ℤ) (b : ℕ) :
    round ((z : ℝ) / 2^(b+1)) = (z + 2^b) / 2^(b+1) := by sorry

def select (q b : ℕ) (v : BitVec w) : BitVec q :=
  BitVec.extractLsb' (b+1) q (v + BitVec.ofInt w (2^b))

theorem select_int {b : ℕ} (h : b+1+q ≤ w) (z : ℤ) :
    select q b (BitVec.ofInt w z) = BitVec.ofInt q (round ((z : ℝ) / 2^(b+1))) := by sorry

def complexInteger (u v : ℤ) := (u:ℂ) + (v:ℂ) * Complex.I

theorem complexInteger_mul (x y z t : ℤ) :
    complexInteger x y * complexInteger z t =
      complexInteger (x*z-y*t) (x*t+y*z) := by sorry

theorem complexInteger_add (x y z t : ℤ) :
    complexInteger x y + complexInteger z t = complexInteger (x+z) (y+t) := by sorry

theorem center_code (hq : 1 ≤ q) (x y : BitVec q) :
    ShearDisplacement.position (toMod q x, toMod q y) =
      complexInteger (2*x.toInt+1) (2*y.toInt+1) * (Grid.spacing (2^q) : ℂ) / 2 := by sorry

theorem digit_scaling (h : ℝ) (hh : 0 < h) (z t : ℤ) (b : ℕ) :
    FiniteShears.digits h (complexInteger z t * (h:ℂ) / 2^(b+1)) =
      (round ((z:ℝ) / 2^(b+1)), round ((t:ℝ) / 2^(b+1))) := by sorry

end FourierSchur.ShearGatesDigits

end
end

-- Design Interval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Fixed subspaces of actual contiguous wire intervals -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model DesignWalk
variable {t n i j a b k : ℕ}

/-- Vectors invariant under a unitary on the wires of a layout. -/
def sector (t : ℕ) (e : Layout n k a) : Submodule ℂ (Vec t n) :=
  fixed (((rep t (2^n)).comp (asMatrix n).toMonoidHom).comp (DesignLocal.extendHom e))

theorem mem_sector (e : Layout n k a) (x : Vec t n) :
    x ∈ sector t e ↔ ∀ V : UnitaryOn k, rep t (2^n) (asMatrix n (extend e V)) x = x := by sorry

theorem sector_eq (e : Layout n k a) :
    sector t e = slices (block t e) (fixed (rep t (2^k))) := by sorry

/-- The invariant space for the sites in the half-open interval [i,j). -/
def U (t n i j : ℕ) : Submodule ℂ (Vec t n) :=
  if h : i ≤ j ∧ j ≤ n then sector t (layout i j n h.1 h.2) else ⊤

theorem U_eq (hi : i ≤ j) (hj : j ≤ n) :
    U t n i j = sector t (layout i j n hi hj) := by sorry

theorem U_layout (hi : i ≤ j) (hj : j ≤ n) (e : Layout n (j-i) a)
    (he : ∀ p, (e (.inl p)).val = i+p.val) : U t n i j = sector t e := by sorry

theorem mem_layout (hi : i ≤ j) (hj : j ≤ n) (e : Layout n (j-i) a)
    (he : ∀ p, (e (.inl p)).val = i+p.val) (x : Vec t n) :
    x ∈ U t n i j ↔ ∀ r, slice (block t e) r x ∈ fixed (rep t (2^(j-i))) := by sorry

theorem mem_U (hi : i ≤ j) (hj : j ≤ n) (x : Vec t n) :
    x ∈ U t n i j ↔
    ∀ r, slice (block t (layout i j n hi hj)) r x ∈ fixed (rep t (2^(j-i))) := by sorry

theorem whole (t n : ℕ) :
    U t n 0 n = fixed (rep t (2^n)) := by sorry

theorem antitone (t : ℕ) (hi : i ≤ a) (ha : a ≤ j) (hj : j ≤ b) (hb : b ≤ n) :
    U t n i b ≤ U t n a j := by sorry

end FourierSchur.DesignInterval

end
end

-- Design Interval Energy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Restricting the global walk energy to an interval -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model DesignWalk Finset

variable {I : Type*} {t n k a i : ℕ}
  (S : I → UnitaryOn 2)

/-- Every alphabet element may act at every adjacent pair. -/
def gates (n : ℕ) (p : Fin (n-1) × I) : Haar.Group (2^n) :=
  asMatrix n (DesignLocal.letter S n p)

def offset (i k n : ℕ) (hi : i+k ≤ n) :
    (Fin (k-1) × I) ↪ (Fin (n-1) × I) where
  toFun p := (⟨i+p.1.val,by omega⟩,p.2)
  inj' := by
    intro p q h
    exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg (fun r => r.1.val) h)))
      (congrArg (fun r : Fin (n-1) × I => r.2) h)

theorem slice_gate (e : Layout n k a) (he : ∀ p, (e (.inl p)).val = i+p.val)
    (hi : i+k ≤ n) (p : Fin (k-1) × I) (x : Vec t n) (r : Ix t a) :
    slice (block t e) r (rep t (2^n) (gates S n (offset i k n hi p)) x) =
      rep t (2^k) (gates S k p) (slice (block t e) r x) := by sorry

variable [Fintype I]

/-- The center y is arbitrary, including the mean of a larger walk. -/
def local_energy (t n : ℕ) (x y : Vec t n) : ℝ :=
  ∑ p, ‖rep t (2^n) (gates S n p) x - y‖^2

theorem energy_nonneg (x y : Vec t n) : 0 ≤ local_energy S t n x y := by sorry

theorem sum_energy (e : Layout n k a) (he : ∀ p, (e (.inl p)).val = i+p.val)
    (hi : i+k ≤ n) (x y : Vec t n) :
    (∑ r, local_energy S t k (slice (block t e) r x) (slice (block t e) r y)) ≤
    local_energy S t n x y := by sorry

end FourierSchur.DesignInterval

end
end

-- Design Triple States
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Joining and splitting permutation states in physical word coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignTriple
open Model DesignInterval DesignWalk
open DesignGram (e)
open scoped Classical

variable {t n k l m p : ℕ}

theorem split_e (f : Layout n k l) (π : Equiv.Perm (Fin t)) (w : Ix t n) :
    e (2^n) t π w =
      e (2^k) t π (block t f w).1 * e (2^l) t π (block t f w).2 := by sorry

theorem fixed_coeff (f : Layout n k l) (ht : t ≤ 2^n) {x : Vec t n}
    (hx : x ∈ fixed (rep t (2^n))) :
    ∃ c : Equiv.Perm (Fin t) → ℂ, ∀ A B,
      x ((block t f).symm (A,B)) = ∑ π, c π * (e (2^k) t π A * e (2^l) t π B) := by sorry

theorem triple_e (hp : k + l = p) (ha : p + m = n)
    (π : Equiv.Perm (Fin t)) (w : Ix t n) :
    e (2^n) t π w =
      e (2^k) t π (from_left t hp ha w).1 *
      e (2^l) t π (from_left t hp ha w).2.1 *
      e (2^m) t π (from_left t hp ha w).2.2 := by sorry

variable {N R : ℕ}

def coordinates (t : ℕ) (f : Layout N n R) (hp : k + l = p) (ha : p + m = n) :
    Ix t N ≃ (Ix t k × Ix t l × Ix t m) × Ix t R :=
  (block t f).trans (Equiv.prodCongr (from_left t hp ha) (Equiv.refl _))

theorem supported (f : Layout N n R) (hp : k + l = p) (ha : p + m = n)
    (π : Equiv.Perm (Fin t)) (r z : Ix t R) :
    slice (block t f) z (WithLp.toLp 2 (fun w =>
        if (coordinates t f hp ha w).2 = r then
          e (2^k) t π (coordinates t f hp ha w).1.1 *
          e (2^l) t π (coordinates t f hp ha w).1.2.1 *
          e (2^m) t π (coordinates t f hp ha w).1.2.2 else 0)) ∈
      fixed (rep t (2^n)) := by sorry

end FourierSchur.DesignTriple

end
end

-- Twist Edges
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.2. Three edge comparisons

The distance b from the singular edges is chosen to go to zero faster
than the outer cutoffs change. Consequently the longitudinal errors and
the small transverse error vanish simultaneously.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistEdges

open Set Filter Topology
open FourierSchur.ConnectionCommute FourierSchur.Infinity
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistCommute
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear
open FourierSchur.TwistRectangle FourierSchur.TwistTransverse FourierSchur.TwistScale

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A} {F : A}
  {U : ℝ → ℝ → A}

theorem a_pos {t : ℝ} (ht : 4 ≤ t) : 0 < a t := by sorry

theorem small (hf : Phi X.value Y.value F)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (a t-b t)) (across X Y (a t)) (U t)) :
    Near (fun t => cut X Y (U t) (a t) (b t))
      (fun t => trim X.value Y.value F (a t)) := by sorry

theorem longitudinal (hr : Balanced X Y Z) (hf : (combine Y Z).limit F)
    (hu : ∀ᶠ t in atTop, Flow (Icc (a t) (r t)) (along Y Z (b t)) (U t)) :
    Near (fun t => side X (U t) (a t) (r t) (b t))
      (fun t => frame (Y.b+Z.b) (r t) * F * star (frame (Y.value+Z.value) (a t))) := by sorry

theorem short (hf : X.limit F)
    (hu : ∀ᶠ t in atTop, Flow (Icc (b t) (r t-b t)) (across X Y (r t)) (U t)) :
    Near (fun t => seg (U t) (b t) t)
      (fun t => frame X.b t * F * star (frame X.value (b t))) := by sorry

end FourierSchur.TwistEdges

end
end

-- Holomorphic Radial Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.4, logarithmic changes of variable for the regular evolution -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.HolomorphicRadialBase
open Set Connection ModeDecomposition HolomorphicGauge HolomorphicBoundary HolomorphicLimit

variable {A : Type*} [CStarAlgebra A] {K : ℝ} {H J N : A}

theorem Zone (H : A) : Z H 1 = Complex.I • H := by sorry

theorem Zlinear (H : A) (z : ℂ) : Z H z = z • Z H 1 := by sorry

theorem Zres (H : A) (h : ℝ) : residue h H = - Z H h := by sorry

theorem Zskew (hH : IsSelfAdjoint H) (h : ℝ) : star (Z H h) = -Z H h := by sorry

theorem radial [Nontrivial A] (hK : 2 ≤ K) (G : ℝ → ℂ → A)
    (hC : ContinuousOn (fun s => G s 1) (Ici 0))
    (hb : ∀ s ≥ 0, ‖G s 1‖ ≤ 3*K)
    (hl : ∀ s z, G s z = z • G s 1)
    (hg : ∀ s > 0, ∀ h : ℝ, star (G s h) = -G s h) :
    ∃ U : ℝ → ℂ → A, Radial K G U ∧
      ∀ (h : ℝ) (V : ℝ → A), V 0 = 1 →
        (∀ s ≥ 0, HasDerivAt V (G s h * V s) s) → ∀ s > 0, U s h = V s := by sorry

def time (s : ℝ) : ℝ := Real.exp (-s) / 2

def ratio (s : ℝ) : ℝ := Real.exp (-s) / (1 - (1/2:ℝ)*Real.exp (-s))

def left (H J : A) (s : ℝ) (z : ℂ) : A :=
  -Z (-H) z + ratio s • ((-1/2:ℝ) • Z J z)

theorem time_mem {s : ℝ} (hs : 0 ≤ s) : time s ∈ Ioo (0:ℝ) 1 := by sorry

theorem ratio_pos {s : ℝ} (hs : 0 ≤ s) : 0 < 1 - (1/2:ℝ)*Real.exp (-s) := by sorry

theorem ratio_continuous : ContinuousOn ratio (Ici 0) := by sorry

theorem ratio_bound {s : ℝ} (hs : 0 ≤ s) : ‖ratio s‖ ≤ 2 := by sorry

theorem left_form (H J : A) (s : ℝ) (z : ℂ) :
    left H J s z = Z H z + (ratio s * (-1/2:ℝ)) • Z J z := by sorry

theorem left_continuous (H J : A) : ContinuousOn (fun s => left H J s 1) (Ici 0) := by sorry

theorem left_bound (hH : ‖H‖ ≤ K) (hJ : ‖J‖ ≤ K)
    (s : ℝ) (hs : 0 ≤ s) : ‖left H J s 1‖ ≤ 3*K := by sorry

theorem left_linear (H J : A) (s : ℝ) (z : ℂ) : left H J s z = z • left H J s 1 := by sorry

theorem left_skew (hH : IsSelfAdjoint H) (hJ : IsSelfAdjoint J) (s h : ℝ) :
    star (left H J s h) = -left H J s h := by sorry

theorem time_deriv (s : ℝ) : HasDerivAt time (-time s) s := by sorry

theorem left_pull (H J : A) (s h : ℝ) (hs : 0 ≤ s) :
    (-time s) • (Connection.phi (residue h H) (residue h J) (time s)) =
      left H J s h := by sorry

/-! Both logarithmic charts for the half-line connection. -/
def turn (H N : A) (x : ℝ) (z : ℂ) : A :=
  rotation N x * Z H z * rotation N (-x)

def inside (H N : A) (s : ℝ) (z : ℂ) : A := turn H N (Real.exp (-s)) z

def outside (H N : A) (s : ℝ) (z : ℂ) : A := -turn H N (Real.exp s) z

def gauged (H N : A) (s : ℝ) (z : ℂ) : A :=
  -Z (-H) z + (Real.exp (-s) / (1 - (0:ℝ)*Real.exp (-s))) • (Complex.I • N)

theorem turn_cont (H N : A) : Continuous (fun x => turn H N x 1) := by sorry

theorem turn_bound (hN : IsSelfAdjoint N) (hnH : ‖H‖ ≤ K) (x : ℝ) :
    ‖turn H N x 1‖ ≤ 3*K := by sorry

theorem turn_linear (H N : A) (x : ℝ) (z : ℂ) :
    turn H N x z = z • turn H N x 1 := by sorry

theorem turn_real (hH : IsSelfAdjoint H) (hN : IsSelfAdjoint N) (x h : ℝ) :
    star (turn H N x h) = -turn H N x h := by sorry

theorem inside_exists [Nontrivial A] (hK : 2 ≤ K) (hH : IsSelfAdjoint H)
    (hN : IsSelfAdjoint N) (hnH : ‖H‖ ≤ K) :
    ∃ U : ℝ → ℂ → A, Radial K (inside H N) U ∧
      ∀ (h : ℝ) (V : ℝ → A), V 0 = 1 →
        (∀ s ≥ 0, HasDerivAt V (inside H N s h * V s) s) → ∀ s > 0, U s h = V s := by sorry

theorem outside_exists [Nontrivial A] (hK : 2 ≤ K) (hH : IsSelfAdjoint H)
    (hN : IsSelfAdjoint N) (hnH : ‖H‖ ≤ K) :
    ∃ U : ℝ → ℂ → A, Radial K (outside H N) U ∧
      ∀ (h : ℝ) (V : ℝ → A), V 0 = 1 →
        (∀ s ≥ 0, HasDerivAt V (outside H N s h * V s) s) → ∀ s > 0, U s h = V s := by sorry

theorem derivative_neg_exp (s : ℝ) :
    HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by sorry

theorem pull_inside {h : ℝ} {V : ℝ → A}
    (hd : ∀ t > (0:ℝ), HasDerivAt V
      (t⁻¹ • (rotation N t * residue h H * rotation N (-t) * V t)) t)
    (s : ℝ) : HasDerivAt (fun r => V (Real.exp (-r)))
      (inside H N s h * V (Real.exp (-s))) s := by sorry

theorem pull_outside {h : ℝ} {V : ℝ → A}
    (hd : ∀ t > (0:ℝ), HasDerivAt V
      (t⁻¹ • (rotation N t * residue h H * rotation N (-t) * V t)) t)
    (s : ℝ) : HasDerivAt (fun r => V (Real.exp r))
      (outside H N s h * V (Real.exp s)) s := by sorry

def frame (N : A) (s : ℝ) : A := rotation N (-Real.exp (-s))

theorem frame_deriv (N : A) (s : ℝ) :
    HasDerivAt (frame N) (Real.exp (-s) • ((Complex.I • N) * frame N s)) s := by sorry

theorem frame_cancel (hN : IsSelfAdjoint N) (H : A) (s : ℝ) (z : ℂ) :
    frame N s * inside H N s z = Z H z * frame N s := by sorry

theorem frame_ode (hN : IsSelfAdjoint N) (H : A) {V : ℝ → A} (s : ℝ) (z : ℂ)
    (hV : HasDerivAt V (inside H N s z * V s) s) :
    HasDerivAt (fun t => frame N t * V t)
      (gauged H N s z * (frame N s * V s)) s := by sorry

theorem frame_radial {V : ℝ → ℂ → A} (hN : IsSelfAdjoint N)
    (hV : Radial K (inside H N) V) :
    Radial K (gauged H N) (fun s z => frame N s * V s z) := by sorry

end FourierSchur.HolomorphicRadialBase

end
end

-- Holomorphic Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.4. Bounding a step in the expansion at infinity -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicBudget

open FourierSchur.HolomorphicSeries FourierSchur.HolomorphicGauge
open FourierSchur.HolomorphicResolvent FourierSchur.Transport

def cap (K : ℝ) (p : ℕ) (a : ℝ) := Real.exp (a*K) * majorant K p

variable {K a b t : ℝ} {p : ℕ}

theorem base (h : t ≤ majorant K p) : t ≤ cap K p 0 := by sorry

theorem step {u : ℝ} (h : u ≤ Real.exp (a*K) * t) (ht : t ≤ cap K p b) :
    u ≤ cap K p (a+b) := by sorry

theorem mono (hK : 2 ≤ K) (hab : a ≤ b) : cap K p a ≤ cap K p b := by sorry

theorem finish (hK : 2 ≤ K) (ha : a ≤ 50) : cap K p a ≤ majorant K (p+1) := by sorry

theorem two (hK : 2 ≤ K) : 2 ≤ Real.exp K := by sorry

theorem twenty_one (hK : 2 ≤ K) : 21*K ≤ Real.exp (6*K) := by sorry

theorem combine (hK : 2 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cap K p a + cap K p b ≤ cap K p (1+(a+b)) := by sorry

variable {A : Type*} [CStarAlgebra A] {B H X Y : A}

theorem cap_add (hK : 2 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ‖X‖ ≤ cap K p a) (hy : ‖Y‖ ≤ cap K p b) :
    ‖X+Y‖ ≤ cap K p (1+(a+b)) := by sorry

theorem cap_sub (hK : 2 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ‖X‖ ≤ cap K p a) (hy : ‖Y‖ ≤ cap K p b) :
    ‖X-Y‖ ≤ cap K p (1+(a+b)) := by sorry

def source (B H : A) (j : ℝ) (z : ℂ) (X : A) := j • X - Z B z * X + X * Z H z

theorem source_bound (hK : 2 ≤ K) (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K)
    {z : ℂ} (hz : z ∈ Ω K) (hp : p+1 ≤ order K) (X : A) :
    ‖source B H (p+1:ℕ) z X‖ ≤ Real.exp (6*K)*‖X‖ := by sorry

theorem cap_solve [FiniteDimensional ℂ A] (hK : 2 ≤ K) (hB : IsSelfAdjoint B) (hb : ‖B‖ ≤ K)
    {z : ℂ} (hz : z ∈ Ω K) (hx : ‖X‖ ≤ cap K p a) :
    ‖solve B (p+1:ℕ) z X‖ ≤ cap K p (1+a) := by sorry

end FourierSchur.HolomorphicBudget

end
end

-- Holomorphic Finite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4. The finite regular singular endpoint

A finite recursion in q = exp(−s) suffices even for the finite pole.
The left frame is corrected by the coefficients of the inverse Frobenius
series.  The exact defect at each step remains a single rational term.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicFinite

open Set Filter Topology
open FourierSchur.Transport (Ω)
open FourierSchur.HolomorphicGauge FourierSchur.HolomorphicLimit
open FourierSchur.HolomorphicSeries FourierSchur.HolomorphicResolvent

def factor (r s : ℝ) : ℝ := Real.exp (-s) / (1-r*Real.exp (-s))

variable {K r s : ℝ} {A : Type*} [CStarAlgebra A] {B : A} {Y : ℂ → A}

theorem denom (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 0 < s) :
    1/2 ≤ 1 - r*Real.exp (-s) := by sorry

theorem factor_bound (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 0 < s) :
    |factor r s| ≤ 2 := by sorry

theorem factor_identity (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 0 < s) (p : ℕ) :
    weight p s * factor r s = weight (p+1) s + weight (p+1) s * factor r s * r := by sorry

theorem pencil_neg (B : A) (j : ℝ) (z : ℂ) (X : A) :
    pencil (-B) j z X = j • X - Z B z * X + X * Z B z := by sorry

theorem cancellation (a b c j r : ℝ) (S T R X Y : A) (hc : a = b+b*c*r)
    (he : j • T - X*T + T*X = S) :
    (a • S - X*R - R*(-X+c • Y)) + (b * -j) • T =
    (b*c) • (r • S + T*Y) - X*(R+b • T) - (R+b • T)*(-X+c • Y) := by sorry

def field (B : A) (r : ℝ) (Y : ℂ → A) (s : ℝ) (z : ℂ) : A :=
  -Z B z + factor r s • Y z

structure Partial (K : ℝ) (B : A) (r : ℝ) (Y : ℂ → A) (p : ℕ)
    (S : ℂ → A) (R : ℝ → ℂ → A) : Prop where
  sd : DifferentiableOn ℂ S (Ω K)
  sb : ∀ z ∈ Ω K, ‖S z‖ ≤ majorant K p
  diff : ∀ s > 0, DifferentiableOn ℂ (R s) (Ω K)
  start : ∀ z ∈ Ω K, ‖R 1 z‖ ≤ majorant K p
  residual : ∀ s > 0, ∀ z ∈ Ω K,
    HasDerivAt (fun t => R t z) ((weight p s * factor r s) • S z -
      Z B z * R s z - R s z * field B r Y s z) s
  vanish : ∀ z ∈ Ω K, Tendsto (fun s => R s z) atTop (𝓝 1)

theorem init [Nontrivial A] (hK : 2 ≤ K) (B : A) (r : ℝ) (hd : DifferentiableOn ℂ Y (Ω K))
    (hb : ∀ z ∈ Ω K, ‖Y z‖ ≤ 2*K) :
    Partial K B r Y 0 Y (fun _ _ => 1) := by sorry

theorem source_bound {p : ℕ} (hK : 2 ≤ K) (hr : r ∈ Icc (0:ℝ) (1/2)) {S T Y : A}
    (hs : ‖S‖ ≤ majorant K p) (ht : ‖T‖ ≤ 2*majorant K p) (hy : ‖Y‖ ≤ 2*K) :
    ‖r • S + T*Y‖ ≤ majorant K (p+1) := by sorry

theorem start_bound {p : ℕ} (hK : 2 ≤ K) {R T : A}
    (hs : ‖R‖ ≤ majorant K p) (ht : ‖T‖ ≤ 2*majorant K p) :
    ‖R + weight (p+1) 1 • T‖ ≤ majorant K (p+1) := by sorry

variable [Nontrivial A] [FiniteDimensional ℂ A]

theorem construct (hK : 2 ≤ K) (hr : r ∈ Icc (0:ℝ) (1/2))
    (hB : IsSelfAdjoint B) (hn : ‖B‖ ≤ K) (hd : DifferentiableOn ℂ Y (Ω K))
    (hb : ∀ z ∈ Ω K, ‖Y z‖ ≤ 2*K) (p : ℕ) :
    ∃ S R, Partial K B r Y p S R := by sorry

theorem expansion (hK : 2 ≤ K) (hr : r ∈ Icc (0:ℝ) (1/2))
    (hB : IsSelfAdjoint B) (hn : ‖B‖ ≤ K) (hd : DifferentiableOn ℂ Y (Ω K))
    (hb : ∀ z ∈ Ω K, ‖Y z‖ ≤ 2*K) :
    ∃ R, Expansion K (budget K) B (field B r Y) R := by sorry

end FourierSchur.HolomorphicFinite

end
end

-- C Two Det Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.2. Bounds sufficient for signed recovery after a modular circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.CTwoDet
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {w r k : ℕ}

def block (r w : ℕ) := w+2*r+5

def limit (r w k : ℕ) : ℤ := 2^(k*block r w)

def prodLimit (r w k : ℕ) : ℤ := r * (limit r w k * 2^w)

theorem limit_pos (r w k : ℕ) : 0 < limit r w k := by sorry

theorem limit_step (r w k : ℕ) :
    2 * (r:ℤ) * prodLimit r w k ≤ limit r w (k+1) := by sorry

theorem limit_exact (h : k ≤ r+1) : limit r w k < (2:ℤ)^(digits r w - 1) := by sorry

theorem limit_scaled (r w k : ℕ) :
    (r:ℤ)*limit r w k ≤ limit r w (k+1) := by sorry

omit [DecidableEq ι] in
theorem trace_size {X : Matrix ι ι ℤ} {D : ℤ} (h : ∀ i j, |X i j| ≤ D) :
    |X.trace| ≤ (Fintype.card ι:ℤ) * D := by sorry

omit [DecidableEq ι] in
theorem prod_size (M : Words ι w) {X : Matrix ι ι ℤ}
    (h : ∀ i j, |X i j| ≤ limit (Fintype.card ι) w k) (i j : ι) :
    |(X * decode M) i j| ≤ prodLimit (Fintype.card ι) w k := by sorry

theorem recur_size (M : Words ι w) (hk : k ≤ Fintype.card ι) (i j : ι) :
    |recur (decode M) k i j| ≤ limit (Fintype.card ι) w k := by sorry

theorem numerator_size (M : Words ι w) (i j : ι) :
    |numerator (decode M) i j| < (2:ℤ)^(digits (Fintype.card ι) w-1) := by sorry

theorem denominator_size (M : Words ι w) :
    |denominator (decode M)| < (2:ℤ)^(digits (Fintype.card ι) w-1) := by sorry

theorem recover (M : Words ι w) :
    decode (compute M).1 = numerator (decode M) ∧
    (compute M).2.toInt = denominator (decode M) := by sorry

end FourierSchur.CTwoDet

end
end

-- Elementary Arithmetic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Exact dyadic arithmetic and shortening an output register -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ElementaryArithmetic
open FourierSchur.BitCircuit FourierSchur.ElementaryBits FourierSchur.ElementaryFixed
open FourierSchur.Model FourierSchur.FanInTwo FourierSchur.NandCompiler

variable {w : ℕ}

def decode (d : ℕ) (x : BitVec w) : ℝ := (x.toInt:ℝ)/2^d

def plus (z : BitVec w × BitVec w) : BitVec (w+3) :=
  z.1.signExtend (w+3) + z.2.signExtend (w+3)

def minus (z : BitVec w × BitVec w) : BitVec (w+3) :=
  z.1.signExtend (w+3) - z.2.signExtend (w+3)

def times (z : BitVec w × BitVec w) : BitVec (2*w+2) :=
  z.1.signExtend (2*w+2) * z.2.signExtend (2*w+2)

theorem plus_cost (hw : 1 ≤ w) :
    HasCost (plus (w:=w)) (8*(w+4)^2) := by sorry

theorem minus_cost (hw : 1 ≤ w) :
    HasCost (minus (w:=w)) (2+16*(w+4)^3+8*(w+4)^2) := by sorry

theorem times_cost (hw : 1 ≤ w) :
    HasCost (times (w:=w)) (16*(2*w+3)^3) := by sorry

theorem plus_exact (d : ℕ) (x y : BitVec w) :
    decode d (plus (x,y)) = decode d x + decode d y := by sorry

theorem minus_exact (d : ℕ) (x y : BitVec w) :
    decode d (minus (x,y)) = decode d x - decode d y := by sorry

theorem times_exact (d e : ℕ) (x y : BitVec w) :
    decode (d+e) (times (x,y)) = decode d x * decode e y := by sorry

def shorten (b r : ℕ) (x : W b) : W r :=
  BitVec.ofInt _ ⌊(x.toInt:ℝ)/2^(b-r)⌋

theorem shorten_cost (b r : ℕ) : HasCost (shorten b r) 0 := by sorry

theorem shorten_error {b p q : ℕ} (h : p+q+1 ≤ b) {x : W b} {y : ℝ}
    (hy : |y| ≤ 2^q) (he : |val x - y| ≤ ((2:ℝ)^(p+1))⁻¹) :
    |val (shorten b (p+q+1) x)-y| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.ElementaryArithmetic

end
end

-- Elementary Functions
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Boolean circuits for exp, sin, cos, atan and positive logarithm

Input words are signed with d fractional bits. The domain radius R is a
parameter in the polynomial cost. The error is 2^(-p) in absolute value.
The output on inputs outside the designated domain is the zero word. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryFunctions
open Polynomial FourierSchur.BitCircuit FourierSchur.ElementaryBits
open FourierSchur.ElementaryFixed (W val)
open FourierSchur.ElementaryPolynomial FourierSchur.ElementarySeries

variable {w : ℕ}

def input (d : ℕ) (x : BitVec w) : ℝ := (x.toInt:ℝ)/2^d

def rescale (d : ℕ) (P : ℝ[X]) : ℝ[X] := P.comp (C ((2:ℝ)^d)⁻¹ * X)

theorem rescale_degree (d : ℕ) (P : ℝ[X]) :
    (rescale d P).natDegree ≤ P.natDegree := by sorry

theorem rescale_value (d : ℕ) (P : ℝ[X]) (x : BitVec w) :
    (rescale d P).eval (x.toInt:ℝ) = P.eval (input d x) := by sorry

def compareWidth (w d R : ℕ) := w+d+R+4

def maskCost (w d R : ℕ) := 2*(2+(4*compareWidth w d R+7))+1

theorem mask_cost (w d R : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => decide (|input d x| ≤ R)) (maskCost w d R) := by sorry

def boundedCost (w d p R n q : ℕ) :=
  maskCost w d R + (gates w n p q+2) + (2*precision w n p q+4)*3

def Bounded (w d p R n q : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : BitVec w → W (precision w n p q),
    HasCost c (boundedCost w d p R n q) ∧
    (∀ x, |input d x| ≤ R → |val (c x)-f (input d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
    (∀ x, ¬ |input d x| ≤ R → c x = 0)

theorem bounded_of_poly (w d p R n q : ℕ) (hw : 1 ≤ w)
    (f : ℝ → ℝ) (P : ℝ[X]) (hP : P.natDegree < n)
    (hb : ∀ x : ℝ, |x| ≤ R → |f x| ≤ 2^q)
    (he : ∀ x : ℝ, |x| ≤ R → |P.eval x - f x| ≤ ((2:ℝ)^(p+1))⁻¹) :
    Bounded w d p R n q f := by sorry

theorem exponential (w d p R : ℕ) (hw : 1 ≤ w) :
    Bounded w d p R (expTerms p R) (2*R) Real.exp := by sorry

theorem sine (w d p R : ℕ) (hw : 1 ≤ w) :
    Bounded w d p R (expTerms p R) 0 Real.sin := by sorry

theorem cosine (w d p R : ℕ) (hw : 1 ≤ w) :
    Bounded w d p R (expTerms p R) 0 Real.cos := by sorry

theorem arctangent (w d p R : ℕ) (hw : 1 ≤ w) :
    Bounded w d p R (arcLength p R * 2+2) 1 Real.arctan := by sorry

def logTable (w d p : ℕ) : ℕ → BitVec w → W (precision w (p+2) p (w+d))
  | 0, _ => 0
  | k+1, x => if x.toInt < 2^k then logTable w d p k x else
      evaluate w (p+2) p (w+d) (rescale d (logPoly (p+1) (2^(k+1)/2^d))) x

def logNode (w d p : ℕ) :=
  2+(4*(w+2)+7) + gates w (p+2) p (w+d) + (2*precision w (p+2) p (w+d)+4)*3

theorem threshold_cost {k w : ℕ} (hk : k < w) :
    HasCost (fun x : BitVec w => decide (x.toInt < 2^k)) (2+(4*(w+2)+7)) := by sorry

theorem log_cost (w d p k : ℕ) (hw : 1 ≤ w) (hk : k ≤ w) :
    HasCost (logTable w d p k) (2+k*logNode w d p) := by sorry

theorem log_zero {k : ℕ} (d p : ℕ) (x : BitVec w) (hx : x.toInt ≤ 0) :
    logTable w d p k x = 0 := by sorry

theorem log_magnitude (d : ℕ) (x : BitVec w) (hx : 0 < x.toInt) :
    |Real.log (input d x)| ≤ 2^(w+d) := by sorry

theorem log_accuracy (d p k : ℕ) (x : BitVec w)
    (hx : 0 < x.toInt) (hu : x.toInt < 2^k) :
    |val (logTable w d p k x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem logarithm (w d p : ℕ) (hw : 1 ≤ w) :
    ∃ c : BitVec w → W (precision w (p+2) p (w+d)),
      HasCost c (2+w*logNode w d p) ∧
      (∀ x, 0 < input d x → |val (c x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
      (∀ x, input d x ≤ 0 → c x = 0) := by sorry

end FourierSchur.ElementaryFunctions

end
end

-- Elementary Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Reciprocals, division and square root by integer comparisons -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryRatio
open FourierSchur.BitCircuit FourierSchur.ElementaryBits FourierSchur.ElementarySearch

variable {w n : ℕ}

abbrev Pair (w : ℕ) := BitVec w × BitVec w

def wide (w n : ℕ) := w+2*n+3

def candidate (w n : ℕ) (z : Pair w × BitVec n) : Bool :=
  decide ((z.2.toNat:ℤ)^2 * z.1.2.toInt ≤ z.1.1.toInt)

def root (n : ℕ) (z : Pair w) := search (candidate w n) z

def cmpCost (w n : ℕ) : ℕ :=
  let v := wide w n
  v*2 + 2*(16*(v+1)^3) + (4*v+7) + 3

theorem candidate_cost (w n : ℕ) (hw : 1 ≤ w) :
    HasCost (candidate w n) (cmpCost w n) := by sorry

theorem root_cost (w n : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : Pair w => root n z) (charge n (cmpCost w n)) := by sorry

theorem root_exact (z : Pair w) (hy : 0 < z.2.toInt) {r : ℝ}
    (hr : 0 ≤ r) (hu : r < 2^n) (he : r^2 * z.2.toInt = z.1.toInt) :
    (root n z).toNat = ⌊r⌋₊ := by sorry

theorem fixed_error {p : ℕ} {y : BitVec n} {r : ℝ}
    (hr : 0 ≤ r) (he : y.toNat = ⌊r*2^p⌋₊) :
    |(y.toNat:ℝ)/2^p - r| ≤ ((2:ℝ)^p)⁻¹ := by sorry

def radWidth (w d p : ℕ) := w+d+2*p+3

def radInputs (d p : ℕ) (x : BitVec w) : Pair (radWidth w d p) :=
  (BitVec.ofInt _ (x.toInt * 2^(2*p)), BitVec.ofInt _ (2^d))

def sqrtWord (d p : ℕ) (x : BitVec w) := root (w+p+1) (radInputs d p x)

def sqrtCharge (w d p : ℕ) :=
  let v := radWidth w d p
  2 + 16*(v+1)^3 + 2 + charge (w+p+1) (cmpCost v (w+p+1))

theorem sqrt_cost (w d p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => sqrtWord d p x) (sqrtCharge w d p) := by sorry

theorem sqrt_accuracy (d p : ℕ) (x : BitVec w) (hx : 0 ≤ x.toInt) :
    |((sqrtWord d p x).toNat:ℝ)/2^p - Real.sqrt ((x.toInt:ℝ)/2^d)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

def divWidth (w p : ℕ) := 2*w+2*p+4

def divInputs (p : ℕ) (z : Pair w) : Pair (divWidth w p) :=
  (BitVec.ofInt _ (z.1.toInt^2 * 2^(2*p)), BitVec.ofInt _ (z.2.toInt^2))

def division (p : ℕ) (z : Pair w) : Bool × BitVec (w+p+1) :=
  (decide (z.1.toInt * z.2.toInt < 0), root (w+p+1) (divInputs p z))

def signedVal (p : ℕ) (z : Bool × BitVec n) : ℝ :=
  if z.1 then -(z.2.toNat:ℝ)/2^p else (z.2.toNat:ℝ)/2^p

def divCharge (w p : ℕ) :=
  let v := divWidth w p
  4*(16*(v+1)^3) + 2+2 + (4*v+7) + charge (w+p+1) (cmpCost v (w+p+1))

theorem sign_compare (w : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : Pair w => decide (z.1.toInt*z.2.toInt < 0))
      (16*(2*w+3)^3 + 2 + (4*(2*w+2)+7)) := by sorry

theorem div_cost (w p : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : Pair w => division p z) (divCharge w p) := by sorry

theorem quotient_magnitude (p : ℕ) (z : Pair w) (hy : z.2.toInt ≠ 0) :
    |((division p z).2.toNat:ℝ)/2^p - abs ((z.1.toInt:ℝ)/z.2.toInt)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem div_accuracy (d p : ℕ) (z : Pair w) (hy : z.2.toInt ≠ 0) :
    |signedVal p (division p z) -
      ((z.1.toInt:ℝ)/2^d) / ((z.2.toInt:ℝ)/2^d)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem sqrt_invalid (d p : ℕ) (x : BitVec w) (hx : x.toInt < 0) :
    (sqrtWord d p x).toNat = 0 := by sorry

theorem div_invalid (p : ℕ) (z : Pair w) (hy : z.2.toInt = 0) :
    division p z = (false, BitVec.ofNat (w+p+1) (2^(w+p+1)-1)) := by sorry

end FourierSchur.ElementaryRatio

end
end

-- Query Precision Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coherent pulse precision with retained control and clean ancillas

The label may include the quantized time, the other data of the call,
and an arbitrary finite reference. The physical control is an additional
wire shared by the entire compiled circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.QueryPrecision
open Model Control Finset
variable {ι : Type} [Fintype ι] {V : ι → Type}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
  {n a : ℕ}

def parallel (H : ∀ i, V i →L[ℂ] V i) (hH : ∀ i, IsSelfAdjoint (H i))
    (D x : ι → ℝ) : PiLp 2 V ≃ₗᵢ[ℂ] PiLp 2 V :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    Unitary.linearIsometryEquiv ⟨evolution (H i) (D i) (x i),evolution_unitary (hH i) _ _⟩

theorem parallel_apply (H : ∀ i, V i →L[ℂ] V i) (hH : ∀ i, IsSelfAdjoint (H i))
    (D x : ι → ℝ) (ψ : PiLp 2 V) (i : ι) :
    parallel H hH D x ψ i = evolution (H i) (D i) (x i) (ψ i) := by sorry

theorem parallel_error (H : ∀ i, V i →L[ℂ] V i) (hH : ∀ i, IsSelfAdjoint (H i))
    (D x y : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (he : ∀ i, ‖evolution (H i) (D i) (y i) - evolution (H i) (D i) (x i)‖ ≤ η)
    (ψ : PiLp 2 V) :
    ‖parallel H hH D y ψ - parallel H hH D x ψ‖ ≤ η * ‖ψ‖ := by sorry

theorem compiled (H : ∀ i, V i →L[ℂ] V i) (hH : ∀ i, IsSelfAdjoint (H i))
    (D x : ι → ℝ) (hD : ∀ i, 1 ≤ D i) (hx : ∀ i, |x i| ≤ 1)
    (B C : ℝ) (L : ℕ) (hN : ∀ i, ‖H i‖ ≤ Real.exp (C*L))
    (c : Circuit (n+a)) (E : PiLp 2 V →ₗᵢ[ℂ] Space n) (P : PiLp 2 V → Prop)
    {δ : ℝ} (hc : ∀ ψ, P ψ → ‖run c (clean n a (E ψ)) -
      clean n a (E (parallel H hH D (time (bits (B+C) L) ∘ x) ψ))‖ ≤ δ * ‖ψ‖)
    (ψ : PiLp 2 V) (hψ : P ψ) :
    ‖run c (clean n a (E ψ)) - clean n a (E (parallel H hH D x ψ))‖ ≤
      (δ + Real.exp (-B*L)) * ‖ψ‖ := by sorry

section Physical
variable {G : Type} [NormedAddCommGroup G] {w : ℕ}

def controlledInput (E : G → Space w) (ψ : PiLp 2 (fun _ : Bits 1 => G)) : Space (w+1) :=
  (split (flat w 1)).symm (WithLp.toLp 2 fun b => E (ψ b))

def branch (flag : Bool) (U : G → G) (ψ : PiLp 2 (fun _ : Bits 1 => G)) :
    PiLp 2 (fun _ : Bits 1 => G) :=
  WithLp.toLp 2 fun b => if b 0 = flag then U (ψ b) else ψ b

theorem controlled (c : Circuit w) (E : G → Space w) (U : G → G) (P : G → Prop)
    {δ : ℝ} (hδ : 0 ≤ δ) (hc : ∀ ψ, P ψ → ‖run c (E ψ) - E (U ψ)‖ ≤ δ * ‖ψ‖)
    (flag : Bool) :
    ∃ d : Circuit (w+1), d.length ≤ 22*c.length ∧
      ∀ ψ : PiLp 2 (fun _ : Bits 1 => G), (∀ b, b 0 = flag → P (ψ b)) →
        ‖run d (controlledInput E ψ) - controlledInput E (branch flag U ψ)‖ ≤ δ * ‖ψ‖ := by sorry

end Physical
end FourierSchur.QueryPrecision

end
end

-- SK Evaluate Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Bit complexity of evaluating a word

The matrices obtained by placing each input gate are the input wires.
The recursion shares each intermediate matrix once. No promise on the
numerical inputs is needed for the circuit size bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SKEvaluateCost
open Model Model.Generation SKEvaluateCore SKEvaluateWord BitCircuit
open IntegerGates (wordCost arithmetic_gates)

variable {A : Type} [Encoding A] {n m w s : ℕ}

theorem table (hn : n ≤ 3) (f : A → Mat n w)
    (h : ∀ i j, HasCost (fun x => f x i j) s) : HasCost f (64*s) := by sorry

theorem subtract_cost (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1-z.2) (2 + 2*wordCost w) := by sorry

theorem term_cost (w : ℕ) {f g h k : A → BitVec w} (hf : HasCost f 0) (hg : HasCost g 0)
    (hh : HasCost h 0) (hk : HasCost k 0) :
    HasCost (fun a => f a * g a - h a * k a) (2 + 4*wordCost w) ∧
    HasCost (fun a => f a * k a + h a * g a) (2 + 4*wordCost w) := by sorry

theorem step_cost (hn : n ≤ 3) (w : ℕ) :
    HasCost (step (n:=n) (w:=w)) (8192*wordCost w) := by sorry

theorem product_cost (hn : n ≤ 3) (w q m : ℕ) :
    HasCost (product n w q m) (2 + m*(8192*wordCost w)) := by sorry

theorem rounded_cost (s : ℕ) (hw : 1 ≤ w) :
    HasCost (roundedWord (w:=w) s) (2 + wordCost w) := by sorry

theorem finish_cost (hn : n ≤ 3) (s : ℕ) (hw : 1 ≤ w) :
    HasCost (finish (n:=n) (w:=w) s) (384*wordCost w) := by sorry

/-- A polynomial bound on the number of fan-in-two Boolean gates, for
the same evaluator at every set of input coefficients. -/
theorem machine_cost (hn : n ≤ 3) (p m : ℕ) :
    HasCost (machine n p m) (131072*(m+1)*(size p m+1)^3) := by sorry

end FourierSchur.SKEvaluateCost

end
end

-- SK Evaluate Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Local data for the numerical evaluator

A gate contributes a padded four-by-four table of local coefficients
and a Boolean address table which depends only on the chosen wires.
For at most three wires both tables have constant dimensions. The
address table allows the same DAG to evaluate different placements.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluateInput
open Model Model.Generation SKEvaluateCore SKEvaluateWord

variable {n k a w : ℕ}

abbrev Site := Bits 2 × Bits 2
abbrev Address (n : ℕ) := Bits n → Bits n → Site → Bool
abbrev Record (n w : ℕ) := Address n × Mat 2 w

def pad (b : Bits k) : Bits 2 := fun i => if h : i.val < k then b ⟨i.val,h⟩ else false

def takeBits (hk : k ≤ 2) (b : Bits 2) : Bits k := fun i => b (Fin.castLE hk i)

theorem take_pad (hk : k ≤ 2) (b : Bits k) : takeBits hk (pad b) = b := by sorry

def slot (e : Layout n k a) (i j : Bits n) : Site :=
  (pad (splitBits e i).2,pad (splitBits e j).2)

def address (e : Layout n k a) : Address n :=
  fun i j b => decide ((splitBits e i).1 = (splitBits e j).1 ∧ slot e i j = b)

/-- The inactive ordering is absent from a gate description. -/
theorem address_eq {a' : ℕ} {e : Layout n k a} {f : Layout n k a'}
    (h : ∀ i, e (.inl i) = f (.inl i)) : address e = address f := by sorry

def localTable (hk : k ≤ 2) (A : Numerators k) (w : ℕ) : Mat 2 w :=
  fun i j => bits w A (takeBits hk i) (takeBits hk j)

def load (X : Record n w) : Mat n w :=
  fun i j => ∑ b : Site, if X.1 i j b then X.2 b.1 b.2 else 0

theorem load_eq (e : Layout n k a) (hk : k ≤ 2) (A : Numerators k) (w : ℕ) :
    load (address e,localTable hk A w) = bits w (place e A) := by sorry

def fields (g : Gate n) (A : Numerators g.active) (w : ℕ) : Record n w :=
  (address g.wires, localTable (by have := g.arity; omega) A w)

def records (num : Source n) (C : Circuit n) (w q : ℕ) : Fin C.length → Record n w :=
  fun i => fields (C.get i) (num (C.get i) q) w

theorem load_records (num : Source n) (C : Circuit n) (w q : ℕ) :
    (fun i => load (records num C w q i)) = input num C w q := by sorry

end FourierSchur.SKEvaluateInput

end
end

-- Refine Sorted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2. Sorting commutes in law with one more bit

The sorted vector after appending a bit is determined by the previous
sorted labels and the joint counts of the newly created children. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RefineSorted
open Finset Model COneLaw RefineCode RefineKeys
open RefineLists (group lists)
variable {n d h : ℕ} {α : Type} [LinearOrder α]

def tally (f : Fin n → α) (a : α) := ∑ i, if f i ≤ a then (1:ℤ) else 0

theorem tally_lt {f g : Fin n → α} (hf : Monotone f) (hg : Monotone g)
    {i : Fin n} (hi : f i < g i) : tally g (f i) < tally f (f i) := by sorry

def ascend (f : Fin n → α) := f ∘ Tuple.sort f

theorem ascend_eq (f g : Fin n → α) (h : ∀ a, tally f a = tally g a) :
    ascend f = ascend g := by sorry

theorem bit_sum (z : Bits n) (f : Bool → ℤ) :
    ∑ i, f (z i) = (n:ℤ) * f false + (count z).val * (f true - f false) := by sorry

abbrev State (d h : ℕ) := Fin d ×ₗ Fin (2^h)

def digit (v : State d h) (b : Bool) : State d (h+1) :=
  toLex ((ofLex v).1,⟨2*(ofLex v).2.val + b.toNat,by
    rw [pow_succ]
    have := (ofLex v).2.isLt
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩)

def attach (g : Fin n → State d h) (z : Bits n) : Fin n → State d (h+1) :=
  fun i => digit (g i) (z i)

theorem profile_tally (L : Lists n n) (g : Fin n → State d h)
    (hg : ∀ i j, L.block i = L.block j → g i = g j) (z y : Bits n)
    (hz : profile L z = profile L y) (a : State d (h+1)) :
    tally (attach g z) a = tally (attach g y) a := by sorry

theorem sorted_append (A : Sites n d) (K : Keys n h) (z : Bits n) :
    group A (append K z) = ascend (attach (group A K) (z ∘ order A K)) := by sorry

def update (F : (Fin n → State d (h+1)) → ℝ) (g : Fin n → State d h) :=
  ∑ z : Bits n, ((2:ℝ)^n)⁻¹ * F (ascend (attach g z))

theorem expectation (A : Sites n d) (K : Keys n h) (F : (Fin n → State d (h+1)) → ℝ) :
    (∑ z : Bits n, layer A K z * F (group A (append K z))) = update F (group A K) := by sorry

theorem fair_expectation (A : Sites n d) (K : Keys n h)
    (F : (Fin n → State d (h+1)) → ℝ) :
    (∑ z : Bits n, ((2:ℝ)^n)⁻¹ * F (group A (append K z))) = update F (group A K) := by sorry

end FourierSchur.RefineSorted

end

/-! # Algorithm 4.2. Exact sorted key law, including collisions

No injectivity hypothesis is needed. In the consecutive reference state
all nonzero coordinates are already sorted, so its law equals the distribution
of sorted independent keys in the actual tableau. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RefineSorted
open Finset Model RefineCode RefineKeys Tableaux
open RefineLists (group)
variable {n d h : ℕ}

theorem expectation_all (A : Sites n d) (F : (Fin n → State d h) → ℝ) :
    (∑ K : Keys n h, weight A K * F (group A K)) =
      ∑ K : Keys n h, Refinement.uniform K * F (group A K) := by sorry

def keys (A : Sites n d) (K : Keys n h) : Keys n h := K ∘ order A K

theorem distribution (A : Sites n d) (Y : Keys n h) :
    (∑ K : Keys n h with keys A K = Y, weight A K) =
      ∑ K : Keys n h with keys A K = Y, Refinement.uniform K := by sorry

theorem adjacent {α : Type} [LinearOrder α] (f : Fin n → α)
    (hf : ∀ i j, i.val+1 = j.val → f i ≤ f j) : Monotone f := by sorry

def tagged (A : Sites n d) (K : Keys n h) (i : Fin n) := toLex (A.letter i,K i)

theorem already_sorted (l : Label n d) (K : Keys n h) (hK : weight (consecutive l) K ≠ 0) :
    keys (consecutive l) K = K := by sorry

theorem permute (A B : Sites n d) (σ : Equiv.Perm (Fin n))
    (he : A.letter ∘ σ = B.letter) (K : Keys n h) :
    keys B (K ∘ σ) = keys A K := by sorry

theorem uniform_permute (A B : Sites n d) (σ : Equiv.Perm (Fin n))
    (he : A.letter ∘ σ = B.letter) (Y : Keys n h) :
    (∑ K : Keys n h with keys B K = Y, Refinement.uniform K) =
    ∑ K : Keys n h with keys A K = Y, Refinement.uniform K := by sorry

theorem reference (l : Label n d) (Y : Keys n h) :
    (∑ K : Keys n h with keys (sites l) K = Y, weight (sites l) K) =
      weight (RefineCode.consecutive l) Y := by sorry

end FourierSchur.RefineSorted

end
end

-- Refine Match Distance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Distance before inverse reference-state preparation

The retained cell order makes the physical record map injective even
when keys collide. On strictly sorted keys the amplitudes agree exactly.
Only normalization and positivity are needed on the remaining records. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset RefineKeys Model BitCircuit NandCompiler
variable {n d h : ℕ}

theorem unsort_injective (l : Label n d) {T U : SYT l.1} (ht : Refines l.2 T)
    (hu : Refines l.2 U) {K J : Keys n h} (hk : good l K) (hj : good l J)
    (e : unsort l T K = unsort l U J) : T = U ∧ K = J := by sorry

theorem vec_prod {α β : Type} [Fintype α] [Fintype β] {w : ℕ}
    (x : α × β → Bits w) (a : α → ℝ) (b : β → ℝ) :
    vec x (fun p => a p.1 * b p.2) =
      ∑ i, (a i : ℂ) • ∑ j, (b j : ℂ) • ket (x (i,j)) := by sorry

theorem reference_mass (l : Label n d) (h : ℕ) (P : Keys n h → Prop) :
    (∑ p : SYT l.1 × Keys n h with P p.2,
      ((Canonical.vectors l.1 l.2).coeff p.1 * Real.sqrt (weight (consecutive l) p.2)) ^ 2) =
      ∑ K : Keys n h with P K, weight (consecutive l) K := by sorry

theorem reference_lower (l : Label n d) (L : ℕ) :
    1 - ((n:ℝ) / ((2:ℝ)^L)^2)^2/2 ≤
      ∑ p : SYT l.1 × Keys n (4*L) with good l p.2,
        ((Canonical.vectors l.1 l.2).coeff p.1 * Real.sqrt (weight (consecutive l) p.2)) ^ 2 := by sorry

theorem distance (l : Label n d) (L : ℕ) :
    ‖(∑ K : Keys n (4*L), (Real.sqrt (weight (sites l) K):ℂ) • ket (code (sorted l K))) -
      (∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) •
        ∑ K : Keys n (4*L), (Real.sqrt (weight (consecutive l) K):ℂ) •
          ket (code (data l,K,tab T)))‖ ≤ (n:ℝ)/((2:ℝ)^L)^2 := by sorry

end FourierSchur.RefineMatch

end
end

-- Schur Trim Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. Variable length output labels in fixed registers -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurTrim
open Tableaux BitCircuit
open LabelConversion (Packed Record raw tableau fullInput)
variable {n d k : ℕ}

abbrev Label (n d : ℕ) := Σ k : Fin (n+1), SchurLabel k.val d
abbrev Layout (n d : ℕ) :=
  Fin (n+1) × Packed n (Record n d) × Packed n (Fin n × Fin n)

def keep (h : k ≤ n) (p : Fin k × Fin k) := (Fin.castLE h p.1, Fin.castLE h p.2)

theorem keep_inj (h : k ≤ n) : Function.Injective (keep h) := by sorry

theorem fits (x : Label n d) : x.1.val ≤ n := by sorry

variable [NeZero n] [NeZero d]

def records (x : Label n d) (i : Fin n) : Record n d :=
  if h : i.val < x.1.val then
    let r := raw (tableau x.2) ⟨i.val,h⟩
    (keep (fits x) r.1, r.2)
  else ((0,0),0)

def positions (x : Label n d) (i : Fin n) : Fin n × Fin n :=
  if h : i.val < x.1.val then keep (fits x) (SchurCode.position x.2 ⟨i.val,h⟩)
  else (0,0)

def out (x : Label n d) : Layout n d := (x.1,⟨records x⟩,⟨positions x⟩)

theorem out_injective : Function.Injective (out (n:=n) (d:=d)) := by sorry

def encoded (n d : ℕ) [NeZero n] [NeZero d] : Label n d ↪ Model.Bits (BitCircuit.width (Layout n d)) :=
  ⟨fun x => code (out x), fun _ _ h => out_injective (Encoding.inj h)⟩

end FourierSchur.SchurTrim

end
end

-- Small Valid Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. Coordinate labels and the predecessor conditions for Young paths -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallValid
open Tableaux

abbrev Path (k : ℕ) := LabelConversion.Packed k (Fin k × Fin k)
abbrev Label (k : ℕ) := Path k × Path k
abbrev Point (m : ℕ) := Fin m × Fin m
abbrev Array (k m : ℕ) := Fin k → Point m

variable {k m : ℕ} {s : Shape k}

def path (T : SYT s) : Path k := ⟨fun i => (T.val.symm i).val⟩

def label (x : FourierLabel k) : Label k := (path x.2.1,path x.2.2)

theorem path_mem (T : SYT s) (i : Fin k) : (path T).data i ∈ s.val := by sorry

theorem path_image (T : SYT s) : Finset.univ.image (path T).data = s.val := by sorry

theorem path_injective : Function.Injective (path (s:=s)) := by sorry

theorem label_injective : Function.Injective (label (k:=k)) := by sorry

def Prev (b : Bool) (p q : Point m) : Prop :=
  if b then p.1 = q.1 ∧ p.2.val+1 = q.2.val
  else p.1.val+1 = q.1.val ∧ p.2 = q.2

def edge (b : Bool) (p : Point m) : ℕ := if b then p.2.val else p.1.val

def Valid (x : Array k m) : Prop :=
  Function.Injective x ∧ ∀ i b, edge b (x i) = 0 ∨ ∃ j < i, Prev b (x j) (x i)

def PairValid (x y : Array k m) : Prop :=
  Valid x ∧ Valid y ∧ ∀ i, ∃ j, y j = x i

end FourierSchur.SmallValid

end
end

-- Dyadic Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A signed fixed-point coefficient is the exact mean of binary phases.
One additional fair bit chooses the real or imaginary component. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.DyadicSign
open BitCircuit ElementaryFixed

variable {p : ℕ}

scoped instance finiteBits (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

theorem card (w : ℕ) : Fintype.card (BitVec w) = 2^w := by sorry

abbrev R (p : ℕ) := BitVec (p+1) × Bool

def choose (z : C p) (b : Bool) := if b then z.2 else z.1

def pass (x : W p) (j : BitVec (p+1)) : Bool :=
  decide ((j.setWidth (2*p+4)).toInt < (x+BitVec.ofInt _ (2^p)).toInt)

def predicate (v : C p × R p) := pass (choose v.1 v.2.2) v.2.1

def phase (z : C p) (r : R p) : ℂ :=
  (if r.2 then Complex.I else 1) * (if predicate (z,r) then 1 else -1)

theorem cost (p : ℕ) : HasCost (predicate (p := p)) (100*(p+1)) := by sorry

theorem test (x : W p) (hx : |val x| ≤ 1) (j : BitVec (p+1)) :
    pass x j = true ↔ (j.toNat : ℤ) < x.toInt + 2^p := by sorry

theorem range_sign (n t : ℕ) (h : t ≤ n) :
    (∑ j ∈ Finset.range n, if j < t then (1:ℂ) else -1) = 2*t-n := by sorry

theorem mean (x : W p) (hx : |val x| ≤ 1) :
    (∑ j : BitVec (p+1), if pass x j then (1:ℂ) else -1) = 2 * (x.toInt:ℂ) := by sorry

theorem average (z : C p) (hz : ‖cv z‖ ≤ 1) :
    (∑ r : R p, phase z r) / (2:ℂ)^(p+2) = cv z / 2 := by sorry

end FourierSchur.DyadicSign

end
end

-- Exact Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A.5. Exact ordinary and segmented prefix sums

Each flag starts a new segment at the flagged word. The output at index
zero is zero, and output index j+1 includes input j. Widening each input
by ceil(log₂(2n)) bits suffices even when there are no segment boundaries.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting FourierSchur.PrefixCircuit
namespace FourierSchur.ExactPrefix

variable {a n w : ℕ}

def digits (n a : ℕ) := a + Nat.clog 2 (2*n)

def readAt (x : Fin n → Entry a) (i : ℕ) : Entry a :=
  if hi : i < n then x ⟨i,hi⟩ else (false,0)

theorem readAt_val (x : Fin n → Entry a) (i : Fin n) : readAt x i.val = x i := by sorry

def value (x : Fin n → Entry a) : ℕ → ℕ
  | 0 => 0
  | i+1 => if (readAt x i).1 then (readAt x i).2.toNat
    else value x i + (readAt x i).2.toNat

theorem value_bound (x : Fin n → Entry a) (i : ℕ) :
    value x i + i ≤ i * 2^a := by sorry

theorem no_overflow (x : Fin n → Entry a) {i : ℕ} (hi : i ≤ n) :
    value x i < 2^digits n a := by sorry

def widen (w : ℕ) (x : Entry a) : Entry w := (x.1,x.2.setWidth w)

def expanded (x : Fin n → Entry a) (i : ℕ) := widen (digits n a) (readAt x i)

def segments (x : Fin n → Entry a) : Fin (n+1) → BitVec (digits n a) :=
  take (n+1) (segmented (expanded x))

theorem exact_value (x : Fin n → Entry a) {i : ℕ} (hi : i ≤ n) :
    (segmented (expanded x) i).toNat = value x i := by sorry

theorem segments_value (x : Fin n → Entry a) (j : Fin (n+1)) :
    (segments x j).toNat = value x j.val := by sorry

theorem segment_sum (x : Fin n → Entry a) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
    (hi : i = 0 ∨ (readAt x i).1 = true)
    (h : ∀ k, i < k → k ≤ j → (readAt x k).1 = false) :
    (segments x ⟨j+1,by omega⟩).toNat = ∑ k ∈ Finset.Icc i j, (readAt x k).2.toNat := by sorry

/-- The relevant segment exists for every index, including before the first flag. -/
theorem segments_at (x : Fin n → Entry a) (j : Fin n) :
    ∃ i ≤ j.val, (i = 0 ∨ (readAt x i).1 = true) ∧
      (∀ k, i < k → k ≤ j.val → (readAt x k).1 = false) ∧
      (segments x j.succ).toNat = ∑ k ∈ Finset.Icc i j.val, (readAt x k).2.toNat := by sorry

def unmarked (x : Fin n → BitVec a) : Fin n → Entry a := fun i => (false,x i)

def ordinary (x : Fin n → BitVec a) := segments (unmarked x)

theorem ordinary_sum (x : Fin n → BitVec a) (j : Fin (n+1)) :
    (ordinary x j).toNat =
      ∑ k ∈ Finset.range j.val, if h : k < n then (x ⟨k,h⟩).toNat else 0 := by sorry

theorem ordinary_difference (x : Fin n → BitVec a) (i : Fin n) :
    (ordinary x i.succ).toNat - (ordinary x i.castSucc).toNat = (x i).toNat := by sorry

theorem ripple_physical (w : ℕ) :
    Reversible (fun z : BitVec w × BitVec w => z) (fun z => (z,z.1 + z.2))
      (1157*w+384) := by sorry

theorem widen_cost (a w : ℕ) :
    HasCost (fun x : Entry a => widen w x) (w*2) := by sorry

theorem expanded_cost (n a : ℕ) :
    HasCost (fun x : Fin n → Entry a => take n (expanded x)) (n*(digits n a*2)) := by sorry

theorem segments_cost (n a : ℕ) :
    HasCost (fun x : Fin n → Entry a => segments x)
      (2 + n*(11*digits n a+2)) := by sorry

theorem ordinary_cost (n a : ℕ) :
    HasCost (fun x : Fin n → BitVec a => ordinary x)
      (2 + n*(11*digits n a+4)) := by sorry

theorem physical {A : Type} [Encoding A] (hn : 0 < n) (ha : width A ≤ 1+a)
    {f : (Fin n → A) → Fin (n+1) → BitVec (digits n a)}
    (h : HasCost f (2 + n*(11*digits n a+4))) :
    Reversible (fun x => x) (fun x => (x,f x)) (4000*n*digits n a) := by sorry

theorem segments_physical (a : ℕ) (hn : 0 < n) :
    Reversible (fun x : Fin n → Entry a => x) (fun x => (x,segments x))
      (4000*n*(a+Nat.clog 2 (2*n))) := by sorry

theorem ordinary_physical (a : ℕ) (hn : 0 < n) :
    Reversible (fun x : Fin n → BitVec a => x) (fun x => (x,ordinary x))
      (4000*n*(a+Nat.clog 2 (2*n))) := by sorry

end FourierSchur.ExactPrefix

end
end

-- Reach From Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exchange unequal-width registers while preserving every ancillary wire. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Reach
open Model NandCompiler

variable {n m u N : ℕ}

def leading (N : ℕ) (x : Bits n) : Bits N :=
  fun i => if hi : i.val < n then x ⟨i,hi⟩ else false

theorem leading_ext (x : Bits n) (y : Bits N)
    (h : ∀ i j, (i : Fin N).val = (j : Fin n).val → y i = x j)
    (hz : ∀ i, n ≤ i.val → y i = false) :
    y = leading N x := by sorry

theorem leading_join (x : Bits n) (m : ℕ) : join x (zeros m) = leading (n+m) x := by sorry

theorem leading_more (x : Bits n) (h : n ≤ N) (u : ℕ) :
    join (leading N x) (zeros u) = leading (N+u) x := by sorry

def rotate (n m : ℕ) : Equiv.Perm (Fin (n+m)) :=
  (finCongr (Nat.add_comm n m)).trans
    (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv))

theorem rotate_join (x : Bits n) (y : Bits m) :
    join x y ∘ rotate n m = leading (n+m) (join y x) := by sorry

theorem rotate_zeros (n : ℕ) (y : Bits m) :
    join (zeros n) y ∘ rotate n m = leading (n+m) y := by sorry

def frontPerm (p : Equiv.Perm (Fin n)) (u : ℕ) : Equiv.Perm (Fin (n+u)) :=
  finSumFinEquiv.symm.trans ((p.sumCongr (Equiv.refl _)).trans finSumFinEquiv)

theorem front_left (p : Equiv.Perm (Fin n)) (i : Fin n) :
    frontPerm p u (left n u i) = left n u (p i) := by sorry

theorem front_right (p : Equiv.Perm (Fin n)) (i : Fin u) :
    frontPerm p u (right n u i) = right n u i := by sorry

theorem front_permutation (p : Equiv.Perm (Fin n)) (u : ℕ) :
    ∃ c : Circuit (n+u), c.length ≤ n ∧ ∀ (x : Bits n) (y : Bits u),
      run c (ket (join x y)) = ket (join (x ∘ p) y) := by sorry

end FourierSchur.Reach

end
end

-- Fisher Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Exact enumeration with retained list boundaries

A boundary map gives the first index of the list containing each wire.
Singleton lists, in particular padding positions, are fixed. Empty
lists have no addresses. An insertion digit at i ranges exactly from
the start of its list to i, independently of all other digits.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord
namespace FourierSchur.Fisher

variable {w : ℕ} (s : Word w → Word w)

def Boundaries : Prop :=
  (∀ i, s i ≤ i) ∧ ∀ i j, s i ≤ j → j ≤ i → s j = s i

abbrev Choices := {t : Word w → Word w // ∀ i, s i ≤ t i ∧ t i ≤ i}

abbrev Orders := {p : Equiv.Perm (Word w) // ∀ i, s (p i) = s i}

theorem choice_valid (t : Choices s) : Valid t.val := by sorry

theorem swap_preserves {i j : Word w} (h : s j = s i) (x : Word w) :
    s (Equiv.swap i j x) = s x := by sorry

theorem preserves (hs : Boundaries s) (t : Choices s) (k : ℕ) (i : Word w) :
    s (block t.val 0 k i) = s i := by sorry

theorem block_congr (t u : Word w → Word w) (k : ℕ)
    (h : ∀ i, i.val < k → t i = u i) :
    block t 0 k = block u 0 k := by sorry

theorem block_inj (t u : Word w → Word w) (ht : Valid t) (hu : Valid u) (k : ℕ)
    (hk : k ≤ 2^w) (h : block t 0 k = block u 0 k) :
    ∀ i, i.val < k → t i = u i := by sorry

/-- Peel off the largest source, leaving a permutation fixing that source. -/
theorem factor (hs : Boundaries s) (k : ℕ) (hk : k ≤ 2^w)
    (p : Equiv.Perm (Word w)) (hp : ∀ i, s (p i) = s i) (hf : ∀ i, k ≤ i.val → p i = i) :
    ∃ t : Choices s, block t.val 0 k = p := by sorry

def toOrder (hs : Boundaries s) (t : Choices s) : Orders s :=
  ⟨block t.val 0 (2^w),preserves s hs t _⟩

theorem order_bijective (hs : Boundaries s) : Function.Bijective (toOrder s hs) := by sorry

def orderEquiv (hs : Boundaries s) : Choices s ≃ Orders s :=
  Equiv.ofBijective _ (order_bijective s hs)

theorem orderEquiv_apply (hs : Boundaries s) (t : Choices s) :
    (orderEquiv s hs t).val = block t.val 0 (2^w) := by sorry

end FourierSchur.Fisher

end
end
