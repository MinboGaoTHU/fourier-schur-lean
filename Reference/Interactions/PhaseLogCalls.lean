import Reference.Interactions.CollectiveOperators
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Reference.Discretization.GridCutoffKernel
import Reference.Foundations.Encodings
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Reference.QueryCircuits.QueryKeyBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Reference.RepresentationTheory.CharacterIsomorphism
import Reference.Synthesis.DenseLibrary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.NatCard

-- Phase Log Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Query list for the phase correction (6.5)

The list is in chronological order. The two Boolean fields specify
entrywise conjugation and adjunction. Every call retains its parameter.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogCalls
open Transport Matrix Set

structure Query where
  parameter : ℝ
  conjugate : Bool
  inverse : Bool

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gate (S : ℝ → Matrix ι ι ℂ) (q : Query) : Matrix ι ι ℂ :=
  let T := if q.conjugate then (S q.parameter).map star else S q.parameter
  if q.inverse then Tᴴ else T

def run (S : ℝ → Matrix ι ι ℂ) : List Query → Matrix ι ι ℂ
  | [] => 1
  | q :: l => run S l * gate S q

theorem run_append (S : ℝ → Matrix ι ι ℂ) (l r : List Query) :
    run S (l ++ r) = run S r * run S l := by sorry

def pair (j : ℕ) (a : ℝ) : List Query :=
  if Even j then [⟨a,false,false⟩,⟨a,true,true⟩] else [⟨a,true,false⟩,⟨a,false,true⟩]

omit [DecidableEq ι] [Fintype ι] in
theorem transpose_query (T : Matrix ι ι ℂ) : (T.map star)ᴴ = Tᵀ := by sorry

theorem run_pair (S : ℝ → Matrix ι ι ℂ) (j : ℕ) (a : ℝ) :
    run S (pair j a) = signedQ j (S a) := by sorry

def series (f : ℕ → List Query) : ℕ → List Query
  | 0 => []
  | n+1 => series f n ++ f n

theorem run_series (S : ℝ → Matrix ι ι ℂ) (f : ℕ → List Query) (n : ℕ) :
    run S (series f n) = sequence (fun i => run S (f i)) n := by sorry

theorem series_length (f : ℕ → List Query) (n k : ℕ) (h : ∀ i, (f i).length = k) :
    (series f n).length = n*k := by sorry

def segment (a b : ℝ) (p : ℕ) : List Query :=
  series (fun j => pair j (node a b p (j+1))) (p-1)

def script (t : ℕ → ℝ) (m p : ℕ) : List Query :=
  series (fun i => segment (t i) (t (i+1)) p) m ++ [⟨t m,false,false⟩]

theorem run_segment (S : ℝ → Matrix ι ι ℂ) (a b : ℝ) (p : ℕ) :
    run S (segment a b p) = piece S a b p := by sorry

theorem run_script (S : ℝ → Matrix ι ι ℂ) (t : ℕ → ℝ) (m p : ℕ) :
    run S (script t m p) = corrected S t m p := by sorry

theorem queries (t : ℕ → ℝ) (m p : ℕ) :
    (script t m p).length = m*((p-1)*2)+1 := by sorry

theorem queries_bound (t : ℕ → ℝ) (m p : ℕ) :
    ((script t m p).length : ℝ) ≤ 2*m*(p:ℝ)+1 := by sorry

theorem node_mem {a b h : ℝ} (ha : a ∈ Icc h 0) (hb : b ∈ Icc h 0) (p j : ℕ) :
    node a b p j ∈ Icc h 0 := by sorry

def Inside (h : ℝ) (l : List Query) : Prop := ∀ q ∈ l, q.parameter ∈ Icc h 0

theorem series_inside {h : ℝ} (f : ℕ → List Query) (n : ℕ)
    (hf : ∀ i, Inside h (f i)) : Inside h (series f n) := by sorry

theorem script_inside {h : ℝ} {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Icc h 0)
    (m p : ℕ) : Inside h (script t m p) := by sorry

end FourierSchur.PhaseLogCalls

end
end

-- Phase Taylor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Taylor approximation and choice of interpolation order in Lemma 6.4

The imaginary half of a local logarithm gives the phase up to an arbitrary
constant. The constant is retained in the polynomial and incurs no error.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTaylor

open Filter Metric Set Finset Topology
open scoped Polynomial

def coefficient (L : ℂ → ℂ) (c : ℝ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n L c

theorem coefficient_bound {L : ℂ → ℂ} {M R c : ℝ} (hr : 0 < R)
    (hL : DifferentiableOn ℂ L (ball (c : ℂ) R))
    (hb : ∀ z ∈ ball (c : ℂ) R, ‖L z‖ ≤ M) (n : ℕ) :
    ‖coefficient L c n‖ * R^n ≤ M := by sorry

def phaseCoeff (L : ℂ → ℂ) (c : ℝ) (n : ℕ) : ℝ := (coefficient L c n).im / 2

theorem phase_series {L : ℂ → ℂ} {R c x : ℝ}
    (hL : DifferentiableOn ℂ L (ball (c : ℂ) R)) (hx : |x-c| < R) :
    HasSum (fun n => phaseCoeff L c n * (x-c)^n) ((L x).im/2) := by sorry

def phasePoly (L : ℂ → ℂ) (c θ : ℝ) (p : ℕ) : ℝ[X] :=
  Polynomial.C θ + ∑ i ∈ range p, Polynomial.C (phaseCoeff L c i) *
    (Polynomial.X - Polynomial.C c)^i

theorem phasePoly_degree (L : ℂ → ℂ) (c θ : ℝ) {p : ℕ} (hp : 0 < p) :
    (phasePoly L c θ p).natDegree < p := by sorry

theorem segment_radius {a b c D t : ℝ} (ha : |a-c| ≤ D) (hb : |b-c| ≤ D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |a+(b-a)*t-c| ≤ D := by sorry

theorem phase_tail {L : ℂ → ℂ} {M R c q a b θ : ℝ} (hr : 0 < R) (_hm : 0 ≤ M)
    (hq : 0 ≤ q) (hq' : q < 1) (hL : DifferentiableOn ℂ L (ball (c:ℂ) R))
    (hc : ∀ n : ℕ, 0 < n → |phaseCoeff L c n| * R^n ≤ M)
    (ha : |a-c| ≤ q*R) (hb : |b-c| ≤ q*R) (p : ℕ) (hp : 0 < p) :
    Transport.LocalApprox (fun x : ℝ => θ + (L x).im/2) p (M*q^p*(1-q)⁻¹) a b := by sorry

theorem taylor_phase {L : ℂ → ℂ} {M R c θ a b : ℝ} (hr : 0 < R) (hm : 0 ≤ M)
    (hL : DifferentiableOn ℂ L (Metric.ball (c : ℂ) R))
    (hb : ∀ z ∈ Metric.ball (c : ℂ) R, ‖L z‖ ≤ M)
    (ha : |a-c| ≤ (4/5)*R) (ha' : |b-c| ≤ (4/5)*R) (p : ℕ) (hp : 0 < p) :
    Transport.LocalApprox (fun x : ℝ => θ + (L x).im/2) p (5*M*(4/5)^p) a b := by sorry

theorem exp_domination (p : ℕ) :
    (p:ℝ)*(4/5)^p ≤ 10*Real.exp (-(p:ℝ)/10) := by sorry

theorem fixed_order {A C M L : ℝ} (hL : 1 ≤ L) {m p : ℕ}
    (hm : (m:ℝ) ≤ C*L) (hM : 0 ≤ M) (hM' : M ≤ Real.exp (C*L))
    (hp : 10*(A + 2*C + 100)*L ≤ p) :
    2 * (m:ℝ) * p * (5*M*(4/5)^p) ≤ Real.exp (-A*L) := by sorry

theorem choose_order {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ (m : ℕ) (M : ℝ),
        (m:ℝ) ≤ C*L → 0 ≤ M → M ≤ Real.exp (C*L) →
          2 * (m:ℝ) * p * (5*M*(4/5)^p) ≤ Real.exp (-A*L) := by sorry

end FourierSchur.PhaseTaylor

end
end

-- Init Capacity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Linear bounds in L on the initial width and number of halvings -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.InitCapacity
open InitSchedule Real

variable {M r B : ℕ} {L A C : ℝ}

theorem binary (hL : 1 ≤ L) (hC : 0 ≤ C) (hm : (M:ℝ) ≤ exp (C*L)) :
    (Nat.clog 2 M:ℝ) ≤ 2*C*L + 1 := by sorry

def factor (A C : ℝ) := 6*C + 4*A + 16

theorem enlarged (hr : r ≤ M) (hb : 0 < B) :
    Nat.clog 2 (r + Encoding.up r B) ≤ Nat.clog 2 M + 1 := by sorry

theorem width (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hm : (M:ℝ) ≤ exp (C*L))
    (hr : r ≤ M) (hb : 0 < B) :
    (bits M (r + Encoding.up r B) (precision A L):ℝ)+1 ≤ factor A C * L := by sorry

end FourierSchur.InitCapacity

end
end

-- Exterior Power Moment Brackets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matrix-unit proof of the two commutator identities in Appendix I.1. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Flow
open Finset
open scoped Matrix.Norms.Operator
variable {I G A : Type} [DecidableEq I] [DecidableEq G] [NormedRing A]

def Law (T : Matrix I I A) : Prop := ∀ i j a b,
  T i j * T a b - T a b * T i j =
    (if i = b then T a j else 0) - (if a = j then T i b else 0)

def Separate (T C : Matrix I I A) : Prop := ∀ i j a b, Commute (T i j) (C a b)

def blocks (f : I → G) (B : G → Matrix I I A) : Matrix I I A :=
  Matrix.of fun i j => if f i = f j then B (f i) i j else 0

omit [DecidableEq I] in
theorem blocks_pinched (f : I → G) (B : G → Matrix I I A) :
    pinch f (blocks f B) = blocks f B := by sorry

omit [DecidableEq I] in
theorem blocks_separate (f : I → G) {B : G → Matrix I I A} {T : Matrix I I A}
    (h : ∀ g, Separate T (B g)) : Separate T (blocks f B) := by sorry

theorem blocks_law (f : I → G) {B : G → Matrix I I A} (hb : ∀ g, Law (B g))
    (hd : ∀ g h, g ≠ h → Separate (B g) (B h)) (i j a b : I) (he : f a = f b) :
    blocks f B i j * blocks f B a b - blocks f B a b * blocks f B i j =
      (if i = b then blocks f B a j else 0) - (if a = j then blocks f B i b else 0) := by sorry

variable [Fintype I]
def coupling (T C : Matrix I I A) := ∑ i, ∑ j, T i j * C j i

omit [DecidableEq I] in
theorem coupling_symm {T C : Matrix I I A} (h : Separate T C) :
    coupling T C = coupling C T := by sorry

theorem commutator {T C : Matrix I I A} (h : Separate T C) (a b : I)
    (hl : ∀ i j, T i j * T a b - T a b * T i j =
      (if i = b then T a j else 0) - (if a = j then T i b else 0)) :
    coupling T C * T a b - T a b * coupling T C = (T*C - C*T) a b := by sorry

theorem data_relation {T C : Matrix I I A} (h : Separate T C) (hl : Law T) :
    let X := Matrix.diagonal (fun _ : I => coupling T C)
    X*T - T*X = T*C - C*T := by sorry

theorem aux_relation (f : I → G) {B : G → Matrix I I A} {T : Matrix I I A}
    (hb : ∀ g, Law (B g)) (hd : ∀ g h, g ≠ h → Separate (B g) (B h))
    (h : Separate T (blocks f B)) :
    let C := blocks f B
    let X := Matrix.diagonal (fun _ : I => coupling T C)
    X*C - C*X = C*pinch f T - pinch f T*C := by sorry

variable [NormedAlgebra ℂ A]

omit [DecidableEq I] [Fintype I] in
theorem pinch_scale (f : I → G) (w : ℂ) (T : Matrix I I A) :
    pinch f (w • T) = w • pinch f T := by sorry

omit [Fintype I] [NormedAlgebra ℂ A] in
theorem pinch_diag (f : I → G) (h : A) :
    pinch f (Matrix.diagonal fun _ : I => h) = Matrix.diagonal fun _ : I => h := by sorry

omit [DecidableEq I] in
theorem scaled (w : ℂ) {X Y Z : Matrix I I A}
    (h : X*Y-Y*X = Y*Z-Z*Y) :
    (w • X)*(w • Y)-(w • Y)*(w • X) =
      (w • Y)*(w • Z)-(w • Z)*(w • Y) := by sorry

variable [CompleteSpace A]

theorem normalized_propagation (w z : ℂ) (f : I → G) {B : G → Matrix I I A} {D : Matrix I I A}
    (hD : Law D) (hb : ∀ g, Law (B g))
    (hd : ∀ g h, g ≠ h → Separate (B g) (B h)) (hs : ∀ g, Separate D (B g)) :
    let X := w • Matrix.diagonal (fun _ : I => coupling D (blocks f B))
    let T := w • D
    let C := w • blocks f B
    let P := pinch f T
    let K := P+C
    turn z X K = K ∧ turn z X C = turn (-z) K C ∧
    turn z X T = turn (-z) K (turn z P T) := by sorry

omit [CompleteSpace A] in
theorem rotate_aux (T : Matrix I I A) (U : Matrix I I ℂ) (h : Law T) (i j a b : I) :
    let R := ∑ p, ∑ q, (U i p * star (U j q)) • T p q
    R*T a b - T a b*R =
      U i b • (∑ q, star (U j q) • T a q) -
      star (U j a) • (∑ p, U i p • T p b) := by sorry

def rotate (U : Matrix I I ℂ) (T : Matrix I I A) : Matrix I I A :=
  Matrix.of fun i j => ∑ p, ∑ q, (U i p * star (U j q)) • T p q

omit [CompleteSpace A] [DecidableEq I] in
theorem rotate_separate (U : Matrix I I ℂ) {T C : Matrix I I A}
    (h : Separate T C) : Separate (rotate U T) C := by sorry

omit [CompleteSpace A] in
theorem rotate_law {T : Matrix I I A} (U : Matrix I I ℂ)
    (hu : U * star U = 1) (h : Law T) : Law (rotate U T) := by sorry

theorem amplified (z w : ℂ) (H : A) (T : Matrix I I A) (i j : I) :
    turn z (w • Matrix.diagonal (fun _ : I => H)) T i j = turn z (w • H) (T i j) := by sorry

theorem rotated_propagation (w z : ℂ) (f : I → G) {B : G → Matrix I I A} {D : Matrix I I A}
    (hD : Law D) (hb : ∀ g, Law (B g))
    (hd : ∀ g h, g ≠ h → Separate (B g) (B h)) (hs : ∀ g, Separate D (B g))
    (U : Matrix I I ℂ) (hu : U * star U = 1) (i j : I) :
    let H := w • coupling (rotate U D) (blocks f B)
    let T := w • rotate U D
    let C := w • blocks f B
    let P := pinch f T
    let K := P + C
    turn z H (K i j) = K i j ∧ turn z H (C i j) = turn (-z) K C i j ∧
    turn z H (T i j) = turn (-z) K (turn z P T) i j := by sorry

end FourierSchur.ExteriorPowerMoment.Flow

end
end

-- Exterior Power Moment Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Weighted coefficient propagation for the finite exterior auxiliary
expansions of I.1. Every term retains its operator, degree, and exposed
data count. Index types retain products and sums with multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Finset
open scoped Classical

structure Packet (A : Type) where
  idx : Type
  inst : Fintype idx
  op : idx → A
  deg : idx → ℕ
  openData : idx → ℕ
  coeff : idx → ℂ

attribute [local instance] Packet.inst

namespace Packet
variable {A : Type} [Ring A] [Algebra ℂ A]
def value (P : Packet A) : A := ∑ i, P.coeff i • P.op i

def mass (P : Packet A) (R g : ℝ) : ℝ := ∑ i, ‖P.coeff i‖ * R^(P.deg i) * g^(P.openData i)

def atom (X : A) (d u : ℕ) : Packet A :=
  ⟨Unit,inferInstance,fun _ => X,fun _ => d,fun _ => u,fun _ => 1⟩

def add (P Q : Packet A) : Packet A :=
  ⟨P.idx ⊕ Q.idx,inferInstance,Sum.elim P.op Q.op,Sum.elim P.deg Q.deg,
    Sum.elim P.openData Q.openData,Sum.elim P.coeff Q.coeff⟩

def times (P Q : Packet A) : Packet A :=
  ⟨P.idx × Q.idx,inferInstance,fun i => P.op i.1 * Q.op i.2,
    fun i => P.deg i.1 + Q.deg i.2,fun i => P.openData i.1 + Q.openData i.2,
    fun i => P.coeff i.1 * Q.coeff i.2⟩

def power (P : Packet A) : ℕ → Packet A
  | 0 => atom 1 0 0
  | n+1 => (power P n).times P

def series (P : Packet A) (m : ℕ) (z : ℂ) : Packet A :=
  ⟨Σ i : Fin (m+1), (P.power i).idx,inferInstance,
    fun i => (P.power i.1).op i.2,fun i => (P.power i.1).deg i.2,
    fun i => (P.power i.1).openData i.2,
    fun i => (z^i.1.val / i.1.val.factorial) * (P.power i.1).coeff i.2⟩

def trunc (m : ℕ) (P : Packet A) : Packet A :=
  { P with coeff := fun i => if P.deg i ≤ m then P.coeff i else 0 }

def turn (m : ℕ) (z : ℂ) (P T : Packet A) : Packet A :=
  ((P.series m z).times T).times (P.series m (-z))

def evaluated (z : ℂ) (m : ℕ) (X : A) : A :=
  ∑ n ∈ range (m+1), (z^n / n.factorial) • X^n

theorem atom_value (X : A) (d u : ℕ) : (atom X d u).value = X := by sorry

theorem add_value (P Q : Packet A) : (P.add Q).value = P.value + Q.value := by sorry

theorem times_value (P Q : Packet A) : (P.times Q).value = P.value * Q.value := by sorry

theorem power_value (P : Packet A) (n : ℕ) : (P.power n).value = P.value^n := by sorry

theorem series_value (P : Packet A) (m : ℕ) (z : ℂ) :
    (P.series m z).value = evaluated z m P.value := by sorry

theorem turn_value (m : ℕ) (z : ℂ) (P T : Packet A) :
    (turn m z P T).value = evaluated z m P.value * T.value * evaluated (-z) m P.value := by sorry

omit [Ring A] [Algebra ℂ A] in
theorem mass_add (P Q : Packet A) (R g : ℝ) :
    (P.add Q).mass R g = P.mass R g + Q.mass R g := by sorry

omit [Algebra ℂ A] in
theorem mass_times (P Q : Packet A) (R g : ℝ) :
    (P.times Q).mass R g = P.mass R g * Q.mass R g := by sorry

omit [Algebra ℂ A] in
theorem mass_power (P : Packet A) (R g : ℝ) (n : ℕ) :
    (P.power n).mass R g = (P.mass R g)^n := by sorry

omit [Ring A] [Algebra ℂ A] in
theorem mass_nonneg (P : Packet A) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    0 ≤ P.mass R g := by sorry

omit [Ring A] [Algebra ℂ A] in
theorem mass_trunc (P : Packet A) (m : ℕ) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    (P.trunc m).mass R g ≤ P.mass R g := by sorry

omit [Algebra ℂ A] in
theorem mass_series (P : Packet A) (m : ℕ) (z : ℂ) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    (P.series m z).mass R g ≤ Real.exp (‖z‖ * P.mass R g) := by sorry

omit [Algebra ℂ A] in
theorem mass_turn (m : ℕ) (z : ℂ) (P T : Packet A)
    {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    (turn m z P T).mass R g ≤ T.mass R g * Real.exp (2 * ‖z‖ * P.mass R g) := by sorry

def afterC (m : ℕ) (z : ℂ) (P C : Packet A) : Packet A :=
  turn m (-z) (P.add C) C

def afterT (m : ℕ) (z : ℂ) (P C T : Packet A) : Packet A :=
  turn m (-z) (P.add C) (turn m z P T)

omit [Algebra ℂ A] in
theorem growth (m : ℕ) (z : ℂ) (P C T : Packet A)
    {R g v : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g)
    (hp : P.mass R g ≤ v) (hc : C.mass R g ≤ v) (ht : T.mass R g ≤ g * v) :
    (afterC m z P C).mass R g ≤ v * Real.exp (6 * ‖z‖ * v) ∧
    (afterT m z P C T).mass R g ≤ g * v * Real.exp (6 * ‖z‖ * v) := by sorry

omit [Algebra ℂ A] in
theorem growth_trunc (m : ℕ) (z : ℂ) (P C T : Packet A)
    {R g v : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g)
    (hp : P.mass R g ≤ v) (hc : C.mass R g ≤ v) (ht : T.mass R g ≤ g * v) :
    ((afterC m z P C).trunc m).mass R g ≤ v * Real.exp (6 * ‖z‖ * v) ∧
    ((afterT m z P C T).trunc m).mass R g ≤ g * v * Real.exp (6 * ‖z‖ * v) := by sorry

def Order (P : Packet A) (d u : ℕ) : Prop :=
  ∀ i, d ≤ P.deg i ∧ P.openData i = u

omit [Ring A] [Algebra ℂ A] in
theorem atom_order (X : A) (d u : ℕ) : (atom X d u).Order d u := by sorry

omit [Ring A] [Algebra ℂ A] in
theorem Order.add {P Q : Packet A} {d u : ℕ} (h : P.Order d u) (k : Q.Order d u) :
    (P.add Q).Order d u := by sorry

omit [Ring A] [Algebra ℂ A] in
theorem Order.trunc {P : Packet A} {d u : ℕ} (h : P.Order d u) (m : ℕ) :
    (P.trunc m).Order d u := by sorry

omit [Algebra ℂ A] in
theorem Order.times {P Q : Packet A} {d u e w : ℕ} (h : P.Order d u) (k : Q.Order e w) :
    (P.times Q).Order (d+e) (u+w) := by sorry

omit [Algebra ℂ A] in
theorem Order.power {P : Packet A} (h : P.Order 1 0) (n : ℕ) : (P.power n).Order n 0 := by sorry

omit [Algebra ℂ A] in
theorem Order.series {P : Packet A} (h : P.Order 1 0) (m : ℕ) (z : ℂ) :
    (P.series m z).Order 0 0 := by sorry

omit [Algebra ℂ A] in
theorem Order.turn {P T : Packet A} {u : ℕ} (h : P.Order 1 0) (k : T.Order 1 u)
    (m : ℕ) (z : ℂ) : (Packet.turn m z P T).Order 1 u := by sorry

omit [Algebra ℂ A] in
theorem order_preserved {P C T : Packet A} (hp : P.Order 1 0) (hc : C.Order 1 0)
    (ht : T.Order 1 1) (m : ℕ) (z : ℂ) :
    (afterC m z P C).Order 1 0 ∧ (afterT m z P C T).Order 1 1 := by sorry

omit [Ring A] [Algebra ℂ A] in
theorem atom_mass (X : A) (d u : ℕ) (R g : ℝ) :
    (atom X d u).mass R g = R^d * g^u := by sorry

def controlled (v g : ℝ) (z : ℂ) (P C T : A) : Prop :=
  ∀ m, let B := afterC m z (atom P 1 0) (atom C 1 0)
       let D := afterT m z (atom P 1 0) (atom C 1 0) (atom T 1 1)
       B.Order 1 0 ∧ D.Order 1 1 ∧
       B.mass v g ≤ v * Real.exp (6 * ‖z‖ * v) ∧
       D.mass v g ≤ g * v * Real.exp (6 * ‖z‖ * v) ∧
       (B.trunc m).mass v g ≤ v * Real.exp (6 * ‖z‖ * v) ∧
       (D.trunc m).mass v g ≤ g * v * Real.exp (6 * ‖z‖ * v)

omit [Algebra ℂ A] in
theorem control (P C T : A) (z : ℂ) {v g : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) :
    controlled v g z P C T := by sorry

end Packet
namespace Packet
open Filter NormedSpace
open scoped Topology
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem evaluated_limit (z : ℂ) (X : A) :
    Tendsto (fun m => evaluated z m X) atTop (𝓝 (exp (z • X))) := by sorry

theorem afterC_limit (z : ℂ) (P C : Packet A) :
    Tendsto (fun m => (afterC m z P C).value) atTop
      (𝓝 (Flow.turn (-z) (P.value+C.value) C.value)) := by sorry

theorem afterT_limit (z : ℂ) (P C T : Packet A) :
    Tendsto (fun m => (afterT m z P C T).value) atTop
      (𝓝 (Flow.turn (-z) (P.value+C.value) (Flow.turn z P.value T.value))) := by sorry

open scoped Matrix.Norms.Operator
variable {I : Type} [Fintype I] [DecidableEq I]

def realizes (z : ℂ) (P C T : Matrix I I A) (i j : I) (B D : A) : Prop :=
  Tendsto (fun m => (afterC m z (atom P 1 0) (atom C 1 0)).value i j) atTop (𝓝 B) ∧
  Tendsto (fun m => (afterT m z (atom P 1 0) (atom C 1 0) (atom T 1 1)).value i j)
    atTop (𝓝 D)

theorem limit (z : ℂ) (P C T : Matrix I I A) (i j : I) :
    realizes z P C T i j (Flow.turn (-z) (P+C) C i j)
      (Flow.turn (-z) (P+C) (Flow.turn z P T) i j) := by sorry

end Packet
end FourierSchur.ExteriorPowerMoment

end
end

-- Exterior Power Moment Derivative
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The first derivative in each independent time is exactly the coefficient
of the corresponding squarefree monomial. Left multiplication by the true
matrix-unit exponential yields one physical replacement at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Minor
open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator Classical
variable {k r d : ℕ}

def evolve (w : ℂ) (a b : Fin d) (U : Mat d) (t : ℂ) : Mat d :=
  exp (t • w • (Matrix.single a b 1 : Mat d)) * U

theorem initial (w : ℂ) (a b : Fin d) (U : Mat d) : evolve w a b U 0 = U := by sorry

theorem entry_derivative (w : ℂ) (a b : Fin d) (U : Mat d) (i j : Fin d) :
    HasDerivAt (fun t => evolve w a b U t i j) (if i = a then w * U b j else 0) 0 := by sorry

theorem slab_derivative (m : Fin k → Fin r) (c x : Fin k → Fin d)
    (w : ℂ) (a b : Fin d) (U : Mat d) (i j : Fin k) :
    HasDerivAt (fun t => slab m c x (evolve w a b U t) i j)
      (if x i = a then w * slab m c (Function.update x i b) U i j else 0) 0 := by sorry

theorem product_derivative (m : Fin k → Fin r) (c x : Fin k → Fin d)
    (w : ℂ) (a b : Fin d) (U : Mat d) (p : Equiv.Perm (Fin k)) :
    HasDerivAt (fun t => ∏ i, slab m c x (evolve w a b U t) i (p i))
      (∑ i, if x i = a then w * ∏ j, slab m c (Function.update x i b) U j (p j) else 0) 0 := by sorry

theorem det_derivative (m : Fin k → Fin r) (c x : Fin k → Fin d)
    (w : ℂ) (a b : Fin d) (U : Mat d) :
    HasDerivAt (fun t => (slab m c x (evolve w a b U t)).det)
      (w * ∑ i, if x i = a then (slab m c (Function.update x i b) U).det else 0) 0 := by sorry

variable {G : Type} [DecidableEq G]

abbrev Label (G : Type) (d : ℕ) := G × Fin d × Fin d

def vary (w : ℂ) (e : Label G d) (U : G → Mat d) (t : ℂ) : G → Mat d :=
  Function.update U e.1 (evolve w e.2.1 e.2.2 (U e.1) t)

/-- Extract the coefficient linear in each independent time. The first
entry acts on the left of the remaining product, so its variable is
differentiated first. -/
def mixed (w : ℂ) : List (Label G d) → ((G → Mat d) → ℂ) → (G → Mat d) → ℂ
  | [], F => F
  | e::es, F => mixed w es (fun U => deriv (fun t => F (vary w e U t)) 0)

def action (w : ℂ) : List (Label G d × ℂ) → (G → Mat d) → (G → Mat d)
  | [], U => U
  | (e,t)::L, U => vary w e (action w L U) t

def factor (w : ℂ) (g : G) (e : Label G d × ℂ) : Mat d :=
  if g = e.1.1 then exp (e.2 • w • (Matrix.single e.1.2.1 e.1.2.2 1 : Mat d)) else 1

theorem action_product (w : ℂ) (g : G) (L : List (Label G d × ℂ)) (U : G → Mat d) :
    action w L U g = (L.map (factor w g)).prod * U g := by sorry

variable [Fintype G]
abbrev State (G : Type) [Fintype G] [DecidableEq G] (k d : ℕ) :=
  EuclideanSpace ℂ (G × Fin k → Fin d)

def piece (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d) (U : G → Mat d)
    (x : G × Fin k → Fin d) (g : G) : ℂ :=
  s * (slab m a (fun p => x (g,p)) (U g)).det

def prepared (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d) (U : G → Mat d) : State G k d :=
  WithLp.toLp 2 fun x => ∏ g, piece s m a U x g

theorem prepared_apply (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) (x : G × Fin k → Fin d) : prepared s m a U x = ∏ g, piece s m a U x g := by sorry

theorem varied (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) (x : G × Fin k → Fin d) (w : ℂ) (g : G) (u v : Fin d) (t : ℂ) :
    prepared s m a (vary w (g,u,v) U t) x =
      (s * (slab m a (fun p => x (g,p)) (evolve w u v (U g) t)).det) *
        ∏ h ∈ univ.erase g, piece s m a U x h := by sorry

theorem replacement (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) (x : G × Fin k → Fin d) (g : G) (p : Fin k) (v : Fin d) :
    prepared s m a U (Function.update x (g,p) v) =
      (s * (slab m a (Function.update (fun q => x (g,q)) p v) (U g)).det) *
        ∏ h ∈ univ.erase g, piece s m a U x h := by sorry

theorem derivative_coord (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) (x : G × Fin k → Fin d) (w : ℂ) (g : G) (u v : Fin d) :
    HasDerivAt (fun t => prepared s m a (vary w (g,u,v) U t) x)
      (w * ∑ p, if x (g,p) = u then prepared s m a U (Function.update x (g,p) v) else 0) 0 := by sorry

abbrev Operator (G : Type) [Fintype G] [DecidableEq G] (k d : ℕ) :=
  State G k d →L[ℂ] State G k d

def Entries (w : ℂ) (T : Label G d → Operator G k d) : Prop :=
  ∀ (g : G) (i j : Fin d) (F : State G k d) (x : G × Fin k → Fin d),
    T (g,i,j) F x =
      w * ∑ p, if x (g,p) = i then F (Function.update x (g,p) j) else 0

theorem prepared_derivative (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) {w : ℂ} {T : Label G d → Operator G k d} (h : Entries w T)
    (e : Label G d) :
    HasDerivAt (fun t => prepared s m a (vary w e U t)) (T e (prepared s m a U)) 0 := by sorry

theorem mixed_entries (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) {w : ℂ} {T : Label G d → Operator G k d} (h : Entries w T)
    (L : List (Label G d)) (P : State G k d →L[ℂ] ℂ) :
    mixed w L (fun V => P (prepared s m a V)) U =
      P ((L.map T).prod (prepared s m a U)) := by sorry

def character (f : Fin r → Fin d) (U : G → Mat d) : ℂ :=
  ∏ g, (U g |>.submatrix f f).det ^ r

theorem supported_minor (f : Fin r → Fin d) (hf : Function.Injective f)
    (x : Fin (r*r) → Fin d) (U : Mat d)
    (hx : (slab (first r) (f ∘ second r) x 1).det ≠ 0) :
    (slab (first r) (f ∘ second r) x U).det =
      (U.submatrix f f).det ^ r * (slab (first r) (f ∘ second r) x 1).det := by sorry

theorem prepared_character (s : ℂ) (f : Fin r → Fin d) (hf : Function.Injective f)
    (U : G → Mat d) (x : G × Fin (r*r) → Fin d)
    (hx : prepared s (first r) (f ∘ second r) (1 : G → Mat d) x ≠ 0) :
    prepared s (first r) (f ∘ second r) U x =
      character f U * prepared s (first r) (f ∘ second r) (1 : G → Mat d) x := by sorry

theorem character_vacuum (s : ℂ) (f : Fin r → Fin d) (hf : Function.Injective f)
    (U : G → Mat d) :
    let Ω := prepared s (first r) (f ∘ second r) (1 : G → Mat d)
    inner ℂ Ω (prepared s (first r) (f ∘ second r) U) =
      character f U * inner ℂ Ω Ω := by sorry

theorem ordered_determinant (s : ℂ) (f : Fin r → Fin d) (hf : Function.Injective f)
    {w : ℂ} {T : Label G d → Operator G (r*r) d} (h : Entries w T)
    (L : List (Label G d))
    (hn : ‖prepared s (first r) (f ∘ second r) (1 : G → Mat d)‖ ^ 2 = 1) :
    let Ω := prepared s (first r) (f ∘ second r) (1 : G → Mat d)
    mixed w L (character f) 1 = inner ℂ Ω ((L.map T).prod Ω) := by sorry

end FourierSchur.ExteriorPowerMoment.Minor

end
end

-- Alphabet Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Composing two ordered alphabet splits. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.AlphabetJoin
open AlphabetMask Hecke

variable {a b c d f k m n : ℕ}

/-- The residual interval in any cut is an order-preserving translate. -/
theorem translate (C : Cut a b d) : ∃ r : ℕ, ∀ i, (C.r i).val = r + i.val := by sorry

/-- Both stages retain the lower interval or both retain the upper one. -/
def Aligned (C : Cut a b d) (E : Cut c f b) : Prop :=
  ((∀ i j, C.l i < C.r j) ∧ ∀ i j, E.l i < E.r j) ∨
  ((∀ i j, C.r j < C.l i) ∧ ∀ i j, E.r j < E.l i)

def combine (C : Cut a b d) (E : Cut c f b) (h : Aligned C E) : Cut (a+c) f d where
  l := fun i => Sum.elim C.l (C.r ∘ E.l) (finSumFinEquiv.symm i)
  r := C.r ∘ E.r
  hl := by
    intro i j
    obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply]
    intro he
    congr 1
    cases x <;> cases y
    · exact congrArg Sum.inl (C.hl he)
    · exact (C.sep.ne _ _ he).elim
    · exact (C.sep.ne _ _ he.symm).elim
    · exact congrArg Sum.inr (E.hl (C.hr.injective he))
  hr := C.hr.comp E.hr
  sep := by
    rcases h with ⟨hC,hE⟩ | ⟨hC,hE⟩
    · left
      intro i j
      dsimp only
      cases finSumFinEquiv.symm i with
      | inl x => exact hC x _
      | inr y => exact C.hr (hE y j)
    · right
      intro i j
      dsimp only
      cases finSumFinEquiv.symm i with
      | inl x => exact hC x _
      | inr y => exact C.hr (hE y j)
  covers := by
    intro i
    rcases C.covers i with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · left
      exact ⟨finSumFinEquiv (.inl x),by rw [Equiv.symm_apply_apply]; rfl⟩
    · rcases E.covers y with ⟨z,rfl⟩ | ⟨z,rfl⟩
      · left
        exact ⟨finSumFinEquiv (.inr z),by rw [Equiv.symm_apply_apply]; rfl⟩
      · exact Or.inr ⟨z,rfl⟩

def fused (u : Mask k a m) (v : Mask m c n) : Fin k → Fin (a+c) ⊕ Fin n :=
  fun i => match u.val i with
    | .inl x => .inl (Fin.castAdd c x)
    | .inr p => match v.val p with
      | .inl y => .inl (Fin.natAdd a y)
      | .inr q => .inr q

theorem fused_slot (u : Mask k a m) (v : Mask m c n) (i : Fin k) (p : Fin n)
    (hi : fused u v i = .inr p) :
    ∃ j, u.val i = .inr j ∧ v.val j = .inr p := by sorry

def fuse (u : Mask k a m) (v : Mask m c n) : Mask k (a+c) n :=
  ⟨fused u v, by
    constructor
    · intro i j p q hij hi hj
      obtain ⟨x,hx,hp⟩ := fused_slot u v i p hi
      obtain ⟨y,hy,hq⟩ := fused_slot u v j q hj
      exact v.property.ordered (u.property.ordered hij hx hy) hp hq
    · intro p
      obtain ⟨j,hj⟩ := v.property.full p
      obtain ⟨i,hi⟩ := u.property.full j
      exact ⟨i,by simp [fused,hi,hj]⟩⟩

theorem fill_fuse (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (u : Mask k a m) (v : Mask m c n) (w : Word n f) :
    fill (combine C E h).l (combine C E h).r (fuse u v).val w =
      fill C.l C.r u.val (fill E.l E.r v.val w) := by sorry

def combineTag (z : Tag k a) (y : Tag z.1.val c) : Tag k (a+c) :=
  ⟨⟨y.1.val, by have := y.1.isLt; have := z.1.isLt; omega⟩,
    fuse z.2.1 y.2.1, fuse z.2.2 y.2.2⟩

theorem merge_fuse (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (z : Tag k a) (y : Tag z.1.val c) (w : Pair y.1.val f) :
    mergePair (combine C E h) ⟨combineTag z y,w⟩ =
      mergePair C ⟨z,mergePair E ⟨y,w⟩⟩ := by sorry

end FourierSchur.AlphabetJoin

end
end

-- SK Embed Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.6. Transport a one-qubit special unitary to an ordered pair in an
arbitrary orthonormal basis, acting as the identity on all other coordinates. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SKEmbedPair
open Model

variable {n m : ℕ}

/-- The positive phase is assigned to the true bit in the two-dimensional calculation. -/
def pair (i j : Fin m) (r : Bits 1) : Fin m := if r 0 then i else j

theorem pair_injective (i j : Fin m) (hij : i ≠ j) : Function.Injective (pair i j) := by sorry

abbrev Other (i j : Fin m) := ↥(Set.range (pair i j))ᶜ
abbrev Tail (i j : Fin m) := EuclideanSpace ℂ (Other i j)
abbrev Blocks (i j : Fin m) := WithLp 2 (Space 1 × Tail i j)

theorem other_ne (i j : Fin m) (r : Other i j) : r.val ≠ i ∧ r.val ≠ j := by sorry

def place (i j : Fin m) (hij : i ≠ j) : Bits 1 ⊕ Other i j ≃ Fin m :=
  ((Equiv.ofInjective _ (pair_injective i j hij)).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

def splitPair (b : OrthonormalBasis (Fin m) ℂ (Space n)) (i j : Fin m) (hij : i ≠ j) :
    Space n ≃ₗᵢ[ℂ] Blocks i j :=
  b.repr.trans <| (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (place i j hij).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℂ))

theorem split_pair (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (x : Space n) (r : Bits 1) :
    (splitPair b i j hij x).fst r = b.repr x (pair i j r) := by sorry

theorem split_other (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (x : Space n) (r : Other i j) :
    (splitPair b i j hij x).snd r = b.repr x r.val := by sorry

def lift (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) : UnitaryOn n :=
  let S := splitPair b i j hij
  S.trans ((LinearIsometryEquiv.withLpProdCongr 2 A
    (LinearIsometryEquiv.refl ℂ (Tail i j))).trans S.symm)

theorem split_lift (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) (x : Space n) :
    splitPair b i j hij (lift b i j hij A x) =
      WithLp.toLp 2 (A (splitPair b i j hij x).fst, (splitPair b i j hij x).snd) := by sorry

theorem lift_symm (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) :
    (lift b i j hij A).symm = lift b i j hij A.symm := by sorry

theorem det_lift (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) :
    LinearMap.det (lift b i j hij A).toLinearEquiv.toLinearMap =
      LinearMap.det A.toLinearEquiv.toLinearMap := by sorry

def oneDiag (z : ℂ) : Space 1 →ₗ[ℂ] Space 1 where
  toFun x := WithLp.toLp 2 (fun r : Bits 1 => (if r 0 then z else z⁻¹) * x r)
  map_add' x y := by
    ext r
    exact mul_add _ (x r) (y r)
  map_smul' c x := by
    ext r
    exact mul_left_comm _ c (x r)

def target (b : OrthonormalBasis (Fin m) ℂ (Space n)) (i j : Fin m)
    (z : ℂ) (x : Space n) : Space n :=
  b.repr.symm (WithLp.toLp 2 (fun k : Fin m =>
    (if k = i then z else if k = j then z⁻¹ else 1) * b.repr x k))

theorem split_target (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (z : ℂ) (x : Space n) :
    splitPair b i j hij (target b i j z x) =
      WithLp.toLp 2 (oneDiag z (splitPair b i j hij x).fst,(splitPair b i j hij x).snd) := by sorry

theorem diff_norm (i j : Fin m) (x y : Space 1) (w : Tail i j) :
    ‖WithLp.toLp 2 (x,w) - WithLp.toLp 2 (y,w)‖ = ‖x - y‖ := by sorry

theorem unit_ball (f : Space 1 →ₗ[ℂ] Space 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ x, ‖x‖ = 1 → ‖f x‖ ≤ ε) (y : Space 1) (hy : ‖y‖ ≤ 1) :
    ‖f y‖ ≤ ε := by sorry

theorem diff_norm_self (i j : Fin m) (v : Blocks i j) (x : Space 1) :
    ‖WithLp.toLp 2 (x,v.snd) - v‖ = ‖x - v.fst‖ := by sorry

theorem close_ball (A : UnitaryOn 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ x, ‖x‖ = 1 → ‖A x - x‖ ≤ ε)
    (y : Space 1) (hy : ‖y‖ ≤ 1) :
    ‖A y - y‖ ≤ ε := by sorry

theorem lift_close (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ x, ‖x‖ = 1 → ‖A x - x‖ ≤ ε) (y : Space n) (hy : ‖y‖ = 1) :
    ‖lift b i j hij A y - y‖ ≤ ε := by sorry

set_option maxHeartbeats 600000 in
theorem lift_commutator (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A B : UnitaryOn 1) (z : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, ‖x‖ = 1 →
      ‖A (B (A.symm (B.symm x))) - oneDiag z x‖ ≤ ε) (y : Space n) (hy : ‖y‖ = 1) :
    ‖lift b i j hij A (lift b i j hij B
      ((lift b i j hij A).symm ((lift b i j hij B).symm y))) - target b i j z y‖ ≤ ε := by sorry

end FourierSchur.SKEmbedPair

end
end

-- SK Two Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A two-dimensional family of special unitaries

With ordered coordinates false, true, the rows are (a,u) and
(-conj u,a) with a the nonnegative square root of 1 - |u|².
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKTwoRotation
open Model
open scoped ComplexConjugate

def lo : Bits 1 := fun _ => false
def hi : Bits 1 := fun _ => true

theorem lo_ne_hi : lo ≠ hi := by sorry

theorem bit_cases (i : Bits 1) : i = lo ∨ i = hi := by sorry

def index : Fin 2 ≃ Bits 1 where
  toFun i := if i = 0 then lo else hi
  invFun i := if i 0 then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases bit_cases i with rfl|rfl <;> rfl

theorem sum_bits {M : Type} [AddCommMonoid M] (f : Bits 1 → M) :
    ∑ i, f i = f lo + f hi := by sorry

theorem inner_coords (x y : Space 1) :
    inner ℂ x y = y lo * conj (x lo) + y hi * conj (x hi) := by sorry

theorem bound_coords (x : Space 1) (r : ℝ) (hr : 0 ≤ r)
    (hl : ‖x lo‖ ≤ r) (hh : ‖x hi‖ ≤ r) : ‖x‖ ≤ 2*r := by sorry

theorem norm_coord (x : Space 1) (hx : ‖x‖ = 1) (i : Bits 1) : ‖x i‖ ≤ 1 := by sorry

/-- The diagonal part of the rotation. -/
def cosine (u : ℂ) : ℝ := Real.sqrt (1 - ‖u‖^2)

theorem cosine_identity (u : ℂ) (hu : ‖u‖ ≤ 1) :
    (cosine u : ℂ)^2 + u * conj u = 1 := by sorry

theorem cosine_error (u : ℂ) (hu : ‖u‖ ≤ 1) : |cosine u - 1| ≤ ‖u‖ := by sorry

def linear (u : ℂ) : Space 1 →ₗ[ℂ] Space 1 where
  toFun x := WithLp.toLp 2 (fun i : Bits 1 =>
    if i 0 then -conj u * x lo + (cosine u : ℂ) * x hi
    else (cosine u : ℂ) * x lo + u * x hi)
  map_add' x y := by
    apply PiLp.ext
    intro i
    rcases bit_cases i with rfl|rfl <;>
      simp [lo,hi,PiLp.add_apply] <;> ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    rcases bit_cases i with rfl|rfl <;>
      simp [lo,hi,PiLp.smul_apply] <;> ring

theorem linear_lo (u : ℂ) (x : Space 1) :
    linear u x lo = (cosine u : ℂ) * x lo + u * x hi := by sorry

theorem linear_hi (u : ℂ) (x : Space 1) :
    linear u x hi = -conj u * x lo + (cosine u : ℂ) * x hi := by sorry

theorem linear_inner (u : ℂ) (hu : ‖u‖ ≤ 1) (x y : Space 1) :
    inner ℂ (linear u x) (linear u y) = inner ℂ x y := by sorry

def rotation (u : ℂ) (hu : ‖u‖ ≤ 1) : UnitaryOn 1 :=
  ((linear u).isometryOfInner (linear_inner u hu)).toLinearIsometryEquiv rfl

theorem rotation_lo (u : ℂ) (hu : ‖u‖ ≤ 1) (x : Space 1) :
    rotation u hu x lo = (cosine u : ℂ) * x lo + u * x hi := by sorry

theorem rotation_hi (u : ℂ) (hu : ‖u‖ ≤ 1) (x : Space 1) :
    rotation u hu x hi = -conj u * x lo + (cosine u : ℂ) * x hi := by sorry

theorem rotation_det (u : ℂ) (hu : ‖u‖ ≤ 1) :
    LinearMap.det (rotation u hu).toLinearEquiv.toLinearMap = 1 := by sorry

theorem rotation_move (u : ℂ) (hu : ‖u‖ ≤ 1) (x : Space 1) (hx : ‖x‖ = 1) :
    ‖rotation u hu x - x‖ ≤ 4 * ‖u‖ := by sorry

end FourierSchur.SKTwoRotation

end
end

-- TM Letter Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! For each fixed local register, all placements of the finitely many
library generators still form a finite set. The resulting enumeration
includes the actual layout, hence distinguishes even inactive-wire orders. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMLetter
open Library

structure Letter (G : Alphabet) (n : ℕ) where
  g : Model.Gate n
  mem : g.U ∈ G g.active

variable {G : Alphabet} {n : ℕ}

abbrev Arity := {k : Fin 3 // k.val = 1 ∨ k.val = 2}

abbrev Choices (G : Alphabet) (n : ℕ) :=
  Σ k : Arity, Σ i : Fin (n+1), Model.Layout n k.val.val i.val × ↥(G k.val.val)

def letter (z : Choices G n) : Letter G n :=
  ⟨⟨z.1.val.val,z.1.property,z.2.1.val,z.2.2.1,z.2.2.2.val⟩,z.2.2.2.property⟩

theorem letter_surjective (G : Alphabet) (n : ℕ) :
    Function.Surjective (letter (G := G) (n := n)) := by sorry

instance : Finite (Letter G n) :=
  Finite.of_surjective letter (letter_surjective G n)

def index (a : Letter G n) : ℕ := (Finite.equivFin (Letter G n) a).val

theorem index_lt (a : Letter G n) : index a < Nat.card (Letter G n) := by sorry

theorem index_injective (G : Alphabet) (n : ℕ) :
    Function.Injective (index (G := G) (n := n)) := by sorry

def dagger (hc : Closed G) (a : Letter G n) : Letter G n :=
  ⟨a.g.dagger,hc _ _ a.mem⟩

theorem dagger_g (hc : Closed G) (a : Letter G n) : (dagger hc a).g = a.g.dagger := by sorry

theorem dagger_dagger (hc : Closed G) (a : Letter G n) : dagger hc (dagger hc a) = a := by sorry

theorem allowed (l : List (Letter G n)) : Allowed G (l.map Letter.g) := by sorry

theorem of_allowed (C : Model.Circuit n) (hC : Allowed G C) :
    ∃ l : List (Letter G n), l.map Letter.g = C := by sorry

theorem dagger_list (hc : Closed G) (l : List (Letter G n)) :
    (l.reverse.map (dagger hc)).map Letter.g = Model.dagger (l.map Letter.g) := by sorry

end FourierSchur.TMLetter

end
end

-- Bennett
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.1. Physical implementation, including work registers, phases and
arbitrary superpositions. Program size counts input and output wires.
The universal Boolean basis consists of binary NAND and constants. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler
namespace FourierSchur.Bennett

variable {n m t u w : ℕ}

/-- This discharges every primitive used by the compiler, at any width. -/
theorem physical_library (w : ℕ) : Library w := by sorry

/-- The input and output can lie at arbitrary addresses. Unused wires,
including initialized and uninitialized spectator wires, are restored. -/
theorem compile_at (p : Program n m t) (a : Wires n w) (b : Wires m w) (h : Wires t w)
    (hb : Function.Injective b) (hh : Function.Injective h)
    (hab : Apart a b) (hah : Apart a h) (hbh : Apart b h) :
    ∃ c : Circuit w, c.length ≤ 12*t + m ∧ XorSpec p.eval a b h c := by sorry

/-- Each classical output step copies one bit. Each NAND costs at most six
gates in each direction, including both control restorations. -/
theorem xor_exact (p : Program n m t) :
    ∃ c : Circuit (n+m+t), c.length ≤ 12*t + m ∧ Exact c (xorPerm p.eval) := by sorry

theorem xor_on_registers (p : Program n m t) :
    ∃ c : Circuit (n+m+t), c.length ≤ 12*t + m ∧
      ∀ (x : Bits n) (y : Bits m),
        run c (ket (join (join x y) (zeros t))) =
        ket (join (join x (fun i => y i ^^ p.eval x i)) (zeros t)) := by sorry

/-- Both directions on the whole Hilbert space of logical inputs. -/
def BothWays (c : Circuit (n+t)) (f : Equiv.Perm (Bits n)) : Prop :=
  ∀ ψ : Space n,
    run c (clean n t ψ) = clean n t (quantum f ψ) ∧
    run (dagger c) (clean n t ψ) = clean n t (quantum f.symm ψ)

theorem both_of_exact {c : Circuit (n+t)} {f : Equiv.Perm (Bits n)}
    (h : Exact c f) : BothWays c f := by sorry

/-- A.1, first assertion. With at most T input wires, output wires and
gates in total, the reversible circuit has at most 12T elementary gates. -/
theorem reversible_evaluation (p : Program n m t) (T : ℕ) (hT : n+m+t ≤ T) :
    ∃ c : Circuit (n+m+t), c.length ≤ 12*T ∧ (dagger c).length ≤ 12*T ∧
      BothWays c (xorPerm p.eval) ∧
      ∀ C : Submodule ℂ (Space (n+m)),
        CleanImplements c C ((quantum (xorPerm p.eval)).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by sorry

theorem in_place_exact (f : Equiv.Perm (Bits n)) (p : Program n n t) (q : Program n n u)
    (hp : ∀ x, p.eval x = f x) (hq : ∀ y, q.eval y = f.symm y) :
    ∃ c : Circuit (n+(n+(t+u))), c.length ≤ 12*(t+u) + 4*n ∧ Exact c f := by sorry

/-- A.1, second assertion. Only one n-bit data register remains occupied.
The input may be entangled across arbitrarily many computational basis states. -/
theorem bijective_evaluation (f : Equiv.Perm (Bits n)) (p : Program n n t)
    (q : Program n n u) (hp : ∀ x, p.eval x = f x) (hq : ∀ y, q.eval y = f.symm y)
    (T : ℕ) (ht : n+n+t ≤ T) (hu : n+n+u ≤ T) :
    ∃ c : Circuit (n+(n+(t+u))), c.length ≤ 24*T ∧ (dagger c).length ≤ 24*T ∧
      BothWays c f ∧
      ∀ C : Submodule ℂ (Space n),
        CleanImplements c C ((quantum f).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by sorry

end FourierSchur.Bennett

end
end
