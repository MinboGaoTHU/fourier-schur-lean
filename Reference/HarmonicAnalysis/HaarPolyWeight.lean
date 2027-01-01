import Reference.HarmonicAnalysis.HaarGramBound
import Reference.HarmonicAnalysis.Oscillator
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Reference.HarmonicAnalysis.HaarBound
set_option Elab.async true

-- Haar Poly Weight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Initial coefficient and truncation estimates for the full syntax -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.HaarLoops
open Haar Finset
open scoped Classical
variable {g r k l m : ℕ} {dual : Bool} {I : Type*} [Fintype I]

structure Formula (dual : Bool) (k l g r : ℕ) where
  degree : ℕ
  exposed : ℕ
  M : Form k l g r
  valid : Product dual degree exposed M

namespace Formula

def weight (P : Formula dual k l g r) (R : ℝ) : ℝ :=
  R ^ P.degree * (g:ℝ)^P.exposed

def times (P Q : Formula dual k l g r) : Formula dual k l g r :=
  ⟨P.degree+Q.degree,P.exposed+Q.exposed,P.M*Q.M,P.valid.mul Q.valid⟩

theorem times_weight (P Q : Formula dual k l g r) (R : ℝ) :
    (P.times Q).weight R = P.weight R * Q.weight R := by sorry

def pin (P : Formula dual k l g r) (h : P.exposed ≤ 1) : Formula dual k l g r :=
  ⟨P.degree,0,pinchForm P.M,P.valid.pinch h⟩

theorem pin_weight (P : Formula dual k l g r) (h : P.exposed = 1) (R : ℝ) :
    P.weight R = g * (P.pin h.le).weight R := by sorry

def mass (P : I → Formula dual k l g r) (z : I → ℂ) (R : ℝ) :=
  ∑ i, ‖z i‖ * (P i).weight R

variable [NeZero g] [NeZero r] {D : Design (g*r)} {ψ : States k l g r}
  (P : I → Formula dual k l g r) (z : I → ℂ)

theorem initial_trace (hR : FullRegime m D) (hd : ∀ i, (P i).degree ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hψ : ‖ψ‖ = 1) :
    ‖∑ i, z i • evaluatedTrace dual D ψ (P i).M‖ ≤
      2*((g*r:ℕ):ℝ) * mass P z (fullRadius m) := by sorry

theorem initial_defect (hR : FullRegime m D) (hd : ∀ i, (P i).degree ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hψ : ‖ψ‖ = 1)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hr : fullRadius m ≤ ρ) :
    ρ^m * ‖(∑ i, z i • evaluate dual D ψ (P i).M) -
      (∑ i, if (P i).degree ≤ m then z i • evaluate dual D ψ (P i).M else 0)‖ ≤
      Real.sqrt (2 * ((g*r:ℕ):ℝ)) * mass P z (ρ^2) := by sorry

end Formula
end FourierSchur.HaarLoops

end
end

-- Fock Unitary Pulse Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (7.4) and Appendix H.3. Genuine pulse groups

The data and the infinitely many occupation levels are combined in the
completion of the finite-occupation tensor product. Both signs are
explicit in the respective skew generators.
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace FourierSchur.HaarPulse
open FockUnitary HaarLoops HaarQuadrature HaarTrace Finset
attribute [local instance 9000] space_complete
variable {g r : ℕ}

theorem field_adj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (q : Bool) (c : Mode g r → ℂ) (i j : Letter g r) (x y : Domain E g r) :
    ⟪field r q c src dst (fockMap E g r) i j x,y⟫_ℂ =
      ⟪x,field r q c src dst (fockMap E g r) j i y⟫_ℂ := by sorry

namespace Pulse

abbrev W (k l g r : ℕ) := (family k l g r).V
abbrev ZSpace (k l g r : ℕ) := Multi (Alphabet g r) (W k l g r)

variable (p : Pulse g r) (k l : ℕ)

theorem Z_adj (i j : Letter g r) (x y : D k l g r) :
    ⟪p.Z k l i j x,y⟫_ℂ = ⟪x,p.Z k l j i y⟫_ℂ := by sorry

def hOp : (family k l g r).poly := (-Complex.I) • (p.H_ready k l).op
def zOp (i j : Alphabet g r) : (family k l g r).poly :=
  Complex.I • (p.Z_ready k l (letterIndex i) (letterIndex j)).op

theorem hOp_ready : (family k l g r).Ready (p.hOp k l).val := by sorry

theorem zOp_ready (i j : Alphabet g r) : (family k l g r).Ready (p.zOp k l i j).val := by sorry

theorem hOp_skew (x y : D k l g r) :
    ⟪(p.hOp k l).val x,y⟫_ℂ = -⟪x,(p.hOp k l).val y⟫_ℂ := by sorry

theorem zOp_skew (i j : Alphabet g r) (x y : D k l g r) :
    ⟪(p.zOp k l i j).val x,y⟫_ℂ = -⟪x,(p.zOp k l j i).val y⟫_ℂ := by sorry

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Expand Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. Matrix coordinates of the pulse and its data derivative

The alphabet equivalence accounts for both numerical conjugations.
The two field orientations are summed separately over the physical
modes. For the inactive word, the commutator vanishes even when the
other word is represented contragrediently.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse HaarTrace Finset
open scoped Classical

variable {g r k l : ℕ}

theorem field_coordinate (k l : ℕ) (A : Fock.Op (Joint g r)) :
    applyPair (1 : Op (States k l g r)) A = fockMap (States k l g r) g r A := by sorry

theorem hit (t h : Bool) (x y : Alphabet g r) (m : Mode g r) :
    ((letterIndex x = (if t then dst m else src m) ∧
      letterIndex y = (if t then src m else dst m)) ∧ m.1 = h) ↔
    ((blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1) ∧
      m = HaarQuadrature.mode h t y.2.1 x.2.2 y.2.2) := by sorry

theorem sparse_field (k l : ℕ) (q t h : Bool) (z : ℂ) (x y : Alphabet g r) :
    (∑ m : Mode g r, if letterIndex x = (if t then dst m else src m) ∧
        letterIndex y = (if t then src m else dst m) then
      HaarPulse.select h z m • fockMap (States k l g r) g r (HaarQuadrature.entry r q t m)
      else 0) = z • fieldForm k l g r q t h x y := by sorry

theorem Z_eq (k l : ℕ) (p : Pulse g r) :
    Z k l p = p.phase • fieldForm k l g r p.momentum false p.array +
      star p.phase • fieldForm k l g r p.momentum true p.array := by sorry

abbrev Rows (k l g r : ℕ) := Letter g r → Letter g r → Module.End ℂ (Register k l g r)

def base (k l g r : ℕ) (dual w : Bool) : Rows k l g r :=
  units g r (collective k l g r dual w)

theorem data_as_lift (k l g r : ℕ) (dual w : Bool) :
    dataForm k l g r dual w = lift k l (T r (base k l g r dual w)) := by sorry

def scalarBlock (k l : ℕ) (A : Letter g r → Letter g r → ℂ) : Form k l g r :=
  Matrix.of fun i j => A (letterIndex i) (letterIndex j) • 1

theorem sandwich (A B : Letter g r → Letter g r → ℂ) (X : Rows k l g r)
    (i j : Alphabet g r) :
    (scalarBlock k l A * lift k l X * scalarBlock k l B) i j =
      ∑ x, ∑ y, A (letterIndex i) x • B y (letterIndex j) • X x y := by sorry

theorem T'_eq (k l : ℕ) (p : Pulse g r) :
    T' k l p = U k l p * dataForm k l g r p.dual p.which * V k l p := by sorry

theorem W_eq (k l : ℕ) (p : Pulse g r) :
    W k l p = V k l p * Z k l p * U k l p := by sorry

theorem lift_compose (A B : Rows k l g r) :
    lift k l (Collective.compose A B) = lift k l A * lift k l B := by sorry

theorem base_independent (k l g r : ℕ) (dual a b : Bool) (hab : a ≠ b) :
    Collective.Independent (base k l g r dual a) (base k l g r dual b) := by sorry

theorem pullback_independent (k l : ℕ) (p : Pulse g r) (w : Bool) :
    Collective.Independent (base k l g r p.dual w) (pullback p.change (p.Z k l)) := by sorry

theorem data_derivative (k l : ℕ) (p : Pulse g r) (w : Bool) :
    ad (p.H k l) (dataForm k l g r p.dual w) =
      if w = p.which then dataForm k l g r p.dual w * W k l p -
        W k l p * dataForm k l g r p.dual w else 0 := by sorry

end FourierSchur.HaarExpand

end
end

-- Haar Expand Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. The pinched, set-projected commutator of a field matrix -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarExpand
open Haar HaarLoops HaarTrace HaarPulse HaarQuadrature Collective
open scoped Classical Matrix.Norms.L2Operator
variable {k l g r : ℕ}

/-- The allowed numerical matrix projecting onto set s. -/
def setProj (g r : ℕ) (s : Fin 2) : Numerical g r where
  next := 1
  A i := if i = s then 1 else 0
  B _ := 1
  ha i := by
    split
    · exact (Numerical.unit g r).ha i
    · intro v
      simpa [mix,energy] using energy_nonneg v
  hb i := (Numerical.unit g r).hb i

theorem setProj_lift (s : Fin 2) :
    (setProj g r s).lift k l = Matrix.diagonal (fun i : Alphabet g r => if i.1 = s then 1 else 0) := by sorry

def rowSet (t : Bool) : Fin 2 := if t then 0 else 1

def colSet (t : Bool) : Fin 2 := if t then 1 else 0

theorem compressed_entry (t : Bool) (M : Form k l g r) (x y : Alphabet g r) :
    ((setProj g r (rowSet t)).lift k l * pinchForm M * (setProj g r (colSet t)).lift k l) x y =
      if blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1 then M x y else 0 := by sorry

set_option maxHeartbeats 850000

/-- Oriented coordinates and coefficient of the field commutator in (H.3). -/
theorem field_derivative_exact (k l : ℕ) (p : Pulse g r) (q t h : Bool) :
    ad (p.H k l) (fieldForm k l g r q t h) =
      fieldCoeff p q t h • ((setProj g r (rowSet t)).lift k l * pinchForm (T' k l p) *
        (setProj g r (colSet t)).lift k l) := by sorry

/-- A field derivative contributes at most one pinched data term. -/
theorem field_derivative (k l : ℕ) (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1) (q t h : Bool) :
    ∃ (c : ℂ) (A B : Numerical g r), ‖c‖ ≤ 1 ∧
      ad (p.H k l) (fieldForm k l g r q t h) =
        c • (A.lift k l * pinchForm (T' k l p) * B.lift k l) := by sorry

/-- The positions of the pulse, and both quadratures of the inactive
array, are stationary in this commutator. -/
theorem field_stationary (k l : ℕ) (p : Pulse g r) (q t h : Bool)
    (hfixed : p.momentum = q ∨ h ≠ p.array) :
    ad (p.H k l) (fieldForm k l g r q t h) = 0 := by sorry

/-- Heisenberg generator of the conjugate field, with signs as in (H.3). -/
theorem field_conjugate (k l : ℕ) (p : Pulse g r) (t : Bool) :
    Complex.I • ad (p.H k l) (fieldForm k l g r (!p.momentum) t p.array) =
      (if p.momentum then (if t then p.phase else star p.phase)
       else -(if t then p.phase else star p.phase)) •
       ((setProj g r (rowSet t)).lift k l * pinchForm (T' k l p) *
        (setProj g r (colSet t)).lift k l) := by sorry

end FourierSchur.HaarExpand

end
end

-- Haar Expand Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. Finite expansions in the admissible matrix products

The coefficients are estimated in absolute sum. The degree and the
number of exposed data factors are certified separately for every
summand. Different summands may have different expansion lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops Finset
open scoped Classical
variable {k l g r d u n v : ℕ} {dual : Bool} {A B : ℝ}
  {X Y : Form k l g r}

/-- Charging each summand at least one gives a simultaneous estimate
of the number of summands and of the absolute coefficient sum. -/
def charge (c : ℂ) : ℝ := max 1 ‖c‖

theorem charge_one : charge 1 = 1 := by sorry

theorem charge_nonneg (c : ℂ) : 0 ≤ charge c := by sorry

theorem charge_mul (c z : ℂ) : charge (c*z) ≤ charge c * charge z := by sorry

def Expanded (dual : Bool) (d u : ℕ) (B : ℝ) (X : Form k l g r) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
    X = ∑ i, z i • (P i).M ∧ (∑ i, charge (z i)) ≤ B ∧
    ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u

namespace Expanded

theorem single (h : Product dual d u X) : Expanded dual d u 1 X := by sorry

theorem zero (h : 0 ≤ B) : Expanded dual d u B (0 : Form k l g r) := by sorry

theorem mono (h : Expanded dual d u A X) (hd : d ≤ n) (hu : u ≤ v) (ha : A ≤ B) :
    Expanded dual n v B X := by sorry

theorem add (hx : Expanded dual d u A X) (hy : Expanded dual d u B Y) :
    Expanded dual d u (A+B) (X+Y) := by sorry

theorem smul (hx : Expanded dual d u A X) (c : ℂ) :
    Expanded dual d u (charge c*A) (c • X) := by sorry

theorem sub (hx : Expanded dual d u A X) (hy : Expanded dual d u B Y) :
    Expanded dual d u (A+B) (X-Y) := by sorry

theorem mul (hx : Expanded dual d u A X) (hy : Expanded dual n v B Y) :
    Expanded dual (d+n) (u+v) (A*B) (X*Y) := by sorry

theorem pin (hx : Expanded dual d u A X) (hu : u ≤ 1) :
    Expanded dual d 0 A (pinchForm X) := by sorry

theorem power (hx : Expanded dual d 0 A X) (m : ℕ) :
    Expanded dual (d*m) 0 (A^m) (X^m) := by sorry

theorem bind (hx : Expanded dual d u A X) (f : Form k l g r →ₗ[ℂ] Form k l g r)
    (hB : 0 ≤ B)
    (h : ∀ P : Formula dual k l g r, P.degree ≤ d → P.exposed ≤ u →
      Expanded dual n v B (f P.M)) : Expanded dual n v (A*B) (f X) := by sorry

end Expanded
end FourierSchur.HaarExpand

end

/-! # Lemma 7.4. Differentiating products on the invariant domain

The Leibniz rule pays four units of coefficient mass per nonnumerical
factor. The pinching rule resets exposure and does not change the
absolute coefficient sum. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse Finset
open Collective (bracket)
open scoped Classical
variable {k l g r d u : ℕ} {dual : Bool} {A : ℝ} {X : Form k l g r}
  {H Y : Module.End ℂ (Register k l g r)}

structure Allowed (dual : Bool) (p : Pulse g r) : Prop where
  common : p.dual = dual
  phase : ‖p.phase‖ ≤ 1
  numerical : ∃ N : Numerical g r,
    ∀ i j, p.change.val (letterIndex i) (letterIndex j) = N.matrix i j

theorem Allowed.nums {p : Pulse g r} (h : Allowed dual p) (k l : ℕ) :
    Product dual 0 0 (U k l p) ∧ Product dual 0 0 (V k l p) := by sorry

def adMap (H : Module.End ℂ (Register k l g r)) :
    Form k l g r →ₗ[ℂ] Form k l g r where
  toFun := ad H
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    simp only [ad,Matrix.add_apply,Matrix.of_apply,bracket,mul_add,add_mul]
    abel
  map_smul' c X := by
    apply Matrix.ext
    intro i j
    simp only [ad,Matrix.smul_apply,Matrix.of_apply,bracket,smul_mul_assoc,
      mul_smul_comm,smul_sub,RingHom.id_apply]

theorem ad_numerical (H : Module.End ℂ (Register k l g r)) (N : Numerical g r) :
    ad H (N.lift k l) = 0 := by sorry

theorem ad_mul (H : Module.End ℂ (Register k l g r)) (X Y : Form k l g r) :
    ad H (X*Y) = ad H X * Y + X * ad H Y := by sorry

theorem ad_pinch (H : Module.End ℂ (Register k l g r)) (X : Form k l g r) :
    ad H (pinchForm X) = pinchForm (ad H X) := by sorry

theorem ad_trace (H : Module.End ℂ (Register k l g r)) (X : Form k l g r) :
    bracket H X.trace = (ad H X).trace := by sorry

theorem H_trace [NeZero r] (k l : ℕ) (p : Pulse g r) :
    p.H k l = (r:ℂ) • (dataForm k l g r p.dual p.which * W k l p).trace := by sorry

theorem pinch_power (X : Form k l g r) (n : ℕ) :
    pinchForm ((pinchForm X)^n) = (pinchForm X)^n := by sorry

theorem pinch_trace (X Y : Form k l g r) :
    (pinchForm X * Y).trace = (X * pinchForm Y).trace := by sorry

theorem reduce_trace (X : Form k l g r) (n : ℕ) :
    ((pinchForm X)^(n+1)).trace = (X * (pinchForm X)^n).trace := by sorry

structure Rules (dual : Bool) (H : Module.End ℂ (Register k l g r)) : Prop where
  data : ∀ w, Expanded dual 2 1 4 (ad H (dataForm k l g r dual w))
  field : ∀ q t h, Expanded dual 2 0 4 (ad H (fieldForm k l g r q t h))

theorem Rules.product (hr : Rules dual H) (hx : Product dual d u X) :
    Expanded dual (d+1) u (4*d) (ad H X) := by sorry

theorem Rules.derive (hr : Rules dual H) (hx : Expanded dual d u A X) :
    Expanded dual (d+1) u (A*(4*d)) (ad H X) := by sorry

def Traces (dual : Bool) (d u : ℕ) (A : ℝ)
    (Y : Module.End ℂ (Register k l g r)) : Prop :=
  ∃ X, Expanded dual d u A (k:=k) (l:=l) (g:=g) (r:=r) X ∧ Y = X.trace

theorem Traces.derive (hy : Traces dual d u A Y) (hr : Rules dual H) :
    Traces dual (d+1) u (A*(4*d)) (bracket H Y) := by sorry

theorem Traces.cardinal (hy : Traces dual d u A Y) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
      Y = ∑ i, z i • (P i).M.trace ∧ (Fintype.card I:ℝ) ≤ A ∧ (∑ i, ‖z i‖) ≤ A ∧
      ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u := by sorry

theorem Traces.expansion (hy : Traces dual d u A Y) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
      Y = ∑ i, z i • (P i).M.trace ∧ (∑ i, ‖z i‖) ≤ A ∧
      ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u := by sorry

end FourierSchur.HaarExpand

end
end

-- Haar Flow Poly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix H.3. Finite weighted polynomials of matrix expressions

The support is indexed. Repeated occurrences need no decidable equality
on operators and evaluation drops all degrees above the cutoff.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops Finset
open scoped Classical
variable {g r k l m u v d e : ℕ} {dual : Bool}

structure Poly (dual : Bool) (k l g r : ℕ) where
  I : Type
  finite : Fintype I
  c : I → ℂ
  term : I → Formula dual k l g r

attribute [instance] Poly.finite

namespace Poly
variable (P Q S : Poly dual k l g r) (R : ℝ)

abbrev atom (p : Formula dual k l g r) : Poly dual k l g r :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => p⟩

abbrev empty (dual : Bool) (k l g r : ℕ) : Poly dual k l g r :=
  atom ⟨0,0,1,Product.empty dual⟩

abbrev numerical (dual : Bool) (k l : ℕ) (A : Numerical g r) : Poly dual k l g r :=
  atom ⟨0,0,A.lift k l,.numerical A⟩

abbrev times : Poly dual k l g r where
  I := P.I × Q.I
  finite := inferInstance
  c i := P.c i.1 * Q.c i.2
  term i := (P.term i.1).times (Q.term i.2)

abbrev add (P Q : Poly dual k l g r) : Poly dual k l g r where
  I := P.I ⊕ Q.I
  finite := inferInstance
  c := Sum.elim P.c Q.c
  term := Sum.elim P.term Q.term

abbrev scale (z : ℂ) (P : Poly dual k l g r) : Poly dual k l g r :=
  {P with c := fun i => z * P.c i}

abbrev collect {J : Type} [Fintype J] (F : J → Poly dual k l g r) : Poly dual k l g r where
  I := Σ j, (F j).I
  finite := inferInstance
  c i := (F i.1).c i.2
  term i := (F i.1).term i.2

def mass : ℝ := Formula.mass P.term P.c R

def value (m : ℕ) : Form k l g r :=
  ∑ i, if (P.term i).degree ≤ m then P.c i • (P.term i).M else 0

def Order (d u : ℕ) : Prop := ∀ i, d ≤ (P.term i).degree ∧ (P.term i).exposed = u

abbrev pin (h : P.Order d 1) : Poly dual k l g r :=
  {P with term := fun i => (P.term i).pin (h i).2.le}

theorem atom_order (p : Formula dual k l g r) :
    (atom p).Order p.degree p.exposed := by sorry

theorem empty_order : (empty dual k l g r).Order 0 0 := by sorry

theorem numerical_order (A : Numerical g r) :
    (numerical dual k l A).Order 0 0 := by sorry

theorem Order.times {P Q : Poly dual k l g r} (h : P.Order d u) (h' : Q.Order e v) :
    (P.times Q).Order (d+e) (u+v) := by sorry

theorem Order.scale {P : Poly dual k l g r} (h : P.Order d u) (z : ℂ) :
    (scale z P).Order d u := by sorry

theorem Order.add {P Q : Poly dual k l g r} (h : P.Order d u) (h' : Q.Order d u) :
    (P.add Q).Order d u := by sorry

theorem Order.collect {J : Type} [Fintype J] {F : J → Poly dual k l g r}
    (h : ∀ j, (F j).Order d u) : (Poly.collect F).Order d u := by sorry

theorem Order.weaken {P : Poly dual k l g r} (h : P.Order d u) (he : e ≤ d) :
    P.Order e u := by sorry

theorem Order.pin {P : Poly dual k l g r} (h : P.Order d 1) :
    (P.pin h).Order d 0 := by sorry

theorem mass_nonneg (hR : 0 ≤ R) : 0 ≤ P.mass R := by sorry

theorem atom_mass (p : Formula dual k l g r) : (atom p).mass R = p.weight R := by sorry

theorem empty_mass : (empty dual k l g r).mass R = 1 := by sorry

theorem numerical_mass (A : Numerical g r) : (numerical dual k l A).mass R = 1 := by sorry

theorem mass_times : (P.times Q).mass R = P.mass R * Q.mass R := by sorry

theorem mass_add : (P.add Q).mass R = P.mass R + Q.mass R := by sorry

theorem mass_scale (z : ℂ) : (scale z P).mass R = ‖z‖ * P.mass R := by sorry

theorem mass_collect {J : Type} [Fintype J] (F : J → Poly dual k l g r) :
    (collect F).mass R = ∑ j, (F j).mass R := by sorry

theorem mass_pin (h : P.Order d 1) : P.mass R = g * (P.pin h).mass R := by sorry

theorem value_zero (h : P.Order d u) (hd : m < d) : P.value m = 0 := by sorry

theorem value_atom (p : Formula dual k l g r) :
    (atom p).value m = if p.degree ≤ m then p.M else 0 := by sorry

theorem value_empty : (empty dual k l g r).value m = 1 := by sorry

theorem value_add : (P.add Q).value m = P.value m + Q.value m := by sorry

theorem value_scale (z : ℂ) : (scale z P).value m = z • P.value m := by sorry

theorem value_times_add :
    ((P.add Q).times S).value m = (P.times S).value m + (Q.times S).value m := by sorry

theorem value_times_scale (z : ℂ) :
    ((scale z P).times Q).value m = z • (P.times Q).value m := by sorry

theorem value_times_collect {J : Type} [Fintype J] (F : J → Poly dual k l g r) :
    ((collect F).times P).value m = ∑ j, ((F j).times P).value m := by sorry

theorem value_assoc :
    ((P.times Q).times S).value m = (P.times (Q.times S)).value m := by sorry

theorem value_left_empty :
    ((empty dual k l g r).times P).value m = P.value m := by sorry

theorem value_left_numerical (A : Numerical g r) :
    ((numerical dual k l A).times P).value m = A.lift k l * P.value m := by sorry

end Poly
end FourierSchur.HaarFlow

end
end

-- Fock Unitary Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (7.4) and Appendix H.3. Genuine pulse groups

The data and the infinitely many occupation levels are combined in the
completion of the finite-occupation tensor product. Both signs are
explicit in the respective skew generators.
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 165000
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
namespace FourierSchur.HaarPulse
open FockUnitary HaarLoops HaarQuadrature HaarTrace Finset
attribute [local instance 9000] space_complete
abbrev invariantInner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Family E) : InnerProductSpace ℂ F.V := inferInstance

attribute [local instance 9000] invariantInner
variable {g r : ℕ}

namespace Pulse
variable (p : Pulse g r) (k l : ℕ)

def physicalH : Module.End ℂ (W k l g r) := (family k l g r).lift (p.hOp k l)
def physicalZ : Module.End ℂ (ZSpace k l g r) := (family k l g r).matrix (p.zOp k l)

theorem physicalH_eq :
    p.physicalH k l = (-Complex.I) • (family k l g r).lift (p.H_ready k l).op := by sorry

theorem physicalZ_eq :
    p.physicalZ k l = FockUnitary.matrix (fun i j : Alphabet g r =>
      Complex.I • (family k l g r).lift (p.Z_ready k l (letterIndex i) (letterIndex j)).op) := by sorry

def groupH : Flow (E := W k l g r) (p.physicalH k l) :=
  (family k l g r).flow (p.hOp k l) (p.hOp_ready k l) (p.hOp_skew k l)

def groupZ : Flow (E := ZSpace k l g r) (p.physicalZ k l) :=
  (family k l g r).matrixFlow (p.zOp k l) (p.zOp_ready k l) (p.zOp_skew k l)

theorem groupH_post (P : (family k l g r).poly) (x : W k l g r) (t : ℝ) :
    HasDerivAt (fun s => (family k l g r).lift P ((p.groupH k l).U s x))
      ((family k l g r).lift P (p.physicalH k l ((p.groupH k l).U t x))) t := by sorry

theorem groupZ_post (P : (family k l g r).poly) (x : ZSpace k l g r)
    (i : Alphabet g r) (t : ℝ) :
    HasDerivAt (fun s => (family k l g r).lift P ((p.groupZ k l).U s x i))
      ((family k l g r).lift P (p.physicalZ k l ((p.groupZ k l).U t x) i)) t := by sorry

theorem groupH_initial (x : D k l g r) :
    HasDerivAt (fun t => (p.groupH k l).U t ((family k l g r).incl x))
      ((family k l g r).incl ((-Complex.I) • p.H k l x)) 0 := by sorry

theorem W_dense (k l g r : ℕ) : DenseRange (family k l g r).space.subtypeₗᵢ := by sorry

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Dynamics Kernel
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (H.3). Polynomial identities on the common invariant domain -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary HaarLoops HaarPulse Pulse
attribute [local instance 9000] space_complete

abbrev Packet (k l g r : ℕ) := Matrix (Alphabet g r) (Alphabet g r) (family k l g r).poly

variable {g r : ℕ} (k l : ℕ) (p : Pulse g r)

def hPacket : Packet k l g r :=
  Matrix.scalar (Alphabet g r) ((-Complex.I) • (p.H_ready k l).op)
def zPacket : Packet k l g r :=
  Matrix.of fun i j => Complex.I • (p.Z_ready k l (letterIndex i) (letterIndex j)).op
def tPacket : Packet k l g r :=
  Matrix.of fun i j => (p.T_ready k l (letterIndex i) (letterIndex j)).op
def data := up (family k l g r) (tPacket k l p)

theorem down_z : down (family k l g r) (zPacket k l p) = Complex.I • HaarExpand.Z k l p := by sorry

theorem down_t : down (family k l g r) (tPacket k l p) = HaarExpand.T' k l p := by sorry

theorem response_aux {R : Type} [Ring R] [Algebra ℂ R] (X H : R) :
    X * ((-Complex.I) • H) - ((-Complex.I) • H) * X =
      Complex.I • Collective.bracket H X := by sorry

theorem response_down {D I : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)
    (H : F.poly) (M : Matrix I I F.poly) :
    down F (M * Matrix.scalar I ((-Complex.I) • H) - Matrix.scalar I ((-Complex.I) • H) * M) =
      Complex.I • Matrix.of (fun i j => Collective.bracket H.val (down F M i j)) := by sorry

theorem response (M : Packet k l g r) :
    down (family k l g r) (M * hPacket k l p - hPacket k l p * M) =
      Complex.I • HaarExpand.ad (p.H k l) (down (family k l g r) M) := by sorry

theorem z_commutes :
    zPacket k l p * hPacket k l p = hPacket k l p * zPacket k l p := by sorry

theorem t_commutes :
    tPacket k l p * (zPacket k l p - hPacket k l p) =
    (zPacket k l p - hPacket k l p) * tPacket k l p := by sorry

theorem data_continuous : Continuous (run (family k l g r) (tPacket k l p)) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Expand Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Transport of the trace expansion to the common invariant domain

The same polynomial in the generators acts on finite data and on the
invariant domain of the unitary groups. Since the lift is an algebra
homomorphism, no change of degree, coefficients, or exposure occurs.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur
open HaarLoops HaarPulse Finset
open scoped Classical
variable {g r k l d u b v : ℕ} {dual : Bool} {X Y : Form k l g r}
namespace HaarLoops

theorem dataForm_ready (k l g r : ℕ) (dual w : Bool) (i j : Alphabet g r) :
    (Pulse.family k l g r).Ready (dataForm k l g r dual w i j) := by sorry

theorem fieldForm_ready (k l g r : ℕ) (q t a : Bool) (i j : Alphabet g r) :
    (Pulse.family k l g r).Ready (fieldForm k l g r q t a i j) := by sorry

theorem Product.mem_poly (hx : Product dual d u X) (i j : Alphabet g r) :
    X i j ∈ (Pulse.family k l g r).poly := by sorry

abbrev Lifted (k l g r : ℕ) :=
  Matrix (Alphabet g r) (Alphabet g r) (Module.End ℂ (Pulse.family k l g r).V)

abbrev Packed (k l g r : ℕ) :=
  Matrix (Alphabet g r) (Alphabet g r) (Pulse.family k l g r).poly

def Product.pack (hx : Product dual d u X) : Packed k l g r :=
  Matrix.of fun i j => ⟨X i j,hx.mem_poly i j⟩

def Product.lift (hx : Product dual d u X) : Lifted k l g r :=
  hx.pack.map (Pulse.family k l g r).lift

def Formula.pack (P : Formula dual k l g r) : Packed k l g r := P.valid.pack

def Formula.lift (P : Formula dual k l g r) : Lifted k l g r := P.valid.lift

theorem Product.lift_numerical (dual : Bool) (k l : ℕ) (N : Numerical g r) :
    (Product.numerical (dual:=dual) (k:=k) (l:=l) N).lift =
      (Matrix.of fun i j => N.matrix i j • 1 : Lifted k l g r) := by sorry

theorem Product.pack_mul (hx : Product dual d u X) (hy : Product dual b v Y) :
    (hx.mul hy).pack = hx.pack * hy.pack := by sorry

theorem Product.lift_mul (hx : Product dual d u X) (hy : Product dual b v Y) :
    (hx.mul hy).lift = hx.lift * hy.lift := by sorry

theorem Product.lift_pin (hx : Product dual d u X) (hu : u ≤ 1) :
    (hx.pinch hu).lift = Matrix.of fun i j =>
      if i.2.1 = j.2.1 then hx.lift i j else 0 := by sorry

theorem Product.trace_mem (hx : Product dual d u X) :
    X.trace ∈ (Pulse.family k l g r).poly := by sorry

theorem Product.pack_trace (hx : Product dual d u X) :
    (⟨X.trace,hx.trace_mem⟩ : (Pulse.family k l g r).poly) = hx.pack.trace := by sorry

theorem Product.lift_trace (hx : Product dual d u X) :
    (Pulse.family k l g r).lift ⟨X.trace,hx.trace_mem⟩ = hx.lift.trace := by sorry

end HaarLoops

namespace HaarExpand
variable {A : ℝ} {T : Module.End ℂ (Register k l g r)}

theorem Traces.mem_poly (hy : Traces dual d u A T) :
    T ∈ (Pulse.family k l g r).poly := by sorry

theorem Traces.expansion_lift (hy : Traces dual d u A T) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
      (Pulse.family k l g r).lift ⟨T,hy.mem_poly⟩ = ∑ i, z i • (P i).lift.trace ∧
      (∑ i, ‖z i‖) ≤ A ∧ ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u := by sorry

end HaarExpand
end FourierSchur

end
end

-- Haar Expand
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. Concrete commutators and even moments as bounded trace sums

The outermost pulse comes first in the list. With m generators the
absolute sum is at most r 4^m m!, the degree is at most m+1, and at
most one data occurrence remains exposed. The proof uses exact identities
of endomorphisms on the invariant algebraic domain.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse Finset
open scoped Classical
variable {k l g r : ℕ} {dual : Bool} {p : Pulse g r}

theorem Allowed.Z_bound (h : Allowed dual p) (k l : ℕ) :
    Expanded dual 1 0 2 (Z k l p) := by sorry

theorem Allowed.W_bound (h : Allowed dual p) (k l : ℕ) :
    Expanded dual 1 0 2 (W k l p) := by sorry

theorem Allowed.T_valid (h : Allowed dual p) (k l : ℕ) :
    Product dual 1 1 (T' k l p) := by sorry

theorem Allowed.rules (h : Allowed dual p) (k l : ℕ) :
    Rules dual (p.H k l) := by sorry

theorem Allowed.generator [NeZero r] (h : Allowed dual p) (k l : ℕ) :
    ∃ Y, p.H k l = (r:ℂ) • Y ∧ Traces dual 2 1 4 (k:=k) (l:=l) (g:=g) (r:=r) Y := by sorry

def nested (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) :
    Module.End ℂ (Register k l g r) :=
  ps.foldr (fun q Y => Collective.bracket (q.H k l) Y) (p.H k l)

theorem nested_factor [NeZero r] (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r)
    (hp : Allowed dual p) (hs : ∀ q ∈ ps, Allowed dual q) :
    ∃ Y, nested k l ps p = (r:ℂ) • Y ∧ Traces dual (ps.length+2) 1
      (4^(ps.length+1)*((ps.length+1).factorial:ℝ)) (k:=k) (l:=l) (g:=g) (r:=r) Y := by sorry

theorem nested_traces [NeZero r] (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r)
    (hp : Allowed dual p) (hs : ∀ q ∈ ps, Allowed dual q) :
    Traces dual (ps.length+2) 1
      ((r:ℝ)*4^(ps.length+1)*((ps.length+1).factorial:ℝ)) (nested k l ps p) := by sorry

theorem Allowed.power_Z (h : Allowed dual p) (k l n : ℕ) :
    Expanded dual n 0 (2^n) (Z k l p ^ n) := by sorry

theorem Allowed.power_T (h : Allowed dual p) (k l n : ℕ) :
    Expanded dual n 0 1 ((pinchForm (T' k l p)) ^ n) := by sorry

theorem Allowed.trace_Z (h : Allowed dual p) (k l n : ℕ) :
    Traces dual n 0 (2^n) (Z k l p ^ n).trace := by sorry

theorem Allowed.trace_T (h : Allowed dual p) (k l n : ℕ) :
    Traces dual n 0 1 ((pinchForm (T' k l p)) ^ n).trace := by sorry

theorem Allowed.trace_unpin (h : Allowed dual p) (k l n : ℕ) :
    Traces dual (n+1) 1 1 ((pinchForm (T' k l p)) ^ (n+1)).trace := by sorry

open scoped Matrix

/-- Set permutation followed by a group unitary on each output set.
The within-group position is unchanged. -/
def blocks (r : ℕ) (s : Equiv.Perm (Fin 2)) (R : Fin 2 → Haar.Group g) :
    Numerical g r where
  next := s
  A i := (R i).val
  B _ := 1
  ha i v := (Haar.mix_energy _ (R i).property v).le
  hb _ v := by rw [Haar.mix_one]

theorem blocks_unitary (r : ℕ) (s : Equiv.Perm (Fin 2)) (R : Fin 2 → Haar.Group g) :
    (blocks r s R).matrix * (blocks r s R).matrixᴴ = 1 := by sorry

def rotation (r : ℕ) (s : Equiv.Perm (Fin 2)) (R : Fin 2 → Haar.Group g) :
    Haar.Group (2*(g*r)) :=
  ⟨(blocks r s R).matrix.submatrix (alphabet g r).symm (alphabet g r).symm, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv,blocks_unitary,Matrix.submatrix_one_equiv]⟩

theorem rotation_apply (s : Equiv.Perm (Fin 2)) (R : Fin 2 → Haar.Group g)
    (i j : Alphabet g r) :
    (rotation r s R).val (letterIndex i) (letterIndex j) = (blocks r s R).matrix i j := by sorry

/-- In (7.4), the false array uses the set exchange, and the true array
uses the identity on set zero and the adjoint of W on set one. -/
def scheduled (r : ℕ) (Wg : Haar.Group g) (dual which array mom imag : Bool) :
    Pulse g r where
  dual := dual
  which := which
  array := array
  momentum := mom
  phase := if imag then Complex.I else 1
  change := if array then rotation r 1 (fun i => if i = 0 then 1 else Wg⁻¹)
    else rotation r (Equiv.swap 0 1) (fun _ => 1 : Fin 2 → Haar.Group g)

theorem scheduled_allowed (r : ℕ) (Wg : Haar.Group g) (dual which array mom imag : Bool) :
    Allowed dual (scheduled r Wg dual which array mom imag) := by sorry

end FourierSchur.HaarExpand

end

/-! # Bounded commutator expansions as truncated polynomials -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarFlow Finset
open scoped Classical
variable {k l g r d u : ℕ} {A : ℝ} {dual : Bool}
  {Y : Module.End ℂ (Register k l g r)}

theorem Traces.poly [NeZero g] (hy : Traces dual d u A Y) :
    ∃ P : Poly dual k l g r, (∀ i, (P.term i).degree ≤ d ∧ (P.term i).exposed ≤ u) ∧
      (∀ m, d ≤ m → (P.value m).trace = Y) ∧
      ∀ R : ℝ, 1 ≤ R → P.mass R ≤ A*(R^d*(g:ℝ)^u) := by sorry

end FourierSchur.HaarExpand

end
end

-- Haar Flow Defect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Defects in the action on a polynomial suffix, Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops Finset
open scoped Classical
variable {g r k l m d : ℕ} {dual : Bool}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : Form k l g r →ₗ[ℂ] E} {R δ ε M : ℝ}
  {P Q : Poly dual k l g r} {A B : Module.End ℂ E}

def Bounded (M : ℝ) (A : Module.End ℂ E) : Prop := ∀ x, ‖A x‖ ≤ M * ‖x‖

def Defect (L : Form k l g r →ₗ[ℂ] E) (m : ℕ) (R : ℝ)
    (P : Poly dual k l g r) (A : Module.End ℂ E) (δ : ℝ) : Prop :=
  ∀ S, ‖A (L (S.value m)) - L ((P.times S).value m)‖ ≤ δ * S.mass R

theorem Bounded.mul {N : ℝ} (h : Bounded M A) (h' : Bounded N B) (hm : 0 ≤ M) :
    Bounded (M*N) (A*B) := by sorry

theorem Defect.mono (h : Defect L m R P A δ) (hR : 0 ≤ R) (he : δ ≤ ε) :
    Defect L m R P A ε := by sorry

theorem Defect.add (h : Defect L m R P A δ) (h' : Defect L m R Q B ε) :
    Defect L m R (P.add Q) (A+B) (δ+ε) := by sorry

theorem Defect.scale (h : Defect L m R P A δ) (z : ℂ) :
    Defect L m R (P.scale z) (z • A) (‖z‖ * δ) := by sorry

/-- First line of (H.4), using ordinary matrix multiplication on the
exact side and the explicit weighted expansion on the other. -/
theorem Defect.mul (h : Defect L m R P A δ) (h' : Defect L m R Q B ε)
    (hA : Bounded M A) (hm : 0 ≤ M) :
    Defect L m R (P.times Q) (A*B) (M*ε + Q.mass R*δ) := by sorry

/-- The numerical action used in the polynomial calculus is exact and
contractive on the target space. -/
structure NumericalAction (L : Form k l g r →ₗ[ℂ] E) where
  act : Numerical g r → Module.End ℂ E
  bound : ∀ N, Bounded 1 (act N)
  exact_action : ∀ N X, act N (L X) = L (N.lift k l * X)

namespace NumericalAction
variable (N : NumericalAction L)

theorem numerical (C : Numerical g r) :
    Defect L m R (Poly.numerical dual k l C) (N.act C) 0 := by sorry

theorem left (h : Defect L m R P A δ) (C : Numerical g r) :
    Defect L m R ((Poly.numerical dual k l C).times P) (N.act C*A) δ := by sorry

theorem right (h : Defect L m R P A δ) (C : Numerical g r) :
    Defect L m R (P.times (Poly.numerical dual k l C)) (A*N.act C) δ := by sorry

end NumericalAction
end FourierSchur.HaarFlow

end
end

-- Haar Flow Exp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Finite exponentials in the weighted matrix calculus -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops Finset
open scoped Classical
variable {g r k l m u v d e : ℕ} {dual : Bool}

def coeff (t : ℝ) (n : ℕ) : ℝ := t^n / n.factorial

theorem coeff_zero (t : ℝ) : coeff t 0 = 1 := by sorry

theorem coeff_initial (n : ℕ) : coeff 0 n = if n = 0 then 1 else 0 := by sorry

theorem coeff_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ coeff t n := by sorry

theorem coeff_deriv (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => coeff s (n+1)) (coeff t n) t := by sorry

namespace Poly
variable (P S : Poly dual k l g r)

def powers : ℕ → Poly dual k l g r
  | 0 => empty dual k l g r
  | n+1 => P.times (powers n)

abbrev series (m : ℕ) (t : ℝ) : Poly dual k l g r :=
  collect fun n : Fin (m+1) => scale (coeff t n) (P.powers n)

theorem Order.powers {P : Poly dual k l g r} (h : P.Order 1 0) (n : ℕ) :
    (P.powers n).Order n 0 := by sorry

theorem Order.series {P : Poly dual k l g r} (h : P.Order 1 0) (m : ℕ) (t : ℝ) :
    (P.series m t).Order 0 0 := by sorry

theorem mass_powers (R : ℝ) (n : ℕ) : (P.powers n).mass R = P.mass R ^ n := by sorry

theorem mass_series (m : ℕ) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    (P.series m t).mass R ≤ Real.exp (t * P.mass R) := by sorry

theorem value_series (t : ℝ) :
    ((P.series m t).times S).value m =
      ∑ n ∈ range (m+1), (coeff t n:ℂ) • ((P.powers n).times S).value m := by sorry

theorem value_initial :
    ((P.series m 0).times S).value m = S.value m := by sorry

theorem value_end (h : P.Order 1 0) :
    ((P.powers (m+1)).times S).value m = 0 := by sorry

theorem value_internal_sum {J : Type} [Fintype J] (F : J → Poly dual k l g r) :
    (P.times ((collect F).times S)).value m =
      ∑ j, (P.times ((F j).times S)).value m := by sorry

theorem value_internal_scale (Q : Poly dual k l g r) (z : ℂ) :
    (P.times ((scale z Q).times S)).value m = z • (P.times (Q.times S)).value m := by sorry

/-- In a derivative the new copy of the generator can be moved through
the finite sum before applying the cutoff. -/
theorem value_insert (t : ℝ) :
    (P.times ((P.series m t).times S)).value m =
      ∑ n ∈ range (m+1), (coeff t n:ℂ) • ((P.powers (n+1)).times S).value m := by sorry

end Poly
end FourierSchur.HaarFlow

end
end

-- Haar Crude Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # H.3. Scalar string bounds along a physical sequence of pulses

All pulses share one analytic domain. Pulling a string back by the
current pulse preserves its norm and differentiates it by a commutator.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.HaarPulse.Pulse
open HaarLoops FockUnitary HaarDynamics Finset
open scoped Classical TensorProduct
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
abbrev realNormed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : Family E) : NormedSpace ℝ F.V := inferInstance

attribute [local instance 9000] realNormed
set_option synthInstance.maxHeartbeats 125000
variable {g r k l N h d : ℕ} {T : ℝ}

def run (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) : ℕ → W k l g r
  | 0 => x
  | n+1 => ((p n).groupH k l).U (t n) (run p t x n)

theorem run_zero (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) : run p t x 0 = x := by sorry

theorem run_succ (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) (n : ℕ) :
    run p t x (n+1) = ((p n).groupH k l).U (t n) (run p t x n) := by sorry

theorem run_norm (p : ℕ → Pulse g r) (t : ℕ → ℝ) (x : W k l g r) (n : ℕ) :
    ‖run p t x n‖ = ‖x‖ := by sorry

theorem run_smul (p : ℕ → Pulse g r) (t : ℕ → ℝ) (c : ℂ) (x : W k l g r) (n : ℕ) :
    run p t (c • x) n = c • run p t x n := by sorry

def post (p : Pulse g r) (x : W k l g r) (d : ℕ) (a : Fin d → Coordinate g r) (t : ℝ) :=
  evolve (p.groupH k l) (chain k l a) t x

theorem post_norm (p : Pulse g r) (x : W k l g r) (a : Fin d → Coordinate g r) (t : ℝ) :
    ‖p.post x d a t‖ = ‖chain k l a ((p.groupH k l).U t x)‖ := by sorry

theorem chain_post (p : Pulse g r) (k l : ℕ) (a : Fin d → Coordinate g r) :
    Post (p.groupH k l) (chain k l a) := by sorry

theorem post_factors [NeZero g] [NeZero r]
    (p : Pulse g r) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (x : W k l g r) (d : ℕ) (a : Fin (d+1) → Coordinate g r) (t : ℝ) :
    ∃ w : Fin (d+1) → W k l g r, HasDerivAt (p.post x (d+1) a) (∑ i, w i) t ∧
      ∀ i, ∃ b : Fin d → Coordinate g r, ‖w i‖ ≤ 3*((g*r:ℕ):ℝ) * ‖p.post x d b t‖ := by sorry

def direction (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem direction_abs (t : ℝ) : direction t * |t| = t := by sorry

theorem post_derivative [NeZero g] [NeZero r]
    (p : Pulse g r) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (x : W k l g r) (N : ℕ) (v : ℝ) :
    Derivative N (3*((g*r:ℕ):ℝ)) |v| (fun d a s => p.post x d a (direction v * s)) := by sorry

theorem crude_unit [NeZero g] [NeZero r]
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) (N : ℕ) :
    Crude N (2*N + h*(N*(3*((g*r:ℕ):ℝ))*T))
      (fun _ a => chain k l a (run p t ((family k l g r).incl (initial g r ψ)) h)) := by sorry

theorem crude_signed [NeZero g] [NeZero r]
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (ψ : States k l g r) (hd : d ≤ N) (a : Fin d → Coordinate g r) :
    ‖chain k l a (run p t ((family k l g r).incl (initial g r ψ)) h)‖ ≤
      (2*N + h*(N*(3*((g*r:ℕ):ℝ))*T))^d * ‖ψ‖ := by sorry

theorem crude_flow [NeZero g] [NeZero r]
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, t i ∈ Set.Icc 0 T)
    (ψ : States k l g r) (hd : d ≤ N) (a : Fin d → Coordinate g r) :
    ‖chain k l a (run p t ((family k l g r).incl (initial g r ψ)) h)‖ ≤
      (2*N + h*(N*(3*((g*r:ℕ):ℝ))*T))^d * ‖ψ‖ := by sorry

end FourierSchur.HaarPulse.Pulse

end
end

-- Haar Action Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Transport of a matrix of occupation polynomials to the invariant domain -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops FockUnitary
attribute [local instance 9000] space_complete

attribute [local instance 9000] HaarPulse.invariantInner

variable {g r k l : ℕ}
variable (F : Family (Register k l g r)) (dual : Bool) (D : Haar.Design (g*r))
  (ψ : States k l g r)

abbrev Packet := Matrix (Alphabet g r) (Alphabet g r) F.poly

def polyAction (n : ℕ) : Packet F →ₐ[ℂ] Module.End ℂ (Space g r n F.V) :=
  (act (g:=g) (r:=r) (W:=F.V) n).comp F.lift.mapMatrix

theorem polyAction_apply (n : ℕ) (a : Packet F) (x : Space g r n F.V)
    (h : Fin n × Alphabet g r) :
    polyAction F n a x h = matrix (E:=F.V) (fun i j => F.lift (a i j)) (x h) := by sorry

theorem act_poly (a : Packet F) (X : Form k l g r) :
    act (W:=F.V) D.n (a.map F.lift) (L (W:=F.V) F.incl dual D ψ X) =
      L (W:=F.V) F.incl dual D ψ (a.map (fun A => A.val) * X) := by sorry

theorem act_pack (a : Packet F) (Y : Form k l g r)
    (h : ∀ i j, (a i j).val = Y i j) (X : Form k l g r) :
    act (W:=F.V) D.n (a.map F.lift) (L (W:=F.V) F.incl dual D ψ X) = L (W:=F.V) F.incl dual D ψ (Y * X) := by sorry

theorem act_poly_L (a : Packet F) (X : Form k l g r) :
    polyAction F D.n a (L (W:=F.V) F.incl dual D ψ X) =
      L (W:=F.V) F.incl dual D ψ (a.map (fun A => A.val) * X) := by sorry

open HaarPulse.Pulse (family)

theorem act_formula (P : Formula dual k l g r) (X : Form k l g r) :
    act (W:=(family k l g r).V) D.n P.lift (L (W:=(family k l g r).V)
      (family k l g r).incl dual D ψ X) =
      L (W:=(family k l g r).V) (family k l g r).incl dual D ψ (P.M * X) := by sorry

end FourierSchur.HaarAction

end
end

-- Haar Expand Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4 on the unitary invariant domain

The concrete lifted observables are expressed as bounded sums of traces.
The generators here are H, Z, with the unit-modulus pulse prefactors
removed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse Finset
open scoped Classical
variable {k l g r : ℕ} {dual : Bool}

abbrev WEnd (k l g r : ℕ) := Module.End ℂ (Pulse.family k l g r).V

def hamiltonian (k l : ℕ) (p : Pulse g r) : WEnd k l g r :=
  (Pulse.family k l g r).lift (p.H_ready k l).op

def bracketList (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) : WEnd k l g r :=
  ps.foldr (fun q Y => Collective.bracket (hamiltonian k l q) Y) (hamiltonian k l p)

def packedList (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) :
    (Pulse.family k l g r).poly :=
  ps.foldr (fun q Y => Collective.bracket (q.H_ready k l).op Y) (p.H_ready k l).op

theorem packed_val (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) :
    (packedList k l ps p).val = nested k l ps p := by sorry

theorem packed_lift (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r) :
    (Pulse.family k l g r).lift (packedList k l ps p) = bracketList k l ps p := by sorry

def OnDomain (dual : Bool) (d u : ℕ) (A : ℝ) (T : WEnd k l g r) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Formula dual k l g r) (z : I → ℂ),
    T = ∑ i, z i • (P i).lift.trace ∧
    (∑ i, ‖z i‖) ≤ A ∧ ∀ i, (P i).degree ≤ d ∧ (P i).exposed ≤ u

theorem list_expansion [NeZero r] (k l : ℕ) (ps : List (Pulse g r)) (p : Pulse g r)
    (hp : Allowed dual p) (hs : ∀ q ∈ ps, Allowed dual q) :
    OnDomain dual (ps.length+2) 1
      ((r:ℝ)*4^(ps.length+1)*((ps.length+1).factorial:ℝ)) (bracketList k l ps p) := by sorry

theorem transport {d u n : ℕ} {A : ℝ} (M : Packed k l g r)
    (h : Traces dual d u A (((Pulse.family k l g r).poly.val.mapMatrix M)^n).trace) :
    OnDomain dual d u A (((Pulse.family k l g r).lift.mapMatrix M)^n).trace := by sorry

def zMatrix (k l : ℕ) (p : Pulse g r) : Packed k l g r :=
  Matrix.of fun i j => (p.Z_ready k l (letterIndex i) (letterIndex j)).op

def tMatrix (k l : ℕ) (p : Pulse g r) : Packed k l g r :=
  Matrix.of fun i j => if i.2.1 = j.2.1 then
    (p.T_ready k l (letterIndex i) (letterIndex j)).op else 0

theorem val_tMatrix (k l : ℕ) (p : Pulse g r) :
    (Pulse.family k l g r).poly.val.mapMatrix (tMatrix k l p) = pinchForm (T' k l p) := by sorry

theorem z_expansion {p : Pulse g r} (hp : Allowed dual p) (k l n : ℕ) :
    OnDomain dual n 0 (2^n)
      (((Pulse.family k l g r).lift.mapMatrix (zMatrix k l p))^n).trace := by sorry

theorem t_expansion {p : Pulse g r} (hp : Allowed dual p) (k l n : ℕ) :
    OnDomain dual n 0 1
      (((Pulse.family k l g r).lift.mapMatrix (tMatrix k l p))^n).trace := by sorry

theorem t_unpin_expansion {p : Pulse g r} (hp : Allowed dual p) (k l n : ℕ) :
    OnDomain dual (n+1) 1 1
      (((Pulse.family k l g r).lift.mapMatrix (tMatrix k l p))^(n+1)).trace := by sorry

end FourierSchur.HaarExpand

end
end

-- Haar Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. Exact contractive numerical action on all seed columns -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops HaarFlow
variable {g r k l : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable (incl : Register k l g r →ₗᵢ[ℂ] W) (dual : Bool) (D : Haar.Design (g*r))
    (ψ : States k l g r)

def numerical : NumericalAction (L incl dual D ψ) where
  act N := act D.n (num W N)
  bound N x := by
    rw [one_mul]
    exact num_bound _ _ _
  exact_action N X := by
    apply act_L
    intro i j v
    simp only [num,Numerical.lift,Matrix.of_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_smul]

theorem numerical_act (N : Numerical g r) :
    (numerical incl dual D ψ).act N = act D.n (num W N) := by sorry

end FourierSchur.HaarAction

end
end

-- Haar Flow Initial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Starting the pulse induction on a retained design state

The two norm identities allow the initial finite occupation domain to
be included isometrically in a larger invariant domain. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HaarFlow
open Haar HaarLoops Finset
open scoped Classical
variable {g r k l m : ℕ} {dual : Bool} {ρ : ℝ}
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {L : Form k l g r →ₗ[ℂ] E} {tr : E →ₗ[ℂ] V}

structure Initial (dual : Bool) (m : ℕ) (ρ : ℝ) (L : Form k l g r →ₗ[ℂ] E)
    (tr : E →ₗ[ℂ] V) : Prop where
  ge : 1 ≤ ρ
  input : ∀ p : Formula dual k l g r, p.degree ≤ m + 1 →
    ‖L p.M‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * p.weight ρ
  trace : ∀ p : Formula dual k l g r, p.degree ≤ m →
    ‖tr (L p.M)‖ ≤ 2 * ((g*r:ℕ):ℝ) * p.weight (ρ^2)

theorem initial [NeZero g] [NeZero r] {D : Design (g*r)} {ψ : States k l g r}
    (hR : FullRegime m D) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hψ : ‖ψ‖ = 1)
    (hρ : 1 ≤ ρ) (hr : fullRadius m ≤ ρ)
    (hL : ∀ X, ‖L X‖ = ‖evaluate dual D ψ X‖)
    (htr : ∀ X, ‖tr (L X)‖ = ‖evaluatedTrace dual D ψ X‖) :
    Initial dual m ρ L tr := by sorry

def err (m g r : ℕ) (ρ : ℝ) :=
  Real.sqrt (2 * ((g*r:ℕ):ℝ)) * (ρ * g) / ρ^m

theorem err_nonneg (m g r : ℕ) (hρ : 1 ≤ ρ) : 0 ≤ err m g r ρ := by sorry

namespace Initial

theorem last [NeZero g] (h : Initial dual m ρ L tr)
    (p q : Formula dual k l g r) (hp : p.degree = 1) (hu : p.exposed ≤ 1)
    (hq : q.degree = m) :
    ‖L (p.M * q.M)‖ ≤ err m g r ρ * q.weight (ρ^2) := by sorry

theorem bound (h : Initial dual m ρ L tr) (P : Poly dual k l g r) :
    ‖tr (L (P.value m))‖ ≤ 2*((g*r:ℕ):ℝ) * P.mass (ρ^2) := by sorry

theorem cutoff [NeZero g] (h : Initial dual m ρ L tr) (p : Formula dual k l g r)
    (hp : p.degree = 1) (hu : p.exposed ≤ 1) (A : Module.End ℂ E)
    (ha : ∀ X, A (L X) = L (p.M * X)) :
    Defect L m (ρ^2) (Poly.atom p) A (err m g r ρ) := by sorry

end Initial
end FourierSchur.HaarFlow

end
end

-- Haar Flow Pin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The pinching defect and the exposed-data saving in Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open Haar HaarLoops HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l m d : ℕ} {dual : Bool}

def projection (r : ℕ) (a : Fin g) : Numerical g r where
  next := 1
  A _ := Matrix.diagonal (fun i => if i = a then 1 else 0)
  B _ := 1
  ha _ := by
    intro v
    apply sum_le_sum
    intro i _
    by_cases h : i = a
    · simp [mix,Matrix.diagonal_apply,h]
    · simp [mix,Matrix.diagonal_apply,h]
  hb _ v := by rw [mix_one]

theorem projection_lift (a : Fin g) : (projection r a).lift k l = groupProjection k l r a := by sorry

theorem Poly.value_pin (P S : Poly dual k l g r) (h : P.Order d 1) :
    ((P.pin h).times S).value m =
    ∑ a : Fin g, (projection r a).lift k l *
      (P.times ((numerical dual k l (projection r a)).times S)).value m := by sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {L : Form k l g r →ₗ[ℂ] E} {R δ : ℝ} {P : Poly dual k l g r}
  {A : Module.End ℂ E}

namespace NumericalAction
variable (N : NumericalAction L)

def pinch (A : Module.End ℂ E) : Module.End ℂ E :=
  ∑ a : Fin g, N.act (projection r a) * (A * N.act (projection r a))

theorem pin (h : Defect L m R P A δ) (hp : P.Order d 1) :
    Defect L m R (P.pin hp) (N.pinch A) (g * δ) := by sorry

end NumericalAction
end FourierSchur.HaarFlow

end
end

-- Haar Flow Hybrid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The exponential defect by differentiation on a finite suffix -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarFlow
open HaarLoops FockUnitary Finset
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {A : Module.End ℂ E}

def coeff' (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => coeff t n

theorem coeff_deriv_all (t : ℝ) (n : ℕ) :
    HasDerivAt (fun s => coeff s n) (coeff' t n) t := by sorry

theorem real_smul (t : ℝ) (x : E) : (t : ℂ) • x = t • x := by sorry

omit [IsScalarTower ℝ ℂ E] in
theorem hybrid_one (U : Flow A) (x : E) (n : ℕ) (t s : ℝ) :
    HasDerivAt (fun v => coeff v n • U.U (t-v) x)
      (coeff' s n • U.U (t-s) x - coeff s n • U.U (t-s) (A x)) s := by sorry

theorem hybrid (U : Flow A) (m : ℕ) (x : ℕ → E) (hx : x (m+1) = 0) (t s : ℝ) :
    HasDerivAt (fun v => U.U (t-v) (∑ n ∈ range (m+1), (coeff v n:ℂ) • x n))
      (U.U (t-s) ((∑ n ∈ range (m+1), (coeff s n:ℂ) • x (n+1)) -
        A (∑ n ∈ range (m+1), (coeff s n:ℂ) • x n))) s := by sorry

variable {g r k l m : ℕ} {dual : Bool}
  {L : Form k l g r →ₗ[ℂ] E} {R δ t : ℝ} {P : Poly dual k l g r}

theorem series_derivative (U : Flow A) (h : P.Order 1 0) (S : Poly dual k l g r) (t s : ℝ) :
    HasDerivAt (fun v => U.U (t-v) (L (((P.series m v).times S).value m)))
      (U.U (t-s) (L ((P.times ((P.series m s).times S)).value m) -
        A (L (((P.series m s).times S).value m)))) s := by sorry

omit [IsScalarTower ℝ ℂ E] in
theorem flow_bound (U : Flow A) (t : ℝ) :
    Bounded 1 (U.U t).toLinearEquiv.toLinearMap := by sorry

/-- The exponential estimate of (H.4). The derivative uses only the
given unitary flow on each fixed vector and the truncated power series. -/
theorem Defect.series (h : Defect L m R P A δ) (U : Flow A) (hp : P.Order 1 0)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    Defect L m R (P.series m t) (U.U t).toLinearEquiv.toLinearMap
      (t * Real.exp (t * P.mass R) * δ) := by sorry

end FourierSchur.HaarFlow

end
end
