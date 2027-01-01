import Reference.HarmonicAnalysis.HaarDesign
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Reference.Interactions.CommutatorIdentity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.UniformSpace.Matrix
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.HarmonicAnalysis.PieriSpectrum

-- Exterior Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I, lines 2650–2656. Heisenberg evolution for the physical
gate exp(-itH). We factor both conjugations without interchanging P and C. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ExteriorFlow
open NormedSpace
variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

def phase (H : R) (t : ℝ) := exp ((t * Complex.I : ℂ) • H)
def evolve (H : R) (t : ℝ) (X : R) := phase H t * X * phase H (-t)

variable [CompleteSpace R] {H T P C : R}

theorem phase_sum (h : Commute H C) (t : ℝ) :
    phase (H+C) t = phase H t * phase C t := by sorry

theorem phase_cancel (H : R) (t : ℝ) : phase H (-t) * phase H t = 1 := by sorry

theorem evolve_fixed (h : Commute H C) (t : ℝ) : evolve H t C = C := by sorry

theorem evolve_mul (H : R) (t : ℝ) (X Y : R) :
    evolve H t (X * Y) = evolve H t X * evolve H t Y := by sorry

theorem evolve_sum (h : Commute H C) (t : ℝ) (X : R) :
    evolve (H+C) t X = evolve H t (evolve C t X) := by sorry

theorem evolve_split (h : Commute H C) (t : ℝ) (X : R) :
    evolve H t X = evolve C (-t) (evolve (H+C) t X) := by sorry

omit [NormedAlgebra ℂ R] [CompleteSpace R] in
theorem conserve_commute (hP : Commute (H+C) P) (hC : Commute (H+P) C) :
    Commute H (P+C) := by sorry

/-- Exact solution including the conjugation of the pinched data itself. -/
theorem solution (hT : Commute (H+C) T) (hP : Commute (H+C) P)
    (hC : Commute (H+P) C) (t : ℝ) :
    evolve H t P + evolve H t C = P + C ∧
    evolve H t C = evolve (P+C) (-t) C ∧
    evolve H t T = evolve (P+C) (-t) (evolve P t T) ∧
    evolve H t P = evolve (P+C) (-t) P := by sorry

section Derivative
local instance : NormedAlgebra ℝ R := .restrictScalars ℝ ℂ R

theorem phase_deriv (H : R) (t : ℝ) :
    HasDerivAt (phase H) (phase H t * (Complex.I • H)) t := by sorry

theorem evolve_deriv (H X : R) (t : ℝ) :
    HasDerivAt (fun s => evolve H s X)
      (Complex.I • evolve H t (H*X-X*H)) t := by sorry

theorem equation (h : Commute (H+C) T) (t : ℝ) :
    HasDerivAt (fun s => evolve H s T)
      ((-Complex.I) • (evolve H t C * evolve H t T - evolve H t T * evolve H t C)) t := by sorry

end Derivative
end FourierSchur.ExteriorFlow

end
end

-- Exterior Flow Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matrix units for a group-local auxiliary. A block may be obtained by
restricting the matrix units to the alternating sector. Only the matrix-unit
law inside each block and commutation of different blocks are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective Finset
variable {I G R : Type*} [Ring R]

def Supported (f : I → G) (X : Matrix I I R) : Prop :=
  ∀ i j, f i ≠ f j → X i j = 0

variable [DecidableEq G] {f : I → G} {X Y : Matrix I I R}

def pinch (f : I → G) (X : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => if f i = f j then X i j else 0

theorem pinched (f : I → G) (X : Matrix I I R) : Supported f (pinch f X) := by sorry

theorem Supported.fixed (h : Supported f X) : pinch f X = X := by sorry

theorem pinch_sub (f : I → G) (X Y : Matrix I I R) :
    pinch f (X-Y) = pinch f X - pinch f Y := by sorry

variable [Fintype I]

theorem Supported.left (h : Supported f X) (Y : Matrix I I R) :
    pinch f (X*Y) = X * pinch f Y := by sorry

theorem Supported.right (h : Supported f X) (Y : Matrix I I R) :
    pinch f (Y*X) = pinch f Y * X := by sorry

theorem Supported.bracket (h : Supported f X) (Y : Matrix I I R) :
    pinch f (X*Y-Y*X) = X*pinch f Y - pinch f Y*X := by sorry

variable [DecidableEq I]

omit [DecidableEq G] in
theorem supported_scalar (f : I → G) (H : R) : Supported f (Matrix.scalar I H) := by sorry

theorem pin_commute {A : R} (h : Supported f X) (hy : Commute (Matrix.scalar I A + X) Y) :
    Commute (Matrix.scalar I A + X) (pinch f Y) := by sorry

/-- Unnormalised matrix units for the sum of all copies in each group. -/
structure Blocks (f : I → G) (B : I → I → R) : Prop where
  outside : ∀ i j, f i ≠ f j → B i j = 0
  law : ∀ i j a b, f a = f b →
    Collective.bracket (B i j) (B a b) =
    (if j = a then B i b else 0) - (if b = i then B a j else 0)

variable {B : I → I → R}

omit [DecidableEq G] [Fintype I] in
theorem Blocks.sum {D : I → I → R} (h : Blocks f B) (h' : Blocks f D)
    (hi : Independent B D) : Blocks f (fun i j => B i j + D i j) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I. Each auxiliary label and group carries r alternating
words on r occupied letters. The ambient space retains every site,
including all permutations of each word. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockDomain
open scoped Classical

abbrev Copy (Γ : Type*) (r : ℕ) := Γ × Fin r
abbrev Slot (Γ : Type*) (r : ℕ) := Copy Γ r × Fin r
abbrev Row (r : ℕ) := Fin r ⊕ Fin r
abbrev Config (Γ : Type*) (r : ℕ) := Slot Γ r → Row r
abbrev Order (Γ : Type*) (r : ℕ) := Copy Γ r → Equiv.Perm (Fin r)
abbrev Register (X Γ : Type*) (r : ℕ) := X × Config Γ r

variable {Γ X : Type*} {r : ℕ}

def fill (σ : Order Γ r) : Config Γ r := fun e => Sum.inr (σ e.1 e.2)

theorem fill_injective : Function.Injective (fill (Γ:=Γ) (r:=r)) := by sorry

def sgn (p : Equiv.Perm (Fin r)) : ℂ := ((Equiv.Perm.sign p:ℤ):ℂ)

theorem sgn_square (p : Equiv.Perm (Fin r)) : star (sgn p)*sgn p = 1 := by sorry

variable [Fintype Γ] [DecidableEq Γ]

def weight (σ : Order Γ r) : ℂ :=
  (Real.sqrt (Fintype.card (Order Γ r):ℝ) : ℂ)⁻¹ * ∏ c, sgn (σ c)

theorem total_weight :
    ∑ σ : Order Γ r, star (weight σ) * weight σ = 1 := by sorry

def vacuum (Γ : Type*) [Fintype Γ] [DecidableEq Γ] (r : ℕ) (x : X) :
    Vec (Register X Γ r) :=
  ∑ σ : Order Γ r, weight σ • basis (x,fill σ)

theorem inner_basis (x y : X) :
    inner ℂ (inclusion X (basis x)) (inclusion X (basis y)) =
      if x = y then 1 else 0 := by sorry

theorem inner_vacuum (x y : X) :
    inner ℂ (inclusion _ (vacuum Γ r x)) (inclusion _ (vacuum Γ r y)) =
      if x = y then 1 else 0 := by sorry

theorem vacuum_normalized (x : X) : ‖inclusion _ (vacuum Γ r x)‖ = 1 := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Flow Commutator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The scalar Hamiltonian is J A C in the moving basis. The transpose
and 1/r in both entries are important.  Its second commutator sees only
the pinched data, even when the data have large off-diagonal blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective HaarPulse Finset
variable {I G R : Type*} [DecidableEq I] [Ring R] [Algebra ℂ R]
  {A B : I → I → R} {f : I → G}

def entry (r : ℕ) (A : I → I → R) : Matrix I I R := Matrix.of (T r A)

omit [DecidableEq I] in
theorem auxiliary_support (r : ℕ) (h : ∀ i j, f i ≠ f j → B i j = 0) :
    Supported f (entry r B) := by sorry

variable [Fintype I]

def coupling (r : ℕ) (A B : I → I → R) := J A (T r B)

omit [DecidableEq I] in
theorem coupling_symm (r : ℕ) (hi : Independent A B) :
    coupling r A B = coupling r B A := by sorry

theorem on_data (r : ℕ) (hA : UnitsLaw A) (hi : Independent A B) :
    Commute (Matrix.scalar I (coupling r A B) + entry r B) (entry r A) := by sorry

theorem local_data (r : ℕ) (h : Blocks f B) (hi : Independent A B)
    (i j : I) (e : f i = f j) :
    bracket (coupling r A B) (entry r B i j) =
      (entry r B * entry r A - entry r A * entry r B) i j := by sorry

variable [DecidableEq G]

theorem on_auxiliary (r : ℕ) (h : Blocks f B) (hi : Independent A B) :
    Commute (Matrix.scalar I (coupling r A B) + pinch f (entry r A)) (entry r B) := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Pulse Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The auxiliary matrix units in the actual word representation.
A block is a copy of the r-particle space, not a formal basis of subsets. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock
open scoped Classical

variable {Γ X : Type*} {r : ℕ} [DecidableEq Γ]

def replace (X : Type*) (s : Slot Γ r) (u v : Row r) : Lin (Register X Γ r) :=
  columns fun x => if v = x.2 s then basis (x.1,Function.update x.2 s u) else 0

theorem replace_adjoint (X : Type*) (s : Slot Γ r) (u v : Row r) :
    Adj (replace X s u v) (replace X s v u) := by sorry

def site (X : Type*) (s : Slot Γ r) (u v : Row r) : Op (Register X Γ r) :=
  ⟨_,_,replace_adjoint X s u v⟩

theorem site_basis (s : Slot Γ r) (u v : Row r) (x : X) (y : Config Γ r) :
    act (site X s u v) (basis (x,y)) =
      if v = y s then basis (x,Function.update y s u) else 0 := by sorry

theorem site_star (X : Type*) (s : Slot Γ r) (u v : Row r) :
    star (site X s u v) = site X s v u := by sorry

theorem site_commute (X : Type*) {s t : Slot Γ r} (h : s ≠ t) (u v a b : Row r) :
    Commute (site X s u v) (site X t a b) := by sorry

/-- E for the r sites of a single alternating word. -/
def unit (X : Type*) (c : Copy Γ r) (u v : Row r) : Op (Register X Γ r) :=
  ∑ p, site X (c,p) u v

theorem unit_star (X : Type*) (c : Copy Γ r) (u v : Row r) :
    star (unit X c u v) = unit X c v u := by sorry

theorem unit_commute (X : Type*) {c e : Copy Γ r} (h : c ≠ e) (u v a b : Row r) :
    Commute (unit X c u v) (unit X e a b) := by sorry

def paint (σ : Order Γ r) (c : Copy Γ r) (v : Fin r) (u : Row r) : Config Γ r :=
  Function.update (fill σ) (c,(σ c).symm v) u

theorem fill_occupied (x : X) (σ : Order Γ r) (c : Copy Γ r) (v : Fin r) (u : Row r) :
    act (unit X c u (.inr v)) (basis (x,fill σ)) = basis (x,paint σ c v u) := by sorry

theorem fill_empty (x : X) (σ : Order Γ r) (c : Copy Γ r) (v : Fin r) (u : Row r) :
    act (unit X c u (.inl v)) (basis (x,fill σ)) = 0 := by sorry

theorem fill_reverse (x : X) (σ : Order Γ r) (c : Copy Γ r) (u v a b : Fin r) :
    act (unit X c (.inr b) (.inl a)) (basis (x,paint σ c v (.inl u))) =
      if a = u then basis (x,paint σ c v (.inr b)) else 0 := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Flow Actual
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exterior-pulse transport identity for actual matrix entries.
The pinching is taken after the pulse on the left side. The two exponents
on the right use only the initial generators. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorFlow
open Collective NormedSpace
open scoped Matrix.Norms.Operator
variable {I G R : Type*} [DecidableEq I] [Fintype I] [NormedRing R]
  [NormedAlgebra ℂ R] [CompleteSpace R]
  {A B : I → I → R} {f : I → G}

theorem scalar_phase (I : Type*) [DecidableEq I] [Fintype I] (H : R) (t : ℝ) :
    phase (Matrix.scalar I H) t = Matrix.scalar I (phase H t) := by sorry

theorem actual_entry (H : R) (t : ℝ) (X : Matrix I I R) (i j : I) :
    evolve (Matrix.scalar I H) t X i j = phase H t * X i j * phase H (-t) := by sorry

variable [DecidableEq G]

theorem pinch_evolve (f : I → G) (H : R) (t : ℝ) (X : Matrix I I R) :
    evolve (Matrix.scalar I H) t (pinch f X) = pinch f (evolve (Matrix.scalar I H) t X) := by sorry

/-- Exact transport of both alphabets. Only the two unit laws and
independence of the registers are input. There is no ODE hypothesis. -/
theorem transport (r : ℕ) (hA : UnitsLaw A) (hB : Blocks f B) (hi : Independent A B) (t : ℝ) :
    let H := Matrix.scalar I (coupling r A B)
    let X := entry r A
    let C := entry r B
    let P := pinch f X
    let K := P+C
    pinch f (evolve H t X) + evolve H t C = K ∧
    evolve H t C = evolve K (-t) C ∧
    evolve H t X = evolve K (-t) (evolve P t X) ∧
    pinch f (evolve H t X) = evolve K (-t) P := by sorry

theorem equations (r : ℕ) (hA : UnitsLaw A) (hB : Blocks f B) (hi : Independent A B) (t : ℝ) :
    let H := Matrix.scalar I (coupling r A B)
    let X := fun s => evolve H s (entry r A)
    let C := fun s => evolve H s (entry r B)
    HasDerivAt X ((-Complex.I) • (C t * X t - X t * C t)) t ∧
    HasDerivAt C ((-Complex.I) • (pinch f (X t) * C t - C t * pinch f (X t))) t := by sorry

end FourierSchur.ExteriorFlow

end
end

-- Exterior Pulse Alternating
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reversed transfer into a different occupied letter gives equal
basis words with opposite signs. The cancellation is a vector identity. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock
open scoped Classical
variable {Γ X : Type*} {r : ℕ} [DecidableEq Γ]

def twist (c : Copy Γ r) (v b : Fin r) (σ : Order Γ r) : Order Γ r :=
  Function.update σ c (Equiv.swap v b * σ c)

theorem twist_twice (c : Copy Γ r) (v b : Fin r) :
    Function.Involutive (twist c v b) := by sorry

def transposition (c : Copy Γ r) (v b : Fin r) : Equiv.Perm (Order Γ r) :=
  (twist_twice c v b).toPerm

theorem paint_at (c : Copy Γ r) (v b : Fin r) (σ : Order Γ r) (i : Fin r) :
    paint σ c v (.inr b) (c,i) = .inr (if σ c i = v then b else σ c i) := by sorry

theorem paint_same (c : Copy Γ r) (v b : Fin r) (σ : Order Γ r) :
    paint (twist c v b σ) c v (.inr b) = paint σ c v (.inr b) := by sorry

variable [Fintype Γ]

theorem twist_weight (c : Copy Γ r) {v b : Fin r} (h : v ≠ b) (σ : Order Γ r) :
    weight (twist c v b σ) = -weight σ := by sorry

theorem cancel_repeated (x : X) (c : Copy Γ r) {v b : Fin r} (h : v ≠ b) :
    (∑ σ : Order Γ r, weight σ • basis (x,paint σ c v (.inr b))) = 0 := by sorry

theorem copy_empty (x : X) (c : Copy Γ r) (b a : Fin r) :
    act (unit X c (.inr b) (.inl a)) (vacuum Γ r x) = 0 := by sorry

theorem copy_inside (x : X) (c : Copy Γ r) (u v a b : Fin r) :
    act (unit X c (.inr b) (.inl a)) (act (unit X c (.inl u) (.inr v)) (vacuum Γ r x)) =
      if a = u ∧ b = v then vacuum Γ r x else 0 := by sorry

theorem copy_pair (x : X) (e c : Copy Γ r) (u v a b : Fin r) :
    act (unit X e (.inr b) (.inl a)) (act (unit X c (.inl u) (.inr v)) (vacuum Γ r x)) =
      if e = c ∧ a = u ∧ b = v then vacuum Γ r x else 0 := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sum over the r copies in each group. With the normalization 1/r,
exactly r out of r² terms survive the two cross-block actions. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockDomain
open scoped Classical

variable {Γ X : Type*} {r : ℕ} [DecidableEq Γ]

/-- Entry (i,j) of the group-local matrix C = Eᵀ / r. -/
def C (X : Type*) (γ : Γ) (i j : Row r) : Op (Register X Γ r) :=
  (r:ℂ)⁻¹ • ∑ t : Fin r, unit X (γ,t) j i

def F (X : Type*) (γ : Γ) (i j : Fin r) : Op (Register X Γ r) :=
  C X γ (.inr i) (.inl j)

theorem C_star (X : Type*) (γ : Γ) (i j : Row r) : star (C X γ i j) = C X γ j i := by sorry

theorem C_commute (X : Type*) {γ η : Γ} (h : γ ≠ η) (i j k l : Row r) :
    Commute (C X γ i j) (C X η k l) := by sorry

variable [Fintype Γ]

theorem annihilate (x : X) (γ : Γ) (i j : Fin r) :
    act (star (F X γ i j)) (vacuum Γ r x) = 0 := by sorry

theorem contract (hr : r ≠ 0) (x : X) (γ η : Γ) (i j k l : Fin r) :
    act (star (F X γ i j)) (act (F X η k l) (vacuum Γ r x)) =
      if γ = η ∧ i = k ∧ j = l then (r:ℂ)⁻¹ • vacuum Γ r x else 0 := by sorry

theorem matrix_element (hr : r ≠ 0) (x : X) (γ η : Γ) (i j k l : Fin r) :
    inner ℂ (inclusion _ (act (F X γ i j) (vacuum Γ r x)))
      (inclusion _ (act (F X η k l) (vacuum Γ r x))) =
      if γ = η ∧ i = k ∧ j = l then (r:ℂ)⁻¹ else 0 := by sorry

/-- Multiplication by a rank-one test on the right turns a vector
identity into the operator identity used by grouped_commutator. -/
def column (p : X) (v : Vec X) : Op X :=
  ⟨columns (fun i => if p = i then v else 0),
    columns (fun i => star (v i) • basis p), by
      intro x y
      rw [columns_basis,columns_basis]
      by_cases h : p = x <;> simp [h,basis]⟩

theorem column_at (p : X) (v : Vec X) (x : X) : act (column p v) (basis x) =
    if p = x then v else 0 := by sorry

theorem column_action {T : Op X} {v w : Vec X} (p : X) (h : act T v = w) :
    T * column p v = column p w := by sorry

theorem column_zero (p : X) : column p 0 = 0 := by sorry

theorem column_smul (p : X) (α : ℂ) (v : Vec X) : column p (α • v) = α • column p v := by sorry

theorem column_pair (hr : r ≠ 0) (x : X) (p : Register X Γ r) (γ η : Γ) (i j k l : Fin r) :
    star (F X γ i j) * F X η k l * column p (vacuum Γ r x) =
      if γ = η ∧ i = k ∧ j = l then (r:ℂ)⁻¹ • column p (vacuum Γ r x) else 0 := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Group
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Realize the two independent labels and the Walsh interconnection of
Lemma 7.2 in the exterior representation. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective
open FockCoupling (walsh walsh_modulus)
open FockBasis (Alphabet)
open scoped Classical
variable {S : Type*} {g r : ℕ}

abbrev Bank (g r : ℕ) := Config (Bool × Fin g) r
abbrev Data (S : Type*) (g r : ℕ) := S → Alphabet g r
abbrev Joint (S : Type*) (g r : ℕ) := Data S g r × Bank g r
abbrev Units (S : Type*) (g r : ℕ) := Alphabet g r → Alphabet g r → Op (Joint S g r)

def first (S : Type*) (u : Letters g r) (k : Fin r) : Op (Joint S g r) :=
  F (Data S g r) (false,u.1) u.2 k

def second (S : Type*) (k : Fin r) (v : Letters g r) : Op (Joint S g r) :=
  F (Data S g r) (true,v.1) k v.2

def upper (S : Type*) (u v : Letters g r) : Op (Joint S g r) := upperBlock (first S) u v
def lower (S : Type*) (u v : Letters g r) : Op (Joint S g r) := lowerBlock walsh (second S) u v

theorem separated (S : Type*) (u : Letters g r) (k l : Fin r) (v : Letters g r) :
    Commute (first S u k) (second S l v) := by sorry

theorem separated_star (S : Type*) (u : Letters g r) (k l : Fin r) (v : Letters g r) :
    Commute (star (first S u k)) (second S l v) := by sorry

theorem independent (S : Type*) (g r : ℕ) :
    Independent (upper (g:=g) (r:=r) S) (lower S) := by sorry

theorem projected (S : Type*) (γ : Bool × Fin g) (i j : Row r) :
    Commute (P S (Letters g r) (Bank g r)) (C (Data S g r) γ i j) := by sorry

theorem projector_upper (S : Type*) (i j : Letters g r) :
    Commute (P S (Letters g r) (Bank g r)) (upper S i j) := by sorry

theorem projector_lower (S : Type*) (i j : Letters g r) :
    Commute (P S (Letters g r) (Bank g r)) (lower S i j) := by sorry

variable [DecidableEq S]

theorem word_entry (s : S) (u v : Alphabet g r) (γ : Bool × Fin g) (i j : Row r) :
    Commute (wordSite (Bank g r) s u v) (C (Data S g r) γ i j) := by sorry

theorem word_upper (s : S) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (wordSite (Bank g r) s u v) (upper S i j) := by sorry

theorem word_lower (s : S) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (wordSite (Bank g r) s u v) (lower S i j) := by sorry

def representation (g r : ℕ) (s : Finset S) (d : Bool) : Units S g r :=
  if d then dual (wordUnits (Bank g r) s) else wordUnits (Bank g r) s

theorem input_block (g r : ℕ) (s : Finset S) (d : Bool) :
    InputBlock (representation g r s d) (upper S) (lower S)
      (P S (Letters g r) (Bank g r)) := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Interaction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I supplies the hypotheses of the actual grouped commutator.
The result acts on the full data vector and restores every auxiliary slot. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective
open FockCoupling (walsh walsh_modulus)
open scoped Classical
variable {S : Type*} {g r : ℕ}

def generator (A : Units S g r) : Op (Joint S g r) := pulsePair A (upper S) (lower S)
def interaction (A B : Units S g r) : Op (Joint S g r) :=
  hermitianPart (bracket (star (generator A)) (generator B))

def initial (g r : ℕ) : WordSpace S (Letters g r) →ₗ[ℂ] Vec (Joint S g r) :=
  ∑ σ : Order (Bool × Fin g) r, weight σ • embed (fill σ)

theorem initial_ket (x : S → Letters g r) :
    initial g r (ket x) = vacuum (Bool × Fin g) r (Sum.inl ∘ x : Data S g r) := by sorry

theorem restored (x : Data S g r) (hx : clean x) :
    act (P S (Letters g r) (Bank g r)) (vacuum (Bool × Fin g) r x) =
      vacuum (Bool × Fin g) r x := by sorry

theorem on_basis (hr : r ≠ 0) (A B : Units S g r)
    (ha : InputBlock A (upper S) (lower S) (P S (Letters g r) (Bank g r)))
    (hb : InputBlock B (upper S) (lower S) (P S (Letters g r) (Bank g r)))
    (hab : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
    (x : Data S g r) (hx : clean x) :
    let v := vacuum (Bool × Fin g) r x
    act (interaction A B) v = ((g:ℂ)*r)⁻¹ •
      act (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl)) v := by sorry

theorem on_vacuum (hr : r ≠ 0) (A B : Units S g r)
    (ha : InputBlock A (upper S) (lower S) (P S (Letters g r) (Bank g r)))
    (hb : InputBlock B (upper S) (lower S) (P S (Letters g r) (Bank g r)))
    (hab : Independent (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl))
    (v : WordSpace S (Letters g r)) :
    act (interaction A B) (initial g r v) = ((g:ℂ)*r)⁻¹ •
      act (swapSum (block A Sum.inl Sum.inl) (block B Sum.inl Sum.inl)) (initial g r v) := by sorry

variable [DecidableEq S]

/-- Equation (7.5) on two disjoint sets of data sites, including the
contragredient action and arbitrary entangled data. -/
theorem fourfold (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) :
    act (interaction (representation g r s false) (representation g r t d))
      (initial g r v) = initial g r (FockInteraction.target s t d v) := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four phases in Appendix I. The input to the pulse is the entire
matrix of transposed collective units, including the occupied-occupied
and empty-empty blocks. Opposite phases cancel both diagonal blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

def turn (k : Fin 4) : ℂ := Complex.exp ((k.val:ℂ) * (Real.pi / 2 * Complex.I))

theorem turn_eq (k : Fin 4) : turn k = Complex.I^k.val := by sorry

section Phase
variable {R I : Type*} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  [DecidableEq I] [Fintype I]

def D (I R : Type*) [Ring R] [Algebra ℂ R] [DecidableEq I] (z : ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) R := Matrix.fromBlocks 1 0 0 (z • (1 : Matrix I I R))

theorem D_change (z : ℂ) (A B E : Matrix I I R) :
    change (D I R z) (Matrix.fromBlocks A Bᴴ B E) =
      Matrix.fromBlocks A (z • Bᴴ) (star z • B) (star z • (z • E)) := by sorry

theorem opposite (z : ℂ) (A B E : Matrix I I R) :
    (2:ℂ)⁻¹ • (change (D I R z) (Matrix.fromBlocks A Bᴴ B E) -
      change (D I R (-z)) (Matrix.fromBlocks A Bᴴ B E)) =
      phase (star z) (down B) := by sorry

theorem rotate_opposite (z : ℂ) (A B E : Matrix I I R)
    (M : Matrix (I ⊕ I) (I ⊕ I) R) :
    (2:ℂ)⁻¹ • (change (D I R z * M) (Matrix.fromBlocks A Bᴴ B E) -
      change (D I R (-z) * M) (Matrix.fromBlocks A Bᴴ B E)) =
      change M (phase (star z) (down B)) := by sorry

end Phase

def diagonal (S : Type*) (g r : ℕ) (a p : Bool) :
    Matrix (Letters g r) (Letters g r) (Op (Joint S g r)) :=
  Matrix.of fun i j => if i.1 = j.1 then
    C (Data S g r) (a,i.1) (if p then .inr i.2 else .inl i.2) (if p then .inr j.2 else .inl j.2) else 0

def cross (S : Type*) (g r : ℕ) (a : Bool) :
    Matrix (Letters g r) (Letters g r) (Op (Joint S g r)) :=
  Matrix.of (if a then local₂ (second S) else upperBlock (first S))

def full (S : Type*) (g r : ℕ) (a : Bool) : Full (Op (Joint S g r)) g r :=
  Matrix.fromBlocks (diagonal S g r a false) (cross S g r a)ᴴ
    (cross S g r a) (diagonal S g r a true)

theorem cross_apply (S : Type*) (a : Bool) (i j : Letters g r) :
    cross S g r a i j =
      if i.1 = j.1 then C (Data S g r) (a,i.1) (.inr i.2) (.inl j.2) else 0 := by sorry

theorem full_apply (S : Type*) (a p q : Bool) (i j : Letters g r) :
    full S g r a (FockLie.row p i) (FockLie.row q j) =
      if i.1 = j.1 then C (Data S g r) (a,i.1)
        (if p then .inr i.2 else .inl i.2) (if q then .inr j.2 else .inl j.2) else 0 := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact four phases of the collective Hamiltonians recover both
oriented cross-block entries. No oscillator representation enters here. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

def base (S : Type*) (g r : ℕ) (a : Bool) : Full (Op (Joint S g r)) g r :=
  if a then M₂ _ g r else M₁ _ g r

def M (S : Type*) (g r : ℕ) (a : Bool) (z : ℂ) : Full (Op (Joint S g r)) g r :=
  D _ _ z * base S g r a

def H (A : Units S g r) (a : Bool) (z : ℂ) : Op (Joint S g r) :=
  J A (change (M S g r a z) (full S g r a))

def pulse (A : Units S g r) (a : Bool) (k : Fin 4) : Op (Joint S g r) :=
  (-Complex.I) • H A a (turn k)

def channel (A : Units S g r) (a : Bool) : Op (Joint S g r) :=
  J (block A (FockLie.row a) (FockLie.row (!a))) (if a then lower S else upper S)

theorem phase_pair (A : Units S g r) (a : Bool) (z : ℂ) :
    (2:ℂ)⁻¹ • (H A a z - H A a (-z)) =
      J A (change (base S g r a) (phase (star z) (down (cross S g r a)))) := by sorry

variable [DecidableEq S]

theorem rep_adjoint (g r : ℕ) (s : Finset S) (d : Bool) :
    AdjointUnits (representation g r s d) := by sorry

theorem rep_upper (s : Finset S) (d : Bool) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (representation g r s d u v) (upper S i j) := by sorry

theorem rep_lower (s : Finset S) (d : Bool) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (representation g r s d u v) (lower S i j) := by sorry

theorem phase_channel (g r : ℕ) (s : Finset S) (d a : Bool) (z : ℂ) :
    let A := representation g r s d
    (2:ℂ)⁻¹ • ((-Complex.I) • H A a z - (-Complex.I) • H A a (-z)) =
      fieldPulse (star z) (channel A a) := by sorry

def re (A : Units S g r) (a : Bool) : Op (Joint S g r) :=
  (4:ℂ)⁻¹ • (pulse A a 3 - pulse A a 1)

def im (A : Units S g r) (a : Bool) : Op (Joint S g r) :=
  (4:ℂ)⁻¹ • (pulse A a 0 - pulse A a 2)

theorem parts (g r : ℕ) (s : Finset S) (d a : Bool) :
    let A := representation g r s d
    re A a = (2:ℂ)⁻¹ • fieldPulse Complex.I (channel A a) ∧
    im A a = (2:ℂ)⁻¹ • fieldPulse 1 (channel A a) := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Lie
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The real quartic polynomial in the four physical phases gives the
defining and the contragredient interaction on every incoming vector. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective
open scoped Classical
variable {S : Type*} {g r : ℕ}

def quadratic (A : Units S g r) (p : Bool) : Op (Joint S g r) :=
  if p then bracket (re A false) (im A true) + bracket (im A false) (re A true)
  else bracket (re A false) (re A true) - bracket (im A false) (im A true)

def quartic (A B : Units S g r) : Op (Joint S g r) :=
  bracket (quadratic A true) (quadratic B false) - bracket (quadratic A false) (quadratic B true)

variable [DecidableEq S]

theorem channel_eq (g r : ℕ) (s : Finset S) (d a : Bool) :
    let A := representation g r s d
    channel A a = complexPulse (re A a) (im A a) := by sorry

theorem generator_eq (g r : ℕ) (s : Finset S) (d : Bool) :
    let A := representation g r s d
    generator A = complexPulse (quadratic A false) (quadratic A true) := by sorry

theorem parts_skew (g r : ℕ) (s : Finset S) (d a : Bool) :
    let A := representation g r s d
    star (re A a) = -re A a ∧ star (im A a) = -im A a := by sorry

theorem quadratic_skew (g r : ℕ) (s : Finset S) (d : Bool) :
    let A := representation g r s d
    star (quadratic A false) = -quadratic A false ∧
      star (quadratic A true) = -quadratic A true := by sorry

theorem quartic_eq (g r : ℕ) (s t : Finset S) (d : Bool) :
    let A := representation g r s false
    let B := representation g r t d
    (-Complex.I) • interaction A B = quartic A B := by sorry

theorem quartic_action (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool)
    (v : WordSpace S (Letters g r)) :
    act (quartic (representation g r s false) (representation g r t d)) (initial g r v) =
      initial g r ((-Complex.I) • FockInteraction.target s t d v) := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The four exterior phases give a sum of 128 signed Lie monomials.
Each monomial has coefficient 1/256 after resolving all four channels. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective
open FockExpansion (Signed Expansion)
open FockLie (κ κ_fourth)
open scoped Classical
variable {S : Type*} {g r : ℕ}

def allowed (A B : Units S g r) (x : Op (Joint S g r)) : Prop :=
  ∃ (a : Bool) (k : Fin 4), x = pulse A a k ∨ x = pulse B a k

def ratio : ℂ := 4*κ

theorem ratio_four : ratio^4 = 4 := by sorry

theorem quadratic_terms {A : Units S g r} {p : Op (Joint S g r) → Prop}
    (h : ∀ a k, p (pulse A a k)) (b : Bool) :
    Expansion p 2 8 ((ratio*ratio) • quadratic A b) := by sorry

theorem quartic_terms (A B : Units S g r) :
    Expansion (allowed A B) 4 128 ((4:ℂ) • quartic A B) := by sorry

theorem bounded_real_combination (A B : Units S g r) :
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Joint S g r)),
      Fintype.card I = 128 ∧ (∀ i, Signed (allowed A B) 4 (f i)) ∧
      quartic A B = (256:ℂ)⁻¹ • ∑ i, f i := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Hermiticity and unitarity of the untwisted and phase-twisted physical
matrices. The Walsh matrix is unitary for a power-of-two group count. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

theorem turn_modulus (k : Fin 4) : star (turn k) * turn k = 1 := by sorry

theorem D_unitary (I R : Type*) [Fintype I] [DecidableEq I] [Ring R]
    [StarRing R] [Algebra ℂ R] [StarModule ℂ R] (k : Fin 4) :
    (D I R (turn k))ᴴ * D I R (turn k) = 1 ∧ D I R (turn k) * (D I R (turn k))ᴴ = 1 := by sorry

theorem M_unitary (S : Type*) (p r : ℕ) (a : Bool) (k : Fin 4) :
    let U := M S (2^p) r a (turn k)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by sorry

theorem diagonal_star (S : Type*) (g r : ℕ) (a p : Bool) :
    (diagonal S g r a p)ᴴ = diagonal S g r a p := by sorry

theorem full_star (S : Type*) (g r : ℕ) (a : Bool) :
    (full S g r a)ᴴ = full S g r a := by sorry

section Independence
variable {R I : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [StarModule ℂ R] [DecidableEq I] [Fintype I]

omit [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [DecidableEq I] in
theorem independent_mul {A : I → I → R} {U V : Matrix I I R}
    (hu : Independent A U) (hv : Independent A V) : Independent A (U*V : Matrix I I R) := by sorry

omit [Algebra ℂ R] [StarModule ℂ R] [DecidableEq I] [Fintype I] in
theorem independent_conj {A : I → I → R} {U : Matrix I I R}
    (ha : AdjointUnits A) (hu : Independent A U) : Independent A Uᴴ := by sorry

omit [StarRing R] [StarModule ℂ R] [Fintype I] in
theorem independent_D (A : I ⊕ I → I ⊕ I → R) (z : ℂ) : Independent A (D I R z) := by sorry

end Independence

theorem independent_base (A : Units S g r) (a : Bool) : Independent A (base S g r a) := by sorry

variable [DecidableEq S]

theorem independent_full (g r : ℕ) (s : Finset S) (d a : Bool) :
    Independent (representation g r s d) (full S g r a) := by sorry

theorem H_star (g r : ℕ) (s : Finset S) (d a : Bool) (z : ℂ) :
    star (H (representation g r s d) a z) = H (representation g r s d) a z := by sorry

theorem pulse_skew (g r : ℕ) (s : Finset S) (d a : Bool) (k : Fin 4) :
    star (pulse (representation g r s d) a k) = -pulse (representation g r s d) a k := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I, vacuum identity and phase synthesis. The same signed list
works on all input amplitudes. Every elementary pulse has an explicit
group-local matrix before the word-level change of basis. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords FockDomain Collective
open FockExpansion (Signed)
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

theorem initial_basis_inner (x y : S → Letters g r) :
    inner ℂ (inclusion _ (initial g r (ket x))) (inclusion _ (initial g r (ket y))) =
      inner ℂ (inclusion _ (ket x)) (inclusion _ (ket y)) := by sorry

theorem initial_inner (v w : WordSpace S (Letters g r)) :
    inner ℂ (inclusion _ (initial g r v)) (inclusion _ (initial g r w)) =
      inner ℂ (inclusion _ v) (inclusion _ w) := by sorry

theorem initial_norm (v : WordSpace S (Letters g r)) :
    ‖inclusion _ (initial g r v)‖ = ‖inclusion _ v‖ := by sorry

variable [DecidableEq S]

theorem vacuum_identity (hr : r ≠ 0) (s t : Finset S) (hst : Disjoint s t) (d : Bool) :
    let A := representation g r s false
    let B := representation g r t d
    (∀ v : WordSpace S (Letters g r), ‖inclusion _ (initial g r v)‖ = ‖inclusion _ v‖) ∧
    (∀ v, act (interaction A B) (initial g r v) = initial g r (FockInteraction.target s t d v)) ∧
    (∀ x, allowed A B x → star x = -x) ∧
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Joint S g r)), Fintype.card I = 128 ∧
      (∀ i, Signed (allowed A B) 4 (f i)) ∧
      (-Complex.I) • interaction A B = (256:ℂ)⁻¹ • ∑ i, f i ∧
      ∀ v, act ((256:ℂ)⁻¹ • ∑ i, f i) (initial g r v) =
        initial g r ((-Complex.I) • FockInteraction.target s t d v) := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Grouped
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Appendix I, group pulses. Regroup the two alphabet sets into g
local alphabets of size 2r. The auxiliary units include every site
in all r alternating copies, with no normalization inside the units. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

def alphabet (g r : ℕ) : Fin g × Row r ≃ Alphabet g r :=
  Equiv.prodSumDistrib _ _ _

def sector (A : Units S g r) (γ : Fin g) (i j : Row r) :=
  A (alphabet g r (γ,i)) (alphabet g r (γ,j))

def auxiliary (S : Type*) (r : ℕ) (a : Bool) (γ : Fin g) (i j : Row r) :
    Op (Joint S g r) :=
  ∑ t : Fin r, unit (Data S g r) ((a,γ),t) i j

theorem group_entry (S : Type*) (a : Bool) (γ η : Fin g) (i j : Row r) :
    full S g r a (alphabet g r (γ,i)) (alphabet g r (η,j)) =
      if γ = η then (r:ℂ)⁻¹ • auxiliary S r a γ j i else 0 := by sorry

theorem group_exchange (A : Units S g r) (a : Bool) :
    J A (full S g r a) =
      (r:ℂ)⁻¹ • ∑ γ : Fin g, swapSum (sector A γ) (auxiliary S r a γ) := by sorry

theorem group_contraction (A : Units S g r) (a : Bool) :
    J (dual A) (full S g r a) =
      -(r:ℂ)⁻¹ • ∑ γ : Fin g, contractSum (sector A γ) (auxiliary S r a γ) := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Pulse Scalar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The phase-twisted Walsh change is genuinely a scalar letter matrix.
Move its two coefficients across the operator-valued coupling. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.ExteriorPulse
open Fock FockWords Collective FockBasis
open scoped Classical Matrix
variable {S : Type*} {g r : ℕ}

def scalarBase (g r : ℕ) (a : Bool) : Full ℂ g r :=
  if a then M₂ _ g r else M₁ _ g r

def scalarM (g r : ℕ) (a : Bool) (z : ℂ) : Full ℂ g r :=
  D _ _ z * scalarBase g r a

theorem scalar_unitary (p r : ℕ) (a : Bool) (k : Fin 4) :
    let U := scalarM (2^p) r a (turn k)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by sorry

theorem scalar_D (S : Type*) (z : ℂ) (i j : Alphabet g r) :
    D _ (Op (Joint S g r)) z i j =
      algebraMap ℂ _ (D _ ℂ z i j) := by sorry

theorem scalar_base (S : Type*) (a : Bool) (i j : Alphabet g r) :
    base S g r a i j = algebraMap ℂ _ (scalarBase g r a i j) := by sorry

theorem scalar_M (S : Type*) (a : Bool) (z : ℂ) (i j : Alphabet g r) :
    M S g r a z i j = algebraMap ℂ _ (scalarM g r a z i j) := by sorry

theorem change_entry (a : Bool) (z : ℂ) (X : Full (Op (Joint S g r)) g r)
    (i j : Alphabet g r) :
    let U := scalarM g r a z
    change (M S g r a z) X i j =
      ∑ x, ∑ y, (star (U x i) * U y j) • X x y := by sorry

def rotated (U : Full ℂ g r) (A : Units S g r) : Units S g r :=
  fun x y => ∑ i, ∑ j, (star (U x i) * U y j) • A i j

theorem rotated_J (A : Units S g r) (a : Bool) (z : ℂ) :
    H A a z = J (rotated (scalarM g r a z) A) (full S g r a) := by sorry

theorem rotated_dual (A : Units S g r) (U : Full ℂ g r) :
    rotated U (dual A) = dual (rotated Uᴴᵀ A) := by sorry

/-- The second word in the contragredient representation uses the
entrywise conjugate change of basis and a negative contraction. -/
theorem H_grouped (A : Units S g r) (a : Bool) (z : ℂ) :
    let U := scalarM g r a z
    H A a z =
      (r:ℂ)⁻¹ • ∑ γ : Fin g, swapSum (sector (rotated U A) γ) (auxiliary S r a γ) ∧
    H (dual A) a z =
      -(r:ℂ)⁻¹ • ∑ γ : Fin g, contractSum (sector (rotated Uᴴᵀ A) γ) (auxiliary S r a γ) := by sorry

end FourierSchur.ExteriorPulse

end
end

-- Exterior Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Matrix coefficients in the alternating tensor, in the order of the
auxiliary occurrences in a Haar loop. The label and the set of an entry
are fixed before its row and column coordinates are summed. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse Fock FockDomain HaarLoops
open scoped Classical
variable {Γ V X : Type*} {b c g r : ℕ}

def row (p : Bool) (i : Fin r) : Row r := if p then .inr i else .inl i

theorem row_eq (p q : Bool) (i j : Fin r) : row p i = row q j ↔ p = q ∧ i = j := by sorry

def expect (v : Vec X) : Op X →ₗ[ℂ] ℂ where
  toFun T := inner ℂ (inclusion _ v) (inclusion _ (act T v))
  map_add' T U := by rw [act_add,map_add,inner_add_right]
  map_smul' z T := by rw [act_smul,map_smul,inner_smul_right]; rfl

theorem expect_adj (v : Vec X) (T U : Op X) :
    expect v (T*U) = inner ℂ (inclusion _ (act (star T) v)) (inclusion _ (act U v)) := by sorry

variable [DecidableEq Γ]

def entry (X : Type*) (γ : Γ) (p q : Bool) (x y : Fin r) :
    Op (Register X Γ r) := C X γ (row p x) (row q y)

variable [Fintype Γ]

def moment (x : X) (L : List V) (p q : V → Bool)
    (γ : V → Γ) (i j : V → Fin r) : ℂ :=
  expect (vacuum Γ r x) ((L.map fun u => entry X (γ u) (p u) (q u) (i u) (j u)).prod)

def rawKernel (a p q : Fin c → Bool) (i o : Labels b c g r) : ℂ :=
  moment () (List.finRange c) p q (fun u => (a u,o.1 (.inr u)))
    (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u))

def slot (X : Type*) (a p q idle : Bool) (u : Fin g) (i j : Fin r) :
    Op (Register X (Bool × Fin g) r) :=
  if idle then (if i = j then 1 else 0) else entry X (a,u) p q i j

def auxKernel (a p q idle : Fin c → Bool) (i o : Labels b c g r) : ℂ :=
  expect (vacuum (Bool × Fin g) r ()) ((List.ofFn fun u =>
    slot Unit (a u) (p u) (q u) (idle u) (o.1 (.inr u)) (i.2 (.inr u)) (o.2 (.inr u))).prod)

end FourierSchur.ExteriorSeed

end
end

-- Exterior Seed Rule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Triangular vacuum rules and the Lie relation for transposed units. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace FourierSchur.ExteriorSeed
open ExteriorPulse Fock FockDomain Collective
open scoped Classical
variable {Γ X : Type*} {r : ℕ} [DecidableEq Γ]

theorem site_mul (X : Type*) (s : Slot Γ r) (i j k l : Row r) :
    ExteriorPulse.site X s i j * ExteriorPulse.site X s k l =
      if j = k then ExteriorPulse.site X s i l else 0 := by sorry

theorem law_sum {I R : Type*} [DecidableEq I] [Ring R] {Z : Type*} [DecidableEq Z]
    (s : Finset Z) (E : Z → I → I → R) (h : ∀ z, UnitsLaw (E z))
    (hc : ∀ z t, z ≠ t → ∀ i j k l, Commute (E z i j) (E t k l)) :
    UnitsLaw (fun i j => ∑ z ∈ s, E z i j) := by sorry

theorem one_law (X : Type*) (z : Copy Γ r) : UnitsLaw (unit X z) := by sorry

theorem group_law (X : Type*) (γ : Γ) :
    UnitsLaw (fun i j : Row r => ∑ t : Fin r, unit X (γ,t) i j) := by sorry

theorem bracket_C (X : Type*) (γ η : Γ) (i j k l : Row r) :
    bracket (C X γ i j) (C X η k l) = (r:ℂ)⁻¹ •
      ((if γ = η ∧ i = l then C X η k j else 0) -
        (if γ = η ∧ k = j then C X η i l else 0)) := by sorry

variable [Fintype Γ]

theorem occupied (x : X) (c : Copy Γ r) (i j : Fin r) :
    act (unit X c (.inr i) (.inr j)) (vacuum Γ r x) =
      if i = j then vacuum Γ r x else 0 := by sorry

theorem right_zero (x : X) (γ : Γ) (q : Bool) (i j : Fin r) :
    act (entry X γ false q i j) (vacuum Γ r x) = 0 := by sorry

theorem left_diagonal (hr : r ≠ 0) (x : X) (γ : Γ) (q : Bool) (i j : Fin r) :
    act (star (entry X γ true q i j)) (vacuum Γ r x) =
      if q = true ∧ i = j then vacuum Γ r x else 0 := by sorry

theorem expect_one (x : X) :
    expect (vacuum Γ r x) 1 = 1 := by sorry

theorem expect_left (hr : r ≠ 0) (x : X) (γ : Γ) (q : Bool) (i j : Fin r)
    (U : Op (Register X Γ r)) :
    expect (vacuum Γ r x) (entry X γ true q i j * U) =
      if q = true ∧ i = j then expect (vacuum Γ r x) U else 0 := by sorry

theorem expect_bracket (x : X) (γ : Γ) (q : Bool) (i j : Fin r)
    (U : Op (Register X Γ r)) :
    expect (vacuum Γ r x) (entry X γ false q i j * U) =
      expect (vacuum Γ r x) (bracket (entry X γ false q i j) U) := by sorry

end FourierSchur.ExteriorSeed

end
end
