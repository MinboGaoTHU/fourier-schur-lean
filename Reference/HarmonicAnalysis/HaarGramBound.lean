import Reference.HarmonicAnalysis.HaarBound
import Reference.HarmonicAnalysis.HaarDesign
import Mathlib.Data.Matrix.Basis
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.Tactic.FinCases

-- Haar Gram Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Initial norm bound for open products on the word–oscillator domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops.OpenProduct
open FourierSchur.Haar HaarTrace Assignment Finset
open scoped Classical Matrix.Norms.L2Operator

attribute [local instance 9000] space_complete

variable {b c g r n k l d m u : ℕ}
variable (P : OpenProduct b c g r n)

/-- The entry of the open product on the algebraic tensor domain.
Every internal alphabet index is summed and both outer indices are free. -/
def matrix (k l : ℕ) (U : Group (g*r)) :=
  Term.matrix (Packet.term ∘ P.packet k l U)

def dagger (k l : ℕ) (U : Group (g*r)) :=
  Term.dagger (Packet.term ∘ P.packet k l U)

theorem matrix_adjoint (k l : ℕ) (U : Group (g*r)) (i j : Alphabet g r)
    (x y : Domain (States k l g r) g r) :
    inner ℂ x (P.dagger k l U i j y) = inner ℂ (P.matrix k l U j i x) y := by sorry

theorem norm_trace (D : Design (g*r)) (ψ : States k l g r) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l (D.U z) i j (initial g r (retained D ψ z))‖ ^ 2) =
      (∑ z, inner ℂ (initial g r (retained D ψ z))
        (Matrix.trace (P.dagger k l (D.U z) * P.matrix k l (D.U z))
          (initial g r (retained D ψ z)))).re := by sorry

theorem trace_cycle (U : Group (g*r)) (ψ : States k l g r) :
    inner ℂ (initial g r ψ) (Matrix.trace (P.dagger k l U * P.matrix k l U) (initial g r ψ)) =
      inner ℂ ψ (P.closed.expanded U k l ψ) := by sorry

theorem norm_cycle (D : Design (g*r)) (ψ : States k l g r) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l (D.U z) i j (initial g r (retained D ψ z))‖ ^ 2) =
      (∑ z, inner ℂ (retained D ψ z) (P.closed.expanded (D.U z) k l (retained D ψ z))).re := by sorry

/-- (H.1), in the common random basis of the data blocks. The coherent
seed is retained in every matrix entry. -/
theorem estimate [NeZero g] [NeZero r]
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l (D.U z) i j (initial g r (retained D ψ z))‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

end FourierSchur.HaarLoops.OpenProduct

end
end

-- Haar Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Restoring the physical paired input of (7.6) in the norm estimate -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator

variable {b c g r n k l d m u : ℕ}

theorem ordered_move {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Op H) (F G : Fin b → Op H) (h : ∀ i x, F i (B x) = B (G i x)) (x : H) :
    ordered F (B x) = B (ordered G x) := by sorry

theorem trivial_block {s : ℕ} {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    (A : Fin s → Fin s → E) (i j : Fin s) : conjugateBlock 1 A i j = A i j := by sorry

namespace Closed
variable (Q : Closed b c g r n) (U : Group (g*r)) (ψ : States k l g r)

theorem data_move (z : Sets b c) (i o : Labels b c g r) :
    Q.dataProduct 1 z k l i o (HaarPair.basisChange k l Q.dual U ψ) =
      HaarPair.basisChange k l Q.dual U (Q.dataProduct U z k l i o ψ) := by sorry

theorem expanded_move :
    Q.expanded 1 k l (HaarPair.basisChange k l Q.dual U ψ) =
      HaarPair.basisChange k l Q.dual U (Q.expanded U k l ψ) := by sorry

end Closed

namespace OpenProduct
variable (P : OpenProduct b c g r n)

/-- Initial state in each retained seed coordinate of (7.6). -/
def physical (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) (z : Fin D.n) :=
  initial g r (HaarPair.basisChange k l dual (D.U z) (retained D ψ z))

theorem physical_trace (D : Design (g*r)) (ψ : States k l g r) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l 1 i j (physical P.dual D ψ z)‖ ^ 2) =
      (∑ z, inner ℂ (physical P.dual D ψ z)
        (Matrix.trace (P.dagger k l 1 * P.matrix k l 1) (physical P.dual D ψ z))).re := by sorry

theorem physical_cycle (D : Design (g*r)) (ψ : States k l g r) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l 1 i j (physical P.dual D ψ z)‖ ^ 2) =
      (∑ z, inner ℂ (retained D ψ z) (P.closed.expanded (D.U z) k l (retained D ψ z))).re := by sorry

/-- (H.1) for the seed-independent matrix on the actual paired seed state. -/
theorem physical_estimate [NeZero g] [NeZero r]
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l 1 i j (physical P.dual D ψ z)‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

theorem physical_padded [NeZero g] [NeZero r]
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 3*d) (hb : b ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ i, ∑ j, ∑ z, ‖P.matrix k l 1 i j (physical P.dual D ψ z)‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Splice Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Internal index expansion of a product with a numerical connector -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset Assignment
open scoped Classical Matrix.Norms.L2Operator
variable {a b c d n m g r k l : ℕ}

theorem halves_cases {p : Fin (a+b) → Prop}
    (h : ∀ x : Fin a, p (x.castAdd b)) (h' : ∀ y : Fin b, p (y.natAdd a)) : ∀ z, p z := by sorry

theorem ordered_join {E : Type*} [Monoid E] (f : Fin a → E) (h : Fin b → E)
    (r : Fin (a+b) → E) (hf : ∀ i, r (i.castAdd b) = f i)
    (hh : ∀ i, r (i.natAdd a) = h i) :
    ordered r = ordered f * ordered h := by sorry

theorem inl_lhs (i : Fin a) :
    (Sum.inl (i.castAdd b) : Ports (a+b) (c+d)) = lhs b d (c:=c) (.inl i) := by sorry

theorem inl_rhs (i : Fin b) :
    (Sum.inl (i.natAdd a) : Ports (a+b) (c+d)) = rhs a c (d:=d) (.inl i) := by sorry

theorem inr_lhs (i : Fin c) :
    (Sum.inr (i.castAdd d) : Ports (a+b) (c+d)) = lhs b d (a:=a) (.inr i) := by sorry

theorem inr_rhs (i : Fin d) :
    (Sum.inr (i.natAdd c) : Ports (a+b) (c+d)) = rhs a c (b:=b) (.inr i) := by sorry

namespace OpenProduct

variable (P : OpenProduct a c g r n) (Q : OpenProduct b d g r m)
  (A : Numerical g r) (u : Assignment a c g r) (v : Assignment b d g r)

def join : OpenProduct (a+b) (c+d) g r (n+m) where
  plan := P.plan.splice Q.plan
  path := P.path.map (lhs b d) ++ Q.path.map (rhs a c)
  chain := P.plan.read_splice Q.plan P.chain Q.chain
  full := forall_ports
    (fun x => List.mem_append.mpr (.inl (List.mem_map_of_mem (P.full x))))
    (fun y => List.mem_append.mpr (.inr (List.mem_map_of_mem (Q.full y))))
  N := combine (fun x => if x = P.plan.last then A else P.N x) Q.N
  dual := P.dual
  which := Fin.append P.which Q.which
  momentum := Fin.append P.momentum Q.momentum
  adjoint := Fin.append P.adjoint Q.adjoint
  array := Fin.append P.array Q.array
  idle := Fin.append P.idle Q.idle

def pin (h : n ≤ 1) : OpenProduct a c g r 0 :=
  {P with plan := P.plan.pin, chain := P.plan.read_pin P.chain h}

theorem join_row : (P.join Q A).row (splice u v) = P.row u := by sorry

theorem join_col : (P.join Q A).col (splice u v) = Q.col v := by sorry

theorem join_data (hd : P.dual = Q.dual) :
    (P.join Q A).data (splice u v) k l 1 = P.data u k l 1 * Q.data v k l 1 := by sorry

theorem join_aux :
    (P.join Q A).aux (splice u v) = P.aux u * Q.aux v := by sorry

theorem join_sets :
    (P.join Q A).setOK (splice u v) ↔ P.setOK u ∧ Q.setOK v := by sorry

theorem join_local : localOK (splice u v) ↔ localOK u ∧ localOK v := by sorry

theorem join_pins :
    (P.join Q A).pinOK (splice u v) ↔ P.pinOK u ∧ Q.pinOK v := by sorry

theorem join_permits :
    (P.join Q A).permits (splice u v) ↔ P.permits u ∧ Q.permits v := by sorry

theorem pin_permits (h : n ≤ 1) :
    (P.pin h).permits u ↔ P.permits u ∧ (P.row u).2.1 = (P.col u).2.1 := by sorry

theorem join_left (x : Ports a c) :
    (P.join Q A).cost (splice u v) (lhs b d x) =
      (if x = P.plan.last then A.matrix (P.col u) (Q.row v) else 1) * P.cost u x := by sorry

theorem join_right (y : Ports b d) :
    (P.join Q A).cost (splice u v) (rhs a c y) = Q.cost v y := by sorry

theorem join_weight :
    (P.join Q A).weight (splice u v) =
      A.matrix (P.col u) (Q.row v) * P.weight u * Q.weight v := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Initial Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The initial weighted Hilbert-sum and trace estimates for Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar Finset
open scoped Classical

variable {b c g r n k l d m u : ℕ}

def radius (m : ℕ) : ℝ := (16*((m:ℝ)+1))^8

theorem radius_bound (h : d ≤ m+1) :
    (16*d:ℝ)^(16*d) ≤ (radius m ^ d) ^ 2 := by sorry

def momentWeight (m g d u : ℕ) : ℝ := radius m ^ d * (g:ℝ)^u

theorem weight_nonneg (m g d u : ℕ) : 0 ≤ momentWeight m g d u := by sorry

theorem weight_mul (m g a b i j : ℕ) :
    momentWeight m g (a+b) (i+j) = momentWeight m g a i * momentWeight m g b j := by sorry

theorem weight_pinched (m g a : ℕ) :
    momentWeight m g a 1 = g * momentWeight m g a 0 := by sorry

namespace OpenProduct

abbrev Seed (k l g r : ℕ) (D : Design (g*r)) :=
  PiLp 2 (fun _ : Fin D.n => Domain (States k l g r) g r)

variable (P : OpenProduct b c g r n)
    (A B : Numerical g r) (D : Design (g*r)) (ψ : States k l g r)

/-- A complete open product, including independent numerical strings on
each side. The vector in each entry retains all seed coordinates. -/
def entries (i j : Alphabet g r) : Seed k l g r D :=
  WithLp.toLp 2 (Numerical.sandwich A B
    (fun x y z => P.matrix k l 1 x y (physical P.dual D ψ z)) i j)

def E : PiLp 2 (fun _ : Alphabet g r × Alphabet g r => Seed k l g r D) :=
  WithLp.toLp 2 (fun p => P.entries A B D ψ p.1 p.2)

def trace : Seed k l g r D := ∑ i, P.entries A B D ψ i i

theorem energy_eq :
    ‖P.E A B D ψ‖ ^ 2 = ∑ i, ∑ j, ‖P.entries A B D ψ i j‖ ^ 2 := by sorry

theorem energy_trace :
    ‖P.trace A B D ψ‖ ^ 2 ≤ (2 * ((g*r:ℕ):ℝ)) * ‖P.E A B D ψ‖ ^ 2 := by sorry

variable [NeZero g] [NeZero r]

theorem h_one
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    (hD : D.Good (4*m) (Real.exp (-(C*m*L)))) (hψ : ‖ψ‖ = 1) :
    ‖P.E A B D ψ‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

theorem h_one_padded
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 3*d) (hb : b ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    (hD : D.Good (4*m) (Real.exp (-(C*m*L)))) (hψ : ‖ψ‖ = 1) :
    ‖P.E A B D ψ‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by sorry

theorem initial_weight
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ d) (hn : n ≤ u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    (hD : D.Good (4*m) (Real.exp (-(C*m*L)))) (hψ : ‖ψ‖ = 1) :
    ‖P.E A B D ψ‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * momentWeight m g d u ∧
    ‖P.trace A B D ψ‖ ≤ 2 * ((g*r:ℕ):ℝ) * momentWeight m g d u := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Zero
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The purely numerical case of H.1, including nested numerical pinchings -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix TensorProduct

variable {k l g r s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem norm_smul_inner (a : ℂ) (x : H) : ‖a • x‖ = ‖a‖ * ‖x‖ := by sorry

theorem ket_norm {X : Type*} (x : X) :
    ‖FockDomain.inclusion _ (Fock.basis x)‖ = 1 := by sorry

theorem initial_norm (g r : ℕ) (ψ : H) : ‖initial g r ψ‖ = ‖ψ‖ := by sorry

theorem physical_energy (D : Design (g*r)) (dual : Bool) (ψ : States k l g r) (h : ‖ψ‖ = 1) :
    (∑ z, ‖OpenProduct.physical dual D ψ z‖^2) = 1 := by sorry

theorem diagonal_bound {A : Mat s} (h : IsContraction A) :
    IsContraction (Matrix.diagonal (fun i => A i i)) := by sorry

namespace Numerical

def pinch (A : Numerical g r) : Numerical g r where
  next := A.next
  A i := Matrix.diagonal (fun x => A.A i x x)
  B := A.B
  ha i := diagonal_bound (A.ha i)
  hb := A.hb

theorem pinch_matrix (A : Numerical g r) (x y : Alphabet g r) :
    A.pinch.matrix x y = if x.2.1 = y.2.1 then A.matrix x y else 0 := by sorry

theorem frobenius (A : Numerical g r) :
    (∑ i, ∑ j, ‖A.matrix i j‖ ^ 2) ≤ 2 * ((g*r:ℕ):ℝ) := by sorry

theorem empty_estimate (A : Numerical g r) (D : Design (g*r)) (dual : Bool)
    (ψ : States k l g r) (h : ‖ψ‖ = 1) :
    (∑ i, ∑ j, ∑ z, ‖A.matrix i j • OpenProduct.physical dual D ψ z‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) := by sorry

end Numerical
end FourierSchur.HaarLoops

end
end

-- Haar Splice Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Matrix semantics of adjoining a numerical string and of pinching -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset Assignment
open scoped Classical Matrix.Norms.L2Operator TensorProduct
variable {a b c d n m g r k l : ℕ}

abbrev Register (k l g r : ℕ) := Domain (States k l g r) g r

abbrev Form (k l g r : ℕ) :=
  Matrix (Alphabet g r) (Alphabet g r) (Module.End ℂ (Register k l g r))

def Numerical.lift (A : Numerical g r) (k l : ℕ) : Form k l g r :=
  Matrix.of fun x y => A.matrix x y • (1 : Module.End ℂ (Register k l g r))

theorem Numerical.lift_unit : (Numerical.unit g r).lift k l = 1 := by sorry

theorem Numerical.lift_append (A B : Numerical g r) :
    (A.append B).lift k l = A.lift k l * B.lift k l := by sorry

def pinchForm (M : Form k l g r) : Form k l g r :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then M x y else 0

theorem applyPair_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A C : Op H) (B D : Fock.Op (Joint g r)) :
    applyPair (A * C) (B * D) = applyPair A B * applyPair C D := by sorry

theorem applyPair_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    applyPair (1 : Op H) (1 : Fock.Op (Joint g r)) = 1 := by sorry

theorem applyPair_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : Op H) :
    applyPair A (0 : Fock.Op (Joint g r)) = 0 := by sorry

namespace OpenProduct

variable (P : OpenProduct a c g r n) (Q : OpenProduct b d g r m)
  (A : Numerical g r) (u : Assignment a c g r) (v : Assignment b d g r)

def value (u : Assignment a c g r) (k l : ℕ) : Module.End ℂ (Register k l g r) :=
  (if P.permits u then P.weight u else 0) • applyPair (P.data u k l 1) (P.aux u)

theorem matrix_apply (i j : Alphabet g r) :
    P.matrix k l 1 i j = ∑ u, if P.row u = i ∧ P.col u = j then P.value u k l else 0 := by sorry

theorem matrix_single :
    P.matrix k l 1 = ∑ u, Matrix.single (P.row u) (P.col u) (P.value u k l) := by sorry

theorem join_value (hd : P.dual = Q.dual) :
    (P.join Q A).value (splice u v) k l =
      P.value u k l * (A.lift k l (P.col u) (Q.row v)) * Q.value v k l := by sorry

theorem join_matrix (hd : P.dual = Q.dual) :
    (P.join Q A).matrix k l 1 = P.matrix k l 1 * A.lift k l * Q.matrix k l 1 := by sorry

theorem pin_value (h : n ≤ 1) :
    (P.pin h).value u k l =
    if (P.row u).2.1 = (P.col u).2.1 then P.value u k l else 0 := by sorry

theorem pin_matrix (h : n ≤ 1) : (P.pin h).matrix k l 1 = pinchForm (P.matrix k l 1) := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Derivative Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A common bound on all coordinate commutators in Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Haar HaarLoops HaarTrace Collective
open scoped Matrix.Norms.L2Operator Classical TensorProduct

attribute [local instance 9000] space_complete

variable {g r k l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem tensor_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : Op H) (v : H ⊗[ℂ] K) :
    ‖A.rTensor K v‖ ≤ ‖A‖ * ‖v‖ := by sorry

theorem map_bound (g r : ℕ) (A : Op H) (v : Domain H g r) :
    ‖dataMap H g r A v‖ ≤ ‖A‖ * ‖v‖ := by sorry

namespace Pulse
variable [NeZero g] [NeZero r] (p : Pulse g r)

theorem collective_bound (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (i j : Letter g r) :
    ‖p.inBasis k l i j‖ ≤ 3 * ((g*r:ℕ):ℝ) := by sorry

theorem entry_bound (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (i j : Letter g r)
    (v : D k l g r) : ‖p.T' k l i j v‖ ≤ 3 * ((g*r:ℕ):ℝ) * ‖v‖ := by sorry

theorem coordinate_bound (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (t : Bool) (x : Mode g r) (v : D k l g r) :
    ‖(Complex.I • bracket (p.H k l) (X k l t x)) v‖ ≤ 3 * ((g*r:ℕ):ℝ) * ‖v‖ := by sorry

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Leaves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The three one-occurrence matrices in the normal form -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {a b c d n m g r k l : ℕ}

def dataForm (k l g r : ℕ) (dual which : Bool) : Form k l g r :=
  Matrix.of fun x y => applyPair (letter k l 1 dual which x y) 1

def fieldForm (k l g r : ℕ) (q t h : Bool) : Form k l g r :=
  Matrix.of fun x y =>
    if blockOK false t (x.1,y.1) ∧ x.2.1 = y.2.1 then
      applyPair 1 (oscillator q t h x y) else 0

namespace OpenProduct

def singleData (g r : ℕ) (dual which : Bool) : OpenProduct 1 0 g r 1 where
  plan := ⟨1,.inl 0,[]⟩
  path := [.inl 0]
  chain := .data 0
  full := by
    rintro (x|x)
    · simp [Subsingleton.elim x 0]
    · exact x.elim0
  N _ := Numerical.unit g r
  dual := dual
  which _ := which
  momentum := Fin.elim0
  adjoint := Fin.elim0
  array := Fin.elim0

def singleAux (g r : ℕ) (dual q t h free : Bool) : OpenProduct 0 1 g r 0 where
  plan := ⟨1,.inr 0,[]⟩
  path := [.inr 0]
  chain := .auxiliary 0
  full := by
    rintro (x|x)
    · exact x.elim0
    · simp [Subsingleton.elim x 0]
  N _ := Numerical.unit g r
  dual := dual
  which := Fin.elim0
  momentum _ := q
  adjoint _ := t
  array _ := h
  idle _ := free

def identity (g r : ℕ) (dual : Bool) : OpenProduct 0 1 g r 0 :=
  singleAux g r dual false false false true

def constant (b c : ℕ) (x y : Alphabet g r) : Assignment b c g r := (fun _ => x, fun _ => y)

theorem lone (P : OpenProduct b c g r n) (h : P.path = [P.plan.first]) (x y : Alphabet g r) :
    P.matrix k l 1 x y =
      if P.permits (constant b c x y) then
        applyPair (P.data (constant b c x y) k l 1) (P.aux (constant b c x y)) else 0 := by sorry

theorem lone_data (dual w : Bool) :
    (singleData g r dual w).matrix k l 1 = dataForm k l g r dual w := by sorry

theorem lone_aux (dual q t h free : Bool) (x y : Alphabet g r) :
    (singleAux g r dual q t h free).matrix k l 1 x y =
      if blockOK free t (x.1,y.1) ∧ x.2.1 = y.2.1 then
        applyPair 1 (oscillatorOrId q t h free x y) else 0 := by sorry

theorem lone_field (dual q t h : Bool) :
    (singleAux g r dual q t h false).matrix k l 1 = fieldForm k l g r q t h := by sorry

theorem lone_identity (dual : Bool) : (identity g r dual).matrix k l 1 = 1 := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Pinches
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Eliminating pinches which expose no data occurrence

An exact finite average suffices. The two signs at the endpoints always
use the same table, independently of the seed.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical
variable {g r k l : ℕ}

def Numerical.signs (σ : Signs g) (r : ℕ) : Numerical g r where
  next := 1
  A _ := Matrix.diagonal (sign σ)
  B _ := 1
  ha _ := by
    intro v
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    simp [mix,Matrix.diagonal_apply,sign_norm]
  hb _ v := by rw [mix_one]

theorem Numerical.lift_signs (σ : Signs g) (i j : Alphabet g r) :
    (signs σ r).lift k l i j =
      if i = j then sign σ i.2.1 • (1 : Module.End ℂ (Register k l g r)) else 0 := by sorry

def meanForm (F : Signs g → Form k l g r) : Form k l g r :=
  (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ

theorem meanForm_apply (F : Signs g → Form k l g r) (i j : Alphabet g r) :
    meanForm F i j = (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ i j := by sorry

theorem meanForm_mul (F : Signs g → Form k l g r) (M : Form k l g r) :
    meanForm F * M = meanForm (fun σ => F σ * M) := by sorry

theorem mul_meanForm (M : Form k l g r) (F : Signs g → Form k l g r) :
    M * meanForm F = meanForm (fun σ => M * F σ) := by sorry

theorem pinch_meanForm (F : Signs g → Form k l g r) :
    pinchForm (meanForm F) = meanForm (fun σ => pinchForm (F σ)) := by sorry

theorem signs_conjugate (M : Form k l g r) (σ : Signs g) (i j : Alphabet g r) :
    ((Numerical.signs σ r).lift k l * M * (Numerical.signs σ r).lift k l) i j =
    (sign σ i.2.1 * sign σ j.2.1) • M i j := by sorry

theorem pinch_average (M : Form k l g r) :
    pinchForm M = meanForm (fun σ => (Numerical.signs σ r).lift k l * M *
      (Numerical.signs σ r).lift k l) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Product Response
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Bounding each summand of a differentiated quadrature string -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse.Pulse
open HaarLoops HaarTrace Collective
open scoped Classical
variable {g r k l : ℕ} (p : Pulse g r)

abbrev Index (g r : ℕ) := Bool × Mode g r

def letter (k l : ℕ) (i : Index g r) := X k l i.1 i.2

theorem commute_deriv (i j : Index g r) :
    Commute (derive (p.H k l) (letter k l i)) (letter k l j) := by sorry

def product (k l : ℕ) {d : ℕ} (a : Fin d → Index g r) := Haar.ordered (fun i => letter k l (a i))

theorem derivative_summands [NeZero g] [NeZero r]
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (d : ℕ) (a : Fin (d+1) → Index g r) (v : D k l g r) :
    ∃ w : Fin (d+1) → D k l g r,
      derive (p.H k l) (product k l a) v = ∑ i, w i ∧
      ∀ i, ‖w i‖ ≤ 3 * ((g*r:ℕ):ℝ) * ‖product k l (a ∘ i.succAbove) v‖ := by sorry

end FourierSchur.HaarPulse.Pulse

end
end

-- Haar Pulse Growth
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # H.3. Symmetry on the common algebraic domain

The two orientations of every active mode form an adjoint pair. The
calculation takes place on arbitrary finite-occupation superpositions.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.HaarPulse
open Collective HaarQuadrature HaarLoops HaarTrace Haar Finset

variable {I : Type*} [DecidableEq I] [Fintype I]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {g r : ℕ}

theorem mode_sum (A : I → I → Op E) (q : Bool)
    (a : Mode g r → ℂ) (s t : Mode g r → I) :
    J (units g r A) (field r q a s t (fockMap E g r)) =
      ∑ m, (a m • applyPair (A (s m) (t m)) (entry r q false m) +
        star (a m) • applyPair (A (t m) (s m)) (entry r q true m)) := by sorry

omit [DecidableEq I] [Fintype I] in
theorem oriented_star [CompleteSpace E] (b : Bool) (A : I → I → Op E)
    (h : ∀ i j, star (A i j) = A j i) (i j : I) :
    star (oriented b A i j) = oriented b A j i := by sorry

theorem moved_star [CompleteSpace E] {s : ℕ} (U : Haar.Group s) (A : Fin s → Fin s → Op E)
    (h : ∀ i j, star (A i j) = A j i) (i j : Fin s) :
    star (moved U A i j) = moved U A j i := by sorry

theorem collective_star (k l : ℕ) (dual which : Bool) (i j : Letter g r) :
    star (collective k l g r dual which i j) = collective k l g r dual which j i := by sorry

theorem symmetrized {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (A B : ι → Module.End ℂ (Domain E g r))
    (h : ∀ i (x y : Domain E g r), inner ℂ x (B i y) = inner ℂ (A i x) y)
    (h' : ∀ i (x y : Domain E g r), inner ℂ x (A i y) = inner ℂ (B i x) y)
    (x y : Domain E g r) :
    inner ℂ ((∑ i, (z i • A i + star (z i) • B i)) x) y =
    inner ℂ x ((∑ i, (z i • A i + star (z i) • B i)) y) := by sorry

namespace Pulse
variable (p : Pulse g r) (k l : ℕ)

theorem inBasis_star (i j : Letter g r) :
    star (p.inBasis k l i j) = p.inBasis k l j i := by sorry

theorem H_expansion :
    p.H k l = ∑ m : Mode g r,
      (select p.array p.phase m • applyPair (p.inBasis k l (src m) (dst m))
        (entry r p.momentum false m) +
      star (select p.array p.phase m) • applyPair (p.inBasis k l (dst m) (src m))
        (entry r p.momentum true m)) := by sorry

theorem H_symmetric : LinearMap.IsSymmetric (𝕜:=ℂ) (E:=D k l g r) (p.H k l) := by sorry

end Pulse
end FourierSchur.HaarPulse
end

/-! # H.3. The common occupation filtration

Each Cartesian occupation is bounded by n separately. The bound applies
to arbitrary entangled vectors, and every finite superposition belongs
to one of the levels.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HaarPulse
open HaarLoops HaarTrace FockUnitary Finset
open scoped TensorProduct Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g r : ℕ}

def cutoff (g r n : ℕ) : Fock.Op (Joint g r) :=
  Fock.project (fun z => ∀ i, z.2 i ≤ n)

theorem cutoff_mul {n m : ℕ} (h : n ≤ m) :
    cutoff g r m * cutoff g r n = cutoff g r n := by sorry

def level (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (g r n : ℕ) :
    Submodule ℂ (Domain E g r) := LinearMap.ker (fockMap E g r (cutoff g r n) - 1)

theorem mem_level (n : ℕ) (x : Domain E g r) :
    x ∈ level E g r n ↔ fockMap E g r (cutoff g r n) x = x := by sorry

theorem level_mono : Monotone (level E g r) := by sorry

theorem fock_tmul (B : Fock.Op (Joint g r)) (x : E) (z : Fock.Vec (Joint g r)) :
    fockMap E g r B (x ⊗ₜ[ℂ] FockDomain.ontoDomain _ z) =
      x ⊗ₜ[ℂ] FockDomain.ontoDomain _ (Fock.act B z) := by sorry

theorem cover_sum {x y : Domain E g r} (hx : ∃ n, x ∈ level E g r n)
    (hy : ∃ n, y ∈ level E g r n) : ∃ n, x + y ∈ level E g r n := by sorry

theorem level_covers (v : Domain E g r) : ∃ n, v ∈ level E g r n := by sorry

def filtration (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (g r : ℕ) :
    Family (Domain E g r) := ⟨level E g r,level_mono,level_covers⟩

abbrev Pulse.family (k l g r : ℕ) := filtration (States k l g r) g r

theorem initial_mem (g r : ℕ) (x : E) :
    initial g r x ∈ (filtration E g r).level 0 := by sorry

end FourierSchur.HaarPulse
end

/-! # H.3. Square-root growth of the creation and annihilation operators

A diagonal square completes the truncated creation form to (n+1) times
the identity. The commutation relation then bounds the lowering form.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.HaarPulse
open HaarLoops HaarTrace FockUnitary Finset Oscillator
open scoped TensorProduct Classical Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g r : ℕ}

def slack (i : Mode g r × Bool) (n : ℕ) : Fock.Op (HaarLoops.Joint g r) :=
  let f := Fock.columns (fun z : HaarLoops.Joint g r =>
    (↑(√((n:ℝ) - z.2 i)) : ℂ) • Fock.basis z)
  ⟨f,f,by
    intro x y
    unfold f
    rw [Fock.columns_basis,Fock.columns_basis]
    by_cases h : x = y
    · simp [h,Fock.basis]
    · simp [Fock.basis,h,Ne.symm h]⟩

theorem slack_act (i : Mode g r × Bool) (n : ℕ) (z : HaarLoops.Joint g r) :
    Fock.act (slack i n) (Fock.basis z) = (↑(√((n:ℝ) - z.2 i)) : ℂ) • Fock.basis z := by sorry

theorem slack_star (i : Mode g r × Bool) (n : ℕ) : star (slack i n) = slack i n := by sorry

theorem complete_square (i : Mode g r × Bool) (n : ℕ) :
    (star (create i) * create i + star (slack i n) * slack i n) * cutoff g r n =
    (↑((n:ℝ)+1) : ℂ) • cutoff g r n := by sorry

theorem support_raise (i : Mode g r × Bool) (n : ℕ) :
    cutoff g r (n+1) * create i * cutoff g r n = create i * cutoff g r n := by sorry

theorem support_lower (i : Mode g r × Bool) (n : ℕ) :
    cutoff g r (n+1) * star (create i) * cutoff g r n = star (create i) * cutoff g r n := by sorry

theorem map_support {B : Fock.Op (HaarLoops.Joint g r)} {n : ℕ}
    (h : cutoff g r (n+1) * B * cutoff g r n = B * cutoff g r n)
    (x : Domain E g r) (hx : x ∈ level E g r n) :
    fockMap E g r B x ∈ level E g r (n+1) := by sorry

theorem scalar_norm_form (x : E) : ‖x‖^2 = (inner ℂ x x).re := by sorry

theorem add_re_form (x y z : E) (c : ℝ) (h : y + z = (c:ℂ) • x) :
    (inner ℂ x y).re + (inner ℂ x z).re = c * ‖x‖^2 := by sorry

theorem add_self_re (x y : E) : (inner ℂ x y).re ≤ (inner ℂ x (y+x)).re := by sorry

variable [CompleteSpace E]

theorem fock_adj (B : Fock.Op (HaarLoops.Joint g r)) (x y : Domain E g r) :
    inner ℂ (fockMap E g r B x) y = inner ℂ x (fockMap E g r (star B) y) := by sorry

theorem square_norm (B : Fock.Op (HaarLoops.Joint g r)) (x : Domain E g r) :
    ‖fockMap E g r B x‖^2 =
      (inner ℂ x (fockMap E g r (star B * B) x)).re := by sorry

theorem creation_bound (i : Mode g r × Bool) {n : ℕ} (x : Domain E g r)
    (hx : x ∈ level E g r n) :
    ‖fockMap E g r (create i) x‖ ≤ √((n:ℝ)+1) * ‖x‖ := by sorry

theorem annihilation_bound (i : Mode g r × Bool) {n : ℕ} (x : Domain E g r)
    (hx : x ∈ level E g r n) :
    ‖fockMap E g r (star (create i)) x‖ ≤ √((n:ℝ)+1) * ‖x‖ := by sorry

theorem create_ready (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (i : Mode g r × Bool) :
    (filtration E g r).Ready (fockMap E g r (create i)) := by sorry

theorem annihilate_ready (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (i : Mode g r × Bool) :
    (filtration E g r).Ready (fockMap E g r (star (create i))) := by sorry

end FourierSchur.HaarPulse
end

/-! # H.3. All pulse letters on one occupation filtration -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.HaarPulse
open HaarLoops HaarTrace FockUnitary Finset HaarQuadrature
open scoped TensorProduct Classical Real

attribute [local instance 9000] space_complete

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {g r : ℕ}

theorem ready_add {F : Family E} {A B : Module.End ℂ E}
    (hA : F.Ready A) (hB : F.Ready B) : F.Ready (A+B) := by sorry

theorem ready_zero (F : Family E) : F.Ready 0 := by sorry

theorem ready_sum {F : Family E} {ι : Type} [Fintype ι] {A : ι → Module.End ℂ E}
    (h : ∀ i, F.Ready (A i)) : F.Ready (∑ i, A i) := by sorry

theorem data_preserves (A : Op E) {n : ℕ} (x : Domain E g r) (hx : x ∈ level E g r n) :
    dataMap E g r A x ∈ level E g r n := by sorry

variable [CompleteSpace E]

theorem data_adjoint (g r : ℕ) (A : Op E) (x y : Domain E g r) :
    inner ℂ (dataMap E g r A x) y = inner ℂ x (dataMap E g r (star A) y) := by sorry

theorem data_ready (g r : ℕ) (A : Op E) :
    (filtration E g r).Ready (dataMap E g r A) := by sorry

theorem pair_ready (A : Op E) {B : Fock.Op (Joint g r)}
    (hB : (filtration E g r).Ready (fockMap E g r B)) :
    (filtration E g r).Ready (applyPair A B) := by sorry

theorem Q_ready (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (q : Bool) (i : Mode g r × Bool) :
    (filtration E g r).Ready (fockMap E g r (Q q i)) := by sorry

theorem entry_ready (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (q b : Bool) (m : Mode g r) :
    (filtration E g r).Ready (fockMap E g r (entry r q b m)) := by sorry

namespace Pulse
variable (p : Pulse g r) (k l : ℕ)

theorem T_ready (i j : Letter g r) : (family k l g r).Ready (p.T' k l i j) := by sorry

theorem X_ready (q : Bool) (m : Mode g r) : (family k l g r).Ready (X k l q m) := by sorry

theorem Z_ready (i j : Letter g r) : (family k l g r).Ready (p.Z k l i j) := by sorry

theorem H_ready : (family k l g r).Ready (p.H k l) := by sorry

end Pulse
end FourierSchur.HaarPulse
end

end

-- Haar Normal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Normalization of arbitrary nested, pinched matrix expressions

A retained pinch consumes one unpinched data occurrence. Consequently
there are at most two auxiliary identity markers per data occurrence,
even when either boundary lies inside a numerical string. The other
pinches are represented by finite averages of independent signs.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l n m a b c d u v : ℕ} {dual : Bool}
  {X Y : Form k l g r}

/-- Products generated by the allowed factors in (H.1). In the type
indices, d counts data and field factors and u counts the exposed data.
Numerical matrices do not contribute to either count. -/
inductive Product (dual : Bool) : ℕ → ℕ → Form k l g r → Prop where
  | numerical (A : Numerical g r) : Product dual 0 0 (A.lift k l)
  | data (w : Bool) : Product dual 1 1 (dataForm k l g r dual w)
  | field (q t h : Bool) : Product dual 1 0 (fieldForm k l g r q t h)
  | mul {d u n m : ℕ} {X Y : Form k l g r} :
      Product dual d u X → Product dual n m Y → Product dual (d+n) (u+m) (X*Y)
  | pinch {d u : ℕ} {X : Form k l g r} :
      Product dual d u X → u ≤ 1 → Product dual d 0 (pinchForm X)

/-- d ≥ b and the two-marker charge d + 2*(d-u) control the number
of expanded vertices. No constraint is placed on the numerical strings. -/
inductive Reduced (dual : Bool) : ℕ → ℕ → Form k l g r → Prop where
  | numerical (A : Numerical g r) : Reduced dual 0 0 (A.lift k l)
  | indexed {b c d u : ℕ} (A : Numerical g r) (P : OpenProduct b c g r u)
      (B : Numerical g r) (h : P.dual = dual) (hd : 0 < d) (hb : b ≤ d)
      (ht : b+c+2*u ≤ 3*d) :
      Reduced dual d u (A.lift k l * P.matrix k l 1 * B.lift k l)

inductive Normal (dual : Bool) (d u : ℕ) : Form k l g r → Prop where
  | base {X : Form k l g r} : Reduced dual d u X → Normal dual d u X
  | mean (F : Signs g → Form k l g r) : (∀ σ, Normal dual d u (F σ)) →
      Normal dual d u (meanForm F)

theorem Reduced.mul (hx : Reduced dual d u X) (hy : Reduced dual n m Y) :
    Reduced dual (d+n) (u+m) (X*Y) := by sorry

theorem Normal.mul (hx : Normal dual d u X) (hy : Normal dual n m Y) :
    Normal dual (d+n) (u+m) (X*Y) := by sorry

theorem Reduced.pin_one (hx : Reduced dual d 1 X) :
    Reduced dual d 0 (pinchForm X) := by sorry

theorem Normal.pin (hx : Normal dual d u X) (hu : u ≤ 1) :
    Normal dual d 0 (pinchForm X) := by sorry

theorem Product.normalize (h : Product dual d u X) : Normal dual d u X := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Crude Atoms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # H.3. Scalar strings and both orientations of their commutators

Every bound below is passed to the common graph domain by closedness.
In particular the estimate applies to vectors outside the algebraic span.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.HaarPulse.Pulse
open HaarLoops HaarTrace FockUnitary HaarExpand Collective Finset
open scoped Classical

attribute [local instance 9000] space_complete

theorem graph_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : Family E)
    (P : F.poly) (C : ℝ) (h : ∀ x : E, ‖P.val x‖ ≤ C * ‖x‖) (x : F.V) :
    ‖F.lift P x‖ ≤ C * ‖x‖ := by sorry

variable {g r k l d : ℕ}

def coordOp (k l : ℕ) (a : Coordinate g r) : (family k l g r).poly :=
  (entry_ready (States k l g r) a.1 a.2.1 a.2.2).op

def physicalX (k l : ℕ) (a : Coordinate g r) :=
  (family k l g r).lift (coordOp k l a)

def chain (k l : ℕ) (a : Fin d → Coordinate g r) :=
  Haar.ordered (fun i => physicalX k l (a i))

def chainPoly (k l : ℕ) (a : Fin d → Coordinate g r) : (family k l g r).poly :=
  Haar.ordered (fun i => coordOp k l (a i))

theorem chain_cons (k l : ℕ) (a : Fin (d+1) → Coordinate g r) :
    chain k l a = physicalX k l (a 0) * chain k l (a ∘ Fin.succ) := by sorry

theorem chain_zero (k l : ℕ) (a : Fin 0 → Coordinate g r) : chain k l a = 1 := by sorry

theorem chain_lift (k l : ℕ) (a : Fin d → Coordinate g r) :
    chain k l a = (family k l g r).lift (chainPoly k l a) := by sorry

theorem coord_val (k l : ℕ) (a : Coordinate g r) :
    (coordOp k l a).val = applyPair 1 (HaarQuadrature.entry r a.1 a.2.1 a.2.2) := by sorry

theorem chain_val (k l : ℕ) (a : Fin d → Coordinate g r) :
    (chainPoly k l a).val = fockMap (States k l g r) g r
      (HaarQuadrature.ordered r (fun i => (a i).1) (fun i => (a i).2.1)
        (fun i => (a i).2.2)) := by sorry

theorem chain_initial (ψ : States k l g r) (a : Fin d → Coordinate g r) :
    chain k l a ((family k l g r).incl (initial g r ψ)) =
      (family k l g r).incl (string ψ d a) := by sorry

variable (p : Pulse g r)

def response (k l : ℕ) (a : Coordinate g r) : (family k l g r).poly :=
  derive (p.H_ready k l).op (coordOp k l a)

theorem response_val (k l : ℕ) (a : Coordinate g r) :
    (p.response k l a).val = (Complex.I * fieldCoeff p a.1 a.2.1 a.2.2.1) •
      p.T' k l (if a.2.1 then dst a.2.2 else src a.2.2)
        (if a.2.1 then src a.2.2 else dst a.2.2) := by sorry

theorem response_commutes (k l : ℕ) (a b : Coordinate g r) :
    Commute (p.response k l a) (coordOp k l b) := by sorry

theorem response_bound [NeZero g] [NeZero r]
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (ha : ‖p.phase‖ ≤ 1)
    (a : Coordinate g r) (x : (family k l g r).V) :
    ‖(family k l g r).lift (p.response k l a) x‖ ≤ 3*((g*r:ℕ):ℝ) * ‖x‖ := by sorry

theorem switch_order {R : Type} [Ring R] [Algebra ℂ R] (A B : R) :
    B * ((-Complex.I) • A) - ((-Complex.I) • A) * B = Complex.I • (A * B - B * A) := by sorry

theorem chain_derivative (k l : ℕ) (a : Fin (d+1) → Coordinate g r) :
    chain k l a * ((-Complex.I) • (family k l g r).lift (p.H_ready k l).op) -
      ((-Complex.I) • (family k l g r).lift (p.H_ready k l).op) * chain k l a =
      ∑ i, (family k l g r).lift (p.response k l (a i)) * chain k l (a ∘ i.succAbove) := by sorry

end FourierSchur.HaarPulse.Pulse

end
end

-- Haar All
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Initial moments for the entire product grammar in Lemma H.1 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l d m u : ℕ} {dual : Bool} {X : Form k l g r}

abbrev Total (k l g r : ℕ) (D : Design (g*r)) :=
  PiLp 2 (fun _ : Alphabet g r × Alphabet g r => OpenProduct.Seed k l g r D)

def evaluate (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) (X : Form k l g r) :
    Total k l g r D :=
  WithLp.toLp 2 (fun ij => WithLp.toLp 2 (fun z =>
    X ij.1 ij.2 (OpenProduct.physical dual D ψ z)))

theorem evaluate_energy (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Form k l g r) :
    ‖evaluate dual D ψ X‖ ^ 2 =
      ∑ i, ∑ j, ∑ z, ‖X i j (OpenProduct.physical dual D ψ z)‖ ^ 2 := by sorry

theorem evaluate_numerical (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (hψ : ‖ψ‖ = 1) (A : Numerical g r) :
    ‖evaluate dual D ψ (A.lift k l)‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) := by sorry

theorem sandwich_op {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    (A B : Matrix I I ℂ) (M : Matrix I I (Module.End ℂ V)) (x y : I) (v : V) :
    (Matrix.of (fun i j => A i j • (1 : Module.End ℂ V)) * M *
      Matrix.of (fun i j => B i j • (1 : Module.End ℂ V))) x y v =
      ∑ i, ∑ j, (A x i * B j y) • M i j v := by sorry

theorem evaluate_sandwich {b c : ℕ} (P : OpenProduct b c g r u)
    (A B : Numerical g r) (D : Design (g*r)) (ψ : States k l g r) :
    evaluate P.dual D ψ (A.lift k l * P.matrix k l 1 * B.lift k l) = P.E A B D ψ := by sorry

theorem evaluate_mean (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (F : Signs g → Form k l g r) :
    evaluate dual D ψ (meanForm F) =
    (Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, evaluate dual D ψ (F σ) := by sorry

theorem mean_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : ℝ}
    (F : Signs g → E) (hK : 0 ≤ K) (h : ∀ σ, ‖F σ‖ ^ 2 ≤ K) :
    ‖(Fintype.card (Signs g):ℂ)⁻¹ • ∑ σ, F σ‖ ^ 2 ≤ K := by sorry

theorem Product.h_one [NeZero g] [NeZero r] (h : Product dual d u X)
    (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ‖evaluate dual D ψ X‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Partial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Partial set permutations and projections on the alphabet of §7.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l d u : ℕ} {dual : Bool}

namespace Numerical

/-- Restricting a set permutation to any subset is allowed, including
both single blocks and the zero matrix. -/
def Partial (f : Fin 2 → Option (Fin 2)) : Prop :=
  ∀ i j k, f i = some k → f j = some k → i = j

theorem extend {f : Fin 2 → Option (Fin 2)} (h : Partial f) :
    ∃ p : Equiv.Perm (Fin 2), ∀ i j, f i = some j → p i = j := by sorry

def partialBlock (f : Fin 2 → Option (Fin 2)) (A : Fin 2 → Mat g) (B : Fin 2 → Mat r) :
    Matrix (Alphabet g r) (Alphabet g r) ℂ :=
  Matrix.of fun i j =>
    if f i.1 = some j.1 then A i.1 i.2.1 j.2.1 * B i.1 i.2.2 j.2.2 else 0

theorem realize {f : Fin 2 → Option (Fin 2)} (hf : Partial f)
    (A : Fin 2 → Mat g) (B : Fin 2 → Mat r)
    (ha : ∀ i j, f i = some j → IsContraction (A i))
    (hb : ∀ i j, f i = some j → IsContraction (B i)) :
    ∃ M : Numerical g r, M.matrix = partialBlock f A B := by sorry

end Numerical

theorem Product.empty (dual : Bool) : Product dual 0 0 (1 : Form k l g r) := by sorry

theorem Product.partial_block {f : Fin 2 → Option (Fin 2)} (hf : Numerical.Partial f)
    (A : Fin 2 → Mat g) (B : Fin 2 → Mat r)
    (ha : ∀ i j, f i = some j → IsContraction (A i))
    (hb : ∀ i j, f i = some j → IsContraction (B i)) :
    Product dual 0 0 (Matrix.of (fun i j => Numerical.partialBlock f A B i j • 1) : Form k l g r) := by sorry

def groupProjection (k l r : ℕ) (a : Fin g) : Form k l g r :=
  Matrix.diagonal fun i => if i.2.1 = a then 1 else 0

theorem pinch_projection (X : Form k l g r) :
    pinchForm X = ∑ a : Fin g, groupProjection k l r a * X * groupProjection k l r a := by sorry

/-- Full alphabet coordinates of the two transposed data matrices. -/
def letterIndex (x : Alphabet g r) : Fin (2*(g*r)) :=
  finProdFinEquiv (x.1,finProdFinEquiv x.2)

theorem data_entry (dual w : Bool) (i j : Alphabet g r) :
    dataForm k l g r dual w i j =
      applyPair ((r:ℂ)⁻¹ • oriented (w && dual) (HaarPair.ops k l (2*(g*r)) (g*r) w)
        (letterIndex j) (letterIndex i)) 1 := by sorry

theorem field_entry (q h : Bool) (i j : Alphabet g r) :
    fieldForm k l g r q false h i j =
    if (i.1 = 1 ∧ j.1 = 0) ∧ i.2.1 = j.2.1 then
      applyPair 1 (if q then FockFields.momentumEntry r (h,j.2.1,i.2.2,j.2.2) else
        FockFields.positionEntry r (h,j.2.1,i.2.2,j.2.2)) else 0 := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar All Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The adjoint and the complete norm–trace statement of Lemma H.1 -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l d m u : ℕ} {dual : Bool} {X Y Z W : Form k l g r}

attribute [local instance 9000] space_complete

/-- Adjoint on the invariant common domain. -/
def AdjointPair (X Y : Form k l g r) : Prop :=
  ∀ i j x y, inner ℂ x (Y i j y) = inner ℂ (X j i x) y

namespace AdjointPair

section
variable {I V T : Type*} [Fintype I] [Fintype T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem scalar_inner (z : ℂ) (x y : V) :
    inner ℂ x (star z • y) = inner ℂ (z • x) y := by sorry

theorem zero_inner (x y : V) : inner ℂ x 0 = inner ℂ 0 y := by sorry

theorem sum_pair (f g : I → V) (x y : V)
    (h : ∀ i, inner ℂ x (f i) = inner ℂ (g i) y) :
    inner ℂ x (∑ i, f i) = inner ℂ (∑ i, g i) y := by sorry

theorem trace_inner (A B : I → I → V → V)
    (h : ∀ i j x y, inner ℂ x (B i j y) = inner ℂ (A j i x) y) (ψ : T → V) :
    (∑ i, ∑ j, ∑ z, ‖A i j (ψ z)‖ ^ 2) =
      (∑ z, inner ℂ (ψ z) (∑ j, ∑ i, B j i (A i j (ψ z)))).re := by sorry

end

theorem numerical (A : Numerical g r) :
    AdjointPair (A.lift k l) (A.dagger.lift k l) := by sorry

theorem data (dual w : Bool) :
    AdjointPair (dataForm k l g r dual w) (dataForm k l g r dual w) := by sorry

theorem field (q t h : Bool) :
    AdjointPair (fieldForm k l g r q t h) (fieldForm k l g r q (!t) h) := by sorry

theorem mul (hx : AdjointPair X Y) (hz : AdjointPair Z W) : AdjointPair (X*Z) (W*Y) := by sorry

theorem pinch (hx : AdjointPair X Y) : AdjointPair (pinchForm X) (pinchForm Y) := by sorry

theorem unique (h : AdjointPair X Y) (h' : AdjointPair X Z) : Y = Z := by sorry

end AdjointPair

theorem Product.has_adjoint (h : Product dual d u X) :
    ∃ Y, Product dual d u Y ∧ AdjointPair X Y := by sorry

theorem Product.adjoint (h : Product dual d u X) (hp : AdjointPair X Y) :
    Product dual d u Y := by sorry

theorem AdjointPair.evaluate_trace (hx : AdjointPair X Y)
    (dual : Bool) (D : Design (g*r)) (ψ : States k l g r) :
    ‖evaluate dual D ψ X‖ ^ 2 =
    (∑ z, inner ℂ (OpenProduct.physical dual D ψ z)
      (Matrix.trace (Y*X) (OpenProduct.physical dual D ψ z))).re := by sorry

/-- Both the norm–trace equality and the estimate (H.1). The grammar
includes the empty matrix product through the numerical identity and is
closed under adjoints, unrestricted numerical factors and nested pinching. -/
theorem Product.h_one_trace [NeZero g] [NeZero r] (h : Product dual d u X)
    (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 128*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ∃ Y, Product dual d u Y ∧ AdjointPair X Y ∧
      ‖evaluate dual D ψ X‖ ^ 2 = (∑ z, inner ℂ (OpenProduct.physical dual D ψ z)
        (Matrix.trace (Y*X) (OpenProduct.physical dual D ψ z))).re ∧
      (∑ z, inner ℂ (OpenProduct.physical dual D ψ z)
        (Matrix.trace (Y*X) (OpenProduct.physical dual D ψ z))).re ≤
        2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar All Weight
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The weighted initial bound for arbitrary products and references -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Classical Matrix.Norms.L2Operator
variable {g r k l d m u : ℕ} {dual : Bool} {X : Form k l g r}

def evaluatedTrace (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Form k l g r) : OpenProduct.Seed k l g r D :=
  ∑ i, evaluate dual D ψ X (i,i)

theorem evaluatedTrace_energy (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Form k l g r) :
    ‖evaluatedTrace dual D ψ X‖ ^ 2 ≤ 2 * ((g*r:ℕ):ℝ) * ‖evaluate dual D ψ X‖ ^ 2 := by sorry

def fullRadius (m : ℕ) := (48*((m:ℝ)+1))^24

theorem full_radius_bound (h : d ≤ m+1) :
    (48*d:ℝ)^(48*d) ≤ (fullRadius m ^ d) ^ 2 := by sorry

variable [NeZero g] [NeZero r]

structure FullRegime (m : ℕ) (D : Design (g*r)) : Prop where
  hm : 1 ≤ m
  hs : 4*m ≤ g*r
  design : ∃ L a C : ℝ, 0 ≤ L ∧ Real.log ((g*r:ℕ):ℝ) ≤ a * L ∧ 128*a ≤ C ∧
    D.Good (4*m) (Real.exp (-(C*m*L)))

variable {D : Design (g*r)}

theorem Product.initial_weight (h : Product dual d u X) (hR : FullRegime m D)
    (hd : d ≤ m+1) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    ‖evaluate dual D ψ X‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * (fullRadius m ^ d * (g:ℝ)^u) ∧
    ‖evaluatedTrace dual D ψ X‖ ≤ 2 * ((g*r:ℕ):ℝ) * (fullRadius m ^ d * (g:ℝ)^u) := by sorry

omit [NeZero g] [NeZero r] in
theorem evaluate_smul (dual : Bool) (D : Design (g*r)) (ψ : States k l g r)
    (X : Form k l g r) (z : ℂ) :
    evaluate dual D (z • ψ) X = z • evaluate dual D ψ X := by sorry

theorem zero_norm (V : Type*) [NormedAddCommGroup V] : ‖(0:V)‖ = 0 := by sorry

theorem Product.reference_bound {I : Type*} [Fintype I] (h : Product dual d u X)
    (hR : FullRegime m D) (hd : d ≤ m+1) (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ψ : I → States k l g r) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    (∑ i, ‖evaluate dual D (ψ i) X‖ ^ 2) ≤
      2 * ((g*r:ℕ):ℝ) * (48*d:ℝ)^(48*d) * (g:ℝ)^(2*u) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Expand Atoms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.4. Pulse matrices in set, group and position coordinates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarExpand
open HaarLoops HaarPulse
open scoped Classical
variable {k l g r : ℕ}

def ad (H : Module.End ℂ (Register k l g r)) (X : Form k l g r) : Form k l g r :=
  Matrix.of fun i j => Collective.bracket H (X i j)

def lift (k l : ℕ) (M : Letter g r → Letter g r → Module.End ℂ (Register k l g r)) :
    Form k l g r := Matrix.of fun i j => M (letterIndex i) (letterIndex j)

def U (k l : ℕ) (p : Pulse g r) : Form k l g r :=
  Matrix.of fun i j => p.change.val (letterIndex i) (letterIndex j) • 1

def V (k l : ℕ) (p : Pulse g r) : Form k l g r :=
  Matrix.of fun i j => star (p.change.val (letterIndex j) (letterIndex i)) • 1

def Z (k l : ℕ) (p : Pulse g r) := lift k l (p.Z k l)
def T' (k l : ℕ) (p : Pulse g r) := lift k l (p.T' k l)
def W (k l : ℕ) (p : Pulse g r) := lift k l (pullback p.change (p.Z k l))

def alphabet (g r : ℕ) : Alphabet g r ≃ Letter g r :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

theorem alphabet_apply (i : Alphabet g r) : alphabet g r i = letterIndex i := by sorry

end FourierSchur.HaarExpand

end
end

-- Haar Action Eval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Seed evaluation as a linear map to the common column space -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.HaarAction
open HaarLoops FockUnitary Finset
open scoped Classical
variable {g r n k l : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable (incl : Register k l g r →ₗᵢ[ℂ] W) (dual : Bool) (D : Haar.Design (g*r))
  (ψ : States k l g r)

def L : Form k l g r →ₗ[ℂ] Space g r D.n W where
  toFun X := WithLp.toLp 2 fun h => WithLp.toLp 2 fun i =>
    incl (X i h.2 (OpenProduct.physical dual D ψ h.1))
  map_add' X Y := by
    apply PiLp.ext
    intro h
    apply PiLp.ext
    intro i
    simp only [Matrix.add_apply,LinearMap.add_apply,map_add,PiLp.add_apply]
  map_smul' z X := by
    apply PiLp.ext
    intro h
    apply PiLp.ext
    intro i
    simp only [Matrix.smul_apply,LinearMap.smul_apply,map_smul,
      PiLp.smul_apply,RingHom.id_apply]

theorem L_apply (X : Form k l g r) (h : Fin D.n × Alphabet g r) (i : Alphabet g r) :
    L incl dual D ψ X h i = incl (X i h.2 (OpenProduct.physical dual D ψ h.1)) := by sorry

theorem norm_L (X : Form k l g r) : ‖L incl dual D ψ X‖ = ‖evaluate dual D ψ X‖ := by sorry

theorem act_L (A : Mat g r W) (Y : Form k l g r)
    (hY : ∀ i j v, A i j (incl v) = incl (Y i j v)) (X : Form k l g r) :
    act D.n A (L incl dual D ψ X) = L incl dual D ψ (Y * X) := by sorry

def trace (g r n : ℕ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    Space g r n W →ₗ[ℂ] Multi (Fin n) W where
  toFun x := WithLp.toLp 2 fun z => ∑ i, x (z,i) i
  map_add' x y := by
    apply PiLp.ext
    intro z
    simp only [PiLp.add_apply,sum_add_distrib]
  map_smul' a x := by
    apply PiLp.ext
    intro z
    simp only [RingHom.id_apply,PiLp.smul_apply,smul_sum]

theorem trace_apply (x : Space g r n W) (z : Fin n) :
    trace g r n W x z = ∑ i, x (z,i) i := by sorry

theorem trace_L (X : Form k l g r) (z : Fin D.n) :
    trace g r D.n W (L incl dual D ψ X) z = incl (evaluatedTrace dual D ψ X z) := by sorry

theorem norm_trace (X : Form k l g r) :
    ‖trace g r D.n W (L incl dual D ψ X)‖ = ‖evaluatedTrace dual D ψ X‖ := by sorry

theorem trace_energy (x : Space g r n W) :
    ‖trace g r n W x‖^2 ≤ 2 * ((g*r:ℕ):ℝ) * ‖x‖^2 := by sorry

theorem trace_bound (x : Space g r n W) :
    ‖trace g r n W x‖ ≤ Real.sqrt (2 * ((g*r:ℕ):ℝ)) * ‖x‖ := by sorry

end FourierSchur.HaarAction

end
end
