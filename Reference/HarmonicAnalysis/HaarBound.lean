import Reference.HarmonicAnalysis.HaarDesign
import Reference.HarmonicAnalysis.PieriSpectrum
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.TensorProduct.Maps

-- Haar Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # H.1, the Haar bound with fixed set transitions -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder Finset
open scoped Matrix.Norms.L2Operator

variable {b c n g r k l : ℕ}

/-- A trace follows a single cycle, by the sequential product order. -/
theorem Diagram.follow {τ : Equiv.Perm (Ports b c)} {K : Pins b c} {x y L}
    (h : Diagram τ K x y n L) :
    τ.SameCycle x y ∧ ∀ i ∈ L, τ.SameCycle x i := by sorry

theorem Diagram.one_loop {τ : Equiv.Perm (Ports b c)} {K : Pins b c} {x y L}
    (h : Diagram τ K x y n L) (hall : ∀ i, i ∈ L) :
    Nat.card (OrbitOf τ) ≤ 1 := by sorry

/-- One fixed assignment of set labels. Each transition has a group
contraction and a position contraction. The occurrence list specifies the
trace order and the two subsequences are indexed in product order. -/
structure Branch (b c g r n : ℕ) where
  τ : Equiv.Perm (Ports b c)
  K : Pins b c
  x : Ports b c
  path : List (Ports b c)
  syntax_ok : Diagram τ K x x n path
  covers : ∀ i, i ∈ path
  left : Ports b c → Mat g
  right : Ports b c → Mat r
  left_ok : ∀ i, IsContraction (left i)
  right_ok : ∀ i, IsContraction (right i)
  dual : Bool
  which : Fin b → Bool
  lo : Fin b → Fin 2
  hi : Fin b → Fin 2
  momentum : Fin c → Bool
  adjoint : Fin c → Bool
  array : Fin c → Bool
  idle : Fin c → Bool := fun _ => false

variable [NeZero g] [NeZero r]

def Branch.value (B : Branch b c g r n) (k l : ℕ) : HaarTrace.Op (States k l g r) :=
  raw B.τ B.K B.left B.right (dataKernel k l B.dual B.which B.lo B.hi)
    (auxKernel B.momentum B.adjoint B.array B.idle)

def cost (b c : ℕ) : ℝ := b.factorial * (c.factorial:ℝ) * (3*b:ℝ)^(3*b)

/-- Operator norm of the full constrained trace sum over group and
position labels, after Haar and vacuum averaging. -/
theorem Branch.bound (B : Branch b c g r n)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hb : b ≤ g*r) :
    ‖B.value k l‖ ≤ (g:ℝ)^(n+1) * r * cost b c := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Pair Change
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Entangled two-word basis changes on the permitted Schur sectors. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair
open Tableaux WordCasimir HighestWeight Finset Matrix HaarTrace
open scoped ComplexConjugate

variable {d k l w : ℕ}

def L (U : Mat d) : Op (Space k l d w) :=
  ((changeLeft U).restrict (p:=space k l d w) fun _ h => changeLeft_closed U h).toContinuousLinearMap

def R (U : Mat d) : Op (Space k l d w) :=
  ((changeRight U).restrict (p:=space k l d w) fun _ h => changeRight_closed U h).toContinuousLinearMap

def paired (U T : Mat d) : Op (Space k l d w) := L U * R T

theorem LR_comm (U T : Mat d) :
    paired (k:=k) (l:=l) (w:=w) U T = R T * L U := by sorry

theorem L_inner (U : Mat d) (h : Uᴴ * U = 1) (x y : Space k l d w) :
    inner ℂ (L U x) (L U y) = inner ℂ x y := by sorry

theorem R_inner (U : Mat d) (h : Uᴴ * U = 1) (x y : Space k l d w) :
    inner ℂ (R U x) (R U y) = inner ℂ x y := by sorry

theorem paired_inner (U T : Mat d) (hU : Uᴴ * U = 1) (hT : Tᴴ * T = 1) (x y : Space k l d w) :
    inner ℂ (paired U T x) (paired U T y) = inner ℂ x y := by sorry

theorem left_move (U T : Mat d) (h : U * Uᴴ = 1) (i j : Fin d) (x : Space k l d w) :
    leftOp i j (paired U T x) =
      ∑ a, ∑ b, (Uᴴ a i * U j b) • paired U T (leftOp a b x) := by sorry

theorem right_move (U T : Mat d) (h : T * Tᴴ = 1) (i j : Fin d) (x : Space k l d w) :
    rightOp i j (paired U T x) =
      ∑ a, ∑ b, (Tᴴ a i * T j b) • paired U T (rightOp a b x) := by sorry

end FourierSchur.HaarPair

end
end

-- Haar Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The absolute constants and the design precision budget in (H.1). -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
variable {b c d s m : ℕ}

theorem factorial_le {x : ℝ} (h : (b:ℝ) ≤ x) : (b.factorial:ℝ) ≤ x^b := by sorry

theorem cost_budget (hd : 0 < d) (h : b+c ≤ 2*d) :
    (2:ℝ)^(4*d) * cost b c ≤ (16*d:ℝ)^(16*d) := by sorry

def mass (s b c : ℕ) : ℝ :=
  (s:ℝ)^(2*(b+c)) * (c.factorial * ((s:ℝ)^(2*b) * (3*s:ℝ)^b))

theorem mass_budget (hm : 1 ≤ m) (hs : 4*m ≤ s) (hd : d ≤ m+1) (h : b+c ≤ 2*d) :
    (2:ℝ)^(4*d) * mass s b c ≤ (s:ℝ)^(32*m) := by sorry

/-- If log s ≤ aL, choosing the design precision constant ≥ 32a
absorbs all the label and coefficient sums, including all set choices. -/
theorem exponential_budget {L a C : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hl : Real.log s ≤ a * L) (hc : 32*a ≤ C) :
    (s:ℝ)^(32*m) * Real.exp (-(C*m*L)) ≤ 1 := by sorry

/-- Two identity markers per effective pinch are permitted. The
4m-design degree still depends only on the data count. -/
theorem padded_mass_budget (hm : 1 ≤ m) (hs : 4*m ≤ s)
    (hd : d ≤ 3*(m+1)) (h : b+c ≤ 2*d) :
    (2:ℝ)^(4*d) * mass s b c ≤ (s:ℝ)^(128*m) := by sorry

theorem padded_exponential_budget {L a C : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    (hl : Real.log s ≤ a * L) (hc : 128*a ≤ C) :
    (s:ℝ)^(128*m) * Real.exp (-(C*m*L)) ≤ 1 := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Coefficient mass of the finite index expansion in H.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical
variable {s b c k l n g r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem scalar_entry {A : Mat s} (h : IsContraction A) (i j : Fin s) : ‖A i j‖ ≤ 1 := by sorry

theorem edge_bound (A : Ports b c → Mat s) (h : ∀ i, IsContraction (A i))
    (τ : Equiv.Perm (Ports b c)) (x y : Ports b c → Fin s) :
    ‖edge A τ x y‖ ≤ 1 := by sorry

theorem block_entry {A : Matrix (Fin s) (Fin s) (Op H)} {K : ℝ} (hk : 0 ≤ K)
    (h : BlockBound A K) (i j : Fin s) : ‖A i j‖ ≤ K := by sorry

theorem ordered_bound (f : Fin b → Op H) {K : ℝ} (hk : 0 ≤ K) (h : ∀ i, ‖f i‖ ≤ K) :
    ‖ordered f‖ ≤ K^b := by sorry

theorem reduce_scale {A : Op H} {K : ℝ} (h : ‖A‖ ≤ K) {r : ℝ} (hr : 1 ≤ r) :
    ‖(r:ℂ)⁻¹ • A‖ ≤ K := by sorry

variable [NeZero g] [NeZero r]

theorem kernel_bound (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (dual : Bool)
    (which : Fin b → Bool) (lo hi : Fin b → Fin 2) (x y : Word b (g*r)) :
    ‖kernelOf (HaarPair.scaled k l (g*r) r dual which lo hi) x y‖ ≤
      (3*((g*r:ℕ):ℝ))^b := by sorry

omit [NeZero g] in
theorem auxiliary_bound (q t a idle : Fin c → Bool) (i o : Labels b c g r) :
    ‖auxKernel q t a idle i o‖ ≤ c.factorial := by sorry

omit [NeZero g] [NeZero r] in
theorem assign_card : Fintype.card (Labels b c g r) = (g*r)^(b+c) := by sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NeZero g] [NeZero r] in
theorem raw_error (τ : Equiv.Perm (Ports b c)) (K : Pins b c)
    (A : Ports b c → Mat g) (B : Ports b c → Mat r)
    (ha : ∀ i, IsContraction (A i)) (hb : ∀ i, IsContraction (B i))
    (D D' : Labels b c g r → Labels b c g r → E)
    (F : Labels b c g r → Labels b c g r → ℂ)
    {δ : ℝ} (hd : ∀ i o, ‖D i o - D' i o‖ ≤ δ)
    (hf : ∀ i o, ‖F i o‖ ≤ c.factorial) (hδ : 0 ≤ δ) :
    ‖raw τ K A B D F - raw τ K A B D' F‖ ≤
      ((g*r:ℕ):ℝ)^(2*(b+c)) * (c.factorial * δ) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Covariance of both choices of data matrices under the paired seed -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair
open Haar HaarTrace Finset
open scoped Matrix ComplexConjugate

variable {k l s : ℕ}

abbrev PairSpace (k l s : ℕ) := Space k l (2*s) s

def secondUnitary (U : Group s) (dual : Bool) : Mat s :=
  if dual then bar U.val else U.val

theorem second_ok (U : Group s) (dual : Bool) : secondUnitary U dual ∈ unitary (Mat s) := by sorry

def basisChange (k l : ℕ) (dual : Bool) (U : Group s) : Op (PairSpace k l s) :=
  paired (onSets U.val) (onSets (secondUnitary U dual))

theorem basisChange_inner (dual : Bool) (U : Group s) (x y : PairSpace k l s) :
    inner ℂ (basisChange k l dual U x) (basisChange k l dual U y) = inner ℂ x y := by sorry

def single (k l s : ℕ) (dual which : Bool) (a b : Fin 2) (i j : Fin s) : Op (PairSpace k l s) :=
  letters finProdFinEquiv.toEmbedding (fun z => z && dual) (ops k l (2*s) s) which a b i j

theorem single_move (dual which : Bool) (U : Group s) (a b : Fin 2) (i j : Fin s)
    (x : PairSpace k l s) :
    single k l s dual which a b i j (basisChange k l dual U x) =
      ∑ h, ∑ t, (U.val i h * star (U.val j t)) •
        basisChange k l dual U (single k l s dual which a b h t x) := by sorry

theorem scaled_move (r : ℝ) (dual which : Bool) (U : Group s) (a b : Fin 2) (i j : Fin s)
    (x : PairSpace k l s) :
    ((r:ℂ)⁻¹ • single k l s dual which a b i j) (basisChange k l dual U x) =
      basisChange k l dual U
        (conjugateBlock U (fun h t => (r:ℂ)⁻¹ • single k l s dual which a b h t) i j x) := by sorry

end FourierSchur.HaarPair

end
end

-- Haar Initial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The initial trace estimate, Appendix H.2

All summands use the same finite design. No entry, contraction or loop
count bounds are hypotheses. Each fixed-set branch is an expanded product
with one numerical transition between consecutive nonlinear factors.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type*} [Fintype ι] {d b c n u g r k l m : ℕ} {δ : ℝ}

theorem weighted_bound (f : ι → E) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hi : Fintype.card ι ≤ 2^(4*d)) {D : ℝ} (hD : 0 ≤ D) (hf : ∀ i, ‖f i‖ ≤ D) :
    ‖∑ i, w i • f i‖ ≤ (2:ℝ)^(4*d) * D := by sorry

variable [NeZero g] [NeZero r]

def Branch.finiteValue (B : Branch b c g r n) (D : Design (g*r)) (k l : ℕ) :
    Op (States k l g r) :=
  raw B.τ B.K B.left B.right
    (fun i o => D.moment (HaarPair.scaled k l (g*r) r B.dual B.which B.lo B.hi)
      (lettersOf i) (lettersOf o)) (auxKernel B.momentum B.adjoint B.array B.idle)

theorem Branch.error (B : Branch b c g r n) {D : Design (g*r)}
    (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ) (hb : b ≤ 4*m)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) :
    ‖B.finiteValue D k l - B.value k l‖ ≤ mass (g*r) b c * δ := by sorry

omit [NormedSpace ℂ E] in
theorem two_terms {x y : E} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y-x‖ ≤ v) :
    ‖y‖ ≤ u + v := by sorry

theorem initial_bound_of_mass (B : ι → Branch b c g r n) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1) :
    ‖∑ i, w i • (B i).finiteValue D k l‖ ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

theorem initial_bound (B : ι → Branch b c g r n) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : ((g*r:ℕ):ℝ)^(32*m) * δ ≤ 1) :
    ‖∑ i, w i • (B i).finiteValue D k l‖ ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

/-- The scalar form in the paper. At this stage the vacuum and data
expectations are fully evaluated, and the remaining data vector has norm one. -/
theorem initial_trace_of_mass (B : ι → Branch b c g r n) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ ((∑ i, w i • (B i).finiteValue D k l) ψ)).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

theorem initial_trace (B : ι → Branch b c g r n) (w : ι → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hi : Fintype.card ι ≤ 2^(4*d))
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (inner ℂ ψ ((∑ i, w i • (B i).finiteValue D k l) ψ)).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

/-- Empty product or a pure numerical contraction on the full 2s letters. -/
theorem empty_bound {s : ℕ} (A : Mat (2*s)) (ha : IsContraction A) :
    ∑ i, ∑ j, ‖A i j‖^2 ≤ 2*(s:ℝ) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Retaining the initial seed and the set indices in the trace sum
The direct sum of amplitudes carries square roots of probabilities. The
trace identity also applies to operators defined on a common invariant
domain, without boundedness hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Classical

variable {b c n d u g r k l m : ℕ}
variable {H V I Z : Type*} [Fintype I] [Fintype Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup V] [Module ℂ V]

/-- First identity of (H.1), on an invariant domain with arbitrary seed.
The coefficient vector ψ includes its coherent seed amplitude. -/
theorem trace_on_domain (embed : V →ₗ[ℂ] H) (P adj : Z → Matrix I I (Module.End ℂ V))
    (h : ∀ z i j x y, inner ℂ (embed x) (embed (adj z i j y)) =
      inner ℂ (embed (P z j i x)) (embed y)) (ψ : Z → V) :
    (∑ i, ∑ j, ∑ z, ‖embed (P z i j (ψ z))‖^2) =
      (∑ z, inner ℂ (embed (ψ z)) (embed (Matrix.trace (adj z * P z) (ψ z)))).re := by sorry

/-- Each nonlinear occurrence has two endpoints and two choices of set
at either endpoint. Incompatible assignments may be dropped. -/
abbrev Sets (b c : ℕ) := Ports b c → Fin 2 × Fin 2

theorem set_count (hd : b+c ≤ 2*d) : Fintype.card (Sets b c) ≤ 2^(4*d) := by sorry

theorem subset_count (hd : b+c ≤ 2*d) (S : Finset (Sets b c)) :
    Fintype.card ↥S ≤ 2^(4*d) := by sorry

theorem seed_pair (T : Op H) (p : ℝ) (hp : 0 ≤ p) (ψ : H) :
    inner ℂ ((Real.sqrt p:ℂ) • ψ) (T ((Real.sqrt p:ℂ) • ψ)) =
      inner ℂ ψ ((p:ℂ) • T ψ) := by sorry

def Branch.seedValue (B : Branch b c g r n) (U : Group (g*r)) (k l : ℕ) :
    Op (States k l g r) :=
  raw B.τ B.K B.left B.right (fun i o => ordered (fun j =>
    conjugateBlock U (HaarPair.scaled k l (g*r) r B.dual B.which B.lo B.hi j)
      (lettersOf i j) (lettersOf o j))) (auxKernel B.momentum B.adjoint B.array B.idle)

theorem Branch.seed_sum (B : Branch b c g r n) (D : Design (g*r)) (k l : ℕ) :
    B.finiteValue D k l =
      ∑ z, (D.p z:ℂ) • B.seedValue (D.U z) k l := by sorry

def retained (D : Design (g*r)) (ψ : States k l g r) (z : Fin D.n) : States k l g r :=
  (Real.sqrt (D.p z) : ℂ) • ψ

theorem retained_unit (D : Design (g*r)) (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    energy (retained D ψ) = 1 := by sorry

theorem Branch.seed_expectation (B : Branch b c g r n) (D : Design (g*r)) (ψ : States k l g r) :
    inner ℂ ψ (B.finiteValue D k l ψ) = ∑ z,
      inner ℂ (retained D ψ z) (B.seedValue (D.U z) k l (retained D ψ z)) := by sorry

/-- Expanded initial trace for any collection of permitted set assignments.
Each branch uses the same coherent seed. -/
theorem retained_trace_of_mass [NeZero g] [NeZero r] (S : Finset (Sets b c)) (B : ↥S → Branch b c g r n)
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {δ : ℝ} {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z)
      ((∑ i, (B i).seedValue (D.U z) k l) (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

theorem retained_trace [NeZero g] [NeZero r] (S : Finset (Sets b c)) (B : ↥S → Branch b c g r n)
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z)
      ((∑ i, (B i).seedValue (D.U z) k l) (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Closed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Expanded cyclic products with numerical transitions, H.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical

variable {b c g r n k l d m u : ℕ}

/-- Cyclic order of data and quadrature occurrences, prescribed pinches
and all intervening strings of numerical matrices. -/
structure Closed (b c g r n : ℕ) where
  τ : Equiv.Perm (Ports b c)
  K : Pins b c
  start : Ports b c
  path : List (Ports b c)
  chain : Diagram τ K start start n path
  full : ∀ i, i ∈ path
  transitions : Ports b c → List (Numerical g r)
  dual : Bool
  which : Fin b → Bool
  momentum : Fin c → Bool
  adjoint : Fin c → Bool
  array : Fin c → Bool
  idle : Fin c → Bool := fun _ => false

def blockOK (idle adj : Bool) (z : Fin 2 × Fin 2) : Prop :=
  if idle then z.1 = z.2 else z = if adj then (0,1) else (1,0)

namespace Closed

variable (P : Closed b c g r n)

/-- Matrix entry after multiplying all adjacent numerical factors. -/
def numerical (v : Ports b c) : Matrix (Alphabet g r) (Alphabet g r) ℂ :=
  ((P.transitions v).map Numerical.matrix).prod

def route (v : Ports b c) : Numerical g r := Numerical.collapse (P.transitions v)

/-- True is the (0,1) block of an adjoint. The direct (1,0) block is
the only nonzero block of a non-adjoint quadrature. -/
def allowed (z : Sets b c) : Prop :=
  ∀ j, blockOK (P.idle j) (P.adjoint j) (z (.inr j))

def linked (z : Sets b c) : Prop :=
  ∀ v, (P.route v).next (z v).2 = (z (P.τ v)).1

def choices : Finset (Sets b c) := univ.filter (fun z => P.allowed z ∧ P.linked z)

def branch (z : Sets b c) : Branch b c g r n where
  τ := P.τ
  K := P.K
  x := P.start
  path := P.path
  syntax_ok := P.chain
  covers := P.full
  left v := (P.route v).A (z v).2
  right v := (P.route v).B (z v).2
  left_ok v := (P.route v).ha _
  right_ok v := (P.route v).hb _
  dual := P.dual
  which := P.which
  lo i := (z (.inl i)).1
  hi i := (z (.inl i)).2
  momentum := P.momentum
  adjoint := P.adjoint
  array := P.array
  idle := P.idle

def numericalWeight (z : Sets b c) (i o : Labels b c g r) : ℂ :=
  ∏ v, P.numerical v ((z v).2, o.1 v, o.2 v)
    ((z (P.τ v)).1, i.1 (P.τ v), i.2 (P.τ v))

theorem linked_weight {z : Sets b c} (h : P.linked z) (i o : Labels b c g r) :
    P.numericalWeight z i o = edge (P.branch z).left P.τ o.1 i.1 *
      edge (P.branch z).right P.τ o.2 i.2 := by sorry

theorem disconnected_weight {z : Sets b c} (h : ¬ P.linked z) (i o : Labels b c g r) :
    P.numericalWeight z i o = 0 := by sorry

/-- The data part at one fixed assignment. Every entry uses the same unitary. -/
def dataProduct (U : Group (g*r)) (z : Sets b c) (k l : ℕ) (i o : Labels b c g r) :
    Op (States k l g r) :=
  ordered fun j => conjugateBlock U
    (HaarPair.scaled k l (g*r) r P.dual P.which
      (fun h => (z (.inl h)).1) (fun h => (z (.inl h)).2) j)
    (lettersOf i j) (lettersOf o j)

/-- Every index is summed, including set indices on numerical matrices.
Only the actual quadrature support and pinches impose equality tests here. -/
def expanded (U : Group (g*r)) (k l : ℕ) : Op (States k l g r) :=
  ∑ z : Sets b c, if P.allowed z then
    ∑ o, ∑ i, if valid P.K i o then
      (P.numericalWeight z i o * auxKernel P.momentum P.adjoint P.array P.idle i o) •
        P.dataProduct U z k l i o else 0
    else 0

theorem expanded_eq (U : Group (g*r)) (k l : ℕ) :
    P.expanded U k l = ∑ z : ↥P.choices, (P.branch z.val).seedValue U k l := by sorry

/-- (H.1) in the cyclic index expansion of the initial trace. The
Lemmas 7.3 and H.1 hypotheses are numerical except for the balanced design
test. The products and their pinch structure are recorded in P. -/
theorem estimate_of_mass [NeZero g] [NeZero r]
    (hd : 0 < d) (hs : 4*m ≤ g*r) (hb : b ≤ 4*m)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {δ : ℝ} {D : Design (g*r)} (hD : D.Good (4*m) δ) (hδ : 0 ≤ δ)
    (hsmall : (2:ℝ)^(4*d) * mass (g*r) b c * δ ≤ 1)
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z) (P.expanded (D.U z) k l (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

theorem estimate [NeZero g] [NeZero r]
    (hd : 0 < d) (hm : 1 ≤ m) (hs : 4*m ≤ g*r) (hdm : d ≤ m+1)
    (hdeg : b+c ≤ 2*d) (hn : n ≤ 2*u)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    {L a C : ℝ} (hL : 0 ≤ L) (hlog : Real.log ((g*r:ℕ):ℝ) ≤ a * L) (hc : 32*a ≤ C)
    {D : Design (g*r)} (hD : D.Good (4*m) (Real.exp (-(C*m*L))))
    (ψ : States k l g r) (hψ : ‖ψ‖ = 1) :
    (∑ z, inner ℂ (retained D ψ z) (P.expanded (D.U z) k l (retained D ψ z))).re ≤
      2 * ((g*r:ℕ):ℝ) * (16*d:ℝ)^(16*d) * (g:ℝ)^(2*u) := by sorry

end Closed
end FourierSchur.HaarLoops

end
end

-- Haar Gram
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Adjoint and vacuum compression on the algebraic word–oscillator domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped TensorProduct Matrix.Norms.L2Operator Classical

variable {g r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Domain (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g r : ℕ) :=
  H ⊗[ℂ] (FockDomain.domain (Joint g r))

def initial (g r : ℕ) (ψ : H) : Domain H g r :=
  ψ ⊗ₜ[ℂ] FockDomain.ontoDomain _ (Fock.basis (ground g r))

def applyPair (A : Op H) (B : Fock.Op (Joint g r)) : Module.End ℂ (Domain H g r) :=
  TensorProduct.map A.toLinearMap (FockDomain.restrict B)

theorem adjoint_pair (A : Op H) (B : Fock.Op (Joint g r)) (x y : Domain H g r) :
    inner ℂ x (applyPair (star A) (star B) y) = inner ℂ (applyPair A B x) y := by sorry

theorem vacuum_pair (B : Fock.Op (Joint g r)) :
    extract (vacuum g r * B * vacuum g r) =
      Fock.pairing (Fock.basis (ground g r)) (Fock.act B (Fock.basis (ground g r))) := by sorry

omit [CompleteSpace H] in
theorem vacuum_compression (A : Op H) (B : Fock.Op (Joint g r)) (ψ : H) :
    inner ℂ (initial g r ψ) (applyPair A B (initial g r ψ)) =
      extract (vacuum g r * B * vacuum g r) * inner ℂ ψ (A ψ) := by sorry

theorem vacuum_gram (A A' : Op H) (B B' : Fock.Op (Joint g r)) (ψ : H) :
    inner ℂ (applyPair A B (initial g r ψ)) (applyPair A' B' (initial g r ψ)) =
      extract (vacuum g r * (star B * B') * vacuum g r) * inner ℂ ψ ((star A * A') ψ) := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reindexing the doubled word of P†P -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped Matrix.Norms.L2Operator Classical

variable {b c g r n : ℕ}

/-- Two copies of the occurrence list. The left copy is reversed. -/
def copies (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n+n) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv

def mirror (i : Fin n) := copies n (.inl i)

def direct (i : Fin n) := copies n (.inr i)

def stitch {α : Type*} (f h : Fin n → α) (i : Fin (n+n)) : α :=
  Sum.elim f h ((copies n).symm i)

theorem stitch_mirror {α : Type*} (f h : Fin n → α) (i : Fin n) :
    stitch f h (mirror i) = f i := by sorry

theorem stitch_direct {α : Type*} (f h : Fin n → α) (i : Fin n) :
    stitch f h (direct i) = h i := by sorry

theorem both {p : Fin (n+n) → Prop} (h₁ : ∀ i : Fin n, p (mirror i))
    (h₂ : ∀ i : Fin n, p (direct i)) : ∀ i, p i := by sorry

theorem reverse_star {E : Type*} [Monoid E] [StarMul E] (L : List E) :
    (L.reverse.map star).prod = star L.prod := by sorry

theorem ordered_gram {E : Type*} [Monoid E] [StarMul E] (f h : Fin n → E)
    (k : Fin (n+n) → E) (hm : ∀ i, k (mirror i) = star (f i))
    (hd : ∀ i, k (direct i) = h i) : ordered k = star (ordered f) * ordered h := by sorry

def halves (b c : ℕ) : Ports b c ⊕ Ports b c ≃ Ports (b+b) (c+c) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr (copies b) (copies c))

def leftHalf (x : Ports b c) := halves b c (.inl x)

def rightHalf (x : Ports b c) := halves b c (.inr x)

def glue {α : Type*} (f h : Ports b c → α) (x : Ports (b+b) (c+c)) :=
  Sum.elim f h ((halves b c).symm x)

theorem glue_left {α : Type*} (f h : Ports b c → α) (x : Ports b c) :
    glue f h (leftHalf x) = f x := by sorry

theorem glue_right {α : Type*} (f h : Ports b c → α) (x : Ports b c) :
    glue f h (rightHalf x) = h x := by sorry

theorem cover_halves {p : Ports (b+b) (c+c) → Prop}
    (h₁ : ∀ x : Ports b c, p (leftHalf x)) (h₂ : ∀ x : Ports b c, p (rightHalf x)) :
    ∀ x, p x := by sorry

abbrev Assignment (b c g r : ℕ) :=
  (Ports b c → Alphabet g r) × (Ports b c → Alphabet g r)

namespace Assignment

def sets (u : Assignment b c g r) : Sets b c := fun x => ((u.1 x).1,(u.2 x).1)

def lab (f : Ports b c → Alphabet g r) : Labels b c g r :=
  (fun x => (f x).2.1, fun x => (f x).2.2)

def split (b c g r : ℕ) : Assignment b c g r ≃ Sets b c × Labels b c g r × Labels b c g r where
  toFun u := (sets u,lab u.2,lab u.1)
  invFun v := (fun x => ((v.1 x).1,v.2.2.1 x,v.2.2.2 x),
    fun x => ((v.1 x).2,v.2.1.1 x,v.2.1.2 x))
  left_inv _ := rfl
  right_inv _ := rfl

def blend (u v : Assignment b c g r) : Assignment (b+b) (c+c) g r :=
  (glue u.2 v.1,glue u.1 v.2)

def double (b c g r : ℕ) :
    Assignment b c g r × Assignment b c g r ≃ Assignment (b+b) (c+c) g r where
  toFun uv := blend uv.1 uv.2
  invFun w := ((w.2 ∘ leftHalf,w.1 ∘ leftHalf),(w.1 ∘ rightHalf,w.2 ∘ rightHalf))
  left_inv uv := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext x <;>
      simp only [Function.comp_apply,blend,glue_left,glue_right]
  right_inv w := by
    refine Prod.ext ?_ ?_ <;> funext x <;> revert x <;>
      apply cover_halves <;> intro x <;> simp only [blend,glue_left,glue_right,Function.comp_apply]

end Assignment
end FourierSchur.HaarLoops

end
end

-- Haar Domain Pulse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The algebraic Heisenberg derivative on the word–oscillator domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective HaarQuadrature HaarLoops HaarTrace Finset
open scoped TensorProduct Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g r : ℕ}

def fockMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g r : ℕ) :
    Fock.Op (Joint g r) →ₐ[ℂ] Module.End ℂ (Domain H g r) :=
  (Module.End.lTensorAlgHom ℂ (FockDomain.domain (Joint g r)) H).comp
    (((FockDomain.ontoDomain _).conjAlgEquiv ℂ).toAlgHom.comp (Fock.operators _).val)

def restrictMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Op H →ₐ[ℂ] Module.End ℂ H where
  toFun := ContinuousLinearMap.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def dataMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g r : ℕ) :
    Op H →ₐ[ℂ] Module.End ℂ (Domain H g r) :=
  (Module.End.rTensorAlgHom ℂ H (FockDomain.domain (Joint g r))).comp (restrictMap H)

theorem product_map (A : Op H) (B : Fock.Op (Joint g r)) :
    dataMap H g r A * fockMap H g r B = applyPair A B ∧
    fockMap H g r B * dataMap H g r A = applyPair A B := by sorry

theorem independent_map (A : Op H) (B : Fock.Op (Joint g r)) :
    Commute (dataMap H g r A) (fockMap H g r B) := by sorry

variable {I : Type*} [DecidableEq I] [Fintype I]

def units (g r : ℕ) (A : I → I → Op H) (i j : I) := dataMap H g r (A i j)

omit [Fintype I] in
theorem units_law (g r : ℕ) {A : I → I → Op H} (h : UnitsLaw A) :
    UnitsLaw (units g r A) := by sorry

omit [Fintype I] in
theorem field_independent (A : I → I → Op H) (q : Bool)
    (a : Mode g r → ℂ) (src dst : Mode g r → I) :
    Independent (units g r A) (field r q a src dst (fockMap H g r)) := by sorry

theorem entry_response (A : I → I → Op H) (q t : Bool)
    (a : Mode g r → ℂ) (src dst : Mode g r → I) (m : Mode g r) :
    Complex.I • bracket (J (units g r A) (field r q a src dst (fockMap H g r)))
      (fockMap H g r (entry r t false m)) =
      (if q = t then 0 else if q then star (a m) else -star (a m)) •
        T r (units g r A) (src m) (dst m) := by sorry

theorem data_response {A : I → I → Op H} (h : UnitsLaw A) (q : Bool)
    (a : Mode g r → ℂ) (src dst : Mode g r → I) (i j : I) :
    let Z := field r q a src dst (fockMap H g r)
    let B := units g r A
    bracket (J B Z) (T r B i j) = compose (T r B) Z i j - compose Z (T r B) i j := by sorry

end FourierSchur.HaarPulse

end
end

-- Haar Packets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Finite sums of tensor monomials and the Gram expansion of the trace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Finset
open scoped TensorProduct Matrix.Norms.L2Operator Classical ComplexConjugate

variable {g r : ℕ} {I W Z H V : Type*} [Fintype W] [Fintype I] [Fintype Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure Term (I V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  row : I
  col : I
  coeff : ℂ
  op : Module.End ℂ V
  back : Module.End ℂ V
  law : ∀ x y, inner ℂ x (back y) = inner ℂ (op x) y

namespace Term

def matrix (f : W → Term I V) : Matrix I I (Module.End ℂ V) :=
  Matrix.of fun i j => ∑ w, if (f w).row = i ∧ (f w).col = j then
    (f w).coeff • (f w).op else 0

def dagger (f : W → Term I V) : Matrix I I (Module.End ℂ V) :=
  Matrix.of fun i j => ∑ w, if (f w).row = j ∧ (f w).col = i then
    star (f w).coeff • (f w).back else 0

omit [Fintype I] in
theorem adjoint (f : W → Term I V) (i j : I) (x y : V) :
    inner ℂ x (dagger f i j y) = inner ℂ (matrix f j i x) y := by sorry

theorem norm_trace (f : Z → W → Term I V) (ψ : Z → V) :
    (∑ i, ∑ j, ∑ z, ‖matrix (f z) i j (ψ z)‖ ^ 2) =
      (∑ z, inner ℂ (ψ z) (Matrix.trace (dagger (f z) * matrix (f z)) (ψ z))).re := by sorry

def gram (u v : Term I V) (ψ : V) : ℂ :=
  if u.row = v.row ∧ u.col = v.col then
    star u.coeff * v.coeff * inner ℂ (u.op ψ) (v.op ψ)
  else 0

theorem collect (u v : Term I V) (ψ : V) :
    (∑ i, ∑ j, inner ℂ
      ((if u.row = j ∧ u.col = i then u.coeff • u.op else 0) ψ)
      ((if v.row = j ∧ v.col = i then v.coeff • v.op else 0) ψ)) =
      gram u v ψ := by sorry

theorem trace_eq (f : W → Term I V) (ψ : V) :
    inner ℂ ψ (Matrix.trace (dagger f * matrix f) ψ) = ∑ u, ∑ v, gram (f u) (f v) ψ := by sorry

end Term

structure Packet (I H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g r : ℕ) where
  row : I
  col : I
  coeff : ℂ
  data : Op H
  aux : Fock.Op (Joint g r)

namespace Packet

def term (u : Packet I H g r) : Term I (Domain H g r) where
  row := u.row
  col := u.col
  coeff := u.coeff
  op := applyPair u.data u.aux
  back := applyPair (star u.data) (star u.aux)
  law := adjoint_pair u.data u.aux

def gram (u v : Packet I H g r) : Op H :=
  if u.row = v.row ∧ u.col = v.col then
    (star u.coeff * v.coeff * extract (vacuum g r * (star u.aux * v.aux) * vacuum g r)) •
      (star u.data * v.data)
  else 0

omit [Fintype I] in
theorem gram_eq (u v : Packet I H g r) (ψ : H) :
    Term.gram u.term v.term (initial g r ψ) = inner ℂ ψ (gram u v ψ) := by sorry

theorem trace_eq (f : W → Packet I H g r) (ψ : H) :
    inner ℂ (initial g r ψ) (Matrix.trace (Term.dagger (term ∘ f) * Term.matrix (term ∘ f))
      (initial g r ψ)) = inner ℂ ψ ((∑ u, ∑ v, gram (f u) (f v)) ψ) := by sorry

end Packet
end FourierSchur.HaarLoops

end
end

-- Haar Crude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Initial unaveraged quadrature-string estimate for Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open HaarTrace HaarQuadrature Finset
open scoped Classical
variable {g r b : ℕ}

theorem raw_vacuum (hr : 0 < r) (q t : Fin b → Bool) (m : Fin b → Mode g r) :
    ‖extract (vacuum g r * ordered r q t m * vacuum g r)‖ ≤ b.factorial := by sorry

theorem raw_gram (hr : 0 < r) (q t : Fin b → Bool) (m : Fin b → Mode g r) :
    ‖extract (vacuum g r * (star (ordered r q t m) * ordered r q t m) * vacuum g r)‖ ≤
      (b+b).factorial := by sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem norm_square_component (y : H) : ‖y‖ ^ 2 = (inner ℂ y y).re := by sorry

theorem crude_initial (hr : 0 < r) (q t : Fin b → Bool) (m : Fin b → Mode g r) (ψ : H) :
    ‖applyPair (1 : Op H) (ordered r q t m) (initial g r ψ)‖ ≤
      ((b:ℝ)+b)^b * ‖ψ‖ := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Path
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Open products, pinch intervals, and the doubled trace cycle -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open scoped Classical
variable {b c g r n : ℕ}

structure Schedule (b c : ℕ) where
  τ : Equiv.Perm (Ports b c)
  first : Ports b c
  K : Pins b c

namespace Schedule
variable (S : Schedule b c)

def last := S.τ.symm S.first

def cycle : Equiv.Perm (Ports (b+b) (c+c)) :=
  (halves b c).symm.trans ((Equiv.swap (.inl S.first) (.inr S.last)).trans
    ((Equiv.sumCongr S.τ.symm S.τ).trans (halves b c)))

theorem turn_left : S.cycle (leftHalf S.first) = rightHalf S.first := by sorry

theorem turn_right : S.cycle (rightHalf S.last) = leftHalf S.last := by sorry

theorem next_left {x : Ports b c} (hx : x ≠ S.first) :
    S.cycle (leftHalf x) = leftHalf (S.τ.symm x) := by sorry

theorem next_right {x : Ports b c} (hx : x ≠ S.last) :
    S.cycle (rightHalf x) = rightHalf (S.τ x) := by sorry

theorem prev_left {x : Ports b c} (hx : x ≠ S.last) :
    S.cycle (leftHalf (S.τ x)) = leftHalf x := by sorry

def pins : Pins (b+b) (c+c) :=
  S.K.map (fun t => (leftHalf t.2,leftHalf t.1)) ++
  S.K.map (fun t => (rightHalf t.1,rightHalf t.2))

/-- The endpoints of each subproduct are inclusive. The list records
both occurrence types, and the integer counts unpinched data factors. -/
inductive Read : Ports b c → Ports b c → ℕ → List (Ports b c) → Prop where
  | data (i : Fin b) : Read (.inl i) (.inl i) 1 [.inl i]
  | auxiliary (i : Fin c) : Read (.inr i) (.inr i) 0 [.inr i]
  | product {i j k} {a d : ℕ} {P Q} :
      Read i j a P → j ≠ S.last → Read (S.τ j) k d Q → Read i k (a+d) (P++Q)
  | pinch {i j} {a : ℕ} {P} :
      Read i j a P → a ≤ 1 → (i,j) ∈ S.K → Read i j 0 P

theorem diagrams {x y : Ports b c} {P} (h : S.Read x y n P) :
    Diagram S.cycle S.pins (leftHalf y) (S.cycle (leftHalf x)) n (P.reverse.map leftHalf) ∧
    Diagram S.cycle S.pins (rightHalf x) (S.cycle (rightHalf y)) n (P.map rightHalf) := by sorry

theorem doubled {P} (h : S.Read S.first S.last n P) :
    Diagram S.cycle S.pins (leftHalf S.last) (leftHalf S.last) (n+n)
      (P.reverse.map leftHalf ++ P.map rightHalf) := by sorry

theorem covers {P : List (Ports b c)} (hp : ∀ x, x ∈ P) :
    ∀ x, x ∈ (P.reverse.map leftHalf ++ P.map rightHalf) := by sorry

end Schedule

/-- Numerical strings are collapsed at the internal edges. Pinches in
this syntax enclose both of their endpoint occurrences. -/
structure OpenProduct (b c g r n : ℕ) where
  plan : Schedule b c
  path : List (Ports b c)
  chain : plan.Read plan.first plan.last n path
  full : ∀ x, x ∈ path
  N : Ports b c → Numerical g r
  dual : Bool
  which : Fin b → Bool
  momentum : Fin c → Bool
  adjoint : Fin c → Bool
  array : Fin c → Bool
  idle : Fin c → Bool := fun _ => false

namespace OpenProduct
variable (P : OpenProduct b c g r n)

def back (x : Ports b c) : Numerical g r :=
  if x = P.plan.first then Numerical.unit g r else (P.N (P.plan.τ.symm x)).dagger

def forward (x : Ports b c) : Numerical g r :=
  if x = P.plan.last then Numerical.unit g r else P.N x

def closed : Closed (b+b) (c+c) g r (n+n) where
  τ := P.plan.cycle
  K := P.plan.pins
  start := leftHalf P.plan.last
  path := P.path.reverse.map leftHalf ++ P.path.map rightHalf
  chain := P.plan.doubled P.chain
  full := Schedule.covers P.full
  transitions x := [glue P.back P.forward x]
  dual := P.dual
  which := stitch P.which P.which
  momentum := stitch P.momentum P.momentum
  adjoint := stitch (fun j => !(P.adjoint j)) P.adjoint
  array := stitch P.array P.array
  idle := stitch P.idle P.idle

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Generator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The generator (7.4), with the concrete seed Hilbert domain used in H.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Haar HaarLoops Collective HaarTrace
open scoped Classical

variable {g r : ℕ}

abbrev Letter (g r : ℕ) := Fin (2*(g*r))

def src (m : Mode g r) : Letter g r :=
  finProdFinEquiv ((1:Fin 2),finProdFinEquiv (m.2.1,m.2.2.1))

def dst (m : Mode g r) : Letter g r :=
  finProdFinEquiv ((0:Fin 2),finProdFinEquiv (m.2.1,m.2.2.2))

def select (b : Bool) (a : ℂ) (m : Mode g r) := if m.1 = b then a else 0

def collective (k l g r : ℕ) (dual which : Bool) : Letter g r → Letter g r → Op (States k l g r) :=
  oriented (which && dual) (HaarPair.ops k l (2*(g*r)) (g*r) which)

theorem collective_law (k l g r : ℕ) (dual which : Bool) :
    UnitsLaw (collective k l g r dual which) := by sorry

structure Pulse (g r : ℕ) where
  dual : Bool
  which : Bool
  array : Bool
  momentum : Bool
  phase : ℂ
  change : Haar.Group (2*(g*r))

namespace Pulse
set_option maxHeartbeats 800000
variable (p : Pulse g r) (k l : ℕ)

abbrev D (k l g r : ℕ) := Domain (States k l g r) g r

def Z : Letter g r → Letter g r → Module.End ℂ (D k l g r) :=
  field r p.momentum (select p.array p.phase) src dst (fockMap (States k l g r) g r)

def inBasis := moved p.change (collective k l g r p.dual p.which)

def H : Module.End ℂ (D k l g r) :=
  J (units g r (collective k l g r p.dual p.which)) (pullback p.change (p.Z k l))

def T' := T r (units g r (p.inBasis k l))

theorem moving : p.H k l = J (units g r (p.inBasis k l)) (p.Z k l) := by sorry

/-- The data derivative in (H.3), before multiplication by i. -/
theorem data_deriv (i j : Letter g r) :
    bracket (p.H k l) (p.T' k l i j) =
      compose (p.T' k l) (p.Z k l) i j - compose (p.Z k l) (p.T' k l) i j := by sorry

def X (k l : ℕ) (t : Bool) (m : Mode g r) : Module.End ℂ (D k l g r) :=
  fockMap (States k l g r) g r (HaarQuadrature.entry r t false m)

/-- An unchanged quadrature has zero derivative. The conjugate one
is replaced by the (1,0) entry of the group compression of the data. -/
theorem field_derivative (t : Bool) (m : Mode g r) :
    Complex.I • bracket (p.H k l) (X k l t m) =
      (if p.momentum = t then 0 else if p.momentum then star (select p.array p.phase m)
        else -star (select p.array p.phase m)) • p.T' k l (src m) (dst m) := by sorry

theorem fixed_coordinate (m : Mode g r) :
    Complex.I • bracket (p.H k l) (X k l p.momentum m) = 0 := by sorry

theorem other_array (t : Bool) (m : Mode g r) (h : m.1 ≠ p.array) :
    Complex.I • bracket (p.H k l) (X k l t m) = 0 := by sorry

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Crude Sequence
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Iterating the crude quadrature-string estimate over finitely many pulses -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open HaarLoops HaarQuadrature HaarTrace

variable {I E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {N h g r : ℕ}

/-- The coordinates include both arrays, both quadrature choices and
both orientations. -/
abbrev Coordinate (g r : ℕ) := Bool × Bool × Mode g r

def string (ψ : H) (d : ℕ) (a : Fin d → Coordinate g r) : Domain H g r :=
  applyPair (1 : Op H)
    (ordered r (fun i => (a i).1) (fun i => (a i).2.1) (fun i => (a i).2.2))
    (initial g r ψ)

omit [NormedSpace ℝ E] in
theorem string_initial (hr : 0 < r) (ψ : H) (hψ : ‖ψ‖ = 1)
    {ι : Domain H g r → E} (hi : ∀ x, ‖ι x‖ = ‖x‖) :
    Crude N (2*N) (fun d a => ι (string ψ d a)) := by sorry

theorem crude_sequence {B T R : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (state : ℕ → ∀ d, (Fin d → I) → E) (path : ℕ → ∀ d, (Fin d → I) → ℝ → E)
    (duration : ℕ → ℝ) (ht : ∀ i < h, duration i ∈ Set.Icc 0 T)
    (hinit : Crude N R (state 0))
    (hstart : ∀ i < h, ∀ d a, ‖path i d a 0‖ = ‖state i d a‖)
    (hend : ∀ i < h, ∀ d a, ‖path i d a (duration i)‖ = ‖state (i+1) d a‖)
    (hzero : ∀ i < h, ∀ a t, t ∈ Set.Icc 0 (duration i) → ‖path i 0 a t‖ ≤ 1)
    (hder : ∀ i < h, Derivative N B (duration i) (path i)) :
    Crude N (R + h * (N*B*T)) (state h) := by sorry

end FourierSchur.HaarPulse

end
end

-- Haar Path Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reversal of the ordered data and oscillator products -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Assignment
open scoped Matrix.Norms.L2Operator Matrix Classical

variable {b c g r n : ℕ}

theorem space_complete (k l d w : ℕ) : CompleteSpace (HaarPair.Space k l d w) := by sorry

attribute [local instance 9000] space_complete

def block (k l s : ℕ) (r : ℝ) (dual which : Bool) (a d : Fin 2) :
    Matrix (Fin s) (Fin s) (Op (HaarPair.Space k l (2*s) s)) :=
  Matrix.of fun i j => (r:ℂ)⁻¹ • letters finProdFinEquiv.toEmbedding
    (fun z => z && dual) (HaarPair.ops k l (2*s) s) which a d i j

theorem star_minus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Op H) : star (-A) = -star A := by sorry

theorem block_star (k l s : ℕ) (r : ℝ) (dual which : Bool) (a d : Fin 2) :
    (block k l s r dual which a d)ᴴ = block k l s r dual which d a := by sorry

def letter (k l : ℕ) (U : Group (g*r)) (dual which : Bool) (x y : Alphabet g r) :
    Op (States k l g r) :=
  rotated U (block k l (g*r) r dual which x.1 y.1)
    (finProdFinEquiv x.2) (finProdFinEquiv y.2)

theorem letter_star (k l : ℕ) (U : Group (g*r)) (dual which : Bool) (x y : Alphabet g r) :
    letter k l U dual which y x = star (letter k l U dual which x y) := by sorry

def oscillator (q t a : Bool) (x y : Alphabet g r) : Fock.Op (Joint g r) :=
  HaarQuadrature.entry r q t (HaarQuadrature.mode a t y.2.1 x.2.2 y.2.2)

theorem oscillator_star (q t a : Bool) (x y : Alphabet g r) (h : x.2.1 = y.2.1) :
    oscillator q (!t) a y x = star (oscillator q t a x y) := by sorry

def oscillatorOrId (q t a idle : Bool) (x y : Alphabet g r) : Fock.Op (Joint g r) :=
  if idle then if x.2.2 = y.2.2 then 1 else 0 else oscillator q t a x y

theorem oscillatorOrId_star (q t a idle : Bool) (x y : Alphabet g r) (h : x.2.1 = y.2.1) :
    oscillatorOrId q (!t) a idle y x = star (oscillatorOrId q t a idle x y) := by sorry

theorem left_data (j : Fin b) :
    (Sum.inl (mirror j) : Ports (b+b) (c+c)) = leftHalf (b:=b) (c:=c) (.inl j) := by sorry

theorem right_data (j : Fin b) :
    (Sum.inl (direct j) : Ports (b+b) (c+c)) = rightHalf (b:=b) (c:=c) (.inl j) := by sorry

theorem left_aux (j : Fin c) :
    (Sum.inr (mirror j) : Ports (b+b) (c+c)) = leftHalf (b:=b) (c:=c) (.inr j) := by sorry

theorem right_aux (j : Fin c) :
    (Sum.inr (direct j) : Ports (b+b) (c+c)) = rightHalf (b:=b) (c:=c) (.inr j) := by sorry

namespace OpenProduct
variable (P : OpenProduct b c g r n) (u v : Assignment b c g r)

def data (k l : ℕ) (U : Group (g*r)) :=
  ordered fun j => letter k l U P.dual (P.which j) (u.1 (.inl j)) (u.2 (.inl j))

def aux := ordered fun j =>
  oscillatorOrId (P.momentum j) (P.adjoint j) (P.array j) (P.idle j) (u.1 (.inr j)) (u.2 (.inr j))

def localOK : Prop := ∀ j, (u.1 (.inr j)).2.1 = (u.2 (.inr j)).2.1

theorem closed_data (k l : ℕ) (U : Group (g*r)) :
    P.closed.dataProduct U (sets (blend u v)) k l (lab (blend u v).1) (lab (blend u v).2) =
      star (P.data u k l U) * P.data v k l U := by sorry

theorem closed_aux (hu : localOK u) :
    auxKernel P.closed.momentum P.closed.adjoint P.closed.array P.closed.idle (lab (blend u v).1)
      (lab (blend u v).2) =
      extract (vacuum g r * (star (P.aux u) * P.aux v) * vacuum g r) := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Path Weights
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Matching the outer matrix endpoints in the trace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Finset Assignment
open scoped Classical Matrix ComplexConjugate

variable {b c g r n : ℕ}

def Closed.edgeWeight (Q : Closed b c g r n) (w : Assignment b c g r) (x : Ports b c) :=
  Q.numerical x (w.2 x) (w.1 (Q.τ x))

namespace OpenProduct
variable (P : OpenProduct b c g r n) (u v : Assignment b c g r)

def row := u.1 P.plan.first

def col := u.2 P.plan.last

def cost (x : Ports b c) := if x = P.plan.last then 1 else
  (P.N x).matrix (u.2 x) (u.1 (P.plan.τ x))

def weight := ∏ x, P.cost u x

theorem closed_left (x : Ports b c) :
    P.closed.edgeWeight (blend u v) (leftHalf (P.plan.τ x)) =
      (if x = P.plan.last then (if P.row u = P.row v then (1:ℂ) else 0) else 1) *
        star (P.cost u x) := by sorry

theorem closed_right (x : Ports b c) :
    P.closed.edgeWeight (blend u v) (rightHalf x) =
      (if x = P.plan.last then (if P.col u = P.col v then (1:ℂ) else 0) else 1) *
        P.cost v x := by sorry

theorem closed_weight :
    P.closed.numericalWeight (sets (blend u v)) (lab (blend u v).1) (lab (blend u v).2) =
      if P.row u = P.row v ∧ P.col u = P.col v then star (P.weight u) * P.weight v else 0 := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Splice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Concatenating two products and transporting all inner pinches -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open scoped Classical
variable {a b c d n m g r : ℕ}

def portsSum (a b c d : ℕ) : Ports a c ⊕ Ports b d ≃ Ports (a+b) (c+d) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

def lhs (b d : ℕ) (i : Ports a c) := portsSum a b c d (.inl i)
def rhs (a c : ℕ) (j : Ports b d) := portsSum a b c d (.inr j)

theorem forall_ports {p : Ports (a+b) (c+d) → Prop}
    (h : ∀ x, p (lhs b d x)) (k : ∀ y, p (rhs a c y)) : ∀ z, p z := by sorry

def combine {α : Type*} (f : Ports a c → α) (h : Ports b d → α) (z : Ports (a+b) (c+d)) :=
  Sum.elim f h ((portsSum a b c d).symm z)

theorem combine_lhs {α : Type*} (f : Ports a c → α) (h : Ports b d → α) (x : Ports a c) :
    combine f h (lhs b d x) = f x := by sorry

theorem combine_rhs {α : Type*} (f : Ports a c → α) (h : Ports b d → α) (y : Ports b d) :
    combine f h (rhs a c y) = h y := by sorry

theorem lhs_ne_rhs (x : Ports a c) (y : Ports b d) : lhs b d x ≠ rhs a c y := by sorry

theorem lhs_inj (x y : Ports a c) : lhs b d x = lhs b d y ↔ x = y := by sorry

theorem rhs_inj (x y : Ports b d) : rhs a c x = rhs a c y ↔ x = y := by sorry

namespace Assignment

def splice (u : Assignment a c g r) (v : Assignment b d g r) : Assignment (a+b) (c+d) g r :=
  (combine u.1 v.1,combine u.2 v.2)

def spliceEquiv (a b c d g r : ℕ) :
    Assignment a c g r × Assignment b d g r ≃ Assignment (a+b) (c+d) g r where
  toFun uv := splice uv.1 uv.2
  invFun z := ((z.1 ∘ lhs b d,z.2 ∘ lhs b d),(z.1 ∘ rhs a c,z.2 ∘ rhs a c))
  left_inv uv := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext x <;>
      simp only [Function.comp_apply,splice,combine_lhs,combine_rhs]
  right_inv w := by
    refine Prod.ext ?_ ?_ <;> funext x <;> revert x <;>
      apply forall_ports <;> intro x <;>
      simp only [splice,combine_lhs,combine_rhs,Function.comp_apply]

end Assignment

namespace Schedule

variable (S : Schedule a c) (T : Schedule b d)

def splice : Schedule (a+b) (c+d) where
  first := lhs b d S.first
  τ := (portsSum a b c d).symm.trans ((Equiv.sumCongr S.τ T.τ).trans
    ((Equiv.swap (.inl S.first) (.inr T.first)).trans (portsSum a b c d)))
  K := S.K.map (fun t => (lhs b d t.1,lhs b d t.2)) ++
    T.K.map (fun t => (rhs a c t.1,rhs a c t.2))

theorem splice_middle : (S.splice T).τ (lhs b d S.last) = rhs a c T.first := by sorry

theorem splice_last : (S.splice T).last = rhs a c T.last := by sorry

theorem splice_left {i : Ports a c} (h : i ≠ S.last) :
    (S.splice T).τ (lhs b d i) = lhs b d (S.τ i) := by sorry

theorem splice_right {i : Ports b d} (h : i ≠ T.last) :
    (S.splice T).τ (rhs a c i) = rhs a c (T.τ i) := by sorry

theorem transport {i j : Ports a c} {L} (f : Ports a c → Ports b d)
    (fd : Fin a → Fin b) (fq : Fin c → Fin d)
    (hd : ∀ x, f (.inl x) = .inl (fd x)) (hq : ∀ x, f (.inr x) = .inr (fq x))
    (hs : ∀ x, x ≠ S.last → f x ≠ T.last ∧ f (S.τ x) = T.τ (f x))
    (hk : ∀ x y, (x,y) ∈ S.K → (f x,f y) ∈ T.K) (h : S.Read i j n L) :
    T.Read (f i) (f j) n (L.map f) := by sorry

theorem read_left {i j : Ports a c} {L} (h : S.Read i j n L) :
    (S.splice T).Read (lhs b d i) (lhs b d j) n (L.map (lhs b d)) := by sorry

theorem read_right {i j : Ports b d} {L} (h : T.Read i j n L) :
    (S.splice T).Read (rhs a c i) (rhs a c j) n (L.map (rhs a c)) := by sorry

theorem read_splice {L R} (h : S.Read S.first S.last n L) (h' : T.Read T.first T.last m R) :
    (S.splice T).Read (S.splice T).first (S.splice T).last (n+m)
      (L.map (lhs b d) ++ R.map (rhs a c)) := by sorry

def pin : Schedule a c := {S with K := (S.first,S.last)::S.K}

theorem read_pin {L} (h : S.Read S.first S.last n L) (h₁ : n ≤ 1) :
    S.pin.Read S.pin.first S.pin.last 0 L := by sorry

end Schedule
end FourierSchur.HaarLoops

end
end

-- Haar Expand CCR
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two quadrature directions in (H.3) on the joint domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarExpand
open Collective Finset HaarQuadrature HaarPulse

section
open Fock FockFields
variable {I M X R : Type*} [DecidableEq I] [DecidableEq M] [Fintype M]
  [Ring R] [Algebra ℂ R]

/-- For an adjoint field entry the generator contributes through its
unconjugated coefficient, on the reversed pair of indices. -/
theorem field_relation_adjoint (r : ℕ) (q t : Bool) (a : M → ℂ) (src dst : M → I)
    (ι : Op (States X M) →ₐ[ℂ] R) (n : M) (i j : I) :
    bracket (field r q a src dst ι i j) (ι (entry r t true n)) =
      if i = src n ∧ j = dst n then
        ((if q = t then 0 else a n * orientation q) * (r:ℂ)⁻¹) • (1:R) else 0 := by sorry

end

open HaarLoops HaarTrace
open scoped Classical
variable {g r : ℕ}

def fieldCoeff (p : Pulse g r) (q t h : Bool) : ℂ :=
  if p.momentum = q then 0 else
    (if t then (if h = p.array then p.phase else 0) else
      star (if h = p.array then p.phase else 0)) * orientation p.momentum

theorem fieldCoeff_bound (p : Pulse g r) (hp : ‖p.phase‖ ≤ 1) (q t h : Bool) :
    ‖fieldCoeff p q t h‖ ≤ 1 := by sorry

set_option maxHeartbeats 800000

/-- Both orientations of a single oscillator response, before multiplication by i. -/
theorem field_response (k l : ℕ) (p : Pulse g r) (q t : Bool) (m : Mode g r) :
    bracket (p.H k l) (applyPair 1 (entry r q t m)) =
      fieldCoeff p q t m.1 •
        p.T' k l (if t then dst m else src m) (if t then src m else dst m) := by sorry

end FourierSchur.HaarExpand

end
end

-- Haar Heisenberg
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact formal Heisenberg coefficients for a single pulse in H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Collective HaarQuadrature HaarLoops Finset

variable {I R M X : Type*} [DecidableEq I] [DecidableEq M] [Fintype M]
    [Ring R] [Algebra ℂ R]

theorem field_commutes (r : ℕ) (q : Bool) (a : M → ℂ) (s t : M → I)
    (ι : Fock.Op (FockFields.States X M) →ₐ[ℂ] R) :
    Independent (field r q a s t ι) (field r q a s t ι) := by sorry

theorem scalar_iterate [Fintype I] (H : R) (A : Matrix I I R) (n : ℕ) (i j : I) :
    ((ad (Matrix.scalar I H) ^ n) A) i j = (ad H ^ n) (A i j) := by sorry

namespace Pulse
variable {g r : ℕ} (p : Pulse g r) (k l : ℕ)

theorem fixed_Z (i j : Letter g r) : bracket (p.H k l) (p.Z k l i j) = 0 := by sorry

def Zmat : Matrix (Letter g r) (Letter g r) (Module.End ℂ (D k l g r)) := Matrix.of (p.Z k l)
def Tmat : Matrix (Letter g r) (Letter g r) (Module.End ℂ (D k l g r)) := Matrix.of (p.T' k l)

/-- The coefficient of tⁿ in the formal data response, with iⁿ/n! removed. -/
theorem data_series (n : ℕ) :
    (ad (Matrix.scalar (Letter g r) (p.H k l)) ^ n) (p.Tmat k l) =
      ∑ m ∈ antidiagonal n, n.choose m.1 •
        ((-p.Zmat k l)^m.1 * (p.Tmat k l * p.Zmat k l^m.2)) := by sorry

/-- The n+1 derivative of a coordinate uses the nth derivative of a
single group-preserving matrix entry. This is the coefficient form of the
integral in (H.3). -/
theorem field_series (n : ℕ) (t : Bool) (x : Mode g r) :
    Complex.I • (ad (p.H k l) ^ (n+1)) (Pulse.X k l t x) =
      (if p.momentum = t then 0 else if p.momentum then star (select p.array p.phase x)
        else -star (select p.array p.phase x)) •
      (∑ m ∈ antidiagonal n, n.choose m.1 •
        ((-p.Zmat k l)^m.1 * (p.Tmat k l * p.Zmat k l^m.2))) (src x) (dst x) := by sorry

end Pulse
end FourierSchur.HaarPulse

end
end

-- Haar Path Pins
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Pinch conditions on the two halves of the trace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Assignment Finset
open scoped Classical Matrix

variable {b c g r n : ℕ}

def Closed.permits (Q : Closed b c g r n) (w : Assignment b c g r) :=
  Q.allowed (sets w) ∧ valid Q.K (lab w.1) (lab w.2)

namespace OpenProduct
variable (P : OpenProduct b c g r n) (u v : Assignment b c g r)

/-- A pin starts at the incoming label of its first occurrence and
ends at the outgoing label of its last occurrence. -/
def pinOK : Prop :=
  ∀ e ∈ P.plan.K, (u.1 e.1).2.1 = (u.2 e.2).2.1

def setOK : Prop :=
  ∀ j, blockOK (P.idle j) (P.adjoint j) (sets u (.inr j))

def permits := P.setOK u ∧ P.pinOK u ∧ localOK u

theorem mirror_sets (j : Fin c) :
    blockOK (P.closed.idle (mirror j)) (P.closed.adjoint (mirror j))
      (sets (blend u v) (.inr (mirror j))) ↔
    blockOK (P.idle j) (P.adjoint j) (sets u (.inr j)) := by sorry

theorem direct_sets (j : Fin c) :
    blockOK (P.closed.idle (direct j)) (P.closed.adjoint (direct j))
      (sets (blend u v) (.inr (direct j))) ↔
    blockOK (P.idle j) (P.adjoint j) (sets v (.inr j)) := by sorry

theorem closed_sets :
    P.closed.allowed (sets (blend u v)) ↔ P.setOK u ∧ P.setOK v := by sorry

theorem closed_local : localOK (blend u v) ↔ localOK u ∧ localOK v := by sorry

theorem closed_pin :
    (∀ e ∈ P.closed.K, (lab (blend u v).1).1 e.1 = (lab (blend u v).2).1 e.2) ↔
      P.pinOK u ∧ P.pinOK v := by sorry

theorem closed_permits :
    P.closed.permits (blend u v) ↔ P.permits u ∧ P.permits v := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end

-- Haar Gram Cycle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # From a matrix of tensor monomials to the expanded cyclic trace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarTrace Assignment Finset
open scoped Classical Matrix.Norms.L2Operator

variable {b c g r n : ℕ}

attribute [local instance 9000] space_complete

namespace Closed
variable (Q : Closed b c g r n) (k l : ℕ) (U : Group (g*r))

def summand (w : Assignment b c g r) : Op (States k l g r) :=
  if Q.permits w then
    (Q.numericalWeight (sets w) (lab w.1) (lab w.2) *
      auxKernel Q.momentum Q.adjoint Q.array Q.idle (lab w.1) (lab w.2)) •
    Q.dataProduct U (sets w) k l (lab w.1) (lab w.2)
  else 0

theorem sum_assignments : Q.expanded U k l = ∑ w, Q.summand k l U w := by sorry

end Closed

namespace OpenProduct
variable (P : OpenProduct b c g r n) (k l : ℕ) (U : Group (g*r))

def packet (u : Assignment b c g r) : Packet (Alphabet g r) (States k l g r) g r where
  row := P.row u
  col := P.col u
  coeff := if P.permits u then P.weight u else 0
  data := P.data u k l U
  aux := P.aux u

theorem zero_gram (u v : Assignment b c g r)
    (hz : P.closed.numericalWeight (sets (blend u v)) (lab (blend u v).1)
      (lab (blend u v).2) = 0) :
    Packet.gram (P.packet k l U u) (P.packet k l U v) = 0 := by sorry

theorem gram_summand (u v : Assignment b c g r) :
    P.closed.summand k l U (blend u v) = Packet.gram (P.packet k l U u) (P.packet k l U v) := by sorry

theorem gram_cycle :
    P.closed.expanded U k l = ∑ u, ∑ v, Packet.gram (P.packet k l U u) (P.packet k l U v) := by sorry

end OpenProduct
end FourierSchur.HaarLoops

end
end
