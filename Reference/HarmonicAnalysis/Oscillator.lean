import Reference.HarmonicAnalysis.FockUnitaryFlow
import Reference.Interactions.TwoGroupLaplacian
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.FinRange

-- Oscillator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Position, momentum, and the normalized circular creator (7.3)
The data register X is arbitrary and need not be in a basis state.
The multiplicity space includes two independent coordinates per entry.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Oscillator
open FourierSchur.Fock
open scoped Real

abbrev Joint (X M : Type*) := X × (M → ℕ)

variable {M X : Type*} [DecidableEq M]

def up (i : M) (n : M → ℕ) := Function.update n i (n i + 1)
def down (i : M) (n : M → ℕ) := Function.update n i (n i - 1)

theorem lower_up (i : M) (n : M → ℕ) : down i (up i n) = n := by sorry

theorem raise_down (i : M) (n : M → ℕ) (hn : n i ≠ 0) : up i (down i n) = n := by sorry

def raiseLin (i : M) : Lin (Joint X M) :=
  columns fun z => (↑(√((z.2 i : ℝ) + 1)) : ℂ) • basis (z.1, up i z.2)

def lowerLin (i : M) : Lin (Joint X M) :=
  columns fun z => (↑(√(z.2 i : ℝ)) : ℂ) • basis (z.1, down i z.2)

theorem raise_adj (i : M) : Adj (raiseLin (X := X) i) (lowerLin i) := by sorry

def create (i : M) : Op (Joint X M) := ⟨_,_,raise_adj i⟩

theorem create_basis (i : M) (x : X) (n : M → ℕ) :
    act (create i) (basis (x,n)) =
      (↑(√((n i : ℝ)+1)) : ℂ) • basis (x, up i n) := by sorry

theorem annihilate_basis (i : M) (x : X) (n : M → ℕ) :
    act (star (create i)) (basis (x,n)) =
      (↑(√(n i : ℝ)) : ℂ) • basis (x, down i n) := by sorry

theorem create_commute (i j : M) : Commute (create (X := X) i) (create j) := by sorry

theorem annihilate_commute {i j : M} (hij : i ≠ j) :
    Commute (star (create (X := X) i)) (create j) := by sorry

theorem coeff_square {t : ℝ} (h : 0 ≤ t) :
    (↑(√t) : ℂ) * ↑(√t) = (t : ℂ) := by sorry

theorem canonical_relation (i : M) :
    star (create (X := X) i) * create i = create i * star (create i) + 1 := by sorry

variable [Fintype M]

def vacuum (M : Type*) [Fintype M] (p : X → Prop) [DecidablePred p] : Op (Joint X M) :=
  project (fun z => p z.1 ∧ z.2 = 0)

variable (p : X → Prop) [DecidablePred p]

omit [DecidableEq M] in
theorem vacuum_basis (x : X) (n : M → ℕ) :
    act (vacuum M p) (basis (x,n)) = if p x ∧ n = 0 then basis (x,n) else 0 := by sorry

theorem annihilate_vacuum (i : M) : star (create i) * vacuum M p = 0 := by sorry

theorem one_particle (i j : M) :
    star (create i) * create j * vacuum M p = if i = j then vacuum M p else 0 := by sorry

end FourierSchur.Oscillator

end
end

-- Transport Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Norm estimate for the expansion in Lemma F.6. The filtration records
the increase in width. The two seminorms are the word norm and the
word norm with an extra external index. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportNorm
open TransportBracket Matrix
variable {S I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
abbrev Op (V : Type) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V
abbrev Block (I V : Type) [AddCommGroup V] [Module ℂ V] := Matrix I I (Op V)

def act (M : Block I V) (v : I → V) (i : I) : V := ∑ j, M i j (v j)

def phase (a : I → ℂ) (v : I → V) (i : I) : V := a i • v i

theorem act_dress (a b : I → ℂ) (M : Block I V) (v : I → V) :
    act (dress a b M) v = phase a (act M (phase b v)) := by sorry

theorem act_add (M N : Block I V) (v : I → V) :
    act (M+N) v = act M v + act N v := by sorry

theorem act_sub (M N : Block I V) (v : I → V) :
    act (M-N) v = act M v - act N v := by sorry

theorem act_mul (M N : Block I V) (v : I → V) :
    act (M*N) v = act M (act N v) := by sorry

theorem act_average {J : Type} [Fintype J] (t : J → ℂ) (M : J → Block I V) (v : I → V) :
    act (∑ j, t j • M j) v = ∑ j, t j • act (M j) v := by sorry

theorem triangle {J : Type} [Fintype J] (p : Seminorm ℂ V) (f : J → V) :
    p (∑ j, f j) ≤ ∑ j, p (f j) := by sorry

theorem average {J : Type} [Fintype J] (p : Seminorm ℂ V) {f : J → V} {t : J → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (ht : ∑ j, ‖t j‖ ≤ 1) (h : ∀ j, p (f j) ≤ B) :
    p (∑ j, t j • f j) ≤ B := by sorry

def InWidth (W : ℕ → Submodule ℂ V) (n : ℕ) (v : I → V) : Prop := ∀ i, v i ∈ W n

variable [Fintype S] {E : S → I → I → Op V} {δ : ℂ}
  {W : ℕ → Submodule ℂ V} {p : Seminorm ℂ (I → V)} {B : ℝ} {K : ℕ}

structure Controls (E : S → I → I → Op V) (δ : ℂ)
    (W : ℕ → Submodule ℂ V) (p : Seminorm ℂ (I → V)) (B : ℝ) (K : ℕ) : Prop where
  nonneg : 0 ≤ B
  diag : ∀ a : I → ℂ, Small a → ∀ v, p (phase a v) ≤ p v
  basic : ∀ a : S → ℂ, Signed a → ∀ n : ℕ, n < K → ∀ v, InWidth W n v →
    InWidth W (n+1) (act (factor E δ a) v) ∧ p (act (factor E δ a) v) ≤ B * p v

theorem control (hB : Controls E δ W p B K) {M : Block I V} {n m : ℕ} {c : ℝ}
    (h : Cost E δ n c M) (hm : m+n ≤ K) {v : I → V} (hv : InWidth W m v) :
    InWidth W (m+n) (act M v) ∧ p (act M v) ≤ c * B^n * p v := by sorry

variable [DecidableEq I]

structure Coordinates (p : Seminorm ℂ (I → V)) (q : Seminorm ℂ V) : Prop where
  inject : ∀ i : I, ∀ v : V, p (Pi.single i v) = q v
  extract : ∀ i : I, ∀ v : I → V, q (v i) ≤ p v

theorem trace_bound (hB : Controls E δ W p B K) {q : Seminorm ℂ V}
    (hq : Coordinates p q) {M : Block I V} {n : ℕ} {c : ℝ}
    (h : Cost E δ n c M) (hn : n ≤ K) {v : V} (hv : v ∈ W 0) :
    q (M.trace v) ≤ Fintype.card I * (c * B^n * q v) := by sorry

theorem nested_bound (hE : Laws E) (hB : Controls E δ W p B K) {q : Seminorm ℂ V}
    (hq : Coordinates p q) {x : Op V} (hx : Generator E δ x)
    (l : List (Op V)) (hl : ∀ y ∈ l, Generator E δ y) (hn : l.length+2 ≤ K)
    {v : V} (hv : v ∈ W 0) :
    ‖δ‖ * q (nested x l v) ≤ Fintype.card I *
      (4^l.length * (l.length+1).factorial * B^(l.length+2) * q v) := by sorry

end FourierSchur.TransportNorm

end
end

-- Haar Dynamics Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (H.3). The matrix pulse and amplification of a scalar pulse -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped InnerProductSpace
namespace FourierSchur.HaarDynamics
open FockUnitary Finset

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
abbrev Mat (I E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Matrix I I (Module.End ℂ E)

def rawAct (a : Mat I E) := matrix (fun i j => a i j)

theorem matrix_zero : rawAct (0 : Mat I E) = 0 := by sorry

theorem matrix_one [DecidableEq I] : rawAct (1 : Mat I E) = 1 := by sorry

theorem matrix_add (a b : Mat I E) : rawAct (a+b) = rawAct a + rawAct b := by sorry

theorem matrix_mul (a b : Mat I E) : rawAct (a*b) = rawAct a * rawAct b := by sorry

theorem matrix_commutes [DecidableEq I] (z : ℂ) :
    rawAct (algebraMap ℂ (Mat I E) z) = algebraMap ℂ (Module.End ℂ (Multi I E)) z := by sorry

def act [DecidableEq I] : Mat I E →ₐ[ℂ] Module.End ℂ (Multi I E) where
  toFun := rawAct
  map_zero' := matrix_zero
  map_one' := matrix_one
  map_add' := matrix_add
  map_mul' := matrix_mul
  commutes' := matrix_commutes

theorem act_apply [DecidableEq I] (a : Mat I E) (x : Multi I E) (i : I) :
    act a x i = ∑ j, a i j (x j) := by sorry

def diag (I : Type) [Fintype I] (A : Module.End ℂ E) : Module.End ℂ (Multi I E) where
  toFun x := WithLp.toLp 2 fun i => A (x i)
  map_add' x y := by ext i; simp
  map_smul' z x := by ext i; simp

theorem diag_apply (A : Module.End ℂ E) (x : Multi I E) (i : I) :
    diag I A x i = A (x i) := by sorry

def repeatU (I : Type) [Fintype I] (U : E ≃ₗᵢ[ℂ] E) :
    Multi I E ≃ₗᵢ[ℂ] Multi I E where
  toFun x := WithLp.toLp 2 fun i => U (x i)
  invFun x := WithLp.toLp 2 fun i => U.symm (x i)
  map_add' x y := by ext i; simp
  map_smul' z x := by ext i; simp
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i => U (x i))‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2,LinearIsometryEquiv.norm_map]

variable [NormedSpace ℝ E] {A : Module.End ℂ E}

def amplify (I : Type) [Fintype I] (G : Flow A) : Flow (diag I A) where
  U t := repeatU I (G.U t)
  zero x := by ext i; exact G.zero (x i)
  add s t x := by ext i; exact G.add s t (x i)
  deriv x t := multi_deriv (fun i s => G.U s (x i))
    (fun i => G.U t (A (x i))) t (fun i => G.deriv (x i) t)
  commute t x := by ext i; exact G.commute t (x i)

theorem amplify_apply (G : Flow A) (x : Multi I E) (i : I) (t : ℝ) :
    (amplify I G).U t x i = G.U t (x i) := by sorry

variable [DecidableEq I]

theorem post_act (G : Flow A) (a : Mat I E) (h : ∀ i j, Post G (a i j)) :
    Post (amplify I G) (act a) := by sorry

theorem evolve_act (G : Flow A) (a : Mat I E) (t : ℝ) :
    evolve (amplify I G) (act a) t =
      act (Matrix.of fun i j => evolve G (a i j) t) := by sorry

omit [NormedSpace ℝ E] in
theorem continuous_act (a : Mat I E) (h : ∀ i j, Continuous (a i j)) :
    Continuous (act a) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Dynamics Transport
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (H.3). Moving from the scalar pulse to the matrix pulse -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped InnerProductSpace
namespace FourierSchur.HaarDynamics
open FockUnitary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {A B : Module.End ℂ E} (G : Flow A) (K : Flow B)

theorem intertwine (h : Post G B) (hc : B * A = A * B) (x : E) (t : ℝ) :
    B (G.U t x) = G.U t (B x) := by sorry

omit [IsScalarTower ℝ ℂ E] in
include G K in
theorem skew_diff (x y : E) : ⟪(B-A) x,y⟫_ℂ = -⟪x,(B-A) y⟫_ℂ := by sorry

theorem combined (h : Post G B) (hc : B * A = A * B) (x : E) (t : ℝ) :
    HasDerivAt (fun s => G.U (-s) (K.U s x)) ((B-A) (G.U (-t) (K.U t x))) t := by sorry

/-- A bounded operator commuting with the difference of the two commuting
    skew generators has the same Heisenberg evolution under both groups. -/
theorem transport (h : Post G B) (hc : B * A = A * B) (T : Module.End ℂ E)
    (ht : Continuous T) (he : T * (B-A) = (B-A) * T) (t : ℝ) :
    evolve G T t = evolve K T t := by sorry

end FourierSchur.HaarDynamics

end
end

-- Fock Unitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 7.2. Polynomially differentiated powers of a finite generator matrix -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)
variable {I : Type} [Fintype I]

def cap (C R T : ℝ) (l : List F.Atom) (k : ℕ) : ℝ :=
  C * R^l.length * weight l * T^k * Real.sqrt ((l.length+k).factorial:ℝ)

def Regular (f : ℕ → F.V) : Prop :=
  ∃ C R T : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ 1 ≤ T ∧
    ∀ l k, ‖F.coords (word l) (f k)‖ ≤ cap F C R T l k

theorem initial_bound (x : I → F.V) :
    ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ ∀ i l, ‖F.coords (word l) (x i)‖ ≤ size C R l := by sorry

def powers (a : I → I → F.poly) (x : I → F.V) : ℕ → I → F.V
  | 0 => x
  | k+1 => fun i => ∑ j, F.lift (a i j) (powers a x k j)

theorem step_bound (l : List F.Atom) (k : ℕ) (a : I → F.Atom)
    {C R B : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (ha : ∑ i, price (a i) ≤ B) :
    ∑ i, F.cap C R (R*B) (l++[a i]) k ≤ F.cap C R (R*B) l (k+1) := by sorry

theorem regular_powers (a : I → I → F.poly) (ha : ∀ i j, F.Ready (a i j).val)
    (x : I → F.V) (i : I) : F.Regular (fun k => F.powers a x k i) := by sorry

def AnalyticCoeffs {E : Type} [NormedAddCommGroup E] (x : ℕ → E) : Prop :=
  ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ ∀ k, ‖x k‖ ≤ C * R^k * Real.sqrt ((0+k).factorial:ℝ)

variable {F}

theorem Regular.coeffs {f : ℕ → F.V} (hf : F.Regular f) (P : F.poly) :
    AnalyticCoeffs (fun k => F.coords P (f k)) := by sorry

variable [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D]

def series (f : ℕ → F.V) (t : ℝ) : F.Env :=
  fun P => ∑' k, term t (fun j => F.coords P (f j)) k

omit [IsScalarTower ℝ ℂ D] in
theorem Regular.summable {f : ℕ → F.V} (hf : F.Regular f) (P : F.poly) (t : ℝ) :
    Summable (term t (fun k => F.coords P (f k))) := by sorry

theorem Regular.graph {f : ℕ → F.V} (hf : F.Regular f) (t : ℝ) :
    series f t ∈ F.graph := by sorry

omit [IsScalarTower ℝ ℂ D] in
theorem Regular.growth {f : ℕ → F.V} (hf : F.Regular f) (t : ℝ) :
    Growth (series f t) := by sorry

def value {f : ℕ → F.V} (hf : F.Regular f) (t : ℝ) : F.V :=
  F.fromJet (u := series f t) ⟨hf.graph t,hf.growth t⟩

theorem coord_series {f : ℕ → F.V} (hf : F.Regular f) (t : ℝ) (P : F.poly) :
    F.coords P (value hf t) = ∑' k, term t (fun j => F.coords P (f j)) k := by sorry

theorem value_zero {f : ℕ → F.V} (hf : F.Regular f) : value hf 0 = f 0 := by sorry

theorem coord_deriv {f : ℕ → F.V} (hf : F.Regular f) (P : F.poly) (t : ℝ) :
    HasDerivAt (fun s => F.coords P (value hf s))
      (∑' k, term t (fun j => F.coords P (f (j+1))) k) t := by sorry

end FourierSchur.FockUnitary.Family
end

/-! # Section 7.2. Real-time unitary pulses and their matrix amplifications

All derivatives are in the Hilbert norm. A polynomial of arbitrary degree may be
applied after the flow before taking the strong derivative.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)
  [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D]
variable {I : Type} [Fintype I]
  (a : I → I → F.poly) (ha : ∀ i j, F.Ready (a i j).val)

def path (x : I → F.V) (i : I) (t : ℝ) : F.V := value (F.regular_powers a ha x i) t

theorem path_zero (x : I → F.V) (i : I) : F.path a ha x i 0 = x i := by sorry

theorem path_coeff (x : I → F.V) (i : I) (P : F.poly) (t : ℝ) :
    HasDerivAt (fun s => F.coords P (F.path a ha x i s))
      (F.coords P (∑ j, F.lift (a i j) (F.path a ha x j t))) t := by sorry

theorem path_post (x : I → F.V) (i : I) (P : F.poly) (t : ℝ) :
    HasDerivAt (fun s => F.lift P (F.path a ha x i s))
      (F.lift P (∑ j, F.lift (a i j) (F.path a ha x j t))) t := by sorry

theorem path_deriv (x : I → F.V) (i : I) (t : ℝ) :
    HasDerivAt (F.path a ha x i) (∑ j, F.lift (a i j) (F.path a ha x j t)) t := by sorry

variable (hs : ∀ i j x y, ⟪(a i j).val x,y⟫_ℂ = -⟪x,(a j i).val y⟫_ℂ)

def matrix : Module.End ℂ (Multi I F.V) :=
  FockUnitary.matrix (fun i j => F.lift (a i j))

omit [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
include hs in
theorem matrix_skew (x y : Multi I F.V) :
    ⟪F.matrix a x,y⟫_ℂ = -⟪x,F.matrix a y⟫_ℂ := by sorry

def matrixFlow (hs : ∀ i j x y, ⟪(a i j).val x,y⟫_ℂ = -⟪x,(a j i).val y⟫_ℂ) :
    Flow (E := Multi I F.V) (F.matrix a) :=
  matrixSolve (fun i j => F.lift (a i j)) (fun i j => F.lift_skew _ _ (hs i j))
    (fun x => ⟨F.path a ha x,F.path_zero a ha x,F.path_deriv a ha x⟩)

theorem matrix_path (x : Multi I F.V) :
    (fun t => (F.matrixFlow a ha hs).U t x) =
      (fun t => WithLp.toLp 2 fun i => F.path a ha (fun j => x j) i t) := by sorry

theorem matrix_post (P : F.poly) (x : Multi I F.V) (i : I) (t : ℝ) :
    HasDerivAt (fun s => F.lift P ((F.matrixFlow a ha hs).U s x i))
      (F.lift P (F.matrix a ((F.matrixFlow a ha hs).U t x) i)) t := by sorry

section Single
variable (A : F.poly) (hA : F.Ready A.val)
  (hS : ∀ x y, ⟪A.val x,y⟫_ℂ = -⟪x,A.val y⟫_ℂ)

def trajectory (x : F.V) :=
  F.path (fun _ _ : Unit => A) (fun _ _ => hA) (fun _ => x) ()

theorem trajectory_zero (x : F.V) : F.trajectory A hA x 0 = x := by sorry

theorem trajectory_deriv (x : F.V) (t : ℝ) :
    HasDerivAt (F.trajectory A hA x) (F.lift A (F.trajectory A hA x t)) t := by sorry

def flow (hS : ∀ x y, ⟪A.val x,y⟫_ℂ = -⟪x,A.val y⟫_ℂ) : Flow (F.lift A) :=
  solve _ (F.lift_skew _ _ hS)
    (fun x => ⟨_,F.trajectory_zero A hA x,F.trajectory_deriv A hA x⟩)

theorem flow_trajectory (x : F.V) :
    (fun t => (F.flow A hA hS).U t x) = F.trajectory A hA x := by sorry

theorem flow_post (P : F.poly) (x : F.V) (t : ℝ) :
    HasDerivAt (fun s => F.lift P ((F.flow A hA hS).U s x))
      (F.lift P (F.lift A ((F.flow A hA hS).U t x))) t := by sorry

end Single

end FourierSchur.FockUnitary.Family
end

end

-- Haar Final Param Moment
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Summing the trace contributions in (7.7) and (7.8)

After the squared weak error per trace is at most one, its
contribution to the norm costs at most one per trace. The coefficient
budget is the one from the physical expansion on the invariant domain.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HaarFinalParam

variable {L c d j u g r : ℕ} {a A : ℝ}

theorem exp_ge (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) :
    240 ≤ Real.exp (a*L) := by sorry

theorem group_le [NeZero r] (g : ℕ) : (g:ℝ) ≤ ((g*r:ℕ):ℝ) := by sorry

theorem moment_sum [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hd : d ≤ 2*j) (hu : u ≤ 1)
    (hA : A ≤ Real.exp (a*L) * ((L:ℝ)^3)^j) :
    A * (2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + 1) ≤
      Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j := by sorry

/-- The coefficient sum for a right-nested bracket of length j.
The estimate includes length one. -/
theorem bracket_sum [NeZero g] [NeZero r] (hL : 240 ≤ L)
    (ha : (power c:ℝ) ≤ a) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hj : 1 ≤ j) (hjL : j ≤ L+1) :
    ((r:ℝ)*4^j*(j.factorial:ℝ)) *
      (2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^(j+1) * (g:ℝ)^1) + 1) ≤
        Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j := by sorry

/-- The two coefficient budgets for Tr(Y^(2L)), in the order Z, Π(T'). -/
theorem even_sum [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) :
    let W := 2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^(2*L) * (g:ℝ)^0) + 1
    let M := Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L
    (2:ℝ)^(2*L) * W ≤ M ∧ 1 * W ≤ M := by sorry

end FourierSchur.HaarFinalParam

end
end

-- Haar Average
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Haar twirling of operator-valued word kernels, Appendix H.2

Use the compact unitary group with its normalized Borel Haar measure.
The entries of the kernel may act on an arbitrary complex Banach space.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open Finset MeasureTheory TopologicalSpace
open scoped Matrix.Norms.L2Operator

variable {s b : ℕ}

abbrev Group (s : ℕ) := unitary (Mat s)

/-- Compactness in the operator norm. -/
theorem compact_group (s : ℕ) [NeZero s] : CompactSpace (Group s) := by sorry

attribute [local instance] compact_group

local instance groupMeasurable (s : ℕ) : MeasurableSpace (Group s) := borel _
local instance groupBorel (s : ℕ) : BorelSpace (Group s) := ⟨rfl⟩

def whole (s : ℕ) [NeZero s] : PositiveCompacts (Group s) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def measure (s : ℕ) [NeZero s] : Measure (Group s) := Measure.haarMeasure (whole s)

theorem probability (s : ℕ) [NeZero s] : IsProbabilityMeasure (measure s) := by sorry

attribute [local instance] probability

theorem left_invariant (s : ℕ) [NeZero s] : Measure.IsMulLeftInvariant (measure s) := by sorry

attribute [local instance] left_invariant

theorem power_mul (A B : Mat s) (i k : Word b s) :
    power (A * B) i k = ∑ a, power A i a * power B a k := by sorry

theorem power_one (i k : Word b s) :
    power (1 : Mat s) i k = if i = k then 1 else 0 := by sorry

section Actions
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def left (A : Mat s) (P : Kernel b s E) : Kernel b s E :=
  fun i k => ∑ a, power A i a • P a k

def right (A : Mat s) (P : Kernel b s E) : Kernel b s E :=
  fun i k => ∑ a, power A a k • P i a

def rotate (U : Group s) (P : Kernel b s E) : Kernel b s E :=
  left U.val (right (star U.val) P)

theorem left_mul (A B : Mat s) (P : Kernel b s E) :
    left A (left B P) = left (A * B) P := by sorry

theorem right_mul (A B : Mat s) (P : Kernel b s E) :
    right A (right B P) = right (B * A) P := by sorry

theorem commute (A B : Mat s) (P : Kernel b s E) :
    right A (left B P) = left B (right A P) := by sorry

theorem right_one (P : Kernel b s E) : right (1 : Mat s) P = P := by sorry

/-- The translated integrand used to move U through the average. -/
theorem rotate_translate (U V : Group s) (P : Kernel b s E) :
    left U.val (rotate V P) = right U.val (rotate (U * V) P) := by sorry

end Actions

variable [NeZero s] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def average (P : Kernel b s E) : Kernel b s E :=
  fun i k => ∫ U : Group s, rotate U P i k ∂measure s

omit [NeZero s] in
theorem continuous_power (i k : Word b s) : Continuous (fun A => power A i k) := by sorry

omit [NeZero s] in
theorem continuous_rotate (P : Kernel b s E) (i k : Word b s) :
    Continuous (fun U : Group s => rotate U P i k) := by sorry

theorem sum_integral {α : Type*} [Fintype α] (c : α → ℂ) (f : α → Group s → E)
    (hf : ∀ a, Continuous (f a)) :
    (∑ a, c a • ∫ U, f a U ∂measure s) =
      ∫ U, ∑ a, c a • f a U ∂measure s := by sorry

theorem average_intertwines (P : Kernel b s E) (U : Group s) :
    Intertwines (average P) U.val := by sorry

theorem average_expansion (P : Kernel b s E) {e : Word b s} (he : Function.Injective e)
    (i k : Word b s) :
    average P i k = Moments.permutationExpansion (fun σ => average P (e ∘ σ) e) i k := by sorry

theorem average_coefficients (P : Kernel b s E) (hbs : b ≤ s)
    {a : ℕ} (e : Fin b × Fin a ↪ Fin s) :
    ∃ c : Perm b → E,
      (∀ i k, average P i k = Moments.permutationExpansion c i k) ∧
      (∀ π, (∑ z : Fin b → Fin a, average P (fun j => e (j,z j))
        ((fun j => e (j,z j)) ∘ (π : Perm b).symm)) = (a^b) • c π) := by sorry

end FourierSchur.Haar

end
end

-- Haar Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Connectedness after nested pinching, Appendix H.2

The coordinate at vertex i denotes the outgoing group label. Its incoming
label is the coordinate at p i after endpoint matching. The next numerical
factor therefore runs from i to p (τ i). A walk counts data letters not
inside any of its own pinches.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open FourierSchur.HaarOrder Finset
variable {V X : Type} {n : ℕ} {x y : V} {L : List V}

def agrees (T : List (V × V)) (z : V → X) : Prop :=
  ∀ e ∈ T, z e.1 = z e.2

inductive Walk (τ p : Equiv.Perm V) (T : List (V × V)) :
    V → V → ℕ → List V → Prop where
  | empty (i : V) : Walk τ p T i i 0 []
  | data (i : V) : Walk τ p T i (τ i) 1 [i]
  | auxiliary (i : V) (h : (p i,i) ∈ T) : Walk τ p T i (τ i) 0 [i]
  | product {i j k : V} {a b : ℕ} {P Q : List V} :
      Walk τ p T i j a P → Walk τ p T j k b Q → Walk τ p T i k (a+b) (P++Q)
  | pinch {i j : V} {a : ℕ} {P : List V} :
      Walk τ p T i j a P → a ≤ 1 → (p i,τ.symm j) ∈ T → Walk τ p T i j 0 P

variable {τ p : Equiv.Perm V} {T : List (V × V)}

theorem Walk.connected (h : Walk τ p T x y n L) (z : V → X)
    (ht : agrees T z) (he : ∀ i, z (p (τ i)) = z i) :
    (n = 0 → z (p x) = z (p y)) ∧
    (n ≤ 1 → ∀ i ∈ L, z (p i) = z (p x) ∨ z (p i) = z (p y)) := by sorry

theorem Walk.cover [DecidableEq X] (h : Walk τ p T x y n L) (z : V → X)
    (ht : agrees T z) (he : ∀ i, z (p (τ i)) = z i) :
    ∃ S : Finset X, S.card ≤ n ∧ z (p y) ∈ insert (z (p x)) S ∧
      ∀ i ∈ L, z (p i) ∈ insert (z (p x)) S := by sorry

variable [Fintype V]

omit [Fintype V] in
theorem Walk.count [Fintype X] (h : Walk τ p T x y n L) (hall : ∀ i, i ∈ L) (z : V → X)
    (hz : Function.Surjective z) (ht : agrees T z) (he : ∀ i, z (p (τ i)) = z i) :
    Fintype.card X ≤ n + 1 := by sorry

def Equivalent (T : List (V × V)) (q v : Equiv.Perm V) : Prop :=
  ∀ (X : Type) (z : V → X), agrees T z → ∀ i, z (q i) = z (v i)

/-- Splice at repeated vertices until every forced equality is within
one cycle. This implements the Euler-tour step without orienting a graph. -/
theorem join_all (T : List (V × V)) (v : Equiv.Perm V) :
    ∃ q : Equiv.Perm V, Equivalent T q v ∧ agrees T (orbit q) := by sorry

theorem Walk.min_loops (h : Walk τ p T x y n L) (hall : ∀ i, i ∈ L) :
    ∃ q : Equiv.Perm V, Equivalent T q (p * τ) ∧ Nat.card (OrbitOf q) ≤ n + 1 := by sorry

end FourierSchur.HaarLoops

end
end

-- Haar Pairing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The endpoint permutation and its cost for one Wick pattern -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarWick
open FourierSchur.HaarOrder
variable {V : Type*} [DecidableEq V]

def perm : Pairs V → Equiv.Perm V
  | [] => 1
  | (x,y)::P => perm P * Equiv.swap x y

theorem untouched (P : Pairs V) {x : V} (h : x ∉ vertices P) : perm P x = x := by sorry

theorem moved (P : Pairs V) (hn : (vertices P).Nodup) {x : V} (hx : x ∈ vertices P) :
    perm P x ≠ x ∧ perm P (perm P x) = x := by sorry

theorem pairing_match (C : V → V → Prop) (hs : ∀ x y, C x y → C y x)
    (P : Pairs V) (hn : (vertices P).Nodup) :
    (∀ p ∈ P, C p.1 p.2) ↔ ∀ x ∈ vertices P, C x (perm P x) := by sorry

omit [DecidableEq V] in
theorem indicator_weight (C : V → V → Prop) [DecidableRel C] (f : V → V → ℂ)
    (P : Pairs V) :
    weight (fun x y => if C x y then f x y else 0) P =
      if ∀ p ∈ P, C p.1 p.2 then weight f P else 0 := by sorry

theorem endpoint_weight (C : V → V → Prop) [DecidableRel C]
    (hs : ∀ x y, C x y → C y x) (f : V → V → ℂ)
    {P : Pairs V} {L : List V} (h : (vertices P).Perm L) (hn : L.Nodup) :
    weight (fun x y => if C x y then f x y else 0) P =
      if ∀ x ∈ L, C x (perm P x) then weight f P else 0 := by sorry

theorem perm_length [Fintype V] (P : Pairs V) : distance (perm P) ≤ P.length := by sorry

omit [DecidableEq V] in
theorem weight_bound {r : ℝ} (hr : 0 ≤ r) {f : V → V → ℂ}
    (hf : ∀ x y, ‖f x y‖ * r ≤ 1) (P : Pairs V) :
    ‖weight f P‖ * r^P.length ≤ 1 := by sorry

theorem distance_bound [Fintype V] {r : ℝ} (hr : 1 ≤ r) {f : V → V → ℂ}
    (hf : ∀ x y, ‖f x y‖ * r ≤ 1) (P : Pairs V) :
    ‖weight f P‖ * r^(distance (perm P)) ≤ 1 := by sorry

end FourierSchur.HaarWick

end
end

-- Haar Cycles
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Cycle estimates with all reordering corrections

Remove a vertex from a permutation by splicing its incoming and outgoing
edges together. First find a good ordering recursively by multiplying these
two matrices. Then use the exchange law to reach the requested ordering.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder

open FourierSchur.HaarTrace Finset

variable {V I H : Type*} [DecidableEq V]

def charge (d : V → ℝ) (l : List V) := (l.map d).prod

theorem charge_merge (d : V → ℝ) {l : List V} (h : l.Nodup) (i j : V) (hj : j ∈ l) :
    charge (Function.update d j (d j * d i)) l = d i * charge d l := by sorry

theorem splice_predecessor {p : Equiv.Perm V} {l : List V} {i j : V}
    (hl : Valid p (i :: l)) (hp : p j = i) (hj : j ≠ i) :
    j ∈ l ∧ Valid (splice p i j) l := by sorry

omit [DecidableEq V] in
theorem perm_insert (P Q : List V) (i j : V) :
    (i :: (P ++ j :: Q)).Perm (P ++ j :: i :: Q) := by sorry

variable [Fintype V] [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem real_nsmul (n : ℕ) (x : Op H) : ‖n • x‖ = (n:ℝ) * ‖x‖ := by sorry

/-- The weight increases by at most r whenever one transposition is
introduced. Thus each nontrivial cycle of m letters can pay for m−1 swaps. -/
theorem cycle_order (X : Family V I (Op H)) (d : V → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, Segment r (d i) (X i)) (w : Equiv.Perm V → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hw1 : w 1 = 1)
    (hscale : ∀ p i j, w p ≤ r * w (splice p i j))
    (p : Equiv.Perm V) (l : List V) (hl : Valid p l) :
    ∃ t : List V, l.Perm t ∧
      w p * ‖tour (blocks X) p t‖ ≤
      ‖(Fintype.card (V → I)) • (1 : Op H)‖ * (r / Fintype.card I)^l.length * charge d l := by sorry

/-- The estimate for an arbitrary ordering, retaining all free assignments. -/
theorem all_orders {A : Blocks V I (Op H)} {same : V → V → Prop} [DecidableRel same]
    (h : Exchange A same) {r D : ℝ} (hr : 0 ≤ r) (hD : (Fintype.card I:ℝ) ≤ D)
    (ha : ∀ i j, Segment r D (Matrix.of (A i j))) (w : Equiv.Perm V → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hw1 : w 1 = 1)
    (hscale : ∀ p i j, w p ≤ r * w (splice p i j))
    (p : Equiv.Perm V) (l : List V) (hl : Valid p l) :
    w p * ‖tour A p l‖ ≤ ‖(Fintype.card (V → I)) • (1 : Op H)‖ *
      (r / Fintype.card I * D * (1 + 2 * (l.length:ℝ)^2))^l.length := by sorry

end FourierSchur.HaarOrder

end
end

-- Fock Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The two Cartesian oscillators per entry in (7.3)
The normalized creation field is constructed from position and momentum.
All contractions are identities on the full vacuum sector.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockFields

open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.Collective
open scoped Real

variable {X M : Type*} [DecidableEq M]

def normFactor (r : ℕ) : ℂ := (↑(√(2 * (r : ℝ))) : ℂ)⁻¹

theorem normFactor_real (r : ℕ) : star (normFactor r) = normFactor r := by sorry

theorem normFactor_sq (r : ℕ) : normFactor r * normFactor r = (2 * (r : ℂ))⁻¹ := by sorry

theorem normFactor_two (r : ℕ) : normFactor r * normFactor r * 2 = (r : ℂ)⁻¹ := by sorry

def position (m : M) : Op (Joint X M) := normFactor 1 • (create m + star (create m))

def momentum (m : M) : Op (Joint X M) :=
  normFactor 1 • (Complex.I • (create m - star (create m)))

theorem position_self (m : M) : star (position (X := X) m) = position m := by sorry

theorem momentum_self (m : M) : star (momentum (X := X) m) = momentum m := by sorry

theorem recover (m : M) :
    normFactor 1 • (position (X := X) m - Complex.I • momentum m) = create m := by sorry

abbrev States (X M : Type*) := Joint X (M × Bool)

def positionEntry (r : ℕ) (e : M) : Op (States X M) :=
  normFactor r • (position (e,false) + Complex.I • position (e,true))

def momentumEntry (r : ℕ) (e : M) : Op (States X M) :=
  normFactor r • (momentum (e,false) + Complex.I • momentum (e,true))

def circular (r : ℕ) (e : M) : Op (States X M) :=
  normFactor r • (create (e,false) + Complex.I • create (e,true))

/-- Exact normalization in (7.3), including both independent coordinates. -/
theorem creation_entry (r : ℕ) (e : M) :
    normFactor 1 • (positionEntry (X := X) r e - Complex.I • momentumEntry r e) =
      circular r e := by sorry

theorem commutes_circular (r : ℕ) (A : Op (States X M)) (e : M)
    (h : ∀ b : Bool, Commute A (create (e,b))) : Commute A (circular r e) := by sorry

theorem circular_commute (r : ℕ) (e f : M) :
    Commute (circular (X := X) r e) (circular r f) := by sorry

theorem adjoint_commute (r : ℕ) {e f : M} (h : e ≠ f) :
    Commute (star (circular (X := X) r e)) (circular r f) := by sorry

variable [Fintype M] (p : X → Prop) [DecidablePred p]

theorem vacuum_zero (r : ℕ) (e : M) :
    star (circular r e) * vacuum (M × Bool) p = 0 := by sorry

theorem vacuum_pair (r : ℕ) (e f : M) :
    star (circular r e) * circular r f * vacuum (M × Bool) p =
      if e = f then (r : ℂ)⁻¹ • vacuum (M × Bool) p else 0 := by sorry

end FourierSchur.FockFields

end
end

-- Haar Dynamics Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (H.3). Polynomial matrices on the finite and extended domains -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary Finset UniformSpace

variable {I D : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  (F : Family D)

theorem bounded (A : F.poly) {C : ℝ} (h : ∀ x, ‖A.val x‖ ≤ C * ‖x‖)
    (x : F.V) : ‖F.lift A x‖ ≤ C * ‖x‖ := by sorry

def down : Matrix I I F.poly →ₐ[ℂ] Mat I D := F.poly.val.mapMatrix
def up : Matrix I I F.poly →ₐ[ℂ] Mat I F.V := F.lift.mapMatrix
def run : Matrix I I F.poly →ₐ[ℂ] Module.End ℂ (Multi I F.V) := act.comp (up F)

theorem down_apply (M : Matrix I I F.poly) (i j : I) :
    down F M i j = (M i j).val := by sorry

theorem up_apply (M : Matrix I I F.poly) (i j : I) :
    up F M i j = F.lift (M i j) := by sorry

theorem down_injective : Function.Injective (down (I:=I) F) := by sorry

theorem run_apply (M : Matrix I I F.poly) (x : Multi I F.V) (i : I) :
    run F M x i = ∑ j, F.lift (M i j) (x j) := by sorry

theorem down_scalar (A : F.poly) :
    down F (Matrix.scalar I A) = Matrix.scalar I A.val := by sorry

theorem run_scalar (A : F.poly) :
    run F (Matrix.scalar I A) = diag I (F.lift A) := by sorry

theorem continuous_run (M : Matrix I I F.poly)
    (h : ∀ i j, ∃ C : ℝ, ∀ x, ‖down F M i j x‖ ≤ C * ‖x‖) :
    Continuous (run F M) := by sorry

end FourierSchur.HaarDynamics

end
end

-- Haar Final Param Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exponential bookkeeping for weak trace replacement

Every estimate uses the common envelope S = exp(aL). The scalar
bound is used only on strings of length at most 2d.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarFinalParam

variable {L c h d g r : ℕ} {a S x y : ℝ}

def loss (g r h d : ℕ) (ρ T : ℝ) : ℝ :=
  let s := ((g*r:ℕ):ℝ)
  let N := ((2*d:ℕ):ℝ)
  (1+2*s)^4 * (1+2*ρ^2*g + 2*N + h*(N*(3*s)*T))

theorem add_exp {p q : ℕ} (hs : 2 ≤ S) (hx : x ≤ S^p) (hy : y ≤ S^q) :
    x+y ≤ S^(max p q + 1) := by sorry

theorem mul_exp {p q : ℕ} (hs : 0 ≤ S) (hy₀ : 0 ≤ y)
    (hx : x ≤ S^p) (hy : y ≤ S^q) : x*y ≤ S^(p+q) := by sorry

theorem bound_one (hx : x ≤ S) : x ≤ S^1 := by sorry

theorem degree_exp (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hd : d ≤ 2*L+2) :
    (d:ℝ) ≤ Real.exp (a*L)^2 := by sorry

theorem loss_exp [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c) (hd : d ≤ 2*L+2) :
    loss g r h d (radius L c) (duration L c) ≤ Real.exp (a*L)^19 := by sorry

theorem factor_exp [NeZero r] (hS : 240 ≤ S) (hs : ((g*r:ℕ):ℝ) ≤ S) :
    1 + g*(4*(2*((g*r:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))) + 2 + 8*g) ≤ S^9 := by sorry

theorem numerator_exp [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) :
    Real.sqrt (2*((g*r:ℕ):ℝ)) * (radius L c * g) ≤ Real.exp (a*L)^3 := by sorry

/-- Weak replacement, including both scalar strings and all h steps,
has exponentially vanishing error for every allowed d. -/
theorem weak_decay [NeZero r] {F : ℝ} (hL : 240 ≤ L)
    (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c) (hd : d ≤ 2*L+2)
    (hF₀ : 0 ≤ F) (hF : F ≤ Real.exp (a*L)^9) :
    (2*((g*r:ℕ):ℝ))^2 * (loss g r h d (radius L c) (duration L c)^d)^2 * d *
      (F^h * (Real.sqrt (2*((g*r:ℕ):ℝ)) * (radius L c * g) / (radius L c)^cut L c))
        ≤ Real.exp (-(L:ℝ)) := by sorry

end FourierSchur.HaarFinalParam

end
end

-- Haar Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Ordered data products and permutation coefficients in (H.2)

The algebra need not be commutative. Each kernel entry is an ordered product
of data entries, the latter conjugated by the *same* Haar unitary.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open Finset MeasureTheory
open scoped Matrix.Norms.L2Operator

attribute [local instance] compact_group groupMeasurable groupBorel probability left_invariant

variable {b s a : ℕ}

def ordered {E : Type*} [Monoid E] (f : Fin b → E) : E := (List.ofFn f).prod

theorem ordered_cons {E : Type*} [Monoid E] (f : Fin (b+1) → E) :
    ordered f = f 0 * ordered (fun j : Fin b => f j.succ) := by sorry

/-- Finite distributive expansion with the operator order retained. -/
theorem ordered_sum {E ι : Type*} [Semiring E] [Fintype ι] (f : Fin b → ι → E) :
    ordered (fun j => ∑ x, f j x) =
      ∑ z : Fin b → ι, ordered (fun j => f j (z j)) := by sorry

theorem ordered_smul {E : Type*} [Ring E] [Algebra ℂ E] (u : Fin b → ℂ) (f : Fin b → E) :
    ordered (fun j => u j • f j) = (∏ j, u j) • ordered f := by sorry

abbrev Factors (b s : ℕ) (E : Type*) := Fin b → Fin s → Fin s → E

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

def kernelOf (T : Factors b s E) : Kernel b s E :=
  fun i k => ordered (fun j => T j (i j) (k j))

def conjugateBlock (U : Group s) (A : Fin s → Fin s → E) (i k : Fin s) : E :=
  ∑ x, U.val i x • ∑ y, star (U.val k y) • A x y

/-- All b letters rotate together. The scalar coefficients commute past
operator-valued entries, which stay in their original order. -/
theorem rotate_kernel (U : Group s) (T : Factors b s E) (i k : Word b s) :
    rotate U (kernelOf T) i k =
      ordered (fun j => conjugateBlock U (T j) (i j) (k j)) := by sorry

variable [NeZero s]

def moment (T : Factors b s E) : Kernel b s E :=
  fun i k => ∫ U : Group s, ordered (fun j =>
    conjugateBlock U (T j) (i j) (k j)) ∂measure s

theorem moment_eq_average (T : Factors b s E) :
    moment T = average (kernelOf T) := by sorry

theorem moment_integrable (T : Factors b s E) (i k : Word b s) :
    Integrable (fun U => ordered (fun j => conjugateBlock U (T j) (i j) (k j))) (measure s) := by sorry

def testWord (e : Fin b × Fin a ↪ Fin s) (z : Fin b → Fin a) : Word b s := fun j => e (j,z j)

/-- Sum of the unaveraged ordered products for a single permutation. -/
def cycleSum (T : Factors b s E) (e : Fin b × Fin a ↪ Fin s)
    (π : Perm b) (U : Group s) : E :=
  ∑ z, ordered (fun j => conjugateBlock U (T j) (testWord e z j) (testWord e z (π.symm j)))

omit [NeZero s] in
theorem cycleSum_rotate (T : Factors b s E) (e : Fin b × Fin a ↪ Fin s)
    (π : Perm b) (U : Group s) :
    cycleSum T e π U =
      ∑ z, rotate U (kernelOf T) (testWord e z) (testWord e z ∘ π.symm) := by sorry

theorem cycleSum_integral (T : Factors b s E) (e : Fin b × Fin a ↪ Fin s) (π : Perm b) :
    (∫ U, cycleSum T e π U ∂measure s) =
      ∑ z, moment T (testWord e z) (testWord e z ∘ π.symm) := by sorry

/-- Disjoint test sets of the exact size used in Appendix H.2. -/
def testSets (b s : ℕ) : Fin b × Fin (s/b) ↪ Fin s :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.mul_div_le s b))

omit [NeZero s] in
theorem test_size (hb : 0 < b) (hbs : b ≤ s) : 0 < s/b ∧ s ≤ 2*b*(s/b) := by sorry

/-- (H.2), in the unnormalized form used in the norm estimate.
There are no representation-theoretic or Haar-mixing hypotheses. -/
theorem haar_moment (T : Factors b s E) (hbs : b ≤ s) :
    ∃ c : Perm b → E,
      (∀ i k, moment T i k = Moments.permutationExpansion c i k) ∧
      (∀ π, (∫ U, cycleSum T (testSets b s) π U ∂measure s) = ((s/b)^b) • c π) := by sorry

end FourierSchur.Haar

end
end

-- Comb Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Hermitian generator lists for each comb level (F.6)

The two residues in (6.2) have simultaneous fixed generators. There
is one generator for the sibling couplings and one per binary digit
for the prefix couplings. Reversing the index order treats the dual comb.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CombLayer
open Finset Collective TransportBracket DyadicPrefix

variable {S I R J : Type} [Fintype S] [Fintype I] [Fintype J]
  [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  {E : S → I → I → R} {δ : ℂ} {a : I → ℂ} {n : ℕ}

omit [Fintype I] in
theorem adjoint_mask (he : ∀ s, AdjointUnits (E s)) {p : S → ℂ} (hp : Signed p) :
    AdjointUnits (mask E univ p) := by sorry

theorem hermitian (he : ∀ s, AdjointUnits (E s))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) (hδ : star δ = δ)
    {p q : S → ℂ} (hp : Signed p) (hq : Signed q) (hd : ∀ s, p s * q s = 0)
    (a : I → ℂ) : IsSelfAdjoint (ham E δ p q a (star a)) := by sorry

theorem hermitian_sum (he : ∀ s, AdjointUnits (E s))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) (hδ : star δ = δ)
    {p q : J → S → ℂ} (hp : ∀ j, Signed (p j)) (hq : ∀ j, Signed (q j))
    (hd : ∀ j s, p j s * q j s = 0) (a : I → ℂ) :
    IsSelfAdjoint (∑ j, ham E δ (p j) (q j) a (star a)) := by sorry

omit [StarRing R] [StarModule ℂ R] in
theorem reflected (E : S → I → I → R) (δ : ℂ) (a b : I → ℂ)
    (f : S → Fin (2^n)) (u x : S → ℂ) :
    (∑ j : Fin (2^n), ham E δ (fun s => if j < f s then u s else 0) (oneBlock f x j) a b) =
      ∑ d, layer E δ a b (Fin.rev ∘ f) u x d := by sorry

theorem layer_hermitian (he : ∀ s, AdjointUnits (E s))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) (hδ : star δ = δ)
    (a : I → ℂ) (f : S → Fin (2^n)) {u x : S → ℂ} (hu : Signed u) (hx : Signed x)
    (d : Fin n) : IsSelfAdjoint (layer E δ a (star a) f u x d) := by sorry

/-- A single list of n+1 fixed Hermitian generators for both residues,
    valid for every diagonal phase vector of sup norm at most one. -/
theorem residues (he : ∀ s, AdjointUnits (E s))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) (hδ : star δ = δ)
    (ha : Small a) (f : S → Fin (2^n)) {u x y : S → ℂ}
    (hu : Signed u) (hx : Signed x) (hy : Signed y) (hd : ∀ s, x s * y s = 0) :
    ∃ H : Fin (n+1) → R,
      (∀ j, IsSelfAdjoint (H j) ∧ Generator E δ (H j)) ∧
      (∑ j, ham E δ (preceding f u j) (oneBlock f x j) a (star a)) =
        ∑ d : Fin n, H d.succ ∧
      (∑ j, ham E δ (oneBlock f x j) (oneBlock f y j) a (star a)) = H 0 := by sorry

omit [StarRing R] [StarModule ℂ R] in
theorem generator_skew {X : R} (hX : Generator E δ X) :
    Generator E δ (Complex.I • X) := by sorry

theorem skew {X : R} (hX : IsSelfAdjoint X) : star (Complex.I • X) = -(Complex.I • X) := by sorry

end FourierSchur.CombLayer

end
end

-- Haar Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit cost of the contraction sum before Haar integration. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder

open FourierSchur.HaarTrace

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weight_step (p : Equiv.Perm V) (i j : V) {r : ℝ} (hr : 1 ≤ r) :
    r^(distance p) ≤ r * r^(distance (splice p i j)) := by sorry

theorem cancel_card {a r s x : ℝ} {b k : ℕ} (ha : 0 < a) (hr : 0 < r) (hk : k ≤ b)
    (h : r^k * x ≤ a^b * (r/a * (2*s) * (1+2*(b:ℝ)^2))^b) :
    x ≤ (2*(1+2*(b:ℝ)^2))^b * s^b * r^(b-k) := by sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {b a : ℕ} [NeZero a]

/-- Ordered contraction with disjoint test sets. A transposition changes
the exponent by at most one. The power of a cancels exactly. -/
theorem polynomial_bound {A : Blocks (Fin b) (Fin a) (Op H)}
    {same : Fin b → Fin b → Prop} [DecidableRel same]
    (h : Exchange A same) {r s : ℝ} (hr : 1 ≤ r) (hs : a ≤ 2*s)
    (ha : ∀ i j, Segment r (2*s) (Matrix.of (A i j))) (p : Equiv.Perm (Fin b)) :
    ‖tour A p (List.finRange b)‖ ≤
      (2*(1+2*(b:ℝ)^2))^b * s^b * r^(b - distance p) := by sorry

end FourierSchur.HaarOrder

end
end

-- Haar Quadrature
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Vacuum contractions of arbitrary Cartesian quadratures in (7.3) -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarQuadrature
open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.Collective FourierSchur.FockFields
variable {X M : Type*} [DecidableEq M]

/-- True selects momentum. -/
def Q (q : Bool) (m : M) : Op (Joint X M) := if q then momentum m else position m

def amplitude (q : Bool) : ℂ := normFactor 1 * (if q then Complex.I else 1)

def low (q : Bool) (m : M) : Op (Joint X M) := star (amplitude q) • star (create m)

theorem split_Q (q : Bool) (m : M) :
    Q (X:=X) q m = amplitude q • create m + low q m := by sorry

theorem Q_self (q : Bool) (m : M) : star (Q (X:=X) q m) = Q q m := by sorry

theorem lower_Q (q : Bool) (m n : M) :
    bracket (star (create (X:=X) m)) (Q q n) =
      if m = n then amplitude q • (1 : Op (Joint X M)) else 0 := by sorry

/-- True selects the opposite orientation, i.e. the adjoint entry. -/
def phase (b : Bool) : ℂ := if b then -Complex.I else Complex.I

def entry (r : ℕ) (q b : Bool) (m : M) : Op (States X M) :=
  normFactor r • (Q q (m,false) + phase b • Q q (m,true))

def lower (r : ℕ) (q b : Bool) (m : M) : Op (States X M) :=
  normFactor r • (low q (m,false) + phase b • low q (m,true))

theorem actual (r : ℕ) (q b : Bool) (m : M) :
    entry (X:=X) r q b m =
      let A := if q then momentumEntry r m else positionEntry r m
      if b then star A else A := by sorry

def factor (r : ℕ) (q t : Bool) : ℂ :=
  (r:ℂ)⁻¹ * star (amplitude q) * amplitude t

theorem amplitude_le (q : Bool) : ‖amplitude q‖ ≤ 1 := by sorry

theorem factor_le (r : ℕ) (q t : Bool) : ‖factor r q t‖ * r ≤ 1 := by sorry

theorem br_sum {R : Type*} [Ring R] (a b c : R) :
    bracket (a+b) c = bracket a c + bracket b c := by sorry

theorem br_add {R : Type*} [Ring R] (a b c : R) :
    bracket a (b+c) = bracket a b + bracket a c := by sorry

theorem br_scale {R : Type*} [Ring R] [Algebra ℂ R] (a b : R) (z : ℂ) :
    bracket a (z • b) = z • bracket a b := by sorry

theorem phase_dot (b c : Bool) :
    1 + phase b * phase c = if b ≠ c then 2 else 0 := by sorry

theorem contraction (r : ℕ) (q t b c : Bool) (m n : M) :
    bracket (lower (X:=X) r q b m) (entry r t c n) =
    (if m = n ∧ b ≠ c then factor r q t else 0) • (1 : Op (States X M)) := by sorry

variable [Fintype M] (p : X → Prop) [DecidablePred p]

theorem vacuum_squared : vacuum M p * vacuum M p = vacuum M p := by sorry

theorem bra_zero (m : M) : vacuum M p * create m = 0 := by sorry

theorem bra (r : ℕ) (q b : Bool) (m : M) :
    vacuum (M × Bool) p * entry r q b m = vacuum (M × Bool) p * lower r q b m := by sorry

theorem ket (r : ℕ) (q b : Bool) (m : M) :
    lower r q b m * vacuum (M × Bool) p = 0 := by sorry

end FourierSchur.HaarQuadrature

end
end

-- Haar Conjugation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Preservation of the data commutators under a common unitary basis change. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open Finset
open scoped Matrix.Norms.L2Operator

variable {s : ℕ} {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

abbrev Data (W D : Type*) (s : ℕ) (E : Type*) := W → D → D → Fin s → Fin s → E

def weight (U : Group s) (i j : Fin s) (x : Fin s × Fin s) : ℂ :=
  U.val i x.1 * star (U.val j x.2)

theorem block_pair (U : Group s) (A : Fin s → Fin s → E) (i j : Fin s) :
    conjugateBlock U A i j = ∑ x, weight U i j x • A x.1 x.2 := by sorry

theorem row_identity (U : Group s) (i j : Fin s) :
    (∑ a, U.val i a * star (U.val j a)) = if i = j then 1 else 0 := by sorry

theorem contract_weight (U : Group s) (i j k l : Fin s) (A : Fin s → Fin s → E) :
    (∑ x, ∑ y, (weight U i j x * weight U k l y) •
        (if x.1 = y.2 then A y.1 x.2 else 0)) =
      if i = l then conjugateBlock U A k j else 0 := by sorry

theorem contract_if (U : Group s) (i j k l : Fin s) (A : Fin s → Fin s → E)
    (P : Prop) [Decidable P] :
    (∑ x, ∑ y, (weight U i j x * weight U k l y) •
        (if P ∧ x.1 = y.2 then A y.1 x.2 else 0)) =
      if P ∧ i = l then conjugateBlock U A k j else 0 := by sorry

theorem exchange_sum {ι : Type*} [Fintype ι] (u v : ι → ℂ) (A B : ι → E)
    (P Q : ι → ι → E)
    (h : ∀ x y, A x * B y = B y * A x + P x y - Q y x) :
    (∑ x, u x • A x) * (∑ y, v y • B y) =
      (∑ y, v y • B y) * (∑ x, u x • A x) +
      (∑ x, ∑ y, (u x * v y) • P x y) -
      (∑ y, ∑ x, (v y * u x) • Q y x) := by sorry

variable {W D : Type*} [DecidableEq W] [DecidableEq D]

/-- W selects the data word. D selects the set index in the enlarged alphabet.
These are the transposed matrix-unit relations for S = r T. -/
def DataLaw (S : Data W D s E) : Prop :=
  ∀ w v a b c d i j k l,
    S w a b i j * S v c d k l = S v c d k l * S w a b i j +
      (if (w = v ∧ a = d) ∧ i = l then S v c b k j else 0) -
      (if (v = w ∧ c = b) ∧ k = j then S w a d i l else 0)

def rotateData (U : Group s) (S : Data W D s E) : Data W D s E :=
  fun w a b => conjugateBlock U (S w a b)

theorem DataLaw.rotate {S : Data W D s E} (h : DataLaw S) (U : Group s) :
    DataLaw (rotateData U S) := by sorry

end FourierSchur.Haar

end
end
