import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import FourierSchur.Interactions.TwoGroupLaplacian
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

theorem lower_up (i : M) (n : M → ℕ) : down i (up i n) = n := by
  simp [up, down, Function.update_idem]

theorem raise_down (i : M) (n : M → ℕ) (hn : n i ≠ 0) : up i (down i n) = n := by
  simp [up, down, Function.update_idem, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]

def raiseLin (i : M) : Lin (Joint X M) :=
  columns fun z => (↑(√((z.2 i : ℝ) + 1)) : ℂ) • basis (z.1, up i z.2)

def lowerLin (i : M) : Lin (Joint X M) :=
  columns fun z => (↑(√(z.2 i : ℝ)) : ℂ) • basis (z.1, down i z.2)

theorem raise_adj (i : M) : Adj (raiseLin (X := X) i) (lowerLin i) := by
  classical
  rintro ⟨x,n⟩ ⟨y,m⟩
  rw [lowerLin, raiseLin, columns_basis, columns_basis]
  dsimp only
  by_cases h : (x,up i n) = (y,m)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [lower_up]
    simp [basis, up]
  · by_cases h0 : m i = 0
    · simp [h0, basis, h]
    have hx : (y,down i m) ≠ (x,n) := by
      intro e
      apply h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [raise_down i m h0]
    simp [basis, hx, h]

def create (i : M) : Op (Joint X M) := ⟨_,_,raise_adj i⟩

theorem create_basis (i : M) (x : X) (n : M → ℕ) :
    act (create i) (basis (x,n)) =
      (↑(√((n i : ℝ)+1)) : ℂ) • basis (x, up i n) := by
  exact columns_basis _ _

theorem annihilate_basis (i : M) (x : X) (n : M → ℕ) :
    act (star (create i)) (basis (x,n)) =
      (↑(√(n i : ℝ)) : ℂ) • basis (x, down i n) := by
  have h : act (star (create (X := X) i)) = lowerLin i :=
    (adjoint_spec _).unique (raise_adj i)
  rw [h]
  exact columns_basis _ _

theorem create_commute (i j : M) : Commute (create (X := X) i) (create j) := by
  by_cases hij : i = j
  · subst j; exact Commute.refl _
  apply op_ext
  rintro ⟨x,n⟩
  simp only [act_mul, create_basis, map_smul, smul_smul, up,
    Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
  rw [Function.update_comm (Ne.symm hij), mul_comm]

theorem annihilate_commute {i j : M} (hij : i ≠ j) :
    Commute (star (create (X := X) i)) (create j) := by
  apply op_ext
  rintro ⟨x,n⟩
  simp only [act_mul, create_basis, annihilate_basis, map_smul, smul_smul, up, down,
    Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
  rw [Function.update_comm (Ne.symm hij), mul_comm]

theorem coeff_square {t : ℝ} (h : 0 ≤ t) :
    (↑(√t) : ℂ) * ↑(√t) = (t : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]

theorem canonical_relation (i : M) :
    star (create (X := X) i) * create i = create i * star (create i) + 1 := by
  apply op_ext
  rintro ⟨x,n⟩
  have hu : up i n i = n i+1 := by simp [up]
  have hd : down i n i = n i-1 := by simp [down]
  simp only [act_mul, act_add, act_one, create_basis, map_smul, annihilate_basis, hu, hd,
    lower_up, Nat.cast_add, Nat.cast_one, smul_smul]
  rw [coeff_square (by positivity)]
  by_cases hn : n i = 0
  · simp [hn]
  have he : ((n i-1 : ℕ) : ℝ) + 1 = n i := by
    rw [Nat.cast_sub (by omega : 1 ≤ n i), Nat.cast_one, sub_add_cancel]
  rw [he, coeff_square (by positivity), raise_down _ _ hn, Complex.ofReal_add, Complex.ofReal_one,
    add_smul, one_smul]

variable [Fintype M]

def vacuum (M : Type*) [Fintype M] (p : X → Prop) [DecidablePred p] : Op (Joint X M) :=
  project (fun z => p z.1 ∧ z.2 = 0)

variable (p : X → Prop) [DecidablePred p]

omit [DecidableEq M] in
theorem vacuum_basis (x : X) (n : M → ℕ) :
    act (vacuum M p) (basis (x,n)) = if p x ∧ n = 0 then basis (x,n) else 0 := by
  exact project_basis _ _

theorem annihilate_vacuum (i : M) : star (create i) * vacuum M p = 0 := by
  apply op_ext
  rintro ⟨x,n⟩
  rw [act_mul, vacuum_basis, act_zero]
  split
  · next h => simp [h.2, annihilate_basis]
  · exact map_zero _

theorem one_particle (i j : M) :
    star (create i) * create j * vacuum M p = if i = j then vacuum M p else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, canonical_relation, add_mul, mul_assoc,
      annihilate_vacuum, mul_zero, one_mul, zero_add]
  · rw [if_neg h, (annihilate_commute h).eq, mul_assoc, annihilate_vacuum, mul_zero]

end FourierSchur.Oscillator

end
end

-- Transport Norm
section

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
    act (dress a b M) v = phase a (act M (phase b v)) := by
  funext i
  simp only [act,dress,phase,Matrix.of_apply,LinearMap.smul_apply,map_smul,Finset.smul_sum,
    smul_smul]

theorem act_add (M N : Block I V) (v : I → V) :
    act (M+N) v = act M v + act N v := by
  funext i
  simp [act,Finset.sum_add_distrib]

theorem act_sub (M N : Block I V) (v : I → V) :
    act (M-N) v = act M v - act N v := by
  funext i
  simp [act,Finset.sum_sub_distrib]

theorem act_mul (M N : Block I V) (v : I → V) :
    act (M*N) v = act M (act N v) := by
  funext i
  simp only [act,Matrix.mul_apply,LinearMap.sum_apply,Module.End.mul_apply,map_sum]
  exact Finset.sum_comm

theorem act_average {J : Type} [Fintype J] (t : J → ℂ) (M : J → Block I V) (v : I → V) :
    act (∑ j, t j • M j) v = ∑ j, t j • act (M j) v := by
  funext i
  simp only [act,Matrix.sum_apply,Matrix.smul_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_comm

theorem triangle {J : Type} [Fintype J] (p : Seminorm ℂ V) (f : J → V) :
    p (∑ j, f j) ≤ ∑ j, p (f j) :=
  Finset.le_sum_of_subadditive p (map_zero _).le (map_add_le_add p) _ _

theorem average {J : Type} [Fintype J] (p : Seminorm ℂ V) {f : J → V} {t : J → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (ht : ∑ j, ‖t j‖ ≤ 1) (h : ∀ j, p (f j) ≤ B) :
    p (∑ j, t j • f j) ≤ B := by
  refine (triangle p _).trans ?_
  calc
    _ ≤ ∑ j, ‖t j‖ * B := Finset.sum_le_sum fun j _ => by
      rw [map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)
    _ ≤ B := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hB ht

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
    InWidth W (m+n) (act M v) ∧ p (act M v) ≤ c * B^n * p v := by
  have h₀ := hB.nonneg
  induction h generalizing m v with
  | base ha =>
    rw [pow_one,one_mul]
    exact hB.basic _ ha m hm v hv
  | @diag n c M a b ha hb h ih =>
    obtain ⟨hi,hp⟩ := ih hm (v := phase b v) (fun i => (W m).smul_mem (b i) (hv i))
    rw [act_dress]
    exact ⟨fun i => (W _).smul_mem _ (hi i), (hB.diag _ ha _).trans (hp.trans
      (mul_le_mul_of_nonneg_left (hB.diag _ hb _) (mul_nonneg h.nonneg (pow_nonneg h₀ _))))⟩
  | add _ _ ih ig =>
    obtain ⟨hi,hp⟩ := ih hm hv
    obtain ⟨gi,gp⟩ := ig hm hv
    rw [act_add,add_mul,add_mul]
    exact ⟨fun i => (W _).add_mem (hi i) (gi i),
      (map_add_le_add p _ _).trans (add_le_add hp gp)⟩
  | sub _ _ ih ig =>
    obtain ⟨hi,hp⟩ := ih hm hv
    obtain ⟨gi,gp⟩ := ig hm hv
    rw [act_sub,add_mul,add_mul]
    exact ⟨fun i => (W _).sub_mem (hi i) (gi i),
      (map_sub_le_add p _ _).trans (add_le_add hp gp)⟩
  | @mul n r c d M N h g ih ig =>
    obtain ⟨gi,gp⟩ := ig (show m+r ≤ K by omega) hv
    obtain ⟨hi,hp⟩ := ih (show m+r+n ≤ K by omega) gi
    rw [act_mul,show m+(n+r) = m+r+n by omega]
    refine ⟨hi, hp.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left gp (mul_nonneg h.nonneg (pow_nonneg h₀ _))).trans
      (by rw [pow_add]; exact le_of_eq (by ring))
  | @average J _ n c M t hc ht h ih =>
    rw [act_average]
    constructor
    · intro i
      rw [Finset.sum_apply]
      exact (W _).sum_mem fun j _ => (W _).smul_mem _ ((ih j hm hv).1 i)
    · exact average p (mul_nonneg (mul_nonneg hc (pow_nonneg h₀ n)) (apply_nonneg p v))
        ht (fun j => (ih j hm hv).2)

variable [DecidableEq I]

structure Coordinates (p : Seminorm ℂ (I → V)) (q : Seminorm ℂ V) : Prop where
  inject : ∀ i : I, ∀ v : V, p (Pi.single i v) = q v
  extract : ∀ i : I, ∀ v : I → V, q (v i) ≤ p v

theorem trace_bound (hB : Controls E δ W p B K) {q : Seminorm ℂ V}
    (hq : Coordinates p q) {M : Block I V} {n : ℕ} {c : ℝ}
    (h : Cost E δ n c M) (hn : n ≤ K) {v : V} (hv : v ∈ W 0) :
    q (M.trace v) ≤ Fintype.card I * (c * B^n * q v) := by
  rw [Matrix.trace,LinearMap.sum_apply]
  refine (triangle q _).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : InWidth W 0 (Pi.single i v) := by
    intro j
    by_cases hij : j = i
    · simpa [hij] using hv
    · simp [hij]
  have he : act M (Pi.single i v) i = M i i v := by
    rw [act,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    intro j _ hji
    simp [hji]
  rw [Matrix.diag_apply, ← he]
  apply (hq.extract _ _).trans
  simpa [hq.inject] using (control hB h (by simpa using hn : 0 + n ≤ K) hi).2

theorem nested_bound (hE : Laws E) (hB : Controls E δ W p B K) {q : Seminorm ℂ V}
    (hq : Coordinates p q) {x : Op V} (hx : Generator E δ x)
    (l : List (Op V)) (hl : ∀ y ∈ l, Generator E δ y) (hn : l.length+2 ≤ K)
    {v : V} (hv : v ∈ W 0) :
    ‖δ‖ * q (nested x l v) ≤ Fintype.card I *
      (4^l.length * (l.length+1).factorial * B^(l.length+2) * q v) := by
  obtain ⟨M,hM,he⟩ := nested_trace hE hx l hl
  rw [← map_smul_eq_mul, ← LinearMap.smul_apply, he]
  exact trace_bound hB hq hM hn hv

end FourierSchur.TransportNorm

end
end

-- Haar Dynamics Matrix
section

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

theorem matrix_zero : rawAct (0 : Mat I E) = 0 := by
  unfold rawAct
  ext x i
  simp [matrix_apply]

theorem matrix_one [DecidableEq I] : rawAct (1 : Mat I E) = 1 := by
  unfold rawAct
  ext x i
  rw [matrix_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj.symm]

theorem matrix_add (a b : Mat I E) : rawAct (a+b) = rawAct a + rawAct b := by
  unfold rawAct
  ext x i
  simp [matrix_apply,sum_add_distrib]

theorem matrix_mul (a b : Mat I E) : rawAct (a*b) = rawAct a * rawAct b := by
  unfold rawAct
  ext x i
  simp only [matrix_apply,Module.End.mul_apply,Matrix.mul_apply,LinearMap.sum_apply,map_sum]
  rw [sum_comm]

theorem matrix_commutes [DecidableEq I] (z : ℂ) :
    rawAct (algebraMap ℂ (Mat I E) z) = algebraMap ℂ (Module.End ℂ (Multi I E)) z := by
  unfold rawAct
  ext x i
  rw [matrix_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp [Algebra.algebraMap_eq_smul_one]
  · intro j _ hj
    simp [Algebra.algebraMap_eq_smul_one,hj.symm]

def act [DecidableEq I] : Mat I E →ₐ[ℂ] Module.End ℂ (Multi I E) where
  toFun := rawAct
  map_zero' := matrix_zero
  map_one' := matrix_one
  map_add' := matrix_add
  map_mul' := matrix_mul
  commutes' := matrix_commutes

theorem act_apply [DecidableEq I] (a : Mat I E) (x : Multi I E) (i : I) :
    act a x i = ∑ j, a i j (x j) := rfl

def diag (I : Type) [Fintype I] (A : Module.End ℂ E) : Module.End ℂ (Multi I E) where
  toFun x := WithLp.toLp 2 fun i => A (x i)
  map_add' x y := by ext i; simp
  map_smul' z x := by ext i; simp

theorem diag_apply (A : Module.End ℂ E) (x : Multi I E) (i : I) :
    diag I A x i = A (x i) := rfl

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
    (amplify I G).U t x i = G.U t (x i) := rfl

variable [DecidableEq I]

theorem post_act (G : Flow A) (a : Mat I E) (h : ∀ i j, Post G (a i j)) :
    Post (amplify I G) (act a) := by
  intro x t
  refine multi_deriv (fun i s => ∑ j, a i j (G.U s (x j)))
    (fun i => ∑ j, a i j (A (G.U t (x j)))) t ?_
  intro i
  exact HasDerivAt.fun_sum (u:=univ) fun j _ => h i j (x j) t

theorem evolve_act (G : Flow A) (a : Mat I E) (t : ℝ) :
    evolve (amplify I G) (act a) t =
      act (Matrix.of fun i j => evolve G (a i j) t) := by
  ext x i
  simp only [evolve_apply,amplify_apply,act_apply,Matrix.of_apply,map_sum]

omit [NormedSpace ℝ E] in
theorem continuous_act (a : Mat I E) (h : ∀ i j, Continuous (a i j)) :
    Continuous (act a) := by
  refine (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => E)).symm.continuous.comp
    (show Continuous (fun x : Multi I E => fun i => ∑ j, a i j (x j)) from ?_)
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (h i j).comp (PiLp.continuous_apply _ _ j)

end FourierSchur.HaarDynamics

end
end

-- Haar Dynamics Transport
section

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
    B (G.U t x) = G.U t (B x) := by
  have he := DFunLike.congr_fun (fixed G B h hc t) x
  rw [evolve_apply] at he
  rw [← he,← G.add,add_neg_cancel,G.zero]

omit [IsScalarTower ℝ ℂ E] in
include G K in
theorem skew_diff (x y : E) : ⟪(B-A) x,y⟫_ℂ = -⟪x,(B-A) y⟫_ℂ := by
  simp only [LinearMap.sub_apply,inner_sub_left,inner_sub_right,skew G,skew K,neg_sub]
  abel

theorem combined (h : Post G B) (hc : B * A = A * B) (x : E) (t : ℝ) :
    HasDerivAt (fun s => G.U (-s) (K.U s x)) ((B-A) (G.U (-t) (K.U t x))) t := by
  have hk := K.deriv x t
  rw [← K.commute] at hk
  rw [LinearMap.sub_apply,intertwine G h hc,G.commute,← map_sub]
  exact moving G hk

/-- A bounded operator commuting with the difference of the two commuting
    skew generators has the same Heisenberg evolution under both groups. -/
theorem transport (h : Post G B) (hc : B * A = A * B) (T : Module.End ℂ E)
    (ht : Continuous T) (he : T * (B-A) = (B-A) * T) (t : ℝ) :
    evolve G T t = evolve K T t := by
  have hm (x : E) (s : ℝ) :
      T (G.U (-s) (K.U s x)) = G.U (-s) (K.U s (T x)) := by
    let L : E →L[ℂ] E := ⟨T,ht⟩
    have hd (r : ℝ) : HasDerivAt (fun q => T (G.U (-q) (K.U q x)))
        ((B-A) (T (G.U (-r) (K.U r x)))) r := by
      rw [← Module.End.mul_apply,← he,Module.End.mul_apply]
      exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (combined G K h hc x r)
    exact congrFun (solution_unique (skew_diff G K) hd (combined G K h hc (T x))
      (by simp only [neg_zero,G.zero,K.zero])) s
  ext x
  have hi := hm (K.U t x) (-t)
  rw [neg_neg,cancel] at hi
  rw [evolve_apply,evolve_apply,hi,cancel]

end FourierSchur.HaarDynamics

end
end

-- Fock Unitary
section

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
    ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ ∀ i l, ‖F.coords (word l) (x i)‖ ≤ size C R l := by
  choose C R hC hR h using (fun i => F.growth_coords (x i))
  have hc : ∀ i, 0 ≤ C i := fun i => zero_le_one.trans (hC i)
  have hr : ∀ i, 0 ≤ R i := fun i => zero_le_one.trans (hR i)
  refine ⟨max 1 (∑ i, C i),max 1 (∑ i, R i),le_max_left _ _,le_max_left _ _,fun i l => ?_⟩
  refine (h i l).trans (size_mono (hC i) (hR i) l ?_ ?_)
  · exact (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)).trans (le_max_right _ _)
  · exact (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)).trans (le_max_right _ _)

def powers (a : I → I → F.poly) (x : I → F.V) : ℕ → I → F.V
  | 0 => x
  | k+1 => fun i => ∑ j, F.lift (a i j) (powers a x k j)

theorem step_bound (l : List F.Atom) (k : ℕ) (a : I → F.Atom)
    {C R B : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (ha : ∑ i, price (a i) ≤ B) :
    ∑ i, F.cap C R (R*B) (l++[a i]) k ≤ F.cap C R (R*B) l (k+1) := by
  let K := C * R^l.length * weight l * (R*B)^k * Real.sqrt ((l.length+(k+1)).factorial:ℝ) * R
  have he (i : I) : F.cap C R (R*B) (l++[a i]) k = price (a i) * K := by
    rw [cap,List.length_append,List.length_singleton,weight_append,price_cons,price_nil,
      show l.length+1+k = l.length+(k+1) by omega,pow_succ]
    unfold K; ring
  have hw : 0 ≤ weight l := zero_le_one.trans (weight_ge l)
  simp only [he,← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right ha (show 0 ≤ K by unfold K; positivity)).trans_eq ?_
  rw [cap,pow_succ]
  unfold K; ring

theorem regular_powers (a : I → I → F.poly) (ha : ∀ i j, F.Ready (a i j).val)
    (x : I → F.V) (i : I) : F.Regular (fun k => F.powers a x k i) := by
  obtain ⟨C,R,hC,hR,h⟩ := F.initial_bound x
  let g := fun i j => (⟨(a i j).val,ha i j⟩ : F.Atom)
  let B := max 1 (∑ i, ∑ j, price (g i j))
  have hB : 1 ≤ B := le_max_left _ _
  have hb (i : I) : ∑ j, price (g i j) ≤ B :=
    (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun j _ =>
      zero_le_one.trans (price_ge (g t j))) (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨C,R,R*B,hC,hR,one_le_mul_of_one_le_of_one_le hR hB,fun l k => ?_⟩
  induction k generalizing i l with
  | zero => simpa only [powers,cap,Nat.add_zero,pow_zero,mul_one,size] using h i l
  | succ k ih =>
    dsimp only
    rw [powers,map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (F.step_bound l k (g i) hC hR hB (hb i)))
    intro j _
    have e := ih j (l++[g i j])
    rw [word_append,word_cons,word_nil,mul_one] at e
    rw [F.coords_lift]
    exact e

def AnalyticCoeffs {E : Type} [NormedAddCommGroup E] (x : ℕ → E) : Prop :=
  ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ ∀ k, ‖x k‖ ≤ C * R^k * Real.sqrt ((0+k).factorial:ℝ)

variable {F}

theorem Regular.coeffs {f : ℕ → F.V} (hf : F.Regular f) (P : F.poly) :
    AnalyticCoeffs (fun k => F.coords P (f k)) := by
  obtain ⟨C,R,T,hC,hR,hT,h⟩ := hf
  refine words_induction (fun Q : F.poly => AnalyticCoeffs (fun k => F.coords Q (f k)))
    ?_ ?_ ?_ P
  · intro l
    let A := C * R^l.length * weight l * 2^l.length * Real.sqrt l.length.factorial
    refine ⟨max 1 A,2*T,le_max_left _ _,by linarith,fun k => ?_⟩
    refine (h l k).trans ?_
    rw [cap,zero_add]
    have hw : 0 ≤ weight l := zero_le_one.trans (weight_ge l)
    refine (mul_le_mul_of_nonneg_left (factorial_sqrt_bound l.length k)
      (by positivity)).trans ?_
    rw [pow_add]
    calc
      _ = A * (2*T)^k * Real.sqrt k.factorial := by unfold A; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · rintro z Q ⟨A,S,hA,hS,hq⟩
    refine ⟨max 1 ‖z‖ * A,S,one_le_mul_of_one_le_of_one_le (le_max_left _ _) hA,hS,
      fun k => ?_⟩
    have e := argument_smul (F.graph_coords (f k)) z Q
    dsimp only
    rw [e,norm_smul,mul_assoc _ A,mul_assoc _ (A * _)]
    exact mul_le_mul (le_max_right _ _) (hq k) (norm_nonneg _) (by positivity)
  · rintro Q P ⟨A,S,hA,hS,hq⟩ ⟨B,U,hB,hU,hp⟩
    refine ⟨A+B,max S U,by linarith,hS.trans (le_max_left _ _),fun k => ?_⟩
    have e := argument_add (F.graph_coords (f k)) Q P
    dsimp only
    rw [e,add_mul,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hq k).trans ?_) ((hp k).trans ?_))
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _

variable [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D]

def series (f : ℕ → F.V) (t : ℝ) : F.Env :=
  fun P => ∑' k, term t (fun j => F.coords P (f j)) k

omit [IsScalarTower ℝ ℂ D] in
theorem Regular.summable {f : ℕ → F.V} (hf : F.Regular f) (P : F.poly) (t : ℝ) :
    Summable (term t (fun k => F.coords P (f k))) := by
  obtain ⟨_,_,hC,hR,h⟩ := hf.coeffs P
  exact summable_terms (n:=0) hC hR h t

theorem Regular.graph {f : ℕ → F.V} (hf : F.Regular f) (t : ℝ) :
    series f t ∈ F.graph := by
  let g : ℕ → F.Env := fun k P => term t (fun j => F.coords P (f j)) k
  have h : HasSum g (series f t) := Pi.hasSum.mpr fun P => (hf.summable P t).hasSum
  apply F.closed_graph.mem_of_tendsto h
  refine Filter.Eventually.of_forall fun s => F.graph.sum_mem fun k _ => ?_
  have he : g k = ((t^k / k.factorial : ℝ) : ℂ) • (fun P => F.coords P (f k)) := by
    funext P
    simp only [g,term,Pi.smul_apply]
    exact (IsScalarTower.algebraMap_smul ℂ (t^k / k.factorial : ℝ) (F.coords P (f k))).symm
  rw [he]
  exact F.graph.smul_mem _ (F.graph_coords _)

omit [IsScalarTower ℝ ℂ D] in
theorem Regular.growth {f : ℕ → F.V} (hf : F.Regular f) (t : ℝ) :
    Growth (series f t) := by
  obtain ⟨C,R,T,hC,hR,hT,h⟩ := hf
  let A := major (|t| * T)
  refine ⟨max 1 (C*A),2*R,le_max_left _ _,by linarith,fun l => ?_⟩
  have hw := weight_ge l
  have hc : 1 ≤ C * R^l.length * weight l := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hR)) hw
  refine (norm_series (v:=fun j => F.coords (word l) (f j)) (n:=l.length)
    hc hT (h l) t).trans ?_
  rw [size]
  calc
    _ = C*A * (2*R)^l.length * weight l * Real.sqrt l.length.factorial := by unfold A; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

def value {f : ℕ → F.V} (hf : F.Regular f) (t : ℝ) : F.V :=
  F.fromJet (u := series f t) ⟨hf.graph t,hf.growth t⟩

theorem coord_series {f : ℕ → F.V} (hf : F.Regular f) (t : ℝ) (P : F.poly) :
    F.coords P (value hf t) = ∑' k, term t (fun j => F.coords P (f j)) k :=
  F.coords_fromJet _ P

theorem value_zero {f : ℕ → F.V} (hf : F.Regular f) : value hf 0 = f 0 := by
  apply Subtype.ext
  rw [← F.coords_one,coord_series,tsum_eq_single 0]
  · simp [term]
  · intro n hn
    simp [term,zero_pow hn]

theorem coord_deriv {f : ℕ → F.V} (hf : F.Regular f) (P : F.poly) (t : ℝ) :
    HasDerivAt (fun s => F.coords P (value hf s))
      (∑' k, term t (fun j => F.coords P (f (j+1))) k) t := by
  simp only [coord_series]
  obtain ⟨_,_,hC,hR,h⟩ := hf.coeffs P
  exact derivative_terms (v:=fun j => F.coords P (f j)) (n:=0) hC hR h t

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

theorem path_zero (x : I → F.V) (i : I) : F.path a ha x i 0 = x i :=
  value_zero (F.regular_powers a ha x i)

theorem path_coeff (x : I → F.V) (i : I) (P : F.poly) (t : ℝ) :
    HasDerivAt (fun s => F.coords P (F.path a ha x i s))
      (F.coords P (∑ j, F.lift (a i j) (F.path a ha x j t))) t := by
  have he := coord_deriv (F.regular_powers a ha x i) P t
  refine he.congr_deriv ?_
  rw [map_sum]
  simp only [powers,map_sum,coords_lift,path,coord_series,term,Finset.smul_sum]
  exact Summable.tsum_finsetSum (f := fun j => term t
    (fun k => F.coords (P * a i j) (F.powers a x k j)))
      (fun j _ => (F.regular_powers a ha x j).summable _ _)

theorem path_post (x : I → F.V) (i : I) (P : F.poly) (t : ℝ) :
    HasDerivAt (fun s => F.lift P (F.path a ha x i s))
      (F.lift P (∑ j, F.lift (a i j) (F.path a ha x j t))) t := by
  let e : F.V →ₗᵢ[ℝ] Completion D := {
    toLinearMap := F.space.subtypeₗᵢ.toLinearMap.restrictScalars ℝ
    norm_map' := fun _ => rfl }
  refine reflected_deriv e _ _ _ ?_
  change HasDerivAt (fun s => (F.lift P (F.path a ha x i s)).val) (F.lift P (∑ j, F.lift (a i j) (F.path a ha x j t))).val t
  simp only [lift_coe]
  exact F.path_coeff a ha x i P t

theorem path_deriv (x : I → F.V) (i : I) (t : ℝ) :
    HasDerivAt (F.path a ha x i) (∑ j, F.lift (a i j) (F.path a ha x j t)) t := by
  simpa only [map_one,Module.End.one_apply] using F.path_post a ha x i 1 t

variable (hs : ∀ i j x y, ⟪(a i j).val x,y⟫_ℂ = -⟪x,(a j i).val y⟫_ℂ)

def matrix : Module.End ℂ (Multi I F.V) :=
  FockUnitary.matrix (fun i j => F.lift (a i j))

omit [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D] in
include hs in
theorem matrix_skew (x y : Multi I F.V) :
    ⟪F.matrix a x,y⟫_ℂ = -⟪x,F.matrix a y⟫_ℂ :=
  FockUnitary.matrix_skew _ (fun i j => F.lift_skew _ _ (hs i j)) x y

def matrixFlow (hs : ∀ i j x y, ⟪(a i j).val x,y⟫_ℂ = -⟪x,(a j i).val y⟫_ℂ) :
    Flow (E := Multi I F.V) (F.matrix a) :=
  matrixSolve (fun i j => F.lift (a i j)) (fun i j => F.lift_skew _ _ (hs i j))
    (fun x => ⟨F.path a ha x,F.path_zero a ha x,F.path_deriv a ha x⟩)

theorem matrix_path (x : Multi I F.V) :
    (fun t => (F.matrixFlow a ha hs).U t x) =
      (fun t => WithLp.toLp 2 fun i => F.path a ha (fun j => x j) i t) := by
  apply solution_unique (E := Multi I F.V) (A := F.matrix a) (F.matrix_skew a hs)
  · intro t
    rw [(F.matrixFlow a ha hs).commute]
    exact (F.matrixFlow a ha hs).deriv x t
  · intro t
    exact multi_deriv (F.path a ha (fun j => x j))
      (fun i => ∑ j, F.lift (a i j) (F.path a ha (fun j => x j) j t)) t
      (fun i => F.path_deriv a ha _ i t)
  · rw [(F.matrixFlow a ha hs).zero]
    apply PiLp.ext
    intro i
    exact (F.path_zero a ha (fun j => x j) i).symm

theorem matrix_post (P : F.poly) (x : Multi I F.V) (i : I) (t : ℝ) :
    HasDerivAt (fun s => F.lift P ((F.matrixFlow a ha hs).U s x i))
      (F.lift P (F.matrix a ((F.matrixFlow a ha hs).U t x) i)) t := by
  have he (s : ℝ) := congrFun (F.matrix_path a ha hs x) s
  simp only [he]
  exact F.path_post a ha (fun j => x j) i P t

section Single
variable (A : F.poly) (hA : F.Ready A.val)
  (hS : ∀ x y, ⟪A.val x,y⟫_ℂ = -⟪x,A.val y⟫_ℂ)

def trajectory (x : F.V) :=
  F.path (fun _ _ : Unit => A) (fun _ _ => hA) (fun _ => x) ()

theorem trajectory_zero (x : F.V) : F.trajectory A hA x 0 = x :=
  F.path_zero (fun _ _ : Unit => A) (fun _ _ => hA) (fun _ => x) ()

theorem trajectory_deriv (x : F.V) (t : ℝ) :
    HasDerivAt (F.trajectory A hA x) (F.lift A (F.trajectory A hA x t)) t := by
  simpa [trajectory] using F.path_deriv (fun _ _ : Unit => A) (fun _ _ => hA) (fun _ => x) () t

def flow (hS : ∀ x y, ⟪A.val x,y⟫_ℂ = -⟪x,A.val y⟫_ℂ) : Flow (F.lift A) :=
  solve _ (F.lift_skew _ _ hS)
    (fun x => ⟨_,F.trajectory_zero A hA x,F.trajectory_deriv A hA x⟩)

theorem flow_trajectory (x : F.V) :
    (fun t => (F.flow A hA hS).U t x) = F.trajectory A hA x := by
  refine solution_unique (A := F.lift A) (F.lift_skew _ _ hS) ?_ (F.trajectory_deriv A hA x) ?_
  · intro t
    rw [(F.flow A hA hS).commute]
    exact (F.flow A hA hS).deriv x t
  · simp only [(F.flow A hA hS).zero,F.trajectory_zero]

theorem flow_post (P : F.poly) (x : F.V) (t : ℝ) :
    HasDerivAt (fun s => F.lift P ((F.flow A hA hS).U s x))
      (F.lift P (F.lift A ((F.flow A hA hS).U t x))) t := by
  have he (s : ℝ) := congrFun (F.flow_trajectory A hA hS x) s
  simp only [he]
  simpa [trajectory] using F.path_post (fun _ _ : Unit => A)
    (fun _ _ => hA) (fun _ => x) () P t

end Single

end FourierSchur.FockUnitary.Family
end

end

-- Haar Final Param Moment
section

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
    240 ≤ Real.exp (a*L) :=
  le_trans (by exact_mod_cast hL) ((radius_ge hL c).trans (radius_exp hL ha))

theorem group_le [NeZero r] (g : ℕ) : (g:ℝ) ≤ ((g*r:ℕ):ℝ) := by
  exact_mod_cast Nat.le_mul_of_pos_right g (NeZero.pos r)

theorem moment_sum [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hd : d ≤ 2*j) (hu : u ≤ 1)
    (hA : A ≤ Real.exp (a*L) * ((L:ℝ)^3)^j) :
    A * (2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^d * (g:ℝ)^u) + 1) ≤
      Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j := by
  let S := Real.exp (a*L)
  let X := 2*radius L c^2
  have hS : 240 ≤ S := exp_ge hL ha
  have hS₁ : 1 ≤ S := by linarith
  have hS₀ : 0 ≤ S := by linarith
  have hg : (g:ℝ) ≤ S := (group_le (r:=r) g).trans hs
  have hgu : (g:ℝ)^u ≤ S :=
    (pow_le_pow_left₀ (by positivity) hg u).trans
      ((pow_le_pow_right₀ hS₁ hu).trans_eq (pow_one S))
  have hX : 1 ≤ X := by
    unfold X
    have hρ : 1 ≤ radius L c^2 := one_le_pow₀ (one_le_radius hL c)
    linarith
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hY : 1 ≤ X^(2*j) := one_le_pow₀ hX
  have hbase : 1 ≤ S*(X^(2*j)*S) :=
    one_le_mul_of_one_le_of_one_le hS₁ (one_le_mul_of_one_le_of_one_le hY hS₁)
  have htr : 2*((g*r:ℕ):ℝ) * (X^d * (g:ℝ)^u) + 1 ≤ S^3 * (X^2)^j := by
    calc
      _ ≤ 2*S * (X^(2*j) * S) + S*(X^(2*j)*S) := by
        exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
          (mul_le_mul (pow_le_pow_right₀ hX hd) hgu (by positivity) (by positivity))
          (by positivity) (by positivity)) hbase
      _ = 3 * (S*(X^(2*j)*S)) := by ring
      _ ≤ S * (S*(X^(2*j)*S)) :=
        mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hbase)
      _ = _ := by rw [pow_mul]; ring
  have hpow : (L:ℝ)^3 * X^2 ≤ (L:ℝ)^(degree c) := by
    have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
    have hx : X ≤ (L:ℝ)*radius L c^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX₀ hx 2) (by positivity :
      0 ≤ (L:ℝ)^3)).trans
    rw [mul_pow, radius,← pow_mul,← pow_mul,← pow_add,← pow_add,degree]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  calc
    _ ≤ S * ((L:ℝ)^3)^j * (S^3 * (X^2)^j) :=
      mul_le_mul hA htr (add_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg hX₀ d) (by positivity))) zero_le_one) (by positivity)
    _ = S^4 * ((L:ℝ)^3 * X^2)^j := by rw [mul_pow _ _ j]; ring
    _ ≤ S^4 * ((L:ℝ)^(degree c))^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (by positivity) (sq_nonneg X)) hpow j) (pow_nonneg hS₀ 4)
    _ = _ := by
      unfold S
      rw [← Real.exp_nat_mul,← mul_assoc]
      norm_num

/-- The coefficient sum for a right-nested bracket of length j.
The estimate includes length one. -/
theorem bracket_sum [NeZero g] [NeZero r] (hL : 240 ≤ L)
    (ha : (power c:ℝ) ≤ a) (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L))
    (hj : 1 ≤ j) (hjL : j ≤ L+1) :
    ((r:ℝ)*4^j*(j.factorial:ℝ)) *
      (2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^(j+1) * (g:ℝ)^1) + 1) ≤
        Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^j := by
  apply moment_sum (d:=j+1) (j:=j) (u:=1) hL ha hs (by omega) le_rfl
  have hr : (r:ℝ) ≤ Real.exp (a*L) := by
    apply le_trans _ hs
    exact_mod_cast Nat.le_mul_of_pos_left r (NeZero.pos g)
  have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
  have hj' : (j:ℝ) ≤ (L:ℝ) + 1 := by exact_mod_cast hjL
  have hf : (j.factorial:ℝ) ≤ (j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
  have hx : 4*(j:ℝ) ≤ (L:ℝ)^3 := by
    have h₃ : (L:ℝ)^2 ≤ (L:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  rw [mul_assoc]
  apply mul_le_mul hr _ (by positivity) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 4^j)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hx j

/-- The two coefficient budgets for Tr(Y^(2L)), in the order Z, Π(T'). -/
theorem even_sum [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) :
    let W := 2*((g*r:ℕ):ℝ) * ((2*radius L c^2)^(2*L) * (g:ℝ)^0) + 1
    let M := Real.exp ((4*a)*L) * ((L:ℝ)^(degree c))^L
    (2:ℝ)^(2*L) * W ≤ M ∧ 1 * W ≤ M := by
  intro W M
  have hz : (2:ℝ)^(2*L) * W ≤ M := by
    apply moment_sum (j:=L) (u:=0) hL ha hs le_rfl (by decide)
    have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
    have he : 1 ≤ Real.exp (a*L) := by linarith [exp_ge hL ha]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) he)
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact le_trans (by linarith : (2:ℝ)^2 ≤ L) (le_self_pow₀ (by linarith) (by decide))
  have hw : 0 ≤ W := by unfold W; positivity
  exact ⟨hz,(mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hw).trans hz⟩

end FourierSchur.HaarFinalParam

end
end

-- Haar Average
section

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
theorem compact_group (s : ℕ) [NeZero s] : CompactSpace (Group s) := by
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_unitary, isBounded_iff_forall_norm_le.mpr ⟨1, fun u hu => ?_⟩⟩
  exact (CStarRing.norm_of_mem_unitary hu).le

attribute [local instance] compact_group

local instance groupMeasurable (s : ℕ) : MeasurableSpace (Group s) := borel _
local instance groupBorel (s : ℕ) : BorelSpace (Group s) := ⟨rfl⟩

def whole (s : ℕ) [NeZero s] : PositiveCompacts (Group s) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def measure (s : ℕ) [NeZero s] : Measure (Group s) := Measure.haarMeasure (whole s)

theorem probability (s : ℕ) [NeZero s] : IsProbabilityMeasure (measure s) :=
  ⟨Measure.haarMeasure_self (K₀ := whole s)⟩

attribute [local instance] probability

theorem left_invariant (s : ℕ) [NeZero s] : Measure.IsMulLeftInvariant (measure s) := by
  unfold measure
  infer_instance

attribute [local instance] left_invariant

theorem power_mul (A B : Mat s) (i k : Word b s) :
    power (A * B) i k = ∑ a, power A i a * power B a k := by
  simp only [power, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

theorem power_one (i k : Word b s) :
    power (1 : Mat s) i k = if i = k then 1 else 0 := by
  simp only [power, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split <;> simp_all

section Actions
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def left (A : Mat s) (P : Kernel b s E) : Kernel b s E :=
  fun i k => ∑ a, power A i a • P a k

def right (A : Mat s) (P : Kernel b s E) : Kernel b s E :=
  fun i k => ∑ a, power A a k • P i a

def rotate (U : Group s) (P : Kernel b s E) : Kernel b s E :=
  left U.val (right (star U.val) P)

theorem left_mul (A B : Mat s) (P : Kernel b s E) :
    left A (left B P) = left (A * B) P := by
  funext i k
  simp only [left, power_mul, smul_sum, sum_smul, mul_smul]
  exact sum_comm

theorem right_mul (A B : Mat s) (P : Kernel b s E) :
    right A (right B P) = right (B * A) P := by
  funext i k
  simp only [right, power_mul, smul_sum, sum_smul, mul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem commute (A B : Mat s) (P : Kernel b s E) :
    right A (left B P) = left B (right A P) := by
  funext i k
  simp only [right, left, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem right_one (P : Kernel b s E) : right (1 : Mat s) P = P := by
  funext i k
  simp [right, power_one, ite_smul]

/-- The translated integrand used to move U through the average. -/
theorem rotate_translate (U V : Group s) (P : Kernel b s E) :
    left U.val (rotate V P) = right U.val (rotate (U * V) P) := by
  unfold rotate
  rw [commute, right_mul, Submonoid.coe_mul, star_mul, mul_assoc, U.property.1,
    mul_one, left_mul]

end Actions

variable [NeZero s] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def average (P : Kernel b s E) : Kernel b s E :=
  fun i k => ∫ U : Group s, rotate U P i k ∂measure s

omit [NeZero s] in
theorem continuous_power (i k : Word b s) : Continuous (fun A => power A i k) := by
  unfold power
  apply continuous_finsetProd
  exact fun j _ => continuous_iff_continuousAt.mpr fun X =>
    (UnitaryDensity.entry_analytic (i j) (k j) X).continuousAt

omit [NeZero s] in
theorem continuous_rotate (P : Kernel b s E) (i k : Word b s) :
    Continuous (fun U : Group s => rotate U P i k) := by
  unfold rotate left right
  refine continuous_finsetSum _ fun x _ => Continuous.smul
    ((continuous_power i x).comp continuous_subtype_val) ?_
  exact continuous_finsetSum _ fun y _ =>
    ((continuous_power y k).comp continuous_subtype_val.star).smul continuous_const

theorem sum_integral {α : Type*} [Fintype α] (c : α → ℂ) (f : α → Group s → E)
    (hf : ∀ a, Continuous (f a)) :
    (∑ a, c a • ∫ U, f a U ∂measure s) =
      ∫ U, ∑ a, c a • f a U ∂measure s := by
  rw [integral_finsetSum]
  · simp_rw [integral_smul]
  · intro a _
    exact (continuous_const.smul (hf a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem average_intertwines (P : Kernel b s E) (U : Group s) :
    Intertwines (average P) U.val := by
  intro i k
  unfold average
  rw [sum_integral _ _ (fun a => continuous_rotate P a k),
    sum_integral _ _ (fun a => continuous_rotate P i a)]
  change (∫ V, left U.val (rotate V P) i k ∂measure s) =
    ∫ V, right U.val (rotate V P) i k ∂measure s
  simp_rw [rotate_translate]
  exact integral_mul_left_eq_self (μ := measure s) (fun V => right U.val (rotate V P) i k) U

theorem average_expansion (P : Kernel b s E) {e : Word b s} (he : Function.Injective e)
    (i k : Word b s) :
    average P i k = Moments.permutationExpansion (fun σ => average P (e ∘ σ) e) i k :=
  stable_commutant (average_intertwines P) he i k

theorem average_coefficients (P : Kernel b s E) (hbs : b ≤ s)
    {a : ℕ} (e : Fin b × Fin a ↪ Fin s) :
    ∃ c : Perm b → E,
      (∀ i k, average P i k = Moments.permutationExpansion c i k) ∧
      (∀ π, (∑ z : Fin b → Fin a, average P (fun j => e (j,z j))
        ((fun j => e (j,z j)) ∘ (π : Perm b).symm)) = (a^b) • c π) :=
  invariant_coefficients (average_intertwines P) hbs e

end FourierSchur.Haar

end
end

-- Haar Walk
section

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
    (n ≤ 1 → ∀ i ∈ L, z (p i) = z (p x) ∨ z (p i) = z (p y)) := by
  induction h with
  | empty => simp
  | data => simp
  | auxiliary i hi =>
    have hs : z (p i) = z i := ht _ hi
    simp [he,hs]
  | @product i j k a b P Q _ _ ih ig =>
    constructor
    · intro hn
      exact (ih.1 (by omega)).trans (ig.1 (by omega))
    · intro hn u hu
      rcases List.mem_append.mp hu with hP|hQ
      · rcases ih.2 (by omega) u hP with ht|ht
        · exact Or.inl ht
        · by_cases ha : a = 0
          · exact Or.inl (ht.trans (ih.1 ha).symm)
          · exact Or.inr (ht.trans (ig.1 (by omega)))
      · rcases ig.2 (by omega) u hQ with ht|ht
        · by_cases hb : b = 0
          · exact Or.inr (ht.trans (ig.1 hb))
          · exact Or.inl (ht.trans (ih.1 (by omega)).symm)
        · exact Or.inr ht
  | @pinch i j a P _ ha h ij =>
    have hp : z (p j) = z (τ.symm j) := by simpa only [Equiv.apply_symm_apply] using he (τ.symm j)
    exact ⟨fun _ => (ht _ h).trans hp.symm,fun _ => ij.2 ha⟩

theorem Walk.cover [DecidableEq X] (h : Walk τ p T x y n L) (z : V → X)
    (ht : agrees T z) (he : ∀ i, z (p (τ i)) = z i) :
    ∃ S : Finset X, S.card ≤ n ∧ z (p y) ∈ insert (z (p x)) S ∧
      ∀ i ∈ L, z (p i) ∈ insert (z (p x)) S := by
  induction h with
  | empty => exact ⟨∅,by simp⟩
  | data i => exact ⟨{z (p (τ i))},by simp⟩
  | auxiliary i hi =>
    have hs : z (p i) = z i := ht _ hi
    exact ⟨∅,by simp [he,hs]⟩
  | @product i j k a b P Q _ _ ih ig =>
    obtain ⟨S,hs,hj,hP⟩ := ih
    obtain ⟨U,hu,hk,hQ⟩ := ig
    have left : insert (z (p i)) S ⊆ insert (z (p i)) (S ∪ U) :=
      insert_subset_insert _ subset_union_left
    have right : insert (z (p j)) U ⊆ insert (z (p i)) (S ∪ U) :=
      insert_subset (left hj) (fun _ hu => mem_insert_of_mem (mem_union_right _ hu))
    refine ⟨S ∪ U,(card_union_le _ _).trans (Nat.add_le_add hs hu),right hk,?_⟩
    intro u h
    exact (List.mem_append.mp h).elim (fun hv => left (hP u hv)) (fun hv => right (hQ u hv))
  | @pinch i j a P h ha hij _ =>
    have hp : z (p j) = z (τ.symm j) := by simpa only [Equiv.apply_symm_apply] using he (τ.symm j)
    have hs : z (p i) = z (p j) := (ht _ hij).trans hp.symm
    refine ⟨∅, by simp, by simp [hs], fun k hk => ?_⟩
    have hv := (h.connected z ht he).2 ha k hk
    simp [hs] at hv ⊢
    exact hv

variable [Fintype V]

omit [Fintype V] in
theorem Walk.count [Fintype X] (h : Walk τ p T x y n L) (hall : ∀ i, i ∈ L) (z : V → X)
    (hz : Function.Surjective z) (ht : agrees T z) (he : ∀ i, z (p (τ i)) = z i) :
    Fintype.card X ≤ n + 1 := by
  classical
  obtain ⟨S,hs,_,hL⟩ := h.cover z ht he
  have hu : univ ⊆ insert (z (p x)) S := by
    intro u _
    obtain ⟨i,rfl⟩ := (hz.comp p.surjective) u
    exact hL i (hall i)
  rw [← card_univ]
  exact (card_le_card hu).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hs))

def Equivalent (T : List (V × V)) (q v : Equiv.Perm V) : Prop :=
  ∀ (X : Type) (z : V → X), agrees T z → ∀ i, z (q i) = z (v i)

/-- Splice at repeated vertices until every forced equality is within
one cycle. This implements the Euler-tour step without orienting a graph. -/
theorem join_all (T : List (V × V)) (v : Equiv.Perm V) :
    ∃ q : Equiv.Perm V, Equivalent T q v ∧ agrees T (orbit q) := by
  classical
  let A := univ.filter (fun q => Equivalent T q v)
  have hv : v ∈ A := mem_filter.mpr ⟨mem_univ _,fun _ _ _ _ => rfl⟩
  obtain ⟨q,hq,hmax⟩ := exists_max_image A distance ⟨v,hv⟩
  have hg : Equivalent T q v := (mem_filter.mp hq).2
  refine ⟨q,hg,?_⟩
  rintro ⟨i,j⟩ hij
  change orbit q i = orbit q j
  apply Quotient.sound
  change q.SameCycle i j
  by_contra h
  let a := q.symm i
  let b := q.symm j
  have hne : ¬q.SameCycle a b := fun hn => h hn.of_symm_apply_left.of_symm_apply_right
  have hm : q * Equiv.swap a b ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro X z hz u
    rw [Equiv.Perm.mul_apply, ← hg X z hz u]
    have he : z i = z j := hz _ hij
    by_cases ha : u = a
    · rw [ha,Equiv.swap_apply_left]
      simpa [a,b] using he.symm
    by_cases hb : u = b
    · rw [hb,Equiv.swap_apply_right]
      simpa [a,b] using he
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  exact (join_strict q hne).not_ge (hmax _ hm)

theorem Walk.min_loops (h : Walk τ p T x y n L) (hall : ∀ i, i ∈ L) :
    ∃ q : Equiv.Perm V, Equivalent T q (p * τ) ∧ Nat.card (OrbitOf q) ≤ n + 1 := by
  obtain ⟨q,hq,ht⟩ := join_all T (p*τ)
  refine ⟨q,hq,?_⟩
  let _ := Fintype.ofFinite (OrbitOf q)
  rw [Nat.card_eq_fintype_card]
  apply h.count hall (orbit q) (orbit_covered q) ht
  intro i
  exact (hq _ _ ht i).symm.trans (orbit_step q i)

end FourierSchur.HaarLoops

end
end

-- Haar Pairing
section

/-! # The endpoint permutation and its cost for one Wick pattern -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarWick
open FourierSchur.HaarOrder
variable {V : Type*} [DecidableEq V]

def perm : Pairs V → Equiv.Perm V
  | [] => 1
  | (x,y)::P => perm P * Equiv.swap x y

theorem untouched (P : Pairs V) {x : V} (h : x ∉ vertices P) : perm P x = x := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    simp only [vertices,List.mem_cons,not_or] at h
    rw [perm,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne h.1 h.2.1,ih h.2.2]

theorem moved (P : Pairs V) (hn : (vertices P).Nodup) {x : V} (hx : x ∈ vertices P) :
    perm P x ≠ x ∧ perm P (perm P x) = x := by
  induction P with
  | nil => simp [vertices] at hx
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    simp only [vertices,List.nodup_cons,List.mem_cons,not_or] at hn
    simp only [vertices,List.mem_cons] at hx
    have hi : perm ((i,j)::P) i = j := by
      rw [perm,Equiv.Perm.mul_apply,Equiv.swap_apply_left,untouched _ hn.2.1]
    have hj : perm ((i,j)::P) j = i := by
      rw [perm,Equiv.Perm.mul_apply,Equiv.swap_apply_right,untouched _ hn.1.2]
    rcases hx with rfl|rfl|hx
    · rw [hi,hj]
      exact ⟨Ne.symm hn.1.1,rfl⟩
    · rw [hj,hi]
      exact ⟨hn.1.1,rfl⟩
    · have hxi : x ≠ i := fun he => hn.1.2 (he ▸ hx)
      have hxj : x ≠ j := fun he => hn.2.1 (he ▸ hx)
      have hpi : perm P x ≠ i := fun he =>
        hxi ((perm P).injective (he.trans (untouched _ hn.1.2).symm))
      have hpj : perm P x ≠ j := fun he =>
        hxj ((perm P).injective (he.trans (untouched _ hn.2.1).symm))
      rw [perm,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hxi hxj,
        Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hpi hpj]
      exact ih hn.2.2 hx

theorem pairing_match (C : V → V → Prop) (hs : ∀ x y, C x y → C y x)
    (P : Pairs V) (hn : (vertices P).Nodup) :
    (∀ p ∈ P, C p.1 p.2) ↔ ∀ x ∈ vertices P, C x (perm P x) := by
  induction P with
  | nil => simp [vertices]
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    simp only [vertices,List.nodup_cons,List.mem_cons,not_or] at hn
    have hi : perm ((i,j)::P) i = j := by
      rw [perm,Equiv.Perm.mul_apply,Equiv.swap_apply_left,untouched _ hn.2.1]
    have hj : perm ((i,j)::P) j = i := by
      rw [perm,Equiv.Perm.mul_apply,Equiv.swap_apply_right,untouched _ hn.1.2]
    have hf (x : V) (hx : x ∈ vertices P) : perm ((i,j)::P) x = perm P x := by
      rw [perm,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
        (fun he : x = i => hn.1.2 (he ▸ hx)) (fun he : x = j => hn.2.1 (he ▸ hx))]
    simp only [vertices,List.forall_mem_cons,hi,hj]
    rw [ih hn.2.2]
    constructor
    · exact fun h => ⟨h.1,hs i j h.1,fun x hx => by rw [hf x hx]; exact h.2 x hx⟩
    · exact fun h => ⟨h.1,fun x hx => by rw [← hf x hx]; exact h.2.2 x hx⟩

omit [DecidableEq V] in
theorem indicator_weight (C : V → V → Prop) [DecidableRel C] (f : V → V → ℂ)
    (P : Pairs V) :
    weight (fun x y => if C x y then f x y else 0) P =
      if ∀ p ∈ P, C p.1 p.2 then weight f P else 0 := by
  induction P with
  | nil => simp [weight]
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    rw [weight,ih,weight]
    have he : (∀ p ∈ (x,y)::P, C p.1 p.2) ↔ C x y ∧ ∀ p ∈ P, C p.1 p.2 := by
      rw [List.forall_mem_cons]
    by_cases hx : C x y
    · rw [if_pos hx]
      by_cases hh : ∀ p ∈ P, C p.1 p.2
      · rw [if_pos hh, if_pos (he.mpr ⟨hx,hh⟩)]
      · rw [if_neg hh, if_neg (fun h => hh (he.mp h).2), mul_zero]
    · rw [if_neg hx, zero_mul, if_neg (fun h => hx (he.mp h).1)]

theorem endpoint_weight (C : V → V → Prop) [DecidableRel C]
    (hs : ∀ x y, C x y → C y x) (f : V → V → ℂ)
    {P : Pairs V} {L : List V} (h : (vertices P).Perm L) (hn : L.Nodup) :
    weight (fun x y => if C x y then f x y else 0) P =
      if ∀ x ∈ L, C x (perm P x) then weight f P else 0 := by
  have hh := pairing_match C hs P (h.nodup_iff.mpr hn)
  have h' : (∀ p ∈ P, C p.1 p.2) ↔ ∀ x ∈ L, C x (perm P x) := by
    rw [hh]
    simp_rw [h.mem_iff]
  rw [indicator_weight]
  simp only [h']

theorem perm_length [Fintype V] (P : Pairs V) : distance (perm P) ≤ P.length := by
  induction P with
  | nil => simp [perm,distance_one]
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    have h := distance_step (perm P * Equiv.swap x y) x y
    rw [mul_assoc,Equiv.swap_mul_self,mul_one] at h
    exact h.trans (Nat.succ_le_succ ih)

omit [DecidableEq V] in
theorem weight_bound {r : ℝ} (hr : 0 ≤ r) {f : V → V → ℂ}
    (hf : ∀ x y, ‖f x y‖ * r ≤ 1) (P : Pairs V) :
    ‖weight f P‖ * r^P.length ≤ 1 := by
  induction P with
  | nil => simp [weight]
  | cons p P ih =>
    obtain ⟨x,y⟩ := p
    rw [List.length_cons,weight,norm_mul,pow_succ',mul_mul_mul_comm]
    exact mul_le_one₀ (hf x y) (by positivity) ih

theorem distance_bound [Fintype V] {r : ℝ} (hr : 1 ≤ r) {f : V → V → ℂ}
    (hf : ∀ x y, ‖f x y‖ * r ≤ 1) (P : Pairs V) :
    ‖weight f P‖ * r^(distance (perm P)) ≤ 1 := by
  apply le_trans _ (weight_bound (zero_le_one.trans hr) hf P)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (perm_length P)) (norm_nonneg _)

end FourierSchur.HaarWick

end
end

-- Haar Cycles
section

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
    charge (Function.update d j (d j * d i)) l = d i * charge d l := by
  have hp := List.perm_cons_erase hj
  have he : (l.erase j).map (Function.update d j (d j * d i)) = (l.erase j).map d := by
    apply List.map_congr_left
    intro x hx
    exact Function.update_of_ne ((h.mem_erase_iff.mp hx).1) _ _
  unfold charge
  rw [(hp.map _).prod_eq, (hp.map d).prod_eq, List.map_cons, List.map_cons, he,
    List.prod_cons, List.prod_cons, Function.update_self]
  ring

theorem splice_predecessor {p : Equiv.Perm V} {l : List V} {i j : V}
    (hl : Valid p (i :: l)) (hp : p j = i) (hj : j ≠ i) :
    j ∈ l ∧ Valid (splice p i j) l := by
  have hmem : j ∈ l := by
    by_contra h
    exact hj ((hl.2 j (by simp [h, hj])).symm.trans hp)
  refine ⟨hmem, (List.nodup_cons.mp hl.1).2, ?_⟩
  intro x hx
  by_cases hxi : x = i
  · subst x
    simp [splice, hp]
  · have hxj : x ≠ j := by rintro rfl; exact hx hmem
    simp [splice, Equiv.swap_apply_of_ne_of_ne hxi hxj, hl.2 x (by simp [hxi,hx])]

omit [DecidableEq V] in
theorem perm_insert (P Q : List V) (i j : V) :
    (i :: (P ++ j :: Q)).Perm (P ++ j :: i :: Q) := by
  simpa using (List.perm_middle (a := i) (l₁ := P ++ [j]) (l₂ := Q)).symm

variable [Fintype V] [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem real_nsmul (n : ℕ) (x : Op H) : ‖n • x‖ = (n:ℝ) * ‖x‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]

/-- The weight increases by at most r whenever one transposition is
introduced. Thus each nontrivial cycle of m letters can pay for m−1 swaps. -/
theorem cycle_order (X : Family V I (Op H)) (d : V → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, Segment r (d i) (X i)) (w : Equiv.Perm V → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hw1 : w 1 = 1)
    (hscale : ∀ p i j, w p ≤ r * w (splice p i j))
    (p : Equiv.Perm V) (l : List V) (hl : Valid p l) :
    ∃ t : List V, l.Perm t ∧
      w p * ‖tour (blocks X) p t‖ ≤
      ‖(Fintype.card (V → I)) • (1 : Op H)‖ * (r / Fintype.card I)^l.length * charge d l := by
  have ha : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  induction l generalizing X d p with
  | nil =>
    have hp : p = 1 := Equiv.ext fun x => hl.2 x (by simp)
    exact ⟨[], .refl _, by simp [hp, hw1, tour, product, charge]⟩
  | cons i l ih =>
    have hnl := List.nodup_cons.mp hl.1
    by_cases hpi : p i = i
    · have htail : Valid p l := by
        refine ⟨hnl.2, ?_⟩
        intro x hx
        by_cases he : x = i
        · exact he.symm ▸ hpi
        exact hl.2 x (by simp [he,hx])
      obtain ⟨t,ht,hb⟩ := ih X d hx p htail
      refine ⟨i::t, ht.cons i, ?_⟩
      have hit : i ∉ t := fun h => hnl.1 (ht.mem_iff.mpr h)
      apply le_of_mul_le_mul_left _ ha
      rw [mul_left_comm, ← real_nsmul, singleton_factor X p i t hit hpi]
      apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (hw p)).trans
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hx i).close (norm_nonneg _)) (hw p)).trans
      rw [mul_left_comm (w p)]
      apply (mul_le_mul_of_nonneg_left hb (mul_nonneg (hx i).nonneg hr)).trans
      unfold charge
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
      exact le_of_eq (by field_simp)
    · let j := p.symm i
      have hp : p j = i := p.apply_symm_apply i
      have hji : j ≠ i := fun he => hpi (he ▸ hp)
      obtain ⟨hj, hsp⟩ := splice_predecessor hl hp hji
      let d' := Function.update d j (d j*d i)
      have hm (x : V) : Segment r (d' x) (merged X i j x) := by
        by_cases he : x = j
        · subst x
          simpa [d', merged] using (hx j).mul hr (hx i)
        · simpa [d', merged, Function.update_of_ne he] using hx x
      obtain ⟨t,ht,hb⟩ := ih _ _ hm _ hsp
      obtain ⟨P,Q,rfl⟩ := List.append_of_mem (ht.mem_iff.mp hj)
      have hperm := (ht.cons i).trans (perm_insert P Q i j)
      refine ⟨_, hperm, ?_⟩
      apply le_of_mul_le_mul_left _ ha
      rw [mul_left_comm, ← real_nsmul, merge_adjacent X p i j hp P Q (hperm.nodup hl.1)]
      apply (mul_le_mul_of_nonneg_right (hscale p i j) (norm_nonneg _)).trans
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left hb hr).trans
      change r * (_ * charge (Function.update d j (d j*d i)) l) ≤ _
      rw [charge_merge d hnl.2 i j hj]
      unfold charge
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
      exact le_of_eq (by field_simp)

/-- The estimate for an arbitrary ordering, retaining all free assignments. -/
theorem all_orders {A : Blocks V I (Op H)} {same : V → V → Prop} [DecidableRel same]
    (h : Exchange A same) {r D : ℝ} (hr : 0 ≤ r) (hD : (Fintype.card I:ℝ) ≤ D)
    (ha : ∀ i j, Segment r D (Matrix.of (A i j))) (w : Equiv.Perm V → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hw1 : w 1 = 1)
    (hscale : ∀ p i j, w p ≤ r * w (splice p i j))
    (p : Equiv.Perm V) (l : List V) (hl : Valid p l) :
    w p * ‖tour A p l‖ ≤ ‖(Fintype.card (V → I)) • (1 : Op H)‖ *
      (r / Fintype.card I * D * (1 + 2 * (l.length:ℝ)^2))^l.length := by
  have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hD' : 0 ≤ D := hi.le.trans hD
  apply reorder h l.length w (norm_nonneg _) (by positivity) hw _ _ p l hl le_rfl
  · intro q i j
    have hr' : r ≤ r / Fintype.card I * D := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hi]
      exact mul_le_mul_of_nonneg_left hD hr
    exact (hscale q i j).trans (mul_le_mul_of_nonneg_right hr' (hw _))
  · intro q L hL _
    obtain ⟨t,ht,hc⟩ := cycle_order (fun i => Matrix.of (A i (q i))) (fun _ => D)
      hr (fun i => ha i (q i)) w hw hw1 hscale q L hL
    refine ⟨t, ht, ?_⟩
    unfold tour at *
    simp only [blocks_eq] at hc
    simpa [charge, List.prod_replicate, mul_pow, mul_assoc] using hc

end FourierSchur.HaarOrder

end
end

-- Fock Fields
section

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

theorem normFactor_real (r : ℕ) : star (normFactor r) = normFactor r := by
  simp [normFactor]

theorem normFactor_sq (r : ℕ) : normFactor r * normFactor r = (2 * (r : ℂ))⁻¹ := by
  unfold normFactor
  rw [← mul_inv, coeff_square (by positivity)]
  simp

theorem normFactor_two (r : ℕ) : normFactor r * normFactor r * 2 = (r : ℂ)⁻¹ := by
  rw [normFactor_sq, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
    one_mul]

def position (m : M) : Op (Joint X M) := normFactor 1 • (create m + star (create m))

def momentum (m : M) : Op (Joint X M) :=
  normFactor 1 • (Complex.I • (create m - star (create m)))

theorem position_self (m : M) : star (position (X := X) m) = position m := by
  rw [position, star_smul, normFactor_real, star_add, star_star, add_comm]

theorem momentum_self (m : M) : star (momentum (X := X) m) = momentum m := by
  rw [momentum, star_smul, normFactor_real, star_smul, star_sub, star_star,
    show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

theorem recover (m : M) :
    normFactor 1 • (position (X := X) m - Complex.I • momentum m) = create m := by
  rw [position, momentum, smul_comm Complex.I (normFactor 1), smul_smul Complex.I,
    Complex.I_mul_I, neg_one_smul, ← smul_sub, smul_smul,
    show ∀ x y : Op (Joint X M), x+y - -(x-y) = (2 : ℂ) • x from
      fun x y => by rw [two_smul]; abel,
    smul_smul, normFactor_two, Nat.cast_one, inv_one, one_smul]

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
      circular r e := by
  rw [positionEntry, momentumEntry, smul_comm Complex.I (normFactor r), ← smul_sub,
    smul_comm (normFactor 1) (normFactor r), circular]
  have he (a b c d : Op (States X M)) :
      (a + Complex.I • b) - Complex.I • (c + Complex.I • d) =
      (a-Complex.I • c) + Complex.I • (b-Complex.I • d) := by
    rw [smul_add, smul_sub]; abel
  rw [he, smul_add, smul_comm (normFactor 1) Complex.I, recover, recover]

theorem commutes_circular (r : ℕ) (A : Op (States X M)) (e : M)
    (h : ∀ b : Bool, Commute A (create (e,b))) : Commute A (circular r e) :=
  ((h false).add_right ((h true).smul_right Complex.I)).smul_right _

theorem circular_commute (r : ℕ) (e f : M) :
    Commute (circular (X := X) r e) (circular r f) := by
  apply commutes_circular
  intro b
  exact (commutes_circular r _ e (fun d => create_commute (f,b) (e,d))).symm

theorem adjoint_commute (r : ℕ) {e f : M} (h : e ≠ f) :
    Commute (star (circular (X := X) r e)) (circular r f) := by
  apply commutes_circular
  intro b
  rw [circular, star_smul, star_add, star_smul]
  have h₀ := annihilate_commute (X := X) (i := (e,false)) (j := (f,b)) (by simp [h])
  have h₁ := annihilate_commute (X := X) (i := (e,true)) (j := (f,b)) (by simp [h])
  exact (h₀.add_left (h₁.smul_left _)).smul_left _

variable [Fintype M] (p : X → Prop) [DecidablePred p]

theorem vacuum_zero (r : ℕ) (e : M) :
    star (circular r e) * vacuum (M × Bool) p = 0 := by
  simp only [circular, star_smul, star_add, smul_mul_assoc, add_mul,
    annihilate_vacuum, smul_zero, add_zero]

theorem vacuum_pair (r : ℕ) (e f : M) :
    star (circular r e) * circular r f * vacuum (M × Bool) p =
      if e = f then (r : ℂ)⁻¹ • vacuum (M × Bool) p else 0 := by
  by_cases hef : e = f
  · subst f
    rw [if_pos rfl]
    simp only [circular, star_smul, star_add, normFactor_real,
      show star Complex.I = -Complex.I from Complex.conj_I, smul_mul_assoc,
      mul_smul_comm, add_mul, mul_add, one_particle, Prod.mk.injEq]
    simp only [true_and, Bool.false_eq_true, Bool.true_eq_false, if_false,
      if_true, smul_zero, add_zero, zero_add, smul_smul]
    rw [mul_left_comm Complex.I (normFactor r), mul_neg, Complex.I_mul_I, neg_neg, mul_one,
      ← smul_add, ← two_smul ℂ, smul_smul, smul_smul, normFactor_two]
  · rw [if_neg hef, (adjoint_commute r hef).eq, mul_assoc, vacuum_zero, mul_zero]

end FourierSchur.FockFields

end
end

-- Haar Dynamics Lift
section

/-! # Equation (H.3). Polynomial matrices on the finite and extended domains -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.HaarDynamics
open FockUnitary Finset UniformSpace

variable {I D : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  (F : Family D)

theorem bounded (A : F.poly) {C : ℝ} (h : ∀ x, ‖A.val x‖ ≤ C * ‖x‖)
    (x : F.V) : ‖F.lift A x‖ ≤ C * ‖x‖ := by
  have he := Family.on_graph (F.graph_coords x)
    (P := fun w => ‖w A‖ ≤ C * ‖w 1‖) (isClosed_le (by fun_prop) (by fun_prop))
    (fun y => by rw [Family.jet_one,Family.jet_apply,Completion.norm_coe,Completion.norm_coe]; exact h y)
  dsimp only at he
  rw [← F.lift_coe,F.coords_one] at he
  exact he

def down : Matrix I I F.poly →ₐ[ℂ] Mat I D := F.poly.val.mapMatrix
def up : Matrix I I F.poly →ₐ[ℂ] Mat I F.V := F.lift.mapMatrix
def run : Matrix I I F.poly →ₐ[ℂ] Module.End ℂ (Multi I F.V) := act.comp (up F)

theorem down_apply (M : Matrix I I F.poly) (i j : I) :
    down F M i j = (M i j).val := rfl

theorem up_apply (M : Matrix I I F.poly) (i j : I) :
    up F M i j = F.lift (M i j) := rfl

theorem down_injective : Function.Injective (down (I:=I) F) := by
  intro M N h
  exact Matrix.ext fun i j => Subtype.ext (congrArg (fun X : Mat I D => X i j) h)

theorem run_apply (M : Matrix I I F.poly) (x : Multi I F.V) (i : I) :
    run F M x i = ∑ j, F.lift (M i j) (x j) := rfl

theorem down_scalar (A : F.poly) :
    down F (Matrix.scalar I A) = Matrix.scalar I A.val := by
  ext i j
  rw [down_apply]
  by_cases h : i = j <;> simp [Matrix.scalar_apply,h]

theorem run_scalar (A : F.poly) :
    run F (Matrix.scalar I A) = diag I (F.lift A) := by
  ext x i
  rw [run_apply,diag_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj
    simp [Matrix.scalar_apply,hj.symm]

theorem continuous_run (M : Matrix I I F.poly)
    (h : ∀ i j, ∃ C : ℝ, ∀ x, ‖down F M i j x‖ ≤ C * ‖x‖) :
    Continuous (run F M) := by
  refine continuous_act (up F M) fun i j => ?_
  obtain ⟨C,hc⟩ := h i j
  exact ((F.lift (M i j)).mkContinuous C (bounded F _ hc)).continuous

end FourierSchur.HaarDynamics

end
end

-- Haar Final Param Cost
section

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
    x+y ≤ S^(max p q + 1) := by
  have hs' : 1 ≤ S := by linarith
  have hs₀ : 0 ≤ S := by linarith
  calc
    _ ≤ S^(max p q) + S^(max p q) :=
      add_le_add (hx.trans (pow_le_pow_right₀ hs' (le_max_left _ _)))
        (hy.trans (pow_le_pow_right₀ hs' (le_max_right _ _)))
    _ = 2 * S^(max p q) := by ring
    _ ≤ S * S^(max p q) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := (pow_succ' _ _).symm

theorem mul_exp {p q : ℕ} (hs : 0 ≤ S) (hy₀ : 0 ≤ y)
    (hx : x ≤ S^p) (hy : y ≤ S^q) : x*y ≤ S^(p+q) := by
  rw [pow_add]
  exact mul_le_mul hx hy hy₀ (by positivity)

theorem bound_one (hx : x ≤ S) : x ≤ S^1 := by rwa [pow_one]

theorem degree_exp (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hd : d ≤ 2*L+2) :
    (d:ℝ) ≤ Real.exp (a*L)^2 := by
  have h₀ := exp_ge hL ha
  have h₁ := (radius_ge hL c).trans (radius_exp hL ha)
  have h₂ : (d:ℝ) ≤ 2*L+2 := by exact_mod_cast hd
  nlinarith

theorem loss_exp [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c) (hd : d ≤ 2*L+2) :
    loss g r h d (radius L c) (duration L c) ≤ Real.exp (a*L)^19 := by
  let S := Real.exp (a*L)
  have hS : 240 ≤ S := exp_ge hL ha
  have hS₀ : 0 ≤ S := by linarith
  have hS₂ : 2 ≤ S := by linarith
  have h₁ := bound_one (by linarith : 1 ≤ S)
  have h₂ := bound_one hS₂
  have h₃ := bound_one (by linarith : 3 ≤ S)
  have hs₁ := bound_one hs
  have hg := bound_one ((group_le (r:=r) g).trans hs)
  have hρ : 0 ≤ radius L c := zero_le_one.trans (one_le_radius hL c)
  have hr : radius L c ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hρ (radius_exp hL ha) _
  have ht : duration L c ≤ S^0 := by rw [pow_zero]; exact (duration_range hL c).2
  have ht₀ := (duration_range hL c).1.le
  have hn : ((2*d:ℕ):ℝ) ≤ S^3 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_exp hS₀ (by positivity) h₂ (degree_exp hL ha hd)
  have hp : (h:ℝ) ≤ S^1 := by
    rw [pow_one]
    apply le_trans _ (radius_exp hL ha)
    have he : c ≤ power c := by unfold power; omega
    unfold radius
    exact_mod_cast hh.trans (Nat.pow_le_pow_right (by omega : 1 ≤ L) he)
  have hleft : (1 + 2*((g*r:ℕ):ℝ))^4 ≤ S^12 := by
    have hv : 1 + 2*((g*r:ℕ):ℝ) ≤ S^3 :=
      add_exp hS₂ h₁ (mul_exp hS₀ (by positivity) h₂ hs₁)
    exact (pow_le_pow_left₀ (by positivity) hv 4).trans_eq (pow_mul S 3 4).symm
  have hv : 1 + 2*radius L c^2*g + 2*((2*d:ℕ):ℝ) ≤ S^6 :=
    add_exp hS₂ (add_exp hS₂ h₁ (mul_exp hS₀ (by positivity)
      (mul_exp hS₀ (by positivity) h₂ hr) hg)) (mul_exp hS₀ (by positivity) h₂ hn)
  have hw : h * (((2*d:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))*duration L c) ≤ S^6 :=
    mul_exp hS₀ (by positivity) hp (mul_exp hS₀ ht₀ (mul_exp hS₀ (by positivity)
      hn (mul_exp hS₀ (by positivity) h₃ hs₁)) ht)
  exact mul_exp hS₀ (by positivity) hleft (add_exp hS₂ hv hw)

theorem factor_exp [NeZero r] (hS : 240 ≤ S) (hs : ((g*r:ℕ):ℝ) ≤ S) :
    1 + g*(4*(2*((g*r:ℕ):ℝ)*(3*((g*r:ℕ):ℝ))) + 2 + 8*g) ≤ S^9 := by
  have hS₀ : 0 ≤ S := by linarith
  have hS₂ : 2 ≤ S := by linarith
  have h₁ := bound_one (by linarith : 1 ≤ S)
  have h₂ := bound_one hS₂
  have h₃ := bound_one (by linarith : 3 ≤ S)
  have h₄ := bound_one (by linarith : 4 ≤ S)
  have h₈ := bound_one (by linarith : 8 ≤ S)
  have hg := bound_one ((group_le (r:=r) g).trans hs)
  have hs₁ := bound_one hs
  have hm : 2*((g*r:ℕ):ℝ)*(3*((g*r:ℕ):ℝ)) ≤ S^4 :=
    mul_exp hS₀ (by positivity) (mul_exp hS₀ (by positivity) h₂ hs₁)
      (mul_exp hS₀ (by positivity) h₃ hs₁)
  exact add_exp hS₂ h₁ (mul_exp hS₀ (by positivity) hg
    (add_exp hS₂ (add_exp hS₂ (mul_exp hS₀ (by positivity) h₄ hm) h₂)
      (mul_exp hS₀ (by positivity) h₈ hg)))

theorem numerator_exp [NeZero r] (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) :
    Real.sqrt (2*((g*r:ℕ):ℝ)) * (radius L c * g) ≤ Real.exp (a*L)^3 := by
  let S := Real.exp (a*L)
  have hS : 240 ≤ S := exp_ge hL ha
  have hS₀ : 0 ≤ S := by linarith
  have hx : Real.sqrt (2*((g*r:ℕ):ℝ)) ≤ S := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hS₀,by nlinarith [show ((g*r:ℕ):ℝ) ≤ S from hs]⟩
  have hg := bound_one ((group_le (r:=r) g).trans hs)
  have hρ := zero_le_one.trans (one_le_radius hL c)
  exact mul_exp hS₀ (mul_nonneg hρ (Nat.cast_nonneg g)) (bound_one hx)
    (mul_exp hS₀ (by positivity) (bound_one (radius_exp hL ha)) hg)

/-- Weak replacement, including both scalar strings and all h steps,
has exponentially vanishing error for every allowed d. -/
theorem weak_decay [NeZero r] {F : ℝ} (hL : 240 ≤ L)
    (ha : (power c:ℝ) ≤ a) (hl : 80*a+1 ≤ L)
    (hs : ((g*r:ℕ):ℝ) ≤ Real.exp (a*L)) (hh : h ≤ cap L c) (hd : d ≤ 2*L+2)
    (hF₀ : 0 ≤ F) (hF : F ≤ Real.exp (a*L)^9) :
    (2*((g*r:ℕ):ℝ))^2 * (loss g r h d (radius L c) (duration L c)^d)^2 * d *
      (F^h * (Real.sqrt (2*((g*r:ℕ):ℝ)) * (radius L c * g) / (radius L c)^cut L c))
        ≤ Real.exp (-(L:ℝ)) := by
  let S := Real.exp (a*L)
  have hS : 240 ≤ S := exp_ge hL ha
  have hS₀ : 0 ≤ S := by linarith
  have ha₀ : 0 ≤ a := (Nat.cast_nonneg _).trans ha
  have hρ := zero_lt_one.trans_le (one_le_radius hL c)
  have ht := (duration_range hL c).1
  have hx : (2*((g*r:ℕ):ℝ))^2 ≤ (S^2)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_exp hS₀ (by positivity) (bound_one (by linarith : 2 ≤ S)) (bound_one hs)
  have hv : 0 ≤ loss g r h d (radius L c) (duration L c) := by
    simp only [loss]
    positivity
  have hy := pow_le_pow_left₀ (pow_nonneg hv d)
    (pow_le_pow_left₀ hv (loss_exp hL ha hs hh hd) d) 2
  have hn := mul_nonneg (Real.sqrt_nonneg (2*((g*r:ℕ):ℝ)))
    (mul_nonneg hρ.le (Nat.cast_nonneg (α:=ℝ) g))
  have hz := mul_le_mul (pow_le_pow_left₀ hF₀ hF h) (numerator_exp hL ha hs)
    hn (by positivity)
  have hw := mul_le_mul (mul_le_mul hx hy (by positivity) (by positivity))
    (degree_exp hL ha hd) (by positivity) (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hw hz (mul_nonneg (pow_nonneg hF₀ h) hn) (by positivity))
    (pow_nonneg hρ.le (cut L c))).trans ?_
  change ((S^2)^2 * ((S^19)^d)^2 * S^2 * ((S^9)^h * S^3)) /
    (radius L c)^cut L c ≤ _
  simp only [← pow_mul,← pow_add]
  exact cutoff_decay (b:=80) hL ha₀ (by simpa using hl) (by omega)

end FourierSchur.HaarFinalParam

end
end

-- Haar Product
section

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
    ordered f = f 0 * ordered (fun j : Fin b => f j.succ) := by
  simp only [ordered, List.ofFn_succ, List.prod_cons]

/-- Finite distributive expansion with the operator order retained. -/
theorem ordered_sum {E ι : Type*} [Semiring E] [Fintype ι] (f : Fin b → ι → E) :
    ordered (fun j => ∑ x, f j x) =
      ∑ z : Fin b → ι, ordered (fun j => f j (z j)) := by
  induction b with
  | zero => simp [ordered]
  | succ b ih =>
    rw [ordered_cons, ih (fun j : Fin b => f j.succ)]
    rw [← (Fin.consEquiv (fun _ : Fin (b+1) => ι)).sum_comp
      (fun z => ordered (fun j => f j (z j))), Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    rw [ordered_cons (b := b)]
    simp [Fin.consEquiv]

theorem ordered_smul {E : Type*} [Ring E] [Algebra ℂ E] (u : Fin b → ℂ) (f : Fin b → E) :
    ordered (fun j => u j • f j) = (∏ j, u j) • ordered f := by
  induction b with
  | zero => simp [ordered]
  | succ b ih =>
    rw [ordered_cons, ordered_cons f, Fin.prod_univ_succ, ih (fun j : Fin b => u j.succ)
      (fun j => f j.succ), smul_mul_assoc, mul_smul_comm, mul_smul]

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
      ordered (fun j => conjugateBlock U (T j) (i j) (k j)) := by
  unfold rotate left right power kernelOf conjugateBlock
  rw [ordered_sum (fun j x => U.val (i j) x • ∑ y, star (U.val (k j) y) • T j x y)]
  apply sum_congr rfl
  intro x _
  rw [ordered_smul (fun j => U.val (i j) (x j))
    (fun j => ∑ y, star (U.val (k j) y) • T j (x j) y)]
  congr 1
  rw [ordered_sum (fun j y => star (U.val (k j) y) • T j (x j) y)]
  apply sum_congr rfl
  intro y _
  exact (ordered_smul (fun j => star (U.val (k j) (y j))) (fun j => T j (x j) (y j))).symm

variable [NeZero s]

def moment (T : Factors b s E) : Kernel b s E :=
  fun i k => ∫ U : Group s, ordered (fun j =>
    conjugateBlock U (T j) (i j) (k j)) ∂measure s

theorem moment_eq_average (T : Factors b s E) :
    moment T = average (kernelOf T) := by
  funext i k
  simp only [moment, average, rotate_kernel]

theorem moment_integrable (T : Factors b s E) (i k : Word b s) :
    Integrable (fun U => ordered (fun j => conjugateBlock U (T j) (i j) (k j))) (measure s) := by
  simp_rw [← rotate_kernel _ T i k]
  exact (continuous_rotate (kernelOf T) i k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def testWord (e : Fin b × Fin a ↪ Fin s) (z : Fin b → Fin a) : Word b s := fun j => e (j,z j)

/-- Sum of the unaveraged ordered products for a single permutation. -/
def cycleSum (T : Factors b s E) (e : Fin b × Fin a ↪ Fin s)
    (π : Perm b) (U : Group s) : E :=
  ∑ z, ordered (fun j => conjugateBlock U (T j) (testWord e z j) (testWord e z (π.symm j)))

omit [NeZero s] in
theorem cycleSum_rotate (T : Factors b s E) (e : Fin b × Fin a ↪ Fin s)
    (π : Perm b) (U : Group s) :
    cycleSum T e π U =
      ∑ z, rotate U (kernelOf T) (testWord e z) (testWord e z ∘ π.symm) := by
  simp only [cycleSum, rotate_kernel, Function.comp_apply]

theorem cycleSum_integral (T : Factors b s E) (e : Fin b × Fin a ↪ Fin s) (π : Perm b) :
    (∫ U, cycleSum T e π U ∂measure s) =
      ∑ z, moment T (testWord e z) (testWord e z ∘ π.symm) := by
  unfold cycleSum
  rw [integral_finsetSum]
  · rfl
  · exact fun z _ => moment_integrable T (testWord e z) (testWord e z ∘ π.symm)

/-- Disjoint test sets of the exact size used in Appendix H.2. -/
def testSets (b s : ℕ) : Fin b × Fin (s/b) ↪ Fin s :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.mul_div_le s b))

omit [NeZero s] in
theorem test_size (hb : 0 < b) (hbs : b ≤ s) : 0 < s/b ∧ s ≤ 2*b*(s/b) := by
  have hp := Nat.div_pos hbs hb
  have h := Nat.mul_le_mul_left b hp
  have hrem := Nat.mod_lt s hb
  have hq := Nat.mod_add_div s b
  rw [mul_assoc]
  omega

/-- (H.2), in the unnormalized form used in the norm estimate.
There are no representation-theoretic or Haar-mixing hypotheses. -/
theorem haar_moment (T : Factors b s E) (hbs : b ≤ s) :
    ∃ c : Perm b → E,
      (∀ i k, moment T i k = Moments.permutationExpansion c i k) ∧
      (∀ π, (∫ U, cycleSum T (testSets b s) π U ∂measure s) = ((s/b)^b) • c π) := by
  obtain ⟨c, hm, hc⟩ := average_coefficients (kernelOf T) hbs (testSets b s)
  refine ⟨c, ?_, fun π => ?_⟩
  · rw [moment_eq_average]
    exact hm
  · rw [cycleSum_integral, moment_eq_average]
    exact hc π

end FourierSchur.Haar

end
end

-- Comb Layer
section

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
    AdjointUnits (mask E univ p) := by
  intro i j
  rw [mask,mask,star_sum]
  refine sum_congr rfl fun s _ => ?_
  have hs : star (p s) = p s := by rcases hp s with h|h|h <;> simp [h]
  rw [star_smul,hs,he s]

theorem hermitian (he : ∀ s, AdjointUnits (E s))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) (hδ : star δ = δ)
    {p q : S → ℂ} (hp : Signed p) (hq : Signed q) (hd : ∀ s, p s * q s = 0)
    (a : I → ℂ) : IsSelfAdjoint (ham E δ p q a (star a)) := by
  have h := disjoint_masks hi univ p q (fun c _ => hd c)
  rw [IsSelfAdjoint, ham,star_smul,hδ]
  congr 1
  simp only [coupled,star_sum,star_smul,star_mul,Pi.star_apply,star_star,
    adjoint_mask he hp _ _,adjoint_mask he hq _ _]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [(h i j j i).eq]

theorem hermitian_sum (he : ∀ s, AdjointUnits (E s))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) (hδ : star δ = δ)
    {p q : J → S → ℂ} (hp : ∀ j, Signed (p j)) (hq : ∀ j, Signed (q j))
    (hd : ∀ j s, p j s * q j s = 0) (a : I → ℂ) :
    IsSelfAdjoint (∑ j, ham E δ (p j) (q j) a (star a)) := by
  rw [IsSelfAdjoint, star_sum]
  exact sum_congr rfl fun j _ => (hermitian he hi hδ (hp j) (hq j) (hd j) a).star_eq

omit [StarRing R] [StarModule ℂ R] in
theorem reflected (E : S → I → I → R) (δ : ℂ) (a b : I → ℂ)
    (f : S → Fin (2^n)) (u x : S → ℂ) :
    (∑ j : Fin (2^n), ham E δ (fun s => if j < f s then u s else 0) (oneBlock f x j) a b) =
      ∑ d, layer E δ a b (Fin.rev ∘ f) u x d := by
  rw [← regroup]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  congr 1 <;> funext s <;> simp [preceding,oneBlock]

theorem layer_hermitian (he : ∀ s, AdjointUnits (E s))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) (hδ : star δ = δ)
    (a : I → ℂ) (f : S → Fin (2^n)) {u x : S → ℂ} (hu : Signed u) (hx : Signed x)
    (d : Fin n) : IsSelfAdjoint (layer E δ a (star a) f u x d) := by
  refine hermitian_sum he hi hδ ?_ ?_ ?_ a
  · intro j
    have h : Signed (fun s => Dyadic.p n d j (f s)) :=
      fun s => (Dyadic.p_binary n d j (f s)).imp_right Or.inl
    exact h.mul hu
  · intro j
    have h : Signed (fun s => Dyadic.q n d j (f s)) :=
      fun s => (Dyadic.q_binary n d j (f s)).imp_right Or.inl
    exact h.mul hx
  · intro j s
    rw [leftHalf, rightHalf, mul_mul_mul_comm, Dyadic.disjoint, zero_mul]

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
      (∑ j, ham E δ (oneBlock f x j) (oneBlock f y j) a (star a)) = H 0 := by
  have hb : Small (star a) := by intro i; simpa using ha i
  let H := ∑ j, ham E δ (oneBlock f x j) (oneBlock f y j) a (star a)
  refine ⟨Fin.cases H (layer E δ a (star a) f u x), ?_, ?_, rfl⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      refine ⟨hermitian_sum he hi hδ (oneBlock_signed f hx) (oneBlock_signed f hy)
        ?_ a, sibling_generator E δ ha hb f hx hy hd⟩
      intro j s
      unfold oneBlock
      split <;> simp [hd]
    | succ d =>
      exact ⟨layer_hermitian he hi hδ a f hu hx d, layer_generator E δ ha hb f hu hx d⟩
  · simpa using regroup E δ a (star a) f u x

omit [StarRing R] [StarModule ℂ R] in
theorem generator_skew {X : R} (hX : Generator E δ X) :
    Generator E δ (Complex.I • X) := by
  have h := Generator.average (E := E) (δ := δ) (J := Unit)
    (x := fun _ => X) (t := fun _ => Complex.I) (by simp) (fun _ => hX)
  simpa using h

theorem skew {X : R} (hX : IsSelfAdjoint X) : star (Complex.I • X) = -(Complex.I • X) := by
  rw [star_smul, hX.star_eq, Complex.star_def, Complex.conj_I, neg_smul]

end FourierSchur.CombLayer

end
end

-- Haar Polynomial
section

/-! # Explicit cost of the contraction sum before Haar integration. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder

open FourierSchur.HaarTrace

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weight_step (p : Equiv.Perm V) (i j : V) {r : ℝ} (hr : 1 ≤ r) :
    r^(distance p) ≤ r * r^(distance (splice p i j)) := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr (distance_step p i j)

theorem cancel_card {a r s x : ℝ} {b k : ℕ} (ha : 0 < a) (hr : 0 < r) (hk : k ≤ b)
    (h : r^k * x ≤ a^b * (r/a * (2*s) * (1+2*(b:ℝ)^2))^b) :
    x ≤ (2*(1+2*(b:ℝ)^2))^b * s^b * r^(b-k) := by
  apply le_of_mul_le_mul_left (h.trans _) (show 0 < r^k by positivity)
  rw [← mul_pow, mul_left_comm (r^k), ← pow_add, Nat.add_sub_of_le hk, ← mul_pow, ← mul_pow]
  exact le_of_eq (by congr 1; field_simp)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {b a : ℕ} [NeZero a]

/-- Ordered contraction with disjoint test sets. A transposition changes
the exponent by at most one. The power of a cancels exactly. -/
theorem polynomial_bound {A : Blocks (Fin b) (Fin a) (Op H)}
    {same : Fin b → Fin b → Prop} [DecidableRel same]
    (h : Exchange A same) {r s : ℝ} (hr : 1 ≤ r) (hs : a ≤ 2*s)
    (ha : ∀ i j, Segment r (2*s) (Matrix.of (A i j))) (p : Equiv.Perm (Fin b)) :
    ‖tour A p (List.finRange b)‖ ≤
      (2*(1+2*(b:ℝ)^2))^b * s^b * r^(b - distance p) := by
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hn : 0 < (a:ℝ) := by exact_mod_cast NeZero.pos a
  have hv : Valid p (List.finRange b) := ⟨List.nodup_finRange b,
    fun x hx => (hx (List.mem_finRange _)).elim⟩
  have hd := distance_bound p
  rw [Fintype.card_fin] at hd
  apply cancel_card hn hr' hd
  have he := all_orders h hr'.le (by simpa using hs) ha (fun q => r^distance q)
    (fun q => by positivity) (by simp [distance_one]) (fun q i j => weight_step q i j hr)
    p _ hv
  rw [real_nsmul] at he
  simpa [Fintype.card_fun] using he

end FourierSchur.HaarOrder

end
end

-- Haar Quadrature
section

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
    Q (X:=X) q m = amplitude q • create m + low q m := by
  cases q <;> simp [Q,amplitude,low,normFactor_real,position,momentum,
    smul_add,smul_sub,mul_smul,sub_eq_add_neg]

theorem Q_self (q : Bool) (m : M) : star (Q (X:=X) q m) = Q q m := by
  cases q
  · exact position_self _
  · exact momentum_self _

theorem lower_Q (q : Bool) (m n : M) :
    bracket (star (create (X:=X) m)) (Q q n) =
      if m = n then amplitude q • (1 : Op (Joint X M)) else 0 := by
  have hs := congrArg star (create_commute (X:=X) n m).eq
  simp only [star_mul] at hs
  rw [split_Q,low,bracket]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hs]
  by_cases h : m = n
  · subst n
    rw [if_pos rfl,canonical_relation,smul_add]
    abel
  · rw [if_neg h,(annihilate_commute h).eq]
    abel

/-- True selects the opposite orientation, i.e. the adjoint entry. -/
def phase (b : Bool) : ℂ := if b then -Complex.I else Complex.I

def entry (r : ℕ) (q b : Bool) (m : M) : Op (States X M) :=
  normFactor r • (Q q (m,false) + phase b • Q q (m,true))

def lower (r : ℕ) (q b : Bool) (m : M) : Op (States X M) :=
  normFactor r • (low q (m,false) + phase b • low q (m,true))

theorem actual (r : ℕ) (q b : Bool) (m : M) :
    entry (X:=X) r q b m =
      let A := if q then momentumEntry r m else positionEntry r m
      if b then star A else A := by
  cases q <;> cases b <;>
    simp [entry,phase,Q,momentumEntry,positionEntry,star_smul,star_add,normFactor_real,
      position_self,momentum_self]

def factor (r : ℕ) (q t : Bool) : ℂ :=
  (r:ℂ)⁻¹ * star (amplitude q) * amplitude t

theorem amplitude_le (q : Bool) : ‖amplitude q‖ ≤ 1 := by
  have h : ‖normFactor 1‖ ^ 2 ≤ 1 := by
    rw [sq, ← norm_mul,normFactor_sq,norm_inv]
    norm_num
  have h' : ‖normFactor 1‖ ≤ 1 := by nlinarith
  cases q <;> simpa [amplitude,norm_mul] using h'

theorem factor_le (r : ℕ) (q t : Bool) : ‖factor r q t‖ * r ≤ 1 := by
  rw [factor,norm_mul,norm_mul,norm_star,norm_inv,Complex.norm_natCast]
  by_cases hr : r = 0
  · simp [hr]
  calc
    _ ≤ (r:ℝ)⁻¹ * 1 * 1 * r := by gcongr <;> apply amplitude_le
    _ = 1 := by simp [hr]

theorem br_sum {R : Type*} [Ring R] (a b c : R) :
    bracket (a+b) c = bracket a c + bracket b c := by
  rw [bracket,bracket,bracket,mul_add,add_mul]
  abel

theorem br_add {R : Type*} [Ring R] (a b c : R) :
    bracket a (b+c) = bracket a b + bracket a c := by
  rw [bracket,bracket,bracket,mul_add,add_mul]
  abel

theorem br_scale {R : Type*} [Ring R] [Algebra ℂ R] (a b : R) (z : ℂ) :
    bracket a (z • b) = z • bracket a b := by
  rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem phase_dot (b c : Bool) :
    1 + phase b * phase c = if b ≠ c then 2 else 0 := by
  cases b <;> cases c <;> simp [phase,Complex.I_mul_I] <;> ring

theorem contraction (r : ℕ) (q t b c : Bool) (m n : M) :
    bracket (lower (X:=X) r q b m) (entry r t c n) =
    (if m = n ∧ b ≠ c then factor r q t else 0) • (1 : Op (States X M)) := by
  simp only [entry,lower,low,bracket_scale_left,br_scale,br_sum,br_add,lower_Q,Prod.mk.injEq]
  by_cases h : m = n
  · simp only [h,true_and,and_true,and_false,Bool.false_eq_true,Bool.true_eq_false,
      if_true,if_false,smul_zero,add_zero,zero_add,smul_smul,← add_smul]
    congr 1
    rw [show (if b ≠ c then factor r q t else 0) =
      normFactor r * normFactor r * (1 + phase b * phase c) *
        star (amplitude q) * amplitude t by
          rw [phase_dot]
          by_cases hp : b = c
          · simp [hp]
          · simp [h,hp,normFactor_two,factor]]
    ring
  · simp [h]

variable [Fintype M] (p : X → Prop) [DecidablePred p]

theorem vacuum_squared : vacuum M p * vacuum M p = vacuum M p := by
  apply op_ext
  rintro ⟨x,n⟩
  rw [act_mul,vacuum_basis]
  split
  · next h => rw [vacuum_basis,if_pos h]
  · exact map_zero _

theorem bra_zero (m : M) : vacuum M p * create m = 0 := by
  have h := congrArg star (annihilate_vacuum p m)
  simpa only [vacuum,star_mul,project_star,star_star,star_zero] using h

theorem bra (r : ℕ) (q b : Bool) (m : M) :
    vacuum (M × Bool) p * entry r q b m = vacuum (M × Bool) p * lower r q b m := by
  simp only [entry,lower,split_Q,mul_smul_comm,mul_add,bra_zero,smul_zero,zero_add]

theorem ket (r : ℕ) (q b : Bool) (m : M) :
    lower r q b m * vacuum (M × Bool) p = 0 := by
  simp only [lower,low,smul_mul_assoc,add_mul,annihilate_vacuum,smul_zero,add_zero]

end FourierSchur.HaarQuadrature

end
end

-- Haar Conjugation
section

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
    conjugateBlock U A i j = ∑ x, weight U i j x • A x.1 x.2 := by
  simp only [conjugateBlock,Fintype.sum_prod_type,weight,smul_sum,mul_smul]

theorem row_identity (U : Group s) (i j : Fin s) :
    (∑ a, U.val i a * star (U.val j a)) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
    congrArg (fun M : Mat s => M i j) U.property.2

theorem contract_weight (U : Group s) (i j k l : Fin s) (A : Fin s → Fin s → E) :
    (∑ x, ∑ y, (weight U i j x * weight U k l y) •
        (if x.1 = y.2 then A y.1 x.2 else 0)) =
      if i = l then conjugateBlock U A k j else 0 := by
  have hsum (m n : Fin s) :
      (∑ y : Fin s × Fin s, (weight U i j (m,n) * weight U k l y) •
        (if m = y.2 then A y.1 n else 0)) =
        (U.val i m * star (U.val l m)) • (∑ a, (U.val k a * star (U.val j n)) • A a n) := by
    rw [Fintype.sum_prod_type, smul_sum]
    apply sum_congr rfl
    intro a _
    simp only [smul_ite, smul_zero, sum_ite_eq, mem_univ, if_true]
    rw [← mul_smul]
    unfold weight
    congr 1
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [hsum, ← smul_sum]
  rw [← sum_smul,row_identity,sum_comm]
  simp [conjugateBlock, smul_sum, ite_smul, mul_smul]

theorem contract_if (U : Group s) (i j k l : Fin s) (A : Fin s → Fin s → E)
    (P : Prop) [Decidable P] :
    (∑ x, ∑ y, (weight U i j x * weight U k l y) •
        (if P ∧ x.1 = y.2 then A y.1 x.2 else 0)) =
      if P ∧ i = l then conjugateBlock U A k j else 0 := by
  by_cases h : P
  · simpa [h] using contract_weight U i j k l A
  · simp [h]

theorem exchange_sum {ι : Type*} [Fintype ι] (u v : ι → ℂ) (A B : ι → E)
    (P Q : ι → ι → E)
    (h : ∀ x y, A x * B y = B y * A x + P x y - Q y x) :
    (∑ x, u x • A x) * (∑ y, v y • B y) =
      (∑ y, v y • B y) * (∑ x, u x • A x) +
      (∑ x, ∑ y, (u x * v y) • P x y) -
      (∑ y, ∑ x, (v y * u x) • Q y x) := by
  rw [sum_mul, sum_mul, sum_comm (f := fun y x => (v y * u x) • Q y x)]
  simp only [mul_sum]
  rw [sum_comm (f := fun y x => (v y • B y) * (u x • A x)),
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  simp only [smul_mul_assoc, mul_smul_comm, h x y, smul_add, smul_sub, mul_smul]
  rw [smul_comm (v y) (u x), smul_comm (v y) (u x)]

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
    DataLaw (rotateData U S) := by
  intro w v a b c d i j k l
  have he := exchange_sum (weight U i j) (weight U k l)
    (fun x => S w a b x.1 x.2) (fun y => S v c d y.1 y.2)
    (fun x y => if (w = v ∧ a = d) ∧ x.1 = y.2 then S v c b y.1 x.2 else 0)
    (fun y x => if (v = w ∧ c = b) ∧ y.1 = x.2 then S w a d x.1 y.2 else 0)
    (fun x y => h w v a b c d x.1 x.2 y.1 y.2)
  rw [contract_if, contract_if, ← block_pair, ← block_pair] at he
  exact he

end FourierSchur.Haar

end
end
