import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Filter
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import FourierSchur.Foundations.CircuitModel
import Mathlib.LinearAlgebra.Determinant
import FourierSchur.Foundations.ErrorBounds
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace

-- Query Key Base
section

/-! # Lemma 6.1. Deterministic half-open alphabet cells -/
set_option autoImplicit false
namespace FourierSchur.QueryKey
open Finset
variable {d : ℕ}

/-- Repeated bisection with the extra letter assigned to the upper child. -/
def locate (x : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => (lo,hi)
  | k+1, lo, hi =>
    let mid := (lo+hi)/2
    if x < mid then locate x k lo mid else locate x k mid hi

def window (k : ℕ) (j : Fin d) := locate j.val k 0 d

def interval (k : ℕ) (j : Fin d) :=
  univ.filter (fun i : Fin d => (window k j).1 ≤ i.val ∧ i.val < (window k j).2)

theorem locate_bound (k : ℕ) {x lo hi : ℕ} (hl : lo ≤ x) (hr : x < hi) :
    lo ≤ (locate x k lo hi).1 ∧ (locate x k lo hi).1 ≤ x ∧
      x < (locate x k lo hi).2 ∧ (locate x k lo hi).2 ≤ hi := by
  induction k generalizing lo hi with
  | zero => simp [locate,hl,hr]
  | succ k ih =>
    simp only [locate]
    split
    · have := ih hl (show x < (lo+hi)/2 by omega)
      omega
    · have := ih (show (lo+hi)/2 ≤ x by omega) hr
      omega

theorem window_bound (k : ℕ) (j : Fin d) :
    (window k j).1 ≤ j.val ∧ j.val < (window k j).2 ∧ (window k j).2 ≤ d :=
  (locate_bound k (Nat.zero_le j.val) j.isLt).2

theorem mem_iff (k : ℕ) (j i : Fin d) :
    i ∈ interval k j ↔ (window k j).1 ≤ i.val ∧ i.val < (window k j).2 := by
  simp only [interval,mem_filter,mem_univ,true_and]

theorem mem_self (k : ℕ) (j : Fin d) : j ∈ interval k j := by
  exact (mem_iff k j j).mpr ⟨(window_bound k j).1,(window_bound k j).2.1⟩

end FourierSchur.QueryKey

end

-- Query Segments Control
section

/-! # Synchronizing the rows of an operator product across retained branches -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsControl

theorem bundle {J S V : Type*} [Monoid V] (xs : List S) (R : S → V → Prop)
    (T : J → V) (hh : ∀ j, ∃ ys, List.Forall₂ R xs ys ∧ ys.reverse.prod = T j) :
    ∃ zs : List (J → V), List.Forall₂ (fun x y => ∀ j, R x (y j)) xs zs ∧
      ∀ j, (zs.map fun z => z j).reverse.prod = T j := by
  induction xs generalizing T with
  | nil =>
    refine ⟨[],.nil,fun j => ?_⟩
    obtain ⟨ys,hy,he⟩ := hh j
    cases hy
    exact he
  | cons x xs ih =>
    have ha (j : J) : ∃ z : V, ∃ zs : List V, R x z ∧ List.Forall₂ R xs zs ∧ zs.reverse.prod * z = T j := by
      obtain ⟨ys,hy,he⟩ := hh j
      cases hy with
      | cons hz hs =>
        exact ⟨_,_,hz,hs,by simpa using he⟩
    choose z ys hz hs he using ha
    obtain ⟨zs,hzs,hp⟩ := ih (fun j => (ys j).reverse.prod) (fun j => ⟨_,hs j,rfl⟩)
    refine ⟨z::zs,.cons hz hzs,fun j => ?_⟩
    simp [hp,he]

theorem assemble {S V K : Type*} {R : S → V → Prop} (s : K → S) (v : K → V)
    (ok : K → Prop)
    (h : ∀ x y, R x y → ∃ z, s z = x ∧ v z = y ∧ ok z)
    {xs : List S} {ys : List V} (hr : List.Forall₂ R xs ys) :
    ∃ zs : List K, zs.map s = xs ∧ zs.map v = ys ∧ ∀ z ∈ zs, ok z := by
  induction hr with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons hx _ ih =>
    obtain ⟨z,hz,hv,ho⟩ := h _ _ hx
    obtain ⟨zs,hs,hy,hh⟩ := ih
    exact ⟨z::zs,by simp [hz,hs],by simp [hv,hy],by simpa using And.intro ho hh⟩

end FourierSchur.QuerySegmentsControl

end
end

-- Exterior Power Moment Flow
section

/-! Appendix I.1, exact propagation. Since K' is conserved, one can factor
the two exponentials by commuting elements directly in the Banach algebra.
The parameter z specializes to i t in the Heisenberg picture. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Flow
open Finset NormedSpace
open scoped Matrix.Norms.Operator
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def turn (z : ℂ) (X Y : A) : A := exp (z • X) * Y * exp (-z • X)

theorem turn_sum (z : ℂ) {X Y : A} (h : Commute X Y) (T : A) :
    turn z (X+Y) T = turn z X (turn z Y T) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hm (w : ℂ) {U V : A} (hu : Commute U V) :
      exp (w • (U + V)) = exp (w • U) * exp (w • V) := by
    rw [smul_add,exp_add_of_commute ((hu.smul_left w).smul_right w)]
  unfold turn
  rw [hm z h,add_comm X Y,hm (-z) h.symm]
  simp only [mul_assoc]

theorem fixed (z : ℂ) {X T : A} (h : Commute X T) : turn z X T = T := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have he : Commute (exp (z • X)) T := (h.smul_left z).exp_left
  rw [turn,he.eq,mul_assoc,neg_smul,← exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel,exp_zero,mul_one]

omit [CompleteSpace A] [NormedAlgebra ℂ A] in
theorem sum_commutes {X T C : A} (h : X*T - T*X = T*C - C*T) : Commute (X+C) T := by
  change (X+C)*T = T*(X+C)
  rw [add_mul,mul_add]
  calc
    _ = X*T - T*X + T*X + C*T := by abel
    _ = _ := by rw [h]; abel

theorem propagation {X T C P : A}
    (hT : X*T - T*X = T*C - C*T)
    (hC : X*C - C*X = C*P - P*C)
    (hP : X*P - P*X = P*C - C*P) (z : ℂ) :
    let K := P+C
    turn z X K = K ∧ turn z X C = turn (-z) K C ∧
    turn z X T = turn (-z) K (turn z P T) := by
  let K := P+C
  have hK : Commute X K := by
    change X*(P+C) = (P+C)*X
    rw [mul_add,add_mul,← sub_eq_zero]
    calc
      _ = X*P-P*X+(X*C-C*X) := by abel
      _ = 0 := by rw [hP,hC]; abel
  have h₁ : Commute (X+K) C := by
    rw [show X+K = X+P+C by unfold K; abel]
    exact (sum_commutes hC).add_left (Commute.refl _)
  have h₂ : Commute P (X+C) := (sum_commutes hP).symm
  have he (Y : A) : turn z X Y = turn (-z) K (turn z (X+K) Y) := by
    have hd := turn_sum z ((hK.symm.add_right (Commute.refl _)).neg_left) Y
    rw [show -K + (X+K) = X by abel,show turn z (-K) = turn (-z) K by
      funext U; simp [turn,smul_neg,neg_smul]] at hd
    exact hd
  refine ⟨fixed z hK,(he C).trans (by rw [fixed z h₁]),?_⟩
  rw [he T,show X+K = P+(X+C) by unfold K; abel,turn_sum z h₂,fixed z (sum_commutes hT)]

variable {I G : Type} [Fintype I] [DecidableEq I] [DecidableEq G]
def pinch (f : I → G) (T : Matrix I I A) : Matrix I I A :=
  Matrix.of fun i j => if f i = f j then T i j else 0

omit [CompleteSpace A] [NormedAlgebra ℂ A] [DecidableEq I] [Fintype I] in
theorem pinch_sub (f : I → G) (U V : Matrix I I A) :
    pinch f (U-V) = pinch f U - pinch f V := by
  ext i j
  simp only [pinch,Matrix.of_apply,Matrix.sub_apply]
  split <;> simp

omit [CompleteSpace A] [NormedAlgebra ℂ A] [DecidableEq I] in
theorem pinch_left (f : I → G) (U V : Matrix I I A) (h : pinch f U = U) :
    pinch f (U * V) = U * pinch f V := by
  ext i j
  have hu : ∀ k, f i ≠ f k → U i k = 0 := by
    intro k e
    rw [← h]
    simp [pinch,e]
  simp only [pinch,Matrix.of_apply,Matrix.mul_apply,ite_sum_zero]
  apply sum_congr rfl
  intro k _
  by_cases he : f i = f k
  · simp [he,mul_ite]
  · simp [hu k he]

omit [CompleteSpace A] [NormedAlgebra ℂ A] [DecidableEq I] in
theorem pinch_right (f : I → G) (U V : Matrix I I A) (h : pinch f V = V) :
    pinch f (U * V) = pinch f U * V := by
  ext i j
  have hv : ∀ k, f k ≠ f j → V k j = 0 := by
    intro k e
    rw [← h]
    simp [pinch,e]
  simp only [pinch,Matrix.of_apply,Matrix.mul_apply,ite_sum_zero]
  apply sum_congr rfl
  intro k _
  by_cases he : f k = f j
  · simp [he,ite_mul]
  · simp [hv k he]

theorem pinched_propagation {X T C : Matrix I I A} (f : I → G)
    (hX : pinch f X = X) (h : pinch f C = C)
    (hT : X*T - T*X = T*C - C*T)
    (hC : X*C - C*X = C*pinch f T - pinch f T*C) (z : ℂ) :
    let P := pinch f T
    let K := P+C
    turn z X K = K ∧ turn z X C = turn (-z) K C ∧
    turn z X T = turn (-z) K (turn z P T) := by
  have hp := congrArg (pinch f) hT
  rw [pinch_sub,pinch_sub,pinch_left _ _ _ hX,pinch_right _ _ _ hX,
    pinch_right _ _ _ h,pinch_left _ _ _ h] at hp
  let hComplete : CompleteSpace (Matrix I I A) := inferInstanceAs (CompleteSpace (I → I → A))
  exact @propagation (Matrix I I A) _ _ hComplete _ _ _ _ hT hC hp z

end FourierSchur.ExteriorPowerMoment.Flow

end
end

-- Exterior Power Moment Det
section

/-! A single determinant for all exterior copies. The ordered columns
contain the initial set-1 letters and the rows are read at physical sites. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Minor
open Matrix Finset
open scoped Classical
variable {k r d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def slab (m : Fin k → Fin r) (a x : Fin k → Fin d) (U : Mat d) : Mat k :=
  Matrix.of fun i j => if m i = m j then U (x i) (a j) else 0

theorem expand (A : Mat k) :
    A.det = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose,Matrix.det_apply']
  rfl

theorem minor_one (m : Fin k → Fin r) (a x : Fin k → Fin d) :
    (slab m a x 1).det = ∑ σ : {p : Equiv.Perm (Fin k) // m ∘ p = m},
      if x = a ∘ σ.val then ((Equiv.Perm.sign σ.val : ℤ) : ℂ) else 0 := by
  rw [expand]
  symm
  refine Fintype.sum_of_injective (fun σ : {p : Equiv.Perm (Fin k) // m ∘ p = m} => σ.val)
    Subtype.val_injective _ _ ?_ ?_
  · intro p hp
    have hne : ¬ m ∘ p = m := fun h => hp ⟨⟨p,h⟩,rfl⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rw [prod_eq_zero (mem_univ i) (show slab m a x 1 i (p i) = 0 from
      if_neg (Ne.symm hi)),mul_zero]
  · intro p
    have hm (i : Fin k) : m i = m (p.val i) := (congrFun p.property i).symm
    by_cases h : x = a ∘ p.val
    · subst x
      rw [if_pos rfl]
      have ht (i) : slab m a (a ∘ p.val) 1 i (p.val i) = 1 := by
        rw [slab,Matrix.of_apply,if_pos (hm i),Matrix.one_apply,Function.comp_apply,if_pos rfl]
      simp only [ht,prod_const_one,mul_one]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [if_neg h,prod_eq_zero (mem_univ i) (show slab m a x 1 i (p.val i) = 0 by
        rw [slab,Matrix.of_apply,if_pos (hm i),Matrix.one_apply,if_neg (show x i ≠ a (p.val i) from hi)]),mul_zero]

theorem permute (m : Fin k → Fin r) (a x : Fin k → Fin d) (U : Mat d)
    (p : Equiv.Perm (Fin k)) (hp : m ∘ p = m) :
    (slab m a (x ∘ p) U).det = ((Equiv.Perm.sign p : ℤ) : ℂ) * (slab m a x U).det := by
  have he : slab m a (x ∘ p) U = (slab m a x U).submatrix p id := by
    ext i j
    rw [slab,slab,Matrix.submatrix_apply,Matrix.of_apply,Matrix.of_apply]
    have h : m (p i) = m i := congrFun hp i
    rw [h]
    rfl
  rw [he,Matrix.det_permute]

def first (r : ℕ) (p : Fin (r*r)) : Fin r := p.divNat
def second (r : ℕ) (p : Fin (r*r)) : Fin r := p.modNat

theorem copies (f : Fin r → Fin d) (U : Mat d) :
    (slab (first r) (f ∘ second r) (f ∘ second r) U).det = (U.submatrix f f).det ^ r := by
  let e : Fin (r*r) ≃ Fin r × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  let D := Matrix.blockDiagonal (fun _ : Fin r => U.submatrix f f)
  have he : slab (first r) (f ∘ second r) (f ∘ second r) U = D.submatrix e e := by
    ext i j
    rfl
  rw [he,Matrix.det_submatrix_equiv_self]
  simp [D,Matrix.det_blockDiagonal]

end FourierSchur.ExteriorPowerMoment.Minor

end
end

-- Small Dimension Interpolation
section

/-! # A.7. Recovering branching probabilities from their Cauchy moments -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallDimension
open Finset Polynomial
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable (x : A → ℝ) (y : B → ℝ) (p : A → ℝ)

def diff : ℝ[X] :=
  ∑ i : A, p i • ((∏ j ∈ univ.erase i, (X - C (x j))) -
    ∏ j : B, (X - C (y j)))

omit [Fintype A] [DecidableEq A] in
theorem order_prod (s : Finset A) : (∏ j ∈ s, (X - C (x j))).degree = (s.card : WithBot ℕ) := by
  rw [degree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

omit [DecidableEq B] in
theorem diff_degree (hc : Fintype.card A = Fintype.card B + 1) :
    (diff x y p).degree < (univ : Finset B).card := by
  unfold diff
  apply (degree_sum_le _ _).trans_lt
  rw [Nat.cast_withBot,Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i hi
  apply (degree_smul_le _ _).trans_lt
  have h₁ := monic_prod_X_sub_C x (univ.erase i)
  have h₂ := monic_prod_X_sub_C y univ
  have he : (∏ j ∈ univ.erase i, (X - C (x j))).degree =
      (∏ j : B, (X - C (y j))).degree := by
    rw [order_prod,order_prod,card_erase_of_mem hi,card_univ,card_univ,hc,Nat.add_sub_cancel]
  have h := degree_sub_lt_left he h₁.ne_zero (h₁.trans h₂.symm)
  rw [he,order_prod] at h
  exact h

omit [DecidableEq B] in
theorem diff_eval (hp : ∑ i, p i = 1) (r : ℝ) :
    eval r (diff x y p) =
      (∑ i, p i * ∏ j ∈ univ.erase i, (r - x j)) - ∏ j, (r - y j) := by
  simp only [diff,eval_finsetSum,eval_smul,eval_sub,eval_prod,eval_X,eval_C,smul_eq_mul,
    mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]

omit [DecidableEq B] in
theorem diff_root (hxy : ∀ i j, x i ≠ y j) (hp : ∑ i, p i = 1)
    (j : B) (hm : ∑ i, p i / (x i - y j) = 0) :
    eval (y j) (diff x y p) = 0 := by
  have hz : ∏ k, (y j - y k) = 0 :=
    prod_eq_zero (mem_univ j) (sub_self _)
  have he (i : A) : p i * ∏ k ∈ univ.erase i, (y j - x k) =
      -(p i / (x i - y j) * ∏ k, (y j - x k)) := by
    rw [← prod_erase_mul univ (fun k => y j - x k) (mem_univ i)]
    have hne := sub_ne_zero.mpr (hxy i j)
    field_simp
    ring
  rw [diff_eval x y p hp,hz,sub_zero]
  simp_rw [he]
  rw [sum_neg_distrib,← sum_mul,hm,zero_mul,neg_zero]

theorem diff_zero (hc : Fintype.card A = Fintype.card B + 1)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hp : ∑ i, p i = 1) (hm : ∀ j, ∑ i, p i / (x i - y j) = 0) :
    diff x y p = 0 := by
  have h := Lagrange.eq_interpolate_of_eval_eq (0 : B → ℝ) hy.injOn
    (diff_degree x y p hc) (fun j _ => diff_root x y p hxy hp j (hm j))
  rwa [map_zero] at h

theorem recover (hc : Fintype.card A = Fintype.card B + 1)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hp : ∑ i, p i = 1) (hm : ∀ j, ∑ i, p i / (x i - y j) = 0) (i : A) :
    p i = (∏ j, (x i - y j)) / ∏ t ∈ univ.erase i, (x i - x t) := by
  have he := congrArg (eval (x i)) (diff_zero x y p hc hy hxy hp hm)
  rw [diff_eval x y p hp,eval_zero,sum_eq_single i] at he
  · have hn : ∏ t ∈ univ.erase i, (x i - x t) ≠ 0 :=
      prod_ne_zero_iff.mpr fun t ht => sub_ne_zero.mpr (hx.ne (mem_erase.mp ht).1.symm)
    exact (eq_div_iff hn).mpr (sub_eq_zero.mp he)
  · intro j _ hji
    rw [prod_eq_zero (mem_erase.mpr ⟨hji.symm,mem_univ _⟩) (sub_self _),mul_zero]
  · simp

end FourierSchur.SmallDimension

end
end

-- Small Dimension Natural
section

/-! # A.7. Natural-number products and exact precision for a branching amplitude -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallDimension
open Finset
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
variable (X : A → ℤ) (Y : B → ℤ) (i : A)

def numerator := ∏ j, (X i - Y j).natAbs

def denominator := ∏ t ∈ univ.erase i, (X i - X t).natAbs

def precision (k : ℕ) := Nat.clog 2 (2*k+1) * Nat.sqrt (2*k) + 1

theorem as_nat {p : ℝ} (hp : 0 ≤ p)
    (he : p = (∏ j, ((X i:ℝ) - Y j)) / ∏ t ∈ univ.erase i, ((X i:ℝ) - X t)) :
    p = (numerator X Y i : ℝ) / (denominator X i : ℝ) := by
  rw [← abs_of_nonneg hp,he,abs_div,abs_prod,abs_prod]
  simp only [numerator,denominator,Nat.cast_prod,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]

omit [Fintype A] [DecidableEq A] in
theorem numerator_pos (h : ∀ j, X i ≠ Y j) : 0 < numerator X Y i := by
  exact prod_pos fun j _ => Int.natAbs_pos.mpr (sub_ne_zero.mpr (h j))

theorem denominator_pos (h : Function.Injective X) : 0 < denominator X i := by
  exact prod_pos fun t ht =>
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (h.ne (mem_erase.mp ht).1.symm))

omit [Fintype B] in
theorem product_size {k : ℕ} (s : Finset B) (hs : s.card ≤ Nat.sqrt (2*k))
    (u : ℤ) (hu : u.natAbs ≤ k) (hy : ∀ j, (Y j).natAbs ≤ k) :
    (∏ j ∈ s, (u - Y j).natAbs) < 2^precision k := by
  let w := Nat.clog 2 (2*k+1)
  have h : 2*k+1 ≤ 2^w := Nat.le_pow_clog (by decide) _
  calc
    _ ≤ ∏ _j ∈ s, 2^w :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => by have := hy j; omega)
    _ = 2^(w*s.card) := by rw [prod_const,pow_mul]
    _ < 2^precision k := by
      apply Nat.pow_lt_pow_right (by decide)
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hs)

theorem exact_size {k : ℕ} (hc : Fintype.card A = Fintype.card B + 1)
    (hb : Fintype.card B ≤ Nat.sqrt (2*k))
    (hx : ∀ t, (X t).natAbs ≤ k) (hy : ∀ j, (Y j).natAbs ≤ k) :
    numerator X Y i < 2^precision k ∧ denominator X i < 2^precision k := by
  refine ⟨product_size Y _ (by simpa using hb) _ (hx i) hy,product_size X _ ?_ _ (hx i) hx⟩
  rw [card_erase_of_mem (mem_univ i),card_univ,hc,Nat.add_sub_cancel]
  exact hb

end FourierSchur.SmallDimension

end
end

-- Twist Tree Rounds
section

/-! # Lemma 6.3. Parallel products with a certified number of layers

One layer is a list of pairwise commuting allowed operators. Products
are in matrix order, so the rightmost factor acts first.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
variable {M : Type*} [Monoid M]

def Rounds (P : M → Prop) : ℕ → M → Prop
  | 0, X => X = 1
  | n+1, X => ∃ (xs : List M) (Y : M), (∀ x ∈ xs, P x) ∧ xs.Pairwise Commute ∧
      Rounds P n Y ∧ X = xs.prod * Y

variable {P Q R : M → Prop} {X Y : M} {n m : ℕ}

theorem Rounds.empty (P : M → Prop) : Rounds P 0 1 := by rw [Rounds]

theorem Rounds.single (hx : P X) : Rounds P 1 X := by
  rw [Rounds]
  exact ⟨[X],1,by simpa only [List.mem_singleton,forall_eq] using hx,by simp,empty P,by simp⟩

theorem Rounds.weaken (h : Rounds P n X) (hp : ∀ x, P x → Q x) : Rounds Q n X := by
  induction n generalizing X with
  | zero => rw [Rounds] at h ⊢; exact h
  | succ n ih =>
    rw [Rounds] at h ⊢
    obtain ⟨xs,Y,hxs,hc,hy,rfl⟩ := h
    exact ⟨xs,Y,fun x hx => hp x (hxs x hx),hc,ih hy,rfl⟩

theorem Rounds.mono (h : Rounds P n X) (hn : n ≤ m) : Rounds P m X := by
  induction hn with
  | refl => exact h
  | step _ ih =>
    rw [Rounds]
    exact ⟨[],X,by simp,by simp,ih,by simp⟩

theorem Rounds.commutes (h : Rounds P n X) (hc : ∀ x, P x → Commute x Y) : Commute X Y := by
  induction n generalizing X with
  | zero =>
    rw [Rounds] at h
    rw [h]
    exact Commute.one_left _
  | succ n ih =>
    rw [Rounds] at h
    obtain ⟨xs,Z,hxs,_,hz,rfl⟩ := h
    exact (Commute.list_prod_left xs Y fun x hx => hc x (hxs x hx)).mul_left (ih hz)

theorem Rounds.seq (hx : Rounds P n X) (hy : Rounds P m Y) : Rounds P (n+m) (X*Y) := by
  induction n generalizing X with
  | zero =>
    rw [Rounds] at hx
    rwa [hx,one_mul,zero_add]
  | succ n ih =>
    rw [Rounds] at hx
    obtain ⟨xs,Z,hxs,hc,hz,rfl⟩ := hx
    rw [Nat.succ_add,Rounds]
    exact ⟨xs,Z*Y,hxs,hc,ih hz,mul_assoc _ _ _⟩

theorem Rounds.par (hx : Rounds P n X) (hy : Rounds Q n Y)
    (hp : ∀ x, P x → R x) (hq : ∀ y, Q y → R y)
    (hc : ∀ x, P x → ∀ y, Q y → Commute x y) : Rounds R n (X*Y) := by
  induction n generalizing X Y with
  | zero =>
    rw [Rounds] at hx hy ⊢
    rw [hx,hy,one_mul]
  | succ n ih =>
    rw [Rounds] at hx hy ⊢
    obtain ⟨xs,U,hxs,hu,hU,rfl⟩ := hx
    obtain ⟨ys,V,hys,hv,hV,rfl⟩ := hy
    refine ⟨xs ++ ys,U*V,?_,?_,ih hU hV,?_⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (fun he => hp z (hxs z he)) (fun he => hq z (hys z he))
    · exact List.pairwise_append.mpr ⟨hu,hv,fun x h y k => hc x (hxs x h) y (hys y k)⟩
    · have hu' : Commute U ys.prod :=
        hU.commutes fun x h => Commute.list_prod_right ys x fun y k => hc x h y (hys y k)
      rw [List.prod_append]
      simp only [mul_assoc,hu'.left_comm]

theorem Rounds.layers (h : Rounds P n X) :
    ∃ ls : List (List M), ls.length = n ∧ (∀ l ∈ ls, (∀ x ∈ l, P x) ∧ l.Pairwise Commute) ∧
      ls.flatten.prod = X := by
  induction n generalizing X with
  | zero =>
    rw [Rounds] at h
    exact ⟨[],rfl,by simp,h.symm⟩
  | succ n ih =>
    rw [Rounds] at h
    obtain ⟨xs,Y,hxs,hc,hy,rfl⟩ := h
    obtain ⟨ls,hlen,hl,he⟩ := ih hy
    refine ⟨xs::ls,by rw [List.length_cons,hlen],?_,?_⟩
    · intro l h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨hxs,hc⟩
      · exact hl l h
    · rw [List.flatten_cons,List.prod_append,he]

end FourierSchur.TwistTree

end
end

-- Nand Compiler
section

/-! A.1. A straight-line Boolean program allocates one new wire per operation.
Inputs and old results may be used any number of times. Registers are static
assignments of logical positions to physical wires. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Model
namespace FourierSchur.NandCompiler

variable {n m t u w : ℕ}

inductive Op (n : ℕ) where
  | const (b : Bool)
  | nand (i j : Fin n)

def Op.eval : Op n → Bits n → Bool
  | .const b, _ => b
  | .nand i j, x => !(x i && x j)

inductive Program : ℕ → ℕ → ℕ → Type where
  | outputs {n m : ℕ} (addr : Fin m → Fin n) : Program n m 0
  | step {n m t : ℕ} (op : Op n) (p : Program (n+1) m t) : Program n m (t+1)

def Program.eval : {n m t : ℕ} → Program n m t → Bits n → Bits m
  | _, _, _, .outputs addr, x => x ∘ addr
  | _, _, _, .step op p, x => p.eval (Fin.cons (op.eval x) x)

abbrev Wires (n w : ℕ) := Fin n → Fin w

def ket (s : Bits w) : Space w := EuclideanSpace.single s 1

def Apart (a : Wires n w) (b : Wires m w) : Prop := ∀ i j, a i ≠ b j

theorem Apart.symm {a : Wires n w} {b : Wires m w} (h : Apart a b) : Apart b a :=
  fun i j => (h j i).symm

def ZeroOn (a : Wires n w) (s : Bits w) : Prop := ∀ i, s (a i) = false

def Frame (b : Wires m w) (s y : Bits w) : Prop :=
  ∀ k, (∀ j, b j ≠ k) → y k = s k

theorem Frame.read {a : Wires n w} {b : Wires m w} {s y : Bits w}
    (h : Frame b s y) (hab : Apart a b) : y ∘ a = s ∘ a :=
  funext fun i => h (a i) (hab.symm · i)

theorem Frame.zero {a : Wires n w} {b : Wires m w} {s y : Bits w}
    (h : Frame b s y) (hab : Apart a b) (h₀ : ZeroOn a s) : ZeroOn a y :=
  fun i => (h (a i) (hab.symm · i)).trans (h₀ i)

/-- A basis specification with no discarded bits and no phase freedom. -/
def XorSpec (f : Bits n → Bits m) (a : Wires n w) (b : Wires m w) (h : Wires t w)
    (c : Circuit w) : Prop :=
  ∀ s, ZeroOn h s → ∃ y, run c (ket s) = ket y ∧
    (∀ i, y (b i) = (s (b i) ^^ f (s ∘ a) i)) ∧ Frame b s y

/-- Component interfaces. They will be discharged by actual physical circuits. -/
structure Library (w : ℕ) : Prop where
  x : ∀ k : Fin w, ∃ c : Circuit w, c.length ≤ 1 ∧
    ∀ s, run c (ket s) = ket (Function.update s k (!s k))
  cx : ∀ i k : Fin w, i ≠ k → ∃ c : Circuit w, c.length ≤ 1 ∧
    ∀ s, run c (ket s) = ket (Function.update s k (s k ^^ s i))
  ccx : ∀ i j k : Fin w, i ≠ j → i ≠ k → j ≠ k → ∃ c : Circuit w, c.length ≤ 5 ∧
    ∀ s, run c (ket s) = ket (Function.update s k (s k ^^ (s i && s j)))

theorem Library.andXor (lib : Library w) (i j k : Fin w) (hi : i ≠ k) (hj : j ≠ k) :
    ∃ c : Circuit w, c.length ≤ 5 ∧
      ∀ s, run c (ket s) = ket (Function.update s k (s k ^^ (s i && s j))) := by
  by_cases h : i = j
  · subst j
    obtain ⟨c,hc,e⟩ := lib.cx i k hi
    exact ⟨c, by omega, by simpa using e⟩
  · exact lib.ccx i j k h hi hj

theorem Library.prepare (lib : Library w) (a : Wires n w) (k : Fin w)
    (ha : ∀ i, a i ≠ k) (op : Op n) :
    ∃ c : Circuit w, c.length ≤ 6 ∧ ∀ s : Bits w, s k = false →
      run c (ket s) = ket (Function.update s k (op.eval (s ∘ a))) := by
  cases op with
  | const b =>
    cases b with
    | false =>
      refine ⟨[], by simp, fun s hs => ?_⟩
      change ket s = ket (Function.update s k false)
      rw [← hs, Function.update_eq_self]
    | true =>
      obtain ⟨c,hc,e⟩ := lib.x k
      exact ⟨c, by omega, fun s hs => by rw [e, hs]; rfl⟩
  | nand i j =>
    obtain ⟨c,hc,e⟩ := lib.andXor (a i) (a j) k (ha i) (ha j)
    obtain ⟨d,hd,f⟩ := lib.x k
    refine ⟨c ++ d, by rw [List.length_append]; omega, fun s hs => ?_⟩
    rw [run_append, e, f, Function.update_self, Function.update_idem, hs, Bool.false_xor]
    rfl

/-- Simultaneous XOR into distinct target bits. Sources need not be distinct. -/
theorem Library.copy (lib : Library w) (a b : Wires m w)
    (hb : Function.Injective b) (hab : Apart a b) :
    ∃ c : Circuit w, c.length ≤ m ∧ ∀ s, ∃ y, run c (ket s) = ket y ∧
      (∀ i, y (b i) = (s (b i) ^^ s (a i))) ∧ Frame b s y := by
  induction m with
  | zero =>
    exact ⟨[], le_rfl, fun s => ⟨s, rfl, fun i => Fin.elim0 i, fun _ _ => rfl⟩⟩
  | succ m ih =>
    obtain ⟨c,hc,e⟩ := lib.cx (a 0) (b 0) (hab 0 0)
    obtain ⟨d,hd,f⟩ := ih (a ∘ Fin.succ) (b ∘ Fin.succ)
      (hb.comp (Fin.succ_injective _)) (fun i j => hab i.succ j.succ)
    refine ⟨c ++ d, by rw [List.length_append]; omega, fun s => ?_⟩
    let z := Function.update s (b 0) (s (b 0) ^^ s (a 0))
    obtain ⟨y,hy,hyb,fy⟩ := f z
    refine ⟨y, by rw [run_append, e]; exact hy, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [fy (b 0) (fun j => hb.ne (Fin.succ_ne_zero j))]
        exact Function.update_self _ _ _
      | succ i =>
        have h := hyb i
        simpa only [Function.comp_apply, z, Function.update_of_ne (hb.ne (Fin.succ_ne_zero i)),
          Function.update_of_ne (hab i.succ 0)] using h
    · intro k hk
      rw [fy k (fun j => hk j.succ)]
      exact Function.update_of_ne (hk 0).symm _ _

/-- Compile an arbitrary finite NAND straight-line program at any disjoint
assignment of input, output and work registers. Only work wires require zeros. -/
theorem Library.compile (lib : Library w) (p : Program n m t)
    (a : Wires n w) (b : Wires m w) (h : Wires t w)
    (hb : Function.Injective b) (hh : Function.Injective h)
    (hab : Apart a b) (hah : Apart a h) (hbh : Apart b h) :
    ∃ c : Circuit w, c.length ≤ 12*t + m ∧ XorSpec p.eval a b h c := by
  induction p with
  | outputs addr =>
    obtain ⟨c,hc,e⟩ := lib.copy (a ∘ addr) b hb (fun i j => hab (addr i) j)
    exact ⟨c, by omega, fun s _ => e s⟩
  | @step n m t op p ih =>
    let a' : Wires (n+1) w := Fin.cons (h 0) a
    let h' : Wires t w := h ∘ Fin.succ
    have h₁ : Apart a' b := by
      intro i j
      cases i using Fin.cases with
      | zero => exact (hbh j 0).symm
      | succ i => simpa [a'] using hab i j
    have h₂ : Apart a' h' := by
      intro i j
      cases i using Fin.cases with
      | zero => exact hh.ne (Fin.succ_ne_zero j).symm
      | succ i => simpa [a', h'] using hah i j.succ
    obtain ⟨c,hc,ec⟩ := lib.prepare a (h 0) (fun i => hah i 0) op
    obtain ⟨d,hd,ed⟩ := ih a' b h' hb (hh.comp (Fin.succ_injective _)) h₁ h₂
      (fun i j => hbh i j.succ)
    refine ⟨c ++ d ++ dagger c, by simp only [List.length_append, dagger_cost]; omega, ?_⟩
    intro s hs
    let z := Function.update s (h 0) (op.eval (s ∘ a))
    have hz : ZeroOn h' z := by
      intro i
      exact (Function.update_of_ne (hh.ne (Fin.succ_ne_zero i)) _ _).trans (hs i.succ)
    have hzin : z ∘ a' = Fin.cons (op.eval (s ∘ a)) (s ∘ a) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [z, a']
      | succ i => simp [z, a', hah i 0]
    obtain ⟨y,ey,hy,fy⟩ := ed z hz
    let r := Function.update y (h 0) false
    have hr : r ∘ a = s ∘ a := by
      funext i
      simp only [Function.comp_apply, r, Function.update_of_ne (hah i 0),
        fy (a i) (hab.symm · i), z]
    have hrestore : run c (ket r) = ket y := by
      rw [ec r (Function.update_self _ _ _), hr]
      have hy₀ : y (h 0) = op.eval (s ∘ a) :=
        (fy (h 0) (hbh · 0)).trans (Function.update_self _ _ _)
      unfold r
      rw [Function.update_idem, ← hy₀, Function.update_eq_self]
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [run_append, run_append, ec s (hs 0), ey, run_dagger, ← hrestore,
        LinearIsometryEquiv.symm_apply_apply]
    · intro i
      rw [show r (b i) = y (b i) from Function.update_of_ne (hbh i 0) _ _, hy, hzin]
      rw [show z (b i) = s (b i) from Function.update_of_ne (hbh i 0) _ _]
      rfl
    · intro k hk
      by_cases he : k = h 0
      · subst k
        exact (Function.update_self _ _ _).trans (hs 0).symm
      · simp only [r, Function.update_of_ne he, fy k hk, z]

/-- The forward and backward computations may reuse all their work bits.
The intermediate register b starts and ends at zero. Two final CNOT passes
move the value to a and reset b. -/
theorem Library.move (lib : Library w) (p : Program n n t) (q : Program n n u)
    (hqp : Function.LeftInverse q.eval p.eval)
    (a b : Wires n w) (h : Wires t w) (l : Wires u w)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hh : Function.Injective h) (hl : Function.Injective l) (hab : Apart a b)
    (hah : Apart a h) (hbh : Apart b h) (hal : Apart a l) (hbl : Apart b l) :
    ∃ c : Circuit w, c.length ≤ 12*(t+u) + 4*n ∧
      ∀ s, ZeroOn b s → ZeroOn h s → ZeroOn l s →
        ∃ y, run c (ket s) = ket y ∧ y ∘ a = p.eval (s ∘ a) ∧ Frame a s y := by
  obtain ⟨c,hc,ec⟩ := lib.compile p a b h hb hh hab hah hbh
  obtain ⟨d,hd,ed⟩ := lib.compile q b a l ha hl hab.symm hbl hal
  obtain ⟨e,he,ee⟩ := lib.copy b a ha hab.symm
  obtain ⟨f,hf,ef⟩ := lib.copy a b hb hab
  refine ⟨c ++ d ++ e ++ f, by simp only [List.length_append]; omega, ?_⟩
  intro s sb sh sl
  obtain ⟨x₁,h₁,v₁,f₁⟩ := ec s sh
  obtain ⟨x₂,h₂,v₂,f₂⟩ := ed x₁ (f₁.zero hbl.symm sl)
  obtain ⟨x₃,h₃,v₃,f₃⟩ := ee x₂
  obtain ⟨x₄,h₄,v₄,f₄⟩ := ef x₃
  have b₁ : x₁ ∘ b = p.eval (s ∘ a) := by
    funext i
    simp only [Function.comp_apply, v₁, sb i, Bool.false_xor]
  have b₂ : x₂ ∘ b = p.eval (s ∘ a) := (f₂.read hab.symm).trans b₁
  have b₃ : x₃ ∘ b = p.eval (s ∘ a) := (f₃.read hab.symm).trans b₂
  have a₂ : ZeroOn a x₂ := by
    intro i
    rw [v₂, b₁, hqp _, f₁ (a i) (hab.symm · i)]
    exact Bool.xor_self _
  have a₃ : x₃ ∘ a = p.eval (s ∘ a) := by
    funext i
    change x₃ (a i) = _
    rw [v₃, a₂, Bool.false_xor]
    exact congrFun b₂ i
  have b₄ : ZeroOn b x₄ := by
    intro i
    rw [v₄]
    change ((x₃ ∘ b) i ^^ (x₃ ∘ a) i) = false
    rw [b₃, a₃, Bool.xor_self]
  refine ⟨x₄, ?_, (f₄.read hab).trans a₃, ?_⟩
  · rw [run_append, run_append, run_append, h₁, h₂, h₃, h₄]
  · intro k hk
    by_cases hkb : ∃ i, b i = k
    · obtain ⟨i,rfl⟩ := hkb
      rw [b₄, sb]
    · have hkb' : ∀ i, b i ≠ k := fun i h => hkb ⟨i,h⟩
      rw [f₄ k hkb', f₃ k hk, f₂ k hk, f₁ k hkb']

/-- Canonical concatenation of two finite physical registers. -/
def left (n m : ℕ) : Wires n (n+m) := fun i => finSumFinEquiv (.inl i)
def right (n m : ℕ) : Wires m (n+m) := fun i => finSumFinEquiv (.inr i)

theorem left_inj (n m : ℕ) : Function.Injective (left n m) :=
  fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)

theorem right_inj (n m : ℕ) : Function.Injective (right n m) :=
  fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)

theorem separate (n m : ℕ) : Apart (left n m) (right n m) := by
  intro i j h
  cases finSumFinEquiv.injective h

theorem bits_ext {x y : Bits (n+m)} (h : ∀ i, x (left n m i) = y (left n m i))
    (k : ∀ i, x (right n m i) = y (right n m i)) : x = y := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).surjective i
  cases j with
  | inl j => exact h j
  | inr j => exact k j

def join (x : Bits n) (y : Bits m) : Bits (n+m) :=
  (splitBits (finSumFinEquiv : Layout (n+m) n m)).symm ⟨y,x⟩

theorem join_left (x : Bits n) (y : Bits m) (i : Fin n) : join x y (left n m i) = x i := by
  rw [left, ← splitBits_active (finSumFinEquiv : Layout (n+m) n m) (join x y) i, join, Equiv.apply_symm_apply]

theorem join_right (x : Bits n) (y : Bits m) (i : Fin m) : join x y (right n m i) = y i := by
  rw [right, ← splitBits_inactive (finSumFinEquiv : Layout (n+m) n m) (join x y) i, join, Equiv.apply_symm_apply]

def zeros (t : ℕ) : Bits t := fun _ => false

def xorEval (f : Bits n → Bits m) (s : Bits (n+m)) : Bits (n+m) :=
  join (s ∘ left n m) (fun i => s (right n m i) ^^ f (s ∘ left n m) i)

theorem xorEval_left (f : Bits n → Bits m) (s : Bits (n+m)) :
    xorEval f s ∘ left n m = s ∘ left n m := funext fun _ => join_left _ _ _

theorem xor_involution (f : Bits n → Bits m) : Function.Involutive (xorEval f) := by
  intro s
  apply bits_ext
  · intro i
    exact congrFun ((xorEval_left f (xorEval f s)).trans (xorEval_left f s)) i
  · intro i
    change join _ _ (right n m i) = _
    rw [join_right, xorEval_left]
    unfold xorEval
    rw [join_right, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

def xorPerm (f : Bits n → Bits m) : Equiv.Perm (Bits (n+m)) :=
  ⟨xorEval f, xorEval f, xor_involution f, xor_involution f⟩

theorem xorPerm_join (f : Bits n → Bits m) (x : Bits n) (y : Bits m) :
    xorPerm f (join x y) = join x (fun i => y i ^^ f x i) := by
  change xorEval f (join x y) = _
  have h : join x y ∘ left n m = x := funext fun _ => join_left _ _ _
  simp only [xorEval, h, join_right]

/-- Exact action with ancillas, in the same wire order as Model.clean. -/
def Exact (c : Circuit (n+t)) (p : Equiv.Perm (Bits n)) : Prop :=
  ∀ x, run c (ket (join x (zeros t))) = ket (join (p x) (zeros t))

theorem Library.xor_circuit (lib : Library (n+m+t)) (p : Program n m t) :
    ∃ c : Circuit (n+m+t), c.length ≤ 12*t + m ∧ Exact c (xorPerm p.eval) := by
  let a := left (n+m) t ∘ left n m
  let b := left (n+m) t ∘ right n m
  let h := right (n+m) t
  have hab : Apart a b := fun i j => (left_inj _ _).ne (separate _ _ i j)
  have hah : Apart a h := fun i j => separate _ _ _ j
  have hbh : Apart b h := fun i j => separate _ _ _ j
  obtain ⟨c,hc,ec⟩ := lib.compile p a b h ((left_inj _ _).comp (right_inj _ _))
    (right_inj _ _) hab hah hbh
  refine ⟨c,hc,fun x => ?_⟩
  let s := join x (zeros t)
  have hs : ZeroOn h s := fun i => join_right x (zeros t) i
  obtain ⟨y,hy,vy,fy⟩ := ec s hs
  change run c (ket s) = _
  rw [hy]
  apply congrArg ket
  have hx : s ∘ a = x ∘ left n m := funext fun _ => join_left _ _ _
  apply bits_ext
  · intro i
    rw [join_left]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).surjective i
    cases j with
    | inl j =>
      change y (a j) = xorEval p.eval x (left n m j)
      rw [fy _ (hab.symm · j)]
      exact (congrFun hx j).trans (congrFun (xorEval_left p.eval x) j).symm
    | inr j =>
      change y (b j) = xorEval p.eval x (right n m j)
      rw [vy, hx, xorEval, join_right]
      simp only [s, b, Function.comp_apply, join_left]
  · intro i
    rw [join_right]
    exact fy.zero hbh.symm hs i

theorem Library.in_place (lib : Library (n+(n+(t+u)))) (f : Equiv.Perm (Bits n))
    (p : Program n n t) (q : Program n n u)
    (hp : ∀ x, p.eval x = f x) (hq : ∀ y, q.eval y = f.symm y) :
    ∃ c : Circuit (n+(n+(t+u))), c.length ≤ 12*(t+u) + 4*n ∧ Exact c f := by
  let a := left n (n+(t+u))
  let rest := right n (n+(t+u))
  let b := rest ∘ left n (t+u)
  let aux := rest ∘ right n (t+u)
  let h := aux ∘ left t u
  let l := aux ∘ right t u
  have hr : Function.Injective rest := right_inj _ _
  have hx : Function.Injective aux := hr.comp (right_inj _ _)
  have hb : Function.Injective b := hr.comp (left_inj _ _)
  have hh : Function.Injective h := hx.comp (left_inj _ _)
  have hl : Function.Injective l := hx.comp (right_inj _ _)
  have hs : Apart a rest := separate _ _
  have hab : Apart a b := fun i _ => hs i _
  have hah : Apart a h := fun i _ => hs i _
  have hal : Apart a l := fun i _ => hs i _
  have hbh : Apart b h := fun i _ => hr.ne (separate _ _ i _)
  have hbl : Apart b l := fun i _ => hr.ne (separate _ _ i _)
  have hqp : Function.LeftInverse q.eval p.eval := by
    intro x
    rw [hp,hq,Equiv.symm_apply_apply]
  obtain ⟨c,hc,ec⟩ := lib.move p q hqp a b h l (left_inj _ _) hb hh hl hab hah hbh hal hbl
  refine ⟨c,hc,fun x => ?_⟩
  let s := join x (zeros (n+(t+u)))
  have h₀ : ZeroOn rest s := fun i => join_right _ _ _
  obtain ⟨y,hy,vy,fy⟩ := ec s (fun i => h₀ (left _ _ i))
    (fun i => h₀ (right _ _ (left _ _ i))) (fun i => h₀ (right _ _ (right _ _ i)))
  have hxa : s ∘ a = x := funext fun i => join_left _ _ _
  rw [hxa, hp] at vy
  change run c (ket s) = _
  rw [hy]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left]
    exact congrFun vy i
  · intro i
    rw [join_right]
    exact fy.zero hs.symm h₀ i

/-- Lift a classical permutation without choosing a separate output phase. -/
def quantum (p : Equiv.Perm (Bits n)) : UnitaryOn n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p

theorem quantum_ket (p : Equiv.Perm (Bits n)) (x : Bits n) : quantum p (ket x) = ket (p x) :=
  EuclideanSpace.piLpCongrLeft_single p x 1

theorem clean_ket (x : Bits n) (t : ℕ) : clean n t (ket x) = ket (join x (zeros t)) := by
  let e : Layout (n+t) n t := finSumFinEquiv
  apply (split e).injective
  apply PiLp.ext
  intro r
  rw [show split e (clean n t (ket x)) r = _ from clean_block _ _]
  apply PiLp.ext
  intro y
  rw [split_apply]
  change _ = (EuclideanSpace.single ((splitBits e).symm ⟨zeros t,x⟩) (1:ℂ))
    ((splitBits e).symm ⟨r,y⟩)
  by_cases hr : r = zeros t
  · subst r
    rw [if_pos (show zeros t = fun _ => false from rfl)]
    simp [ket]
  · rw [if_neg (show r ≠ fun _ => false from hr)]
    simp [hr]

theorem expand (ψ : Space n) : (∑ x, ψ x • ket x) = ψ := by
  apply PiLp.ext
  intro i
  simp [ket, Pi.single_apply]

theorem Exact.action {c : Circuit (n+t)} {p : Equiv.Perm (Bits n)}
    (h : Exact c p) (ψ : Space n) :
    run c (clean n t ψ) = clean n t (quantum p ψ) := by
  conv_lhs => rw [← expand ψ]
  conv_rhs => rw [← expand ψ]
  simp only [map_sum, map_smul, quantum_ket, clean_ket, h _]

theorem Exact.reverse {c : Circuit (n+t)} {p : Equiv.Perm (Bits n)}
    (h : Exact c p) : Exact (dagger c) p.symm := by
  intro x
  have e := h (p.symm x)
  rw [Equiv.apply_symm_apply] at e
  rw [run_dagger, ← e, LinearIsometryEquiv.symm_apply_apply]

theorem Exact.cleanImplements {c : Circuit (n+t)} {p : Equiv.Perm (Bits n)}
    (h : Exact c p) (C : Submodule ℂ (Space n)) :
    CleanImplements c C ((quantum p).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by
  intro ψ _
  change ‖run c (clean n t ψ.val) - clean n t (quantum p ψ.val)‖ ≤ 0
  rw [h.action, sub_self, norm_zero]

end FourierSchur.NandCompiler

end
end

-- SK Decompose Core
section

/-! Balanced commutators in execution order, for the recursive step of A.6. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKDecompose
open Model

variable {n : ℕ}

/-- The unitary ABA⁻¹B⁻¹. -/
def comm (p : UnitaryOn n × UnitaryOn n) : UnitaryOn n :=
  p.2.symm.trans (p.1.symm.trans (p.2.trans p.1))

/-- The first pair in the list acts first, as for the circuit model. -/
def run : List (UnitaryOn n × UnitaryOn n) → UnitaryOn n
  | [] => .refl ℂ (Space n)
  | p :: l => (comm p).trans (run l)

theorem comm_apply (p : UnitaryOn n × UnitaryOn n) (x : Space n) :
    comm p x = p.1 (p.2 (p.1.symm (p.2.symm x))) := rfl

theorem run_cons (p : UnitaryOn n × UnitaryOn n) (l : List (UnitaryOn n × UnitaryOn n))
    (x : Space n) : run (p :: l) x = run l (comm p x) := rfl

end FourierSchur.SKDecompose

end
end

-- Diamond
section

/-! # Lemma A.11, with the trace norm defined by singular values

No positivity, Hermiticity or rank condition is imposed on the input operator.
An arbitrary finite reference is represented by the orthogonal sum of copies
of the system indexed by a basis of that reference.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Diamond
open ContinuousLinearMap Module InnerProductSpace Errors
open scoped Classical InnerProductSpace

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

def traceNorm (T : Op E) : ℝ :=
  ∑ i : Fin (finrank ℂ E), T.toLinearMap.singularValues i.val

def pair (X T : Op E) : ℂ := LinearMap.trace ℂ E (X.toLinearMap.comp T.toLinearMap)

theorem traceNorm_nonneg (T : Op E) : 0 ≤ traceNorm T := by
  exact Finset.sum_nonneg fun i _ => T.toLinearMap.singularValues_nonneg i.val

theorem traceNorm_zero : traceNorm (0 : Op E) = 0 := by
  change (∑ i : Fin (finrank ℂ E), (0 : E →ₗ[ℂ] E).singularValues i.val) = 0
  simp

def right (T : Op E) : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E :=
  T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

theorem gram (T : Op E) (i j : Fin (finrank ℂ E)) :
    ⟪T (right T i), T (right T j)⟫_ℂ =
      ((T.toLinearMap.singularValues j.val : ℂ) ^ 2) * (if i = j then 1 else 0) := by
  let t := T.toLinearMap
  have he : (LinearMap.adjoint t ∘ₗ t) (right T j) =
      ((t.singularValues j.val : ℂ)^2) • right T j := by
    rw [← Complex.ofReal_pow,t.sq_singularValues_fin rfl j]
    exact t.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl j
  change ⟪t (right T i), t (right T j)⟫_ℂ = _
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, he, inner_smul_right,
    orthonormal_iff_ite.mp (right T).orthonormal]

theorem norm_right (T : Op E) (i : Fin (finrank ℂ E)) :
    ‖T (right T i)‖ = T.toLinearMap.singularValues i.val := by
  apply (sq_eq_sq₀ (norm_nonneg _) (T.toLinearMap.singularValues_nonneg i.val)).mp
  have hi := gram T i i
  rw [inner_self_eq_norm_sq_to_K, if_pos rfl, mul_one] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_pow]
  exact hi

theorem pair_le (X T : Op E) : ‖pair X T‖ ≤ ‖X‖ * traceNorm T := by
  rw [pair,LinearMap.trace_eq_sum_inner _ (right T),traceNorm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖⟪right T i, X (T (right T i))⟫_ℂ‖ ≤ _
  apply (norm_inner_le_norm _ _).trans
  rw [(right T).orthonormal.norm_eq_one,one_mul,← norm_right]
  exact X.le_opNorm _

def left (T : Op E) (i : Fin (finrank ℂ E)) : E :=
  (‖T (right T i)‖ : ℂ)⁻¹ • T (right T i)

theorem left_norm (T : Op E) (i : Fin (finrank ℂ E)) : ‖left T i‖ ≤ 1 := by
  rw [left,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact inv_mul_le_one

theorem left_orth (T : Op E) (i j : Fin (finrank ℂ E)) (h : i ≠ j) :
    ⟪left T i, left T j⟫_ℂ = 0 := by
  rw [left,left,inner_smul_left,inner_smul_right,gram,if_neg h,mul_zero,mul_zero,mul_zero]

theorem left_inner (T : Op E) (i : Fin (finrank ℂ E)) :
    ⟪left T i, T (right T i)⟫_ℂ = (T.toLinearMap.singularValues i.val : ℂ) := by
  rw [left, inner_smul_left, inner_self_eq_norm_sq_to_K, ← norm_right]
  simp only [map_inv₀, Complex.conj_ofReal, sq]
  by_cases h : (‖T (right T i)‖ : ℂ) = 0
  · simp [h]
  · exact inv_mul_cancel_left₀ h _

def polar (T : Op E) : Op E :=
  ((right T).toBasis.constr ℂ (left T)).toContinuousLinearMap

theorem polar_apply (T : Op E) (i : Fin (finrank ℂ E)) :
    polar T (right T i) = left T i := by
  exact (right T).toBasis.constr_basis ℂ (left T) i

omit [FiniteDimensional ℂ E] in
theorem pythagoras {I : Type*} [Fintype I] (x : I → E)
    (h : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) : ‖∑ i, x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i,inner_self_eq_norm_sq]
  · exact fun j _ hj => h i j hj.symm
  · simp

theorem polar_contracts (T : Op E) : ‖polar T‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have he : polar T x = ∑ i, ⟪right T i,x⟫_ℂ • left T i := by
    conv_lhs => rw [← (right T).sum_repr' x]
    simp only [map_sum,map_smul,polar_apply]
  rw [he,pythagoras, ← (right T).sum_sq_norm_inner_right x]
  · apply Finset.sum_le_sum
    intro i _
    rw [norm_smul]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (left_norm T i) (norm_nonneg _)).trans_eq (mul_one _)) 2
  · intro i j hij
    rw [inner_smul_left,inner_smul_right,left_orth T i j hij,mul_zero,mul_zero]

theorem polar_pair (T : Op E) : pair (adjoint (polar T)) T = (traceNorm T : ℂ) := by
  rw [pair,LinearMap.trace_eq_sum_inner _ (right T),traceNorm,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪right T i, adjoint (polar T) (T (right T i))⟫_ℂ = _
  rw [adjoint_inner_right,polar_apply,left_inner]

theorem dual_witness (T : Op E) : ∃ X : Op E, ‖X‖ ≤ 1 ∧ ‖pair X T‖ = traceNorm T := by
  refine ⟨adjoint (polar T), (adjoint.norm_map _).trans_le (polar_contracts T), ?_⟩
  rw [polar_pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (traceNorm_nonneg _)]

theorem traceNorm_dual (T : Op E) :
    traceNorm T = sSup {d : ℝ | ∃ X : Op E, ‖X‖ ≤ 1 ∧ d = ‖pair X T‖} := by
  obtain ⟨X,hX,h⟩ := dual_witness T
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨X,hX,h.symm⟩,?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact (pair_le Y T).trans
    ((mul_le_mul_of_nonneg_right hY (traceNorm_nonneg T)).trans_eq (one_mul _))

section Channel

def push (U : E →L[ℂ] F) (T : Op E) : Op F := U.comp (T.comp (adjoint U))

theorem pair_push (U : E →L[ℂ] F) (T : Op E) (X : Op F) :
    pair X (push U T) = pair (pull U X) T := by
  exact LinearMap.trace_comp_comm' (adjoint U).toLinearMap
    (X.toLinearMap.comp (U.toLinearMap.comp T.toLinearMap))

omit [FiniteDimensional ℂ E] in
theorem pair_sub (X S T : Op E) : pair X (S - T) = pair X S - pair X T := by
  rw [pair, toLinearMap_sub, LinearMap.comp_sub, map_sub]
  rfl

omit [FiniteDimensional ℂ E] in
theorem sub_pair (X Y T : Op E) : pair (X - Y) T = pair X T - pair Y T := by
  rw [pair, toLinearMap_sub, LinearMap.sub_comp, map_sub]
  rfl

theorem pair_push_sub (U V : E →L[ℂ] F) (T : Op E) (X : Op F) :
    pair X (push U T - push V T) = pair (pull U X - pull V X) T := by
  rw [pair_sub, pair_push, pair_push, sub_pair]

theorem push_sub_le (U V : E →L[ℂ] F) (T : Op E) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
    traceNorm (push U T - push V T) ≤ 2 * ‖U - V‖ * traceNorm T := by
  obtain ⟨X,hX,h⟩ := dual_witness (push U T - push V T)
  rw [← h,pair_push_sub]
  exact (pair_le _ _).trans
    (mul_le_mul_of_nonneg_right (pull_error U V X hu hv hX) (traceNorm_nonneg T))

variable {ι : Type*} [Fintype ι]

def amplified (ι : Type*) [Fintype ι] (u : E →L[ℂ] F) :
    Register ι E →L[ℂ] Register ι F := block (fun _ : ι => u)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem amplified_le (u : E →L[ℂ] F) : ‖amplified ι u‖ ≤ ‖u‖ := by
  exact (block_norm_le_iff (fun _ : ι => u) (norm_nonneg _)).mpr fun _ => le_rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem amplified_sub (u v : E →L[ℂ] F) :
    amplified ι u - amplified ι v = amplified ι (u - v) := by
  exact block_sub _ _

set_option maxHeartbeats 1000000 in
/-- Lemma A.11, before taking the supremum. The input is an arbitrary
complex matrix on the joint reference and system space. -/
theorem reference_error (u v : E →ₗᵢ[ℂ] F) {δ : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ)
    (T : Op (Register ι E)) :
    traceNorm (push (amplified ι u.toContinuousLinearMap) T -
      push (amplified ι v.toContinuousLinearMap) T) ≤ 2 * δ * traceNorm T := by
  have hu := (amplified_le (ι := ι) u.toContinuousLinearMap).trans u.norm_toContinuousLinearMap_le
  have hv := (amplified_le (ι := ι) v.toContinuousLinearMap).trans v.norm_toContinuousLinearMap_le
  refine (push_sub_le _ _ T hu hv).trans ?_
  rw [amplified_sub]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((amplified_le (ι := ι) _).trans h) (by norm_num)) (traceNorm_nonneg T)

/-- Standard diamond distance between the two channels induced by U and V,
with a supremum over all finite reference dimensions and the trace unit ball. -/
def diamond (u v : E →L[ℂ] F) : ℝ :=
  sSup {d : ℝ | ∃ (r : ℕ) (T : Op (Register (Fin r) E)), traceNorm T ≤ 1 ∧
    d = traceNorm (push (amplified (Fin r) u) T - push (amplified (Fin r) v) T)}

/-- Lemma A.11, diamond norm in the Schrödinger picture. -/
theorem induced_channel_error (u v : E →ₗᵢ[ℂ] F) {δ : ℝ}
    (h : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ δ) :
    diamond u.toContinuousLinearMap v.toContinuousLinearMap ≤ 2 * δ := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  apply csSup_le
  · exact ⟨_, 1, 0, (traceNorm_zero.trans_le zero_le_one), rfl⟩
  · rintro _ ⟨r,T,hT,rfl⟩
    exact (reference_error u v h T).trans
      ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq (mul_one _))

end Channel
theorem pair_rankOne (X : Op E) (x y : E) :
    pair X (rankOne ℂ x y) = ⟪y, X x⟫_ℂ := by
  rw [pair, ← toLinearMap_comp, comp_rankOne, trace_rankOne]

theorem traceNorm_rankOne_le (x y : E) : traceNorm (rankOne ℂ x y) ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨X,hX,h⟩ := dual_witness (rankOne ℂ x y)
  rw [← h,pair_rankOne,mul_comm]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (X.le_of_opNorm_le hX x).trans_eq (one_mul _)

theorem opNorm_le_dual (X : Op E) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ T : Op E, traceNorm T ≤ 1 → ‖pair X T‖ ≤ d) : ‖X‖ ≤ d := by
  apply opNorm_le_of_unit_norm hd
  intro x hx
  let y := (‖X x‖ : ℂ)⁻¹ • X x
  have hy : ‖y‖ ≤ 1 := by
    dsimp only [y]
    rw [norm_smul, norm_inv, Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact inv_mul_le_one
  have he := h (rankOne ℂ x y) ((traceNorm_rankOne_le x y).trans (by rw [hx,one_mul]; exact hy))
  rw [pair_rankOne] at he
  have hi : ⟪y, X x⟫_ℂ = (‖X x‖ : ℂ) := by
    dsimp only [y]
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K]
    simp only [map_inv₀,Complex.conj_ofReal,sq]
    by_cases hn : (‖X x‖ : ℂ) = 0
    · simp [hn]
    · exact inv_mul_cancel_left₀ hn _
  rw [hi,Complex.norm_real,Real.norm_eq_abs,abs_norm] at he
  exact he

end FourierSchur.Diamond

end
end
