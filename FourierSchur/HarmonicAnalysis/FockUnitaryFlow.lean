import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Perm.Basic
import Mathlib.GroupTheory.Perm.Basic
import FourierSchur.Interactions.CollectiveOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import FourierSchur.Foundations.Encodings
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FourierSchur.Foundations.MatrixMultiplication
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Complex.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.l2Space

-- Fock Unitary Flow
section

/-! # Lemma 7.4. From global vector solutions to unitary flows

The generator acts on the invariant normed domain and need not be
bounded in its norm. Conservation of the norm gives uniqueness there,
and time translation yields the group law. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped InnerProductSpace
namespace FourierSchur.FockUnitary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]

structure Flow (A : Module.End ℂ E) where
  U : ℝ → E ≃ₗᵢ[ℂ] E
  zero : ∀ x, U 0 x = x
  add : ∀ s t x, U (s+t) x = U s (U t x)
  deriv : ∀ x t, HasDerivAt (fun s => U s x) (U t (A x)) t
  commute : ∀ t x, A (U t x) = U t (A x)

variable {A : Module.End ℂ E} {f g : ℝ → E}

theorem solution_norm (hs : ∀ x y, ⟪A x,y⟫_ℂ = -⟪x,A y⟫_ℂ)
    (hf : ∀ t, HasDerivAt f (A (f t)) t) (t : ℝ) :
    ‖f t‖ = ‖f 0‖ := by
  have h (s : ℝ) : HasDerivAt (fun u => ⟪f u,f u⟫_ℂ) 0 s := by
    have h' := HasDerivAt.inner ℂ (hf s) (hf s)
    rwa [hs,add_neg_cancel] at h'
  have e : ⟪f t,f t⟫_ℂ = ⟪f 0,f 0⟫_ℂ :=
    isOpen_univ.is_const_of_deriv_eq_zero (f:=fun s => ⟪f s,f s⟫_ℂ)
      isPreconnected_univ (fun s _ => (h s).differentiableAt.differentiableWithinAt)
      (fun s _ => (h s).deriv) (Set.mem_univ t) (Set.mem_univ 0)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),e,inner_self_eq_norm_sq]

theorem solution_unique (hs : ∀ x y, ⟪A x,y⟫_ℂ = -⟪x,A y⟫_ℂ)
    (hf : ∀ t, HasDerivAt f (A (f t)) t) (hg : ∀ t, HasDerivAt g (A (g t)) t)
    (h₀ : f 0 = g 0) : f = g := by
  have h (t : ℝ) : HasDerivAt (fun s => f s - g s) (A (f t - g t)) t := by
    rw [map_sub]
    exact (hf t).sub (hg t)
  funext t
  apply sub_eq_zero.mp
  exact norm_eq_zero.mp (by simpa only [h₀,sub_self,norm_zero] using solution_norm hs h t)

theorem solution_shift (hf : ∀ t, HasDerivAt f (A (f t)) t) (s t : ℝ) :
    HasDerivAt (fun u => f (u+t)) (A (f (s+t))) s := by
  simpa only [Function.comp_def,one_smul] using!
    (hf (s+t)).scomp s ((hasDerivAt_id' s).add_const t)

variable [IsScalarTower ℝ ℂ E]

theorem commute_of_add (U : ℝ → E ≃ₗᵢ[ℂ] E) (hz : ∀ x, U 0 x = x)
    (ha : ∀ s t x, U (s+t) x = U s (U t x))
    (hd : ∀ x t, HasDerivAt (fun s => U s x) (A (U t x)) t)
    (t : ℝ) (x : E) : A (U t x) = U t (A x) := by
  have h : HasDerivAt (fun s => U t (U s x)) (U t (A x)) 0 := by
    have h₀ := hd x 0
    rw [hz] at h₀
    exact ((U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 h₀
  have he : (fun s => U t (U s x)) = (fun s => U s (U t x)) := by
    funext s
    rw [← ha,← ha,add_comm]
  rw [he] at h
  have h' := hd (U t x) 0
  rw [hz] at h'
  exact h'.unique h

/-- Assemble solutions on the invariant domain, where the operator is
    defined everywhere but is not assumed to be continuous. -/
def solve (A : Module.End ℂ E) (hs : ∀ x y, ⟪A x,y⟫_ℂ = -⟪x,A y⟫_ℂ)
    (h : ∀ x, ∃ f : ℝ → E, f 0 = x ∧ ∀ t, HasDerivAt f (A (f t)) t) : Flow A := by
  let v (x : E) := (h x).choose
  have hz (x : E) : v x 0 = x := (h x).choose_spec.1
  have hd (x : E) : ∀ t, HasDerivAt (v x) (A (v x t)) t := (h x).choose_spec.2
  have hadd (x y : E) : v (x+y) = fun t => v x t + v y t := by
    apply solution_unique hs (hd _)
    · intro t
      rw [map_add]
      exact (hd x t).add (hd y t)
    · simp only [hz]
  have hsmul (c : ℂ) (x : E) : v (c • x) = fun t => c • v x t := by
    apply solution_unique hs (hd _)
    · intro t
      rw [map_smul]
      exact (hd x t).const_smul c
    · simp only [hz]
  have ha (s t : ℝ) (x : E) : v x (s+t) = v (v x t) s := by
    exact congrFun (solution_unique hs (fun u => solution_shift (hd x) u t) (hd (v x t))
      (by simp only [zero_add,hz])) s
  let U : ℝ → E ≃ₗᵢ[ℂ] E := fun t => {
    toFun := fun x => v x t
    invFun := fun x => v x (-t)
    map_add' := fun x y => congrFun (hadd x y) t
    map_smul' := fun c x => congrFun (hsmul c x) t
    left_inv := fun x => by dsimp only; rw [← ha,neg_add_cancel,hz]
    right_inv := fun x => by dsimp only; rw [← ha,add_neg_cancel,hz]
    norm_map' := fun x => (solution_norm hs (hd x) t).trans (congrArg (fun y : E => ‖y‖) (hz x)) }
  have hc := commute_of_add (A := A) U hz ha hd
  exact ⟨U,hz,ha,fun x t => (hd x t).congr_deriv (hc t x),hc⟩

end FourierSchur.FockUnitary

end
end

-- Fock Unitary Base
section

/-! # Section 7.2. Occupation filtrations for first-order Fock generators -/
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.FockUnitary

structure Family (D : Type) [NormedAddCommGroup D] [InnerProductSpace ℂ D] where
  level : ℕ → Submodule ℂ D
  mono : Monotone level
  covers : ∀ x : D, ∃ n, x ∈ level n

namespace Family
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)

structure Ready (A : Module.End ℂ D) : Prop where
  adjoint : ∃ B : Module.End ℂ D, ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,B y⟫_ℂ
  growth : ∃ C : ℝ, 1 ≤ C ∧ ∀ n (x : D), x ∈ F.level n →
    A x ∈ F.level (n+1) ∧ ‖A x‖ ≤ C * Real.sqrt ((n:ℝ)+1) * ‖x‖

def poly : Subalgebra ℂ (Module.End ℂ D) := Algebra.adjoin ℂ {A | F.Ready A}

variable {F}

theorem Ready.mem {A : Module.End ℂ D} (h : F.Ready A) : A ∈ F.poly :=
  Algebra.subset_adjoin (s := {a | F.Ready a}) h

def Ready.op {A : Module.End ℂ D} (h : F.Ready A) : F.poly := ⟨A,h.mem⟩

theorem Ready.smul {A : Module.End ℂ D} (h : F.Ready A) (z : ℂ) : F.Ready (z • A) := by
  obtain ⟨B,hB⟩ := h.adjoint
  obtain ⟨C,hC,g⟩ := h.growth
  refine ⟨⟨star z • B,?_⟩,max 1 ‖z‖ * C,one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC,?_⟩
  · intro x y
    simp only [LinearMap.smul_apply,inner_smul_left,inner_smul_right,hB]
    rfl
  · intro n x hx
    obtain ⟨hm,hn⟩ := g n x hx
    rw [LinearMap.smul_apply]
    refine ⟨(F.level _).smul_mem _ hm,?_⟩
    rw [norm_smul,mul_assoc _ C,mul_assoc _ (C * _)]
    exact mul_le_mul (le_max_right _ _) hn (norm_nonneg _) (by positivity)

end Family
end FourierSchur.FockUnitary

end
end

-- Fock Unitary Series
section

/-! # Lemma 7.4. Analytic vectors with square-root factorial growth

The differentiated power series converges normally on every bounded real
time interval. All estimates are also valid after restriction of scalars
from an arbitrary complex Banach space. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.FockUnitary
open Set Filter

theorem factorial_bound (n k : ℕ) :
    (n+k).factorial ≤ 2^(n+k)*n.factorial*k.factorial := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

theorem factorial_sqrt_bound (n k : ℕ) :
    Real.sqrt ((n+k).factorial) ≤ (2:ℝ)^(n+k) * Real.sqrt n.factorial * Real.sqrt k.factorial := by
  have h : ((n+k).factorial : ℝ) ≤ 2^(n+k)*n.factorial*k.factorial := by
    exact_mod_cast factorial_bound n k
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)] at h'
  refine h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  exact Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ (by norm_num)))

def major (b : ℝ) := ∑' k : ℕ, (2*b)^k / Real.sqrt k.factorial

theorem major_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ major b :=
  tsum_nonneg fun _ => by positivity

theorem major_summable {b : ℝ} (hb : 0 ≤ b) :
    Summable (fun k : ℕ => (2*b)^k / Real.sqrt k.factorial) := by
  apply summable_of_ratio_norm_eventually_le (r:=(1:ℝ)/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*b)^2)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (4*b)^2 ≤ (k:ℝ) + 1 := by
    have : (N:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hh : 4*b ≤ Real.sqrt ((k:ℝ)+1) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact hk'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    Real.sqrt_mul (by positivity),pow_succ]
  have hs : 0 < Real.sqrt (k.factorial:ℝ) := by positivity
  have ht : 0 < Real.sqrt ((k:ℝ)+1) := by positivity
  rw [div_le_iff₀ (mul_pos ht hs)]
  calc
    _ ≤ (2*b)^k * (Real.sqrt ((k:ℝ)+1) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℕ → E} {n : ℕ} {C R : ℝ}

def term (t : ℝ) (v : ℕ → E) (k : ℕ) : E := (t^k / k.factorial : ℝ) • v k

theorem term_bound (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial)
    {t T : ℝ} (ht : |t| ≤ T) (k : ℕ) :
    ‖term t v k‖ ≤ C * 2^n * Real.sqrt n.factorial *
      ((2*(T*R))^k / Real.sqrt k.factorial) := by
  rw [term,norm_smul,Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ k.factorial by positivity)]
  have hs : 0 < Real.sqrt (k.factorial:ℝ) := by positivity
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  refine (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht k)
    (Nat.cast_nonneg k.factorial)) ((hv k).trans
      (mul_le_mul_of_nonneg_left (factorial_sqrt_bound n k) (by positivity))) (norm_nonneg _)
        (by positivity)).trans_eq ?_
  conv_lhs =>
    arg 1
    arg 2
    rw [← Real.sq_sqrt (Nat.cast_nonneg k.factorial)]
  rw [pow_add,mul_pow,mul_pow]
  field_simp

theorem summable_norm_terms (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial) (t : ℝ) :
    Summable (fun k => ‖term t v k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound hC hR hv (le_refl |t|))
    ((major_summable (b:=|t| * R) (by positivity)).mul_left (C * 2^n * Real.sqrt n.factorial))

variable [CompleteSpace E]

theorem summable_terms (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial) (t : ℝ) :
    Summable (term t v) :=
  Summable.of_norm_bounded ((major_summable (b:=|t| * R) (by positivity)).mul_left
    (C * 2^n * Real.sqrt n.factorial)) (term_bound hC hR hv (le_refl |t|))

omit [CompleteSpace E] in
theorem norm_series (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial) (t : ℝ) :
    ‖∑' k, term t v k‖ ≤ C * (2:ℝ)^n * Real.sqrt n.factorial * major (|t| * R) := by
  have h := summable_norm_terms hC hR hv t
  have hm := major_summable (b:=|t| * R) (by positivity)
  refine (norm_tsum_le_tsum_norm h).trans ?_
  rw [major,← hm.tsum_mul_left]
  exact h.tsum_le_tsum (term_bound hC hR hv (le_refl |t|)) (hm.mul_left _)

omit [CompleteSpace E] in
theorem term_succ_hasDerivAt (v : ℕ → E) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => term s v (k+1)) (term t (fun j => v (j+1)) k) t := by
  have h := ((hasDerivAt_pow (k+1) t).div_const (k+1).factorial).smul_const (v (k+1))
  have he : ((k+1:ℕ) : ℝ) * t^(k+1-1) / (k+1).factorial = t^k / k.factorial := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
    field_simp
  rw [he] at h
  exact h

theorem derivative_terms (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hv : ∀ k, ‖v k‖ ≤ C * R^k * Real.sqrt (n+k).factorial) (t : ℝ) :
    HasDerivAt (fun s => ∑' k, term s v k) (∑' k, term t (fun j => v (j+1)) k) t := by
  let T := |t|+1
  have ht : t ∈ Ioo (-T) T := abs_lt.mp (by unfold T; linarith)
  have hT : 0 ≤ T := by unfold T; positivity
  have hc : 1 ≤ C*R := one_le_mul_of_one_le_of_one_le hC hR
  have hw (k : ℕ) : ‖v (k+1)‖ ≤ C*R * R^k * Real.sqrt (n+1+k).factorial := by
    refine (hv (k+1)).trans_eq ?_
    rw [pow_succ',← mul_assoc,show n+(k+1) = n+1+k by omega]
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun k s => term s v (k+1)) (g' := fun k s => term s (fun j => v (j+1)) k)
    ((major_summable (b:=T*R) (by positivity)).mul_left (C*R*2^(n+1)*Real.sqrt (n+1).factorial))
    isOpen_Ioo isPreconnected_Ioo (fun k s _ => term_succ_hasDerivAt v k s)
    (fun k s hs => term_bound (v:=fun j => v (j+1)) hc hR hw (abs_lt.mpr hs).le k)
    ht ((summable_nat_add_iff 1).mpr (summable_terms hC hR hv t)) ht
  apply (hd.const_add (v 0)).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    dsimp only
    rw [(summable_terms hC hR hv s).tsum_eq_zero_add]
    simp only [term,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]

end FourierSchur.FockUnitary

end
end

-- Haar Distance
section

/-! # Permutation length and the cost of reconnecting two edges. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder

open Equiv.Perm
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev OrbitOf (p : Equiv.Perm V) := Quotient (SameCycle.setoid p)

def orbit (p : Equiv.Perm V) (x : V) : OrbitOf p := Quotient.mk _ x

/-- Fixed points each contribute one cycle. -/
def distance (p : Equiv.Perm V) : ℕ := Fintype.card V - Nat.card (OrbitOf p)

omit [DecidableEq V] in
theorem distance_bound (p : Equiv.Perm V) : distance p ≤ Fintype.card V := Nat.sub_le _ _

omit [DecidableEq V] in
theorem distance_one : distance (1 : Equiv.Perm V) = 0 := by
  have h : Function.Injective (orbit (1 : Equiv.Perm V)) := by
    intro x y h
    exact sameCycle_one.mp (Quotient.exact h)
  apply Nat.sub_eq_zero_of_le
  simpa only [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ h

omit [DecidableEq V] in
theorem distance_inv (p : Equiv.Perm V) : distance p⁻¹ = distance p := by
  have he : SameCycle.setoid p⁻¹ = SameCycle.setoid p := by
    ext x y
    exact sameCycle_inv
  unfold distance OrbitOf
  rw [he]

omit [DecidableEq V] in
theorem invariant_of_step {β : Type*} (p : Equiv.Perm V) (f : V → β)
    (h : ∀ x, f (p x) = f x) {x y : V} (hxy : SameCycle p x y) : f x = f y := by
  obtain ⟨n,rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, h, ih.symm]

/-- Reconnecting the outgoing edges of i and j adds at most one loop.
After identifying their two new cycles, every old cycle maps into one class. -/
theorem reconnect (p : Equiv.Perm V) (i j : V) :
    Nat.card (OrbitOf (p * Equiv.swap i j)) ≤ Nat.card (OrbitOf p) + 1 := by
  classical
  let q := p * Equiv.swap i j
  let f : V → OrbitOf q := fun x =>
    if orbit q x = orbit q j then orbit q i else orbit q x
  have hq (x : V) : orbit q (q x) = orbit q x :=
    Quotient.sound (SameCycle.refl q x).apply_left
  have hf (x : V) : f (q x) = f x := by simp only [f, hq]
  have hsame : f i = f j := by simp [f]
  have hp (x : V) : f (p x) = f x := by
    by_cases hxi : x = i
    · subst x
      rw [show p i = q j by simp [q], hf, hsame]
    by_cases hxj : x = j
    · subst x
      rw [show p j = q i by simp [q], hf, hsame]
    rw [show p x = q x by simp [q, Equiv.swap_apply_of_ne_of_ne hxi hxj], hf]
  let g : OrbitOf p → OrbitOf q :=
    Quotient.lift f (fun _ _ hxy => invariant_of_step p f hp hxy)
  let cover : Option (OrbitOf p) → OrbitOf q :=
    fun o => o.elim (orbit q j) g
  have hs : Function.Surjective cover := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    by_cases hx : orbit q x = orbit q j
    · exact ⟨none, hx.symm⟩
    · exact ⟨some (orbit p x), show f x = orbit q x from if_neg hx⟩
  letI : Fintype (OrbitOf p) := Fintype.ofFinite _
  have h := Nat.card_le_card_of_surjective _ hs
  rw [Nat.card_eq_fintype_card (α := Option (OrbitOf p)), Fintype.card_option,
    ← Nat.card_eq_fintype_card] at h
  exact h

theorem distance_step (p : Equiv.Perm V) (i j : V) :
    distance p ≤ distance (p * Equiv.swap i j) + 1 := by
  have h := reconnect p i j
  unfold distance
  omega

end FourierSchur.HaarOrder

end
end

-- Haar Order
section

/-!
# The cost of putting noncommuting data entries in cycle order (H.2)

Swapping adjacent factors can only shorten a cycle, since different
test blocks have disjoint supports. Each shorter product is evaluated
over the original set of assignments, including the newly free index.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder
open Finset

variable {V I E : Type*}

section Sorting

/-- Move a specified occurrence to the front by adjacent exchanges. -/
theorem promote (f : List V → ℝ) (C : ℝ) (W : List V)
    (hstep : ∀ (P : List V) i j Q, (P ++ i :: j :: Q).Perm W →
      f (P ++ i :: j :: Q) ≤ f (P ++ j :: i :: Q) + C)
    (P L : List V) (j : V) (Q : List V) (hw : (P ++ L ++ j :: Q).Perm W) :
    f (P ++ L ++ j :: Q) ≤ f (P ++ j :: (L ++ Q)) + L.length * C := by
  induction L generalizing P with
  | nil => simp
  | cons x L ih =>
    have heq : (P ++ [x] ++ L ++ j :: Q).Perm W := by simpa using hw
    have hmov := ih (P ++ [x]) heq
    simp only [List.append_assoc, List.nil_append, List.cons_append] at hmov
    have hmid : (P ++ x :: j :: (L ++ Q)).Perm W := by
      apply List.Perm.trans _ hw
      simp only [List.append_assoc, List.cons_append]
      exact ((List.perm_middle.symm).cons x).append_left _
    have hs := hstep P x j (L ++ Q) hmid
    simp only [List.append_assoc, List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- A quadratic budget suffices to reach any desired order. The local
hypothesis need only hold on permutations of the original word. -/
theorem sort_cost (f : List V → ℝ) {C : ℝ} (hC : 0 ≤ C) (W : List V)
    (hstep : ∀ (P : List V) i j Q, (P ++ i :: j :: Q).Perm W →
      f (P ++ i :: j :: Q) ≤ f (P ++ j :: i :: Q) + C)
    (P u v : List V) (h : u.Perm v) (hw : (P ++ u).Perm W) :
    f (P ++ u) ≤ f (P ++ v) + (v.length : ℝ)^2 * C := by
  induction v generalizing P u with
  | nil =>
    have hu : u = [] := List.perm_nil.mp h
    simp [hu]
  | cons j v ih =>
    obtain ⟨L,Q,rfl⟩ := List.append_of_mem (h.mem_iff.mpr List.mem_cons_self)
    have ht : (L ++ Q).Perm v := (List.perm_middle.symm.trans h).cons_inv
    have hmov := promote f C W hstep P L j Q (by simpa using hw)
    rw [List.append_assoc] at hmov
    have hw' : (P ++ [j] ++ (L ++ Q)).Perm W := by
      simp only [List.append_assoc, List.singleton_append]
      exact ((List.perm_middle.symm).append_left P).trans hw
    have htail := ih (P ++ [j]) (L ++ Q) ht hw'
    simp only [List.append_assoc, List.singleton_append] at htail
    have hlen : (L.length : ℝ) ≤ v.length := by
      exact_mod_cast (show L.length ≤ v.length from
        by rw [← ht.length_eq, List.length_append]; omega)
    have hpos : 0 ≤ (v.length : ℝ) := by positivity
    have he : (L.length : ℝ) + (v.length : ℝ)^2 ≤ (v.length + 1 : ℝ)^2 := by nlinarith
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right he hC]

end Sorting

section Tours
variable [DecidableEq V] [Fintype V] [Fintype I] [Ring E]

abbrev Blocks (V I E : Type*) := V → V → I → I → E

def term (A : Blocks V I E) (p : Equiv.Perm V) (z : V → I) (i : V) : E :=
  A i (p i) (z i) (z (p i))

def product (A : Blocks V I E) (p : Equiv.Perm V) (z : V → I) (l : List V) : E :=
  (l.map (term A p z)).prod

def tour (A : Blocks V I E) (p : Equiv.Perm V) (l : List V) : E :=
  ∑ z, product A p z l

def Valid (p : Equiv.Perm V) (l : List V) : Prop :=
  l.Nodup ∧ ∀ x, x ∉ l → p x = x

omit [DecidableEq V] [Fintype V] in
theorem Valid.perm (p : Equiv.Perm V) {l l' : List V} (h : Valid p l)
    (hl : l'.Perm l) : Valid p l' :=
  ⟨hl.symm.nodup h.1, fun x hx => h.2 x (fun h' => hx (hl.mem_iff.mpr h'))⟩

def splice (p : Equiv.Perm V) (i j : V) : Equiv.Perm V := p * Equiv.swap i j

/-- Conditional exchange law. Entries of different words have no correction.
For one word, blocks with disjoint sets of endpoint letters only interact on
the two possible matches of adjacent cycle edges. -/
def Exchange (A : Blocks V I E) (same : V → V → Prop) [DecidableRel same] : Prop :=
  ∀ (p : Equiv.Perm V) z i j, i ≠ j →
    term A p z i * term A p z j =
      term A p z j * term A p z i +
      (if same i j ∧ p j = i then term A (splice p i j) z j else 0) -
      (if same j i ∧ p i = j then term A (splice p i j) z i else 0)

omit [Fintype V] [Fintype I] in
theorem splice_away (A : Blocks V I E) (p : Equiv.Perm V)
    (z : V → I) (i j : V) (L : List V) (hi : i ∉ L) (hj : j ∉ L) :
    product A (splice p i j) z L = product A p z L := by
  unfold product
  congr 1
  apply List.map_congr_left
  intro x hx
  have hxi : x ≠ i := fun h => hi (h ▸ hx)
  have hxj : x ≠ j := fun h => hj (h ▸ hx)
  simp [term, splice, Equiv.swap_apply_of_ne_of_ne hxi hxj]

omit [DecidableEq V] [Fintype V] in
theorem distinct {P Q : List V} {i j : V} (h : (P ++ i :: j :: Q).Nodup) :
    i ≠ j ∧ i ∉ P ∧ i ∉ Q ∧ j ∉ P ∧ j ∉ Q := by
  obtain ⟨_, htail, hd⟩ := List.nodup_append.mp h
  simp only [List.nodup_cons, List.mem_cons, not_or] at htail
  exact ⟨htail.1.1, fun hx => hd i hx i (by simp) rfl, htail.1.2,
    fun hx => hd j hx j (by simp) rfl, htail.2.1⟩

theorem tour_exchange {A : Blocks V I E} {same : V → V → Prop} [DecidableRel same]
    (h : Exchange A same) (p : Equiv.Perm V) (P : List V) (i j : V) (Q : List V)
    (hn : (P ++ i :: j :: Q).Nodup) :
    tour A p (P ++ i :: j :: Q) = tour A p (P ++ j :: i :: Q) +
      (if same i j ∧ p j = i then tour A (splice p i j) (P ++ j :: Q) else 0) -
      (if same j i ∧ p i = j then tour A (splice p i j) (P ++ i :: Q) else 0) := by
  obtain ⟨hne, hip, hiq, hjp, hjq⟩ := distinct hn
  have hp (z : V → I) := splice_away A p z i j P hip hjp
  have hq (z : V → I) := splice_away A p z i j Q hiq hjq
  unfold tour
  rw [ite_sum_zero, ite_sum_zero, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  simp only [product] at *
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hp, hq]
  rw [← mul_assoc (term A p z i), h p z i j hne]
  simp only [add_mul, sub_mul, mul_add, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero, mul_assoc]

end Tours

section Reordering
variable [DecidableEq V]
theorem remove_first {p : Equiv.Perm V} {P Q : List V} {i j : V}
    (h : Valid p (P ++ i :: j :: Q)) (hp : p j = i) :
    Valid (splice p i j) (P ++ j :: Q) := by
  constructor
  · exact ((List.Sublist.cons i (List.Sublist.refl (j :: Q))).append_left P).nodup h.1
  intro x hx
  have hxj : x ≠ j := by
    rintro rfl
    exact hx (by simp)
  by_cases hxi : x = i
  · subst x
    simp [splice, hp]
  · have hx' : x ∉ P ++ i :: j :: Q := by
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      simp only [hxi, false_or]
      exact hx
    simpa only [splice, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxi hxj]
      using h.2 x hx'

theorem remove_second {p : Equiv.Perm V} {P Q : List V} {i j : V}
    (h : Valid p (P ++ i :: j :: Q)) (hp : p i = j) :
    Valid (splice p i j) (P ++ i :: Q) := by
  have h' : Valid p (P ++ j :: i :: Q) :=
    Valid.perm p h ((List.Perm.swap i j Q).append_left P)
  simpa only [splice, Equiv.swap_comm j i] using remove_first h' hp

variable [Fintype V] [Fintype I] [NormedRing E]

theorem adjacent_bound {A : Blocks V I E} {same : V → V → Prop} [DecidableRel same]
    (h : Exchange A same) (p : Equiv.Perm V) (P : List V) (i j : V) (Q : List V)
    (hw : Valid p (P ++ i :: j :: Q)) {B w : ℝ} (hB : 0 ≤ B) (hw' : 0 ≤ w)
    (hc : ∀ u : List V, Valid (splice p i j) u → u.length = P.length + Q.length + 1 →
      w * ‖tour A (splice p i j) u‖ ≤ B) :
    w * ‖tour A p (P ++ i :: j :: Q)‖ ≤ w * ‖tour A p (P ++ j :: i :: Q)‖ + 2 * B := by
  rw [tour_exchange h p P i j Q hw.1]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw')
  rw [mul_add]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw') le_rfl)
  rw [mul_add, add_assoc, two_mul]
  apply add_le_add le_rfl
  apply add_le_add
  · split
    next hji => exact hc _ (remove_first hw hji.2) (by simp [add_assoc])
    next => simpa using hB
  · split
    next hij => exact hc _ (remove_second hw hij.2) (by simp [add_assoc])
    next => simpa using hB

/-- If a good ordering exists for each smaller problem, every ordering
is bounded with the explicit overhead (1+2N²)^n. A scale r^d is admissible
whenever a splice lowers d by at most one and the one-edge budget K ≥ r. -/
theorem reorder {A : Blocks V I E} {same : V → V → Prop} [DecidableRel same]
    (h : Exchange A same) (N : ℕ) (w : Equiv.Perm V → ℝ) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hw : ∀ p, 0 ≤ w p)
    (hscale : ∀ p i j, w p ≤ K * w (splice p i j))
    (hgood : ∀ p l, Valid p l → l.length ≤ N →
      ∃ t : List V, l.Perm t ∧ w p * ‖tour A p t‖ ≤ C * K^l.length)
    (p : Equiv.Perm V) (l : List V) (hl : Valid p l) (hN : l.length ≤ N) :
    w p * ‖tour A p l‖ ≤ C * (K * (1 + 2 * (N:ℝ)^2))^l.length := by
  let D := 1 + 2 * (N:ℝ)^2
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  generalize hn : l.length = n
  induction n generalizing p l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp hn
    obtain ⟨t,ht,hb⟩ := hgood p l hl hN
    subst l
    have hte := List.perm_nil.mp ht.symm
    simpa [hte] using hb
  | succ n ih =>
    obtain ⟨t,ht,hb⟩ := hgood p l hl hN
    let B := K * (C * (K*D)^n)
    have hB : 0 ≤ B := by unfold B; positivity
    have hstep (P : List V) (i j : V) (Q : List V)
        (hx : (P ++ i :: j :: Q).Perm l) :
        w p * ‖tour A p (P ++ i :: j :: Q)‖ ≤
          w p * ‖tour A p (P ++ j :: i :: Q)‖ + 2*B := by
      apply adjacent_bound h p P i j Q (Valid.perm p hl hx) hB (hw p)
      intro u hu hlen
      have hu' : u.length = n := by
        have hxx := hx.length_eq
        simp only [List.length_append, List.length_cons] at hxx
        omega
      exact (mul_le_mul_of_nonneg_right (hscale p i j) (norm_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih _ _ hu (by omega) hu') hK)
    have hs := sort_cost (fun t => w p * ‖tour A p t‖) (show 0 ≤ 2*B by positivity)
      l hstep [] l t ht (by simp)
    simp only [List.nil_append] at hs
    have htb : w p * ‖tour A p t‖ ≤ B := by
      rw [hn,pow_succ'] at hb
      apply hb.trans
      unfold B
      rw [← mul_assoc, ← mul_assoc, mul_comm C K]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK
        (le_mul_of_one_le_right hK hD) n) (by positivity)
    have htn : (t.length:ℝ) ≤ N := by exact_mod_cast ht.length_eq.symm.le.trans hN
    apply hs.trans
    calc
      _ ≤ B + (N:ℝ)^2 * (2*B) := add_le_add htb (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) htn _) (by positivity))
      _ = C * (K * (1 + 2 * (N:ℝ)^2))^(n+1) := by unfold B D; ring

end Reordering
end FourierSchur.HaarOrder

end
end

-- Fock
section

/-! # Algebraic Fock domain
The common domain is the finite span of data and occupation basis vectors.
We use endomorphisms whose conjugate transpose also preserves this domain.
No boundedness or occupation cutoff is required.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Fock

abbrev Vec (X : Type*) := X →₀ ℂ
abbrev Lin (X : Type*) := Module.End ℂ (Vec X)
variable {X : Type*}

def basis (x : X) : Vec X := Finsupp.single x 1
def columns (f : X → Vec X) : Lin X := Finsupp.lift (Vec X) ℂ X f

theorem columns_basis (f : X → Vec X) (x : X) : columns f (basis x) = f x := by
  simp [columns, basis]

theorem basis_ext {a b : Lin X} (h : ∀ x, a (basis x) = b (basis x)) : a = b := by
  exact (Finsupp.lift (Vec X) ℂ X).symm.injective (funext h)

theorem expand (a : Lin X) (v : Vec X) (s : Finset X) (h : v.support ⊆ s) (y : X) :
    a v y = ∑ x ∈ s, v x * a (basis x) y := by
  have he : v = ∑ x ∈ s, v x • basis x := by
    simpa [basis, Finsupp.smul_single, Finsupp.sum_single] using
      (v.sum_of_support_subset h Finsupp.single (by simp))
  conv_lhs => rw [he]
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

def Adj (a b : Lin X) : Prop := ∀ x y, b (basis y) x = star (a (basis x) y)

theorem Adj.symm {a b : Lin X} (h : Adj a b) : Adj b a := by
  intro x y
  rw [h y x, star_star]

theorem Adj.unique {a b c : Lin X} (h : Adj a b) (k : Adj a c) : b = c := by
  apply basis_ext
  intro y
  ext x
  rw [h x y, k x y]

theorem Adj.mul {a b c d : Lin X} (hab : Adj a b) (hcd : Adj c d) :
    Adj (a*c) (d*b) := by
  classical
  intro x y
  let s := (c (basis x)).support ∪ (b (basis y)).support
  rw [Module.End.mul_apply, Module.End.mul_apply,
    expand d _ s Finset.subset_union_right, expand a _ s Finset.subset_union_left, star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hab i y, hcd x i, star_mul]

theorem Adj.add {a b c d : Lin X} (hab : Adj a b) (hcd : Adj c d) :
    Adj (a+c) (b+d) := by
  intro x y
  simp only [LinearMap.add_apply, Finsupp.add_apply, hab x y, hcd x y, star_add]

theorem Adj.smul {a b : Lin X} (hab : Adj a b) (z : ℂ) : Adj (z • a) (star z • b) := by
  intro x y
  simp only [LinearMap.smul_apply, Finsupp.smul_apply, hab x y, smul_eq_mul, star_mul, mul_comm]

theorem adj_id (X : Type*) : Adj (1 : Lin X) 1 := by
  classical
  intro x y
  simp [basis, Finsupp.single_apply, eq_comm]

def operators (X : Type*) : Subalgebra ℂ (Lin X) where
  carrier := {a | ∃ b, Adj a b}
  zero_mem' := ⟨0, by intro x y; simp⟩
  one_mem' := ⟨1, adj_id X⟩
  add_mem' := by rintro a c ⟨b,h⟩ ⟨d,k⟩; exact ⟨b+d,h.add k⟩
  mul_mem' := by rintro a c ⟨b,h⟩ ⟨d,k⟩; exact ⟨d*b,h.mul k⟩
  algebraMap_mem' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_,(adj_id X).smul z⟩

abbrev Op (X : Type*) := ↥(operators X)

instance opRing (X : Type*) : Ring (Op X) := Subalgebra.toRing (R := ℂ) (A := Lin X) (operators X)

def adjoint (a : Op X) : Op X :=
  let h : ∃ b, Adj a.val b := a.property
  ⟨h.choose, a.val, h.choose_spec.symm⟩

theorem adjoint_spec (a : Op X) : Adj a.val (adjoint a).val :=
  (show ∃ b, Adj a.val b from a.property).choose_spec

instance opStar : StarRing (Op X) where
  star := adjoint
  star_involutive a := Subtype.ext <| (adjoint_spec (adjoint a)).unique (adjoint_spec a).symm
  star_mul a b := Subtype.ext <| (adjoint_spec (a*b)).unique
    ((adjoint_spec a).mul (adjoint_spec b))
  star_add a b := Subtype.ext <| (adjoint_spec (a+b)).unique
    ((adjoint_spec a).add (adjoint_spec b))

instance opStarModule : StarModule ℂ (Op X) where
  star_smul z a := Subtype.ext <| (adjoint_spec (z • a)).unique ((adjoint_spec a).smul z)

def act (a : Op X) : Lin X := a.val

theorem op_ext {a b : Op X} (h : ∀ x, act a (basis x) = act b (basis x)) : a = b := by
  exact Subtype.ext (basis_ext h)

theorem star_eq {a b : Op X} (h : Adj (act a) (act b)) : star a = b := by
  exact Subtype.ext ((adjoint_spec a).unique h)

theorem act_mul (a b : Op X) (v : Vec X) : act (a*b) v = act a (act b v) := by rfl
theorem act_zero (v : Vec X) : act 0 v = 0 := by rfl
theorem act_one (v : Vec X) : act 1 v = v := by rfl
theorem act_add (a b : Op X) (v : Vec X) : act (a+b) v = act a v + act b v := by rfl
theorem act_sub (a b : Op X) (v : Vec X) : act (a-b) v = act a v - act b v := by rfl
theorem act_neg (a : Op X) (v : Vec X) : act (-a) v = -act a v := by rfl
theorem act_smul (c : ℂ) (a : Op X) (v : Vec X) : act (c • a) v = c • act a v := by rfl

theorem act_sum {ι : Type*} (s : Finset ι) (f : ι → Op X) (v : Vec X) :
    act (∑ i ∈ s, f i) v = ∑ i ∈ s, act (f i) v := by
  change (operators X).val (∑ i ∈ s, f i) v = _
  rw [map_sum, LinearMap.sum_apply]
  rfl

theorem act_star (a : Op X) (x y : X) :
    act (star a) (basis y) x = star (act a (basis x) y) := by
  exact adjoint_spec a x y

def pairing (v w : Vec X) : ℂ := v.sum fun x z => star z * w x

theorem adjoint_pairing (a : Op X) (v w : Vec X) :
    pairing (act a v) w = pairing v (act (star a) w) := by
  classical
  let s := (act a v).support ∪ w.support
  rw [pairing, (act a v).sum_of_support_subset (s := s) Finset.subset_union_left (fun x z => star z * w x) (by simp),
    pairing, Finsupp.sum]
  simp only [expand (act a) v v.support (by rfl), star_sum, star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [expand (act (star a)) w s Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [act_star]
  ring

theorem adj_project (p : X → Prop) [DecidablePred p] :
    Adj (columns (fun x => if p x then basis x else 0))
      (columns (fun x => if p x then basis x else 0)) := by
  classical
  intro x y
  rw [columns_basis, columns_basis]
  by_cases h : x = y
  · subst y; by_cases hx : p x <;> simp [basis, hx]
  · by_cases hx : p x <;> by_cases hy : p y <;>
      simp [basis, hx, hy, h, Ne.symm h]

def project (p : X → Prop) [DecidablePred p] : Op X :=
  ⟨_,_,adj_project p⟩

theorem project_basis (p : X → Prop) [DecidablePred p] (x : X) :
    act (project p) (basis x) = if p x then basis x else 0 := by
  exact columns_basis _ _

theorem project_star (p : X → Prop) [DecidablePred p] : star (project p) = project p := by
  exact star_eq (adj_project p)

end FourierSchur.Fock

end
end

-- Haar Segment
section

/-! The class of compressed data matrices used while contracting a cycle. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarTrace
open scoped Matrix

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I]

/-- A common scale c for an open path. Closing the path costs one additional
factor r, independent of the number of constituent letters. -/
structure Segment (r c : ℝ) (A : Matrix I I (Op H)) : Prop where
  nonneg : 0 ≤ c
  bound : BlockBound A c
  dual : BlockBound (Aᴴ) c
  cols : EndBound A (r*c^2)
  rows : EndBound (Aᴴ) (r*c^2)
  close : ‖Matrix.trace A‖ ≤ c*r

theorem close_pair {A B : Matrix I I (Op H)} {r c d : ℝ} (hr : 0 ≤ r)
    (ha : Segment r c A) (hb : Segment r d B) : ‖Matrix.trace (A*B)‖ ≤ c*d*r := by
  have hc := ha.nonneg
  have hd := hb.nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := Matrix.trace (A*B) v
  have ht := trace_cs ha.rows hb.cols (by positivity) (by positivity) v w
  change ‖inner ℂ w w‖^2 ≤ _ at ht
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at ht
  change ‖w‖ ≤ _
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hw))
  calc
    _ = (‖w‖^2)^2 := by ring
    _ ≤ _ := ht
    _ = _ := by ring

theorem Segment.mul {A B : Matrix I I (Op H)} {r c d : ℝ} (hr : 0 ≤ r)
    (ha : Segment r c A) (hb : Segment r d B) : Segment r (c*d) (A*B) := by
  refine ⟨mul_nonneg ha.nonneg hb.nonneg, ha.bound.mul hb.bound, ?_, ?_, ?_, close_pair hr ha hb⟩
  · rw [Matrix.conjTranspose_mul, mul_comm c d]
    exact hb.dual.mul ha.dual
  · rw [show r*(c*d)^2 = c^2*(r*d^2) by ring]
    exact end_of_block_mul ha.bound hb.cols
  · rw [Matrix.conjTranspose_mul, show r*(c*d)^2 = d^2*(r*c^2) by ring]
    exact end_of_block_mul hb.dual ha.rows

/-- Both endpoints may be tested on independent disjoint sets. -/
theorem segment_compress {J : Type*} [Fintype J] {A : Matrix I I (Op H)}
    {r c : ℝ} (hc : 0 ≤ c)
    (hb : BlockBound A c) (hd : BlockBound (Aᴴ) c)
    (he : EndBound A (r*c^2)) (he' : EndBound (Aᴴ) (r*c^2))
    (e f : J ↪ I) (ht : ‖Matrix.trace (A.submatrix e f)‖ ≤ c*r) :
    Segment r c (A.submatrix e f) :=
  ⟨hc, compress_block hb e f, compress_block hd f e, compress_end he e f, compress_end he' f e, ht⟩

end FourierSchur.HaarTrace

end
end

-- Fock Unitary Assembly
section

/-! # Lemma 7.4. Finite families of coupled differential equations

We pass between equations in the coordinates of a finite Hilbert sum and
a single differential equation on the sum. A linear isometric embedding
reflects strong derivatives, even if the source is incomplete. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped InnerProductSpace
namespace FourierSchur.FockUnitary

theorem reflected_deriv {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (e : E →ₗᵢ[ℝ] U) (f : ℝ → E) (v : E) (t : ℝ)
    (h : HasDerivAt (fun s => e (f s)) (e v) t) : HasDerivAt f v t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, e.isometry.tendsto_nhds_iff]
  simpa only [Function.comp_def,map_smul,map_sub] using h.tendsto_slope_zero

abbrev Multi (I E : Type) [Fintype I] [NormedAddCommGroup E] :=
  PiLp 2 (fun _ : I => E)

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def matrix (a : I → I → Module.End ℂ E) : Module.End ℂ (Multi I E) where
  toFun x := WithLp.toLp 2 (fun i => ∑ j, a i j (x j))
  map_add' x y := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.smul_sum]

theorem matrix_apply (a : I → I → Module.End ℂ E) (x : Multi I E) (i : I) :
    matrix a x i = ∑ j, a i j (x j) := rfl

theorem matrix_skew (a : I → I → Module.End ℂ E)
    (hs : ∀ i j x y, ⟪a i j x,y⟫_ℂ = -⟪x,a j i y⟫_ℂ)
    (x y : Multi I E) : ⟪matrix a x,y⟫_ℂ = -⟪x,matrix a y⟫_ℂ := by
  simp only [PiLp.inner_apply,matrix_apply,sum_inner,inner_sum,hs,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

variable [NormedSpace ℝ E]

omit [InnerProductSpace ℂ E] in
theorem multi_deriv (f : I → ℝ → E) (v : I → E) (t : ℝ)
    (h : ∀ i, HasDerivAt (f i) (v i) t) :
    HasDerivAt (fun s => WithLp.toLp 2 (fun i => f i s)) (WithLp.toLp 2 v) t := by
  have hp : HasDerivAt (fun s i => f i s) v t := hasDerivAt_pi.mpr h
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => E)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hp

variable [IsScalarTower ℝ ℂ E]

def matrixSolve (a : I → I → Module.End ℂ E)
    (hs : ∀ i j x y, ⟪a i j x,y⟫_ℂ = -⟪x,a j i y⟫_ℂ)
    (h : ∀ x : I → E, ∃ f : I → ℝ → E, (∀ i, f i 0 = x i) ∧
      ∀ i t, HasDerivAt (f i) (∑ j, a i j (f j t)) t) : Flow (matrix a) := by
  apply solve _ (matrix_skew a hs)
  intro x
  obtain ⟨f,h₀,hd⟩ := h (fun i => x i)
  refine ⟨fun s => WithLp.toLp 2 (fun i => f i s),?_,fun t => ?_⟩
  · ext i
    exact h₀ i
  · exact multi_deriv f (fun i => ∑ j, a i j (f j t)) t (fun i => hd i t)

end FourierSchur.FockUnitary

end
end

-- Fock Unitary Complete
section

/-! # Strongly continuous extension of a unitary group from an invariant domain -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockUnitary

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : E →ₗᵢ[ℂ] H) (hd : DenseRange e) {A : Module.End ℂ E} (G : Flow A)

def full (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  (G.U t).toLinearEquiv.extendOfIsometry e.toLinearMap e.toLinearMap hd hd (fun x => by simp)

theorem full_apply (t : ℝ) (x : E) : full e hd G t (e x) = e (G.U t x) := by
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

theorem full_zero (y : H) : full e hd G 0 y = y := by
  refine hd.induction_on y (isClosed_eq (full e hd G 0).continuous continuous_id) ?_
  intro x
  rw [full_apply,G.zero]

theorem full_add (s t : ℝ) (y : H) :
    full e hd G (s+t) y = full e hd G s (full e hd G t y) := by
  refine hd.induction_on y (isClosed_eq (full e hd G (s+t)).continuous
    ((full e hd G s).continuous.comp (full e hd G t).continuous)) ?_
  intro x
  rw [full_apply,full_apply,full_apply,G.add]

theorem full_continuous (y : H) : Continuous (fun t => full e hd G t y) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨x,hx⟩ := hd.exists_dist_lt y (show 0 < ε/3 by linarith)
  have h : Continuous (fun s => full e hd G s (e x)) := by
    simp_rw [full_apply]
    exact e.continuous.comp (continuous_iff_continuousAt.mpr fun s => (G.deriv x s).continuousAt)
  obtain ⟨δ,hδ,hb⟩ := Metric.continuous_iff.mp h t (ε/3) (by linarith)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  refine (dist_triangle4 _ (full e hd G s (e x)) (full e hd G t (e x)) _).trans_lt ?_
  rw [(full e hd G s).isometry.dist_eq,(full e hd G t).isometry.dist_eq,dist_comm (e x)]
  linarith [hb s hs]

end FourierSchur.FockUnitary

end
end

-- Haar Dynamics Basic
section

/-! # Lemma 7.4, equation (H.3). Differentiation on the common invariant domain

The derivative of a moving vector under a unitary group follows by
splitting the difference quotient. No estimate on the norm of the
generator is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped InnerProductSpace Topology
namespace FourierSchur.HaarDynamics
open Filter FockUnitary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  {A B : Module.End ℂ E} (G : Flow A)

def op (t : ℝ) : Module.End ℂ E := (G.U t).toLinearEquiv.toLinearMap

def evolve (T : Module.End ℂ E) (t : ℝ) : Module.End ℂ E := op G (-t) * T * op G t

theorem evolve_apply (T : Module.End ℂ E) (t : ℝ) (x : E) :
    evolve G T t x = G.U (-t) (T (G.U t x)) := rfl

theorem cancel (t : ℝ) (x : E) : G.U (-t) (G.U t x) = x := by
  rw [← G.add,neg_add_cancel,G.zero]

include G in
theorem skew (x y : E) : ⟪A x,y⟫_ℂ = -⟪x,A y⟫_ℂ := by
  have h := HasDerivAt.inner ℂ (G.deriv x 0) (G.deriv y 0)
  have he : (fun t => ⟪G.U t x,G.U t y⟫_ℂ) = fun _ : ℝ => ⟪x,y⟫_ℂ :=
    funext fun t => (G.U t).inner_map_map x y
  rw [he,G.zero,G.zero,G.zero,G.zero] at h
  exact eq_neg_of_add_eq_zero_right (h.unique (hasDerivAt_const _ _))

variable [IsScalarTower ℝ ℂ E]

theorem moving {f : ℝ → E} {t : ℝ} {v : E} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => G.U (-s) (f s)) (G.U (-t) (v - A (f t))) t := by
  have h₀ : HasDerivAt (fun s => G.U (-s) (f t)) (-(G.U (-t) (A (f t)))) t := by
    simpa only [Function.comp_def,neg_smul,one_smul] using!
      (G.deriv (f t) (-t)).scomp t (hasDerivAt_id' t).neg
  have h₁ : Tendsto (fun u => G.U (-(t+u)) (u⁻¹ • (f (t+u) - f t))) (𝓝[≠] (0:ℝ))
      (𝓝 (G.U (-t) v)) := by
    have hl : Tendsto (fun u => -(t+u)) (𝓝[≠] (0:ℝ)) (𝓝 (-t)) := by
      have hu : Tendsto (fun x => x) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [add_zero] using ((tendsto_const_nhds (x:=t)).add hu).neg
    refine ((G.deriv v (-t)).continuousAt.tendsto.comp hl).congr_dist ?_
    have hd (s : ℝ) (x y : E) : dist (G.U s x) (G.U s y) = dist x y :=
      (G.U s).isometry.dist_eq _ _
    simp only [Function.comp_def,hd]
    simpa only [dist_self] using (tendsto_const_nhds (x:=v)).dist h.tendsto_slope_zero
  rw [map_sub,sub_eq_add_neg,hasDerivAt_iff_tendsto_slope_zero]
  refine (h₁.add h₀.tendsto_slope_zero).congr ?_
  intro u
  rw [LinearMapClass.map_smul_of_tower,map_sub,← smul_add,sub_add_sub_cancel]

def Post (T : Module.End ℂ E) : Prop := ∀ x t, HasDerivAt
  (fun s => T (G.U s x)) (T (A (G.U t x))) t

theorem derivative (T : Module.End ℂ E) (h : Post G T) (x : E) (t : ℝ) :
    HasDerivAt (fun s => evolve G T s x) (evolve G (T * A - A * T) t x) t :=
  moving G (h x t)

theorem fixed (T : Module.End ℂ E) (h : Post G T) (hc : T * A = A * T) (t : ℝ) :
    evolve G T t = T := by
  ext x
  have hd (s : ℝ) : HasDerivAt (fun v => evolve G T v x) 0 s := by
    simpa only [hc,sub_self,evolve,mul_zero,zero_mul,LinearMap.zero_apply]
      using derivative G T h x s
  have he := isOpen_univ.is_const_of_deriv_eq_zero (f:=fun v => evolve G T v x)
    isPreconnected_univ (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    (fun s _ => (hd s).deriv) (Set.mem_univ t) (Set.mem_univ 0)
  simpa only [evolve_apply,neg_zero,G.zero] using he

end FourierSchur.HaarDynamics

end
end

-- Fock Unitary Domain
section

/-! # Section 7.2. Simultaneous graph closure of the polynomial algebra -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)

abbrev Env := F.poly → Completion D

def jet : D →ₗ[ℂ] F.Env where
  toFun x P := ↑(P.val x)
  map_add' x y := by funext P; simp [Completion.coe_add]
  map_smul' c x := by funext P; simp

@[simp] theorem jet_apply (x : D) (P : F.poly) : F.jet x P = ↑(P.val x) := rfl
@[simp] theorem jet_one (x : D) : F.jet x 1 = ↑x := rfl

def graph : Submodule ℂ F.Env := (LinearMap.range F.jet).topologicalClosure

theorem closed_graph : IsClosed (F.graph : Set F.Env) := isClosed_closure

theorem jet_mem (x : D) : F.jet x ∈ F.graph :=
  subset_closure (show F.jet x ∈ (LinearMap.range F.jet : Set F.Env) from ⟨x,rfl⟩)

variable {F} {u v : F.Env}

theorem on_graph (hu : u ∈ F.graph) {P : F.Env → Prop}
    (hc : IsClosed {x | P x}) (h : ∀ x : D, P (F.jet x)) : P u := by
  apply closure_minimal _ hc hu
  rintro _ ⟨x,rfl⟩
  exact h x

theorem argument_add (hu : u ∈ F.graph) (A B : F.poly) : u (A+B) = u A + u B := by
  refine on_graph hu (P := fun w => w (A+B) = w A + w B) (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  simp [Completion.coe_add]

theorem argument_smul (hu : u ∈ F.graph) (z : ℂ) (A : F.poly) : u (z • A) = z • u A := by
  refine on_graph hu (P := fun w => w (z • A) = z • w A)
    (isClosed_eq (continuous_apply (z • A)) ((continuous_apply A).const_smul z)) ?_
  intro x
  simp

theorem argument_adj (hu : u ∈ F.graph) (hv : v ∈ F.graph) (A B : F.poly)
    (h : ∀ x y, ⟪A.val x,y⟫_ℂ = ⟪x,B.val y⟫_ℂ) : ⟪u A,v 1⟫_ℂ = ⟪u 1,v B⟫_ℂ := by
  refine on_graph hu (P := fun w => ⟪w A,v 1⟫_ℂ = ⟪w 1,v B⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  refine on_graph hv (P := fun w => ⟪F.jet x A,w 1⟫_ℂ = ⟪F.jet x 1,w B⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [jet_apply,jet_one,jet_one,jet_apply,Completion.inner_coe,Completion.inner_coe]
  exact h x y

theorem adjoint (A : F.poly) : ∃ B : Module.End ℂ D, ∀ x y, ⟪A.val x,y⟫_ℂ = ⟪x,B y⟫_ℂ := by
  refine Algebra.adjoin_induction (s := {A | F.Ready A})
    (p := fun P _ => ∃ B : Module.End ℂ D, ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,B y⟫_ℂ) ?_ ?_ ?_ ?_ A.property
  · exact fun _ ha => (show F.Ready _ from ha).adjoint
  · intro z
    refine ⟨(star z) • (1 : Module.End ℂ D),fun x y => ?_⟩
    change ⟪z • x,y⟫_ℂ = ⟪x,(star z) • y⟫_ℂ
    rw [inner_smul_left,inner_smul_right]
    rfl
  · rintro a b _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,fun x y => by simp [inner_add_left,inner_add_right,hc,hd]⟩
  · rintro a b _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨d*c,fun x y => by simp [hc,hd]⟩

theorem graph_ext (hu : u ∈ F.graph) (hv : v ∈ F.graph) (h : u 1 = v 1) : u = v := by
  funext A
  obtain ⟨B,hB⟩ := adjoint A
  have hi (w : F.Env) (hw : w ∈ F.graph) (y : D) :
      ⟪w A,(y : Completion D)⟫_ℂ = ⟪w 1,(B y : Completion D)⟫_ℂ := by
    refine on_graph hw (P := fun q => ⟪q A,(y : Completion D)⟫_ℂ = ⟪q 1,(B y : Completion D)⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    rw [jet_apply,jet_one,Completion.inner_coe,Completion.inner_coe]
    exact hB x y
  apply ext_inner_right ℂ
  intro z
  refine Completion.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [hi u hu,hi v hv,h]

def shift (A : F.poly) (u : F.Env) : F.Env := fun P => u (P*A)

theorem shift_mem (hu : u ∈ F.graph) (A : F.poly) : shift A u ∈ F.graph := by
  refine on_graph hu (P := fun w => shift A w ∈ F.graph)
    (F.closed_graph.preimage (show Continuous (shift A) from continuous_pi fun P => continuous_apply _)) ?_
  intro x
  exact F.jet_mem (A.val x)

end FourierSchur.FockUnitary.Family
end

/-! # Section 7.2. Normal ordering and uniform analytic-vector estimates -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
open scoped Classical
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)

abbrev Atom := {A : Module.End ℂ D // F.Ready A}

variable {F}

def price (a : F.Atom) : ℝ := a.property.growth.choose

theorem price_ge (a : F.Atom) : 1 ≤ price a := a.property.growth.choose_spec.1

def weight (l : List F.Atom) : ℝ := (l.map price).prod

def word (l : List F.Atom) : F.poly := (l.map fun a => a.property.op).prod

@[simp] theorem price_nil : weight ([] : List F.Atom) = 1 := rfl
@[simp] theorem price_cons (a : F.Atom) (l : List F.Atom) : weight (a::l) = price a * weight l := rfl
@[simp] theorem word_nil : word ([] : List F.Atom) = 1 := rfl
@[simp] theorem word_cons (a : F.Atom) (l : List F.Atom) :
    word (a::l) = a.property.op * word l := rfl

theorem weight_append (u v : List F.Atom) : weight (u++v) = weight u * weight v := by
  simp [weight]

theorem weight_ge (l : List F.Atom) : 1 ≤ weight l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact one_le_mul_of_one_le_of_one_le (price_ge a) ih

theorem word_append (u v : List F.Atom) : word (u++v) = word u * word v := by
  simp [word]

theorem words_induction (p : F.poly → Prop) (hw : ∀ l : List F.Atom, p (word l))
    (hs : ∀ z : ℂ, ∀ x, p x → p (z • x)) (ha : ∀ x y, p x → p y → p (x+y)) (A : F.poly) :
    p A := by
  let q := fun B : F.poly => ∀ Y : F.poly, (∀ l, p (Y * word l)) → ∀ l, p (Y * B * word l)
  have he : q A := by
    refine Algebra.adjoin_induction (s := {A | F.Ready A}) (p := fun X h => q ⟨X,h⟩)
      ?_ ?_ ?_ ?_ A.property
    · intro a h Y hY l
      have e := hY (⟨a,h⟩::l)
      rw [word_cons,← mul_assoc] at e
      exact e
    · intro z Y hY l
      change p (Y * (z • (1 : F.poly)) * word l)
      rw [mul_smul_comm,smul_mul_assoc,mul_one]
      exact hs _ _ (hY _)
    · intro a b h₁ h₂ ha' hb' Y hY l
      change p (Y * ((⟨a,h₁⟩ : F.poly)+⟨b,h₂⟩) * word l)
      rw [mul_add,add_mul]
      exact ha _ _ (ha' Y hY l) (hb' Y hY l)
    · intro a b h₁ h₂ ha' hb' Y hY l
      change p (Y * ((⟨a,h₁⟩ : F.poly)*⟨b,h₂⟩) * word l)
      rw [← mul_assoc]
      exact hb' _ (ha' Y hY) l
  simpa only [one_mul,word_nil,mul_one] using he 1 (by simpa only [one_mul] using hw) []

theorem root_one (n : ℕ) : (1:ℝ) ≤ Real.sqrt (n.factorial:ℝ) := by
  exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.factorial_pos n)

theorem root_step (n : ℕ) :
    Real.sqrt ((n+1).factorial:ℝ) = Real.sqrt ((n:ℝ)+1) * Real.sqrt (n.factorial:ℝ) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Real.sqrt_mul (by positivity),Nat.cast_add,Nat.cast_one]

theorem word_grade (l : List F.Atom) {n : ℕ} {x : D} (hx : x ∈ F.level n) :
    (word l).val x ∈ F.level (n+l.length) ∧
    ‖(word l).val x‖ ≤ ‖x‖ * weight l * Real.sqrt ((n+l.length).factorial:ℝ) := by
  induction l with
  | nil =>
    simp only [word_nil,price_nil,List.length_nil,Nat.add_zero,mul_one]
    exact ⟨hx,le_mul_of_one_le_right (norm_nonneg _) (root_one n)⟩
  | cons a l ih =>
    have h := a.property.growth.choose_spec.2 _ _ ih.1
    refine ⟨h.1,h.2.trans ?_⟩
    rw [List.length_cons,← Nat.add_assoc,root_step,price_cons]
    change price a * _ * _ ≤ _
    have hc : 0 ≤ price a := zero_le_one.trans (price_ge a)
    refine (mul_le_mul_of_nonneg_left ih.2 (mul_nonneg hc (Real.sqrt_nonneg _))).trans_eq ?_
    ring

def size (C R : ℝ) (l : List F.Atom) : ℝ :=
  C * R^l.length * weight l * Real.sqrt l.length.factorial

def Growth (f : F.poly → Completion D) : Prop :=
  ∃ C R : ℝ, 1 ≤ C ∧ 1 ≤ R ∧ ∀ l, ‖f (word l)‖ ≤ size C R l

theorem size_mono {C R C' R' : ℝ} (hc : 1 ≤ C) (hr : 1 ≤ R) (l : List F.Atom)
    (h : C ≤ C') (h' : R ≤ R') : size C R l ≤ size C' R' l := by
  have := weight_ge l
  have hc' : 0 ≤ C' := zero_le_one.trans (hc.trans h)
  unfold size
  gcongr

theorem finite_growth (F : Family D) (x : D) :
    Growth (fun P : F.poly => (P.val x : Completion D)) := by
  obtain ⟨n,hx⟩ := F.covers x
  let C := ‖x‖ * (2:ℝ)^n * Real.sqrt n.factorial
  refine ⟨max 1 C,2,le_max_left _ _,by norm_num,fun l => ?_⟩
  rw [Completion.norm_coe]
  have hw : 0 ≤ weight l := zero_le_one.trans (weight_ge l)
  refine (word_grade l hx).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (factorial_sqrt_bound n l.length)
    (mul_nonneg (norm_nonneg _) hw)).trans ?_
  rw [pow_add,size]
  calc
    _ = C * 2^l.length * weight l * Real.sqrt l.length.factorial := by unfold C; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

variable {u v : F.poly → Completion D}

theorem Growth.add (hu : Growth u) (hv : Growth v) : Growth (u+v) := by
  obtain ⟨C,R,hC,hR,h⟩ := hu
  obtain ⟨D,S,hD,hS,g⟩ := hv
  refine ⟨C+D,max R S,by linarith,hR.trans (le_max_left _ _),fun l => ?_⟩
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((h l).trans (size_mono hC hR l le_rfl (le_max_left _ S)))
    ((g l).trans (size_mono hD hS l le_rfl (le_max_right R _)))).trans_eq ?_
  simp only [size,add_mul]

theorem Growth.smul (hu : Growth u) (z : ℂ) : Growth (z • u) := by
  obtain ⟨C,R,hC,hR,h⟩ := hu
  refine ⟨max 1 ‖z‖ * C,R,one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC,hR,fun l => ?_⟩
  rw [Pi.smul_apply,norm_smul]
  refine (mul_le_mul (le_max_right 1 ‖z‖) (h l) (norm_nonneg _) (by positivity)).trans_eq ?_
  simp only [size,mul_assoc]

theorem Growth.append (hu : Growth u) (a : List F.Atom) :
    Growth (fun P => u (P * word a)) := by
  obtain ⟨C,R,hC,hR,h⟩ := hu
  let K := C * R^a.length * weight a * 2^a.length * Real.sqrt a.length.factorial
  refine ⟨max 1 K,2*R,le_max_left _ _,by linarith,fun l => ?_⟩
  dsimp only
  rw [← word_append]
  refine (h _).trans ?_
  rw [size,size,weight_append,List.length_append]
  have hw : 0 ≤ weight l := zero_le_one.trans (weight_ge l)
  have ha : 0 ≤ weight a := zero_le_one.trans (weight_ge a)
  refine (mul_le_mul_of_nonneg_left (factorial_sqrt_bound l.length a.length)
    (by positivity)).trans ?_
  rw [pow_add,pow_add]
  calc
    _ = K * (2*R)^l.length * weight l * Real.sqrt l.length.factorial := by unfold K; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end FourierSchur.FockUnitary.Family
end

/-! # Section 7.2. Invariant common domain inside the actual Hilbert completion -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical InnerProductSpace
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (F : Family D)

def good : Submodule ℂ F.Env where
  carrier := {u | u ∈ F.graph ∧ Growth u}
  zero_mem' := ⟨F.graph.zero_mem,by
    have h : Growth (F.jet 0) := finite_growth F 0
    rwa [map_zero] at h⟩
  add_mem' hu hv := ⟨F.graph.add_mem hu.1 hv.1,hu.2.add hv.2⟩
  smul_mem' z _ hu := ⟨F.graph.smul_mem z hu.1,hu.2.smul z⟩

theorem good_jet (x : D) : F.jet x ∈ F.good := ⟨F.jet_mem x,finite_growth F x⟩

theorem shift_good {u : F.Env} (hu : u ∈ F.good) (A : F.poly) : shift A u ∈ F.good := by
  refine words_induction (fun P => shift P u ∈ F.good) ?_ ?_ ?_ A
  · exact fun l => ⟨shift_mem hu.1 _,hu.2.append l⟩
  · intro z x h
    have he : shift (z • x) u = z • shift x u := by
      funext p
      rw [shift,mul_smul_comm,argument_smul hu.1]
      rfl
    rw [he]; exact F.good.smul_mem _ h
  · intro x y hx hy
    have he : shift (x+y) u = shift x u + shift y u := by
      funext p
      rw [shift,mul_add,argument_add hu.1]
      rfl
    rw [he]; exact F.good.add_mem hx hy

def eval : F.good →ₗ[ℂ] Completion D where
  toFun f := f.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_injective : Function.Injective F.eval :=
  fun u v h => Subtype.ext (graph_ext u.property.1 v.property.1 h)

def space := LinearMap.range F.eval
abbrev V := ↥F.space
def extract : F.V ≃ₗ[ℂ] F.good := (LinearEquiv.ofInjective F.eval F.eval_injective).symm

def fromJet {u : F.Env} (hu : u ∈ F.good) : F.V := ⟨u 1,⟨⟨u,hu⟩,rfl⟩⟩

def coords (P : F.poly) : F.V →ₗ[ℂ] Completion D where
  toFun x := (F.extract x).val P
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

@[simp] theorem coords_fromJet {u : F.Env} (hu : u ∈ F.good) (P : F.poly) :
    F.coords P (F.fromJet hu) = u P := by
  change (F.extract (F.extract.symm ⟨u,hu⟩)).val P = u P
  rw [LinearEquiv.apply_symm_apply]

@[simp] theorem coords_one (x : F.V) : F.coords 1 x = x.val := by
  exact congrArg Subtype.val (F.extract.symm_apply_apply x)

theorem graph_coords (x : F.V) : (fun P => F.coords P x) ∈ F.graph :=
  (F.extract x).property.1

theorem growth_coords (x : F.V) : Growth (fun P => F.coords P x) :=
  (F.extract x).property.2

def incl : D →ₗᵢ[ℂ] F.V where
  toFun x := F.fromJet (F.good_jet x)
  map_add' _ _ := Subtype.ext (Completion.coe_add _ _)
  map_smul' _ _ := Subtype.ext (Completion.coe_smul _ _)
  norm_map' _ := Completion.norm_coe _

@[simp] theorem incl_coe (x : D) : (F.incl x).val = ↑x := rfl

theorem dense : DenseRange F.incl := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (Completion.denseRange_coe x.val) ε hε
  exact ⟨_,⟨y,rfl⟩,hy⟩

def applyOp (A : F.poly) (x : F.V) := F.fromJet (F.shift_good (F.extract x).property A)

@[simp] theorem coords_apply (P A : F.poly) (x : F.V) :
    F.coords P (F.applyOp A x) = F.coords (P*A) x :=
  F.coords_fromJet _ P

@[simp] theorem apply_coe (A : F.poly) (x : F.V) :
    (F.applyOp A x).val = F.coords A x := by rw [← F.coords_one,F.coords_apply,one_mul]

def lift : F.poly →ₐ[ℂ] Module.End ℂ F.V where
  toFun A := {
    toFun := F.applyOp A
    map_add' := by
      intro x y
      apply Subtype.ext
      rw [Submodule.coe_add,apply_coe,apply_coe,apply_coe,map_add]
    map_smul' := by
      intro c x
      apply Subtype.ext
      rw [RingHom.id_apply,Submodule.coe_smul_of_tower,apply_coe,apply_coe,map_smul] }
  map_zero' := by
    apply LinearMap.ext
    intro x
    change F.applyOp 0 x = 0
    apply Subtype.ext
    rw [apply_coe]
    have h := argument_smul (F.graph_coords x) 0 1
    simpa only [zero_smul] using! h
  map_one' := by
    apply LinearMap.ext
    intro x
    change F.applyOp 1 x = x
    exact Subtype.ext ((F.apply_coe 1 x).trans (F.coords_one x))
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro x
    change F.applyOp (A+B) x = F.applyOp A x + F.applyOp B x
    apply Subtype.ext
    rw [Submodule.coe_add,apply_coe,apply_coe,apply_coe]
    exact argument_add (F.graph_coords x) A B
  map_mul' := by
    intro A B
    apply LinearMap.ext
    intro x
    change F.applyOp (A*B) x = F.applyOp A (F.applyOp B x)
    apply Subtype.ext
    rw [apply_coe,apply_coe,coords_apply]
  commutes' := by
    intro c
    apply LinearMap.ext
    intro x
    change F.applyOp (c • 1) x = c • x
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower,apply_coe,← F.coords_one x]
    exact argument_smul (F.graph_coords x) c 1

@[simp] theorem coords_lift (P A : F.poly) (x : F.V) :
    F.coords P (F.lift A x) = F.coords (P*A) x := F.coords_apply P A x

theorem lift_coe (A : F.poly) (x : F.V) : (F.lift A x).val = F.coords A x :=
  F.apply_coe A x

theorem lift_incl (A : F.poly) (x : D) : F.lift A (F.incl x) = F.incl (A.val x) := by
  apply Subtype.ext
  rw [lift_coe]
  exact F.coords_fromJet (F.good_jet x) A

theorem lift_adj (A B : F.poly) (h : ∀ x y, ⟪A.val x,y⟫_ℂ = ⟪x,B.val y⟫_ℂ)
    (x y : F.V) : ⟪F.lift A x,y⟫_ℂ = ⟪x,F.lift B y⟫_ℂ := by
  have e := argument_adj (F.graph_coords x) (F.graph_coords y) A B h
  rw [coords_one,coords_one,← F.lift_coe A,← F.lift_coe B] at e
  exact e

theorem lift_skew (A B : F.poly) (h : ∀ x y, ⟪A.val x,y⟫_ℂ = -⟪x,B.val y⟫_ℂ)
    (x y : F.V) : ⟪F.lift A x,y⟫_ℂ = -⟪x,F.lift B y⟫_ℂ := by
  have e := F.lift_adj A (-B) (fun a b => by simpa using h a b) x y
  simpa using e

end FourierSchur.FockUnitary.Family
end

end

-- Haar Crude Propagation
section

/-! # Integrating the scalar quadrature estimates of Appendix H.3 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
variable {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {N : ℕ}

/-- Uniform bound over all strings of a specified length. -/
def Crude (N : ℕ) (R : ℝ) (v : ∀ d, (Fin d → I) → H) : Prop :=
  ∀ d ≤ N, ∀ a, ‖v d a‖ ≤ R^d

/-- On each pulse a differentiated string loses one coordinate, in at
most d ways and with a bounded data operator on the remaining string. -/
def Derivative (N : ℕ) (B T : ℝ) (v : ∀ d, (Fin d → I) → ℝ → H) : Prop :=
  ∀ d, d+1 ≤ N → ∀ a t, t ∈ Set.Icc 0 T →
    ∃ w : Fin (d+1) → H, HasDerivAt (v (d+1) a) (∑ i, w i) t ∧
      ∀ i, ∃ a' : Fin d → I, ‖w i‖ ≤ B * ‖v d a' t‖

theorem crude_step {B T R : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (v : ∀ d, (Fin d → I) → ℝ → H)
    (h : Derivative N B T v)
    (h0 : Crude N R (fun d a => v d a 0))
    (h1 : ∀ a t, t ∈ Set.Icc 0 T → ‖v 0 a t‖ ≤ 1) :
    ∀ t ∈ Set.Icc 0 T, Crude N (R + N*B*T) (fun d a => v d a t) := by
  let C := R + N*B*T
  have hC : 0 ≤ C := by unfold C; positivity
  have he : R ≤ C := le_add_of_nonneg_right (by positivity)
  suffices hb : ∀ d ≤ N, ∀ a t, t ∈ Set.Icc 0 T → ‖v d a t‖ ≤ C ^ d from
    fun t ht d hd a => hb d hd a t ht
  intro d
  induction d with
  | zero =>
    intro _ a t ht
    rw [pow_zero]
    exact h1 a t ht
  | succ d ih =>
    intro hd a t ht
    have hx (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
        ∃ w : H, HasDerivAt (v (d+1) a) w s ∧ ‖w‖ ≤ N*B*C^d := by
      obtain ⟨w,hw,hb⟩ := h d hd a s hs
      refine ⟨_,hw,(norm_sum_le _ _).trans ?_⟩
      calc
        _ ≤ ∑ _ : Fin (d+1), B * C^d := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨a',ha'⟩ := hb i
          exact ha'.trans (mul_le_mul_of_nonneg_left (ih (by omega) a' s hs) hB)
        _ = ((d+1:ℕ):ℝ) * (B*C^d) := by simp
        _ ≤ _ := by
          rw [mul_assoc (N:ℝ)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    have hs (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
        HasDerivAt (v (d+1) a) (deriv (v (d+1) a) s) s ∧
        ‖deriv (v (d+1) a) s‖ ≤ N*B*C^d := by
      obtain ⟨w,hw,hm⟩ := hx s hs
      rw [hw.deriv]
      exact ⟨hw,hm⟩
    have hv := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs' => (hs s hs').1.hasDerivWithinAt)
      (fun s hs' => (hs s ⟨hs'.1,hs'.2.le⟩).2) t ht
    rw [sub_zero] at hv
    calc
      _ ≤ ‖v (d+1) a t - v (d+1) a 0‖ + ‖v (d+1) a 0‖ := norm_le_norm_sub_add _ _
      _ ≤ N*B*C^d*t + R^(d+1) := add_le_add hv (h0 _ hd a)
      _ ≤ N*B*C^d*T + C^d*R := by
        rw [pow_succ]
        exact add_le_add (mul_le_mul_of_nonneg_left ht.2 (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR he d) hR)
      _ = C^(d+1) := by rw [pow_succ]; unfold C; ring

end FourierSchur.HaarPulse

end
end

-- Haar Final Param
section

/-! # Parameters in (7.2) and Appendix H.3

The pulse exponent is a natural number, as in the degree-four
product formula. The same exponent `degree c` works for the inverse
duration and the loss per letter in the hypothesis of G.4.
-/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.HaarFinalParam

variable {L c h d j u g r D : ℕ} {a A : ℝ}

def cap (L c : ℕ) := L^c
def cut (L c : ℕ) := (cap L c + L + 2)*L^2
def bits (L c D : ℕ) := Nat.clog 2 (max D (4*cut L c))
def power (c : ℕ) := 24*(c+4)
def radius (L c : ℕ) := (L:ℝ)^(power c)
def degree (c : ℕ) := 5 + 4*power c
def duration (L c : ℕ) := ((L:ℝ)^(degree c))⁻¹

theorem cut_pos (hL : 240 ≤ L) (c : ℕ) : 1 ≤ cut L c := by
  have : 0 < L := by omega
  unfold cut
  exact Nat.succ_le_of_lt (by positivity)

theorem cut_size (hL : 240 ≤ L) (c : ℕ) :
    48*(cut L c + 1) ≤ L^(c+4) := by
  have h₁ : 1 ≤ L := by omega
  have h₂ : L^c ≤ L^(c+1) := Nat.pow_le_pow_right h₁ (by omega)
  have h₃ : L ≤ L^(c+1) := Nat.le_self_pow (by omega) _
  have h₄ : L^c + L + 2 ≤ 4 * L^(c+1) := by omega
  have h₅ : cut L c ≤ 4 * L^(c+3) := by
    apply (Nat.mul_le_mul_right (L^2) h₄).trans
    rw [mul_assoc, ← pow_add, show c+1+2 = c+3 by omega]
  have h₆ : 1 ≤ L^(c+3) := Nat.one_le_pow _ _ h₁
  calc
    _ ≤ 240 * L^(c+3) := by omega
    _ ≤ L * L^(c+3) := Nat.mul_le_mul_right _ hL
    _ = _ := by rw [← pow_succ']

theorem radius_bound (hL : 240 ≤ L) (c : ℕ) :
    (48*((cut L c:ℝ)+1))^24 ≤ radius L c := by
  rw [radius,power,mul_comm 24,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast cut_size hL c) _

theorem radius_ge (hL : 240 ≤ L) (c : ℕ) : (L:ℝ) ≤ radius L c := by
  unfold radius
  exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by unfold power; omega)

theorem one_le_radius (hL : 240 ≤ L) (c : ℕ) : 1 ≤ radius L c :=
  le_trans (by exact_mod_cast (by omega : 1 ≤ L)) (radius_ge hL c)

theorem duration_range (hL : 240 ≤ L) (c : ℕ) :
    0 < duration L c ∧ duration L c ≤ 1 := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hp : (0:ℝ) < L := by linarith
  unfold duration
  exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (one_le_pow₀ hl)⟩

theorem small_time (hL : 240 ≤ L) (hh : h ≤ cap L c) :
    h * (duration L c * (1 + 8*radius L c^2)) ≤ 1/2 := by
  have hl : (240:ℝ) ≤ L := by exact_mod_cast hL
  have hl₁ : (1:ℝ) ≤ L := by linarith
  have hp : (0:ℝ) < L := by linarith
  have hr : 1 ≤ radius L c ^ 2 := one_le_pow₀ (one_le_radius hL c)
  have hc : (h:ℝ) ≤ (L:ℝ)^c := by unfold cap at hh; exact_mod_cast hh
  have he : c + power c * 2 + 1 ≤ degree c := by unfold degree power; omega
  have hb : (h:ℝ) * ((1+8*radius L c^2)*2) ≤ (L:ℝ)^(degree c) := by
    refine le_trans ?_ (pow_le_pow_right₀ hl₁ he)
    rw [pow_succ (L:ℝ) (c + power c * 2),pow_add (L:ℝ) c,
      pow_mul (L:ℝ) (power c),mul_assoc ((L:ℝ)^c)]
    apply mul_le_mul hc _ (by positivity) (by positivity)
    change _ ≤ radius L c ^ 2 * (L:ℝ)
    nlinarith
  rw [duration,inv_mul_eq_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,mul_assoc]
  exact hb

theorem radius_exp (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) :
    radius L c ≤ Real.exp (a*L) := by
  have he : (L:ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  refine (pow_le_pow_left₀ (by positivity) he (power c)).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem padded_size (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    D ≤ 2 ^ bits L c D ∧ 4 * cut L c ≤ 2 ^ bits L c D ∧
    ((2 ^ bits L c D:ℕ):ℝ) ≤ Real.exp ((a+1)*L) := by
  have hp := cut_pos hL c
  have hm : 1 ≤ max D (4*cut L c) := by omega
  have h := Nat.le_pow_clog (by decide : 1 < 2) (max D (4*cut L c))
  refine ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h,?_⟩
  have hx : 4*cut L c ≤ L^(power c) := by
    have he : c+4 ≤ power c := by unfold power; omega
    exact (le_trans (by omega : 4*cut L c ≤ 48*(cut L c+1)) (cut_size hL c)).trans
      (Nat.pow_le_pow_right (by omega) he)
  have hmax : ((max D (4*cut L c):ℕ):ℝ) ≤ Real.exp (a*L) := by
    rcases le_total D (4*cut L c) with hd | hd
    · rw [max_eq_right hd]
      apply le_trans _ (radius_exp hL ha)
      unfold radius
      exact_mod_cast hx
    · rwa [max_eq_left hd]
  have h2 : 2 ≤ Real.exp L := by
    have : (240:ℝ) ≤ L := by exact_mod_cast hL
    linarith [Real.add_one_le_exp L]
  rw [add_mul,one_mul,Real.exp_add,mul_comm (Real.exp (a*L))]
  refine le_trans ?_ (mul_le_mul h2 hmax (by positivity) (by positivity))
  unfold bits
  exact_mod_cast Moments.dyadic_upper hm

/-- The cutoff absorbs an exponential loss linear in the pulse count
and the degree. The conclusion retains an exponentially vanishing margin. -/
theorem cutoff_decay {b n : ℕ} (hL : 240 ≤ L) (ha : 0 ≤ a)
    (hl : (b:ℝ)*a + 1 ≤ L) (hn : n ≤ b*(cap L c + L + 2)) :
    Real.exp (a*L)^n / (radius L c)^cut L c ≤ Real.exp (-(L:ℝ)) := by
  have hl₀ : (240:ℝ) ≤ L := by exact_mod_cast hL
  have he : Real.exp 1 ≤ radius L c :=
    Real.exp_one_lt_three.le.trans ((by linarith : (3:ℝ) ≤ L).trans (radius_ge hL c))
  have hr := zero_lt_one.trans_le (one_le_radius hL c)
  rw [div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le he (cut L c)) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,mul_one]
  let q : ℝ := (cap L c:ℝ) + L + 2
  have hq : 1 ≤ q := by unfold q; linarith [Nat.cast_nonneg (α:=ℝ) (cap L c)]
  have hn' : (n:ℝ) ≤ (b:ℝ) * q := by unfold q; exact_mod_cast hn
  have hc : (cut L c:ℝ) = q * L^2 := by simp only [cut,q,Nat.cast_mul,Nat.cast_add,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [hc]
  calc
    _ ≤ ((b:ℝ)*q)*(a*L) := mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = ((b:ℝ)*a+1)*(q*L) - q*L := by ring
    _ ≤ L*(q*L) - L := sub_le_sub (mul_le_mul_of_nonneg_right hl
      (mul_nonneg (by linarith) (by positivity))) (le_mul_of_one_le_left (by positivity) hq)
    _ = _ := by ring

end FourierSchur.HaarFinalParam

end
end

-- Haar Invariant
section

/-!
# Operator-valued invariant tensors, Appendix H.2

In the stable range b ≤ s a single column indexed by an injective word
determines the full commutant. Analytic uniqueness extends the intertwining
identity to singular matrices. Deleting one letter forces permutation support
in that column. Collapsing the alphabet then gives all other columns.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar

open scoped Matrix.Norms.L2Operator
open Finset
abbrev Mat (s : ℕ) := Matrix (Fin s) (Fin s) ℂ
abbrev Word (b s : ℕ) := Fin b → Fin s
abbrev Perm (b : ℕ) := Equiv.Perm (Fin b)
abbrev Kernel (b s : ℕ) (E : Type*) := Word b s → Word b s → E

variable {b s : ℕ}

def power (A : Mat s) (i k : Word b s) : ℂ := ∏ j, A (i j) (k j)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Intertwines (M : Kernel b s E) (A : Mat s) : Prop :=
  ∀ i k, (∑ x, power A i x • M x k) = ∑ y, power A y k • M i y

/-- The operator entries can lie in an arbitrary complex vector space. -/
theorem intertwines_all {M : Kernel b s E}
    (hu : ∀ U : unitary (Mat s), Intertwines M U.val) (A : Mat s) :
    Intertwines M A := by
  intro i k
  let diff (B : Mat s) := (∑ x, power B i x • M x k) - ∑ y, power B y k • M i y
  by_contra h
  have hne : diff A ∉ (⊥ : Submodule ℂ E) :=
    fun h0 => h (sub_eq_zero.mp (by simpa using h0 : diff A = 0))
  obtain ⟨f, hf, _⟩ := Submodule.exists_le_ker_of_notMem hne
  apply hf
  have hpoly : AnalyticOnNhd ℂ (fun B => f (diff B)) Set.univ := by
    simp only [diff, map_sub, map_sum, map_smul, smul_eq_mul, power]
    intro X _
    apply AnalyticAt.sub
    · refine Finset.analyticAt_fun_sum _ fun x _ => ?_
      refine (Finset.analyticAt_fun_prod _ ?_).mul analyticAt_const
      exact fun j _ => UnitaryDensity.entry_analytic _ _ X
    · refine Finset.analyticAt_fun_sum _ fun x _ => ?_
      refine (Finset.analyticAt_fun_prod _ ?_).mul analyticAt_const
      exact fun j _ => UnitaryDensity.entry_analytic _ _ X
  have hz : ∀ U : unitary (Mat s), f (diff U.val) = 0 := by
    intro U
    unfold diff
    rw [hu U i k, sub_self, map_zero]
  exact congrFun (UnitaryDensity.unitary_uniqueness _ hpoly hz) A

def erase (v : Fin s) : Mat s :=
  Matrix.of fun i j => if i = j ∧ i ≠ v then 1 else 0

theorem power_erase (v : Fin s) (a x : Word b s) :
    power (erase v) a x = if a = x ∧ v ∉ Set.range a then 1 else 0 := by
  simp only [power, erase, Matrix.of_apply, Fintype.prod_boole]
  have he : (∀ j, a j = x j ∧ a j ≠ v) ↔ (a = x ∧ v ∉ Set.range a) := by
    constructor
    · intro h
      exact ⟨funext fun j => (h j).1, fun ⟨j, hj⟩ => (h j).2 hj⟩
    · rintro ⟨rfl, h⟩ j
      exact ⟨rfl, fun hj => h ⟨j, hj⟩⟩
  simp only [he]

theorem missing_letter {M : Kernel b s E}
    (h : ∀ A, Intertwines M A) {a e : Word b s} {v : Fin s}
    (he : v ∈ Set.range e) (ha : v ∉ Set.range a) : M a e = 0 := by
  have hv := h (erase v) a e
  have he0 (y : Word b s) : power (erase v) y e = 0 := by
    rw [power_erase, if_neg]
    rintro ⟨rfl, hne⟩
    exact hne he
  simpa [he0, power_erase, ha, ite_smul] using hv

theorem permute_of_cover {a e : Word b s} (he : Function.Injective e)
    (ha : Set.range e ⊆ Set.range a) : ∃ σ : Perm b, e ∘ σ = a := by
  have hc : ∀ j, ∃ t, a t = e j := fun j => ha ⟨j, rfl⟩
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro i j hij
    exact he ((hf i).symm.trans ((congrArg a hij).trans (hf j)))
  let σ := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨σ.symm, funext fun j => ?_⟩
  exact (hf (σ.symm j)).symm.trans (congrArg a (σ.apply_symm_apply j))

theorem column_support {M : Kernel b s E}
    (h : ∀ A, Intertwines M A) (a : Word b s) {e : Word b s}
    (he : Function.Injective e) (ha : a ∉ Set.range fun σ : Perm b => e ∘ σ) :
    M a e = 0 := by
  by_contra hne
  apply ha
  apply permute_of_cover he
  intro v hv
  by_contra hva
  exact hne (missing_letter h hv hva)

def relabel (f : Fin s → Fin s) : Mat s :=
  Matrix.of fun i j => if i = f j then 1 else 0

theorem power_relabel (f : Fin s → Fin s) (i x : Word b s) :
    power (relabel f) i x = if i = f ∘ x then 1 else 0 := by
  simp only [power, relabel, Matrix.of_apply, Fintype.prod_boole, funext_iff, Function.comp_apply]
  split <;> simp_all

theorem collapse {M : Kernel b s E} (h : ∀ A, Intertwines M A)
    (i e : Word b s) (f : Fin s → Fin s) :
    M i (f ∘ e) = ∑ x, if i = f ∘ x then M x e else 0 := by
  have ht := h (relabel f) i e
  simpa [power_relabel, ite_smul] using ht.symm

/-- Explicit operator-valued Schur–Weyl commutant formula. No averaging
or scalar commutativity of the entries of M is required. -/
theorem stable_commutant {M : Kernel b s E}
    (hu : ∀ U : unitary (Mat s), Intertwines M U.val)
    {e : Word b s} (he : Function.Injective e) (i k : Word b s) :
    M i k = Moments.permutationExpansion (fun σ => M (e ∘ σ) e) i k := by
  have h := intertwines_all hu
  let f := Function.extend e k id
  have hf : f ∘ e = k := funext fun j => he.extend_apply k id j
  have hc := collapse h i e f
  rw [hf] at hc
  rw [hc, Moments.permutationExpansion]
  symm
  have inj : Function.Injective fun σ : Perm b => e ∘ σ := by
    intro σ τ hστ
    exact Equiv.ext fun j => he (congrFun hστ j)
  apply Fintype.sum_of_injective _ inj
  · intro a ha
    simp [column_support h a he ha]
  · intro σ
    rw [← Function.comp_assoc, hf]
    simp [funext_iff]

/-- The two equalities (H.2) simultaneously, with denominator a^b cleared.
The injection lists b disjoint test sets of cardinality a. -/
theorem invariant_coefficients {M : Kernel b s E}
    (hu : ∀ U : unitary (Mat s), Intertwines M U.val) (hbs : b ≤ s)
    {a : ℕ} (e : Fin b × Fin a ↪ Fin s) :
    ∃ c : Perm b → E,
      (∀ i k, M i k = Moments.permutationExpansion c i k) ∧
      (∀ π, (∑ z : Fin b → Fin a, M (fun j => e (j,z j))
        ((fun j => e (j,z j)) ∘ (π : Perm b).symm)) = (a^b) • c π) := by
  let i₀ := Fin.castLEEmb hbs
  let c := fun σ : Perm b => M (i₀ ∘ σ) i₀
  have hm : ∀ i k, M i k = Moments.permutationExpansion c i k :=
    stable_commutant hu i₀.injective
  refine ⟨c, hm, fun π => ?_⟩
  simp_rw [hm]
  simpa only [Fintype.card_fin] using Moments.isolate_average c π e

end FourierSchur.Haar

end
end

-- Haar Triangle
section

/-! # Loop counting under endpoint reconnection in H.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder
open Equiv.Perm
variable {V W : Type*} [Fintype V] [Fintype W]

theorem orbit_step (p : Equiv.Perm V) (x : V) : orbit p (p x) = orbit p x :=
  Quotient.sound (SameCycle.refl p x).apply_left

theorem orbit_covered (p : Equiv.Perm V) : Function.Surjective (orbit p) := by
  intro y
  exact Quotient.exists_rep y

theorem cycles_le (p : Equiv.Perm V) : Nat.card (OrbitOf p) ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ (orbit_covered p)

theorem cycles_distance (p : Equiv.Perm V) :
    Nat.card (OrbitOf p) + distance p = Fintype.card V := by
  unfold distance
  exact Nat.add_sub_of_le (cycles_le p)

variable [DecidableEq V]

/-- Swapping the successors of vertices on distinct cycles joins their cycles. -/
theorem join_orbit (p : Equiv.Perm V) {i j : V} (h : ¬p.SameCycle i j) :
    orbit (p * Equiv.swap i j) i = orbit (p * Equiv.swap i j) j := by
  let q := p * Equiv.swap i j
  have go (n : ℕ) (x : V) (hs : p.SameCycle x i) (hn : (p^n) x = i) :
      orbit q x = orbit q i := by
    induction n generalizing x with
    | zero => simp only [pow_zero,one_apply] at hn; rw [hn]
    | succ n ih =>
      by_cases hx : x = i
      · rw [hx]
      have hj : x ≠ j := by rintro rfl; exact h hs.symm
      rw [pow_succ,mul_apply] at hn
      rw [← orbit_step q x,show q x = p x by
        simp [q,Equiv.swap_apply_of_ne_of_ne hx hj]]
      exact ih (p x) hs.apply_left hn
  have hs : p.SameCycle (p i) i := (SameCycle.refl p i).apply_left
  obtain ⟨n,hn⟩ := hs.exists_nat_pow_eq
  exact (go n _ hs hn).symm.trans (by simpa [q] using orbit_step q j)

theorem join_strict (p : Equiv.Perm V) {i j : V} (h : ¬p.SameCycle i j) :
    distance p < distance (p * Equiv.swap i j) := by
  let q := p * Equiv.swap i j
  have he : orbit q i = orbit q j := join_orbit p h
  have step (x : V) : orbit q (p x) = orbit q x := by
    by_cases hxi : x = i
    · subst x
      rw [show p i = q j by simp [q],orbit_step,he]
    by_cases hxj : x = j
    · subst x
      rw [show p j = q i by simp [q],orbit_step,he]
    rw [show p x = q x by simp [q,Equiv.swap_apply_of_ne_of_ne hxi hxj],orbit_step]
  let f : OrbitOf p → OrbitOf q :=
    Quotient.lift (orbit q) (fun _ _ hxy => invariant_of_step p (orbit q) step hxy)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := orbit_covered q y
    exact ⟨orbit p x,rfl⟩
  have hn : ¬ Function.Injective f := fun hf => h (Quotient.exact
    (hf (a₁:=orbit p i) (a₂:=orbit p j) he))
  have hc : Nat.card (OrbitOf q) < Nat.card (OrbitOf p) := by
    let _ := Fintype.ofFinite (OrbitOf p)
    let _ := Fintype.ofFinite (OrbitOf q)
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_surjective_not_injective f hs hn
  change distance p < distance q
  have := cycles_distance p
  have := cycles_distance q
  omega

theorem split_step {p : Equiv.Perm V} {i : V} (h : p i ≠ i) :
    distance (p * Equiv.swap i (p i)) < distance p := by
  let q := p * Equiv.swap i (p i)
  have hx : q (p i) = p i := by simp [q]
  have hd := join_strict q (i:=i) (j:=p i) (fun he => h (he.eq_of_right hx).symm)
  simpa only [q,mul_assoc,Equiv.swap_mul_self,mul_one] using hd

omit [DecidableEq V] in
theorem triangle (p q : Equiv.Perm V) : distance (p*q) ≤ distance p + distance q := by
  classical
  induction q using WellFounded.induction (measure (fun z : Equiv.Perm V => distance z)).wf with
  | h q ih =>
    by_cases he : q = 1
    · simp [he,distance_one]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show ⇑q ≠ ⇑(1 : Equiv.Perm V) from
      fun hf => he (Equiv.ext (congrFun hf)))
    have hs := split_step (p:=q) (i:=i) hi
    have hq := ih _ hs
    have ht := distance_step (p*q) i (q i)
    rw [mul_assoc] at ht
    omega

omit [DecidableEq V] in
theorem loop_budget (p q : Equiv.Perm V) (hp : Nat.card (OrbitOf p) ≤ 1) :
    Nat.card (OrbitOf (p*q)) ≤ distance q + 1 := by
  have ht := triangle (p*q) q⁻¹
  rw [mul_inv_cancel_right,distance_inv] at ht
  have := cycles_distance p
  have := cycles_distance (p*q)
  omega

omit [DecidableEq V] in
theorem parallel_distance (p : Equiv.Perm V) (q : Equiv.Perm W) :
    distance (Equiv.sumCongr p q) ≤ distance p + distance q := by
  let t := Equiv.sumCongr p q
  let k : V ⊕ W → OrbitOf p ⊕ OrbitOf q :=
    Sum.elim (Sum.inl ∘ orbit p) (Sum.inr ∘ orbit q)
  have hk (x) : k (t x) = k x := by
    cases x <;> simp [k,t,orbit_step]
  let f : OrbitOf t → OrbitOf p ⊕ OrbitOf q :=
    Quotient.lift k (fun _ _ hxy => invariant_of_step t k hk hxy)
  have hs : Function.Surjective f := by
    rintro (x | y)
    · obtain ⟨u,rfl⟩ := orbit_covered p x
      exact ⟨orbit t (.inl u),rfl⟩
    · obtain ⟨v,rfl⟩ := orbit_covered q y
      exact ⟨orbit t (.inr v),rfl⟩
  have hc := Nat.card_le_card_of_surjective _ hs
  rw [Nat.card_sum] at hc
  have hp := cycles_distance p
  have hq := cycles_distance q
  have ht := cycles_distance t
  rw [Fintype.card_sum] at ht
  change distance t ≤ _
  omega

end FourierSchur.HaarOrder

end
end

-- Haar Wick
section

/-!
# The ordered Wick expansion in Appendix H.2
The matching list depends only on the list of occurrences, even if the
operators, their labels and the two vacuum factors vary.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarWick
open Finset
variable {V E : Type*}

abbrev Pairs (V : Type*) := List (V × V)

def vertices : Pairs V → List V
  | [] => []
  | (i,j)::P => i :: j :: vertices P

def weight (c : V → V → ℂ) : Pairs V → ℂ
  | [] => 1
  | (i,j)::P => c i j * weight c P

theorem erase_perm (L : List V) (i : Fin L.length) :
    (L.get i :: L.eraseIdx i.val).Perm L := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons x L ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.val_succ,List.eraseIdx_cons_succ]
      exact (List.Perm.swap _ _ _).trans ((ih j).cons _)

variable [Ring E] [Algebra ℂ E]

structure Rule (V E : Type*) [Ring E] [Algebra ℂ E] where
  bra : E
  ket : E
  field : V → E
  lower : V → E
  cov : V → V → ℂ
  init : ∀ x, bra * field x = bra * lower x
  last : ∀ x, lower x * ket = 0
  move : ∀ x y, lower x * field y = field y * lower x + cov x y • (1 : E)

namespace Rule

variable (R : Rule V E)

def suffix (L : List V) : E := (L.map R.field).prod * R.ket

def value (L : List V) : E := R.bra * R.suffix L

theorem suffix_cons (x : V) (L : List V) :
    R.suffix (x::L) = R.field x * R.suffix L := by
  simp [suffix,mul_assoc]

theorem commute_lower (x : V) (L : List V) :
    R.lower x * R.suffix L =
      ∑ i : Fin L.length, R.cov x (L.get i) • R.suffix (L.eraseIdx i.val) := by
  induction L with
  | nil => simp [suffix,R.last]
  | cons y L ih =>
    rw [suffix_cons, ← mul_assoc, R.move, add_mul, mul_assoc, ih, smul_mul_assoc, one_mul,
      add_comm]
    conv_rhs =>
      change ∑ i : Fin (L.length + 1), R.cov x ((y::L).get i) • R.suffix ((y::L).eraseIdx i.val)
      rw [Fin.sum_univ_succ]
    simp [List.eraseIdx_cons_succ,suffix_cons,mul_sum,mul_smul_comm]

theorem contract (x : V) (L : List V) :
    R.value (x::L) = ∑ i : Fin L.length,
      R.cov x (L.get i) • R.value (L.eraseIdx i.val) := by
  unfold value
  rw [suffix_cons, ← mul_assoc, R.init,mul_assoc,commute_lower]
  simp only [mul_sum,mul_smul_comm]

end Rule

/-- Every occurrence is paired and the number of terms is at most a
factorial. All patterns are chosen before the operators or their labels. -/
theorem expansion (L : List V) :
    ∃ n : ℕ, n ≤ L.length.factorial ∧ ∃ P : Fin n → Pairs V,
      (∀ a, (vertices (P a)).Perm L) ∧
      ∀ R : Rule V E,
        R.value L = (∑ a, weight R.cov (P a)) • (R.bra * R.ket) := by
  induction L using WellFounded.induction (measure (fun L : List V => L.length)).wf with
  | h L ih =>
    cases L with
    | nil =>
      refine ⟨1,by simp,fun _ => [],fun _ => .refl _, fun R => ?_⟩
      simp [Rule.value,Rule.suffix,weight]
    | cons x L =>
      have h (i : Fin L.length) := ih (L.eraseIdx i.val)
        (by change (L.eraseIdx i.val).length < (x::L).length
            have := List.length_eraseIdx_add_one i.isLt
            simp only [List.length_cons]
            omega)
      choose n hn P hp hw using h
      let T := Σ i : Fin L.length, Fin (n i)
      let e := Fintype.equivFin T
      let pairs (a : T) : Pairs V := (x,L.get a.1) :: P a.1 a.2
      refine ⟨Fintype.card T,?_,fun i => pairs (e.symm i),?_,?_⟩
      · simp only [T,Fintype.card_sigma,Fintype.card_fin,List.length_cons,Nat.factorial_succ]
        calc
          _ ≤ ∑ _ : Fin L.length, L.length.factorial := by
            apply sum_le_sum
            intro i _
            apply (hn i).trans
            apply Nat.factorial_le
            have := List.length_eraseIdx_add_one i.isLt
            omega
          _ = L.length * L.length.factorial := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      · intro i
        let a := e.symm i
        exact ((((hp a.1 a.2).cons _).trans (erase_perm L a.1)).cons x)
      · intro R
        rw [e.symm.sum_comp (fun a => weight R.cov (pairs a)), Fintype.sum_sigma,
          Rule.contract, sum_smul]
        apply sum_congr rfl
        intro i _
        rw [hw i,smul_smul]
        simp only [pairs,weight,mul_sum]

end FourierSchur.HaarWick

end
end

-- Haar Merge
section

/-! # Contracting adjacent cycle edges in the full assignment sum (H.2) -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarOrder

open Finset
variable {V I E : Type*} [DecidableEq V] [Fintype V] [Fintype I] [Ring E]

abbrev Family (V I E : Type*) := V → Matrix I I E

def blocks (X : Family V I E) : Blocks V I E := fun i _ a b => X i a b

omit [DecidableEq V] [Fintype V] [Fintype I] in
theorem blocks_eq (A : Blocks V I E) (p : Equiv.Perm V) (z : V → I) (l : List V) :
    product (blocks (fun i => Matrix.of (A i (p i)))) p z l = product A p z l := rfl

/-- Exchanging an independent uniform coordinate with the i-th coordinate
preserves the sum. This lets us keep the set of all assignments unchanged. -/
theorem sum_update (i : V) (f : (V → I) → E) :
    Fintype.card I • (∑ z, f z) = ∑ z, ∑ a, f (Function.update z i a) := by
  let sw := fun x : (V → I) × I => (Function.update x.1 i x.2, x.1 i)
  have hi : Function.Involutive sw := by
    rintro ⟨z,a⟩
    simp [sw]
  have h := Equiv.sum_comp (hi.toPerm sw) (fun x => f x.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [Function.Involutive.coe_toPerm, sw, sum_const, card_univ, sum_nsmul] using h.symm

theorem singleton_factor [DecidableEq I] (X : Family V I E)
    (p : Equiv.Perm V) (i : V) (l : List V) (hi : i ∉ l) (hp : p i = i) :
    Fintype.card I • tour (blocks X) p (i :: l) =
      Matrix.trace (X i) * tour (blocks X) p l := by
  unfold tour
  rw [sum_update i, mul_sum]
  apply sum_congr rfl
  intro z _
  have hs (a : I) : product (blocks X) p (Function.update z i a) l =
      product (blocks X) p z l := by
    unfold product
    congr 1
    apply List.map_congr_left
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi hj
    have hpi : p j ≠ i := fun he => hji (p.injective (he.trans hp.symm))
    simp [term, Function.update_of_ne hji, Function.update_of_ne hpi]
  simp only [product] at hs ⊢
  simp only [List.map_cons, List.prod_cons, hs]
  simp [term, blocks, hp, Matrix.trace, sum_mul]

/-- Replace the two successive edges j → i and i → p(i) by their matrix product. -/
def merged (X : Family V I E) (i j : V) : Family V I E :=
  Function.update X j (X j * X i)

omit [Fintype V] in
theorem product_away (X : Family V I E) (p : Equiv.Perm V)
    (z : V → I) (a : I) (i j : V) (hp : p j = i) (L : List V)
    (hi : i ∉ L) (hj : j ∉ L) :
    product (blocks X) p (Function.update z i a) L =
    product (blocks (merged X i j)) (splice p i j) z L := by
  unfold product
  congr 1
  apply List.map_congr_left
  intro k hk
  have hki : k ≠ i := by rintro rfl; exact hi hk
  have hkj : k ≠ j := by rintro rfl; exact hj hk
  have hpi : p k ≠ i := fun he => hkj (p.injective (he.trans hp.symm))
  simp [term, blocks, merged, splice, Equiv.swap_apply_of_ne_of_ne hki hkj,
    Function.update_of_ne hki, Function.update_of_ne hkj, Function.update_of_ne hpi]

theorem merge_adjacent (X : Family V I E) (p : Equiv.Perm V)
    (i j : V) (hp : p j = i) (P Q : List V)
    (hn : (P ++ j :: i :: Q).Nodup) :
    Fintype.card I • tour (blocks X) p (P ++ j :: i :: Q) =
      tour (blocks (merged X i j)) (splice p i j) (P ++ j :: Q) := by
  obtain ⟨hji, hjp, hjq, hip, hiq⟩ := distinct hn
  have hpi : p i ≠ i := fun he => hji (p.injective (hp.trans he.symm))
  unfold tour
  rw [sum_update i]
  apply sum_congr rfl
  intro z _
  have hP (a : I) := product_away X p z a i j hp P hip hjp
  have hQ (a : I) := product_away X p z a i j hp Q hiq hjq
  simp only [product] at hP hQ ⊢
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, hP, hQ]
  have h₁ (a : I) : term (blocks X) p (Function.update z i a) j = X j (z j) a := by
    simp [term, blocks, hp, Function.update_of_ne hji]
  have h₂ (a : I) : term (blocks X) p (Function.update z i a) i = X i a (z (p i)) := by
    simp [term, blocks, Function.update_of_ne hpi]
  have h₃ : term (blocks (merged X i j)) (splice p i j) z j =
      ∑ a, X j (z j) a * X i a (z (p i)) := by
    simp [term, blocks, merged, splice, Matrix.mul_apply]
  simp only [h₁, h₂, h₃, mul_sum, sum_mul, mul_assoc]

end FourierSchur.HaarOrder

end
end

-- Fock Domain
section

/-! # The algebraic domain inside the Hilbert space

All the data and oscillator operators restrict to this single dense
domain. Their algebraic stars are their adjoints in the inner product
identity on that domain. No boundedness assumption on an operator is needed.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockDomain

open FourierSchur.Fock
open scoped Classical

abbrev Hilbert (X : Type*) := lp (fun _ : X => ℂ) 2

variable {X : Type*}

theorem mem_square (v : Vec X) : Memℓp (fun i => v i) 2 := by
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := v.support)
  intro i hi
  simp [Finsupp.notMem_support_iff.mp hi]

def inclusion (X : Type*) : Vec X →ₗ[ℂ] Hilbert X where
  toFun v := ⟨fun i => v i, mem_square v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inclusion_apply (v : Vec X) (i : X) : inclusion X v i = v i := rfl

theorem inclusion_injective (X : Type*) : Function.Injective (inclusion X) := by
  intro v w h
  ext i
  exact congrArg (fun z : Hilbert X => z i) h

theorem inclusion_single (i : X) (c : ℂ) :
    inclusion X (Finsupp.single i c) = lp.single 2 i c := by
  ext j
  simp [inclusion_apply, Finsupp.single_apply, lp.single_apply, Pi.single_apply, eq_comm]

def domain (X : Type*) : Submodule ℂ (Hilbert X) := LinearMap.range (inclusion X)

theorem domain_dense (X : Type*) : Dense (domain X : Set (Hilbert X)) := by
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
    (Filter.Eventually.of_forall ?_)
  intro s
  refine ⟨∑ i ∈ s, Finsupp.single i (v i), ?_⟩
  simp only [map_sum, inclusion_single]

theorem hilbert_pairing (v w : Vec X) :
    inner ℂ (inclusion X v) (inclusion X w) = pairing v w := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := v.support)]
  · simp only [pairing, Finsupp.sum, inclusion_apply, RCLike.inner_apply, mul_comm]
    rfl
  · intro i hi
    simp [inclusion_apply, Finsupp.notMem_support_iff.mp hi]

def ontoDomain (X : Type*) : Vec X ≃ₗ[ℂ] domain X :=
  LinearEquiv.ofInjective _ (inclusion_injective X)

def restrict (a : Op X) : Module.End ℂ (domain X) :=
  (ontoDomain X).conj (act a)

theorem invariant (a : Op X) (v : Vec X) :
    ((restrict a (ontoDomain X v)) : Hilbert X) = inclusion X (act a v) := by
  simp only [restrict, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem star_on_domain (a : Op X) (v w : domain X) :
    inner ℂ ((restrict a v) : Hilbert X) (w : Hilbert X) =
      inner ℂ (v : Hilbert X) ((restrict (star a) w) : Hilbert X) := by
  obtain ⟨v, rfl⟩ := (ontoDomain X).surjective v
  obtain ⟨w, rfl⟩ := (ontoDomain X).surjective w
  rw [invariant, invariant]
  change inner ℂ _ (inclusion X w) = inner ℂ (inclusion X v) _
  rw [hilbert_pairing, hilbert_pairing, adjoint_pairing]

end FourierSchur.FockDomain

end
end
