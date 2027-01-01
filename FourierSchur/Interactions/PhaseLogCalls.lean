import FourierSchur.Interactions.CollectiveOperators
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import FourierSchur.Discretization.GridCutoffKernel
import FourierSchur.Foundations.Encodings
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import FourierSchur.QueryCircuits.QueryKeyBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import FourierSchur.RepresentationTheory.CharacterIsomorphism
import FourierSchur.Synthesis.DenseLibrary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.NatCard

-- Phase Log Calls
section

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
    run S (l ++ r) = run S r * run S l := by
  induction l with
  | nil => simp [run]
  | cons q l h => rw [List.cons_append,run,run,h,mul_assoc]

def pair (j : ℕ) (a : ℝ) : List Query :=
  if Even j then [⟨a,false,false⟩,⟨a,true,true⟩] else [⟨a,true,false⟩,⟨a,false,true⟩]

omit [DecidableEq ι] [Fintype ι] in
theorem transpose_query (T : Matrix ι ι ℂ) : (T.map star)ᴴ = Tᵀ := by
  ext i j
  simp

theorem run_pair (S : ℝ → Matrix ι ι ℂ) (j : ℕ) (a : ℝ) :
    run S (pair j a) = signedQ j (S a) := by
  unfold pair signedQ
  split
  · simp [run,gate,Q]
    exact congrArg (· * S a) (transpose_query (S a))
  · simp [run,gate,Q,Matrix.conjTranspose_mul, Matrix.transpose_conjTranspose]

def series (f : ℕ → List Query) : ℕ → List Query
  | 0 => []
  | n+1 => series f n ++ f n

theorem run_series (S : ℝ → Matrix ι ι ℂ) (f : ℕ → List Query) (n : ℕ) :
    run S (series f n) = sequence (fun i => run S (f i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series,run_append,ih,Transport.sequence]

theorem series_length (f : ℕ → List Query) (n k : ℕ) (h : ∀ i, (f i).length = k) :
    (series f n).length = n*k := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,List.length_append,ih,h,Nat.succ_mul]

def segment (a b : ℝ) (p : ℕ) : List Query :=
  series (fun j => pair j (node a b p (j+1))) (p-1)

def script (t : ℕ → ℝ) (m p : ℕ) : List Query :=
  series (fun i => segment (t i) (t (i+1)) p) m ++ [⟨t m,false,false⟩]

theorem run_segment (S : ℝ → Matrix ι ι ℂ) (a b : ℝ) (p : ℕ) :
    run S (segment a b p) = piece S a b p := by
  simp only [segment,run_series,run_pair,piece]

theorem run_script (S : ℝ → Matrix ι ι ℂ) (t : ℕ → ℝ) (m p : ℕ) :
    run S (script t m p) = corrected S t m p := by
  simp [script,run_append,run,gate,run_series,run_segment,corrected]

theorem queries (t : ℕ → ℝ) (m p : ℕ) :
    (script t m p).length = m*((p-1)*2)+1 := by
  rw [script,List.length_append]
  congr 1
  refine series_length _ _ _ fun i => ?_
  unfold segment
  exact series_length _ _ _ fun j => by unfold pair; split <;> rfl

theorem queries_bound (t : ℕ → ℝ) (m p : ℕ) :
    ((script t m p).length : ℝ) ≤ 2*m*(p:ℝ)+1 := by
  rw [queries]
  push_cast
  have h : ((p-1:ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

theorem node_mem {a b h : ℝ} (ha : a ∈ Icc h 0) (hb : b ∈ Icc h 0) (p j : ℕ) :
    node a b p j ∈ Icc h 0 := by
  let t := (Real.sin (θ p j / 2))^2
  have ht : 0 ≤ t := sq_nonneg _
  have hu : t ≤ 1 := by
    unfold t
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [show node a b p j = (1-t) • a + t • b by simp only [node,t,smul_eq_mul]; ring]
  exact convex_Icc h 0 ha hb (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)

def Inside (h : ℝ) (l : List Query) : Prop := ∀ q ∈ l, q.parameter ∈ Icc h 0

theorem series_inside {h : ℝ} (f : ℕ → List Query) (n : ℕ)
    (hf : ∀ i, Inside h (f i)) : Inside h (series f n) := by
  intro q hq
  induction n with
  | zero => simp [series] at hq
  | succ n ih =>
    rw [series,List.mem_append] at hq
    exact hq.elim ih (hf n q)

theorem script_inside {h : ℝ} {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Icc h 0)
    (m p : ℕ) : Inside h (script t m p) := by
  intro q hq
  rw [script,List.mem_append] at hq
  rcases hq with hq|hq
  · refine series_inside _ m ?_ q hq
    intro i
    refine series_inside _ (p-1) ?_
    intro j r hr
    have hnode := node_mem (ht i) (ht (i+1)) p (j+1)
    simp only [pair] at hr
    split at hr <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hr <;>
      rcases hr with rfl|rfl <;> exact hnode
  · rw [List.mem_singleton] at hq
    rw [hq]
    exact ht m

end FourierSchur.PhaseLogCalls

end
end

-- Phase Taylor
section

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
    ‖coefficient L c n‖ * R^n ≤ M := by
  have ht : Tendsto (fun r : ℝ => ‖coefficient L c n‖ * r^n) (𝓝[<] R)
      (𝓝 (‖coefficient L c n‖ * R^n)) :=
    tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.pow n))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hr] with r h
  have hi := closedBall_subset_ball (x := (c:ℂ)) h.2
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h.1
    (hL.diffContOnCl_ball hi) (fun z hz => hb z (hi (sphere_subset_closedBall hz)))
  have hf : 0 < (n.factorial:ℝ) := by positivity
  rw [coefficient, norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
  exact (inv_mul_le_iff₀ hf).mpr ((le_div_iff₀ (pow_pos h.1 n : 0 < r^n)).mp hd)

def phaseCoeff (L : ℂ → ℂ) (c : ℝ) (n : ℕ) : ℝ := (coefficient L c n).im / 2

theorem phase_series {L : ℂ → ℂ} {R c x : ℝ}
    (hL : DifferentiableOn ℂ L (ball (c : ℂ) R)) (hx : |x-c| < R) :
    HasSum (fun n => phaseCoeff L c n * (x-c)^n) ((L x).im/2) := by
  have hz : (x : ℂ) ∈ ball (c : ℂ) R := by
    simpa only [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hx
  have hs := (Complex.hasSum_im (Complex.hasSum_taylorSeries_on_ball hL hz)).div_const 2
  convert! hs using 1
  funext n
  simp only [smul_eq_mul, ← Complex.ofReal_sub, ← Complex.ofReal_pow, phaseCoeff,
    coefficient, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

def phasePoly (L : ℂ → ℂ) (c θ : ℝ) (p : ℕ) : ℝ[X] :=
  Polynomial.C θ + ∑ i ∈ range p, Polynomial.C (phaseCoeff L c i) *
    (Polynomial.X - Polynomial.C c)^i

theorem phasePoly_degree (L : ℂ → ℂ) (c θ : ℝ) {p : ℕ} (hp : 0 < p) :
    (phasePoly L c θ p).natDegree < p := by
  unfold phasePoly
  refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
  · simpa only [Polynomial.natDegree_C] using hp
  refine lt_of_le_of_lt (b:=p-1) ?_ (by omega)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hY : (Polynomial.X - Polynomial.C c).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  refine (Polynomial.natDegree_pow_le_of_le i hY).trans ?_
  have hh := mem_range.mp hi
  omega

theorem segment_radius {a b c D t : ℝ} (ha : |a-c| ≤ D) (hb : |b-c| ≤ D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |a+(b-a)*t-c| ≤ D := by
  rw [show a+(b-a)*t-c = (1-t)*(a-c)+t*(b-c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)).trans_eq (by ring)

theorem phase_tail {L : ℂ → ℂ} {M R c q a b θ : ℝ} (hr : 0 < R) (_hm : 0 ≤ M)
    (hq : 0 ≤ q) (hq' : q < 1) (hL : DifferentiableOn ℂ L (ball (c:ℂ) R))
    (hc : ∀ n : ℕ, 0 < n → |phaseCoeff L c n| * R^n ≤ M)
    (ha : |a-c| ≤ q*R) (hb : |b-c| ≤ q*R) (p : ℕ) (hp : 0 < p) :
    Transport.LocalApprox (fun x : ℝ => θ + (L x).im/2) p (M*q^p*(1-q)⁻¹) a b := by
  refine ⟨phasePoly L c θ p,phasePoly_degree L c θ hp,?_⟩
  intro t ht
  let x := a + (b-a)*t
  have hx : |x-c| ≤ q*R := segment_radius ha hb ht
  have hlt := hx.trans_lt (mul_lt_of_lt_one_left hr hq')
  have hs := (hasSum_nat_add_iff' p).mpr (phase_series hL hlt)
  have hg := (hasSum_geometric_of_lt_one hq hq').mul_left (M*q^p)
  have hd := hs.norm_le_of_bounded hg (fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      _ ≤ |phaseCoeff L c (i+p)| * (q*R)^(i+p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
      _ = |phaseCoeff L c (i+p)| * R^(i+p) * q^(i+p) := by rw [mul_pow]; ring
      _ ≤ M*q^(i+p) := mul_le_mul_of_nonneg_right (hc (i+p) (by omega)) (by positivity)
      _ = _ := by rw [pow_add]; ring)
  rw [Real.norm_eq_abs] at hd
  simp only [phasePoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow,
    add_sub_add_left_eq_sub]
  exact hd

theorem taylor_phase {L : ℂ → ℂ} {M R c θ a b : ℝ} (hr : 0 < R) (hm : 0 ≤ M)
    (hL : DifferentiableOn ℂ L (Metric.ball (c : ℂ) R))
    (hb : ∀ z ∈ Metric.ball (c : ℂ) R, ‖L z‖ ≤ M)
    (ha : |a-c| ≤ (4/5)*R) (ha' : |b-c| ≤ (4/5)*R) (p : ℕ) (hp : 0 < p) :
    Transport.LocalApprox (fun x : ℝ => θ + (L x).im/2) p (5*M*(4/5)^p) a b := by
  rw [show 5*M*(4/5)^p = M*(4/5)^p*(1-4/5)⁻¹ by ring]
  refine phase_tail hr hm (by norm_num) (by norm_num) hL ?_ ha ha' p hp
  intro n _
  refine le_trans ?_ (coefficient_bound hr hL hb n)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [phaseCoeff, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [Complex.abs_im_le_norm (coefficient L c n), norm_nonneg (coefficient L c n)]

theorem exp_domination (p : ℕ) :
    (p:ℝ)*(4/5)^p ≤ 10*Real.exp (-(p:ℝ)/10) := by
  have hb : (4:ℝ)/5 ≤ Real.exp (-1/5) := by linarith [Real.add_one_le_exp (-1/5)]
  have hc : (p:ℝ) ≤ 10 * Real.exp (p/10) := by linarith [Real.add_one_le_exp (p/10)]
  refine (mul_le_mul hc (pow_le_pow_left₀ (by norm_num) hb p) (by positivity)
    (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem fixed_order {A C M L : ℝ} (hL : 1 ≤ L) {m p : ℕ}
    (hm : (m:ℝ) ≤ C*L) (hM : 0 ≤ M) (hM' : M ≤ Real.exp (C*L))
    (hp : 10*(A + 2*C + 100)*L ≤ p) :
    2 * (m:ℝ) * p * (5*M*(4/5)^p) ≤ Real.exp (-A*L) := by
  have hm' : (m:ℝ) ≤ Real.exp (C*L) := by linarith [Real.add_one_le_exp (C*L)]
  have h100 : 100 ≤ Real.exp (100*L) := by linarith [Real.add_one_le_exp (100*L)]
  calc
    _ = 10 * ((m:ℝ)*M) * (p*(4/5)^p) := by ring
    _ ≤ 10 * (Real.exp (C*L) * Real.exp (C*L)) * (10 * Real.exp (-(p:ℝ)/10)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul hm' hM' hM (by positivity)) (by norm_num))
        (exp_domination p) (by positivity) (by positivity)
    _ = 100 * (Real.exp (C*L) * Real.exp (C*L) * Real.exp (-(p:ℝ)/10)) := by ring
    _ ≤ Real.exp (100*L) * (Real.exp (C*L) * Real.exp (C*L) * Real.exp (-(p:ℝ)/10)) :=
      mul_le_mul_of_nonneg_right h100 (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith

theorem choose_order {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ (m : ℕ) (M : ℝ),
        (m:ℝ) ≤ C*L → 0 ≤ M → M ≤ Real.exp (C*L) →
          2 * (m:ℝ) * p * (5*M*(4/5)^p) ≤ Real.exp (-A*L) := by
  let D := 5*(A + 2*C + 100)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2*D + 3,by positivity,fun L hL => ?_⟩
  have h0 : 0 ≤ D*L := mul_nonneg hD.le (by linarith)
  refine ⟨2*⌈D*L⌉₊ + 1, ⟨⌈D*L⌉₊,rfl⟩, ?_,fun m M hm hM hM' => ?_⟩
  · push_cast
    linarith [Nat.ceil_lt_add_one h0]
  · apply fixed_order hL hm hM hM'
    push_cast
    have h := Nat.le_ceil (D*L)
    unfold D at h
    linarith

end FourierSchur.PhaseTaylor

end
end

-- Init Capacity
section

/-! # Algorithm 5.3. Linear bounds in L on the initial width and number of halvings -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.InitCapacity
open InitSchedule Real

variable {M r B : ℕ} {L A C : ℝ}

theorem binary (hL : 1 ≤ L) (hC : 0 ≤ C) (hm : (M:ℝ) ≤ exp (C*L)) :
    (Nat.clog 2 M:ℝ) ≤ 2*C*L + 1 := by
  let q := ⌈2*C*L⌉₊
  have h₁ : 2*C*L ≤ (q:ℝ) := Nat.le_ceil _
  have h₂ : (q:ℝ) ≤ 2*C*L + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*C*L)).le
  have h₃ : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h₄ : C*L ≤ (q:ℝ)*Real.log 2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) q)]
  have h₅ : (M:ℝ) ≤ 2^q := by
    apply hm.trans
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num),← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr h₄
  have h₆ := Nat.clog_le_of_le_pow (show M ≤ 2^q by exact_mod_cast h₅)
  exact (Nat.cast_le.mpr h₆).trans h₂

def factor (A C : ℝ) := 6*C + 4*A + 16

theorem enlarged (hr : r ≤ M) (hb : 0 < B) :
    Nat.clog 2 (r + Encoding.up r B) ≤ Nat.clog 2 M + 1 := by
  have hu : Encoding.up r B ≤ r := by
    by_contra! hh
    have h₁ := Nat.mul_le_mul_left B (show r+1 ≤ Encoding.up r B by omega)
    rw [Nat.mul_add,Nat.mul_one] at h₁
    have h₂ := (Encoding.up_bounds r B hb).2
    have h₃ := Nat.le_mul_of_pos_left r hb
    omega
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h := Nat.le_pow_clog (by decide : 1 < 2) M
  omega

theorem width (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hm : (M:ℝ) ≤ exp (C*L))
    (hr : r ≤ M) (hb : 0 < B) :
    (bits M (r + Encoding.up r B) (precision A L):ℝ)+1 ≤ factor A C * L := by
  have h₁ := binary hL hC hm
  have h₂ : (Nat.clog 2 (r + Encoding.up r B):ℝ) ≤ (Nat.clog 2 M:ℝ)+1 :=
    by exact_mod_cast enlarged hr hb
  have h₃ : (precision A L:ℝ) ≤ 2*(A+2)*L + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(A+2)*L)).le
  unfold bits cap factor
  push_cast
  linarith only [h₁,h₂,h₃,hL]

end FourierSchur.InitCapacity

end
end

-- Exterior Power Moment Brackets
section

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
    pinch f (blocks f B) = blocks f B := by
  ext i j
  by_cases e : f i = f j <;> simp [pinch,blocks,e]

omit [DecidableEq I] in
theorem blocks_separate (f : I → G) {B : G → Matrix I I A} {T : Matrix I I A}
    (h : ∀ g, Separate T (B g)) : Separate T (blocks f B) := by
  intro i j a b
  simp only [blocks,Matrix.of_apply]
  split
  · exact h _ _ _ _ _
  · exact Commute.zero_right _

theorem blocks_law (f : I → G) {B : G → Matrix I I A} (hb : ∀ g, Law (B g))
    (hd : ∀ g h, g ≠ h → Separate (B g) (B h)) (i j a b : I) (he : f a = f b) :
    blocks f B i j * blocks f B a b - blocks f B a b * blocks f B i j =
      (if i = b then blocks f B a j else 0) - (if a = j then blocks f B i b else 0) := by
  simp only [blocks,Matrix.of_apply,if_pos he]
  by_cases h₁ : f i = f j
  · rw [if_pos h₁]
    by_cases h₂ : f i = f a
    · rw [h₂,hb _ _ _ _ _,if_pos (h₂.symm.trans h₁),if_pos he]
    · have h₃ : i ≠ b := fun e => h₂ ((congrArg f e).trans he.symm)
      have h₄ : a ≠ j := fun e => h₂ (h₁.trans (congrArg f e).symm)
      rw [if_neg h₃,if_neg h₄,(hd _ _ h₂ i j a b).eq,sub_self,sub_self]
  · rw [if_neg h₁,zero_mul,mul_zero]
    have h₃ : i = b → f a ≠ f j := fun e h => h₁ ((congrArg f e).trans (he.symm.trans h))
    have h₄ : a = j → f i ≠ f b := fun e h => h₁ (h.trans (he.symm.trans (congrArg f e)))
    have hL : (if i = b then if f a = f j then B (f a) a j else 0 else 0) = 0 := by
      by_cases h : i = b
      · rw [if_pos h,if_neg (h₃ h)]
      · rw [if_neg h]
    rw [hL]
    by_cases e : a = j
    · rw [if_pos e,if_neg (h₄ e)]
    · rw [if_neg e]

variable [Fintype I]
def coupling (T C : Matrix I I A) := ∑ i, ∑ j, T i j * C j i

omit [DecidableEq I] in
theorem coupling_symm {T C : Matrix I I A} (h : Separate T C) :
    coupling T C = coupling C T := by
  unfold coupling
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => (h i j j i).eq

theorem commutator {T C : Matrix I I A} (h : Separate T C) (a b : I)
    (hl : ∀ i j, T i j * T a b - T a b * T i j =
      (if i = b then T a j else 0) - (if a = j then T i b else 0)) :
    coupling T C * T a b - T a b * coupling T C = (T*C - C*T) a b := by
  have ht (i j : I) : T i j * C j i * T a b - T a b * (T i j * C j i) =
      ((if i = b then T a j else 0) - (if a = j then T i b else 0)) * C j i := by
    rw [← hl,sub_mul,mul_assoc,← (h a b j i).eq,mul_assoc,mul_assoc]
  simp only [coupling,sum_mul,mul_sum,← sum_sub_distrib,ht,sub_mul,ite_mul,zero_mul]
  simp only [sum_sub_distrib,Matrix.sub_apply,Matrix.mul_apply]
  congr 1
  · rw [sum_comm]
    simp
  · simp
    exact sum_congr rfl fun i _ => (h i b a i).eq

theorem data_relation {T C : Matrix I I A} (h : Separate T C) (hl : Law T) :
    let X := Matrix.diagonal (fun _ : I => coupling T C)
    X*T - T*X = T*C - C*T := by
  ext a b
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  exact commutator h a b (fun i j => hl i j a b)

theorem aux_relation (f : I → G) {B : G → Matrix I I A} {T : Matrix I I A}
    (hb : ∀ g, Law (B g)) (hd : ∀ g h, g ≠ h → Separate (B g) (B h))
    (h : Separate T (blocks f B)) :
    let C := blocks f B
    let X := Matrix.diagonal (fun _ : I => coupling T C)
    X*C - C*X = C*pinch f T - pinch f T*C := by
  let C := blocks f B
  have hp := blocks_pinched f B
  have hc : Separate C T := fun i j a b => (h a b i j).symm
  have he : pinch f (C*T - T*C) = C*pinch f T - pinch f T*C := by
    rw [pinch_sub,pinch_left _ _ _ hp,pinch_right _ _ _ hp]
  dsimp only
  unfold C at he
  rw [← he]
  ext a b
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,coupling_symm h]
  by_cases e : f a = f b
  · rw [pinch,Matrix.of_apply,if_pos e]
    exact commutator hc a b (fun i j => blocks_law f hb hd i j a b e)
  · simp [pinch,blocks,e]

variable [NormedAlgebra ℂ A]

omit [DecidableEq I] [Fintype I] in
theorem pinch_scale (f : I → G) (w : ℂ) (T : Matrix I I A) :
    pinch f (w • T) = w • pinch f T := by
  ext i j
  by_cases e : f i = f j <;> simp [pinch,e]

omit [Fintype I] [NormedAlgebra ℂ A] in
theorem pinch_diag (f : I → G) (h : A) :
    pinch f (Matrix.diagonal fun _ : I => h) = Matrix.diagonal fun _ : I => h := by
  ext i j
  by_cases e : i = j <;> simp [pinch,e]

omit [DecidableEq I] in
theorem scaled (w : ℂ) {X Y Z : Matrix I I A}
    (h : X*Y-Y*X = Y*Z-Z*Y) :
    (w • X)*(w • Y)-(w • Y)*(w • X) =
      (w • Y)*(w • Z)-(w • Z)*(w • Y) := by
  have ht := congrArg (fun U : Matrix I I A => w • w • U) h
  simpa only [smul_mul_assoc,mul_smul_comm,smul_sub] using ht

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
    turn z X T = turn (-z) K (turn z P T) := by
  have h := blocks_separate f hs
  apply pinched_propagation f
  · rw [pinch_scale,pinch_diag]
  · rw [pinch_scale,blocks_pinched]
  · exact scaled w (data_relation h hD)
  · rw [pinch_scale]
    exact scaled w (aux_relation f hb hd h)

omit [CompleteSpace A] in
theorem rotate_aux (T : Matrix I I A) (U : Matrix I I ℂ) (h : Law T) (i j a b : I) :
    let R := ∑ p, ∑ q, (U i p * star (U j q)) • T p q
    R*T a b - T a b*R =
      U i b • (∑ q, star (U j q) • T a q) -
      star (U j a) • (∑ p, U i p • T p b) := by
  dsimp only
  unfold Law at h
  simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,← sum_sub_distrib,← smul_sub,h]
  simp only [smul_sub,smul_ite,smul_zero,sum_sub_distrib,smul_sum]
  congr 1
  · rw [sum_comm]
    simp [mul_smul]
  · simp [← mul_smul,mul_comm]

def rotate (U : Matrix I I ℂ) (T : Matrix I I A) : Matrix I I A :=
  Matrix.of fun i j => ∑ p, ∑ q, (U i p * star (U j q)) • T p q

omit [CompleteSpace A] [DecidableEq I] in
theorem rotate_separate (U : Matrix I I ℂ) {T C : Matrix I I A}
    (h : Separate T C) : Separate (rotate U T) C := by
  intro i j a b
  exact Commute.sum_left _ _ _ fun p _ =>
    Commute.sum_left _ _ _ fun q _ => (h p q a b).smul_left _

omit [CompleteSpace A] in
theorem rotate_law {T : Matrix I I A} (U : Matrix I I ℂ)
    (hu : U * star U = 1) (h : Law T) : Law (rotate U T) := by
  have hm (a b : I) : (∑ i, U a i * star (U b i)) = if a = b then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using
      congrFun (congrFun hu a) b
  intro i j a b
  let R := rotate U T
  have ht (p q : I) : R i j * T p q - T p q * R i j =
      U i q • (∑ k, star (U j k) • T p k) -
      star (U j p) • (∑ k, U i k • T k q) := rotate_aux T U h i j p q
  change R i j * (∑ p, ∑ q, (U a p * star (U b q)) • T p q) -
    (∑ p, ∑ q, (U a p * star (U b q)) • T p q) * R i j = _
  simp only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,← sum_sub_distrib,← smul_sub,ht]
  simp only [smul_sub,sum_sub_distrib,← mul_smul]
  congr 1
  · have h₁ (p : I) : (∑ q, (U a p * star (U b q) * U i q) •
        (∑ k, star (U j k) • T p k)) = if i = b then
        ∑ k, (U a p * star (U j k)) • T p k else 0 := by
      rw [← sum_smul]
      simp_rw [mul_assoc,mul_comm (star (U b _)) (U i _)]
      rw [← mul_sum,hm]
      by_cases e : i = b <;> simp [e,smul_sum,mul_smul]
    simp_rw [h₁]
    by_cases e : i = b <;> simp [e,rotate]
  · rw [sum_comm]
    have h₂ (q : I) : (∑ p, (U a p * star (U b q) * star (U j p)) •
        (∑ k, U i k • T k q)) = if a = j then
        ∑ k, (U i k * star (U b q)) • T k q else 0 := by
      rw [← sum_smul]
      simp_rw [mul_right_comm (U a _) (star (U b q)) (star (U j _))]
      rw [← sum_mul,hm]
      by_cases e : a = j <;> simp [e,smul_sum,← mul_smul,mul_comm]
    simp_rw [h₂]
    rw [rotate,Matrix.of_apply]
    by_cases e : a = j
    · simp only [e,if_true]
      exact sum_comm
    · simp [e]

theorem amplified (z w : ℂ) (H : A) (T : Matrix I I A) (i j : I) :
    turn z (w • Matrix.diagonal (fun _ : I => H)) T i j = turn z (w • H) (T i j) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h (v : I → A) : NormedSpace.exp (Matrix.diagonal v) =
      Matrix.diagonal (NormedSpace.exp v) := Matrix.exp_diagonal v
  simp only [turn,← Matrix.diagonal_smul]
  erw [h,h]
  simp only [Matrix.diagonal_mul,
    Matrix.mul_diagonal,Pi.coe_exp,Pi.smul_apply]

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
    turn z H (T i j) = turn (-z) K (turn z P T) i j := by
  obtain ⟨hk,hc,ht⟩ := normalized_propagation w z f (rotate_law U hu hD)
    hb hd (fun g => rotate_separate U (hs g))
  dsimp only
  exact ⟨(amplified _ _ _ _ _ _).symm.trans (congrFun (congrFun hk i) j),
    (amplified _ _ _ _ _ _).symm.trans (congrFun (congrFun hc i) j),
    (amplified _ _ _ _ _ _).symm.trans (congrFun (congrFun ht i) j)⟩

end FourierSchur.ExteriorPowerMoment.Flow

end
end

-- Exterior Power Moment Mass
section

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

theorem atom_value (X : A) (d u : ℕ) : (atom X d u).value = X := by
  change (∑ _i : Unit, (1 : ℂ) • X) = X
  simp

theorem add_value (P Q : Packet A) : (P.add Q).value = P.value + Q.value := by
  change (∑ i : P.idx ⊕ Q.idx, Sum.elim P.coeff Q.coeff i • Sum.elim P.op Q.op i) = _
  simp [value,Fintype.sum_sum_type]

theorem times_value (P Q : Packet A) : (P.times Q).value = P.value * Q.value := by
  change (∑ i : P.idx × Q.idx, (P.coeff i.1 * Q.coeff i.2) • (P.op i.1 * Q.op i.2)) = _
  rw [Fintype.sum_prod_type,value,value,sum_mul]
  simp only [mul_sum,smul_mul_assoc,mul_smul_comm,mul_smul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact smul_comm _ _ _

theorem power_value (P : Packet A) (n : ℕ) : (P.power n).value = P.value^n := by
  induction n with
  | zero => rw [power,atom_value,pow_zero]
  | succ n ih => rw [power,times_value,ih,pow_succ]

theorem series_value (P : Packet A) (m : ℕ) (z : ℂ) :
    (P.series m z).value = evaluated z m P.value := by
  rw [evaluated,← Fin.sum_univ_eq_sum_range]
  change (∑ i : Σ n : Fin (m+1), (P.power n).idx,
    (z^i.1.val / i.1.val.factorial * (P.power i.1).coeff i.2) • (P.power i.1).op i.2) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  have hv := P.power_value i
  rw [← hv,value,smul_sum]
  simp only [mul_smul]

theorem turn_value (m : ℕ) (z : ℂ) (P T : Packet A) :
    (turn m z P T).value = evaluated z m P.value * T.value * evaluated (-z) m P.value := by
  rw [turn,times_value,times_value,series_value,series_value]

omit [Ring A] [Algebra ℂ A] in
theorem mass_add (P Q : Packet A) (R g : ℝ) :
    (P.add Q).mass R g = P.mass R g + Q.mass R g := by
  change (∑ i : P.idx ⊕ Q.idx, ‖Sum.elim P.coeff Q.coeff i‖ * R^Sum.elim P.deg Q.deg i *
    g^Sum.elim P.openData Q.openData i) = _
  simp [mass,Fintype.sum_sum_type]

omit [Algebra ℂ A] in
theorem mass_times (P Q : Packet A) (R g : ℝ) :
    (P.times Q).mass R g = P.mass R g * Q.mass R g := by
  change (∑ i : P.idx × Q.idx, ‖P.coeff i.1 * Q.coeff i.2‖ *
    R^(P.deg i.1 + Q.deg i.2) * g^(P.openData i.1 + Q.openData i.2)) = _
  rw [Fintype.sum_prod_type,mass,mass,sum_mul]
  simp only [mul_sum,norm_mul,pow_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Algebra ℂ A] in
theorem mass_power (P : Packet A) (R g : ℝ) (n : ℕ) :
    (P.power n).mass R g = (P.mass R g)^n := by
  induction n with
  | zero =>
    rw [power]
    change (∑ _i : Unit, ‖(1:ℂ)‖ * R^0 * g^0) = _
    simp
  | succ n ih => rw [power,mass_times,ih,pow_succ]

omit [Ring A] [Algebra ℂ A] in
theorem mass_nonneg (P : Packet A) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    0 ≤ P.mass R g :=
  sum_nonneg fun _i _ => mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR _)) (pow_nonneg hg _)

omit [Ring A] [Algebra ℂ A] in
theorem mass_trunc (P : Packet A) (m : ℕ) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    (P.trunc m).mass R g ≤ P.mass R g := by
  apply sum_le_sum
  intro i _
  simp only [trunc]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero,zero_mul]
    positivity

omit [Algebra ℂ A] in
theorem mass_series (P : Packet A) (m : ℕ) (z : ℂ) {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    (P.series m z).mass R g ≤ Real.exp (‖z‖ * P.mass R g) := by
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg
    (mul_nonneg (norm_nonneg z) (P.mass_nonneg hR hg)) (m+1))
  change (∑ i : Σ n : Fin (m+1), (P.power n).idx,
    ‖z^i.1.val / i.1.val.factorial * (P.power i.1).coeff i.2‖ *
      R^(P.power i.1).deg i.2 * g^(P.power i.1).openData i.2) = _
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,← P.mass_power,mass,mul_sum,sum_div]
  apply sum_congr rfl
  intro j _
  rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  ring

omit [Algebra ℂ A] in
theorem mass_turn (m : ℕ) (z : ℂ) (P T : Packet A)
    {R g : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g) :
    (turn m z P T).mass R g ≤ T.mass R g * Real.exp (2 * ‖z‖ * P.mass R g) := by
  rw [turn,mass_times,mass_times]
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_right (P.mass_series m z hR hg) (T.mass_nonneg hR hg))
    (P.mass_series m (-z) hR hg) (mass_nonneg _ hR hg)
    (mul_nonneg (Real.exp_pos _).le (T.mass_nonneg hR hg))
  rw [norm_neg] at h
  apply h.trans_eq
  rw [show (2 : ℝ) * ‖z‖ * P.mass R g = ‖z‖ * P.mass R g + ‖z‖ * P.mass R g by ring,
    Real.exp_add]
  ring

def afterC (m : ℕ) (z : ℂ) (P C : Packet A) : Packet A :=
  turn m (-z) (P.add C) C

def afterT (m : ℕ) (z : ℂ) (P C T : Packet A) : Packet A :=
  turn m (-z) (P.add C) (turn m z P T)

omit [Algebra ℂ A] in
theorem growth (m : ℕ) (z : ℂ) (P C T : Packet A)
    {R g v : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g)
    (hp : P.mass R g ≤ v) (hc : C.mass R g ≤ v) (ht : T.mass R g ≤ g * v) :
    (afterC m z P C).mass R g ≤ v * Real.exp (6 * ‖z‖ * v) ∧
    (afterT m z P C T).mass R g ≤ g * v * Real.exp (6 * ‖z‖ * v) := by
  have hv := (P.mass_nonneg hR hg).trans hp
  have hz := norm_nonneg z
  have hsum : (P.add C).mass R g ≤ v+v := by rw [mass_add]; exact add_le_add hp hc
  have hK : 2*‖-z‖*(P.add C).mass R g ≤ 4*‖z‖*v := by
    rw [norm_neg]
    apply (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2 * ‖z‖)).trans_eq
    ring
  constructor
  · apply (mass_turn m (-z) (P.add C) C hR hg).trans
    refine mul_le_mul hc (Real.exp_le_exp.mpr (hK.trans ?_)) (Real.exp_pos _).le hv
    gcongr
    norm_num
  · apply (mass_turn m (-z) (P.add C) (turn m z P T) hR hg).trans
    have h1 : (turn m z P T).mass R g ≤ g*v * Real.exp (2*‖z‖*v) := by
      apply (mass_turn m z P T hR hg).trans
      exact mul_le_mul ht (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp
        (by positivity))) (Real.exp_pos _).le (by positivity)
    apply (mul_le_mul h1 (Real.exp_le_exp.mpr hK) (Real.exp_pos _).le (by positivity)).trans_eq
    rw [mul_assoc (g*v),← Real.exp_add]
    ring_nf

omit [Algebra ℂ A] in
theorem growth_trunc (m : ℕ) (z : ℂ) (P C T : Packet A)
    {R g v : ℝ} (hR : 0 ≤ R) (hg : 0 ≤ g)
    (hp : P.mass R g ≤ v) (hc : C.mass R g ≤ v) (ht : T.mass R g ≤ g * v) :
    ((afterC m z P C).trunc m).mass R g ≤ v * Real.exp (6 * ‖z‖ * v) ∧
    ((afterT m z P C T).trunc m).mass R g ≤ g * v * Real.exp (6 * ‖z‖ * v) := by
  have h := growth m z P C T hR hg hp hc ht
  exact ⟨(mass_trunc _ m hR hg).trans h.1,(mass_trunc _ m hR hg).trans h.2⟩

def Order (P : Packet A) (d u : ℕ) : Prop :=
  ∀ i, d ≤ P.deg i ∧ P.openData i = u

omit [Ring A] [Algebra ℂ A] in
theorem atom_order (X : A) (d u : ℕ) : (atom X d u).Order d u := fun _ => ⟨le_rfl,rfl⟩

omit [Ring A] [Algebra ℂ A] in
theorem Order.add {P Q : Packet A} {d u : ℕ} (h : P.Order d u) (k : Q.Order d u) :
    (P.add Q).Order d u := by
  intro i
  cases i with
  | inl i => exact h i
  | inr i => exact k i

omit [Ring A] [Algebra ℂ A] in
theorem Order.trunc {P : Packet A} {d u : ℕ} (h : P.Order d u) (m : ℕ) :
    (P.trunc m).Order d u := h

omit [Algebra ℂ A] in
theorem Order.times {P Q : Packet A} {d u e w : ℕ} (h : P.Order d u) (k : Q.Order e w) :
    (P.times Q).Order (d+e) (u+w) :=
  fun i => ⟨Nat.add_le_add (h i.1).1 (k i.2).1,congrArg₂ Nat.add (h i.1).2 (k i.2).2⟩

omit [Algebra ℂ A] in
theorem Order.power {P : Packet A} (h : P.Order 1 0) (n : ℕ) : (P.power n).Order n 0 := by
  induction n with
  | zero => rw [Packet.power]; exact atom_order _ _ _
  | succ n ih => rw [Packet.power]; exact ih.times h

omit [Algebra ℂ A] in
theorem Order.series {P : Packet A} (h : P.Order 1 0) (m : ℕ) (z : ℂ) :
    (P.series m z).Order 0 0 := fun i => ⟨Nat.zero_le _,(h.power i.1 i.2).2⟩

omit [Algebra ℂ A] in
theorem Order.turn {P T : Packet A} {u : ℕ} (h : P.Order 1 0) (k : T.Order 1 u)
    (m : ℕ) (z : ℂ) : (Packet.turn m z P T).Order 1 u := by
  simpa only [Packet.turn,Nat.zero_add,Nat.add_zero] using
    ((h.series m z).times k).times (h.series m (-z))

omit [Algebra ℂ A] in
theorem order_preserved {P C T : Packet A} (hp : P.Order 1 0) (hc : C.Order 1 0)
    (ht : T.Order 1 1) (m : ℕ) (z : ℂ) :
    (afterC m z P C).Order 1 0 ∧ (afterT m z P C T).Order 1 1 :=
  ⟨(hp.add hc).turn hc m (-z),(hp.add hc).turn (hp.turn ht m z) m (-z)⟩

omit [Ring A] [Algebra ℂ A] in
theorem atom_mass (X : A) (d u : ℕ) (R g : ℝ) :
    (atom X d u).mass R g = R^d * g^u := by
  change (∑ _i : Unit, ‖(1:ℂ)‖ * R^d * g^u) = _
  simp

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
    controlled v g z P C T := by
  intro m
  have h := order_preserved (atom_order P 1 0) (atom_order C 1 0) (atom_order T 1 1) m z
  have k := growth (v:=v) m z (atom P 1 0) (atom C 1 0) (atom T 1 1) hv hg
    (by simp [atom_mass]) (by simp [atom_mass]) (by simp [atom_mass,mul_comm])
  exact ⟨h.1,h.2,k.1,k.2,(mass_trunc _ m hv hg).trans k.1,(mass_trunc _ m hv hg).trans k.2⟩

end Packet
namespace Packet
open Filter NormedSpace
open scoped Topology
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem evaluated_limit (z : ℂ) (X : A) :
    Tendsto (fun m => evaluated z m X) atTop (𝓝 (exp (z • X))) := by
  have h := (exp_series_hasSum_exp' (𝕂:=ℂ) (z • X)).tendsto_sum_nat
  have he (n : ℕ) : ((n.factorial : ℂ)⁻¹) • (z • X)^n =
      (z^n / n.factorial) • X^n := by
    rw [smul_pow,smul_smul,div_eq_mul_inv,mul_comm]
  simp only [he] at h
  exact h.comp (tendsto_add_atTop_nat 1)

theorem afterC_limit (z : ℂ) (P C : Packet A) :
    Tendsto (fun m => (afterC m z P C).value) atTop
      (𝓝 (Flow.turn (-z) (P.value+C.value) C.value)) := by
  simp only [afterC,turn_value,add_value,Flow.turn]
  exact ((evaluated_limit (-z) _).mul tendsto_const_nhds).mul (evaluated_limit _ _)

theorem afterT_limit (z : ℂ) (P C T : Packet A) :
    Tendsto (fun m => (afterT m z P C T).value) atTop
      (𝓝 (Flow.turn (-z) (P.value+C.value) (Flow.turn z P.value T.value))) := by
  simp only [afterT,turn_value,add_value,Flow.turn]
  have hi : Tendsto (fun m => evaluated z m P.value * T.value * evaluated (-z) m P.value)
      atTop (𝓝 (exp (z • P.value) * T.value * exp (-z • P.value))) :=
    ((evaluated_limit z _).mul tendsto_const_nhds).mul (evaluated_limit _ _)
  exact ((evaluated_limit (-z) _).mul hi).mul (evaluated_limit _ _)

open scoped Matrix.Norms.Operator
variable {I : Type} [Fintype I] [DecidableEq I]

def realizes (z : ℂ) (P C T : Matrix I I A) (i j : I) (B D : A) : Prop :=
  Tendsto (fun m => (afterC m z (atom P 1 0) (atom C 1 0)).value i j) atTop (𝓝 B) ∧
  Tendsto (fun m => (afterT m z (atom P 1 0) (atom C 1 0) (atom T 1 1)).value i j)
    atTop (𝓝 D)

theorem limit (z : ℂ) (P C T : Matrix I I A) (i j : I) :
    realizes z P C T i j (Flow.turn (-z) (P+C) C i j)
      (Flow.turn (-z) (P+C) (Flow.turn z P T) i j) := by
  let hComplete : CompleteSpace (Matrix I I A) := inferInstanceAs (CompleteSpace (I → I → A))
  have h : Continuous (fun Z : Matrix I I A => Z i j) := continuous_id.matrix_elem i j
  have hC := @afterC_limit (Matrix I I A) _ _ hComplete z (atom P 1 0) (atom C 1 0)
  have hT := @afterT_limit (Matrix I I A) _ _ hComplete z (atom P 1 0) (atom C 1 0) (atom T 1 1)
  simp only [atom_value] at hC hT
  exact ⟨(h.tendsto _).comp hC,(h.tendsto _).comp hT⟩

end Packet
end FourierSchur.ExteriorPowerMoment

end
end

-- Exterior Power Moment Derivative
section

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

theorem initial (w : ℂ) (a b : Fin d) (U : Mat d) : evolve w a b U 0 = U := by
  simp [evolve]

theorem entry_derivative (w : ℂ) (a b : Fin d) (U : Mat d) (i j : Fin d) :
    HasDerivAt (fun t => evolve w a b U t i j) (if i = a then w * U b j else 0) 0 := by
  let P := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have h := (hasDerivAt_exp_smul_const (w • (Matrix.single a b 1 : Mat d)) (0:ℂ)).mul_const U
  refine (P.hasFDerivAt.comp_hasDerivAt 0 h).congr_deriv ?_
  simp only [zero_smul,exp_zero,one_mul,smul_mul_assoc]
  change (w • ((Matrix.single a b 1 : Mat d) * U)) i j = _
  by_cases e : i = a
  · subst i; simp [Matrix.mul_apply,Matrix.single_apply,ite_mul]
  · simp [Matrix.mul_apply,e,Ne.symm e]

theorem slab_derivative (m : Fin k → Fin r) (c x : Fin k → Fin d)
    (w : ℂ) (a b : Fin d) (U : Mat d) (i j : Fin k) :
    HasDerivAt (fun t => slab m c x (evolve w a b U t) i j)
      (if x i = a then w * slab m c (Function.update x i b) U i j else 0) 0 := by
  by_cases e : m i = m j
  · simpa only [slab,Matrix.of_apply,e,if_true,Function.update_self] using
      entry_derivative w a b U (x i) (c j)
  · simpa [slab,e] using hasDerivAt_const (0:ℂ) (0:ℂ)

theorem product_derivative (m : Fin k → Fin r) (c x : Fin k → Fin d)
    (w : ℂ) (a b : Fin d) (U : Mat d) (p : Equiv.Perm (Fin k)) :
    HasDerivAt (fun t => ∏ i, slab m c x (evolve w a b U t) i (p i))
      (∑ i, if x i = a then w * ∏ j, slab m c (Function.update x i b) U j (p j) else 0) 0 := by
  refine (HasDerivAt.fun_finsetProd (u:=univ)
    (fun i _ => slab_derivative m c x w a b U i (p i))).congr_deriv ?_
  apply sum_congr rfl
  intro i _
  by_cases e : x i = a
  · have he : (∏ j ∈ univ.erase i, slab m c x (evolve w a b U 0) j (p j)) =
        ∏ j ∈ univ.erase i, slab m c (Function.update x i b) U j (p j) := by
      rw [initial]
      refine prod_congr rfl fun j hj => ?_
      simp only [slab,Matrix.of_apply,Function.update_of_ne (mem_erase.mp hj).1]
    rw [if_pos e,if_pos e,smul_eq_mul,he,← mul_prod_erase univ
      (fun j => slab m c (Function.update x i b) U j (p j)) (mem_univ i)]
    ring
  · simp [e]

theorem det_derivative (m : Fin k → Fin r) (c x : Fin k → Fin d)
    (w : ℂ) (a b : Fin d) (U : Mat d) :
    HasDerivAt (fun t => (slab m c x (evolve w a b U t)).det)
      (w * ∑ i, if x i = a then (slab m c (Function.update x i b) U).det else 0) 0 := by
  simp_rw [expand]
  refine (HasDerivAt.fun_sum (u:=univ) fun p _ =>
    (product_derivative m c x w a b U p).const_mul ((Equiv.Perm.sign p : ℤ) : ℂ)).congr_deriv ?_
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : x i = a
  · simp only [h,if_true,mul_sum]
    exact sum_congr rfl fun p _ => mul_left_comm _ _ _
  · simp [h]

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
    action w L U g = (L.map (factor w g)).prod * U g := by
  induction L with
  | nil => simp [action]
  | cons p L ih =>
    obtain ⟨e,t⟩ := p
    by_cases h : g = e.1
    · subst g
      simp only [action,vary,Function.update_self,evolve,ih,List.map_cons,List.prod_cons,
        factor,if_true,mul_assoc]
    · simp [action,vary,ih,factor,h]

variable [Fintype G]
abbrev State (G : Type) [Fintype G] [DecidableEq G] (k d : ℕ) :=
  EuclideanSpace ℂ (G × Fin k → Fin d)

def piece (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d) (U : G → Mat d)
    (x : G × Fin k → Fin d) (g : G) : ℂ :=
  s * (slab m a (fun p => x (g,p)) (U g)).det

def prepared (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d) (U : G → Mat d) : State G k d :=
  WithLp.toLp 2 fun x => ∏ g, piece s m a U x g

theorem prepared_apply (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) (x : G × Fin k → Fin d) : prepared s m a U x = ∏ g, piece s m a U x g := rfl

theorem varied (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) (x : G × Fin k → Fin d) (w : ℂ) (g : G) (u v : Fin d) (t : ℂ) :
    prepared s m a (vary w (g,u,v) U t) x =
      (s * (slab m a (fun p => x (g,p)) (evolve w u v (U g) t)).det) *
        ∏ h ∈ univ.erase g, piece s m a U x h := by
  rw [prepared_apply,← mul_prod_erase _ _ (mem_univ g)]
  congr 1
  · simp only [piece,vary,Function.update_self]
  · exact prod_congr rfl fun h hh => by
      simp only [piece,vary,Function.update_of_ne (mem_erase.mp hh).1]

theorem replacement (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) (x : G × Fin k → Fin d) (g : G) (p : Fin k) (v : Fin d) :
    prepared s m a U (Function.update x (g,p) v) =
      (s * (slab m a (Function.update (fun q => x (g,q)) p v) (U g)).det) *
        ∏ h ∈ univ.erase g, piece s m a U x h := by
  rw [prepared_apply,← mul_prod_erase _ _ (mem_univ g)]
  congr 1
  · have h : (fun q => Function.update x (g,p) v (g,q)) =
        Function.update (fun q => x (g,q)) p v := by
      funext q
      by_cases e : q = p <;> simp [e]
    rw [piece,h]
  · apply prod_congr rfl
    intro h hh
    have he (q : Fin k) : (h,q) ≠ (g,p) := fun e => (mem_erase.mp hh).1 (congrArg Prod.fst e)
    simp only [piece,Function.update_of_ne (he _)]

theorem derivative_coord (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) (x : G × Fin k → Fin d) (w : ℂ) (g : G) (u v : Fin d) :
    HasDerivAt (fun t => prepared s m a (vary w (g,u,v) U t) x)
      (w * ∑ p, if x (g,p) = u then prepared s m a U (Function.update x (g,p) v) else 0) 0 := by
  simp_rw [varied,replacement]
  refine (((det_derivative m a (fun q => x (g,q)) w u v (U g)).const_mul s).mul_const
    (∏ h ∈ univ.erase g, piece s m a U x h)).congr_deriv ?_
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  split <;> ring

abbrev Operator (G : Type) [Fintype G] [DecidableEq G] (k d : ℕ) :=
  State G k d →L[ℂ] State G k d

def Entries (w : ℂ) (T : Label G d → Operator G k d) : Prop :=
  ∀ (g : G) (i j : Fin d) (F : State G k d) (x : G × Fin k → Fin d),
    T (g,i,j) F x =
      w * ∑ p, if x (g,p) = i then F (Function.update x (g,p) j) else 0

theorem prepared_derivative (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) {w : ℂ} {T : Label G d → Operator G k d} (h : Entries w T)
    (e : Label G d) :
    HasDerivAt (fun t => prepared s m a (vary w e U t)) (T e (prepared s m a U)) 0 := by
  obtain ⟨g,u,v⟩ := e
  have hd : HasDerivAt (fun t x => prepared s m a (vary w (g,u,v) U t) x)
      (fun x => T (g,u,v) (prepared s m a U) x) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    rw [h _ _ _ _ _]
    exact derivative_coord s m a U x w g u v
  exact (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : G × Fin k → Fin d => ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd

theorem mixed_entries (s : ℂ) (m : Fin k → Fin r) (a : Fin k → Fin d)
    (U : G → Mat d) {w : ℂ} {T : Label G d → Operator G k d} (h : Entries w T)
    (L : List (Label G d)) (P : State G k d →L[ℂ] ℂ) :
    mixed w L (fun V => P (prepared s m a V)) U =
      P ((L.map T).prod (prepared s m a U)) := by
  induction L generalizing P with
  | nil => simp [mixed]
  | cons e L ih =>
    have he (V : G → Mat d) :
        deriv (fun t => P (prepared s m a (vary w e V t))) 0 =
        (P.comp (T e)) (prepared s m a V) :=
      (P.hasFDerivAt.comp_hasDerivAt 0 (prepared_derivative s m a V h e)).deriv
    rw [mixed]
    simp_rw [he]
    rw [ih,List.map_cons,List.prod_cons]
    rfl

def character (f : Fin r → Fin d) (U : G → Mat d) : ℂ :=
  ∏ g, (U g |>.submatrix f f).det ^ r

theorem supported_minor (f : Fin r → Fin d) (hf : Function.Injective f)
    (x : Fin (r*r) → Fin d) (U : Mat d)
    (hx : (slab (first r) (f ∘ second r) x 1).det ≠ 0) :
    (slab (first r) (f ∘ second r) x U).det =
      (U.submatrix f f).det ^ r * (slab (first r) (f ∘ second r) x 1).det := by
  have hp : ∃ p : {p : Equiv.Perm (Fin (r*r)) // first r ∘ p = first r},
      x = (f ∘ second r) ∘ p.val := by
    by_contra! he
    exact hx (by rw [minor_one]; simp [he])
  obtain ⟨p,hp⟩ := hp
  have ht : (1 : Mat d).submatrix f f = 1 := by
    ext i j
    simp [Matrix.one_apply,hf.eq_iff]
  rw [hp,permute _ _ _ _ _ p.property,permute _ _ _ _ _ p.property,
    copies,copies,ht,Matrix.det_one,one_pow,mul_one,mul_comm]

theorem prepared_character (s : ℂ) (f : Fin r → Fin d) (hf : Function.Injective f)
    (U : G → Mat d) (x : G × Fin (r*r) → Fin d)
    (hx : prepared s (first r) (f ∘ second r) (1 : G → Mat d) x ≠ 0) :
    prepared s (first r) (f ∘ second r) U x =
      character f U * prepared s (first r) (f ∘ second r) (1 : G → Mat d) x := by
  rw [prepared_apply] at hx
  rw [prepared_apply,character,prepared_apply,← prod_mul_distrib]
  apply prod_congr rfl
  intro g hg
  have h : piece s (first r) (f ∘ second r) (1 : G → Mat d) x g ≠ 0 :=
    fun e => hx (prod_eq_zero hg e)
  rw [piece,Pi.one_apply] at h
  rw [piece,piece,Pi.one_apply,supported_minor f hf _ _ (right_ne_zero_of_mul h)]
  ring

theorem character_vacuum (s : ℂ) (f : Fin r → Fin d) (hf : Function.Injective f)
    (U : G → Mat d) :
    let Ω := prepared s (first r) (f ∘ second r) (1 : G → Mat d)
    inner ℂ Ω (prepared s (first r) (f ∘ second r) U) =
      character f U * inner ℂ Ω Ω := by
  dsimp only
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : prepared s (first r) (f ∘ second r) (1 : G → Mat d) x = 0
  · simp [h]
  · rw [prepared_character s f hf U x h]
    ring

theorem ordered_determinant (s : ℂ) (f : Fin r → Fin d) (hf : Function.Injective f)
    {w : ℂ} {T : Label G d → Operator G (r*r) d} (h : Entries w T)
    (L : List (Label G d))
    (hn : ‖prepared s (first r) (f ∘ second r) (1 : G → Mat d)‖ ^ 2 = 1) :
    let Ω := prepared s (first r) (f ∘ second r) (1 : G → Mat d)
    mixed w L (character f) 1 = inner ℂ Ω ((L.map T).prod Ω) := by
  let Ω := prepared s (first r) (f ∘ second r) (1 : G → Mat d)
  let P := innerSL ℂ Ω
  have hm : inner ℂ Ω Ω = 1 := by
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    exact (congrArg (RCLike.ofReal (K:=ℂ)) hn).trans RCLike.ofReal_one
  have he : character (G:=G) f =
      fun U => P (prepared s (first r) (f ∘ second r) U) := by
    funext U
    change _ = inner ℂ Ω _
    have hh := character_vacuum s f hf U
    change inner ℂ Ω _ = _ * inner ℂ Ω Ω at hh
    rw [hh,hm,mul_one]
  rw [he,mixed_entries _ _ _ _ h]
  rfl

end FourierSchur.ExteriorPowerMoment.Minor

end
end

-- Alphabet Join
section

/-! Composing two ordered alphabet splits. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.AlphabetJoin
open AlphabetMask Hecke

variable {a b c d f k m n : ℕ}

/-- The residual interval in any cut is an order-preserving translate. -/
theorem translate (C : Cut a b d) : ∃ r : ℕ, ∀ i, (C.r i).val = r + i.val := by
  cases b with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ b =>
    refine ⟨(C.r 0).val, ?_⟩
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi =>
      have hj : i.castSucc < i.succ := Fin.castSucc_lt_succ
      have hij := C.hr hj
      have e : (C.r i.succ).val = (C.r i.castSucc).val + 1 := by
        by_contra h
        let j : Fin d := ⟨(C.r i.castSucc).val+1, by omega⟩
        have h₁ : C.r i.castSucc < j := by exact Nat.lt_succ_self _
        have h₂ : j < C.r i.succ := by change (C.r i.castSucc).val+1 < _; omega
        rcases C.covers j with ⟨x,hx⟩ | ⟨y,hy⟩
        · rw [← hx] at h₁ h₂
          rcases C.sep with hs | hs
          · exact (hs x i.castSucc).not_gt h₁
          · exact (hs x i.succ).not_gt h₂
        · rw [← hy] at h₁ h₂
          have h₃ := C.hr.lt_iff_lt.mp h₁
          have h₄ := C.hr.lt_iff_lt.mp h₂
          change i.val < y.val at h₃
          change y.val < i.val+1 at h₄
          omega
      rw [e,hi]
      rfl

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
    ∃ j, u.val i = .inr j ∧ v.val j = .inr p := by
  unfold fused at hi
  split at hi
  · contradiction
  · next x hx =>
    split at hi
    · contradiction
    · next y hy => exact ⟨x,hx,hy.trans (congrArg Sum.inr (Sum.inr.inj hi))⟩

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
      fill C.l C.r u.val (fill E.l E.r v.val w) := by
  funext i
  cases hi : u.val i with
  | inl x => simp [fill,combine,fuse,fused,hi]
  | inr p =>
    cases hp : v.val p <;> simp [fill,combine,fuse,fused,hi,hp]

def combineTag (z : Tag k a) (y : Tag z.1.val c) : Tag k (a+c) :=
  ⟨⟨y.1.val, by have := y.1.isLt; have := z.1.isLt; omega⟩,
    fuse z.2.1 y.2.1, fuse z.2.2 y.2.2⟩

theorem merge_fuse (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (z : Tag k a) (y : Tag z.1.val c) (w : Pair y.1.val f) :
    mergePair (combine C E h) ⟨combineTag z y,w⟩ =
      mergePair C ⟨z,mergePair E ⟨y,w⟩⟩ :=
  Prod.ext (fill_fuse C E h _ _ _) (fill_fuse C E h _ _ _)

end FourierSchur.AlphabetJoin

end
end

-- SK Embed Pair
section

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

theorem pair_injective (i j : Fin m) (hij : i ≠ j) : Function.Injective (pair i j) := by
  intro r s h
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  rw [hk]
  cases hr : r 0 <;> cases hs : s 0 <;> simp_all [pair,Ne.symm hij]

abbrev Other (i j : Fin m) := ↥(Set.range (pair i j))ᶜ
abbrev Tail (i j : Fin m) := EuclideanSpace ℂ (Other i j)
abbrev Blocks (i j : Fin m) := WithLp 2 (Space 1 × Tail i j)

theorem other_ne (i j : Fin m) (r : Other i j) : r.val ≠ i ∧ r.val ≠ j :=
  ⟨fun h => r.property ⟨fun _ => true, h.symm⟩, fun h => r.property ⟨fun _ => false,h.symm⟩⟩

def place (i j : Fin m) (hij : i ≠ j) : Bits 1 ⊕ Other i j ≃ Fin m :=
  ((Equiv.ofInjective _ (pair_injective i j hij)).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

def splitPair (b : OrthonormalBasis (Fin m) ℂ (Space n)) (i j : Fin m) (hij : i ≠ j) :
    Space n ≃ₗᵢ[ℂ] Blocks i j :=
  b.repr.trans <| (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (place i j hij).symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℂ))

theorem split_pair (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (x : Space n) (r : Bits 1) :
    (splitPair b i j hij x).fst r = b.repr x (pair i j r) := rfl

theorem split_other (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (x : Space n) (r : Other i j) :
    (splitPair b i j hij x).snd r = b.repr x r.val := rfl

def lift (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) : UnitaryOn n :=
  let S := splitPair b i j hij
  S.trans ((LinearIsometryEquiv.withLpProdCongr 2 A
    (LinearIsometryEquiv.refl ℂ (Tail i j))).trans S.symm)

theorem split_lift (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) (x : Space n) :
    splitPair b i j hij (lift b i j hij A x) =
      WithLp.toLp 2 (A (splitPair b i j hij x).fst, (splitPair b i j hij x).snd) := by
  simp only [lift, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem lift_symm (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) :
    (lift b i j hij A).symm = lift b i j hij A.symm := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (lift b i j hij A).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (splitPair b i j hij).injective
  rw [split_lift, split_lift]
  change _ = WithLp.toLp 2 (A (A.symm _),_)
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem det_lift (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) :
    LinearMap.det (lift b i j hij A).toLinearEquiv.toLinearMap =
      LinearMap.det A.toLinearEquiv.toLinearMap := by
  let E := (splitPair b i j hij).toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℂ (Space 1 × Tail i j))
  let F : Space 1 × Tail i j →ₗ[ℂ] Space 1 × Tail i j :=
    A.toLinearEquiv.toLinearMap.prodMap (LinearMap.id : Tail i j →ₗ[ℂ] Tail i j)
  have h : LinearMap.det (lift b i j hij A).toLinearEquiv.toLinearMap = LinearMap.det F :=
    LinearMap.det_conj F E.symm
  rw [h]
  simp [F,LinearMap.det_prodMap]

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
      WithLp.toLp 2 (oneDiag z (splitPair b i j hij x).fst,(splitPair b i j hij x).snd) := by
  apply (WithLp.linearEquiv 2 ℂ (Space 1 × Tail i j)).injective
  apply Prod.ext
  · apply PiLp.ext
    intro r
    change (splitPair b i j hij (target b i j z x)).fst r =
      (if r 0 then z else z⁻¹) * (splitPair b i j hij x).fst r
    rw [split_pair, split_pair, target, LinearIsometryEquiv.apply_symm_apply]
    cases hr : r 0 <;> simp [pair,hr,Ne.symm hij]
  · apply PiLp.ext
    intro r
    change (splitPair b i j hij (target b i j z x)).snd r = (splitPair b i j hij x).snd r
    rw [split_other, split_other, target, LinearIsometryEquiv.apply_symm_apply]
    simp [(other_ne i j r).1,(other_ne i j r).2]

theorem diff_norm (i j : Fin m) (x y : Space 1) (w : Tail i j) :
    ‖WithLp.toLp 2 (x,w) - WithLp.toLp 2 (y,w)‖ = ‖x - y‖ := by
  change ‖WithLp.toLp 2 (x - y,w - w)‖ = _
  rw [sub_self, WithLp.norm_toLp_fst]

theorem unit_ball (f : Space 1 →ₗ[ℂ] Space 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ x, ‖x‖ = 1 → ‖f x‖ ≤ ε) (y : Space 1) (hy : ‖y‖ ≤ 1) :
    ‖f y‖ ≤ ε := by
  have h := ContinuousLinearMap.opNorm_le_of_unit_norm
    (f := f.toContinuousLinearMap) hε hf
  exact ((f.toContinuousLinearMap.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg y))).trans (mul_le_of_le_one_right hε hy)

theorem diff_norm_self (i j : Fin m) (v : Blocks i j) (x : Space 1) :
    ‖WithLp.toLp 2 (x,v.snd) - v‖ = ‖x - v.fst‖ := by
  obtain ⟨y,w⟩ := v
  exact diff_norm i j x y w

theorem close_ball (A : UnitaryOn 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ x, ‖x‖ = 1 → ‖A x - x‖ ≤ ε)
    (y : Space 1) (hy : ‖y‖ ≤ 1) :
    ‖A y - y‖ ≤ ε := by
  let V : UnitaryOn 1 := .refl ℂ _
  have h : ‖difference A V‖ ≤ ε :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hε hA
  exact ((difference A V).le_opNorm y).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg y)).trans (mul_le_of_le_one_right hε hy))

theorem lift_close (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A : UnitaryOn 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ x, ‖x‖ = 1 → ‖A x - x‖ ≤ ε) (y : Space n) (hy : ‖y‖ = 1) :
    ‖lift b i j hij A y - y‖ ≤ ε := by
  rw [← (splitPair b i j hij).norm_map, map_sub, split_lift]
  let v := splitPair b i j hij y
  rw [diff_norm_self i j]
  have hv : ‖v.fst‖ ≤ 1 := (WithLp.norm_fst_le (Space 1) v).trans_eq
    (((splitPair b i j hij).norm_map y).trans hy)
  exact close_ball A hε hA v.fst hv

set_option maxHeartbeats 600000 in
theorem lift_commutator (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (A B : UnitaryOn 1) (z : ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, ‖x‖ = 1 →
      ‖A (B (A.symm (B.symm x))) - oneDiag z x‖ ≤ ε) (y : Space n) (hy : ‖y‖ = 1) :
    ‖lift b i j hij A (lift b i j hij B
      ((lift b i j hij A).symm ((lift b i j hij B).symm y))) - target b i j z y‖ ≤ ε := by
  rw [lift_symm, lift_symm, ← (splitPair b i j hij).norm_map, map_sub, split_target]
  simp only [split_lift]
  let v := splitPair b i j hij y
  change ‖WithLp.toLp 2 (A (B (A.symm (B.symm v.fst))), v.snd) -
    WithLp.toLp 2 (oneDiag z v.fst,v.snd)‖ ≤ _
  rw [diff_norm i j]
  have hv : ‖v.fst‖ ≤ 1 := (WithLp.norm_fst_le (Space 1) v).trans_eq
    (((splitPair b i j hij).norm_map y).trans hy)
  let C := B.symm.trans (A.symm.trans (B.trans A))
  exact unit_ball (C.toLinearEquiv.toLinearMap - oneDiag z) hε h _ hv

end FourierSchur.SKEmbedPair

end
end

-- SK Two Rotation
section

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

theorem lo_ne_hi : lo ≠ hi := by
  intro h
  exact Bool.false_ne_true (congrFun h 0)

theorem bit_cases (i : Bits 1) : i = lo ∨ i = hi := by
  cases h : i 0
  · left
    funext j
    rw [Subsingleton.elim j 0]
    exact h
  · right
    funext j
    rw [Subsingleton.elim j 0]
    exact h

def index : Fin 2 ≃ Bits 1 where
  toFun i := if i = 0 then lo else hi
  invFun i := if i 0 then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases bit_cases i with rfl|rfl <;> rfl

theorem sum_bits {M : Type} [AddCommMonoid M] (f : Bits 1 → M) :
    ∑ i, f i = f lo + f hi := by
  rw [← Equiv.sum_comp index f, Fin.sum_univ_two]
  rfl

theorem inner_coords (x y : Space 1) :
    inner ℂ x y = y lo * conj (x lo) + y hi * conj (x hi) := by
  rw [PiLp.inner_apply, sum_bits]
  rfl

theorem bound_coords (x : Space 1) (r : ℝ) (hr : 0 ≤ r)
    (hl : ‖x lo‖ ≤ r) (hh : ‖x hi‖ ≤ r) : ‖x‖ ≤ 2*r := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*r)).mp
  rw [PiLp.norm_sq_eq_of_L2, sum_bits]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hl 2, pow_le_pow_left₀ (norm_nonneg _) hh 2]

theorem norm_coord (x : Space 1) (hx : ‖x‖ = 1) (i : Bits 1) : ‖x i‖ ≤ 1 :=
  (PiLp.norm_apply_le x i).trans_eq hx

/-- The diagonal part of the rotation. -/
def cosine (u : ℂ) : ℝ := Real.sqrt (1 - ‖u‖^2)

theorem cosine_identity (u : ℂ) (hu : ‖u‖ ≤ 1) :
    (cosine u : ℂ)^2 + u * conj u = 1 := by
  have hh : 0 ≤ 1 - ‖u‖^2 := by nlinarith [norm_nonneg u]
  rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    cosine, Real.sq_sqrt hh, sub_add_cancel, Complex.ofReal_one]

theorem cosine_error (u : ℂ) (hu : ‖u‖ ≤ 1) : |cosine u - 1| ≤ ‖u‖ := by
  have hh : 0 ≤ 1 - ‖u‖^2 := by nlinarith [norm_nonneg u]
  have h₀ : 0 ≤ cosine u := Real.sqrt_nonneg _
  have h₁ : cosine u ^ 2 = 1 - ‖u‖^2 := Real.sq_sqrt hh
  apply abs_le.mpr
  constructor
  · nlinarith [norm_nonneg u,mul_nonneg h₀ (norm_nonneg u)]
  · nlinarith [norm_nonneg u]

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
    linear u x lo = (cosine u : ℂ) * x lo + u * x hi := by
  rfl

theorem linear_hi (u : ℂ) (x : Space 1) :
    linear u x hi = -conj u * x lo + (cosine u : ℂ) * x hi := by
  rfl

theorem linear_inner (u : ℂ) (hu : ‖u‖ ≤ 1) (x y : Space 1) :
    inner ℂ (linear u x) (linear u y) = inner ℂ x y := by
  rw [inner_coords, inner_coords, linear_lo, linear_lo, linear_hi, linear_hi]
  simp only [map_add,map_mul,map_neg,Complex.conj_ofReal,starRingEnd_self_apply]
  calc
    _ = ((cosine u : ℂ)^2 + u * conj u) *
        (y lo * conj (x lo) + y hi * conj (x hi)) := by ring
    _ = _ := by rw [cosine_identity u hu,one_mul]

def rotation (u : ℂ) (hu : ‖u‖ ≤ 1) : UnitaryOn 1 :=
  ((linear u).isometryOfInner (linear_inner u hu)).toLinearIsometryEquiv rfl

theorem rotation_lo (u : ℂ) (hu : ‖u‖ ≤ 1) (x : Space 1) :
    rotation u hu x lo = (cosine u : ℂ) * x lo + u * x hi := by
  rfl

theorem rotation_hi (u : ℂ) (hu : ‖u‖ ≤ 1) (x : Space 1) :
    rotation u hu x hi = -conj u * x lo + (cosine u : ℂ) * x hi := by
  rfl

theorem rotation_det (u : ℂ) (hu : ‖u‖ ≤ 1) :
    LinearMap.det (rotation u hu).toLinearEquiv.toLinearMap = 1 := by
  let b := EuclideanSpace.basisFun (Bits 1) ℂ
  let M := LinearMap.toMatrix b.toBasis b.toBasis (rotation u hu).toLinearEquiv.toLinearMap
  have he (i j : Bits 1) : M i j = rotation u hu (EuclideanSpace.single j 1) i := by
    unfold M
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    simp only [b,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]
    rfl
  rw [← LinearMap.det_toMatrix b.toBasis, ← Matrix.det_submatrix_equiv_self index,
      Matrix.det_fin_two]
  change M lo lo * M hi hi - M lo hi * M hi lo = 1
  rw [he,he,he,he,rotation_lo,rotation_hi,rotation_lo,rotation_hi]
  simp only [PiLp.single_apply, if_true, if_neg lo_ne_hi, if_neg (Ne.symm lo_ne_hi),
    mul_zero, mul_one, add_zero, zero_add, mul_neg, sub_neg_eq_add]
  rw [← sq, cosine_identity u hu]

theorem rotation_move (u : ℂ) (hu : ‖u‖ ≤ 1) (x : Space 1) (hx : ‖x‖ = 1) :
    ‖rotation u hu x - x‖ ≤ 4 * ‖u‖ := by
  have hcos : ‖(cosine u : ℂ) - 1‖ ≤ ‖u‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact cosine_error u hu
  have aux (a b : ℂ) (ha : ‖a‖ ≤ ‖u‖) (hb : ‖b‖ ≤ ‖u‖) :
      ‖a * x lo + b * x hi‖ ≤ 2 * ‖u‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,two_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (norm_coord x hx lo)).trans ha)
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_coord x hx hi)).trans hb)
  rw [show 4 * ‖u‖ = 2 * (2 * ‖u‖) by ring]
  apply bound_coords _ _ (by positivity)
  · rw [PiLp.sub_apply, rotation_lo,
      show (cosine u : ℂ) * x lo + u * x hi - x lo =
        ((cosine u : ℂ) - 1) * x lo + u * x hi by ring]
    exact aux _ _ hcos le_rfl
  · rw [PiLp.sub_apply, rotation_hi,
      show -conj u * x lo + (cosine u : ℂ) * x hi - x hi =
        -conj u * x lo + ((cosine u : ℂ) - 1) * x hi by ring]
    exact aux _ _ (by simp) hcos

end FourierSchur.SKTwoRotation

end
end

-- TM Letter Base
section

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
    Function.Surjective (letter (G := G) (n := n)) := by
  rintro ⟨⟨k,hk,i,e,U⟩,hU⟩
  have he : k+i = n := by simpa using Fintype.card_congr e
  exact ⟨⟨⟨⟨k,by omega⟩,hk⟩,⟨i,by omega⟩,e,⟨U,hU⟩⟩,rfl⟩

instance : Finite (Letter G n) :=
  Finite.of_surjective letter (letter_surjective G n)

def index (a : Letter G n) : ℕ := (Finite.equivFin (Letter G n) a).val

theorem index_lt (a : Letter G n) : index a < Nat.card (Letter G n) :=
  (Finite.equivFin (Letter G n) a).isLt

theorem index_injective (G : Alphabet) (n : ℕ) :
    Function.Injective (index (G := G) (n := n)) :=
  fun _ _ e => (Finite.equivFin _).injective (Fin.ext e)

def dagger (hc : Closed G) (a : Letter G n) : Letter G n :=
  ⟨a.g.dagger,hc _ _ a.mem⟩

theorem dagger_g (hc : Closed G) (a : Letter G n) : (dagger hc a).g = a.g.dagger := rfl

theorem dagger_dagger (hc : Closed G) (a : Letter G n) : dagger hc (dagger hc a) = a := by
  obtain ⟨⟨k,hk,i,e,U⟩,hU⟩ := a
  rfl

theorem allowed (l : List (Letter G n)) : Allowed G (l.map Letter.g) := by
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  exact a.mem

theorem of_allowed (C : Model.Circuit n) (hC : Allowed G C) :
    ∃ l : List (Letter G n), l.map Letter.g = C := by
  induction C with
  | nil => exact ⟨[],rfl⟩
  | cons a C ih =>
    obtain ⟨l,hl⟩ := ih (fun _ hg => hC _ (List.mem_cons_of_mem _ hg))
    exact ⟨⟨a,hC _ (List.mem_cons_self ..)⟩ :: l,congrArg (List.cons a) hl⟩

theorem dagger_list (hc : Closed G) (l : List (Letter G n)) :
    (l.reverse.map (dagger hc)).map Letter.g = Model.dagger (l.map Letter.g) := by
  rw [Model.dagger,← List.map_reverse,List.map_map,List.map_map]
  rfl

end FourierSchur.TMLetter

end
end

-- Bennett
section

/-! A.1. Physical implementation, including work registers, phases and
arbitrary superpositions. Program size counts input and output wires.
The universal Boolean basis consists of binary NAND and constants. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler
namespace FourierSchur.Bennett

variable {n m t u w : ℕ}

/-- This discharges every primitive used by the compiler, at any width. -/
theorem physical_library (w : ℕ) : Library w :=
  ⟨Toffoli.x_gate, Toffoli.cnot, Toffoli.toffoli⟩

/-- The input and output can lie at arbitrary addresses. Unused wires,
including initialized and uninitialized spectator wires, are restored. -/
theorem compile_at (p : Program n m t) (a : Wires n w) (b : Wires m w) (h : Wires t w)
    (hb : Function.Injective b) (hh : Function.Injective h)
    (hab : Apart a b) (hah : Apart a h) (hbh : Apart b h) :
    ∃ c : Circuit w, c.length ≤ 12*t + m ∧ XorSpec p.eval a b h c :=
  (physical_library w).compile p a b h hb hh hab hah hbh

/-- Each classical output step copies one bit. Each NAND costs at most six
gates in each direction, including both control restorations. -/
theorem xor_exact (p : Program n m t) :
    ∃ c : Circuit (n+m+t), c.length ≤ 12*t + m ∧ Exact c (xorPerm p.eval) :=
  (physical_library _).xor_circuit p

theorem xor_on_registers (p : Program n m t) :
    ∃ c : Circuit (n+m+t), c.length ≤ 12*t + m ∧
      ∀ (x : Bits n) (y : Bits m),
        run c (ket (join (join x y) (zeros t))) =
        ket (join (join x (fun i => y i ^^ p.eval x i)) (zeros t)) := by
  obtain ⟨c,hc,e⟩ := xor_exact p
  refine ⟨c,hc,fun x y => ?_⟩
  rw [e _, xorPerm_join]

/-- Both directions on the whole Hilbert space of logical inputs. -/
def BothWays (c : Circuit (n+t)) (f : Equiv.Perm (Bits n)) : Prop :=
  ∀ ψ : Space n,
    run c (clean n t ψ) = clean n t (quantum f ψ) ∧
    run (dagger c) (clean n t ψ) = clean n t (quantum f.symm ψ)

theorem both_of_exact {c : Circuit (n+t)} {f : Equiv.Perm (Bits n)}
    (h : Exact c f) : BothWays c f :=
  fun ψ => ⟨h.action ψ, h.reverse.action ψ⟩

/-- A.1, first assertion. With at most T input wires, output wires and
gates in total, the reversible circuit has at most 12T elementary gates. -/
theorem reversible_evaluation (p : Program n m t) (T : ℕ) (hT : n+m+t ≤ T) :
    ∃ c : Circuit (n+m+t), c.length ≤ 12*T ∧ (dagger c).length ≤ 12*T ∧
      BothWays c (xorPerm p.eval) ∧
      ∀ C : Submodule ℂ (Space (n+m)),
        CleanImplements c C ((quantum (xorPerm p.eval)).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by
  obtain ⟨c,hc,e⟩ := xor_exact p
  exact ⟨c,by omega, by rw [dagger_cost]; omega,both_of_exact e,e.cleanImplements⟩

theorem in_place_exact (f : Equiv.Perm (Bits n)) (p : Program n n t) (q : Program n n u)
    (hp : ∀ x, p.eval x = f x) (hq : ∀ y, q.eval y = f.symm y) :
    ∃ c : Circuit (n+(n+(t+u))), c.length ≤ 12*(t+u) + 4*n ∧ Exact c f :=
  (physical_library _).in_place f p q hp hq

/-- A.1, second assertion. Only one n-bit data register remains occupied.
The input may be entangled across arbitrarily many computational basis states. -/
theorem bijective_evaluation (f : Equiv.Perm (Bits n)) (p : Program n n t)
    (q : Program n n u) (hp : ∀ x, p.eval x = f x) (hq : ∀ y, q.eval y = f.symm y)
    (T : ℕ) (ht : n+n+t ≤ T) (hu : n+n+u ≤ T) :
    ∃ c : Circuit (n+(n+(t+u))), c.length ≤ 24*T ∧ (dagger c).length ≤ 24*T ∧
      BothWays c f ∧
      ∀ C : Submodule ℂ (Space n),
        CleanImplements c C ((quantum f).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by
  obtain ⟨c,hc,e⟩ := in_place_exact f p q hp hq
  exact ⟨c,by omega, by rw [dagger_cost]; omega,both_of_exact e,e.cleanImplements⟩

end FourierSchur.Bennett

end
end
