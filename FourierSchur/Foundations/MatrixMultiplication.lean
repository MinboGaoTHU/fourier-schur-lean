import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import FourierSchur.Foundations.CircuitModel
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Order.Fin.Basic

-- Unitary Density
section

/-! # Unitary matrices determine polynomial identities (B.3)

If an entire function on matrices vanishes on the unitary group, it vanishes
on every exponential. We use a one-dimensional complex line through each
exponent whose real points are skew adjoint. The inverse function theorem at
zero and analytic continuation on matrix space then give the required result.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.UnitaryDensity

open Filter NormedSpace
open scoped Topology Matrix.Norms.L2Operator

variable {k d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Analytic uniqueness along the real line. -/
theorem zero_on_real (g : ℂ → ℂ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (h : ∀ r : ℝ, g r = 0) : g = fun _ => 0 := by
  have hc : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    have hu : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ _ => by simp_all
    simpa using hu
  apply hg.eq_of_frequently_eq (fun _ _ => analyticAt_const) (z₀ := (0 : ℂ))
  exact hc.frequently (Eventually.of_forall h).frequently

def path (X : Mat d) (z : ℂ) : Mat d :=
  (Complex.I * z) • (selfAdjointPart ℝ X : Mat d) + (skewAdjointPart ℝ X : Mat d)

theorem path_real (X : Mat d) (r : ℝ) : path X r ∈ skewAdjoint (Mat d) := by
  apply (skewAdjoint (Mat d)).add_mem _ (skewAdjointPart ℝ X).property
  apply (selfAdjointPart ℝ X).property.smul_mem_skewAdjoint
  simp [skewAdjoint.mem_iff]

theorem path_end (X : Mat d) : path X (-Complex.I) = X := by
  rw [path, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact StarModule.selfAdjointPart_add_skewAdjointPart ℝ X

theorem path_analytic (X : Mat d) (z : ℂ) : AnalyticAt ℂ (path X) z := by
  unfold path
  exact ((analyticAt_const.mul analyticAt_id).smul analyticAt_const).add analyticAt_const

theorem vanish_exp (f : Mat d → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (hU : ∀ U : unitary (Mat d), f U.val = 0) (X : Mat d) : f (exp X) = 0 := by
  let +nondep : NormedAlgebra ℚ (Mat d) := .restrictScalars ℚ ℂ _
  have hg : AnalyticOnNhd ℂ (fun z => f (exp (path X z))) Set.univ := by
    intro z _
    have he : AnalyticAt ℂ (fun z => exp (path X z)) z :=
      (exp_analytic (𝕂 := ℂ) (path X z)).comp (path_analytic X z)
    exact (hf _ (Set.mem_univ _)).comp he
  have hh := zero_on_real _ hg (fun r =>
    hU ⟨_, exp_mem_unitary_of_mem_skewAdjoint (path_real X r)⟩)
  simpa only [path_end] using congrFun hh (-Complex.I)

theorem unitary_uniqueness (f : Mat d → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (hU : ∀ U : unitary (Mat d), f U.val = 0) : f = fun _ => 0 := by
  have hD : HasStrictFDerivAt exp (1 : Mat d →L[ℂ] Mat d) 0 := hasStrictFDerivAt_exp_zero
  have ht : (1 : Mat d →L[ℂ] Mat d).range = ⊤ := by
    exact LinearMap.range_eq_top.mpr (fun X => ⟨X, rfl⟩)
  apply hf.eq_of_eventuallyEq (fun _ _ => analyticAt_const) (z₀ := exp (0 : Mat d))
  rw [← hD.map_nhds_eq_of_surj ht]
  exact eventually_map.mpr (Eventually.of_forall (vanish_exp f hf hU))

theorem entry_analytic (i j : Fin d) (M : Mat d) :
    AnalyticAt ℂ (fun N : Mat d => N i j) M := by
  let e : Mat d →ₗ[ℂ] ℂ :=
    { toFun := fun N => N i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact e.toContinuousLinearMap.analyticAt M

/-- Schur–Weyl application. Every linear functional of the entries of the
tensor power that annihilates all unitary tensor powers also annihilates
all complex matrix tensor powers, including singular matrices. -/
theorem unitary_density (f : (Matrix (Fin d) (Fin d) ℂ) → ℂ)
    (c : (Fin k → Fin d) → (Fin k → Fin d) → ℂ)
    (hf : ∀ M, f M = ∑ x, ∑ y, c x y * ∏ i : Fin k, M (x i) (y i))
    (hU : ∀ U : unitary (Matrix (Fin d) (Fin d) ℂ), f U.val = 0)
    (M : Matrix (Fin d) (Fin d) ℂ) : f M = 0 := by
  have h : AnalyticOnNhd ℂ f Set.univ := by
    rw [funext hf]
    intro N _
    refine Finset.analyticAt_fun_sum _ fun x _ => ?_
    refine Finset.analyticAt_fun_sum _ fun y _ => ?_
    refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
    exact entry_analytic _ _ N
  exact congrFun (unitary_uniqueness f h hU) M

end FourierSchur.UnitaryDensity

end
end

-- Recursion
section

/-! Section 3. Here p = τ − 2. The split uses quotient and remainder.
All sums count calls with multiplicity. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Recursion

def radius (m w : ℕ) : ℝ := min (w : ℝ) (Real.sqrt m)
def weight (p : ℝ) (m w : ℕ) : ℝ := m * radius m w ^ p

theorem radius_nonneg (m w : ℕ) : 0 ≤ radius m w := by
  unfold radius
  positivity

theorem radius_le (m w : ℕ) : radius m w ^ 2 ≤ (m : ℝ) := by
  calc
    _ ≤ Real.sqrt m ^ 2 := pow_le_pow_left₀ (radius_nonneg m w) (min_le_right _ _) _
    _ = _ := Real.sq_sqrt (by positivity)

theorem radius_one {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) : 1 ≤ radius m w := by
  refine le_min (by exact_mod_cast hw) ?_
  simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast hm)

theorem radius_full (m : ℕ) : radius m m = Real.sqrt m := by
  apply min_eq_right
  by_cases h : m = 0
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

theorem weight_full {p : ℝ} (hp : 0 < p) (m : ℕ) :
    weight p m m = (m : ℝ) ^ ((2 + p) / 2) := by
  unfold weight
  rw [radius_full, Real.sqrt_eq_rpow]
  by_cases h : m = 0
  · simp [h, Real.zero_rpow (show (2 + p) / 2 ≠ 0 by linarith)]
  have hm : (0 : ℝ) < m := by positivity
  rw [← Real.rpow_mul hm.le, show (2+p)/2 = 1 + (1/2)*p by ring,
    Real.rpow_add hm, Real.rpow_one]

theorem weight_le_full {p : ℝ} (hp : 0 < p) (m w : ℕ) :
    weight p m w ≤ (m : ℝ) ^ ((2+p)/2) := by
  rw [← weight_full hp, weight, weight, radius_full]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (radius_nonneg m w) (min_le_right _ _) hp.le) (by positivity)

theorem weight_lower {p : ℝ} (hp : 0 < p) {m w : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) :
    (m : ℝ) ≤ weight p m w := by
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (radius_one hm hw) hp.le)

theorem direct {p : ℝ} (hp : 0 < p) {m w k : ℕ} (d : Fin k → ℕ)
    (hd : (∑ i, (d i : ℝ)) ≤ (m : ℝ) / 2) :
    (∑ i, weight p (d i) (min w (d i))) ≤ weight p m w / 2 := by
  have hr := radius_nonneg m w
  calc
    _ ≤ ∑ i, (d i : ℝ) * radius m w ^ p := by
      apply Finset.sum_le_sum
      intro i hi
      have hdi : (d i : ℝ) ≤ ∑ j, (d j : ℝ) :=
        Finset.single_le_sum (f := fun j => (d j : ℝ)) (fun _ _ => by positivity) hi
      have h : (d i : ℝ) ≤ m := by linarith
      unfold weight
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Real.rpow_le_rpow (radius_nonneg _ _) ?_ hp.le
      unfold radius
      exact min_le_min (by exact_mod_cast min_le_left w (d i)) (Real.sqrt_le_sqrt h)
    _ = (∑ i, (d i : ℝ)) * radius m w ^ p := (Finset.sum_mul ..).symm
    _ ≤ m / (2:ℝ) * radius m w ^ p := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by unfold weight; ring

theorem arithmetic {p B : ℝ} (hp : 0 < p) (hB : 1 ≤ B) {m w k : ℕ}
    (a : Fin k → ℕ) (ha : (∑ i, (a i : ℝ)^2) ≤ m * B)
    (hmax : ∀ i, (a i : ℝ) ≤ radius m w * B) :
    (∑ i, (a i : ℝ) ^ (2 + p)) ≤ weight p m w * (B * B ^ p) := by
  have hr := radius_nonneg m w
  have hb : 0 ≤ B := by linarith
  calc
    _ ≤ ∑ i, (a i : ℝ)^2 * (radius m w * B) ^ p := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : a i = 0
      · simp [hi, Real.zero_rpow (show 2+p ≠ 0 by linarith)]
      rw [Real.rpow_add (by positivity), Real.rpow_two]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hmax i) hp.le) (by positivity)
    _ = (∑ i, (a i : ℝ)^2) * (radius m w * B) ^ p := (Finset.sum_mul ..).symm
    _ ≤ m * B * (radius m w * B) ^ p := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by rw [Real.mul_rpow hr hb, weight]; ring

def segmentSize (u X : ℝ) : ℕ := max 1 ⌊u^2 / X⌋₊
def activeWeight (p : ℝ) (l : ℕ) : ℝ := if l ≤ 1 then 0 else weight p l l
def packed (f : ℕ → ℝ) (s n : ℕ) : ℝ := (n / s : ℕ) * f s + f (n % s)

theorem size_pos (u X : ℝ) : 0 < segmentSize u X := by
  exact le_max_left 1 _

theorem size_lower {u X : ℝ} (hx : 1 < X) :
    u^2 ≤ 2 * segmentSize u X * X := by
  have h : (1:ℝ) ≤ segmentSize u X := by exact_mod_cast size_pos u X
  have hf : (⌊u^2 / X⌋₊ : ℝ) ≤ segmentSize u X := by
    exact Nat.cast_le.mpr (le_max_right 1 _)
  apply (div_le_iff₀ (by linarith : 0 < X)).mp
  linarith [Nat.lt_floor_add_one (u^2/X)]

theorem size_upper {u X : ℝ} (hx : 1 < X) (hs : 1 < segmentSize u X) :
    (segmentSize u X : ℝ) ≤ u^2 / X := by
  unfold segmentSize at *
  have h : 1 < ⌊u^2/X⌋₊ := by omega
  rw [max_eq_right h.le]
  have : 0 < X := by linarith
  exact Nat.floor_le (by positivity)

theorem size_lt {m w : ℕ} (hm : 2 ≤ m) {X : ℝ} (hx : 1 < X) :
    segmentSize (radius m w) X < m := by
  by_cases hs : 1 < segmentSize (radius m w) X
  · have hmp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h := size_upper hx hs
    have hr := radius_le m w
    have ht : (segmentSize (radius m w) X : ℝ) < m :=
      lt_of_le_of_lt h ((div_lt_iff₀ (by linarith : 0 < X)).mpr (by nlinarith))
    exact_mod_cast ht
  · omega

theorem repetitions {u X B : ℝ} (hx : 1 < X)
    {a : ℕ} (ha : (a:ℝ) ≤ u * B) :
    ((a^2 / segmentSize u X : ℕ) : ℝ) + 1 ≤ 1 + 2 * B^2 * X := by
  have hs : (0 : ℝ) < segmentSize u X := by exact_mod_cast size_pos u X
  have hi : ((a^2 / segmentSize u X : ℕ) : ℝ) * segmentSize u X ≤ (a:ℝ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (a^2) (segmentSize u X)
  rw [add_comm]
  apply add_le_add_right
  apply le_of_mul_le_mul_right _ hs
  calc
    _ ≤ (a:ℝ)^2 := hi
    _ ≤ (u*B)^2 := pow_le_pow_left₀ (by positivity) ha 2
    _ = u^2 * B^2 := mul_pow _ _ _
    _ ≤ 2 * segmentSize u X * X * B^2 :=
      mul_le_mul_of_nonneg_right (size_lower hx) (sq_nonneg _)
    _ = _ := by ring

theorem active_le {p u X : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hx : 1 < X)
    {l : ℕ} (hl : l ≤ segmentSize u X) :
    activeWeight p l ≤ (l:ℝ) * (u^p / X^(p/2)) := by
  have hx0 : 0 < X := by linarith
  unfold activeWeight
  split
  · positivity
  next h =>
    rw [weight, radius_full, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show 1 / 2 * p = p / 2 by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (u^2 / X) ^ (p/2) := Real.rpow_le_rpow (by positivity)
        (le_trans (by exact_mod_cast hl) (size_upper hx (by omega))) (by positivity)
      _ = _ := by
        rw [Real.div_rpow (by positivity) hx0.le, ← Real.rpow_two, ← Real.rpow_mul hu,
            show 2 * (p/2) = p by ring]

theorem packed_le {p u X : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hx : 1 < X) (n : ℕ) :
    packed (activeWeight p) (segmentSize u X) n ≤ (n:ℝ) * (u^p / X^(p/2)) := by
  let s := segmentSize u X
  have hd : ((n / s : ℕ) : ℝ) * s + (n % s : ℕ) = (n:ℝ) := by
    exact_mod_cast Nat.div_add_mod' n s
  have h := active_le hp hu hx (show s ≤ segmentSize u X from le_rfl)
  have h' := active_le hp hu hx (Nat.mod_lt n (size_pos u X)).le
  unfold packed
  refine (add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) h').trans ?_
  rw [← mul_assoc, ← add_mul, hd]

/-- Equation (3.1) including the floor-zero case. -/
theorem four_calls {p B X : ℝ} (hp : 0 < p) (hx : 1 < X)
    (hd : 16 * B ≤ X ^ (p/2)) {m w k : ℕ} (a : Fin k → ℕ)
    (ha : (∑ i, (a i : ℝ)^2) ≤ m * B) :
    4 * (∑ i, packed (activeWeight p) (segmentSize (radius m w) X) (a i ^ 2)) ≤
      weight p m w / 4 := by
  have h := radius_nonneg m w
  have hx0 : 0 < X := by linarith
  calc
    _ ≤ 4 * ∑ i, (a i : ℝ)^2 * (radius m w ^ p / X^(p/2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      have hh := packed_le hp h hx (a i ^ 2)
      rw [Nat.cast_pow] at hh
      exact hh
    _ ≤ 4 * (m * B * (radius m w ^ p / X^(p/2))) := by
      rw [← Finset.sum_mul]
      gcongr
    _ = weight p m w / 4 * (16 * B) / X^(p/2) := by unfold weight; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hd (by unfold weight; positivity)

/-- A node from Proposition 3.2. Calls of capacity 0 and 1 can be elided. -/
structure Node (m w : ℕ) (B : ℝ) where
  k : ℕ
  d : Fin k → ℕ
  j : ℕ
  a : Fin j → ℕ
  nontrivial : ∀ i, 2 ≤ d i
  half : (∑ i, (d i : ℝ)) ≤ (m:ℝ)/2
  mass : (∑ i, (a i : ℝ)^2) ≤ m * B
  bound : ∀ i, (a i : ℝ) ≤ radius m w * B

variable {m w n : ℕ} {B p X : ℝ}

def Node.children (D : Node m w B) (X : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i, f (D.d i) (min w (D.d i))) +
  4 * ∑ i, packed (fun l => if l ≤ 1 then 0 else f l l)
    (segmentSize (radius m w) X) (D.a i ^ 2)

def Node.work (D : Node m w B) (p X : ℝ) : ℝ :=
  m * B + (∑ i, (((D.a i ^ 2 / segmentSize (radius m w) X : ℕ) : ℝ) + 1) *
    (D.a i : ℝ) ^ (2 + p)) * B

def overhead (p B X : ℝ) : ℝ := B + (1 + 2 * B^2 * X) * (B * B^p) * B

theorem contraction (D : Node m w B) (hp : 0 < p) (hx : 1 < X)
    (hd : 16 * B ≤ X ^ (p/2)) :
    D.children X (weight p) ≤ 3 * weight p m w / 4 := by
  have h := direct (w := w) hp D.d D.half
  have h' := four_calls (w := w) hp hx hd D.a D.mass
  unfold Node.children
  unfold activeWeight at h'
  linarith

theorem work_bound (D : Node m w B) (hp : 0 < p) (hx : 1 < X) (hb : 1 ≤ B)
    (hm : 2 ≤ m) (hw : 1 ≤ w) :
    D.work p X ≤ weight p m w * overhead p B X := by
  have hb0 : 0 ≤ B := by linarith
  have hx0 : 0 ≤ X := by linarith
  have hm' := weight_lower hp (show 1 ≤ m by omega) hw
  have he := arithmetic hp hb D.a D.mass D.bound
  unfold Node.work
  calc
    _ ≤ weight p m w * B +
        ((1 + 2 * B^2 * X) * ∑ i, (D.a i : ℝ) ^ (2+p)) * B := by
      rw [Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_right hm' hb0)
        (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) hb0)
      exact mul_le_mul_of_nonneg_right (repetitions hx (D.bound i)) (by positivity)
    _ ≤ weight p m w * B +
        ((1 + 2 * B^2 * X) * (weight p m w * (B * B^p))) * B := by gcongr
    _ = _ := by unfold overhead; ring

theorem child_lt (D : Node m w B) (hm : 2 ≤ m) (i : Fin D.k) : D.d i < m := by
  have hs : (D.d i : ℝ) ≤ ∑ j, (D.d j : ℝ) :=
    Finset.single_le_sum (f := fun j => (D.d j : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have h : (D.d i : ℝ) < m := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith [D.half]
  exact_mod_cast h

theorem children_scale (D : Node m w B) (X c : ℝ) (f : ℕ → ℕ → ℝ) :
    D.children X (fun l v => f l v * c) = D.children X f * c := by
  unfold Node.children packed
  rw [add_mul, Finset.sum_mul, mul_assoc 4, Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_mul, mul_assoc, ite_mul, zero_mul]

/-- The physical reduction must work for every admissible segmentation
parameter and child budgets. R m w g e bounds gates by g and error by e. -/
structure Reduces (R : ℕ → ℕ → ℝ → ℝ → Prop) (n : ℕ) (p B δ : ℝ) : Prop where
  mono : ∀ {m w g e g' e'}, R m w g e → g ≤ g' → e ≤ e' → R m w g' e'
  step : ∀ m w, 2 ≤ m → m ≤ n → 1 ≤ w → w ≤ m → ∃ D : Node m w B,
    ∀ X : ℝ, 1 < X → ∀ g e : ℕ → ℕ → ℝ,
      (∀ i, R (D.d i) (min w (D.d i))
        (g (D.d i) (min w (D.d i))) (e (D.d i) (min w (D.d i)))) →
      (∀ l, 2 ≤ l → l ≤ segmentSize (radius m w) X → R l l (g l l) (e l l)) →
      R m w (D.work p X + D.children X g) (δ + D.children X e)

theorem close {δ : ℝ} {R : ℕ → ℕ → ℝ → ℝ → Prop} (H : Reduces R n p B δ)
    (hp : 0 < p) (hb : 1 ≤ B) (hδ : 0 ≤ δ) (hx : 1 < X) (hd : 16*B ≤ X^(p/2))
    (hm : 2 ≤ m) (hmn : m ≤ n) (hw : 1 ≤ w) (hwm : w ≤ m) :
    R m w (weight p m w * (4 * overhead p B X)) (weight p m w * (4 * δ)) := by
  induction m using Nat.strong_induction_on generalizing w with
  | h m ih =>
    obtain ⟨D, step⟩ := H.step m w hm hmn hw hwm
    have step' := step X hx (fun l v => weight p l v * (4 * overhead p B X))
      (fun l v => weight p l v * (4 * δ)) (fun i => by
        have hi := child_lt D hm i
        exact ih _ hi (D.nontrivial i) (le_trans hi.le hmn)
          (le_min hw (by have := D.nontrivial i; omega)) (min_le_right _ _))
      (fun l hl hs => by
        have hi := lt_of_le_of_lt hs (size_lt hm hx)
        exact ih _ hi hl (le_trans hi.le hmn) (by omega) le_rfl)
    rw [children_scale, children_scale] at step'
    have hc := contraction D hp hx hd
    have hb0 : 0 ≤ B := by linarith
    have hx0 : 0 ≤ X := by linarith
    apply H.mono step'
    · have hc' := mul_le_mul_of_nonneg_right hc
        (show 0 ≤ 4 * overhead p B X by unfold overhead; positivity)
      linarith [work_bound D hp hx hb hm hw]
    · have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ 4 * δ by positivity)
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hg := hm'.trans (weight_lower hp (by omega : 1 ≤ m) hw)
      linarith [mul_le_mul_of_nonneg_right hg hδ]

def divisor (p B : ℝ) : ℝ := B ^ (10/p)
def exponent (p : ℝ) : ℝ := 4 + p + 10/p

theorem divisor_bounds (hp : 0 < p) (hb : 2 ≤ B) :
    1 < divisor p B ∧ 16 * B ≤ divisor p B ^ (p/2) := by
  have hb' : 1 < B := by linarith
  have hb0 : 0 < B := by linarith
  unfold divisor
  refine ⟨Real.one_lt_rpow hb' (by positivity), ?_⟩
  rw [← Real.rpow_mul hb0.le, show 10 / p * (p/2) = (5:ℝ) by field_simp; ring,
    show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_succ]
  exact mul_le_mul_of_nonneg_right
    (by have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 4
        norm_num at ht
        exact ht) hb0.le

theorem overhead_le (hp : 0 < p) (hb : 2 ≤ B) :
    overhead p B (divisor p B) ≤ 4 * B ^ exponent p := by
  have hb' : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hx := (divisor_bounds hp hb).1.le
  have h1 : 1 ≤ B^2 * divisor p B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hb') hx
  have h2 : B ≤ B ^ exponent p := by
    have h3 : 0 < 10 / p := by positivity
    exact Real.self_le_rpow_of_one_le hb' (by unfold exponent; linarith)
  have h3 : B^2 * divisor p B * (B * B^p) * B = B ^ exponent p := by
    rw [exponent, Real.rpow_add hb0, Real.rpow_add hb0,
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, divisor]
    ring
  unfold overhead
  have h4 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ (B * B^p) * B by positivity)
  linarith

def tolerance (p L : ℝ) : ℝ := Real.exp (-(((2+p)/2 + 2) * L))

theorem error_budget {ε L : ℝ} (hp : 0 < p) (hn : 2 ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hL : Real.log (2*n/ε) ≤ L) :
    (n:ℝ)^((2+p)/2) * (4 * tolerance p L) ≤ ε / 3 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 2 * (n:ℝ) / ε ≤ Real.exp L := by
    rw [← Real.exp_log (by positivity : 0 < 2*(n:ℝ)/ε)]
    exact Real.exp_le_exp.mpr hL
  have ht := (div_le_iff₀ he).mp ha
  have hx := Real.exp_pos L
  have hh : (n:ℝ) ≤ Real.exp L := by nlinarith
  have hm := Real.rpow_le_rpow (by positivity) hh
    (show 0 ≤ (2+p)/2 by positivity)
  unfold tolerance
  rw [Real.exp_neg, add_mul, Real.exp_add, mul_comm _ L, Real.exp_mul,
    show 2 * L = L+L by ring, Real.exp_add,
    ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hl : 12 ≤ ε * (Real.exp L * Real.exp L) := by
    have : 4 ≤ Real.exp L := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ Real.exp L * ε by linarith) hx.le]
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ Real.exp L ^ ((2+p)/2) by positivity)]

theorem fourier_bound {R : ℕ → ℕ → ℝ → ℝ → Prop} {ε L : ℝ}
    (H : Reduces R n p B (tolerance p L))
    (hp : 0 < p) (hb : 2 ≤ B) (hn : 2 ≤ n) (hw : 1 ≤ w) (hwn : w ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hL : Real.log (2*n/ε) ≤ L) :
    R n w (weight p n w * (16 * B ^ exponent p)) (ε/3) := by
  obtain ⟨hx, hd⟩ := divisor_bounds hp hb
  have ht : 0 ≤ tolerance p L := (Real.exp_pos _).le
  have hg : 0 ≤ weight p n w := le_trans (by positivity)
    (weight_lower hp (show 1 ≤ n by omega) hw)
  apply H.mono (close H hp (by linarith) ht hx hd hn le_rfl hw hwn)
  · exact mul_le_mul_of_nonneg_left (by linarith [overhead_le hp hb]) hg
  · exact (mul_le_mul_of_nonneg_right (weight_le_full hp n w)
      (show 0 ≤ 4 * tolerance p L by positivity)).trans (error_budget hp hn he he' hL)

end FourierSchur.Recursion

end
end

-- Rank
section

/-!
# Rational matrix multiplication (2.2), §8

A rank witness comprises two families of rational linear forms and one
family of rational output matrices. Every input pair is quantified over.
The quoted external exponent estimate of [Pas26] is separated from the
infimum argument below.
-/
set_option autoImplicit false

noncomputable section
namespace FourierSchur.Rank

abbrev Mat (v : ℕ) := Matrix (Fin v) (Fin v) ℚ

def HasAlgorithm (v R : ℕ) : Prop :=
  ∃ (α β : Fin R → Mat v →ₗ[ℚ] ℚ) (γ : Fin R → Mat v),
    ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r

def bilinearRank (v : ℕ) : ℕ := sInf {R | HasAlgorithm v R}

def exponents : Set ℝ :=
  {t | ∃ v : ℕ, 2 ≤ v ∧ t = Real.logb (v : ℝ) (bilinearRank v)}

def omega : ℝ := sInf exponents

/-- The schoolbook bilinear identity indexed by triples of coordinates. -/
theorem schoolbook (v : ℕ) : HasAlgorithm v (v ^ 3) := by
  let e : Fin (v ^ 3) ≃ (Fin v × Fin v × Fin v) :=
    (Fintype.equivFinOfCardEq (by simp [pow_succ, mul_assoc])).symm
  refine ⟨fun r => Matrix.entryLinearMap ℚ ℚ (e r).1 (e r).2.2,
    fun r => Matrix.entryLinearMap ℚ ℚ (e r).2.2 (e r).2.1,
    fun r => Matrix.single (e r).1 (e r).2.1 1, ?_⟩
  intro A B
  let term := fun t : Fin v × Fin v × Fin v =>
    (A t.1 t.2.2 * B t.2.2 t.2.1) • (Matrix.single t.1 t.2.1 1 : Mat v)
  change A * B = ∑ r, term (e r)
  rw [Equiv.sum_comp e term, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  ext i j
  simp [term, Matrix.mul_apply, Matrix.sum_apply, Matrix.single, ite_and]

/-- Testing at right input 1 shows that the output vectors span all matrices. -/
theorem square_le_rank {v R : ℕ} (h : HasAlgorithm v R) : v ^ 2 ≤ R := by
  obtain ⟨α, β, γ, h⟩ := h
  have hs : Submodule.span ℚ (Set.range γ) = ⊤ := by
    refine top_unique ?_
    intro A _
    have hA := h A 1
    rw [mul_one] at hA
    rw [hA]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  simpa [Mat, Module.finrank_matrix, sq] using finrank_le_of_span_eq_top hs

theorem optimal (v : ℕ) : HasAlgorithm v (bilinearRank v) := by
  exact Nat.sInf_mem (s := {R | HasAlgorithm v R}) ⟨_, schoolbook v⟩

theorem rank_le {v R : ℕ} (h : HasAlgorithm v R) : bilinearRank v ≤ R :=
  Nat.sInf_le (s := {R | HasAlgorithm v R}) h

theorem rank_pos {v : ℕ} (hv : 2 ≤ v) : 0 < (bilinearRank v : ℝ) := by
  have h : 0 < v := by omega
  exact_mod_cast lt_of_lt_of_le (pow_pos h 2) (square_le_rank (optimal v))

theorem exponents_nonempty : exponents.Nonempty := ⟨_, 2, le_rfl, rfl⟩

theorem two_lower : (2 : ℝ) ∈ lowerBounds exponents := by
  rintro _ ⟨v, hv, rfl⟩
  have h : (1 : ℝ) < v := by exact_mod_cast show 1 < v by omega
  rw [Real.le_logb_iff_rpow_le h (rank_pos hv), Real.rpow_two]
  exact_mod_cast square_le_rank (optimal v)

theorem two_le_omega : 2 ≤ omega := le_csInf exponents_nonempty two_lower

theorem omega_le_log {v : ℕ} (hv : 2 ≤ v) :
    omega ≤ Real.logb (v : ℝ) (bilinearRank v) :=
  csInf_le ⟨2, two_lower⟩ ⟨v, hv, rfl⟩

theorem exists_algorithm {τ : ℝ} (h : omega < τ) :
    ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧ (R : ℝ) < (v : ℝ) ^ τ := by
  obtain ⟨_, ⟨v, hv, rfl⟩, ht⟩ := exists_lt_of_csInf_lt exponents_nonempty h
  have hv' : (1 : ℝ) < v := by exact_mod_cast show 1 < v by omega
  exact ⟨v, _, hv, optimal v, (Real.logb_lt_iff_lt_rpow hv' (rank_pos hv)).mp ht⟩

theorem omega_lt_of_algorithm {τ : ℝ} {v R : ℕ} (hv : 2 ≤ v) (ha : HasAlgorithm v R)
    (hr : (R : ℝ) < (v : ℝ) ^ τ) : omega < τ := by
  have hv' : (1 : ℝ) < v := by exact_mod_cast show 1 < v by omega
  refine (omega_le_log hv).trans_lt ((Real.logb_lt_iff_lt_rpow hv' (rank_pos hv)).mpr ?_)
  exact lt_of_le_of_lt (by exact_mod_cast rank_le ha) hr

theorem omega_le_three : omega ≤ 3 := by
  have hv : (2 : ℕ) ≤ 2 := le_rfl
  refine (omega_le_log hv).trans ?_
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < (2 : ℕ)) (rank_pos hv)]
  norm_num
  exact_mod_cast rank_le (schoolbook 2)

/-- The exact finitary content of the external bilinear-rank bound in Lemma 8.3. -/
def RankEstimate (p : ℝ) : Prop :=
  ∀ τ : ℝ, p < τ → ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧ (R : ℝ) < (v : ℝ) ^ τ

theorem rankEstimate_iff {p : ℝ} : RankEstimate p ↔ omega ≤ p := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨v, R, hv, ha, hr⟩ := h omega h'
    exact (lt_irrefl omega) (omega_lt_of_algorithm hv ha hr)
  · exact fun h _ hτ => exists_algorithm (h.trans_lt hτ)

theorem omega_le_nine_quarters (h : RankEstimate (9 / 4)) : omega ≤ 9 / 4 :=
  rankEstimate_iff.mp h

/-- The small matrix containing the same entry of each block. -/
def slices {v : ℕ} {I : Type} (A : Matrix (Fin v × I) (Fin v × I) ℚ) (i j : I) : Mat v :=
  Matrix.of fun a b => A (a,i) (b,j)

/-- A fixed rational linear form, applied pointwise to the blocks. -/
def combine {v : ℕ} {I : Type} (f : Mat v →ₗ[ℚ] ℚ)
    (A : Matrix (Fin v × I) (Fin v × I) ℚ) : Matrix I I ℚ :=
  Matrix.of fun i j => f (slices A i j)

/-- The scalar identity remains valid for noncommuting matrix blocks.
The order of the two factors in each recursive call matters. -/
theorem block_identity {v R : ℕ} {I : Type} [Fintype I]
    {α β : Fin R → Mat v →ₗ[ℚ] ℚ} {γ : Fin R → Mat v}
    (alg : ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r)
    (X Y : Matrix (Fin v × I) (Fin v × I) ℚ) (i j : I) :
    slices (X * Y) i j =
      ∑ r, ((combine (α r) X * combine (β r) Y) i j) • γ r := by
  calc
    slices (X * Y) i j = ∑ k, slices X i k * slices Y k j := by
      ext a b
      simp only [slices, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
        Fintype.sum_prod_type]
      exact Finset.sum_comm
    _ = ∑ r, ((combine (α r) X * combine (β r) Y) i j) • γ r := by
      simp_rw [alg, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm

/-- Arithmetic charge on side v^k: a scalar multiplication costs one,
and a node adds c times the number of entries in a child block. -/
def arithmetic (v R c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => R * arithmetic v R c k + c * (v ^ 2) ^ k

theorem padding {v a : ℕ} (hv : 2 ≤ v) (ha : 1 ≤ a) :
    a ≤ v ^ Nat.clog v a ∧ v ^ Nat.clog v a ≤ v * a := by
  refine ⟨Nat.le_pow_clog hv a, ?_⟩
  cases hk : Nat.clog v a with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos (by omega) ha
  | succ k =>
    rw [pow_succ']
    exact Nat.mul_le_mul_left v ((Nat.lt_clog_iff_pow_lt hv).mp (by omega)).le

/-- A strict rank gap absorbs the whole geometric sum, including the leaf cost. -/
theorem geometric_bound {v R : ℕ} {t : ℝ} (hs : v ^ 2 ≤ R)
    (hr : (R : ℝ) < t) (c k : ℕ) :
    (arithmetic v R c k : ℝ) ≤ (1 + (c : ℝ) / (t - R)) * t ^ k := by
  have hgap : 0 < t - R := sub_pos.mpr hr
  have ht : 0 ≤ t := (Nat.cast_nonneg R).trans hr.le
  let C := 1 + (c : ℝ) / (t - R)
  have habs : R * C + c ≤ C * t := by
    have hc : C * (t - R) = (t - R) + c := by
      unfold C
      rw [add_mul, div_mul_cancel₀ _ hgap.ne', one_mul]
    linarith
  change (arithmetic v R c k : ℝ) ≤ C * t ^ k
  induction k with
  | zero =>
    simp only [arithmetic, Nat.cast_one, pow_zero, mul_one, C]
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have hsk : ((v ^ 2 : ℕ) : ℝ) ^ k ≤ t ^ k :=
      pow_le_pow_left₀ (by positivity) (le_trans (by exact_mod_cast hs : ((v ^ 2 : ℕ) : ℝ) ≤ R) hr.le) k
    rw [arithmetic, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (R : ℝ) * (C * t ^ k) + c * t ^ k :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
          (mul_le_mul_of_nonneg_left hsk (by positivity))
      _ = (R * C + c) * t ^ k := by rw [add_mul ((R : ℝ) * C) c, mul_assoc]
      _ ≤ C * t * t ^ k := mul_le_mul_of_nonneg_right habs (by positivity)
      _ = C * t ^ (k+1) := by rw [mul_assoc, pow_succ']

/-- Uniform in the input side and including rounding up to the next power of v. -/
theorem arithmetic_bound {τ : ℝ} (hτ : omega < τ) :
    ∃ v R : ℕ, 2 ≤ v ∧ HasAlgorithm v R ∧ (R : ℝ) < (v : ℝ) ^ τ ∧
      ∀ c : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 1 ≤ a →
        (arithmetic v R c (Nat.clog v a) : ℝ) ≤ C * (a : ℝ) ^ τ := by
  obtain ⟨v, R, hv, alg, hr⟩ := exists_algorithm hτ
  refine ⟨v, R, hv, alg, hr, ?_⟩
  intro c
  have hg : 0 < (v : ℝ) ^ τ - R := sub_pos.mpr hr
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast show 0 < v by omega
  have ht : 0 ≤ τ := by linarith [two_le_omega]
  let C := 1 + (c : ℝ) / ((v : ℝ) ^ τ - R)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C * (v : ℝ) ^ τ, by positivity, ?_⟩
  intro a ha
  have hp : (v : ℝ) ^ Nat.clog v a ≤ (v : ℝ) * a := by
    exact_mod_cast (padding hv ha).2
  refine (geometric_bound (square_le_rank alg) hr c _).trans ?_
  rw [Real.rpow_pow_comm hv0.le, mul_assoc, ← Real.mul_rpow hv0.le (Nat.cast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hp ht) hC.le

def indexEquiv (v k : ℕ) : Fin v × Fin (v ^ k) ≃ Fin (v ^ (k+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' v k).symm)

/-- One recursive level, with all R child products retained until recombination. -/
def step {v R k : ℕ} (α β : Fin R → Mat v →ₗ[ℚ] ℚ) (γ : Fin R → Mat v)
    (recMul : Mat (v^k) → Mat (v^k) → Mat (v^k)) (X Y : Mat (v^(k+1))) : Mat (v^(k+1)) :=
  let e := indexEquiv v k
  let products := fun r => recMul (combine (α r) (X.submatrix e e))
    (combine (β r) (Y.submatrix e e))
  Matrix.of fun i j =>
    (∑ r, (products r (e.symm i).2 (e.symm j).2) • γ r) (e.symm i).1 (e.symm j).1

def recProduct {v R : ℕ} (α β : Fin R → Mat v →ₗ[ℚ] ℚ) (γ : Fin R → Mat v) :
    (k : ℕ) → Mat (v ^ k) → Mat (v ^ k) → Mat (v ^ k)
  | 0 => fun X Y => X * Y
  | k+1 => step (k := k) α β γ (recProduct α β γ k)

theorem recProduct_eq {v R : ℕ}
    {α β : Fin R → Mat v →ₗ[ℚ] ℚ} {γ : Fin R → Mat v}
    (alg : ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r)
    (k : ℕ) (X Y : Mat (v ^ k)) : recProduct α β γ k X Y = X * Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let e := indexEquiv v k
    ext i j
    obtain ⟨⟨a,i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b,j⟩, rfl⟩ := e.surjective j
    have h := block_identity alg (X.submatrix e e) (Y.submatrix e e) i j
    rw [Matrix.submatrix_mul_equiv] at h
    simp only [recProduct, step, Matrix.of_apply, ih, show indexEquiv v k = e from rfl,
      Equiv.symm_apply_apply]
    exact congrArg (fun A : Mat v => A a b) h.symm

def pad {a : ℕ} (n : ℕ) (A : Mat a) : Mat n :=
  Matrix.of fun i j => if h : i.val < a ∧ j.val < a then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

theorem crop_product {a n : ℕ} (h : a ≤ n) (A B : Mat a) :
    (pad n A * pad n B).submatrix (Fin.castLE h) (Fin.castLE h) = A * B := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro k hk
    have hn : ¬ k.val < a := fun ht => hk ⟨⟨k.val, ht⟩, rfl⟩
    simp [pad, hn]
  · intro k
    simp [pad, i.isLt, j.isLt, k.isLt]

abbrev ZMat (a : ℕ) := Matrix (Fin a) (Fin a) ℤ

/-- Use the padded algorithm to form an integer product. The final extraction
of numerators is justified by integrality, rather than rounding. -/
def integerProduct {v R a : ℕ} (hv : 2 ≤ v)
    (α β : Fin R → Mat v →ₗ[ℚ] ℚ) (γ : Fin R → Mat v) (X Y : ZMat a) : ZMat a :=
  let k := Nat.clog v a
  let lift := fun A : ZMat a => pad (v ^ k) (A.map (Int.castRingHom ℚ))
  let embed := Fin.castLE (Nat.le_pow_clog hv a)
  ((recProduct α β γ k (lift X) (lift Y)).submatrix embed embed).map Rat.num

theorem integerProduct_eq {v R a : ℕ} (hv : 2 ≤ v)
    {α β : Fin R → Mat v →ₗ[ℚ] ℚ} {γ : Fin R → Mat v}
    (alg : ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r)
    (X Y : ZMat a) : integerProduct hv α β γ X Y = X * Y := by
  unfold integerProduct
  dsimp only
  rw [recProduct_eq alg, crop_product, ← Matrix.map_mul]
  ext i j
  simp

/-- Compute, add to a separate output, then uncompute. The scratch
register need not be initialized for bijectivity. -/
def reversibleProduct {a : ℕ} (f : ZMat a → ZMat a → ZMat a) :
    (ZMat a × ZMat a × ZMat a × ZMat a) ≃ (ZMat a × ZMat a × ZMat a × ZMat a) where
  toFun
    | (X,Y,Z,W) => (X,Y,Z + (W + f X Y), (W + f X Y) - f X Y)
  invFun
    | (X,Y,Z,W) => (X,Y,Z - (W + f X Y), W)
  left_inv := by rintro ⟨X,Y,Z,W⟩; simp
  right_inv := by rintro ⟨X,Y,Z,W⟩; simp

theorem clean_product {v R a : ℕ} (hv : 2 ≤ v)
    {α β : Fin R → Mat v →ₗ[ℚ] ℚ} {γ : Fin R → Mat v}
    (alg : ∀ A B : Mat v, A * B = ∑ r, (α r A * β r B) • γ r)
    (X Y : ZMat a) :
    reversibleProduct (integerProduct hv α β γ) (X,Y,0,0) = (X,Y,X * Y,0) := by
  simp [reversibleProduct, integerProduct_eq hv alg]

/-- Simultaneously clear all denominators of one fixed coefficient table. -/
theorem clear_table {I : Type} [Fintype I] (f : I → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : I → ℤ, ∀ i, (z i : ℚ) = D * f i := by
  let D := ∏ i, (f i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (f i).den_pos
  have hd : ∀ i, (f i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using hd
  refine ⟨D, hD, fun i => (k i : ℤ) * (f i).num, ?_⟩
  intro i
  have hn : ((f i).den : ℚ) ≠ 0 := by exact_mod_cast (f i).den_ne_zero
  have he := (eq_div_iff hn).mp (f i).num_div_den.symm
  rw [hk i, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm ((f i).den : ℚ),
    mul_assoc, mul_comm ((f i).den : ℚ), he]

def dot {v : ℕ} (z X : ZMat v) : ℤ := ∑ i, ∑ j, z i j * X i j

theorem clear_forms {v R : ℕ} (α : Fin R → Mat v →ₗ[ℚ] ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : Fin R → ZMat v, ∀ r X,
      (dot (z r) X : ℚ) = D * α r (X.map (Int.castRingHom ℚ)) := by
  obtain ⟨D, hD, z, hz⟩ := clear_table (fun t : Fin R × Fin v × Fin v =>
    α t.1 (Matrix.single t.2.1 t.2.2 1))
  refine ⟨D, hD, fun r => Matrix.of (fun i j => z (r,i,j)), ?_⟩
  intro r X
  have heq : X.map (Int.castRingHom ℚ) =
      ∑ i, ∑ j, ((X i j : ℚ) • (Matrix.single i j 1 : Mat v)) := by
    rw [Matrix.matrix_eq_sum_single (X.map (Int.castRingHom ℚ))]
    simp [Matrix.smul_single]
  rw [heq]
  simp only [dot, Int.cast_sum, Int.cast_mul, Matrix.of_apply, hz, map_sum,
    map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by ring)

/-- Every exact rational identity yields an integer one with a single
fixed positive divisor. This supplies exact divisions for recursive calls. -/
theorem integer_identity {v R : ℕ} (alg : HasAlgorithm v R) :
    ∃ d : ℕ, 0 < d ∧ ∃ a b c : Fin R → ZMat v,
      ∀ X Y : ZMat v, ∀ i j, (d : ℤ) * (X * Y) i j =
        ∑ r, dot (a r) X * dot (b r) Y * c r i j := by
  obtain ⟨α, β, γ, halg⟩ := alg
  obtain ⟨A, hA, a, ha⟩ := clear_forms α
  obtain ⟨B, hB, b, hb⟩ := clear_forms β
  obtain ⟨C, hC, c, hc⟩ := clear_table (fun t : Fin R × Fin v × Fin v => γ t.1 t.2.1 t.2.2)
  refine ⟨A*B*C, by positivity, a, b, fun r => Matrix.of (fun i j => c (r,i,j)), ?_⟩
  intro X Y i j
  apply Int.cast_injective (α := ℚ)
  have h := halg (X.map (Int.castRingHom ℚ)) (Y.map (Int.castRingHom ℚ))
  rw [← Matrix.map_mul] at h
  have h' := congrArg (fun Z : Mat v => Z i j) h
  simp only [Matrix.map_apply, Int.coe_castRingHom, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at h'
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Int.cast_sum, Matrix.of_apply,
    ha, hb, hc, h', Int.coe_castRingHom, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _ => by ring)

/-- A fixed integer linear combination adds a bounded number of bits.
The same estimate covers every partial sum. -/
theorem bit_growth {I : Type} [Fintype I] (z : I → ℤ) :
    ∃ b : ℕ, ∀ p : ℕ, ∀ x : I → ℤ, (∀ i, |x i| ≤ (2:ℤ)^p) →
      ∀ s : Finset I, |∑ i ∈ s, z i * x i| ≤ (2:ℤ)^(p+b) := by
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (∑ i, |z i|) (by norm_num : (1:ℤ) < 2)
  refine ⟨b, ?_⟩
  intro p x hx s
  calc
    _ ≤ ∑ i ∈ s, |z i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |z i| * (2:ℤ)^p := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    _ = (∑ i ∈ s, |z i|) * (2:ℤ)^p := (Finset.sum_mul ..).symm
    _ ≤ (2:ℤ)^b * 2^p := mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg s.subset_univ (fun _ _ _ => abs_nonneg _)).trans hb.le)
      (by positivity)
    _ = (2:ℤ)^(p+b) := by rw [mul_comm, pow_add]

def zSlice {v : ℕ} {I : Type} (X : Matrix (Fin v × I) (Fin v × I) ℤ)
    (i j : I) : ZMat v := Matrix.of fun a b => X (a,i) (b,j)

def zCombine {v : ℕ} {I : Type} (c : ZMat v)
    (X : Matrix (Fin v × I) (Fin v × I) ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j => dot c (zSlice X i j)

def ZIdentity {v R : ℕ} (d : ℕ) (a b c : Fin R → ZMat v) : Prop :=
  ∀ X Y : ZMat v, ∀ i j, (d : ℤ) * (X * Y) i j =
    ∑ r, dot (a r) X * dot (b r) Y * c r i j

theorem integer_block {v R d : ℕ} {I : Type} [Fintype I]
    {a b c : Fin R → ZMat v} (h : ZIdentity d a b c)
    (X Y : Matrix (Fin v × I) (Fin v × I) ℤ) (i j : I) (s t : Fin v) :
    (d : ℤ) * (X * Y) (s,i) (t,j) =
      ∑ r, (zCombine (a r) X * zCombine (b r) Y) i j * c r s t := by
  have hm : (X * Y) (s,i) (t,j) =
      ∑ k, (zSlice X i k * zSlice Y k j) s t := by
    simp only [zSlice, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hm, Finset.mul_sum]
  simp_rw [show ∀ k, (d : ℤ) * (zSlice X i k * zSlice Y k j) s t =
      ∑ r, dot (a r) (zSlice X i k) * dot (b r) (zSlice Y k j) * c r s t from
    fun k => h _ _ s t]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

def zStep {v R k : ℕ} (d : ℕ) (a b c : Fin R → ZMat v)
    (child : ZMat (v^k) → ZMat (v^k) → ZMat (v^k))
    (X Y : ZMat (v^(k+1))) : ZMat (v^(k+1)) :=
  let e := indexEquiv v k
  let products := fun r => child (zCombine (a r) (X.submatrix e e))
    (zCombine (b r) (Y.submatrix e e))
  Matrix.of fun i j =>
    (∑ r, (products r (e.symm i).2 (e.symm j).2) * c r (e.symm i).1 (e.symm j).1) / (d : ℤ)

def zRecProduct {v R : ℕ} (d : ℕ) (a b c : Fin R → ZMat v) :
    (k : ℕ) → ZMat (v ^ k) → ZMat (v ^ k) → ZMat (v ^ k)
  | 0 => fun X Y => X * Y
  | k+1 => zStep (k := k) d a b c (zRecProduct d a b c k)

theorem zRecProduct_eq {v R d : ℕ} (hd : 0 < d)
    {a b c : Fin R → ZMat v} (h : ZIdentity d a b c)
    (k : ℕ) (X Y : ZMat (v ^ k)) : zRecProduct d a b c k X Y = X * Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let e := indexEquiv v k
    ext i j
    obtain ⟨⟨s,i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨t,j⟩, rfl⟩ := e.surjective j
    have he := integer_block h (X.submatrix e e) (Y.submatrix e e) i j s t
    rw [Matrix.submatrix_mul_equiv] at he
    simp only [zRecProduct, zStep, Matrix.of_apply, ih, show indexEquiv v k = e from rfl,
      Equiv.symm_apply_apply]
    rw [← he, Int.mul_ediv_cancel_left _ (by omega), Matrix.submatrix_apply]

/-- Counting one multiply and one accumulation per term, plus one
exact division per output. Coefficients are fixed at compiler time. -/
def localOps (v R : ℕ) : ℕ := 2 * R * (2 * v ^ 2) + v ^ 2 * (2 * R + 1)

theorem integer_arithmetic_bound {τ : ℝ} (hτ : omega < τ) :
    ∃ v R d : ℕ, 2 ≤ v ∧ 0 < d ∧ ∃ a b c : Fin R → ZMat v, ZIdentity d a b c ∧
      (∀ k : ℕ, ∀ X Y : ZMat (v ^ k), zRecProduct d a b c k X Y = X * Y) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (arithmetic v R (localOps v R) (Nat.clog v n) : ℝ) ≤ C * (n : ℝ) ^ τ := by
  obtain ⟨v, R, hv, alg, _, hc⟩ := arithmetic_bound hτ
  obtain ⟨d, hd, a, b, c, h⟩ := integer_identity alg
  exact ⟨v, R, d, hv, hd, a, b, c, h, zRecProduct_eq hd h, hc _⟩

/-- One fixed bound suffices for all coefficient rows, even when only a
prefix of a row has been evaluated. -/
def RowSize {I : Type} [Fintype I] (B : ℕ) (z : I → ℤ) : Prop :=
  ∀ p : ℕ, ∀ x : I → ℤ, (∀ i, |x i| ≤ (2:ℤ)^p) →
    ∀ s : Finset I, |∑ i ∈ s, z i * x i| ≤ (2:ℤ)^(p+B)

theorem rowSize_mono {I : Type} [Fintype I] {z : I → ℤ} {b B : ℕ}
    (hz : RowSize b z) (hb : b ≤ B) : RowSize B z := by
  intro p x hx s
  exact (hz p x hx s).trans (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hb p))

theorem rowSize_uniform {I J : Type} [Fintype I] [Fintype J] (z : J → I → ℤ) :
    ∃ B : ℕ, ∀ j, RowSize B (z j) := by
  choose b hb using (fun j => bit_growth (z j))
  exact ⟨Finset.univ.sup b, fun j => rowSize_mono (hb j)
    (Finset.le_sup (f := b) (Finset.mem_univ j))⟩

def RowsFit {v R : ℕ} (B : ℕ) (a b c : Fin R → ZMat v) : Prop :=
  (∀ r, RowSize B (fun t : Fin v × Fin v => a r t.1 t.2)) ∧
  (∀ r, RowSize B (fun t : Fin v × Fin v => b r t.1 t.2)) ∧
  (∀ i j, RowSize B (fun r => c r i j))

theorem rowsFit_exists {v R : ℕ} (a b c : Fin R → ZMat v) :
    ∃ B : ℕ, RowsFit B a b c := by
  obtain ⟨A, ha⟩ := rowSize_uniform (fun r => fun t : Fin v × Fin v => a r t.1 t.2)
  obtain ⟨B, hb⟩ := rowSize_uniform (fun r => fun t : Fin v × Fin v => b r t.1 t.2)
  obtain ⟨C, hc⟩ := rowSize_uniform (fun t : Fin v × Fin v => fun r => c r t.1 t.2)
  exact ⟨A+B+C, fun r => rowSize_mono (ha r) (by omega),
    fun r => rowSize_mono (hb r) (by omega), fun i j =>
      rowSize_mono (hc (i,j)) (by omega)⟩

def Fits {n : ℕ} (p : ℕ) (X : ZMat n) : Prop := ∀ i j, |X i j| ≤ (2:ℤ)^p

theorem combine_fits {v n N p B : ℕ} {X : ZMat N} (hx : Fits p X)
    (e : Fin v × Fin n → Fin N) {a : ZMat v}
    (ha : RowSize B (fun t : Fin v × Fin v => a t.1 t.2)) :
    Fits (p+B) (zCombine a (X.submatrix e e)) := by
  intro i j
  have h := ha p (fun t => X (e (t.1,i)) (e (t.2,j))) (fun _ => hx _ _) Finset.univ
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Every product output and every partial accumulation in a recombination
fits within the allocation. The predicate traverses the actual recursion. -/
def TraceFits {v R : ℕ} (d : ℕ) (a b c : Fin R → ZMat v) (w : ℕ) :
    (k : ℕ) → ZMat (v ^ k) → ZMat (v ^ k) → Prop
  | 0, X, Y => Fits w (X * Y)
  | k+1, X, Y =>
    let e := indexEquiv v k
    let U := fun r => zCombine (a r) (X.submatrix e e)
    let V := fun r => zCombine (b r) (Y.submatrix e e)
    let P := fun r => zRecProduct d a b c k (U r) (V r)
    (∀ r, TraceFits d a b c w k (U r) (V r)) ∧
    (∀ i j s t, ∀ S : Finset (Fin R), |∑ r ∈ S, c r s t * P r i j| ≤ (2:ℤ)^w) ∧
    Fits w (X * Y)

theorem fits_mono {n p w : ℕ} {X : ZMat n} (hx : Fits p X) (hp : p ≤ w) : Fits w X :=
  fun i j => (hx i j).trans (pow_le_pow_right₀ (by norm_num) hp)

/-- Integer intermediates require at most 2p + 3B k bits of magnitude,
where B is fixed by the coefficient tables and k is the recursion depth. -/
theorem trace_bound {v R d B p w : ℕ} {a b c : Fin R → ZMat v}
    (hd : 0 < d) (h : ZIdentity d a b c) (hb : RowsFit B a b c)
    (k : ℕ) (X Y : ZMat (v ^ k)) (hx : Fits p X) (hy : Fits p Y)
    (hw : 2*p + 3*B*k ≤ w) :
    TraceFits d a b c w k X Y ∧ Fits (2*p + 3*B*k) (X * Y) := by
  induction k generalizing p with
  | zero =>
    have h0 : Fits (2*p + 3*B*0) (X * Y) := by
      intro i j
      change |∑ t : Fin 1, X i t * Y t j| ≤ _
      rw [Fintype.sum_unique, abs_mul, Nat.mul_zero, Nat.add_zero, two_mul p, pow_add]
      exact mul_le_mul (hx i _) (hy _ j) (abs_nonneg _) (by positivity)
    exact ⟨fits_mono h0 hw, h0⟩
  | succ k ih =>
    let e := indexEquiv v k
    let U := fun r => zCombine (a r) (X.submatrix e e)
    let V := fun r => zCombine (b r) (Y.submatrix e e)
    let P := fun r => zRecProduct d a b c k (U r) (V r)
    let q := 2*(p+B) + 3*B*k
    have hq : q + B = 2*p + 3*B*(k+1) := by unfold q; ring
    have hqw : q ≤ w := by omega
    have child := fun r => ih (U r) (V r) (combine_fits hx e (hb.1 r))
      (combine_fits hy e (hb.2.1 r)) hqw
    have hp : ∀ r, Fits q (P r) := by
      intro r
      unfold P
      rw [zRecProduct_eq hd h]
      exact (child r).2
    have partialSum := fun i j s t => hb.2.2 s t q (fun r => P r i j) (fun r => hp r i j)
    have ho : Fits (2*p + 3*B*(k+1)) (X * Y) := by
      intro i j
      obtain ⟨⟨s,i⟩, rfl⟩ := e.surjective i
      obtain ⟨⟨t,j⟩, rfl⟩ := e.surjective j
      have he := integer_block h (X.submatrix e e) (Y.submatrix e e) i j s t
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_apply] at he
      have hs := partialSum i j s t Finset.univ
      simp only [P, U, V, zRecProduct_eq hd h, mul_comm (c _ _ _), ← he, abs_mul, hq] at hs
      exact (le_mul_of_one_le_left (abs_nonneg _)
        (show (1:ℤ) ≤ |(d:ℤ)| from (by omega : (1:ℤ) ≤ d).trans (le_abs_self _))).trans hs
    refine ⟨⟨fun r => (child r).1, ?_, fits_mono ho hw⟩, ho⟩
    intro i j s t S
    exact (partialSum i j s t S).trans (pow_le_pow_right₀ (by norm_num) (hq.le.trans hw))

def zPad {a : ℕ} (n : ℕ) (A : ZMat a) : ZMat n :=
  Matrix.of fun i j => if h : i.val < a ∧ j.val < a then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

theorem zPad_fits {a p : ℕ} {X : ZMat a} (hx : Fits p X) (n : ℕ) : Fits p (zPad n X) := by
  intro i j
  simp only [zPad, Matrix.of_apply]
  split
  · exact hx _ _
  · simp

theorem zCrop_product {a n : ℕ} (h : a ≤ n) (A B : ZMat a) :
    (zPad n A * zPad n B).submatrix (Fin.castLE h) (Fin.castLE h) = A * B := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro k hk
    have hn : ¬ k.val < a := fun ht => hk ⟨⟨k.val, ht⟩, rfl⟩
    simp [zPad, hn]
  · intro k
    simp [zPad, i.isLt, j.isLt, k.isLt]

def zProduct {v R n : ℕ} (hv : 2 ≤ v) (d : ℕ) (a b c : Fin R → ZMat v)
    (X Y : ZMat n) : ZMat n :=
  let k := Nat.clog v n
  let embed := Fin.castLE (Nat.le_pow_clog hv n)
  (zRecProduct d a b c k (zPad (v^k) X) (zPad (v^k) Y)).submatrix embed embed

theorem clean_integer_product {v R d n : ℕ} (hv : 2 ≤ v) (hd : 0 < d)
    {a b c : Fin R → ZMat v} (h : ZIdentity d a b c)
    (X Y : ZMat n) :
    reversibleProduct (zProduct hv d a b c) (X,Y,0,0) = (X,Y,X * Y,0) := by
  simp [reversibleProduct, zProduct, zRecProduct_eq hd h, zCrop_product]

theorem width_bound {v : ℕ} (hv : 2 ≤ v) (p B n : ℕ) :
    2*p + 3*B*Nat.clog v n ≤ (2+3*B)*(p + Nat.clog 2 n) := by
  have hh := Nat.mul_le_mul_left (3*B) (Nat.clog_anti_left (by decide : 1 < 2) hv (n := n))
  rw [add_mul, mul_add, mul_add]
  omega

/-- Abstract arithmetic charge with degree-j bit cost per integer operation.
The constants depend on τ and j, independently of the two input sizes. -/
theorem weighted_charge {τ : ℝ} (hτ : omega < τ) (j : ℕ) :
    ∃ v R d : ℕ, ∃ hv : 2 ≤ v, 0 < d ∧ ∃ a b c : Fin R → ZMat v,
      ZIdentity d a b c ∧ ∃ B : ℕ, RowsFit B a b c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n p : ℕ, 1 ≤ n →
        (∀ X Y : ZMat n, Fits p X → Fits p Y →
          reversibleProduct (zProduct hv d a b c) (X,Y,0,0) = (X,Y,X * Y,0) ∧
          TraceFits d a b c ((2+3*B)*(p + Nat.clog 2 n)) (Nat.clog v n)
            (zPad (v ^ Nat.clog v n) X) (zPad (v ^ Nat.clog v n) Y)) ∧
        (arithmetic v R (localOps v R) (Nat.clog v n) : ℝ) *
          ((2 + 3*(B:ℝ)) * ((p:ℝ) + Nat.clog 2 n))^j ≤
            C * (n : ℝ)^τ * ((p:ℝ) + Nat.clog 2 n)^j := by
  obtain ⟨v, R, d, hv, hd, a, b, c, h, _, C, hC, cost⟩ := integer_arithmetic_bound hτ
  obtain ⟨B, hB⟩ := rowsFit_exists a b c
  refine ⟨v, R, d, hv, hd, a, b, c, h, B, hB, C * (2+3*(B:ℝ))^j, by positivity, ?_⟩
  intro n p hn
  constructor
  · intro X Y hx hy
    exact ⟨clean_integer_product hv hd h X Y, (trace_bound hd h hB _ _ _
      (zPad_fits hx _) (zPad_fits hy _) (width_bound hv p B n)).1⟩
  · refine (mul_le_mul_of_nonneg_right (cost n hn) (by positivity :
      0 ≤ ((2 + 3*(B:ℝ)) * ((p:ℝ) + Nat.clog 2 n))^j)).trans_eq ?_
    rw [mul_pow]
    ring

end FourierSchur.Rank

end
end

-- Type A
section

set_option autoImplicit false

namespace FourierSchur.Orthogonality.TypeA
open Equiv

/-- The three local relations for a family of adjacent-generator matrices. -/
structure Relations {M : Type} [Monoid M] (n : ℕ) (s : ℕ → M) : Prop where
  inv : ∀ i, i + 1 < n → s i * s i = 1
  far : ∀ i j, i + 1 < j → j + 1 < n → s j * s i = s i * s j
  braid : ∀ i, i + 2 < n →
    s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)

def Allowed (n t : ℕ) (w : List ℕ) : Prop := ∀ i ∈ w, t ≤ i ∧ i + 1 < n

def eval {M : Type} [Monoid M] (s : ℕ → M) (w : List ℕ) : M := (w.map s).prod

def move {M : Type} [Monoid M] (s : ℕ → M) (t : ℕ) : ℕ → M
  | 0 => 1
  | i+1 => if t ≤ i then s i * move s t i else 1

variable {n t i j : ℕ} {M : Type} [Monoid M] {s : ℕ → M}

theorem allowed_cons {w : List ℕ} :
    Allowed n t (j::w) ↔ (t ≤ j ∧ j + 1 < n) ∧ Allowed n t w := by
  simp [Allowed]

theorem eval_cons (s : ℕ → M) (w : List ℕ) (j : ℕ) :
    eval s (j::w) = s j * eval s w := by
  simp [eval]

theorem move_same (s : ℕ → M) (t : ℕ) : move s t t = 1 := by
  cases t <;> simp [move]

theorem move_succ (s : ℕ → M) (h : t ≤ i) : move s t (i+1) = s i * move s t i := by
  simp [move,h]

theorem move_after (r : Relations n s) (h : i < j) (hj : j + 1 < n) :
    s j * move s t i = move s t i * s j := by
  induction i with
  | zero => simp [move]
  | succ i ih =>
    by_cases ht : t ≤ i
    · rw [move_succ _ ht, ← mul_assoc, r.far i j h hj, mul_assoc, ih (by omega), mul_assoc]
    · simp [move,ht]

theorem move_before (r : Relations n s) (ht : t ≤ j) (h : j + 1 < i) (hi : i < n) :
    s j * move s t i = move s t i * s (j+1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : j + 1 = i
    · subst i
      rw [move_succ _ (show t ≤ j+1 by omega), move_succ _ ht,
        ← mul_assoc, ← mul_assoc, r.braid _ hi, mul_assoc, move_after (i := j) (j := j+1) r (by omega) hi]
      simp only [mul_assoc]
    · rw [move_succ _ (show t ≤ i by omega), ← mul_assoc, ← r.far j i (by omega) hi,
        mul_assoc, ih (by omega) (by omega), mul_assoc]

/-- Split off the image of the smallest active label. The same residual word
works simultaneously in every monoid satisfying the local relations. -/
theorem factor (ht : t < n) (w : List ℕ) (hw : Allowed n t w) :
    ∃ i v, t ≤ i ∧ i < n ∧ Allowed n (t+1) v ∧
      ∀ {M : Type} [Monoid M] (s : ℕ → M), Relations n s →
        eval s w = move s t i * eval s v := by
  induction w with
  | nil =>
    refine ⟨t,[],le_rfl,ht,by simp [Allowed], ?_⟩
    intro M _ s _
    rw [move_same, one_mul]
  | cons j w ih =>
    obtain ⟨⟨hj, hjn⟩,hw⟩ := allowed_cons.mp hw
    obtain ⟨i,v,hit,hin,hv,he⟩ := ih hw
    by_cases h : j = i
    · subst j
      refine ⟨i+1,v,by omega,hjn,hv,?_⟩
      intro M _ s r
      rw [eval_cons, he _ r, move_succ _ hit, mul_assoc]
    by_cases h' : j+1 = i
    · subst i
      refine ⟨j,v,hj,by omega,hv,?_⟩
      intro M _ s r
      rw [eval_cons, he _ r, move_succ _ hj, ← mul_assoc, ← mul_assoc, r.inv _ hjn, one_mul]
    by_cases h'' : i < j
    · refine ⟨i,j::v,hit,hin,allowed_cons.mpr ⟨⟨by omega,hjn⟩,hv⟩,?_⟩
      intro M _ s r
      rw [eval_cons, he _ r, ← mul_assoc, move_after r h'' hjn, eval_cons, mul_assoc]
    · refine ⟨i,(j+1)::v,hit,hin,allowed_cons.mpr ⟨⟨by omega,by omega⟩,hv⟩,?_⟩
      intro M _ s r
      rw [eval_cons, he _ r, ← mul_assoc, move_before r hj (by omega) hin, eval_cons, mul_assoc]

def adjacent (n i : ℕ) : Perm (Fin n) :=
  if h : i + 1 < n then swap ⟨i,by omega⟩ ⟨i+1,h⟩ else 1

theorem adjacent_eq (h : i + 1 < n) :
    adjacent n i = swap ⟨i,by omega⟩ ⟨i+1,h⟩ := by
  simp [adjacent,h]

theorem adjacent_braid (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    swap x y * swap y z * swap x y = swap y z * swap x y * swap y z := by
  rw [swap_mul_swap_mul_swap hxy hxz, swap_comm z x]
  rw [swap_comm x y, swap_comm y z]
  exact swap_mul_swap_mul_swap hyz.symm hxz.symm

theorem adjacent_relations (n : ℕ) : Relations n (adjacent n) := by
  constructor
  · intro i hi
    simp [adjacent_eq hi]
  · intro i j h hj
    rw [adjacent_eq hj, adjacent_eq (show i+1 < n by omega)]
    exact (Perm.disjoint_swap_swap (by simp; omega)).commute
  · intro i hi
    rw [adjacent_eq (show i+1 < n by omega), adjacent_eq hi]
    apply adjacent_braid <;> simp [Fin.ext_iff] <;> omega

theorem eval_fixes {w : List ℕ} (h : Allowed n (t+1) w) (ht : t < n) :
    eval (adjacent n) w ⟨t,ht⟩ = ⟨t,ht⟩ := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨⟨hj,hjn⟩, hw⟩ := allowed_cons.mp h
    rw [eval_cons, Perm.mul_apply, ih hw, adjacent_eq hjn]
    apply swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff] <;> omega

theorem move_value (ht : t ≤ i) (hi : i < n) :
    move (adjacent n) t i ⟨t,by omega⟩ = ⟨i,hi⟩ := by
  induction i with
  | zero =>
    have : t = 0 := by omega
    subst t; rfl
  | succ i ih =>
    by_cases h : t = i+1
    · subst t
      rw [move_same]; rfl
    · rw [move_succ _ (show t ≤ i by omega), Perm.mul_apply, ih (by omega) (by omega),
        adjacent_eq hi, swap_apply_left]

theorem word_unique {t : ℕ} (r : Relations n s) (w v : List ℕ) (hw : Allowed n t w)
    (hv : Allowed n t v) (he : eval (adjacent n) w = eval (adjacent n) v) :
    eval s w = eval s v := by
  by_cases ht : t < n
  · obtain ⟨i,w',hi,hin,hw',ew⟩ := factor ht w hw
    obtain ⟨j,v',hj,hjn,hv',ev⟩ := factor ht v hv
    rw [ew _ (adjacent_relations n), ev _ (adjacent_relations n)] at he
    have h := DFunLike.congr_fun he ⟨t,ht⟩
    rw [Perm.mul_apply, Perm.mul_apply, eval_fixes hw' ht, eval_fixes hv' ht,
      move_value hi hin, move_value hj hjn] at h
    have hij : i = j := congrArg Fin.val h
    subst j
    have hs := word_unique r w' v' hw' hv' (mul_left_cancel he)
    rw [ew _ r, ev _ r, hs]
  · have emp : ∀ l, Allowed n t l → l = [] := by
      rintro (_|⟨j,l⟩) h
      · rfl
      · have := (allowed_cons.mp h).1
        omega
    rw [emp _ hw, emp _ hv]
termination_by n - t
decreasing_by omega

def generated (n : ℕ) : Submonoid (Perm (Fin n)) where
  carrier g := ∃ w, Allowed n 0 w ∧ eval (adjacent n) w = g
  one_mem' := ⟨[], by simp [Allowed], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨v ++ w, ?_, by simp [eval]⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (hv i) (hw i)

theorem generated_swap_forward (x : Fin n) (i : ℕ) (hi : i < n) (hx : x.val ≤ i) :
    swap x (⟨i,hi⟩ : Fin n) ∈ generated n := by
  induction i with
  | zero =>
    rw [show x = ⟨0,hi⟩ by apply Fin.ext; exact Nat.eq_zero_of_le_zero hx, swap_self]
    exact (generated n).one_mem
  | succ i ih =>
    by_cases he : x.val = i+1
    · rw [show x = ⟨i+1,hi⟩ by exact Fin.ext he, swap_self]
      exact (generated n).one_mem
    refine SubmonoidClass.swap_mem_trans _ (ih (by omega) (by omega)) ?_
    refine ⟨[i],by simp [Allowed, hi],?_⟩
    simp [eval,adjacent_eq hi]

theorem generates (g : Perm (Fin n)) : ∃ w, Allowed n 0 w ∧ eval (adjacent n) w = g := by
  change g ∈ generated n
  refine g.swap_induction_on (generated n).one_mem ?_
  intro p x y _ hp
  apply (generated n).mul_mem _ hp
  rcases le_total x.val y.val with h|h
  · exact generated_swap_forward x y.val y.isLt h
  · rw [swap_comm]
    exact generated_swap_forward y x.val x.isLt h

theorem adjacent_induction (P : Perm (Fin n) → Prop) (h1 : P 1)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → ∀ g, P g → P (swap i j * g))
    (g : Perm (Fin n)) : P g := by
  obtain ⟨w,hw,rfl⟩ := generates g
  induction w with
  | nil => exact h1
  | cons j w ih =>
    obtain ⟨⟨_,hjn⟩, hw⟩ := allowed_cons.mp hw
    rw [eval_cons,adjacent_eq hjn]
    exact hs _ _ rfl _ (ih hw)

/-- The type A presentation, for matrices or any other monoid. -/
theorem lift_exists (r : Relations n s) :
    ∃ f : Perm (Fin n) →* M, ∀ i j : Fin n, i.val + 1 = j.val → f (swap i j) = s i.val := by
  choose w hw he using (generates (n := n))
  let f : Perm (Fin n) →* M := {
    toFun g := eval s (w g)
    map_one' := word_unique r (w 1) [] (hw _) (by simp [Allowed]) (he _)
    map_mul' := by
      intro g h
      have ha : Allowed n 0 (w g ++ w h) := fun i hi =>
        (List.mem_append.mp hi).elim (hw g i) (hw h i)
      have hm : ∀ {N : Type} [Monoid N] (p : ℕ → N),
          eval p (w g ++ w h) = eval p (w g) * eval p (w h) := by
        intros; simp [eval]
      rw [← hm s]
      exact word_unique r _ _ (hw _) ha (by rw [he,hm,he,he]) }
  refine ⟨f,?_⟩
  rintro ⟨i,hi⟩ ⟨j,hj⟩ h
  change i + 1 = j at h
  subst j
  change eval s (w _) = s i
  have e : eval s [i] = s i := by simp [eval]
  rw [← e]
  exact word_unique r _ _ (hw _) (by simp [Allowed,hj]) (by rw [he]; simp [eval,adjacent_eq hj])

end FourierSchur.Orthogonality.TypeA

end

-- Orthogonality
section

/-! Finite group Fourier analysis with both matrix indices retained.
B.9 and B.2 are proved using irreducibility in the sense of invariant subspaces.
The formula for the adjoint transform uses completeness only for the left inverse.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Orthogonality

open Matrix Representation
open scoped MonoidAlgebra

section Schur

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

/-- B.9, the two-representation case. -/
theorem inter_zero [ρ.IsIrreducible] [σ.IsIrreducible] (hne : ¬ Nonempty (ρ.Equiv σ))
    (f : ρ.IntertwiningMap σ) : f = 0 := by
  exact (IsIrreducible.bijective_or_eq_zero f).resolve_left (fun h => hne ⟨f.ofBijective h⟩)

/-- B.9, the endomorphism case. -/
theorem inter_scalar [ρ.IsIrreducible] [FiniteDimensional ℂ V] (f : ρ.IntertwiningMap ρ) :
    ∃ c : ℂ, f.toLinearMap = c • LinearMap.id := by
  obtain ⟨c,rfl⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 f
  exact ⟨c, rfl⟩

end Schur

section MatrixCoefficients

variable {G I J : Type*} [Group G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : G →* Matrix I I ℂ) (σ : G →* Matrix J J ℂ)

def rep : Representation ℂ G (I → ℂ) where
  toFun g := (ρ g).toLin'
  map_one' := by rw [map_one, toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, toLin'_mul]; rfl

def Unitary : Prop := ∀ g, ρ (g⁻¹) = (ρ g)ᴴ

variable [Fintype G]

def twirl (B : Matrix I J ℂ) : Matrix I J ℂ :=
  ∑ g, ρ g * B * σ (g⁻¹)

theorem twirl_comm (B : Matrix I J ℂ) (h : G) :
    twirl ρ σ B * σ h = ρ h * twirl ρ σ B := by
  unfold twirl
  rw [Matrix.sum_mul, Matrix.mul_sum]
  symm
  refine Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective _) _ _ (fun g => ?_)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, Matrix.mul_assoc (ρ (h * g) * B),
    ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

def twirlInter (B : Matrix I J ℂ) : (rep σ).IntertwiningMap (rep ρ) where
  toLinearMap := (twirl ρ σ B).toLin'
  isIntertwining' h := by
    change (twirl ρ σ B).toLin'.comp (σ h).toLin' = (ρ h).toLin'.comp (twirl ρ σ B).toLin'
    rw [← toLin'_mul, ← toLin'_mul, twirl_comm]

theorem twirl_entry (hu : Unitary σ) (i j : I) (u v : J) :
    twirl ρ σ (single j v 1) i u = ∑ g, ρ g i j * star (σ g u v) := by
  rw [twirl, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Matrix.mul_apply, Finset.sum_eq_single v]
  · simp [hu g, Matrix.mul_single_apply_same]
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne 1 j v i b hb, zero_mul]
  · simp

/-- B.2 for inequivalent summands. -/
theorem coefficients_ne [(rep ρ).IsIrreducible] [(rep σ).IsIrreducible]
    (hne : ¬ Nonempty ((rep σ).Equiv (rep ρ))) (hu : Unitary σ)
    (i j : I) (u v : J) : (∑ g, ρ g i j * star (σ g u v)) = 0 := by
  have h : twirl ρ σ (single j v 1) = 0 := by
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact congrArg IntertwiningMap.toLinearMap (inter_zero hne (twirlInter ρ σ (single j v 1)))
  rw [← twirl_entry ρ σ hu, h, Matrix.zero_apply]

theorem twirl_trace (B : Matrix I I ℂ) : (twirl ρ ρ B).trace = (Fintype.card G : ℂ) * B.trace := by
  rw [twirl, Matrix.trace_sum]
  have h : ∀ g : G, (ρ g * B * ρ g⁻¹).trace = B.trace := by
    intro g
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one,
      Matrix.one_mul]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem twirl_scalar [(rep ρ).IsIrreducible] [Nonempty I] (B : Matrix I I ℂ) :
    twirl ρ ρ B = ((Fintype.card G : ℂ) * B.trace / Fintype.card I) • (1 : Matrix I I ℂ) := by
  obtain ⟨c,hc⟩ := inter_scalar (twirlInter ρ ρ B)
  have h : twirl ρ ρ B = c • (1 : Matrix I I ℂ) := by
    apply Matrix.toLin'.injective
    rw [map_smul, toLin'_one]
    exact hc
  have htr := twirl_trace ρ B
  rw [h, trace_smul, trace_one, smul_eq_mul] at htr
  rw [h, ← htr, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- B.2 for one summand, prior to multiplication by the Fourier weights. -/
theorem coefficients_eq [(rep ρ).IsIrreducible] (hu : Unitary ρ) (i j u v : I) :
    (∑ g, ρ g i j * star (ρ g u v)) =
      if i = u ∧ j = v then (Fintype.card G : ℂ) / Fintype.card I else 0 := by
  let : Nonempty I := ⟨i⟩
  rw [← twirl_entry ρ ρ hu, twirl_scalar, Matrix.smul_apply, Matrix.one_apply]
  by_cases hj : j = v
  · subst v; simp
  · simp [hj]

end MatrixCoefficients

section Family

variable {G A : Type} [Group G] [Fintype G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℂ)

/-- A matrix entry is indexed by the representation and two basis labels. -/
abbrev Label (I : A → Type) := Σ a, I a × I a

def OrthogonalFamily : Prop :=
  (∀ a, (rep (ρ a)).IsIrreducible) ∧ (∀ a, Unitary (ρ a)) ∧
    ∀ a b, a ≠ b → ¬ Nonempty ((rep (ρ a)).Equiv (rep (ρ b)))

/-- The coefficient normalization for *counting* measure. -/
def weight (d n : ℕ) : ℂ := (Real.sqrt (d / (n : ℝ)) : ℂ)

theorem weight_sq (d n : ℕ) : weight d n * star (weight d n) = (d : ℂ) / n := by
  rw [weight, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast]

theorem weight_ne_zero {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) : weight d n ≠ 0 := by
  intro h
  have hz : (d : ℂ) / n ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hn)
  apply hz
  rw [← weight_sq, h, zero_mul]

/-- Equation (2.3) for an arbitrary finite group. -/
def qft : Matrix (Label I) G ℂ := Matrix.of fun a g =>
  weight (Fintype.card (I a.1)) (Fintype.card G) * ρ a.1 g a.2.1 a.2.2

theorem row_pair (a b : A) (i j : I a) (u v : I b) :
    (qft ρ * (qft ρ)ᴴ) ⟨a,i,j⟩ ⟨b,u,v⟩ =
    weight (Fintype.card (I a)) (Fintype.card G) *
      star (weight (Fintype.card (I b)) (Fintype.card G)) *
      ∑ g, ρ a g i j * star (ρ b g u v) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp only [Matrix.conjTranspose_apply, qft, Matrix.of_apply, star_mul]
  ac_rfl

/-- B.2, weighted orthogonality. Completeness is unnecessary for this direction. -/
theorem qft_rows [DecidableEq A] (h : OrthogonalFamily ρ) :
    qft ρ * (qft ρ)ᴴ = 1 := by
  ext ⟨a,i,j⟩ ⟨b,u,v⟩
  rw [row_pair, Matrix.one_apply]
  let := h.1 a
  by_cases hab : a = b
  · subst b
    rw [weight_sq, coefficients_eq _ (h.2.1 a)]
    have he : (Sigma.mk a (i,j) : Label I) = ⟨a,u,v⟩ ↔ i = u ∧ j = v := by simp
    simp only [he]
    split
    · let : Nonempty (I a) := ⟨i⟩
      rw [div_mul_div_comm, mul_comm, div_self]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · rw [mul_zero]
  · let := h.1 b
    rw [coefficients_ne _ _ (h.2.2 b a (Ne.symm hab)) (h.2.1 b), mul_zero, if_neg]
    exact fun he => hab (congrArg Sigma.fst he)

end Family

section Completeness

variable {G A : Type} [Group G] [Fintype G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℂ)

/-- It suffices to test completeness on simple submodules of the regular module.
No dimension sum or Fourier inversion is assumed. -/
def Exhaustive : Prop :=
  ∀ S : Submodule ℂ[G] ℂ[G], IsSimpleModule ℂ[G] S →
    ∃ a, Nonempty ((Representation.ofModule (k := ℂ) (G := G) S).Equiv (rep (ρ a)))

set_option backward.isDefEq.respectTransparency false in
/-- Completeness in the ordinary representation-theoretic sense suffices. -/
theorem exhaustive_of_all (h : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V), σ.IsIrreducible → ∃ a, Nonempty (σ.Equiv (rep (ρ a)))) :
    Exhaustive ρ := by
  intro S hS
  exact @h _ _ (RestrictScalars.module ℂ ℂ[G] S) (Representation.ofModule (k := ℂ) (G := G) S)
    ((Representation.isSimpleModule_iff_irreducible_ofModule _).mp hS)

def elem (x : G → ℂ) : ℂ[G] := ∑ g, MonoidAlgebra.single g (x g)

omit [Group G] in
theorem elem_coeff (x : G → ℂ) (g : G) : (elem x).coeff g = x g := by
  classical
  simp [elem, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem elem_action_zero (x : G → ℂ) (hx : qft ρ *ᵥ x = 0) (a : A) :
    (rep (ρ a)).asAlgebraHom (elem x) = 0 := by
  have hz : (∑ g, x g • ρ a g) = 0 := by
    ext i j
    let : Nonempty (I a) := ⟨i⟩
    have h := congrFun hx (Sigma.mk a (i,j))
    simp only [qft, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_assoc,
      ← Finset.mul_sum] at h
    have hw := weight_ne_zero (d := Fintype.card (I a)) (n := Fintype.card G)
      Fintype.card_ne_zero Fintype.card_ne_zero
    simpa only [Matrix.sum_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
      mul_comm] using (mul_eq_zero.mp h).resolve_left hw
  have h := congrArg Matrix.toLin' hz
  rw [map_sum, map_zero] at h
  simpa only [elem, map_sum, Representation.asAlgebraHom_single, map_smul, rep,
    MonoidHom.coe_mk, OneHom.coe_mk] using h

/-- The Fourier kernel annihilates every simple left ideal. -/
theorem elem_annihilates (hc : Exhaustive ρ) (x : G → ℂ) (hx : qft ρ *ᵥ x = 0)
    (S : Submodule ℂ[G] ℂ[G]) (hs : IsSimpleModule ℂ[G] S) :
    elem x ∈ S.annihilator := by
  obtain ⟨a,⟨e⟩⟩ := hc S hs
  let σ := Representation.ofModule (k := ℂ) (G := G) S
  have h (v : RestrictScalars ℂ ℂ[G] S) :
      σ.asAlgebraHom (elem x) v = 0 := by
    apply e.injective
    rw [map_zero]
    have he : e (σ.asAlgebraHom (elem x) v) = (rep (ρ a)).asAlgebraHom (elem x) (e v) := by
      simp only [elem, map_sum, Representation.asAlgebraHom_single, LinearMap.sum_apply,
        LinearMap.smul_apply, map_smul]
      refine Finset.sum_congr rfl fun g _ => ?_
      exact congrArg (x g • ·) (IntertwiningMap.isIntertwining σ (rep (ρ a)) e.toIntertwiningMap g v)
    change e (σ.asAlgebraHom (elem x) v) = 0
    rw [he, elem_action_zero ρ x hx, LinearMap.zero_apply]
  apply Module.mem_annihilator.mpr
  intro v
  let t := RestrictScalars.addEquiv ℂ ℂ[G] S
  have hv := h (t.symm v)
  rw [Representation.ofModule_asAlgebraHom_apply_apply] at hv
  change t.symm (elem x • t (t.symm v)) = 0 at hv
  simpa using congrArg t hv

theorem qft_kernel (hc : Exhaustive ρ) (x : G → ℂ) (hx : qft ρ *ᵥ x = 0) : x = 0 := by
  have h : elem x ∈ Module.annihilator ℂ[G] ℂ[G] := by
    rw [← Submodule.annihilator_top, ← IsSemisimpleModule.sSup_simples_eq_top, sSup_eq_iSup',
      Submodule.annihilator_iSup]
    exact (Submodule.mem_iInf _).mpr fun S => elem_annihilates ρ hc x hx S.1 S.2
  have h0 := Module.mem_annihilator.mp h (1 : ℂ[G])
  rw [smul_eq_mul, mul_one] at h0
  funext g
  rw [← elem_coeff x g, h0]; rfl

theorem qft_injective (hc : Exhaustive ρ) : Function.Injective (qft ρ).mulVec := by
  intro x y he
  apply sub_eq_zero.mp
  apply qft_kernel ρ hc
  rw [Matrix.mulVec_sub, he, sub_self]

/-- B.2, completeness gives the adjoint as the inverse. -/
theorem qft_columns [Fintype A] [DecidableEq G] (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) :
    (qft ρ)ᴴ * qft ρ = 1 := by
  classical
  apply Matrix.mul_right_injective_iff_mulVec_injective.mpr (qft_injective ρ hc)
  dsimp only
  rw [← Matrix.mul_assoc, qft_rows ρ h, Matrix.one_mul, Matrix.mul_one]

theorem qft_inversion [Fintype A] (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) (x : G → ℂ) :
    (qft ρ)ᴴ *ᵥ (qft ρ *ᵥ x) = x := by
  classical
  rw [Matrix.mulVec_mulVec, qft_columns ρ h hc, Matrix.one_mulVec]

theorem inverse_qft_inversion [Fintype A] (h : OrthogonalFamily ρ) (y : Label I → ℂ) :
    qft ρ *ᵥ ((qft ρ)ᴴ *ᵥ y) = y := by
  classical
  rw [Matrix.mulVec_mulVec, qft_rows ρ h, Matrix.one_mulVec]

end Completeness

section RealCoefficients

variable {G A : Type} [Group G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℝ)

def complexify (a : A) : G →* Matrix (I a) (I a) ℂ :=
  Complex.ofRealHom.mapMatrix.toMonoidHom.comp (ρ a)

theorem complexify_unitary (ho : ∀ a g, ρ a g⁻¹ = (ρ a g)ᵀ) (a : A) :
    Unitary (complexify ρ a) := by
  intro g
  ext i j
  change (↑(ρ a g⁻¹ i j) : ℂ) = star (↑(ρ a g j i) : ℂ)
  rw [ho, Matrix.transpose_apply, Complex.star_def, Complex.conj_ofReal]

theorem complexify_orthogonal (ho : ∀ a g, ρ a g⁻¹ = (ρ a g)ᵀ)
    (hi : ∀ a, (rep (complexify ρ a)).IsIrreducible)
    (hne : ∀ a b, a ≠ b → ¬ Nonempty ((rep (complexify ρ a)).Equiv (rep (complexify ρ b)))) :
    OrthogonalFamily (complexify ρ) := by
  exact ⟨hi, complexify_unitary ρ ho, hne⟩

variable [Fintype G]

def realQft : Matrix (Label I) G ℝ := Matrix.of fun a g =>
  Real.sqrt ((Fintype.card (I a.1) : ℝ) / Fintype.card G) * ρ a.1 g a.2.1 a.2.2

theorem realQft_map : (realQft ρ).map Complex.ofRealHom = qft (complexify ρ) := by
  ext ⟨a,i,j⟩ g
  exact Complex.ofReal_mul _ _

theorem realQft_map_transpose :
    (realQft ρ)ᵀ.map Complex.ofRealHom = (qft (complexify ρ))ᴴ := by
  rw [← realQft_map]
  ext i j
  exact (Complex.conj_ofReal _).symm

theorem realQft_rows [DecidableEq A] (h : OrthogonalFamily (complexify ρ)) :
    realQft ρ * (realQft ρ)ᵀ = 1 := by
  apply Matrix.map_injective (f := Complex.ofRealHom) Complex.ofReal_injective
  dsimp only
  rw [Matrix.map_mul, realQft_map, realQft_map_transpose, qft_rows _ h]
  exact (Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)).symm

theorem realQft_columns [Fintype A] [DecidableEq G] (h : OrthogonalFamily (complexify ρ))
    (hc : Exhaustive (complexify ρ)) : (realQft ρ)ᵀ * realQft ρ = 1 := by
  apply Matrix.map_injective (f := Complex.ofRealHom) Complex.ofReal_injective
  dsimp only
  rw [Matrix.map_mul, realQft_map_transpose, realQft_map, qft_columns _ h hc]
  exact (Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)).symm

end RealCoefficients

section Normalized

variable {G A : Type} [Group G] [Fintype G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℂ)

/-- B.2 in its displayed normalization. Equality of labels is the product
of the three Kronecker deltas, including the representation label. -/
theorem schur_orthogonality [DecidableEq A] (h : OrthogonalFamily ρ)
    (a b : A) (i j : I a) (u v : I b) :
    (Fintype.card G : ℂ)⁻¹ * (∑ g, ρ a g i j * star (ρ b g u v)) =
      (if (Sigma.mk a (i,j) : Label I) = ⟨b,u,v⟩ then 1 else 0) / Fintype.card (I a) := by
  let := h.1 a
  by_cases hab : a = b
  · subst b
    rw [coefficients_eq _ (h.2.1 a)]
    have he : (Sigma.mk a (i,j) : Label I) = ⟨a,u,v⟩ ↔ i = u ∧ j = v := by simp
    simp only [he]
    split
    · rw [← mul_div_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    · rw [mul_zero, zero_div]
  · let := h.1 b
    rw [coefficients_ne _ _ (h.2.2 b a (Ne.symm hab)) (h.2.1 b), mul_zero, if_neg, zero_div]
    exact fun he => hab (congrArg Sigma.fst he)

end Normalized

section CoherentLength

/-- A direct sum of square unitaries on different pairs of label types is
unitary. In (2.3), take lengths in `Fin (m+1)`, inputs to be permutations
and outputs to be tableau pairs, with one-dimensional length-zero spaces. -/
theorem coherent_unitary {K : Type} [Fintype K] [DecidableEq K]
    {X Y : K → Type} [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
    [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)]
    (F : (k : K) → Matrix (Y k) (X k) ℂ)
    (hc : ∀ k, (F k)ᴴ * F k = 1) (hr : ∀ k, F k * (F k)ᴴ = 1) :
    (blockDiagonal' F)ᴴ * blockDiagonal' F = 1 ∧
    blockDiagonal' F * (blockDiagonal' F)ᴴ = 1 := by
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  constructor
  · exact (congrArg blockDiagonal' (funext hc)).trans blockDiagonal'_one
  · exact (congrArg blockDiagonal' (funext hr)).trans blockDiagonal'_one

end CoherentLength

section Hilbert

open WithLp

variable {G A : Type} [Group G] [Fintype G] {I : A → Type}
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    (ρ : (a : A) → G →* Matrix (I a) (I a) ℂ)

theorem orthonormal_coefficients (h : OrthogonalFamily ρ) :
    Orthonormal ℂ ((fun l : Label I => toLp 2 (qft ρ l)) : Label I → EuclideanSpace ℂ G) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_matrix_row_row, qft_rows ρ h, Matrix.one_apply]
  simp [eq_comm]

variable [Fintype A]

theorem label_card (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) :
    Fintype.card (Label I) = Fintype.card G := by
  classical
  have hc' := Matrix.trace_mul_comm (qft ρ) (qft ρ)ᴴ
  rw [qft_rows ρ h, qft_columns ρ h hc, Matrix.trace_one, Matrix.trace_one] at hc'
  exact Nat.cast_injective (R := ℂ) hc'

theorem dimension_sum (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) :
    (∑ a, Fintype.card (I a) ^ 2) = Fintype.card G := by
  simpa [Label, sq] using label_card ρ h hc

theorem coefficient_basis (h : OrthogonalFamily ρ) (hc : Exhaustive ρ) :
    ∃ b : OrthonormalBasis (Label I) ℂ (EuclideanSpace ℂ G),
      ∀ l g, b l g = qft ρ l g := by
  have ho := orthonormal_coefficients ρ h
  have hsp := ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [finrank_euclideanSpace, label_card ρ h hc])
  refine ⟨OrthonormalBasis.mk ho hsp.ge, ?_⟩
  intro l g
  rw [OrthonormalBasis.coe_mk]

end Hilbert

section Isometry

open WithLp

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (F : Matrix Y X ℂ)

theorem inner_mulVec (hc : Fᴴ * F = 1) (x y : X → ℂ) :
    inner ℂ (toLp 2 (F *ᵥ x)) (toLp 2 (F *ᵥ y)) = inner ℂ (toLp 2 x) (toLp 2 y) := by
  rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp, Matrix.star_mulVec,
    dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hc, Matrix.one_mulVec,
    dotProduct_comm]

theorem norm_mulVec (hc : Fᴴ * F = 1) (x : X → ℂ) :
    ‖toLp 2 (F *ᵥ x)‖ = ‖toLp 2 x‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_mulVec F hc]

def asIsometry [DecidableEq Y] (hc : Fᴴ * F = 1) (hr : F * Fᴴ = 1) :
    EuclideanSpace ℂ X ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y where
  toLinearMap := F.toEuclideanLin
  invFun y := toLp 2 (Fᴴ *ᵥ ofLp y)
  left_inv x := by
    change toLp 2 (Fᴴ *ᵥ (F *ᵥ ofLp x)) = x
    rw [Matrix.mulVec_mulVec, hc, Matrix.one_mulVec]
  right_inv y := by
    change toLp 2 (F *ᵥ (Fᴴ *ᵥ ofLp y)) = y
    rw [Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]
  norm_map' x := norm_mulVec F hc (ofLp x)

end Isometry

end FourierSchur.Orthogonality

end
end

-- Laurent Character
section

/-!
# Dominant integral Weyl characters, including coincident coordinates

Twisting by a determinant character makes the weight nonnegative.
The resulting Schur expression agrees with the Weyl quotient on
distinct letters. A single perturbation argument extends all character
identities to arbitrary points of the complex torus.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Topology
open Filter FourierSchur.Branching
namespace FourierSchur.LaurentCharacter

variable {d : ℕ}

/-- An integral shift available also for the empty tuple. -/
def shift (l : Fin d → ℤ) : ℤ := ↑(∑ i, (l i).natAbs)

def partition (l : Fin d → ℤ) (i : Fin d) : ℕ := (shift l + l i).toNat

theorem partition_cast (l : Fin d → ℤ) (i : Fin d) :
    (partition l i : ℤ) = shift l + l i := by
  unfold partition shift
  have h := Finset.single_le_sum (f := fun j => (l j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem partition_dominant (l : Fin d → ℤ) (hl : Antitone l) :
    Antitone (partition l) := by
  intro i j h
  unfold partition
  exact Int.toNat_le_toNat (add_le_add_right (hl h) _)

def value (l : Fin d → ℤ) (x : Fin d → ℂ) : ℂ :=
  (∏ i, x i) ^ (-shift l) * schur (partition l) x

theorem value_regular (l : Fin d → ℤ) (hl : Antitone l)
    (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) (hi : Function.Injective x) :
    value l x = weyl l x := by
  have he : (fun i => ((partition l i : ℕ) : ℤ)) = fun i => shift l + l i :=
    funext (partition_cast l)
  rw [value, schur_eq_weyl _ (partition_dominant l hl) x (alternant_zero_ne_zero x hi), he,
    weyl_det_twist _ _ hx, ← mul_assoc, ← zpow_add₀
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)), neg_add_cancel, zpow_zero, one_mul]

theorem schur_continuous (l : Fin d → ℕ) : Continuous (schur (R := ℂ) l) := by
  induction d with
  | zero =>
    rw [show schur (R := ℂ) l = fun _ => 1 by funext; rw [schur]]
    exact continuous_const
  | succ n ih =>
    change Continuous (fun x : Fin (n+1) → ℂ =>
      ∑ m ∈ below l, stripWeight l m (x (Fin.last n)) * schur m (fun j => x j.castSucc))
    apply continuous_finsetSum
    intro m _
    apply Continuous.mul
    · unfold stripWeight
      fun_prop
    · exact (ih m).comp (continuous_pi fun i => continuous_apply i.castSucc)

theorem value_continuous (l : Fin d → ℤ) (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    ContinuousAt (value l) x := by
  have hc : Continuous (fun y : Fin d → ℂ => ∏ i, y i) :=
    continuous_finsetProd _ fun i _ => continuous_apply i
  exact (hc.continuousAt.zpow₀ (-shift l)
    (Or.inl (Finset.prod_ne_zero_iff.mpr fun i _ => hx i))).mul
      (schur_continuous (partition l)).continuousAt

theorem exterior_continuous (z : ℤ) (r : ℕ) (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    ContinuousAt (fun y => exterior y z r) x := by
  unfold ContinuousAt exterior
  apply tendsto_finsetSum
  intro s _
  apply tendsto_finsetProd
  intro i _
  exact (continuous_apply i).continuousAt.zpow₀ _ (Or.inl (hx i))

def perturb (x : Fin d → ℂ) (t : ℂ) (i : Fin d) : ℂ := x i + i.val * t

theorem perturb_limit (x : Fin d → ℂ) :
    Tendsto (perturb x) (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
  have h : Continuous (perturb x) := by unfold perturb; fun_prop
  have he : perturb x 0 = x := by funext i; simp [perturb]
  have ht := (h.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  rwa [he] at ht

theorem perturb_regular (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), (∀ i, perturb x t i ≠ 0) ∧ Function.Injective (perturb x t) := by
  have ht (i : Fin d) : Tendsto (fun t => perturb x t i) (𝓝[≠] (0 : ℂ)) (𝓝 (x i)) :=
    tendsto_pi_nhds.mp (perturb_limit x) i
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i, perturb x t i ≠ 0 :=
    eventually_all.mpr fun i => (ht i).eventually_ne (hx i)
  have hi : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j, perturb x t i = perturb x t j → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : x i = x j
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      intro hh
      have ht0 : t ≠ 0 := ht'
      unfold perturb at hh
      rw [he, add_right_inj] at hh
      exact Fin.ext (by exact_mod_cast mul_right_cancel₀ ht0 hh)
    · filter_upwards [((ht i).sub (ht j)).eventually_ne (sub_ne_zero.mpr he)] with t h
      exact fun eq => (h (sub_eq_zero.mpr eq)).elim
  exact (hn.and hi).mono fun _ h => ⟨h.1,fun {i j} => h.2 i j⟩

theorem extend_regular {f g : (Fin d → ℂ) → ℂ} {x : Fin d → ℂ} (hx : ∀ i, x i ≠ 0)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ y, (∀ i, y i ≠ 0) → Function.Injective y → f y = g y) : f x = g x := by
  apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp (perturb_limit x))
    (hg.tendsto.comp (perturb_limit x))
  exact (perturb_regular x hx).mono fun t ht => h _ ht.1 ht.2

def allowed (l : Fin d → ℤ) (z : ℤ) (r : ℕ) :=
  (subsets d r).filter (fun s => Antitone (l + bump s z))

theorem shifted_dominant (l : Fin d → ℤ) (hl : Antitone l) (c : ℤ) :
    Antitone (fun i => c + l i) :=
  fun _ _ h => add_le_add_right (hl h) _

theorem determinant_twist (l : Fin d → ℤ) (hl : Antitone l) (c : ℤ)
    (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    value (fun i => c + l i) x = (∏ i, x i) ^ c * value l x := by
  have hc : Continuous (fun y : Fin d → ℂ => ∏ i, y i) :=
    continuous_finsetProd _ fun i _ => continuous_apply i
  refine extend_regular hx (value_continuous _ _ hx)
    ((hc.continuousAt.zpow₀ c (Or.inl (Finset.prod_ne_zero_iff.mpr fun i _ => hx i))).mul
      (value_continuous l x hx)) ?_
  intro y hy hi
  rw [Pi.mul_apply, value_regular _ (shifted_dominant l hl c) y hy hi, value_regular l hl y hy hi]
  exact weyl_det_twist l y hy c

theorem dual (l : Fin d → ℤ) (hl : Antitone l) (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    value (dualWeight l) x = value l (fun i => (x i)⁻¹) := by
  have hc : ContinuousAt (fun y : Fin d → ℂ => fun i => (y i)⁻¹) x :=
    continuousAt_pi.mpr fun i => (continuous_apply i).continuousAt.inv₀ (hx i)
  refine extend_regular hx (value_continuous _ _ hx)
    ((value_continuous l _ (fun i => inv_ne_zero (hx i))).comp hc) ?_
  intro y hy hi
  change value _ _ = value l (fun i => (y i)⁻¹)
  rw [value_regular _ (dualWeight_dominant l hl) y hy hi, value_regular l hl _
    (fun i => inv_ne_zero (hy i)) (fun _ _ h => hi (inv_injective h))]
  exact weyl_dual l y hy

theorem pieri (l : Fin d → ℤ) (hl : Antitone l) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (r : ℕ) (x : Fin d → ℂ) (hx : ∀ i, x i ≠ 0) :
    value l x * exterior x z r = ∑ s ∈ allowed l z r, value (l + bump s z) x := by
  have hc : ContinuousAt (fun y => ∑ s ∈ allowed l z r, value (l + bump s z) y) x := by
    unfold ContinuousAt
    exact tendsto_finsetSum _ fun _ _ => value_continuous _ _ hx
  refine extend_regular hx ((value_continuous _ _ hx).mul (exterior_continuous z r x hx)) hc ?_
  intro y hy hi
  rw [Pi.mul_apply, value_regular _ hl y hy hi, exterior_pieri l hl y hy z hz r]
  exact Finset.sum_congr rfl fun s hs => (value_regular _ (Finset.mem_filter.mp hs).2 y hy hi).symm

end FourierSchur.LaurentCharacter

end
end

-- Connectivity
section

/-! # Connectivity inside each equal-letter fiber

Order a filling by its entry positions. A descent relative to a second filling
must involve incomparable cells. If the two markings agree, the exchanged
entries are in the same letter block. Swapping removes the corresponding
inversion, while preserving all other pairwise orders. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Connectivity
open FourierSchur.Tableaux
open scoped Classical

variable {k d : ℕ} {s : Shape k}

/-- Any permutation of a finite chain other than the identity has an adjacent
descent. The formulation includes length zero. -/
theorem descent {σ : Equiv.Perm (Fin k)} (h : ¬ Monotone σ) :
    ∃ i j : Fin k, i.val + 1 = j.val ∧ σ j < σ i := by
  cases k with
  | zero => exact False.elim (h fun {i} => Fin.elim0 i)
  | succ n =>
    by_contra! h'
    apply h
    exact Fin.monotone_iff_le_succ.mpr fun i => h' i.castSucc i.succ rfl

/-- Inversions between the two total orders on the same diagram. -/
def inversions (U T : SYT s) : Finset (Cell s × Cell s) :=
  Finset.univ.filter fun p => U.val p.1 < U.val p.2 ∧ T.val p.2 < T.val p.1

theorem mem_inversions {U T : SYT s} {x y : Cell s} :
    (x,y) ∈ inversions U T ↔ U.val x < U.val y ∧ T.val y < T.val x := by
  simp [inversions]

theorem inversion_drop (U V T : SYT s) (i j : Fin k)
    (hij : i.val + 1 = j.val) (hv : V.val = U.val.trans (Equiv.swap i j))
    (hd : T.val (U.val.symm j) < T.val (U.val.symm i)) :
    inversions V T ⊂ inversions U T := by
  have hlt : i < j := by omega
  constructor
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hvxy,ht⟩ := mem_inversions.mp hxy
    refine mem_inversions.mpr ⟨?_, ht⟩
    rw [swap_back V U i j hv, Equiv.trans_apply, Equiv.trans_apply]
    apply adjacent_order hij hvxy
    rintro ⟨hx,hy⟩
    have hx' : U.val x = j := by
      rw [swap_back V U i j hv, Equiv.trans_apply, hx, Equiv.swap_apply_left]
    have hy' : U.val y = i := by
      rw [swap_back V U i j hv, Equiv.trans_apply, hy, Equiv.swap_apply_right]
    rw [← hx', ← hy', Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hd
    exact ht.not_ge hd.le
  · intro hsub
    have he : (U.val.symm i,U.val.symm j) ∈ inversions U T := by
      exact mem_inversions.mpr ⟨by simpa using hlt, hd⟩
    have bad := (mem_inversions.mp (hsub he)).1
    rw [hv, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at bad
    exact hlt.not_ge bad.le

/-- A legal exchange strictly reducing the discrepancy with the target, without
changing the letters assigned to cells. -/
theorem improve (μ : Word k d) (hμ : Monotone μ) (U T : SYT s) (hne : U ≠ T)
    (h : μ ∘ U.val = μ ∘ T.val) :
    ∃ (V : SYT s) (i j : Fin k), i.val + 1 = j.val ∧ μ i = μ j ∧
      V.val = U.val.trans (Equiv.swap i j) ∧ μ ∘ V.val = μ ∘ T.val ∧
      (inversions V T).card < (inversions U T).card := by
  let σ := U.val.symm.trans T.val
  have nonmono : ¬ Monotone σ := by
    intro hmono
    have hf := Tuple.unique_monotone (f := id) (σ := Equiv.refl (Fin k)) (τ := σ)
      (by exact monotone_id) hmono
    apply hne
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simpa [σ] using congrFun hf (U.val x)
  obtain ⟨i,j,hij,hd⟩ := descent nonmono
  change T.val (U.val.symm j) < T.val (U.val.symm i) at hd
  have hs : CanSwap U i j := by
    apply (canSwap_iff U hij).mpr
    intro hle
    exact hd.not_ge (T.property.monotone hle)
  have he (a : Fin k) : μ a = μ (T.val (U.val.symm a)) := by
    simpa using congrFun h (U.val.symm a)
  have hletter : μ i = μ j := by
    apply le_antisymm (hμ (by omega))
    rw [he i, he j]
    exact hμ hd.le
  let V : SYT s := ⟨_,hs⟩
  have hv : V.val = U.val.trans (Equiv.swap i j) := rfl
  refine ⟨V,i,j,hij,hletter,hv,?_, Finset.card_lt_card (inversion_drop U V T i j hij hv hd)⟩
  rw [← h]
  funext x
  simp only [Function.comp_apply, hv, Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs <;> grind

/-- Connectedness of all standard refinements of a fixed marking, without
assuming column strictness of that marking. -/
theorem same_marking (μ : Word k d) (hμ : Monotone μ) (P : SYT s → Prop)
    (step : ∀ (X Y : SYT s) (i j : Fin k), i.val + 1 = j.val → μ i = μ j →
      Y.val = X.val.trans (Equiv.swap i j) → (P X ↔ P Y))
    (U T : SYT s) (h : μ ∘ U.val = μ ∘ T.val) : P U ↔ P T := by
  suffices ∀ n : ℕ, ∀ V : SYT s, (inversions V T).card = n →
      μ ∘ V.val = μ ∘ T.val → (P V ↔ P T) from this _ U rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hn hv
    by_cases eq : V = T
    · rw [eq]
    obtain ⟨W,i,j,hij,he,hw,hmark,hlt⟩ := improve μ hμ V T eq hv
    exact (step V W i j hij he hw).trans (ih _ (hlt.trans_eq hn) W rfl hmark)

end FourierSchur.Connectivity

end
end
