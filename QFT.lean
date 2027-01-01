import FourierSchur.MainResults.Theorem

/-!
# Quantum Fourier Transform over Symmetric Groups via Matrix Multiplication

The generator uses an integer reciprocal accuracy parameter. For a real
tolerance ε in (0, 1), request accuracy ε/10 in the instance theorem.
The same circuit and its adjoint then meet the paper's tolerance, and
log(20n/ε) ≤ 3 log(2n/ε) absorbs the change into the common constant.
-/
set_option autoImplicit false
open FourierSchur FourierSchur.GateBounds FourierSchur.Recursion

namespace FourierSchur.Paper

/-- Theorem 1.1, including uniform generation and all four gate bounds. -/
theorem theorem_1_1 :
    Main.Theorem_1_1 ∧
      ∀ τ : ℝ, Rank.omega < τ →
        ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
          2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε < 1 →
          Bounds Main.data n d w (τ - 2) ε (C * Real.log (2 * n / ε) ^ c) := by
  refine ⟨Main.theorem_1_1, ?_⟩
  intro τ hτ
  obtain ⟨C, c, hC, hc, bound⟩ := Main.paper_instances hτ
  refine ⟨C * 3 ^ c, c, by positivity, hc, ?_⟩
  intro n d w ε hn hd hw he he'
  have small := bound n d w (ε / 10) hn hd hw (by positivity) (by linarith)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 4 ≤ 2 * (n : ℝ) / ε := (le_div_iff₀ he).mpr (by linarith)
  have hl : 0 ≤ Real.log (2 * n / ε) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 * n / (ε / 10)) ≤ 3 * Real.log (2 * n / ε) := by
    have hsq : 10 ≤ (2 * (n : ℝ) / ε) ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2 * (n : ℝ) / ε by linarith)
    rw [← pow_succ] at h
    have hh := Real.log_le_log (by positivity) h
    rw [Real.log_pow, show (((2 + 1 : ℕ) : ℝ)) = 3 by norm_num] at hh
    rwa [show 2 * (n : ℝ) / (ε / 10) = 10 * (2 * n / ε) by ring]
  have hfactor : C * Real.log (2 * n / (ε / 10)) ^ c ≤
      C * 3 ^ c * Real.log (2 * n / ε) ^ c := by
    have hp : 0 ≤ Real.log (2 * n / (ε / 10)) :=
      Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have h := Real.rpow_le_rpow hp hlog hc.le
    rw [Real.mul_rpow (by norm_num) hl] at h
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left h hC.le
  have relax (T : GateBounds.Task) (cost : ℝ) (hcost : 0 ≤ cost)
      (h : T.both (cost * (C * Real.log (2 * n / (ε / 10)) ^ c)) (ε / 10)) :
      T.both (cost * (C * 3 ^ c * Real.log (2 * n / ε) ^ c)) ε := by
    obtain ⟨a, U, hU, hu⟩ := h
    refine ⟨a, U, hU.trans (mul_le_mul_of_nonneg_left hfactor hcost), ?_⟩
    intro x y hxy hnorm
    exact (hu x y hxy hnorm).imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith))
  have hwgt (v : ℕ) : 0 ≤ weight (τ - 2) n v := by
    have := radius_nonneg n v
    unfold weight
    positivity
  exact ⟨relax _ _ (by positivity) small.1, relax _ _ (hwgt w) small.2.1,
    relax _ _ (hwgt w) small.2.2.1,
    relax _ _ (add_nonneg (by positivity) (hwgt d)) small.2.2.2⟩

end FourierSchur.Paper
