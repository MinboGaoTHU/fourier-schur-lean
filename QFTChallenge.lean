import Reference.MainResults.Theorem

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
          Bounds Main.data n d w (τ - 2) ε (C * Real.log (2 * n / ε) ^ c) := by sorry

end FourierSchur.Paper
