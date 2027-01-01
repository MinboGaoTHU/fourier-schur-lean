import Reference.PulseCircuits.VacuaPrintRequest

-- Pulse Slot Vacua Print Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single polynomial in the request level covers the total Gaussian width
and both traversals of the printed gates. It applies to the dense and sparse
allocations with the same constants. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua.Print
open Model Model.Generation EffectiveLibraryBits
open NandCompiler (zeros ket)
open SmallEraseTM (parameters)
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.PulseAddress.Bank (bank run_bank length_bank)
open OriginalAlphabet.ClockLift.Stripe (merge)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PulseRoutePlace (transport relabel run_relabel transport_ket relabel_length)
open TMAdjoint (uniform_append uniform_dagger)
variable {n s k a : ℕ} {S K A W : ℕ → ℕ}

open DigitalPulse.Edge.Dispatch.Coordinate (dim block)
open OriginalAlphabet.Fan.Request (rank slots depth level limit allocation slot_eq exponent)
open OriginalAlphabet.PulseAddress (slope total)
open PaddedPhysical (countPower)
open Polynomial (X eval_comp eval_X eval_C eval_add eval_mul eval_pow eval_ofNat)

theorem axes_le (z : ℕ) (hL : 240 ≤ level z) :
    axes z ≤ limit z * (4 * (2 + level z ^ countPower)) := by sorry

def overhead (B b : ℝ) (P : Polynomial ℕ) : Polynomial ℕ :=
  let Y := Polynomial.C (slope (OriginalAlphabet.Tape.inner B) b) * X
  4 * (2 + X^countPower) * (2 * Y + 2 * P.comp Y + 4)

theorem overhead_eval (B b : ℝ) (P : Polynomial ℕ) (z : ℕ) :
    (overhead B b P).eval (level z) =
      4 * (2 + level z^countPower) * (2 * depth B b z + 2 * P.eval (depth B b z) + 4) := by sorry

variable {T : ℕ → ℕ} {C : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

theorem budget (B b : ℝ)
    (h : ∀ c, 2 ≤ c → T c + (C c).length ≤ P.eval c) (z : ℕ) (hL : 240 ≤ level z) :
    width B b T z + (gaussian B b T C z).length + (dagger (gaussian B b T C z)).length ≤
      limit z * (overhead B b P).eval (level z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
