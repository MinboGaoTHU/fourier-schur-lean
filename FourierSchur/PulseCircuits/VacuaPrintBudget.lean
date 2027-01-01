import FourierSchur.PulseCircuits.VacuaPrintRequest

-- Pulse Slot Vacua Print Budget
section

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
    axes z ≤ limit z * (4 * (2 + level z ^ countPower)) := by
  have ht := (PaddedPhysical.schedule_budget hL false 0).1
  rw [OriginalAlphabet.PulseAddress.count] at ht
  have h : slots z * (rank z)^2 ≤ (2 + level z^countPower)*limit z := by
    rw [slot_eq,rank]
    exact (allocation _ _ _).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left ht _))
  have h₀ (g r : ℕ) : dim g r = 4 * (g * r^2) := by unfold dim block; ring
  calc
    axes z = 4 * (slots z * (rank z)^2) := h₀ _ _
    _ ≤ 4 * ((2 + level z^countPower)*limit z) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm _ (limit z)]

def overhead (B b : ℝ) (P : Polynomial ℕ) : Polynomial ℕ :=
  let Y := Polynomial.C (slope (OriginalAlphabet.Tape.inner B) b) * X
  4 * (2 + X^countPower) * (2 * Y + 2 * P.comp Y + 4)

theorem overhead_eval (B b : ℝ) (P : Polynomial ℕ) (z : ℕ) :
    (overhead B b P).eval (level z) =
      4 * (2 + level z^countPower) * (2 * depth B b z + 2 * P.eval (depth B b z) + 4) := by
  simp only [overhead,eval_mul,eval_add,eval_pow,eval_ofNat,eval_comp,eval_X,eval_C]
  rfl

variable {T : ℕ → ℕ} {C : ∀ c, Circuit (2*c + T c)} {P : Polynomial ℕ}

theorem budget (B b : ℝ)
    (h : ∀ c, 2 ≤ c → T c + (C c).length ≤ P.eval c) (z : ℕ) (hL : 240 ≤ level z) :
    width B b T z + (gaussian B b T C z).length + (dagger (gaussian B b T C z)).length ≤
      limit z * (overhead B b P).eval (level z) := by
  let c := depth B b z
  have hc : 2 ≤ c := le_trans (by omega : 2 ≤ level z) (precision_level B b z)
  have hd : 2*c + T c + ((C c).length+2) + ((C c).length+2) ≤ 2*c + 2*P.eval c + 4 := by
    have := h c hc
    omega
  rw [dagger_cost,gaussian_count,width,extra,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,
    overhead_eval,← Nat.mul_assoc]
  exact Nat.mul_le_mul (axes_le z hL) hd

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
