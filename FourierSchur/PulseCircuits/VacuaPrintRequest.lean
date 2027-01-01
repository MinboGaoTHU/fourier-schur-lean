import FourierSchur.PulseCircuits.VacuaPrint
import FourierSchur.AlphabetCircuits.FanRequest
import FourierSchur.PulseGeneration.PathSwitch
import FourierSchur.PulseGeneration.RouteAssemble

-- Pulse Slot Vacua Print Request
section

/-! On a full binary request, all Gaussian cells have the same precision and
ancilla count. The allocation includes every position and momentum slot. -/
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

open DigitalPulse.Edge.Dispatch.Coordinate (dim dim_fast block)
open OriginalAlphabet.Fan.Request (rank slots depth level limit rank_fast depth_fast slots_fast slots_pos)
open OriginalAlphabet.ClockLift.Request (positive_rank)
open OriginalAlphabet (Tape.inner PulseAddress.slope)

abbrev axes (z : ℕ) := dim (slots z) (rank z)

theorem axes_pos (z : ℕ) : 0 < axes z := by
  have h₁ := slots_pos z
  have h₂ := positive_rank z
  exact Nat.mul_pos h₁ (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos h₂ h₂)))

theorem axes_fast : Fast axes := dim_fast slots_fast rank_fast

theorem precision_positive (B b : ℝ) (z : ℕ) : 0 < depth B b z :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem precision_level (B b : ℝ) (z : ℕ) : level z ≤ depth B b z :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

abbrev extra (B b : ℝ) (T : ℕ → ℕ) (z : ℕ) := axes z * T (depth B b z)

abbrev width (B b : ℝ) (T : ℕ → ℕ) (z : ℕ) :=
  axes z * (2*depth B b z) + extra B b T z

def gaussian (B b : ℝ) (T : ℕ → ℕ) (C : ∀ c, Circuit (2*c + T c)) (z : ℕ) :
    Circuit (width B b T z) :=
  assemble (axes z) (2*depth B b z) (T (depth B b z)) (C (depth B b z))

variable {T : ℕ → ℕ} {C : ∀ c, Circuit (2*c + T c)}

theorem extra_fast (B b : ℝ) (ht : Fast T) : Fast (extra B b T) :=
  fmul axes_fast (ht.comp (depth_fast B b))

theorem width_fast (B b : ℝ) (ht : Fast T) : Fast (width B b T) :=
  fadd (fmul axes_fast (fmul (fast_const 2) (depth_fast B b))) (extra_fast B b ht)

theorem gaussian_uniform (B b : ℝ) (ht : Fast T) (hc : Uniform parameters _ C) :
    Uniform parameters (width B b T) (gaussian B b T C) ∧
    Uniform parameters (width B b T) (fun z => dagger (gaussian B b T C z)) := by
  have hd := depth_fast B b
  exact generated axes_fast (fmul (fast_const 2) hd) (ht.comp hd) axes_pos
    (fun z => Nat.mul_pos (by decide) (precision_positive B b z))
    (SmallUniform.uniform_reindex hc hd)

theorem gaussian_count (B b : ℝ) (T : ℕ → ℕ) (C : ∀ c, Circuit (2*c + T c)) (z : ℕ) :
    (gaussian B b T C z).length = axes z*((C (depth B b z)).length+2) :=
  count _ _ _ _ (Nat.mul_pos (by decide) (precision_positive B b z))

end FourierSchur.PulseSlot.Variable.Physical.Vacua.Print

end
end
