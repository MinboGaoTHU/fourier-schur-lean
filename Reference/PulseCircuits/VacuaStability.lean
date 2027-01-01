import Reference.AlphabetCircuits.HotControl
import Reference.AlphabetCircuits.ClockFan
import Reference.SparsePulses.SampleFull
import Reference.PulseGeneration.EdgePhysical
import Reference.QueryCircuits.QueryNarrowBoth

-- Pulse Slot Vacua Stability
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stability on all rows, with the very same circuit on every row. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

theorem repeat_bound {δ : ℝ} (s : ℕ) (u v : Space κ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : ‖u - v‖ ≤ δ) :
    ‖state (rows s κ) (fun _ => u) - state (rows s κ) (fun _ => v)‖ ≤ s * δ := by sorry

theorem bank_input (s : ℕ) (C : Circuit κ) :
    run (PulseAddress.Bank.bank (fun _ : Fin s => C)) (ket (zeros (s*κ))) =
      state (rows s κ) (fun _ => run C (ket (zeros κ))) := by sorry

theorem merged (u : Fin s → Space κ) (a : ℕ) :
    transport (Stripe.merge s κ a)
      (state (rows s (κ+a)) (fun j => Model.clean κ a (u j))) =
    Model.clean (s*κ) (s*a) (state (rows s κ) u) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Stripe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printer order is the order of physical bank rows. The abstract BitCircuit enumeration is only used to compare vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

theorem ordered_bank (e : Fin s ≃ Axis g r) (κ : ℕ) :
    transport (GridPrinter.rename e κ) (VacuumGrid.bank κ g r) =
    state (rows s κ) (fun _ => VacuumGrid.oneLine κ) := by sorry

theorem parallel_error {δ : ℝ} (s : ℕ) (C : Circuit (κ+a))
    (hc : ‖run C (ket (zeros (κ+a))) - Model.clean κ a (VacuumGrid.oneLine κ)‖ ≤ δ) :
    ‖transport (Stripe.merge s κ a)
       (run (PulseAddress.Bank.bank (fun _ : Fin s => C)) (ket (zeros (s*(κ+a))))) -
       Model.clean (s*κ) (s*a) (state (rows s κ) (fun _ => VacuumGrid.oneLine κ))‖ ≤ s * δ := by sorry

theorem measure (e : Fin s ≃ Axis g r) (C : Circuit (2*c+a))
    (hc : ‖run C (ket (zeros (2*c+a))) - Model.clean (2*c) a (VacuumGrid.oneLine (2*c))‖ ≤
      5 * Grid.spacing (2^(2*c))) :
    ‖transport (Stripe.merge s (2*c) a)
       (run (PulseAddress.Bank.bank (fun _ : Fin s => C)) (ket (zeros (s*(2*c+a))))) -
       Model.clean (s*(2*c)) (s*a)
         (transport (GridPrinter.rename e (2*c)) (VacuumGrid.bank (2*c) g r))‖ ≤
       VacuumGrid.prepError c g r := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end

-- Pulse Slot Vacua Embed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Allocate the physical bank immediately after the live input. The Gaussian scratch reuses the still blank part of the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 270000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Vacua
open Model Control
open OriginalAlphabet OriginalAlphabet.ClockLift
open PulseRoutePlace (transport transport_apply)
open NandCompiler (zeros ket join)
open GridTensorCore (state state_at read read_at)
open Hot (rows)
open PulseCoordinate (Axis)
open scoped Classical
variable {g r c s a b m n κ : ℕ}

open SmallUniform (widen widen_run widen_length)
open SchurControl (carry)
variable {N D : ℕ} {δ : ℝ}

theorem seed_pad (h : n ≤ N) (x : Space m) (y : Space n) :
    ReachPad (Nat.add_le_add_left h m) (withSeed x y) = withSeed x (ReachPad h y) := by sorry

theorem extend_seed (x : Space m) (y : Space n) (ha : m+(n+a) ≤ N) (hn : m+n ≤ N) :
    ReachPad ha (withSeed x (Model.clean n a y)) = ReachPad hn (withSeed x y) := by sorry

theorem cast_seed (e : n = D) (x : Space m) (y : Space n)
    (hn : m+n ≤ N) (hd : m+D ≤ N) :
    ReachPad hn (withSeed x y) =
      ReachPad hd (withSeed x (transport (finCongr e) y)) := by sorry

def fill (m : ℕ) (h : m+n ≤ N) (C : Circuit n) : Circuit N :=
  widen h (carry m C)

theorem fill_length (h : m+n ≤ N) (C : Circuit n) : (fill m h C).length = C.length := by sorry

theorem fill_run (h : m+n ≤ N) (hm : m ≤ N) (C : Circuit n) (x : Space m) :
    run (fill m h C) (ReachPad hm x) =
    ReachPad h (withSeed x (run C (ket (zeros n)))) := by sorry

theorem fill_error (h : m+(n+a) ≤ N) (hm : m ≤ N) (hn : m+n ≤ N)
    (C : Circuit (n+a)) (x : Space m) (y : Space n)
    (hc : ‖run C (ket (zeros (n+a))) - Model.clean n a y‖ ≤ δ) :
    ‖run (fill m h C) (ReachPad hm x) - ReachPad hn (withSeed x y)‖ ≤ δ * ‖x‖ := by sorry

theorem fill_uniform {M T W : ℕ → ℕ} {C : ∀ i, Circuit (T i)}
    (hm : EffectiveLibraryBits.Fast M) (hw : EffectiveLibraryBits.Fast W)
    (h : ∀ i, M i + T i ≤ W i)
    (hc : Model.Generation.Uniform SmallEraseTM.parameters T C) :
    Model.Generation.Uniform SmallEraseTM.parameters W (fun i => fill (M i) (h i) (C i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Vacua

end
end
