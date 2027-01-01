import FourierSchur.PulseGeneration.RouteAssemble

-- Digital Pulse Edge TM Route Switch Uniform
section

/-! Decision between blank, forward and inverse streams with the cost charged only to the selected branch. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

theorem uniform (hg : Fast G) (hr : Fast R) (hc : Fast D) (hu : Fast U) (hv : Fast V)
    (hg₀ : ∀ z, 0 < G z) (hr₀ : ∀ z, 0 < R z) (hc₀ : ∀ z, 0 < D z) :
    Uniform parameters (fun z => G z*bytes (R z) (2*D z))
      (fun z => change (G z) (R z) (D z) (U z) (V z)) := by
  have hf := generated hg hr hc hg₀ hr₀ hc₀
  have hs := fmul hg (fan_fast hr hc)
  have h₁ := PulseAddress.guard_uniform (hu.not.and hv) hs hf
  have h₂ := PulseAddress.guard_uniform (hu.and hv.not) hs (TMAdjoint.uniform_dagger hf)
  have e : (fun z => change (G z) (R z) (D z) (U z) (V z)) =
      (fun z => PulseAddress.guard (fun t => !(U t) && V t)
        (fun t => forward (G t) (R t) (2*D t)) z ++
        PulseAddress.guard (fun t => U t && !(V t))
          (fun t => dagger (forward (G t) (R t) (2*D t))) z) := by
    funext z
    unfold PulseAddress.guard change
    cases e₁ : U z <;> cases e₂ : V z <;> simp [e₁,e₂]
  rw [e]
  exact TMAdjoint.uniform_append h₁ h₂

theorem printed (hg : Fast G) (hr : Fast R) (hc : Fast D) (hu : Fast U) (hv : Fast V)
    (hg₀ : ∀ z, 0 < G z) (hr₀ : ∀ z, 0 < R z) (hc₀ : ∀ z, 0 < D z) :
    let w := fun z => G z*bytes (R z) (2*D z)
    let F := fun z => change (G z) (R z) (D z) (U z) (V z)
    Fast w ∧ Uniform parameters w F ∧ Uniform parameters w (fun z => dagger (F z)) := by
  have h := uniform hg hr hc hu hv hg₀ hr₀ hc₀
  exact ⟨fmul hg (fan_fast hr hc),h,TMAdjoint.uniform_dagger h⟩

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Linear
section

/-! Every input basis point and every coherent superposition are transformed on the physical plane wires. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 230000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Dispatch
open Model Model.Generation Control NandCompiler
open BitCircuit (width code Encoding)
open EffectiveLibraryBits EffectiveLibraryTime
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.ClockLift
open OriginalAlphabet.Hot (rows)
open OriginalAlphabet.Fan (bytes Planes)
open OriginalAlphabet.Port (span)
open OriginalAlphabet.RowMove.Matrix (rowSize batch)
open OriginalAlphabet.ClockLift.Cell (head restSize)
open GridTensorCore (read read_at state state_at)
open Guard (Trace)
open Echo.Explicit (coeff ctrl coeff_fast)
open PulseRoute (widthN Source allGroups all_unique)
open PulseSlot (Header cap_letters)
open ShuffleLift (slot slot_ket slot_run)
open scoped Classical
variable {k l w p b q c g N K r n m d u : ℕ}

open PulseRoutePlace (transport relabel run_relabel transport_ket)
open OriginalAlphabet.Tape (attach)
open OriginalAlphabet.GroupRows (field enough)
open OriginalAlphabet.ClockLift (Bridge.first Bridge.last)
open PulseSparse (Requests)
open SmallCycleControl (tagged)
variable {s t a h : ℕ}

open OriginalAlphabet.ClockLift.Cell (Rows rowState tailState)
open OriginalAlphabet.ClockLift (arrays samples)
open OriginalAlphabet.RowMove.Matrix (inputs)
open DigitalPulse.Arithmetic (Input)
open PulseCoordinate (Axis)

open scoped InnerProductSpace

open RoutingRecord (Word)
open OriginalAlphabet.GroupFlat (words)
open OriginalAlphabet.Window (fixed)
open PulseRoute (mask spill bank position)

open PulseSlot (padInput)
open OriginalAlphabet.RowMove.Matrix (fromPort ports cover input_eq)
open Binary.Order (extend logical physical_room)

open HaarTail (PairWords)
open PulseSlot (rest idleWidth rowWidth)
open PulseCompact (defect beside)

open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (GridAmplitudes inputGrid signals header)
open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open OriginalAlphabet.RowMove.Matrix (inside extent token)
open Binary.Order (cellOrder)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors
variable {A C L : ℝ}

namespace Coordinate
open ShearGatesDigits (toMod)
open Binary.Order (controlsWidth signalMap axes four four_read)
open Binary (signalOrder Board)
open PulseCompact (gridCode)
open PulseGrid (grid_at)
open PulseRoutePlace (transport_apply relabel_length)

open GridPrinter (rename order)
open PulseGrid (gridSequence)

open Hot.Actual (pair_nat)
open EffectiveLibraryBinary (nat_sub)
variable {G R D : ℕ → ℕ} {U V : ℕ → Bool}

abbrev Points (g r κ : ℕ) := Axis g r → ZMod (2^κ)
def field (z : Points g r κ) := bundle (arrays (samples z))

theorem expandGrid (x : Space (gridBits g r κ)) :
    x = ∑ z : Points g r κ, x (gridCode z) • ket (gridCode z) := by
  let e : Points g r κ ≃ Bits (gridBits g r κ) :=
    Equiv.ofBijective gridCode ⟨PulseCompact.grid_inj _ _ _,PulseGrid.grid_surj _ _ _⟩
  exact (NandCompiler.expand x).symm.trans
    (e.sum_comp (fun i => x i • ket i)).symm

theorem amplitude (u v : Bool) (z : Points g r (2*c)) :
    run (change g r c u v) (ket (field z)) =
      ∑ t : Points g r (2*c), run (standard g r (2*c) u v) (ket (gridCode z)) (gridCode t)
        • ket (field t) := by
  rw [field,← packed,changing]
  conv_lhs => rw [expandGrid (g:=g) (r:=r) (κ:=2*c) (run (standard g r (2*c) u v) (ket (gridCode z)))]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul,packed,field]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
