import Reference.AlphabetCircuits.ActiveKeysPulse
import Reference.SparsePulses.BridgeTrajectory
import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.AlphabetCircuits.InterlockApplication
import Reference.SparsePulses.Resources
import Reference.AlphabetCircuits.ActiveKeysPaidLeft
import Reference.PulseCircuits.FlexRequest

-- Digital Pulse Edge TM Route Insert Rate Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial overhead and the sum of squared tensor dimensions in the dense branch of (7.1). -/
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

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Rates
open SmallUniform (stableCost sortSteps packedSize answerCost historyCost archiveCost
  recentCost scanCost reportWidth exactCost incrementCost)
open GroupWire (span)
open PulseGrid (loadAllowance shiftAllowance)
open Ma (routeBill rowBill budget)
open GroupFlat (scratch half)
variable {R₀ : ℕ}

open Schedule (target scale threshold limits)
open PulseGrid (clockDepth)
variable {a : ℝ} {L₀ c₀ D₀ : ℕ}

def overhead (c : ℕ) : Polynomial ℕ :=
  (1+8*(Polynomial.X^degree c)^2)*cubic.comp (Polynomial.X^2)
def weight (c : ℕ) : Polynomial ℕ := 4*(2+0)*30*(2*Polynomial.X^degree c)*(Polynomial.X^degree c)^2

theorem overhead_eval (L c : ℕ) :
    (overhead c).eval L = (1+8*(L^degree c)^2)*cubic.eval (L^2) := by sorry

theorem weight_eval (L c : ℕ) :
    (weight c).eval L = 4*(2+0)*30*repeats L (degree c)*(L^degree c)^2 := by sorry

theorem bits_squared (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ (L₀:ℝ))
    (hl : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ (L₀:ℝ)) :
    4*(digits A C L₀+1) ≤ L₀^2 := by sorry

theorem dense_weight (hg : g = Moments.groupCount K (bits L₀ c₀ D₀))
    (hr : r = Moments.groupSize K (bits L₀ c₀ D₀)) (hs : 2^bits L₀ c₀ D₀ ≤ K) :
    let q := repeats L₀ (degree c₀)
    let b := capacity r L₀ c₀
    30*(g*q)*b^2 ≤ K*(weight c₀).eval L₀ := by sorry

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Insert Rate Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluation of the real circuit ledger at the clock chosen for the Appendix H trajectory. -/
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

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Rates
open SmallUniform (stableCost sortSteps packedSize answerCost historyCost archiveCost
  recentCost scanCost reportWidth exactCost incrementCost)
open GroupWire (span)
open PulseGrid (loadAllowance shiftAllowance)
open Ma (routeBill rowBill budget)
open GroupFlat (scratch half)
variable {R₀ : ℕ}

open Schedule (target scale threshold limits)
open PulseGrid (clockDepth)
variable {a : ℝ} {L₀ c₀ D₀ : ℕ}

theorem dense_expense
    (hg : 2^p = Moments.groupCount K (bits L₀ c₀ D₀))
    (hr : 2^w = Moments.groupSize K (bits L₀ c₀ D₀))
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hD : (D₀:ℝ) ≤ Real.exp (a*L₀))
    (hA : 0 < A) (hu : Schedule.threshold a A c₀ ≤ L₀) (hK : (K:ℝ) ≤ Real.exp (a*L₀))
    (hs : 2^bits L₀ c₀ D₀ ≤ K) (hk : k ≤ K) (v : Bool) :
    expense k K p w (capacity (2^w) L₀ c₀) (clockDepth a (target a A) L₀ c₀) v ≤
      K*(overhead c₀).eval L₀ := by sorry

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Insert Rate Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical forward and adjoint lists satisfy all three per-pulse resource inequalities of (7.1) in the dense regime, with explicit polynomials. -/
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

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Rates
open SmallUniform (stableCost sortSteps packedSize answerCost historyCost archiveCost
  recentCost scanCost reportWidth exactCost incrementCost)
open GroupWire (span)
open PulseGrid (loadAllowance shiftAllowance)
open Ma (routeBill rowBill budget)
open GroupFlat (scratch half)
variable {R₀ : ℕ}

open Schedule (target scale threshold limits)
open PulseGrid (clockDepth)
variable {a : ℝ} {L₀ c₀ D₀ : ℕ}

def Measured (K D L c b J : ℕ) (T : Circuit N) (V : Circuit n) : Prop :=
  Trace (trigger T) V J ∧ Trace (dagger (trigger T)) (dagger V) J ∧
  Trace (dagger T) V J ∧ Trace T (dagger V) J ∧
  Trace (selected T) V J ∧ Trace (dagger (selected T)) (dagger V) J ∧
  (∃ t ≤ K*(overhead c).eval L,
    V.length = t+J*(trigger T).length ∧ (dagger V).length = t+J*(trigger T).length) ∧
  (trigger T).length ≤ 30*T.length ∧
  V.length ≤ K*(overhead c).eval L + 30*J*T.length ∧
  30*J*b^2 ≤ K*(weight c).eval L ∧ D*b ≤ 4*max D K*L^degree c

theorem dense
    (hg : 2^p = Moments.groupCount K (bits L₀ c₀ D₀))
    (hr : 2^w = Moments.groupSize K (bits L₀ c₀ D₀))
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hD : (D₀:ℝ) ≤ Real.exp (a*L₀))
    (hA : 0 < A) (hu : Schedule.threshold a A c₀ ≤ L₀) (hK : (K:ℝ) ≤ Real.exp (a*L₀))
    (hs : 2^bits L₀ c₀ D₀ ≤ K) (hk : k ≤ K) (l : ℕ) (T : Circuit N) (v u y : Bool) :
    let d := clockDepth a (target a A) L₀ c₀
    let b := capacity (2^w) L₀ c₀
    let q := repeats L₀ (degree c₀)
    Measured K D₀ L₀ c₀ b (2^p*q) T (circuit k l K p w b q d T v u y) := by sorry

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Insert Schedule Dense Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The first-word implementation at the H.3 clock: physical printer, error on arbitrary retained references, and all three weighted charges. -/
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

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Schedule
open PulseGrid (clockDepth basisLoss reference_error)
open Real (sqrt exp)
open PulseCoordinate (failed)
open scoped Real
universe ι
variable {I : Type ι} {L₀ c₀ D₀ : ℕ} {a α β : ℝ}

set_option maxHeartbeats 1200000 in
theorem denseLeft
    (hg : (2^p) = Moments.groupCount K (bits L₀ c₀ D₀)) (hr : (2^w) = Moments.groupSize K (bits L₀ c₀ D₀))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L₀)
    (hD : (D₀:ℝ) ≤ exp (a*L₀)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*HaarFinalParam.cut L₀ c₀) (exp (-(C*HaarFinalParam.cut L₀ c₀*L₀))))
    (hh : h+1 ≤ cap L₀ c₀) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |time i| ≤ duration L₀ c₀)
    (u : Bool) (hA : 0 < A) (hβ : exp (target a A+4*(a+1)) ≤ L₀)
    (hu : threshold a A c₀ ≤ L₀)
    (hK : 0 < K) (hk₀ : k ≤ K) (hl₀ : l ≤ K)
    (hK' : (K:ℝ) ≤ exp (a*L₀)) (hslots : 2^bits L₀ c₀ D₀ ≤ K)
    (hy : (seq h).1 = false) :
    let op := chosen (2^w) (chosen_count hg) dual
    let P := op (seq h)
    let d := clockDepth a (target a A) L₀ c₀
    let q := repeats L₀ (degree c₀)
    let b := capacity (2^w) L₀ c₀
    let hb : 2 ≤ b := capacity_two hL c₀
    let E := PulseSlot.header dual (seq h) (clockWord (ticks d) (time h))
    let V := full k l K p w q d hb (seq h).2.1 u P.momentum
    let f := fun j i z => sampleLeft K b q d (extra hb d) E u
      (state dual dist x (op ∘ seq) time j i z)
    Rates.Measured K D₀ L₀ c₀ b (2^p*q) (Deploy.table hb d) V ∧
    Issued k l K p w q d hb (seq h).2.1 u P.momentum ∧
      Compared V (f h) (f (h+1)) (exp (-(A*L₀))) := by sorry

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Insert Schedule Dense Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The second-word implementation at the H.3 clock with both signs of the physical representation, exponential trajectory error and all three weighted charges. -/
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

open SmallEraseTM (uniform_flat)
open OriginalAlphabet.ClockLift (pre)

variable {M' N' : ℕ → ℕ}

open PulseGrid (SamplesOn gridDFTList)
open PulseCoordinate (basisMap)
open PulseGrid (Digital encodeBasis jointData wordRegister_at)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Ma (lead tail exterior dataLeft dataRight)
open Unpack (lower_bound plain)

variable {S T J P B' Q : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace Inline
open Echo.Local (trigger selected)
open Binary.Order (ordered tensor)
open Ma (front conjugate preserved)
open SmallUniform (widen_length)

variable {Y : ℕ → ℕ} {Z : ∀ z, Circuit (Y z)}

open Binary.Order (outSize ordered_length inletCount at_request cell)
open Binary.Requests (loader index)
open Echo (inverse_order physical_solves slack_two)
open Echo.Local (controls)
open Arithmetic (digits)

namespace Schedule
open PulseGrid (clockDepth basisLoss reference_error)
open Real (sqrt exp)
open PulseCoordinate (failed)
open scoped Real
universe ι
variable {I : Type ι} {L₀ c₀ D₀ : ℕ} {a α β : ℝ}

set_option maxHeartbeats 1200000 in
theorem denseRight
    (hg : (2^p) = Moments.groupCount K (bits L₀ c₀ D₀)) (hr : (2^w) = Moments.groupSize K (bits L₀ c₀ D₀))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L₀)
    (hD : (D₀:ℝ) ≤ exp (a*L₀)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*HaarFinalParam.cut L₀ c₀) (exp (-(C*HaarFinalParam.cut L₀ c₀*L₀))))
    (hh : h+1 ≤ cap L₀ c₀) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |time i| ≤ duration L₀ c₀)
    (u : Bool) (hA : 0 < A) (hβ : exp (target a A+4*(a+1)) ≤ L₀)
    (hu : threshold a A c₀ ≤ L₀)
    (hK : 0 < K) (hk₀ : k ≤ K) (hl₀ : l ≤ K)
    (hK' : (K:ℝ) ≤ exp (a*L₀)) (hslots : 2^bits L₀ c₀ D₀ ≤ K)
    (hy : (seq h).1 = true) :
    let op := chosen (2^w) (chosen_count hg) dual
    let P := op (seq h)
    let d := clockDepth a (target a A) L₀ c₀
    let q := repeats L₀ (degree c₀)
    let b := capacity (2^w) L₀ c₀
    let hb : 2 ≤ b := capacity_two hL c₀
    let E := PulseSlot.header dual (seq h) (clockWord (ticks d) (time h))
    let V := full l k K p w q d hb (seq h).2.1 u P.momentum
    let f := fun j i z => sampleRight K b q d (extra hb d) E u
      (state dual dist x (op ∘ seq) time j i z)
    Rates.Measured K D₀ L₀ c₀ b (2^p*q) (Deploy.table hb d) V ∧
    Issued l k K p w q d hb (seq h).2.1 u P.momentum ∧
      Compared V (f h) (f (h+1)) (exp (-(A*L₀))) := by sorry

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sparse group storage for K < s. Stable record sorting on a table of physical key and oscillator registers. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

def labels (n m p b : ℕ) (X Y : DataBank) :=
  keyBank b m (stableBank n m (p+1) b X Y)
def digits (n m p b : ℕ) (X Y : DataBank) :=
  stableBank n m (p+1) b X Y

theorem sort_ready (h : ReadyRows n (p+1) b m X Y) :
    ReadyRows (n+stableCost m (p+1) b) (p+1) b m (labels n m p b X Y) (digits n m p b X Y) := by sorry

theorem sort_run (ht : RecordInputs v t X Y)
    (h : Runs n (stableCost m (p+1) b) (stableRows n m (p+1) b X Y) v) :
    RecordInputs v (PulseSparse.sort t) (labels n m p b X Y) (digits n m p b X Y) := by sorry

theorem labels_fast (hn : Fast L) (hm : Fast M) (hp : Fast P) (hb : Fast W)
    (hX : BinaryBank F) (hY : BinaryBank G) :
    BinaryBank (fun u => labels (L u) (M u) (P u) (W u) (F u) (G u)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Multiplex a complete key and its associated oscillator packet in a single ordered NAND program. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

def stride (p b : ℕ) := 4*(p+1)+4*b
def put (n p c : ℕ) (x y l r : ℕ → ℕ) :=
  concatAt (4*(p+1)) (moveRows n c x l) (moveRows (n+4*(p+1)) c y r)

theorem put_safe (hc : c < n) (hx : SmallUniform.Accepts n (p+1) x) (hy : SmallUniform.Accepts n b y)
    (hl : SmallUniform.Accepts n (p+1) l) (hr : SmallUniform.Accepts n b r) :
    Live n (stride p b) (put n p c x y l r) := by sorry

theorem put_before (n p b : ℕ) :
    SmallUniform.Accepts (n+stride p b) (p+1) (moved n) ∧
    SmallUniform.Accepts (n+stride p b) b (moved (n+4*(p+1))) := by sorry

def Written (v : ℕ → Bool) (x y : ℕ → ℕ) (d : Row p b) :=
  Encodes v (p+1) x d.1.val ∧ Encodes v b y d.2.val

theorem put_run {a e : Row p b} (h : Runs n (stride p b) (put n p c x y l r) v)
    (ha : Written v x y a) (he : Written v l r e) :
    Written v (moved n) (moved (n+4*(p+1))) (if v c then a else e) := by sorry

theorem stride_fast (hp : Fast P) (hb : Fast W) : Fast (fun u => stride (P u) (W u)) := by sorry

theorem put_fast (hn : Fast L) (hp : Fast P) (hc : Fast C) (hx : TableBits U)
    (hy : TableBits V) (hl : TableBits S) (hr : TableBits T) :
    TableRows (fun u => put (L u) (P u) (C u) (U u) (V u) (S u) (T u)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Screen
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Adjacent comparisons drop repeated addresses. The same circuit pattern with a zero comparison deletes vacuum words. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

def chunk (p b w : ℕ) := 1+7*w+stride p b
def check (n w : ℕ) (f : Bool) (z : ℕ) := if f then z+1 else n+7*w
def filterRow (n z p w : ℕ) (f : Bool) (x y l r : ℕ → ℕ) :=
  concatAt (1+7*w) (compareRows n l r)
    (put (n+(1+7*w)) p (check n w f z) x y (marker z p 0) (fixedWord z 0))

theorem safe_row {f : Bool} (hz : z+2 ≤ n) (hx : SmallUniform.Accepts n (p+1) x) (hy : SmallUniform.Accepts n b y)
    (hl : SmallUniform.Accepts n w l) (hr : SmallUniform.Accepts n w r) :
    Live n (chunk p b w) (filterRow n z p w f x y l r) := by sorry

theorem filter_action {f : Bool} {α β : Word w} {e : Row p b}
    (h : Runs n (chunk p b w) (filterRow n z p w f x y l r) v)
    (hz : FixedPair v z) (he : Written v x y e)
    (hl : Encodes v w l α.val) (hr : Encodes v w r β.val) :
    let j := n+(1+7*w)
    Written v (moved j) (moved (j+4*(p+1)))
      (if (if f then true else decide (α < β)) then e else PulseSparse.blank p b) := by sorry

def screen (n z p b w : ℕ) (f : ℕ → Bool) (X Y A B : DataBank) :=
  tile (chunk p b w) fun i =>
    filterRow (n+chunk p b w*i) z p w (f i) (X i) (Y i) (A i) (B i)
def base (n p b w i : ℕ) := n+chunk p b w*i+(1+7*w)
def outX (n p b w : ℕ) : DataBank := fun i => moved (base n p b w i)
def outY (n p b w : ℕ) : DataBank := fun i => moved (base n p b w i+4*(p+1))

theorem screen_safe (hz : z+2 ≤ n) (h : ReadyRows n (p+1) b m X Y)
    (ha : Available n m w A) (hb : Available n m w B) :
    Live n (chunk p b w*m) (screen n z p b w f X Y A B) := by sorry

theorem screen_ready (n m p b w : ℕ) :
    ReadyRows (n+chunk p b w*m) (p+1) b m (outX n p b w) (outY n p b w) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Expanded Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse scan uses the original dyadic sample, while its physical clock has extra low-order zero bits. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseSample (comparison ReferenceError atStep)
open HaarFinalParam HaarQuadrature
universe ι
variable {L c D h J u : ℕ} {A C : ℝ}

theorem expanded_reference {d : ℕ} (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hrb : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b κ τ ≤ J) (W₀ : Circuit J) (ha : PulseCompact.Program.Expanded.estimate.{ι} d hg hr hrb hb hw W₀ A C)
    (f : rowWidth k m b 0 κ τ ≤ M) (g : rowWidth l m b 0 κ τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hf : faithful (k:=k) (m:=m) (w:=0) hrb hb hw W₀ f U) (hf' : noCross f U)
    (hg' : faithful (k:=l) (m:=m) (w:=0) hrb hb hw W₀ g V) (hg'' : noCross g V)
    {I : Type ι} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ HaarFinalParam.cap L c) (hk' : k ≤ 2^p*1*1) (hl' : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (sample : ℝ) (hs : PulseCompact.Program.Expanded.Represents d sample (time h)) :
    let v := atStep dual dist x y time h
    let op := chosen 1 (chosen_count hg) dual (y h)
    let T := groupedPulse k l op b (time h)
    CoherentBound (fun i z => comparison (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) (k:=k) (l:=l)
      p K f g U V dual (y h) (clockWord τ sample) (v i z) (T (v i z)))
      ((2:ℝ)^p * Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Playback

end
end

-- Digital Pulse Edge TM Book Screen TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation of the local tests, output-word addresses and all elementary comparison rows. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

theorem first_fast (hn : Fast L) (hw : Fast D) :
    Fast (fun u => L u + (1+7*D u)) := by sorry

theorem chunk_fast (hp : Fast P) (hb : Fast W) (hw : Fast D) :
    Fast (fun u => chunk (P u) (W u) (D u)) := by sorry

theorem filter_fast {g : ℕ → Bool} (hn : Fast L) (hz : Fast K)
    (hp : Fast P) (hw : Fast D) (hf : Fast g)
    (hx : TableBits U) (hy : TableBits V) (ha : TableBits S) (hb : TableBits T) :
    TableRows (fun u => filterRow (L u) (K u) (P u) (D u) (g u) (U u) (V u) (S u) (T u)) := by sorry

theorem screen_fast (hn : Fast L) (hz : Fast K) (hp : Fast P) (hb : Fast W) (hw : Fast D)
    (hf : Fast f) (hx : BinaryBank F) (hy : BinaryBank G)
    (ha : BinaryBank H) (he : BinaryBank H') :
    TableRows (fun u => screen (L u) (K u) (P u) (W u) (D u) f (F u) (G u) (H u) (H' u)) := by sorry

theorem addr_fast (hn : Fast L) (hp : Fast P) (hb : Fast W) (hw : Fast D) (hi : Fast I) :
    Fast (fun u => base (L u) (P u) (W u) (D u) (I u)) := by sorry

theorem filtered_fast (hn : Fast L) (hp : Fast P) (hb : Fast W) (hw : Fast D) :
    BinaryBank (fun u => outX (L u) (P u) (W u) (D u)) ∧
    BinaryBank (fun u => outY (L u) (P u) (W u) (D u)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Retain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The comparator program implements the exact deletion and deduplication functions from the sparse representation. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

def prior (X : DataBank) : DataBank := fun i => X (i-1)
def init (i : ℕ) : Bool := decide (i = 0)
def keep (n z p b : ℕ) (X Y : DataBank) := screen n z p b (p+1) init X Y (prior X) X
def drop (n z p b : ℕ) (X Y : DataBank) :=
  screen n z p b b (fun _ => false) X Y (fun _ => fixedWord z 0) Y

theorem keep_safe (hz : z+2 ≤ n) (h : ReadyRows n (p+1) b m X Y) :
    Live n (chunk p b (p+1)*m) (keep n z p b X Y) := by sorry

theorem drop_safe (hz : z+2 ≤ n) (h : ReadyRows n (p+1) b m X Y) :
    Live n (chunk p b b*m) (drop n z p b X Y) := by sorry

theorem keep_run (hz : FixedPair v z) (ht : RecordInputs v t X Y)
    (h : Runs n (chunk p b (p+1)*m) (keep n z p b X Y) v) :
    RecordInputs v (PulseSparse.clean t) (outX n p b (p+1)) (outY n p b (p+1)) := by sorry

theorem drop_run (hz : FixedPair v z) (ht : RecordInputs v t X Y)
    (h : Runs n (chunk p b b*m) (drop n z p b X Y) v) :
    RecordInputs v (PulseSparse.dropZero t) (outX n p b b) (outY n p b b) := by sorry

theorem keep_fast (hn : Fast L) (hz : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) :
    TableRows (fun u => keep (L u) (K u) (P u) (W u) (F u) (G u)) := by sorry

theorem drop_fast (hn : Fast L) (hz : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) :
    TableRows (fun u => drop (L u) (K u) (P u) (W u) (F u) (G u)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Routed requests supply keys of new vacuum rows after all existing records, including collisions with occupied addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

theorem merge_ready (h : ReadyRows n (p+1) b m X Y) (ha : Available n k (p+1) A) :
    ReadyRows (n+2) (p+1) b (m+k) (mixBanks m X A) (recordBits n m Y) := by sorry

theorem merge_run (hz : FixedPair v n) (ht : RecordInputs v t X Y)
    (hq : values v A (PulseSparse.codeQ q)) :
    RecordInputs v (PulseSparse.join t q) (mixBanks m X A) (recordBits n m Y) := by sorry

def enterCost (m k p b : ℕ) := 2+stableCost (m+k) (p+1) b
def enter (n m k p b : ℕ) (X Y A : DataBank) :=
  concatAt 2 firstPair (stableRows (n+2) (m+k) (p+1) b (mixBanks m X A) (recordBits n m Y))
def enterX (n m k p b : ℕ) (X Y A : DataBank) :=
  labels (n+2) (m+k) p b (mixBanks m X A) (recordBits n m Y)
def enterY (n m k p b : ℕ) (X Y A : DataBank) :=
  digits (n+2) (m+k) p b (mixBanks m X A) (recordBits n m Y)

theorem enter_safe (h : ReadyRows n (p+1) b m X Y) (ha : Available n k (p+1) A) :
    Live n (enterCost m k p b) (enter n m k p b X Y A) ∧
      ReadyRows (n+enterCost m k p b) (p+1) b (m+k) (enterX n m k p b X Y A)
        (enterY n m k p b X Y A) := by sorry

theorem enter_run (ht : RecordInputs v t X Y) (hq : values v A (PulseSparse.codeQ q))
    (h : Runs n (enterCost m k p b) (enter n m k p b X Y A) v) :
    FixedPair v n ∧ RecordInputs v (PulseSparse.sort (PulseSparse.join t q))
      (enterX n m k p b X Y A) (enterY n m k p b X Y A) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Finish
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Last stable sort of the surviving words. Blanks are emitted after all real addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

def finishCost (m p b w : ℕ) := chunk p b w*m + stableCost m (p+1) b
def finish (n m p b w : ℕ) (U : ℕ → Step) :=
  concatAt (chunk p b w*m) U
    (stableRows (n+chunk p b w*m) m (p+1) b (outX n p b w) (outY n p b w))
def lastX (n m p b w : ℕ) :=
  labels (n+chunk p b w*m) m p b (outX n p b w) (outY n p b w)
def lastY (n m p b w : ℕ) :=
  digits (n+chunk p b w*m) m p b (outX n p b w) (outY n p b w)

theorem finish_safe {U : ℕ → Step} (h : Live n (chunk p b w*m) U) :
    Live n (finishCost m p b w) (finish n m p b w U) ∧
    ReadyRows (n+finishCost m p b w) (p+1) b m (lastX n m p b w) (lastY n m p b w) := by sorry

theorem finish_run {U : ℕ → Step}
    (ht : Runs n (chunk p b w*m) U v → RecordInputs v t (outX n p b w) (outY n p b w))
    (h : Runs n (finishCost m p b w) (finish n m p b w U) v) :
    RecordInputs v (PulseSparse.sort t) (lastX n m p b w) (lastY n m p b w) := by sorry

def expandCost (m k p b : ℕ) := enterCost m k p b + finishCost (m+k) p b (p+1)
def expand (n m k p b : ℕ) (X Y A : DataBank) :=
  let z := n+enterCost m k p b
  concatAt (enterCost m k p b) (enter n m k p b X Y A)
    (finish z (m+k) p b (p+1) (keep z n p b (enterX n m k p b X Y A) (enterY n m k p b X Y A)))
def grownX (n m k p b : ℕ) :=
  lastX (n+enterCost m k p b) (m+k) p b (p+1)
def grownY (n m k p b : ℕ) :=
  lastY (n+enterCost m k p b) (m+k) p b (p+1)

theorem expand_safe (ht : ReadyRows n (p+1) b m X Y) (hq : Available n k (p+1) A) :
    Live n (expandCost m k p b) (expand n m k p b X Y A) ∧
    ReadyRows (n+expandCost m k p b) (p+1) b (m+k) (grownX n m k p b) (grownY n m k p b) := by sorry

theorem expand_run (ht : RecordInputs v t X Y) (hq : values v A (PulseSparse.codeQ q))
    (h : Runs n (expandCost m k p b) (expand n m k p b X Y A) v) :
    FixedPair v n ∧ RecordInputs v (PulseSparse.expand t q)
      (grownX n m k p b) (grownY n m k p b) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Finish TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary addressing for the two sorts and for the deduplication between them. The printer does not need the live addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

theorem finishCost_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) (hw : Fast D) :
    Fast (fun u => finishCost (M u) (P u) (W u) (D u)) := by sorry

theorem finish_fast {U : ℕ → ℕ → Step} (hn : Fast L) (hm : Fast M) (hp : Fast P)
    (hb : Fast W) (hw : Fast D) (hU : TableRows U) :
    TableRows (fun u => finish (L u) (M u) (P u) (W u) (D u) (U u)) := by sorry

theorem last_fast (hn : Fast L) (hm : Fast M) (hp : Fast P)
    (hb : Fast W) (hw : Fast D) :
    BinaryBank (fun u => lastX (L u) (M u) (P u) (W u) (D u)) ∧
    BinaryBank (fun u => lastY (L u) (M u) (P u) (W u) (D u)) := by sorry

theorem enterCost_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => enterCost (M u) (K u) (P u) (W u)) := by sorry

theorem enter_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) (ha : BinaryBank H) :
    TableRows (fun u => enter (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) ∧
    BinaryBank (fun u => enterX (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) ∧
    BinaryBank (fun u => enterY (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) := by sorry

theorem expandCost_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => expandCost (M u) (K u) (P u) (W u)) := by sorry

theorem expand_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) (ha : BinaryBank H) :
    TableRows (fun u => expand (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) := by sorry

theorem grown_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    BinaryBank (fun u => grownX (L u) (M u) (K u) (P u) (W u)) ∧
    BinaryBank (fun u => grownY (L u) (M u) (K u) (P u) (W u)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Bypass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! When the expanded directory would overflow, preserve the original words exactly. The empty request list passes through the same comparator. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

def candidate (z m k p : ℕ) (A : DataBank) :=
  if 0 < k then A m else marker z p 0
def flag (n p : ℕ) := n+7*(p+1)
def updateCost (m p b : ℕ) := 1+7*(p+1) + stride p b*m
def update (n z m k p b : ℕ) (X Y A B : DataBank) :=
  concatAt (1+7*(p+1)) (compareRows n (candidate z m k p A) (marker z p 0))
    (tile (stride p b) fun i => put (n+(1+7*(p+1))+stride p b*i)
      p (flag n p) (X i) (Y i) (A i) (B i))
def port (n p b i : ℕ) := n+(1+7*(p+1))+stride p b*i
def chosenX (n p b : ℕ) : DataBank := fun i => moved (port n p b i)
def chosenY (n p b : ℕ) : DataBank := fun i => moved (port n p b i+4*(p+1))

theorem marker_before (hz : z+2 ≤ n) (p : ℕ) : SmallUniform.Accepts n (p+1) (marker z p 0) := by sorry

theorem update_safe (hz : z+2 ≤ n) (h : ReadyRows n (p+1) b m X Y)
    (ha : ReadyRows n (p+1) b (m+k) A B) :
    Live n (updateCost m p b) (update n z m k p b X Y A B) := by sorry

theorem update_ready (n m p b : ℕ) :
    flag n p < n+updateCost m p b ∧
    ReadyRows (n+updateCost m p b) (p+1) b m (chosenX n p b) (chosenY n p b) := by sorry

theorem marker_value (hz : FixedPair v z) (p : ℕ) :
    Encodes v (p+1) (marker z p 0) (PulseSparse.stop p).val := by sorry

theorem signal {u : Table p b (m+k)} (hz : FixedPair v z) (ha : RecordInputs v u A B)
    (h : Runs n (1+7*(p+1)) (compareRows n (candidate z m k p A) (marker z p 0)) v) :
    v (flag n p) = PulseSparse.overflow m k u := by sorry

theorem update_run {u : Table p b (m+k)} (hz : FixedPair v z)
    (ht : RecordInputs v t X Y) (ha : RecordInputs v u A B)
    (h : Runs n (updateCost m p b) (update n z m k p b X Y A B) v) :
    v (flag n p) = PulseSparse.overflow m k u ∧
    RecordInputs v (if v (flag n p) then t else PulseSparse.clip u) (chosenX n p b) (chosenY n p b) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Bypass TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform word selection and overflow comparison. No branch on a measured register is required by the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

theorem candidate_fast (hz : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P)
    (hA : BinaryBank F) :
    TableBits (fun u => candidate (L u) (M u) (K u) (P u) (F u)) := by sorry

theorem flag_fast (hn : Fast L) (hp : Fast P) : Fast (fun u => flag (L u) (P u)) := by sorry

theorem updateCost_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => updateCost (M u) (P u) (W u)) := by sorry

theorem port_fast (hn : Fast L) (hp : Fast P) (hb : Fast W) (hi : Fast I) :
    Fast (fun u => port (L u) (P u) (W u) (I u)) := by sorry

theorem chosen_fast (hn : Fast L) (hp : Fast P) (hb : Fast W) :
    BinaryBank (fun u => chosenX (L u) (P u) (W u)) ∧
    BinaryBank (fun u => chosenY (L u) (P u) (W u)) := by sorry

theorem update_fast (hn : Fast L) (hz : Fast D) (hm : Fast M) (hk : Fast K) (hp : Fast P)
    (hb : Fast W) (hx : BinaryBank F) (hy : BinaryBank G)
    (ha : BinaryBank H) (he : BinaryBank H') :
    TableRows (fun u => update (L u) (D u) (M u) (K u) (P u) (W u) (F u) (G u) (H u) (H' u)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Forward
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complete forward sparse allocation, with the original table restored when the domain does not fit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

def issueCost (m k p b : ℕ) := expandCost m k p b + updateCost m p b
def issue (n m k p b : ℕ) (X Y A : DataBank) :=
  concatAt (expandCost m k p b) (expand n m k p b X Y A)
    (update (n+expandCost m k p b) n m k p b X Y (grownX n m k p b) (grownY n m k p b))

theorem opened_eq (e : PulseSparse.Frame p b m k) :
    (opened e).2.1 = if blocked e then (stored e).1 else PulseSparse.clip (m:=m)
      (PulseSparse.expand (stored e).1 e.q) := by sorry

theorem weaker (h : ReadyRows n (p+1) b m X Y) (hu : n ≤ z) :
    ReadyRows z (p+1) b m X Y := by sorry

theorem issue_safe (ht : ReadyRows n (p+1) b m X Y) (ha : Available n k (p+1) A) :
    Live n (issueCost m k p b) (issue n m k p b X Y A) := by sorry

theorem issue_ready (n m k p b : ℕ) :
    let z := n+expandCost m k p b
    flag z p < n+issueCost m k p b ∧
    ReadyRows (n+issueCost m k p b) (p+1) b m (chosenX z p b) (chosenY z p b) := by sorry

theorem issue_run (ht : RecordInputs v (stored e).1 X Y) (ha : values v A (codeQ e.q))
    (h : Runs n (issueCost m k p b) (issue n m k p b X Y A) v) :
    let z := n+expandCost m k p b
    v (flag z p) = blocked e ∧
    RecordInputs v (opened e).2.1 (chosenX z p b) (chosenY z p b) := by sorry

theorem issueCost_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => issueCost (M u) (K u) (P u) (W u)) := by sorry

theorem issue_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) (ha : BinaryBank H) :
    TableRows (fun u => issue (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reverse sparse storage from the post-evolution packets. Recover the canonical support by dropping every zero word. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

def releaseCost (m p b : ℕ) := 2+finishCost m p b b
def release (n m p b : ℕ) (X Y : DataBank) :=
  concatAt 2 firstPair (finish (n+2) m p b b (drop (n+2) n p b X Y))

theorem release_safe (ht : ReadyRows n (p+1) b m X Y) :
    Live n (releaseCost m p b) (release n m p b X Y) ∧
    ReadyRows (n+releaseCost m p b) (p+1) b m (lastX (n+2) m p b b) (lastY (n+2) m p b b) := by sorry

theorem release_run (ht : RecordInputs v t X Y)
    (h : Runs n (releaseCost m p b) (release n m p b X Y) v) :
    RecordInputs v (PulseSparse.compress t) (lastX (n+2) m p b b) (lastY (n+2) m p b b) := by sorry

theorem recover (ht : RecordInputs v (opened e).2.1 X Y)
    (h : Runs n (releaseCost m p b) (release n m p b X Y) v) :
    RecordInputs v (stored e).1 (lastX (n+2) m p b b) (lastY (n+2) m p b b) := by sorry

theorem releaseCost_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => releaseCost (M u) (P u) (W u)) := by sorry

theorem release_fast (hn : Fast L) (hm : Fast M) (hp : Fast P) (hb : Fast W)
    (hx : BinaryBank F) (hy : BinaryBank G) :
    TableRows (fun u => release (L u) (M u) (P u) (W u) (F u) (G u)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Format
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical sparse-register order. The retained requests precede the live keys, oscillator packets and the overflow bit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

def prefixSize (k p : ℕ) := k*(p+1)
def size (m p b : ℕ) := m*(p+1)+(m*b+1)
def inputs (m k p b : ℕ) := prefixSize k p+size m p b
def address (p : ℕ) := wordAt 0 (p+1)
def names (k p : ℕ) := wordAt (prefixSize k p) (p+1)
def dataAt (m k p b : ℕ) := wordAt (prefixSize k p+m*(p+1)) b
def imageBits (t : Table p b m) (a : Bool) :=
  glue (m*(p+1)) (words (fun i => (t i).1)) (glue (m*b) (words (fun i => (t i).2)) (fun _ => a))

theorem format (m k p b : ℕ) :
    let n := inputs m k p b
    ReadyRows n (p+1) b m (names k p) (dataAt m k p b) ∧
      Available n k (p+1) (address p) := by sorry

theorem read {a : Bool} (h : ∀ i < inputs m k p b,
    v i = GroupFlat.front (prefixSize k p) (size m p b) (words (codeQ q)) (imageBits t a) i) :
    RecordInputs v t (names k p) (dataAt m k p b) ∧ values v (address p) (codeQ q) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Outputs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical result addresses after allocation and deallocation. The deletion pass clears the flag bit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

def packed (m p b z : ℕ) (X Y : DataBank) :=
  joinAt (m*(p+1)) (interleave (p+1) X) (joinAt (m*b) (interleave b Y) (fun _ => z))

theorem packed_safe (ht : ReadyRows n (p+1) b m X Y) (hz : z < n) :
    SmallUniform.Accepts n (size m p b) (packed m p b z X Y) := by sorry

theorem packed_value {a : Bool} (ht : RecordInputs v t X Y) (hz : v z = a) :
    Has v (packed m p b z X Y) (size m p b) (imageBits t a) := by sorry

def opening (m k p b : ℕ) :=
  issue (inputs m k p b) m k p b (names k p) (dataAt m k p b) (address p)
def closing (m k p b : ℕ) :=
  release (inputs m k p b) m p b (names k p) (dataAt m k p b)
def openBits (m k p b : ℕ) :=
  let n := inputs m k p b
  let z := n+expandCost m k p b
  buffer n (size m p b) (packed m p b (flag z p) (chosenX z p b) (chosenY z p b))
def closeBits (m k p b : ℕ) :=
  let n := inputs m k p b
  buffer n (size m p b) (packed m p b n (lastX (n+2) m p b b) (lastY (n+2) m p b b))

theorem opening_valid (m k p b : ℕ) :
    Live (inputs m k p b) (issueCost m k p b) (opening m k p b) ∧
    Results (inputs m k p b) (size m p b) (issueCost m k p b) (openBits m k p b) := by sorry

theorem closing_valid (m k p b : ℕ) :
    Live (inputs m k p b) (releaseCost m p b) (closing m k p b) ∧
    Results (inputs m k p b) (size m p b) (releaseCost m p b) (closeBits m k p b) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The concrete reversible directory program uses one protected request block and two clean table slots. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

open PulseRoutePlace (relabel relabel_length)
def work (m k p b : ℕ) := issueCost m k p b + releaseCost m p b
abbrev room (m k p b : ℕ) :=
  GroupFlat.width (prefixSize k p) (size m p b) (work m k p b)
def load (m k p b : ℕ) : Circuit (room m k p b) :=
  GroupFlat.device (s:=prefixSize k p) (n:=size m p b) (opening_valid m k p b).1
    (opening_valid m k p b).2 (Nat.le_add_right _ _)
def erase (m k p b : ℕ) : Circuit (room m k p b) :=
  GroupFlat.device (s:=prefixSize k p) (n:=size m p b) (closing_valid m k p b).1
    (closing_valid m k p b).2 (Nat.le_add_left _ _)
def circuit (m k p b : ℕ) :=
  load m k p b ++ relabel (GroupFlat.swap (prefixSize k p) (size m p b) (work m k p b))
    (erase m k p b)

theorem gates (m k p b : ℕ) :
    (circuit m k p b).length ≤ 2*(12*work m k p b+(size m p b+1)) := by sorry

def saved (e : PulseSparse.Frame p b m k) := imageBits (stored e).1 false
def exposed (e : PulseSparse.Frame p b m k) := imageBits (opened e).2.1 (blocked e)
def basis (e : PulseSparse.Frame p b m k) (x y : ℕ → Bool) : Space (room m k p b) :=
  ket (GroupFlat.state (prefixSize k p) (size m p b) (work m k p b) (words (codeQ e.q)) x y)
def start (e : PulseSparse.Frame p b m k) := basis e (saved e) (fun _ => false)
def finishState (e : PulseSparse.Frame p b m k) := basis e (fun _ => false) (exposed e)

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Act
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact reversible allocation on arbitrary superpositions, with every temporary comparison result uncomputed. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

theorem loaded (e : PulseSparse.Frame p b m k) :
    run (load m k p b) (start e) = basis e (saved e) (exposed e) := by sorry

theorem erased (e : PulseSparse.Frame p b m k) :
    run (erase m k p b) (basis e (exposed e) (saved e)) =
      basis e (exposed e) (fun _ => false) := by sorry

theorem action (e : PulseSparse.Frame p b m k) :
    run (circuit m k p b) (start e) = finishState e := by sorry

theorem coherent {I : Type*} [Fintype I] (y : I → PulseSparse.Frame p b m k) (c : I → ℂ) :
    let U := circuit m k p b
    let x := ∑ i, c i • start (y i)
    let z := ∑ i, c i • finishState (y i)
    run U x = z ∧ run (dagger U) z = x := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Addressing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every register offset, branch of the comparison network and output address is computable from binary dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

theorem prefix_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun z => prefixSize (K z) (P z)) := by sorry

theorem size_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => size (M z) (P z) (W z)) := by sorry

theorem inputs_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => inputs (M z) (K z) (P z) (W z)) := by sorry

theorem work_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => work (M z) (K z) (P z) (W z)) := by sorry

theorem room_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => room (M z) (K z) (P z) (W z)) := by sorry

theorem ports (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    BinaryBank (fun z => names (K z) (P z)) ∧
    BinaryBank (fun z => dataAt (M z) (K z) (P z) (W z)) ∧
    BinaryBank (fun z => address (P z)) := by sorry

theorem opening_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableRows (fun z => opening (M z) (K z) (P z) (W z)) := by sorry

theorem closing_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableRows (fun z => closing (M z) (K z) (P z) (W z)) := by sorry

theorem packed_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) (hz : Fast L)
    (hx : BinaryBank F) (hy : BinaryBank G) :
    TableBits (fun z => packed (M z) (P z) (W z) (L z) (F z) (G z)) := by sorry

theorem opened_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun z => openBits (M z) (K z) (P z) (W z)) := by sorry

theorem closed_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun z => closeBits (M z) (K z) (P z) (W z)) := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One binary printer for both directions of sparse directory expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

variable (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
include hm hk hp hb

theorem load_uniform :
    Generation.Uniform parameters _ (fun z => load (M z) (K z) (P z) (W z)) := by sorry

theorem erase_uniform :
    Generation.Uniform parameters _ (fun z => erase (M z) (K z) (P z) (W z)) := by sorry

theorem generated :
    let R₀ := fun z => room (M z) (K z) (P z) (W z)
    let U₀ := fun z => circuit (M z) (K z) (P z) (W z)
    Fast R₀ ∧ Generation.Uniform parameters R₀ U₀ ∧
    Generation.Uniform parameters R₀ (fun z => dagger (U₀ z)) ∧
    ∀ z, let m := M z
    let k := K z
    let p := P z
    let b := W z
    (U₀ z).length ≤ 2*(12*work m k p b+(size m p b+1)) ∧
    ∀ (I : Type) [Fintype I] (e : I → PulseSparse.Frame p b m k) (c : I → ℂ),
      let x := ∑ i, c i • start (e i)
      let y := ∑ i, c i • finishState (e i)
      run (U₀ z) x = y ∧ run (dagger (U₀ z)) y = x := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary dimensions, including zero widths and an empty sparse store. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Binary
def key (m k p b : ℕ) := Nat.pair m (Nat.pair k (Nat.pair p b))
def parse (z : ℕ) :=
  let u := z.unpair
  let t := u.2.unpair
  let v := t.2.unpair
  (u.1,t.1,v.1,v.2)
def width (z : ℕ) := room (parse z).1 (parse z).2.1 (parse z).2.2.1 (parse z).2.2.2
def program (z : ℕ) : Circuit (width z) :=
  circuit (parse z).1 (parse z).2.1 (parse z).2.2.1 (parse z).2.2.2

theorem printed :
    Fast width ∧ Generation.Uniform parameters width program ∧
      Generation.Uniform parameters width (fun z => dagger (program z)) := by sorry

theorem identifies (m k p b : ℕ) : width (key m k p b) = room m k p b ∧
    HEq (program (key m k p b)) (circuit m k p b) := by sorry

end Binary

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cubic logarithmic factor for stable insertion, overflow detection and reversible compaction. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

open Dispatch.Coordinate.Inline.Rates (sorter stable)
open PulseRoute (widthN)
def toll {α : Type} [CommSemiring α] (R : α) :=
  2*(12*(4+3*sorter R+3*(1+15*R))+(2*R+2))

theorem charge {R₀ : ℕ} (hn : 0 < n) (hm : m+k ≤ n) (hw : widthN (m+k) ≤ R₀)
    (hp : p+1 ≤ R₀) (hb : b ≤ R₀) :
    (circuit m k p b).length ≤ n * toll R₀ := by sorry

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Extended
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extract the low bits of an arbitrary sparse row, then append the active occupancy bit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

def lifted (n p : ℕ) (X : DataBank) : DataBank :=
  fun i => joinAt p (X i) (fixedWord n 1)
def high (p : ℕ) (X : DataBank) (i : ℕ) := X i p
def sentKey (e : PulseSparse.Frame p b m k) (i : Fin m) :=
  key (group true (low (keys (opened e).2.1 i)))

theorem high_ready (h : Available n m (p+1) X) : SmallUniform.Accepts n m (high p X) := by sorry

theorem lifted_ready (h : Available n m (p+1) X) :
    Available (n+2) m (p+2) (lifted n p X) := by sorry

theorem lifted_fast (hn : Fast L) (hp : Fast P) (hx : BinaryBank F) :
    BinaryBank (fun u => lifted (L u) (P u) (F u)) := by sorry

theorem high_fast (hp : Fast P) (hx : BinaryBank F) :
    TableBits (fun u => high (P u) (F u)) := by sorry

theorem lifted_value (hz : FixedPair v n) (h : values v X (keys (opened e).2.1)) :
    values v (lifted n p X) (sentKey e) := by sorry

theorem high_value (h : values v X (keys (opened e).2.1)) (i : Fin m) :
    v (high p X i.val) = !(decide (keys (opened e).2.1 i < stop p)) := by sorry

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gather
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Locate precisely the occupied keys by one batched sorted join, including duplicate and empty requests. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

def charge (k m p : ℕ) := GroupQuery.fee k m (p+1) (p+1)
def scan (n k m p : ℕ) (A X : DataBank) :=
  GroupQuery.records n k m (p+1) (p+1) A A X
def hit (n k m p : ℕ) := GroupQuery.hit n k m (p+1) (p+1)

theorem scan_valid (ha : Available n k (p+1) A) (hx : Available n m (p+1) X) :
    GroupQuery.Valid n (p+1) (p+1) k m A A X := by sorry

theorem scan_live (ha : Available n k (p+1) A) (hx : Available n m (p+1) X) :
    Live n (charge k m p) (scan n k m p A X) := by sorry

theorem hit_ready (ha : Available n k (p+1) A) (hx : Available n m (p+1) X) :
    SmallUniform.Accepts (n+charge k m p) m (hit n k m p) := by sorry

theorem lookup (e : PulseSparse.Frame p b m k) (i : Fin m) :
    (PulseRoute.lookup (updates e.q) (keys (opened e).2.1) i).1 = hits e i := by sorry

theorem scan_value (ha : values v A (codeQ e.q)) (hx : values v X (keys (opened e).2.1))
    (h : Runs n (charge k m p) (scan n k m p A X) v) :
    FixedPair v n ∧ ∀ i : Fin m, v (hit n k m p i.val) = hits e i := by sorry

theorem charge_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => charge (K u) (M u) (P u)) := by sorry

theorem scan_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P)
    (ha : BinaryBank F) (hx : BinaryBank G) :
    TableRows (fun u => scan (L u) (K u) (M u) (P u) (F u) (G u)) := by sorry

theorem hit_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    TableBits (fun u => hit (L u) (K u) (M u) (P u)) := by sorry

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Three conditional transfers discard padding keys, miss rows and overflowed frames. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

def step (m p : ℕ) := 4*(p+2)*m
def time (k m p : ℕ) := ((charge k m p+step m p)+step m p)+step m p
def stage₀ (n k m p : ℕ) := n+charge k m p
def stage₁ (n k m p : ℕ) := stage₀ n k m p + step m p
def stage₂ (n k m p : ℕ) := stage₁ n k m p + step m p
def rows (n k m p c : ℕ) (A X : DataBank) :=
  let a := stage₀ n k m p
  let b := stage₁ n k m p
  let d := stage₂ n k m p
  let z := marker n (p+1)
  concatAt ((charge k m p+step m p)+step m p)
    (concatAt (charge k m p+step m p)
      (concatAt (charge k m p) (scan n k m p A X)
        (transfer a m (p+2) (high p X) z (lifted n p X)))
      (transfer b m (p+2) (hit n k m p) (sent a (p+2)) z))
    (transfer d m (p+2) (fun _ => c) z (sent b (p+2)))

def answer (n k m p : ℕ) := sent (stage₂ n k m p) (p+2)

theorem before (n k m p : ℕ) : n+2 ≤ stage₀ n k m p := by sorry

theorem safe (hc : c < n) (ha : Available n k (p+1) A) (hx : Available n m (p+1) X) :
    Live n (time k m p) (rows n k m p c A X) := by sorry

theorem ready (n k m p : ℕ) : Available (n+time k m p) m (p+2) (answer n k m p) := by sorry

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Prepared
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Entering or leaving the shared command table on the physical prepared state with arbitrary inactive bits. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open SmallEraseTM (parameters)
open SmallUniform (uniform_reindex indexed uniform_range)
open scoped Classical
open Retained ClockLift Fan.Request
open Rack (localBits groupBits)
open ClockLift.Request (capacity capacity_fast)
open DigitalPulse.Edge.Echo.Local (trigger uniform_trigger)
open DigitalPulse.Edge.Guard (Trace inverted)
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Device (gates)
open GridPrinter (fadd fmul)
open HaarDynamics (PulseChoice)
variable {A C a : ℝ} {dual : Bool} {z k l m : ℕ}
variable {M : ℕ → ℕ}

open Interlock.Packet (Two Times ClockInput)
open PulseSlot.Variable (Frame)
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {θ : Times A C a dual (Fan.Request.input z)}

open PulseGrid (CircuitBound circuit_weaken circuit_append traceLabels traceTimes clockDepth quality)
open PaddedPhysical (SetZero repetitions preparation schedule blockHamiltonian)
open PulseCompact.Program.Expanded (Represents)
open PulseSlot (Header)
open GridTensorCore (read)
open BitCircuit (code)
open Port (span)
variable {I : Type*}

open GridPrinter.Request (Input)
open PulseAddress.Bank
variable {ρ : Input}

open HaarFinalParam (bits cut)
open PaddedPhysical (smallPower orbit)

open NandCompiler (join zeros ket)
variable {Q : Tape.Loader A C a dual}

def inlet (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    Space (extent A C a dual (spectator A C a dual M) z) :=
  prepared (c:=depth A a z) (B:=Fan.Request.count A C a dual z)
    L R (capacity z) (Request.rounds z) (Rack.workspace A a z) he
    (join u (clockReady A C a dual (Fan.Request.input z) t))
    (zeros (Port.extra A C a dual (Fan.Request.input z))) dual dist v j

def active (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (dist : Haar.Design (dimension z)) :=
  packet A C a dual (spectator A C a dual M) z θ t he
    (join u (clockLoaded A C a dual (Fan.Request.input z) t θ)) L R dist

def Supplied (Q : Tape.Loader A C a dual) (z : ℕ) (θ : Times A C a dual (Fan.Request.input z)) :=
  let x := Fan.Request.input z
  let n := Tape.index A C a dual x
  let c := Tape.depth A a x
  run (Q x) (blank n c) = loaded n c θ

theorem arm_state (hQ : Supplied Q z θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) :
    run (arm A C a dual M Q z) (inlet A C a dual M z t he u L R dist v j) =
      active A C a dual M z θ t he u L R dist v j := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Answer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The output words are exactly the occupied half of the masked input alphabet at the selected sparse rows. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

def tag (e : PulseSparse.Frame p b m k) := codeQ (ActiveKeys.list (slots e))

theorem tag_eq (e : PulseSparse.Frame p b m k) (i : Fin m) :
    tag e i =
      if blocked e then stop (p+1)
      else if hits e i then
        (if !(decide (keys (opened e).2.1 i < stop p)) then stop (p+1) else sentKey e i)
      else stop (p+1) := by sorry

theorem value (hc : v c = blocked e)
    (ha : values v A (codeQ e.q)) (hx : values v X (keys (opened e).2.1))
    (h : Runs n (time k m p) (rows n k m p c A X) v) :
    values v (answer n k m p) (tag e) := by sorry

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Splice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep a spectator contiguous after the two words while placing the bank computation on the other wires. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

def appendLayout (e : Layout n k m) (s : ℕ) : Layout (n+s) (k+s) m :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv))))

theorem append_in (e : Layout n k m) (s : ℕ) (i : Fin k) :
    appendLayout e s (.inl (left k s i)) = left n s (e (.inl i)) := by sorry

theorem append_out (e : Layout n k m) (s : ℕ) (i : Fin s) :
    appendLayout e s (.inl (right k s i)) = right n s i := by sorry

theorem append_pack (e : Layout n k m) (a : Bits m) (x : Bits k) (v : Bits s) :
    pack (appendLayout e s) a (join x v) = join (pack e a x) v := by sorry

def splice (d m s : ℕ) : Layout (d+(m+s)) (d+s) m :=
  promote (flat d (m+s)) (front m s)

theorem splice_pack (x : Bits d) (a : Bits m) (y : Bits s) :
    pack (splice d m s) a (join x y) = join x (join a y) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Route TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary random access to all instructions and all output addresses of the sparse membership circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Select
open PulseSparse (hits key stop selected keys updates opened_rep)
open PulseRoute (low slots)
open PulseSlot.Variable.Physical.Masked.Link (group group_value)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)

theorem step_fast (hm : Fast M) (hp : Fast P) :
    Fast (fun u => step (M u) (P u)) := by sorry

theorem time_fast (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => time (K u) (M u) (P u)) := by sorry

theorem stage₀_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => stage₀ (L u) (K u) (M u) (P u)) := by sorry

theorem stage₁_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => stage₁ (L u) (K u) (M u) (P u)) := by sorry

theorem stage₂_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    Fast (fun u => stage₂ (L u) (K u) (M u) (P u)) := by sorry

theorem answer_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) :
    BinaryBank (fun u => answer (L u) (K u) (M u) (P u)) := by sorry

theorem rows_fast (hn : Fast L) (hk : Fast K) (hm : Fast M) (hp : Fast P) (hc : Fast C)
    (ha : BinaryBank F) (hx : BinaryBank G) :
    TableRows (fun u => rows (L u) (K u) (M u) (P u) (C u) (F u) (G u)) := by sorry

end Select

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Splice Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform wire arithmetic for insertion at a fixed offset, plus all continuations. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

def Inserts (d : ℕ) (e : Layout n k m) :=
  d ≤ k ∧ n = k+m ∧ ∀ i : Fin k, (e (.inl i)).val = if i.val < d then i.val else m + i.val

theorem splice_is (d m s : ℕ) : Inserts d (splice d m s) := by sorry

theorem Inserts.extend {e : Layout n k m} (he : Inserts d e) (s : ℕ) :
    Inserts d (appendLayout e s) := by sorry

theorem splice_uniform {D M N K : ℕ → ℕ} {e : ∀ z, Layout (N z) (K z) (M z)}
    {V : ∀ z, Circuit (K z)} (hd : Fast D) (hm : Fast M) (hn : Fast N)
    (he : ∀ z, Inserts (D z) (e z)) (hv : Uniform parameters _ V) :
    Uniform parameters N (fun z => place (e z) (V z)) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Masked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decode the occupancy flag and group address directly from the masked letters, including nonzero spare letters. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def initial (u : Initial p 0 k) := symbol (source u)
def lowKey (n p : ℕ) (X : DataBank) : DataBank := fun i => joinAt p (X i) (fixedWord n 0)

theorem lowKey_ready (h : Available n k (p+2) X) :
    Available (n+2) k (p+1) (lowKey n p X) := by sorry

theorem lowKey_fast (hn : Fast L) (hp : Fast P) (hx : BinaryBank F) :
    BinaryBank (fun u => lowKey (L u) (P u) (F u)) := by sorry

theorem initial_bit (u : Initial p 0 k) (i : Fin k) (hj : z < p+1) :
    (initial u i).val.testBit z =
      if z < p then (mask u.2 i).val.testBit z else u.1 i := by sorry

theorem lowKey_value (hz : FixedPair v n) (h : values v X (initial u)) :
    values v (lowKey n p X) (fun i => PulseSparse.key (mask u.2 i)) := by sorry

theorem site (h : values v X (initial u)) (i : Fin k) :
    v (Select.high p X i.val) = u.1 i := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Spectator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The norm over physical seed words is exactly the coherent reference norm, even if the per-seed errors are different. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

open PulseGrid (CircuitBound)
open ShuffleLift (slot_block)
variable {I : Type*}

def collect (e : Layout n k m) (u : Fin d → Bits m) (x : Fin d → Space k) :=
  ∑ i, slot e (u i) (x i)

theorem split_zero (e : Layout n k m) {r t : Bits m} (h : r ≠ t) (v w : Space k) :
    ⟪slot e r v, slot e t w⟫_ℂ = 0 := by sorry

theorem collected (e : Layout n k m) (u : Fin d → Bits m) (hu : Function.Injective u)
    (x : Fin d → Space k) :
    ‖collect e u x‖^2 = ∑ i, ‖x i‖^2 := by sorry

theorem branch_mass (e : Layout n k m) (u : Fin d → Bits m) (hu : Function.Injective u)
    (V : Circuit k) (x y : Fin d → Space k) :
    ‖run (place e V) (collect e u x) - collect e u y‖^2 =
      ∑ i, ‖run V (x i) - y i‖^2 := by sorry

theorem spectator_bound {x y : I → Fin d → Space k} {V : Circuit k} {ε : ℝ}
    (e : Layout n k m) (u : I → Fin d → Bits m)
    (hu : ∀ i, Function.Injective (u i)) (h : CircuitBound V x y ε) :
    let f := fun i => ‖run (place e V) (collect e (u i) (x i)) - collect e (u i) (y i)‖^2
    Summable f ∧ Real.sqrt (∑' i, f i) ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Ask
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate the request tape coherently. Repeated requested groups are retained through the first stable join. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def fee (k p : ℕ) := 2+4*(p+1)*k
def collect (n k p : ℕ) (X : DataBank) :=
  concatAt 2 firstPair
    (transfer (n+2) k (p+1) (Select.high p X) (lowKey n p X) (marker n p))
def requests (n p : ℕ) := sent (n+2) (p+1)
theorem live (h : Available n k (p+2) X) :
    Live n (fee k p) (collect n k p X) := by sorry

theorem ready (n k p : ℕ) : Available (n+fee k p) k (p+1) (requests n p) := by sorry

theorem read (hx : values v X (initial u)) (h : Runs n (fee k p) (collect n k p X) v) :
    FixedPair v n ∧ values v (requests n p) (codeQ (asks u)) := by sorry

theorem fee_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun z => fee (K z) (P z)) := by sorry

theorem collect_fast (hn : Fast L) (hk : Fast K) (hp : Fast P) (hx : BinaryBank F) :
    TableRows (fun z => collect (L z) (K z) (P z) (F z)) := by sorry

theorem requests_fast (hn : Fast L) (hp : Fast P) :
    BinaryBank (fun z => requests (L z) (P z)) := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Original Alphabet Active Keys Spectator Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Factor the serialized signals through one insertion of the retained spectator. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open Retained (front)
open ShuffleLift (slot slot_run slot_ket)
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime Computability
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open EffectiveLibraryBinary (nat_lt)
open scoped Classical InnerProductSpace
variable {k m n p d s : ℕ}

open ClockLift
open Interlock.Packet (attachAll)
open Port (span)
open Fan (Planes bytes)
variable {r c g B : ℕ}

theorem append_slot (e : Layout n k m) (a : Bits m) (x : Space k) (v : Bits s) :
    slot (appendLayout e s) a (slot (flat k s) v x) = slot (flat n s) v (slot e a x) := by sorry

theorem append_clean (e : Layout n k m) (a : Bits m) (x : Space k) (s : ℕ) :
    slot (appendLayout e s) a (clean _ s x) = clean _ s (slot e a x) := by sorry

def shellLayout (e : Layout n k m) (g r c s : ℕ) :=
  let u := bytes r (2*c)
  appendLayout (appendLayout (appendLayout (appendLayout
    (appendLayout e (g*u)) (g*(span c+u))) 1) (g*Cell.head r c)) s

theorem ladder (e : Layout n k m) (a : Bits m) (x : Space k) (v : Bits s) (p r : ℕ) :
    slot (appendLayout (appendLayout (appendLayout (appendLayout e s) p) 1) r) a
      (clean _ r (clean _ 1 (clean _ p (slot (flat k s) v x)))) =
    clean _ r (clean _ 1 (clean _ p (slot (flat n s) v (slot e a x)))) := by sorry

theorem shell_append (e : Layout (n+B*span c) (k+B*span c) m)
    (a : Bits m) (b : Fin g → Planes r (2*c)) (s : ℕ) (x : Space (k+B*span c)) :
    slot (shellLayout e g r c s) a (attachAll k B g r c s b x) =
      attachAll n B g r c s b (slot e a x) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Book Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The raw active word, stored keys and oscillator payloads drive one program for expansion and row queries. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def effort (m k p b : ℕ) := fee k p + issueCost m k p b + Select.time k m p
def atMark (n m k p b : ℕ) := n+fee k p+expandCost m k p b
def atSend (n m k p b : ℕ) := n+(fee k p+issueCost m k p b)
def runRows (n m k p b : ℕ) (A X Y : DataBank) :=
  let z := atMark n m k p b
  concatAt (fee k p+issueCost m k p b)
    (concatAt (fee k p) (collect n k p A)
      (issue (n+fee k p) m k p b X Y (requests n p)))
    (Select.rows (atSend n m k p b) k m p (flag z p) (requests n p) (chosenX z p b))

def half (m p b : ℕ) := size m p b + m*(p+2)
def bits (n m k p b : ℕ) :=
  let z := atMark n m k p b
  joinAt (size m p b) (packed m p b (flag z p) (chosenX z p b) (chosenY z p b))
    (interleave (p+2) (Select.answer (atSend n m k p b) k m p))
def output (e : PulseSparse.Frame p b m k) :=
  glue (size m p b) (exposed e) (words (Select.tag e))
def input (e : PulseSparse.Frame p b m k) :=
  glue (size m p b) (saved e) (fun _ => false)

theorem main (ht : ReadyRows n (p+1) b m X Y) (ha : Available n k (p+2) A) :
    Live n (effort m k p b) (runRows n m k p b A X Y) ∧
    SmallUniform.Accepts (n+effort m k p b) (half m p b) (bits n m k p b) := by sorry

set_option maxHeartbeats 800000 in
theorem run_value (ha : values v A (initial α.data.1)) (ht : RecordInputs v (stored (sheet α)).1 X Y)
    (h : Runs n (effort m k p b) (runRows n m k p b A X Y) v) :
    FixedPair v n ∧ Has v (bits n m k p b) (half m p b) (output (sheet α)) := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Program TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary addressing of the combined program, including all variable sparse row offsets. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

theorem effort_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => effort (M u) (K u) (P u) (W u)) := by sorry

theorem half_fast (hm : Fast M) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => half (M u) (P u) (W u)) := by sorry

theorem atMark_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => atMark (L u) (M u) (K u) (P u) (W u)) := by sorry

theorem atSend_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun u => atSend (L u) (M u) (K u) (P u) (W u)) := by sorry

theorem runRows_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W)
    (ha : BinaryBank F) (hx : BinaryBank G) (hy : BinaryBank H) :
    TableRows (fun u => runRows (L u) (M u) (K u) (P u) (W u) (F u) (G u) (H u)) := by sorry

theorem bits_fast (hn : Fast L) (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun u => bits (L u) (M u) (K u) (P u) (W u)) := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One contiguous masked word and one sparse register. The query tail starts clean. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def ports (k p : ℕ) := raw k (p+1) 0
def inputs (m k p b : ℕ) := ports k p + half m p b
def entry (p : ℕ) := wordAt 0 (p+2)
def names (k p : ℕ) := wordAt (ports k p) (p+1)
def dataAt (m k p b : ℕ) := wordAt (ports k p + m*(p+1)) b

theorem format (m k p b : ℕ) :
    let n := inputs m k p b
    ReadyRows n (p+1) b m (names k p) (dataAt m k p b) ∧
      Available n k (p+2) (entry p) := by sorry

theorem readTable {f : ℕ → Bool} {a : Bool} (h : ∀ i < inputs m k p b,
    v i = GroupFlat.front (ports k p) (half m p b) (words (initial u))
      (glue (size m p b) (imageBits t a) f) i) :
    RecordInputs v t (names k p) (dataAt m k p b) ∧ values v (entry p) (initial u) := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Layout Safe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both passes of the reversible setup obey the exact physical address limits. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

def opening (m k p b : ℕ) :=
  runRows (inputs m k p b) m k p b (entry p) (names k p) (dataAt m k p b)
def closing (m k p b : ℕ) :=
  release (inputs m k p b) m p b (names k p) (dataAt m k p b)
def openBits (m k p b : ℕ) :=
  let n := inputs m k p b
  buffer n (half m p b) (bits n m k p b)
def closeBits (m k p b : ℕ) :=
  let n := inputs m k p b
  buffer n (half m p b) (joinAt (size m p b)
    (packed m p b n (lastX (n+2) m p b b) (lastY (n+2) m p b b)) (fun _ => n))

theorem opening_valid (m k p b : ℕ) :
    Live (inputs m k p b) (effort m k p b) (opening m k p b) ∧
    Results (inputs m k p b) (half m p b) (effort m k p b) (openBits m k p b) := by sorry

theorem closing_valid (m k p b : ℕ) :
    Live (inputs m k p b) (releaseCost m p b) (closing m k p b) ∧
    Results (inputs m k p b) (half m p b) (releaseCost m p b) (closeBits m k p b) := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit sparse setup circuit controlled directly by the retained masked alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}
open PulseRoutePlace (relabel relabel_length)
def work (m k p b : ℕ) := effort m k p b + releaseCost m p b
abbrev room (m k p b : ℕ) :=
  GroupFlat.width (ports k p) (half m p b) (work m k p b)
def load (m k p b : ℕ) : Circuit (room m k p b) :=
  GroupFlat.device (s:=ports k p) (n:=half m p b) (opening_valid m k p b).1
    (opening_valid m k p b).2 (Nat.le_add_right _ _)
def erase (m k p b : ℕ) : Circuit (room m k p b) :=
  GroupFlat.device (s:=ports k p) (n:=half m p b) (closing_valid m k p b).1
    (closing_valid m k p b).2 (Nat.le_add_left _ _)
def circuit (m k p b : ℕ) :=
  load m k p b ++ relabel (GroupFlat.swap (ports k p) (half m p b) (work m k p b))
    (erase m k p b)

theorem gates (m k p b : ℕ) :
    (circuit m k p b).length ≤ 2*(12*work m k p b+(half m p b+1)) := by sorry

def basis (u : Initial p 0 k) (x y : ℕ → Bool) : Space (room m k p b) :=
  ket (GroupFlat.state (ports k p) (half m p b) (work m k p b) (words (initial u)) x y)
def start (α : State p b m k) := basis (m:=m) (b:=b) α.data.1 (input (sheet α)) (fun _ => false)
def finishState (α : State p b m k) := basis (m:=m) (b:=b) α.data.1 (fun _ => false) (output (sheet α))

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact forward and inverse support on arbitrary masked words, including overflow. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

theorem loaded (α : State p b m k) :
    run (load m k p b) (start α) =
      basis (m:=m) (b:=b) α.data.1 (input (sheet α)) (output (sheet α)) := by sorry

theorem erased (α : State p b m k) :
    run (erase m k p b) (basis (m:=m) (b:=b) α.data.1 (output (sheet α)) (input (sheet α))) =
      basis (m:=m) (b:=b) α.data.1 (output (sheet α)) (fun _ => false) := by sorry

theorem action (α : State p b m k) :
    run (circuit m k p b) (start α) = finishState α := by sorry

theorem coherent {I : Type*} [Fintype I] (y : I → State p b m k) (c : I → ℂ) :
    let U := circuit m k p b
    let x := ∑ i, c i • start (y i)
    let z := ∑ i, c i • finishState (y i)
    run U x = z ∧ run (dagger U) z = x := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end

-- Digital Pulse Edge TM Book Gate Offsets
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary register offsets and gate indices for the complete masked sparse setup. -/
set_option autoImplicit false
set_option maxHeartbeats 425000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Directory
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open PulseSparse (Table Row Requests)
open OriginalAlphabet
open OriginalAlphabet.GridPrinter (fadd fmul)
open RoutingRecord (Word)
open scoped Classical
variable {n m k p b a d w z i : ℕ} {X Y A B : DataBank}
variable {v : ℕ → Bool} {t : Table p b m}
variable {L M K P W D I J : ℕ → ℕ} {F G H : ℕ → DataBank}

variable {c : ℕ} {x y l r : ℕ → ℕ}
variable {C : ℕ → ℕ} {U V S T : ℕ → ℕ → ℕ}

open GroupWire (marker marker_ready marker_read marker_fast)
variable {f : ℕ → Bool} {R : ℕ → ℕ} {H' : ℕ → DataBank}

open RankScan (values)
open GroupQuery (recordBits)
variable {q : Requests p k}

open PulseSparse (stored opened blocked visible codeQ)
variable {e : PulseSparse.Frame p b m k}

open GroupFlat (buffer words glue values_in values_out available Has)
open NandCompiler (ket)

namespace Feed
open PulseSlot.Variable (Initial)
open PulseSlot.Variable.Flex (State sheet asks)
open PulseSlot.Variable.Physical.Masked.Link (group group_value source mask_source)
open PulseRoute (mask)
open GroupQuery (transfer transfer_live transfer_ready transfer_runs transfer_fast sent sent_fast)
open Unpack (symbol raw)
variable {u : Initial p 0 k} {α : State p b m k}

theorem ports_fast (hk : Fast K) (hp : Fast P) :
    Fast (fun z => ports (K z) (P z)) := by sorry

theorem inputs_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => inputs (M z) (K z) (P z) (W z)) := by sorry

theorem work_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => work (M z) (K z) (P z) (W z)) := by sorry

theorem room_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    Fast (fun z => room (M z) (K z) (P z) (W z)) := by sorry

theorem offsets (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    BinaryBank (fun z => names (K z) (P z)) ∧
    BinaryBank (fun z => dataAt (M z) (K z) (P z) (W z)) ∧
    BinaryBank (fun z => entry (P z)) := by sorry

theorem opening_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableRows (fun z => opening (M z) (K z) (P z) (W z)) := by sorry

theorem closing_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableRows (fun z => closing (M z) (K z) (P z) (W z)) := by sorry

theorem opened_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun z => openBits (M z) (K z) (P z) (W z)) := by sorry

set_option maxHeartbeats 800000 in
theorem closed_fast (hm : Fast M) (hk : Fast K) (hp : Fast P) (hb : Fast W) :
    TableBits (fun z => closeBits (M z) (K z) (P z) (W z)) := by sorry

end Feed

end FourierSchur.DigitalPulse.Edge.Directory

end
end
