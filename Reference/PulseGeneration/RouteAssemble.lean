import Reference.PulseGeneration.RouteStandalone
import Reference.PulseGeneration.EdgePhysical
import Reference.AlphabetCircuits.GridRequestTM

-- Digital Pulse Edge TM Route Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single printer for the basis change, internal request initialization, processing, and the two inverse passes. -/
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

namespace Ma
open Unpack (raw axis plain)
open PulseAddress.Bank (bank run_bank length_bank)
open PulseRoutePlace (transport_apply relabel_length)
open HighestWeight (powerMatrix powerMatrix_one)
open PulseGrid (average letter_width letter_chosen letter_length)

open SmallUniform (widen widen_run widen_length widen_uniform)
open Unpack (lower_bound)
variable {B : ℕ}
open PulseCoordinate (basisMap)

variable {S T J P R B' Q D H' G' N' : ℕ → ℕ} {A₀ : ℕ → Bool}

def outer (s k g p w B n : ℕ) (a : Bool) (U : Circuit (s+Unpack.bank k g p w B n)) :=
  let f := front k p w s g B n a
  f ++ Unpack.shell s k g p w B n U ++ dagger f

theorem compiled (hs : Fast H') (hk : Fast S) (hg : Fast G') (hp : Fast P)
    (hw : Fast R) (hb : Fast B') (hn : Fast N') (ha : Fast A₀) (h : ∀ z, 1 ≤ G' z)
    {U : ∀ z, Circuit (H' z+Unpack.bank (S z) (G' z) (P z) (R z) (B' z) (N' z))}
    (hu : Uniform parameters _ U) :
    let width := fun z => H' z+Unpack.bank (S z) (G' z) (P z) (R z) (B' z) (N' z)
    let V := fun z => outer (H' z) (S z) (G' z) (P z) (R z) (B' z) (N' z) (A₀ z) (U z)
    Fast width ∧ Uniform parameters width V ∧
      Uniform parameters width (fun z => dagger (V z)) := by sorry

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Generated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation of the actual two-sided pulse on the original source. -/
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

namespace Ma
open Unpack (raw axis plain)
open PulseAddress.Bank (bank run_bank length_bank)
open PulseRoutePlace (transport_apply relabel_length)
open HighestWeight (powerMatrix powerMatrix_one)
open PulseGrid (average letter_width letter_chosen letter_length)

open SmallUniform (widen widen_run widen_length widen_uniform)
open Unpack (lower_bound)
variable {B : ℕ}
open PulseCoordinate (basisMap)

variable {S T J P R B' Q D H' G' N' : ℕ → ℕ} {A₀ : ℕ → Bool}

theorem uniform (hk : Fast S) (hl : Fast T) (hK : Fast J)
    (hp : Fast P) (hw : Fast R) (hg : Fast (fun z => 2^P z)) (hr : Fast (fun z => 2^R z))
    (hB : Fast B') (hb : ∀ z, 2 ≤ B' z) (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hd : Fast D)
    (ha : Fast A₀) :
    let width := fun z => area (S z) (T z) (J z) (P z) (R z) (Q z) (D z) (hb z)
    let V := fun z => pulse (S z) (T z) (J z) (P z) (R z) (Q z) (D z) (hb z) (A₀ z)
    Fast width ∧ Uniform parameters width V ∧
      Uniform parameters width (fun z => dagger (V z)) := by sorry

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An ordinary binary key for the full physical circuit and the reverse gate stream. -/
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

namespace Ma
open Unpack (raw axis plain)
open PulseAddress.Bank (bank run_bank length_bank)
open PulseRoutePlace (transport_apply relabel_length)
open HighestWeight (powerMatrix powerMatrix_one)
open PulseGrid (average letter_width letter_chosen letter_length)

open SmallUniform (widen widen_run widen_length widen_uniform)
open Unpack (lower_bound)
variable {B : ℕ}
open PulseCoordinate (basisMap)

variable {S T J P R B' Q D H' G' N' : ℕ → ℕ} {A₀ : ℕ → Bool}

namespace BinaryKey
open Echo.Explicit.Request (groups bound boundS boundU rank dim)
open A2TM

def key (k l K p w b q d : ℕ) (a : Bool) :=
  Nat.pair (Standalone.key k l K p w b q d) a.toNat
def select (z : ℕ) := decide (z.unpair.2 = 1)
def width (z : ℕ) := Standalone.width z.unpair.1
def program (z : ℕ) : Circuit (width z) :=
  let t := z.unpair.1
  pulse (boundS t) (boundU t) (bound t) (Standalone.P t) (Standalone.R t)
    (Echo.Explicit.Request.repeats t) (Echo.Explicit.Request.depth t)
    (Echo.Explicit.Request.positive t) (select z)

theorem printed :
    Fast width ∧ Uniform parameters width program ∧
      Uniform parameters width (fun z => dagger (program z)) := by sorry

theorem identifies (k l K : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (p : ℕ) (a : Bool) :
    let z := key k l K p w b q d a
    width z = area k l K p w q d hb ∧
    HEq (program z) (pulse k l K p w q d hb a) ∧
    HEq (dagger (program z)) (dagger (pulse k l K p w q d hb a)) := by sorry

end BinaryKey

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Routing Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit sorting and arithmetic bill, separated from all repetitions of the selected tensor processor. -/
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

namespace Ma
open Unpack (raw axis plain)
open PulseAddress.Bank (bank run_bank length_bank)
open PulseRoutePlace (transport_apply relabel_length)
open HighestWeight (powerMatrix powerMatrix_one)
open PulseGrid (average letter_width letter_chosen letter_length)

open SmallUniform (widen widen_run widen_length widen_uniform)
open Unpack (lower_bound)
variable {B : ℕ}
open PulseCoordinate (basisMap)

variable {S T J P R B' Q D H' G' N' : ℕ → ℕ} {A₀ : ℕ → Bool}
open Binary.Requests (loader index)

def rowBill (k g K w b d : ℕ) :=
  let r := 2^w
  let u := 2^(w+1)
  let a := 2^widthN (k+g)
  PulseSlot.fullPrice K a u r b (2*d) (ticks d) +
    2*SmallCycleControl.price (K+b^2) +
    2*Arithmetic.stageLoad r b (2*d) (ticks d) (Arithmetic.work d) + 2*head r d

def routeBill (k g K p w b d : ℕ) :=
  2*(2*(12*GroupFlat.scratch k g p w (b^2)+(GroupFlat.half k g w (b^2)+1))) +
    (2*(g*(face d+bytes (2^w) (2*d))) + g*rowBill k g K w b d)

theorem rowBounded (k g K : ℕ) (hr : 2*2^w ≤ b) (hq : 0 < q) (hd : 0 < d) :
    let r := 2^w
    let a := 2^widthN (k+g)
    let u := 2^(w+1)
    2*(RowMove.Loader.circuit K a u r b (2*d) (ticks d)).length +
      2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
      2*(loader coeff (index r b q d)).length + 2*head r d ≤ rowBill k g K w b d := by sorry

theorem routeBounded (k g K p : ℕ) (hr : 2*2^w ≤ b) (hq : 0 < q) (hd : 0 < d) :
    charge k g K p w b q d ≤ routeBill k g K p w b d := by sorry

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full binary source overhead, exact tensor calls, and the direct tensor routine’s unconditional elementary gate bound. -/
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

namespace Ma
open Unpack (raw axis plain)
open PulseAddress.Bank (bank run_bank length_bank)
open PulseRoutePlace (transport_apply relabel_length)
open HighestWeight (powerMatrix powerMatrix_one)
open PulseGrid (average letter_width letter_chosen letter_length)

open SmallUniform (widen widen_run widen_length widen_uniform)
open Unpack (lower_bound)
variable {B : ℕ}
open PulseCoordinate (basisMap)

variable {S T J P R B' Q D H' G' N' : ℕ → ℕ} {A₀ : ℕ → Bool}
open Binary.Requests (loader index)

def budget (k K p w b d : ℕ) (a : Bool) :=
  2*(k*(if a then p else 1)) + 4*Unpack.used k (2^p) p w + routeBill k (2^p) K p w b d

theorem counted (k l K p w q d : ℕ) (hb : 2 ≤ b) (a : Bool) :
    let V := pulse k l K p w q d hb a
    let F := Deploy.table hb d
    Trace (ctrl hb d) V (2^p*q) ∧ Trace (dagger (ctrl hb d)) (dagger V) (2^p*q) ∧
    Trace (dagger F) V (2^p*q) ∧ Trace F (dagger V) (2^p*q) ∧
    Trace (Echo.Local.selected F) V (2^p*q) ∧
    Trace (dagger (Echo.Local.selected F)) (dagger V) (2^p*q) := by sorry

theorem price (k l K p : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b)
    (hq : 0 < q) (hd : 0 < d) (a : Bool) :
    (pulse k l K p w q d hb a).length ≤ budget k K p w b d a + 2^p*q*(ctrl hb d).length := by sorry

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both directions use the same total number of gates, with gq distinct marked occurrences. The polynomial bound includes all controls. -/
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

namespace Ma
open Unpack (raw axis plain)
open PulseAddress.Bank (bank run_bank length_bank)
open PulseRoutePlace (transport_apply relabel_length)
open HighestWeight (powerMatrix powerMatrix_one)
open PulseGrid (average letter_width letter_chosen letter_length)

open SmallUniform (widen widen_run widen_length widen_uniform)
open Unpack (lower_bound)
variable {B : ℕ}
open PulseCoordinate (basisMap)

variable {S T J P R B' Q D H' G' N' : ℕ → ℕ} {A₀ : ℕ → Bool}
open Binary.Requests (loader index)

def allowance (k K p w b q d : ℕ) (a : Bool) :=
  budget k K p w b d a + 2^p*q*(30*(64000000000000*b^5*d^3))

theorem charged (k l K p : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b)
    (hq : 0 < q) (hd : 0 < d) (hd' : b ≤ 2^d) (a : Bool) :
    let V := pulse k l K p w q d hb a
    (∃ u ≤ budget k K p w b d a, V.length = u+2^p*q*(ctrl hb d).length) ∧
      V.length ≤ budget k K p w b d a + 2^p*q*(30*(Deploy.table hb d).length) ∧
      V.length ≤ allowance k K p w b q d a ∧ (dagger V).length = V.length := by sorry

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Reference Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One common circuit for arbitrary square-summable left inputs and varying reference-labelled times, duality and quadrature. -/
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

namespace Ma
open Unpack (raw axis plain)
open PulseAddress.Bank (bank run_bank length_bank)
open PulseRoutePlace (transport_apply relabel_length)
open HighestWeight (powerMatrix powerMatrix_one)
open PulseGrid (average letter_width letter_chosen letter_length)

open SmallUniform (widen widen_run widen_length widen_uniform)
open Unpack (lower_bound)
variable {B : ℕ}
open PulseCoordinate (basisMap)

variable {S T J P R B' Q D H' G' N' : ℕ → ℕ} {A₀ : ℕ → Bool}
open Binary.Requests (loader index)
open scoped Real
universe v

def encodeLeft (K q d : ℕ) (hb : 2 ≤ b) (dual : Bool) (y : PulseChoice) (t : ℝ)
    (x : W k l (2^p) (2^w)) : Space (area k l K p w q d hb) :=
  let op := chosen (2^w) ⟨p,rfl⟩ dual y
  let v := PulseSlot.header dual y (clockWord (ticks d) t)
  input K b q (extra hb d) v (dataLeft (2*d) op.momentum x)

theorem referenceLeft (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a : Bool)
    (hy : ∀ i, (y i).1 = false) (ha : ∀ i, (y i).2.1 = a) (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : Summable (fun i => ‖x i‖^2))
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits A C L)) (t i) (x i)) :
    let d := Arithmetic.digits A C L
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := pulse k l K p w q d hb a
    let src := fun i => encodeLeft K q d hb (dual i) (y i) (t i) (x i)
    let out := fun i => encodeLeft K q d hb (dual i) (y i) (t i) (((op i).groupH k l).U (t i) (x i))
    let η := √(∑' i, ‖x i‖^2) * (((2^p:ℕ):ℝ)*Real.exp (-A*L))
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Reference Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One common circuit for arbitrary square-summable right inputs and varying reference-labelled times, duality and quadrature. -/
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

namespace Ma
open Unpack (raw axis plain)
open PulseAddress.Bank (bank run_bank length_bank)
open PulseRoutePlace (transport_apply relabel_length)
open HighestWeight (powerMatrix powerMatrix_one)
open PulseGrid (average letter_width letter_chosen letter_length)

open SmallUniform (widen widen_run widen_length widen_uniform)
open Unpack (lower_bound)
variable {B : ℕ}
open PulseCoordinate (basisMap)

variable {S T J P R B' Q D H' G' N' : ℕ → ℕ} {A₀ : ℕ → Bool}
open Binary.Requests (loader index)
open scoped Real
universe v

def encodeRight (K q d : ℕ) (hb : 2 ≤ b) (dual : Bool) (y : PulseChoice) (t : ℝ)
    (x : W k l (2^p) (2^w)) : Space (area l k K p w q d hb) :=
  let op := chosen (2^w) ⟨p,rfl⟩ dual y
  let v := PulseSlot.header dual y (clockWord (ticks d) t)
  input K b q (extra hb d) v (dataRight (2*d) op.momentum x)

theorem referenceRight (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a : Bool)
    (hy : ∀ i, (y i).1 = true) (ha : ∀ i, (y i).2.1 = a) (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : Summable (fun i => ‖x i‖^2))
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits A C L)) (t i) (x i)) :
    let d := Arithmetic.digits A C L
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := pulse l k K p w q d hb a
    let src := fun i => encodeRight K q d hb (dual i) (y i) (t i) (x i)
    let out := fun i => encodeRight K q d hb (dual i) (y i) (t i) (((op i).groupH k l).U (t i) (x i))
    let η := √(∑' i, ‖x i‖^2) * (((2^p:ℕ):ℝ)*Real.exp (-A*L))
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Axis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The axis index of each retained oscillator register, in group, array, component, row and column order. -/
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

abbrev block (r : ℕ) := 2*(2*(r*r))
abbrev dim (g r : ℕ) := g*block r

def shuffle (g r : ℕ) : Fin g × (Bool × Board.Site r) ≃ Axis g r where
  toFun x := ((x.2.1,x.1,x.2.2.2),x.2.2.1)
  invFun y := (y.1.2.1,y.1.1,y.2,y.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def index (g r : ℕ) : Fin (dim g r) ≃ Axis g r :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl _) (signalOrder r).symm).trans (shuffle g r))

theorem position (a : Fin g) (s : Fin (block r)) :
    index g r (finProdFinEquiv (a,s)) = shuffle g r (a,(signalOrder r).symm s) := by sorry

theorem planeWidth (g r κ : ℕ) : dim g r*κ = g*bytes r κ := by sorry

theorem fetch (z : Axis g r → ZMod (2^κ)) (a : Fin g) (s : Fin (block r)) (i : Fin κ) :
    arrays (samples z) a (finCongr (controlsWidth r κ) (finProdFinEquiv (s,i))) =
      BitCircuit.code ((toMod κ).symm (z (index g r (finProdFinEquiv (a,s))))) i := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Packing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical matrix-control bit array is the actual ordered grid encoding. -/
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

def layout (g r κ : ℕ) : Fin (gridBits g r κ) ≃ Fin (g*bytes r κ) :=
  (GridPrinter.rename (index g r) κ).trans (finCongr (planeWidth g r κ))

theorem plane (z : Axis g r → ZMod (2^κ)) :
    gridCode z ∘ (layout g r κ).symm = bundle (arrays (samples z)) := by sorry

theorem packed (z : Axis g r → ZMod (2^κ)) :
    transport (layout g r κ) (ket (gridCode z)) = ket (bundle (arrays (samples z))) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Centered transforms and inverses on the exact matrix-control registers, with no register permutation circuit. -/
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

def axesOrder (g r : ℕ) := GridPrinter.order (index g r)
theorem all_axes (g r : ℕ) :
    (axesOrder g r).Nodup ∧ (axesOrder g r).toFinset = Finset.univ := by sorry

def forward (g r κ : ℕ) : Circuit (g*bytes r κ) :=
  PulseRoutePlace.relabel (finCongr (planeWidth g r κ)) (GridPrinter.bank (dim g r) κ)

def change (g r c : ℕ) (u v : Bool) : Circuit (g*bytes r (2*c)) :=
  if u = v then [] else if v then forward g r (2*c) else dagger (forward g r (2*c))

def standard (g r κ : ℕ) (u v : Bool) :=
  let F := gridSequence κ (axesOrder g r)
  if u = v then [] else if v then F else dagger F

theorem forward_run (x : Space (gridBits g r κ)) :
    run (forward g r κ) (transport (layout g r κ) x) =
      transport (layout g r κ) (run (gridSequence κ (axesOrder g r)) x) := by sorry

theorem changing (u v : Bool) (x : Space (gridBits g r (2*c))) :
    run (change g r c u v) (transport (layout g r (2*c)) x) =
      transport (layout g r (2*c)) (run (standard g r (2*c) u v) x) := by sorry

theorem cost (g r c : ℕ) (u v : Bool) :
    (change g r c u v).length ≤ dim g r * ((2*c)^2+3*(2*c)+2) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary printer for the two retained bases, including time-varying basis choices. -/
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

theorem cast_id {n m : ℕ} (h : n = m) (C : Circuit n) :
    HEq C (PulseRoutePlace.relabel (finCongr h) C) := by sorry

def key (g r c : ℕ) := Nat.pair (2*c-1) (Nat.pair (dim g r-2) 0)

theorem sizes (hg : 0 < g) (hr : 0 < r) (hc : 0 < c) :
    GridPrinter.count (key g r c)+2 = dim g r ∧ GridPrinter.bits (key g r c) = 2*c := by sorry

theorem dim_fast (hg : Fast G) (hr : Fast R) : Fast (fun z => dim (G z) (R z)) := by sorry

theorem generated (hg : Fast G) (hr : Fast R) (hc : Fast D)
    (hg₀ : ∀ z, 0 < G z) (hr₀ : ∀ z, 0 < R z) (hc₀ : ∀ z, 0 < D z) :
    Uniform parameters (fun z => G z*bytes (R z) (2*D z))
      (fun z => forward (G z) (R z) (2*D z)) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
