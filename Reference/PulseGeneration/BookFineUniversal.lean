import Reference.PulseGeneration.BookFineLevel

-- Digital Pulse Edge TM Book Fine Universal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.2 for either word and every group dimension on its pulse coordinate basis. Gates are generated from the binary level and size data. -/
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

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}

theorem algorithm7_2 (hk : k ≤ K) (hl₁ : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j))
    (he : (b:ℝ) ≤ Real.exp (C*j)) (hq' : (q:ℝ) ≤ Real.exp (C*j))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (side a m : Bool)
    (hy : ∀ i, (y i).1 = side) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits (tune A C+C+1) C j)) (t i) (x i)) :
    if side then
      let d := Arithmetic.digits (tune A C+C+1) C j
      let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
      let V := full l k K p w q d hb a m m
      let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
      let z := fun i => ((op i).groupH k l).U (t i) (x i)
      let src := fun i => sampleRight K b q d (extra hb d) (H i) m (x i)
      let out := fun i => sampleRight K b q d (extra hb d) (H i) m (z i)
      let η := Real.exp (-A*j)
      let ef := fun i => ‖run V (src i) - out i‖^2
      let er := fun i => ‖run (dagger V) (out i) - src i‖^2
      Compiled l k K p w q j hb a m A C ∧
        (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η)
    else
      let d := Arithmetic.digits (tune A C+C+1) C j
      let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
      let V := full k l K p w q d hb a m m
      let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
      let z := fun i => ((op i).groupH k l).U (t i) (x i)
      let src := fun i => sampleLeft K b q d (extra hb d) (H i) m (x i)
      let out := fun i => sampleLeft K b q d (extra hb d) (H i) m (z i)
      let η := Real.exp (-A*j)
      let ef := fun i => ‖run V (src i) - out i‖^2
      let er := fun i => ‖run (dagger V) (out i) - src i‖^2
      Compiled k l K p w q j hb a m A C ∧
        (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Billed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every recorded call can be removed from the ordinary gate count. The same list of group dimensions pays for the inverse. -/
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

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}

open PulseSlot.Visit (parts parts_weight)
open QueryPhysical (Billed squares)

theorem receipt {o n d : ℕ} {F : Circuit o} {V : Circuit n}
    (h : SparseFees.Recorded F V b m d) :
    let charges := List.replicate m b
    charges.length = m ∧ squares charges = m*b^2 ∧ (∀ c ∈ charges, c = b) ∧
      ∃ t ≤ d, V.length = t+m*F.length ∧ (dagger V).length = t+m*F.length ∧
      Billed (parts F b 0) V t charges ∧ Billed (parts F b 0) (dagger V) t charges := by sorry

theorem billed {hb : 2 ≤ b} {a m : Bool} (h : Compiled k l K p w q j hb a m A C) :
    let d := Arithmetic.digits (tune A C+C+1) C j
    let V := full k l K p w q d hb a m m
    let F := ctrl hb d
    let charges := List.replicate (2^p*q) b
    charges.length = 2^p*q ∧ squares charges = 2^p*q*b^2 ∧ (∀ c ∈ charges, c = b) ∧
      ∃ t ≤ expense k K p w b d a, V.length = t+(2^p*q)*F.length ∧
      (dagger V).length = t+(2^p*q)*F.length ∧
      Billed (parts F b 0) V t charges ∧ Billed (parts F b 0) (dagger V) t charges := by sorry

open Directory.Connect.Clock.Wave.Basis.Wide (upkeepAt)
open Directory.Connect.Clock (branch)

theorem sparse_billed (k p q d : ℕ) (y : PulseChoice) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    let V := Directory.Connect.Clock.Wave.Basis.Wide.device k p q d y hb hm
    let F := branch (Deploy.room hb d) (Deploy.table hb d)
    let charges := List.replicate (m*q) b
    charges.length = m*q ∧ squares charges = m*q*b^2 ∧ (∀ c ∈ charges, c = b) ∧
      ∃ t ≤ upkeepAt m k p b q d y, V.length = t+(m*q)*F.length ∧
      (dagger V).length = t+(m*q)*F.length ∧
      Billed (parts F b 0) V t charges ∧ Billed (parts F b 0) (dagger V) t charges := by sorry

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Graph
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coordinate change on arbitrary stored pulse coordinates, with both Cartesian graph norms charged on the incoming and outgoing state. -/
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

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}

open PulseGrid (qPhysical)
open PulseCoordinate (Axis)

set_option synthInstance.maxSize 970
set_option maxHeartbeats 1250000

def weight (x : W k l g r) :=
  ∑ μ : Axis g r, (‖x‖ + ‖qPhysical k l false μ x‖ + ‖qPhysical k l true μ x‖)

theorem weight_nonneg (x : W k l g r) : 0 ≤ weight x := by sorry

theorem physical_loss (hd : 2 ≤ d) (u m : Bool) (x : W k l g r) :
    loss (2*d) u m x ≤ 12 * Grid.spacing (2^(2*d)) * weight x := by sorry

theorem physical_estimate (hd : 2 ≤ d) (u m : Bool) (x z : W k l g r) (hδ : 0 ≤ δ) :
    0 ≤ estimate (2*d) δ u m x z ∧
    estimate (2*d) δ u m x z ≤ (weight x + weight z)*(12 * Grid.spacing (2^(2*d))) + ‖x‖*δ := by sorry

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Graph Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reference summation of both coordinate changes and the grouped pulse, with the same exponential accuracy. -/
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

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}

theorem scalar_sum {I : Type v} {x y z : I → ℝ} {a b : ℝ}
    (hx : Summable (fun i => (x i)^2)) (hy : Summable (fun i => (y i)^2))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx₀ : ∀ i, 0 ≤ x i) (hy₀ : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ x i*a + y i*b) :
    √(∑' i, (z i)^2) ≤ √(∑' i, (x i)^2)*a + √(∑' i, (y i)^2)*b := by sorry

theorem physical_scale (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j)) {x : ℝ} (hx : x ≤ Real.exp (C*j)) :
    let d := Arithmetic.digits (tune A C+C+1) C j
    x*(12 * Grid.spacing (2^(2*d))) + ((2^p:ℕ):ℝ) * Real.exp (-(tune A C+C+1)*j) ≤
      Real.exp (-A*j) := by sorry

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Graph Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An explicit weighted graph norm bound allows entry and exit storage in either coordinate basis. -/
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

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}

def GraphBound {I : Type v} (x z : I → W k l g r) (R : ℝ) :=
  Summable (fun i => (weight (x i) + weight (z i))^2) ∧
    √(∑' i, (weight (x i) + weight (z i))^2) ≤ R

theorem calibrated {I : Type v} {x z : I → W k l g r} (u m : Bool)
    (hx : HasSum (fun i => ‖x i‖^2) 1)
    (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j)) (hz : GraphBound x z (Real.exp (C*j))) :
    let d := Arithmetic.digits (tune A C+C+1) C j
    let δ := ((2^p:ℕ):ℝ) * Real.exp (-(tune A C+C+1)*j)
    √(∑' i, (estimate (2*d) δ u m (x i) (z i))^2) ≤ Real.exp (-A*j) := by sorry

def CompiledAt (k l K p w q j : ℕ) (hb : 2 ≤ b) (a u m : Bool) (A C : ℝ) :=
  let d := Arithmetic.digits (tune A C+C+1) C j
  let z := BinaryKey.key k l K p w b q j a u m
  let V := full k l K p w q d hb a u m
  d = slope A C * j ∧ Fast (size A C) ∧ Uniform parameters _ (gates A C) ∧
    Uniform parameters _ (fun i => dagger (gates A C i)) ∧
    size A C z = area k l K p w q d hb ∧ HEq (gates A C z) V ∧
    HEq (dagger (gates A C z)) (dagger V) ∧ Issued k l K p w q d hb a u m

theorem compile_at (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (k l K : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (p : ℕ) (a u m : Bool) (h : Issued k l K p w q (Arithmetic.digits (tune A C+C+1) C j) hb a u m) :
    CompiledAt k l K p w q j hb a u m A C := by sorry

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Graph Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! First-word pulse stored in an arbitrary fixed Cartesian basis, with both physical basis changes and their adjoints. -/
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

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}
theorem changeLeft (hk : k ≤ K) (hl₁ : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j))
    (he : (b:ℝ) ≤ Real.exp (C*j)) (hq' : (q:ℝ) ≤ Real.exp (C*j))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a u m : Bool)
    (hy : ∀ i, (y i).1 = false) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits (tune A C+C+1) C j)) (t i) (x i))
    (hz : u = m ∨ GraphBound x (fun i => ((chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).groupH k l).U (t i) (x i))
      (Real.exp (C*j))) :
    let d := Arithmetic.digits (tune A C+C+1) C j
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := full k l K p w q d hb a u m
    let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
    let z := fun i => ((op i).groupH k l).U (t i) (x i)
    let src := fun i => sampleLeft K b q d (extra hb d) (H i) u (x i)
    let out := fun i => sampleLeft K b q d (extra hb d) (H i) u (z i)
    let η := Real.exp (-A*j)
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    CompiledAt k l K p w q j hb a u m A C ∧
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Graph Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Second-word pulse stored in an arbitrary fixed Cartesian basis, with both physical basis changes and their adjoints. -/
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

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}
theorem changeRight (hk : k ≤ K) (hl₁ : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j))
    (he : (b:ℝ) ≤ Real.exp (C*j)) (hq' : (q:ℝ) ≤ Real.exp (C*j))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a u m : Bool)
    (hy : ∀ i, (y i).1 = true) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits (tune A C+C+1) C j)) (t i) (x i))
    (hz : u = m ∨ GraphBound x (fun i => ((chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).groupH k l).U (t i) (x i))
      (Real.exp (C*j))) :
    let d := Arithmetic.digits (tune A C+C+1) C j
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := full l k K p w q d hb a u m
    let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
    let z := fun i => ((op i).groupH k l).U (t i) (x i)
    let src := fun i => sampleRight K b q d (extra hb d) (H i) u (x i)
    let out := fun i => sampleRight K b q d (extra hb d) (H i) u (z i)
    let η := Real.exp (-A*j)
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    CompiledAt l k K p w q j hb a u m A C ∧
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Book Fine Graph Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.2 in a fixed external coordinate basis. Matching bases require only the group promise. A change of basis uses the stated Cartesian graph bound. -/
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

open scoped Real
universe v

open Directory.Connect.Clock.Wave.Basis.Wide (slope tune covered depth_ge aligned threshold threshold_valid)
namespace Level
variable {j : ℕ}

theorem algorithm7_2_at (hk : k ≤ K) (hl₁ : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hj : Directory.Connect.Clock.Wave.Basis.Wide.threshold A C ≤ j)
    (hg : ((2^p:ℕ):ℝ) ≤ Real.exp (C*j))
    (he : (b:ℝ) ≤ Real.exp (C*j)) (hq' : (q:ℝ) ≤ Real.exp (C*j))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (side a u m : Bool)
    (hy : ∀ i, (y i).1 = side) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : HasSum (fun i => ‖x i‖^2) 1)
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits (tune A C+C+1) C j)) (t i) (x i))
    (hz : u = m ∨ GraphBound x (fun i => ((chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).groupH k l).U (t i) (x i))
      (Real.exp (C*j))) :
    if side then
      let d := Arithmetic.digits (tune A C+C+1) C j
      let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
      let V := full l k K p w q d hb a u m
      let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
      let z := fun i => ((op i).groupH k l).U (t i) (x i)
      let src := fun i => sampleRight K b q d (extra hb d) (H i) u (x i)
      let out := fun i => sampleRight K b q d (extra hb d) (H i) u (z i)
      let η := Real.exp (-A*j)
      let ef := fun i => ‖run V (src i) - out i‖^2
      let er := fun i => ‖run (dagger V) (out i) - src i‖^2
      CompiledAt l k K p w q j hb a u m A C ∧
        (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η)
    else
      let d := Arithmetic.digits (tune A C+C+1) C j
      let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
      let V := full k l K p w q d hb a u m
      let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
      let z := fun i => ((op i).groupH k l).U (t i) (x i)
      let src := fun i => sampleLeft K b q d (extra hb d) (H i) u (x i)
      let out := fun i => sampleLeft K b q d (extra hb d) (H i) u (z i)
      let η := Real.exp (-A*j)
      let ef := fun i => ‖run V (src i) - out i‖^2
      let er := fun i => ‖run (dagger V) (out i) - src i‖^2
      CompiledAt k l K p w q j hb a u m A C ∧
        (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Level
end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
