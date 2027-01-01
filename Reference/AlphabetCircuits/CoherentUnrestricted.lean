import Reference.AlphabetCircuits.CoherentBound
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.PulseGeneration.Flag

-- Original Alphabet Coherent Unrestricted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physically emitted calls also act on arbitrary reference states.
Overflow and out-of-range cells are charged by their actual leaked norms,
without presupposing a promised input. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Dispatch.Coordinate (installed Records Maps sampleLeft estimate)
open Interlock.Packet (Two attachAll)

def clipped (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (v : Signal z) :=
  groupedPulse (population false z) (population true z) (op A C a dual z i) (capacity z)
    (time A C a dual z i θ t) v

def leakage (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (hL : 240 ≤ Fan.Request.level z) (v : Signal z) :=
  ((2^groupBits z:ℕ):ℝ) * rowBound (population false z) (population true z)
    (r:=2^localBits z) (g:=2^groupBits z) (Request.room z hL) (op A C a dual z i)
    (Request.rounds z) (frac (2*depth A a z) (ticks (depth A a z))) (time A C a dual z i θ t)
    (Request.error A a z) v

theorem at_register (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (Y : Signal z → Amplitudes A a side z)
    (h : ∀ v, run (Dynamic.rotate A C a dual side z i)
        (encode A C a dual z θ t u hL he (op A C a dual z i).momentum v) =
      joint (scan (Y v)) (vector A C a dual side z θ t u hL he))
    (v w : Signal z) (δ : ℝ)
    (hv : loss (A:=A) (C:=C) (a:=a) (dual:=dual) (z:=z)
        (Dynamic.onSide coeff A C a dual side z i) side θ t u hL he
        (Y v) (Y w) ≤ δ) :
    let E := encode A C a dual z θ t u hL he (op A C a dual z i).momentum
    Two (Interlock.close (Dynamic.rotate A C a dual side z i)
      (Dynamic.onSide coeff A C a dual side z i)) (E v) (E w)
      δ := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Second
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! End-to-end second-word accuracy of the installed local routine and of its adjoint. -/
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

theorem implementRight (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {T : Circuit N} (hs : Valid hb (digits A C L) T (Real.exp (-(A+1+C+2)*L)))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1)
    (u : Bool) (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y)
      q (Deploy.fractionAt (Arithmetic.digits A C L)) t v) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let v' := (op.groupH k l).U t v
    let V := circuit l k K p w b q d T y.2.1 u op.momentum
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := sampleRight K b q d (N+N) E u v
    let z := sampleRight K b q d (N+N) E u v'
    let ε := loss (2*d) u op.momentum v + ‖v‖ * (((2^p:ℕ):ℝ) * Real.exp (-A*L)) +
      loss (2*d) u op.momentum v'
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Super
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exposing the full masked register before and after the simultaneous batch. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

def super (b q N : ℕ) (v : Header (ticks c)) (X : GridAmplitudes k l p w (2*c)) :=
  ∑ z, ∑ x, X z x •
    Dispatch.source K b q N (slots (allGroups p)) (word A₀ x) (heldPair A₀ A₁ x) v (samples z)

theorem scanned (b q : ℕ) (hg : 1 ≤ 2^p)
    (v : Header (ticks c)) (X : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    let E := Dispatch.expose K K (p+1) w b q c (width (Pair p w K)) N hg
    let C := Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) hg F
    let x := super A₀ A₁ b q N v X
    run E x = grid A₀ A₁ b q N (allGroups p) v X [] ∧
      run E (run C x) = grid A₀ A₁ b q N (allGroups p) v X (applied K K (2^p) w b q c F) := by sorry

theorem complete_rows (b q : ℕ) (v : Header (ticks c)) (X : GridAmplitudes k l p w (2*c))
    (F : Circuit (N+1)) :
    grid A₀ A₁ b q N (allGroups p) v X
      (PulseGrid.chain (fun i : Word p => atRow K K w b q c i F) Finset.univ.toList) =
      grid A₀ A₁ b q N (allGroups p) v X (applied K K (2^p) w b q c F) := by sorry

theorem measured (b q : ℕ) (hg : 1 ≤ 2^p)
    (v : Header (ticks c)) (X Y : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    let C := Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) hg F
    let x := super A₀ A₁ b q N v X
    let y := super A₀ A₁ b q N v Y
    let R := PulseGrid.chain (fun i : Word p => atRow K K w b q c i F) Finset.univ.toList
    let d := ‖grid A₀ A₁ b q N (allGroups p) v X R - grid A₀ A₁ b q N (allGroups p) v Y []‖
    ‖run C x - y‖ = d ∧ ‖run (dagger C) y - x‖ = d := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Full Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The left branch, for the entire physical state including tail cells. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Dispatch.Coordinate (installed Records Maps sampleLeft estimate)
open Interlock.Packet (Two attachAll)

open Binary.Order (physical_room cellOrder logical)
open RowMove.Matrix (token)
open Dispatch (fit live)

theorem arbitraryLeft {δ t : ℝ} (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (hu : RowMove.Matrix.good coeff F (2^p) hr hb h δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    tableDist K b q F (Loss.wave c dual y t) (f v) (f (groupedPulse k l op b t v)) ≤
      ((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v := by sorry

theorem generalLeft (i : ℕ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population false z ≤ limit z) (hl : population true z ≤ limit z)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hy : (label A C a dual z i).1 = false)
    (v : Signal z) :
    loss (A:=A) (C:=C) (a:=a) (dual:=dual) (z:=z)
        (Dynamic.onSide coeff A C a dual false z i) false θ' t u hL he
        (wavesLeftAt A C a dual z i v)
        (wavesLeftAt A C a dual z i (clipped A C a dual z i θ' t v)) ≤ leakage A C a dual z i θ' t H.1 v := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Full Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The right branch, for the entire physical state including tail cells. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Dispatch.Coordinate (installed Records Maps sampleLeft estimate)
open Interlock.Packet (Two attachAll)

open Binary.Order (physical_room cellOrder logical)
open RowMove.Matrix (token)
open Dispatch (fit live)

theorem arbitraryRight {δ t : ℝ} (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (hu : RowMove.Matrix.good coeff F (2^p) hr hb h δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    tableDist K b q F (Loss.wave c dual y t) (f v) (f (groupedPulse k l op b t v)) ≤
      ((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v := by sorry

theorem generalRight (i : ℕ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population false z ≤ limit z) (hl : population true z ≤ limit z)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hy : (label A C a dual z i).1 = true)
    (v : Signal z) :
    loss (A:=A) (C:=C) (a:=a) (dual:=dual) (z:=z)
        (Dynamic.onSide coeff A C a dual true z i) true θ' t u hL he
        (wavesRightAt A C a dual z i v)
        (wavesRightAt A C a dual z i (clipped A C a dual z i θ' t v)) ≤ leakage A C a dual z i θ' t H.1 v := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical gate accounting for a separately priced tensor program. The additive term is independent of its number of gates and work wires. -/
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

def tariff (k K p w b q d : ℕ) (a : Bool) (z : ℝ) :=
  (expense k K p w b d a:ℝ) + ((2^p:ℕ):ℝ)*q*(30*z)

theorem tariff_bound (k l K p : ℕ) (hr : 2*2^w ≤ b) (hq : 0 < q) (hd : 0 < d)
    {T : Circuit N} {z : ℝ} (hT : (T.length:ℝ) ≤ z) (a u v : Bool) :
    let V := circuit k l K p w b q d T a u v
    let bound := tariff k K p w b q d a z
    Trace (trigger T) V (2^p*q) ∧ Trace (dagger (trigger T)) (dagger V) (2^p*q) ∧
      (V.length:ℝ) ≤ bound ∧ ((dagger V).length:ℝ) ≤ bound := by sorry

theorem recursive_rate (k K p w b q d : ℕ) (a : Bool) (G B σ L : ℝ) (E : ℕ) :
    tariff k K p w b q d a (4*G + B*(b:ℝ)^σ*L^E) =
      (expense k K p w b d a:ℝ) + 120*((2^p:ℕ):ℝ)*q*G +
        30*((2^p:ℕ):ℝ)*q*B*(b:ℝ)^σ*L^E := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Loop
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Accumulation of the exact single-group estimates in the router's physical order. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

theorem loop_raw {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b q : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (ticks c+2)) (F : Circuit (N+1))
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E) (x : E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      let z := groupProduct T l x
      logicalLoss A₀ A₁ (M:=rowSize K (2^widthN (K+2^p)) (2^(w+1)) (2^w) b q c N)
        b i dual y v (f z) (f (T i z)) (fit K K (2^p) w b q c N)
        (logicalRow K K (2^p) w b q c F) ≤ ε) :

    ‖grid A₀ A₁ b q N (allGroups p) (PulseSlot.header dual y v) (f x)
        (PulseGrid.chain (fun i : Word p => atRow K K w b q c i F) Finset.univ.toList) -
      grid A₀ A₁ b q N (allGroups p) (PulseSlot.header dual y v) (f (groupProduct T Finset.univ.toList x)) []‖ ≤
      ((2^p:ℕ):ℝ)*ε := by sorry

theorem loop {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hg : 1 ≤ 2^p) (b q : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (ticks c+2)) (F : Circuit (N+1))
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E) (x : E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      let z := groupProduct T l x
      logicalLoss A₀ A₁ (M:=rowSize K (2^widthN (K+2^p)) (2^(w+1)) (2^w) b q c N)
        b i dual y v (f z) (f (T i z)) (fit K K (2^p) w b q c N)
        (logicalRow K K (2^p) w b q c F) ≤ ε) :

    ‖run (Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) hg F)
        (super A₀ A₁ b q N (PulseSlot.header dual y v) (f x)) -
      super A₀ A₁ b q N (PulseSlot.header dual y v) (f (groupProduct T Finset.univ.toList x))‖ ≤ ((2^p:ℕ):ℝ)*ε ∧
    ‖run (dagger (Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) hg F))
        (super A₀ A₁ b q N (PulseSlot.header dual y v) (f (groupProduct T Finset.univ.toList x))) -
      super A₀ A₁ b q N (PulseSlot.header dual y v) (f x)‖ ≤ ((2^p:ℕ):ℝ)*ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological execution on arbitrary sampled states, charging
all errors from the physical grid and the grouped evolution. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Interlock.Packet (Two)

theorem routed (i : ℕ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population false z ≤ limit z) (hl : population true z ≤ limit z)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (v : Signal z) :
    let E := encode A C a dual z θ' t u hL he (op A C a dual z i).momentum
    Two (Dynamic.pulse coeff A C a dual z i) (E v)
      (E (clipped A C a dual z i θ' t v)) (leakage A C a dual z i θ' t H.1 v) := by sorry

def expense (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (hL : 240 ≤ Fan.Request.level z) (v : Signal z) :=
  let d := (op A C a dual z i).momentum
  let loss := Dispatch.Coordinate.loss (2*depth A a z) false d
    (k:=population false z) (l:=population true z) (g:=2^groupBits z) (r:=2^localBits z)
  loss v + leakage A C a dual z i θ t hL v + loss (clipped A C a dual z i θ t v)

theorem step (i : ℕ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population false z ≤ limit z) (hl : population true z ≤ limit z)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (v : Signal z) :
    let E := encode A C a dual z θ' t u hL he false
    Two (Dynamic.unit coeff A C a dual z i) (E v)
      (E (clipped A C a dual z i θ' t v)) (expense A C a dual z i θ' t H.1 v) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Recursion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Substitution of Section 8 in the real grouped circuit. One program at size b works for every pulse, every admissible word length, both sides and every control. -/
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

def Priced (hb : 2 ≤ b) (T : Circuit N) (A C L z : ℝ) :=
  let d := digits A C L
  Valid hb d T (Real.exp (-(A+1+C+2)*L)) ∧ (T.length:ℝ) ≤ z ∧
    ∀ (k l K p w q : ℕ) (a u v : Bool), 2*2^w ≤ b → 0 < q →
      let V := circuit k l K p w b q d T a u v
      let bound := tariff k K p w b q d a z
      Trace (trigger T) V (2^p*q) ∧ Trace (dagger (trigger T)) (dagger V) (2^p*q) ∧
        (V.length:ℝ) ≤ bound ∧ ((dagger V).length:ℝ) ≤ bound

theorem priced (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L) {T : Circuit N}
    (hv : Valid hb (digits A C L) T (Real.exp (-(A+1+C+2)*L)))
    {z : ℝ} (hT : (T.length:ℝ) ≤ z) : Priced hb T A C L z := by sorry

theorem recurse {σ : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ C) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
    ∀ (b : ℕ) (L G : ℝ) (hb : 2 ≤ b), 1 ≤ L →
    7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L → (b:ℝ) ≤ Real.exp (C*L) →
    (GateBounds.full Main.data (b^2)).has G (Real.exp (-(A+1+C+2+12)*L)) →
    ∃ N, ∃ T : Circuit N, Priced hb T A C L (4*G+B*(b:ℝ)^σ*L^E) := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unrestricted left-word state bound on a variable frame. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

theorem routeLeft (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b (2*c) (ticks c) ≤ H) (U : Circuit H)
    (hu : CellWorks hr hb h U (2^p) q δ) (hg : 1 ≤ 2^p)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (F : Circuit (N+1))
    (hf : faithful (k:=K) (m:=2^p) (w:=w) hr hb h U
      (fit K K (2^p) w b q c N) (logicalRow K K (2^p) w b q c F))
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    let V := Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) hg F
    let E := PulseSlot.header dual y (clockWord (ticks c) t)
    let x := super A₀ A₁ b q N E (f v)
    let z := super A₀ A₁ b q N E (f (groupedPulse k l op b t v))
    let ε := ((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Mass
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original-alphabet embedding into sampled command packets is a
contraction on differences. This lets the overflow term be charged on
the continuum input before the final physical basis change. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Dispatch.Coordinate (installed Records Maps sampleLeft estimate)
open Interlock.Packet (Two attachAll)

def distState (x y : Space n) := ‖x-y‖

theorem contracted (m n s : ℕ) (he : g = 2^p)
    (f : Pair k l p w → Bits (m+n*span c)) (hf : Function.Injective f)
    (u : Bool) (x y : W k l (2^p) (2^w)) :
    let Y := fun v => weighted (cell m n g s he f) (dataLeft (2*c) u v)
    distState (Y x) (Y y) ≤ ‖x-y‖ := by sorry

theorem distance_le (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (d : Bool) (v w : Signal z) :
    let E := encode A C a dual z θ t u hL he d
    distState (E v) (E w) ≤ ‖v-w‖ := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary printer of the direct routine already has the required tensor rate for polynomial-size base cases. -/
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

theorem digit_limit (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L) :
    (digits A C L:ℝ) ≤ L^⌈C⌉₊ := by sorry

theorem tensor_limit (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L) (he : (b:ℝ) ≤ Real.exp (C*L))
    {σ : ℝ} (hp : (b:ℝ)^5 ≤ (b:ℝ)^σ * L^m) :
    Priced hb (Deploy.table hb (digits A C L)) A C L
      (64000000000000*(b:ℝ)^σ * L^(m+⌈C⌉₊*3)) := by sorry

theorem base {σ : ℝ} (hσ : Rank.omega < σ) (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ C)
    (hL : 1 ≤ L) (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hp : (b:ℝ) ≤ L^m) :
    Priced hb (Deploy.table hb (digits A C L)) A C L
      (64000000000000*(b:ℝ)^σ * L^(m*3+⌈C⌉₊*3)) := by sorry

theorem large_exponent {σ : ℝ} (hσ : 5 ≤ σ) (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ C)
    (hL : 1 ≤ L) (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) :
    Priced hb (Deploy.table hb (digits A C L)) A C L
      (64000000000000*(b:ℝ)^σ * L^(0+⌈C⌉₊*3)) := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unrestricted right-word state bound on a variable frame. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

theorem routeRight (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b (2*c) (ticks c) ≤ H) (U : Circuit H)
    (hu : CellWorks hr hb h U (2^p) q δ) (hg : 1 ≤ 2^p)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (F : Circuit (N+1))
    (hf : faithful (k:=K) (m:=2^p) (w:=w) hr hb h U
      (fit K K (2^p) w b q c N) (logicalRow K K (2^p) w b q c F))
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    let V := Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) hg F
    let E := PulseSlot.header dual y (clockWord (ticks c) t)
    let x := super A₁ A₀ b q N E (f v)
    let z := super A₁ A₀ b q N E (f (groupedPulse k l op b t v))
    let ε := ((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One full physical step compared to the actual uncut Haar evolution.
The error consists of the two coordinate changes, finite-precision tail
and the norm of the occupancy overflow projection. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Dispatch.Coordinate (installed Records Maps sampleLeft estimate)
open Interlock.Packet (Two attachAll)

theorem correct (U : Circuit n) (x y z : Space n) (a b : ℝ) (h : Two U x y a)
    (hy : distState y z ≤ b) : Two U x z (a+b) := by sorry

def spill (A C a : ℝ) (dual : Bool) (z i : ℕ) (v : Signal z) :=
  2 * ‖overflow (population false z) (population true z) (op A C a dual z i) (capacity z) v‖

theorem gap (i : ℕ) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (v : Signal z) :
    ‖clipped A C a dual z i θ t v - evolve A C a dual z i θ t v‖ ≤ spill A C a dual z i v := by sorry

def cost (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (hL : 240 ≤ Fan.Request.level z) (v : Signal z) :=
  let d := (op A C a dual z i).momentum
  let loss := Dispatch.Coordinate.loss (2*depth A a z) false d
    (k:=population false z) (l:=population true z) (g:=2^groupBits z) (r:=2^localBits z)
  loss v + (leakage A C a dual z i θ t hL v + spill A C a dual z i v) +
    loss (evolve A C a dual z i θ t v)

theorem exact_step (i : ℕ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population false z ≤ limit z) (hl : population true z ≤ limit z)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (v : Signal z) :
    let E := encode A C a dual z θ' t u hL he false
    Two (Dynamic.unit coeff A C a dual z i) (E v)
      (E (evolve A C a dual z i θ' t v)) (cost A C a dual z i θ' t H.1 v) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Tail
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct control of overflow without a support restriction on amplitudes in the matrix or length registers. -/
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

theorem sample_sub (F : PairWords k l g r → Points g r κ → Space m) (h : Records F)
    (u : Bool) (x y : W k l g r) :
    ‖sampled F u x - sampled F u y‖ ≤ ‖x-y‖ := by sorry

theorem sample_sub_left (K b q c N : ℕ) (y : Header (ticks c)) (u : Bool)
    (x z : W k l (2^p) (2^w)) :
    ‖sampleLeft K b q c N y u x - sampleLeft K b q c N y u z‖ ≤ ‖x-z‖ := by sorry

theorem sample_sub_right (K b q c N : ℕ) (y : Header (ticks c)) (u : Bool)
    (x z : W k l (2^p) (2^w)) :
    ‖sampleRight K b q c N y u x - sampleRight K b q c N y u z‖ ≤ ‖x-z‖ := by sorry

theorem repair (hr : 2*r ≤ b) (op : Pulse g r) (q d : ℕ) (t δ : ℝ) (x : W k l g r)
    (f : W k l g r → Space n) (hf : ∀ v z, ‖f v - f z‖ ≤ ‖v-z‖)
    (V : Circuit n) (hv : ‖run V (f x) - f (groupedPulse k l op b t x)‖ ≤
      g * rowBound k l hr op q (Deploy.fractionAt d) t δ x) :
    ‖run V (f x) - f ((op.groupH k l).U t x)‖ ≤
      totalBound k l hr op q (Deploy.fractionAt d) t δ x := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Coherent Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full chronological execution and its inverse, with no assumptions on
intermediate states. The ideal trajectory uses the true group unitaries. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Dispatch.Coordinate (installed Records Maps sampleLeft estimate)
open Interlock.Packet (Two attachAll)

theorem series (D : ℕ → Circuit n) (x : ℕ → Space n) (d : ℕ → ℝ)
    (h : ∀ i, Two (D i) (x i) (x (i+1)) (d i)) (k : ℕ) :
    Two ((List.range k).flatMap D) (x 0) (x k) (∑ i ∈ Finset.range k, d i) := by sorry

noncomputable def path (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (v : Signal z) : ℕ → Signal z
  | 0 => v
  | i+1 => evolve A C a dual z i θ t (path A C a dual z θ t v i)

def final (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (v : Signal z) := path A C a dual z θ t v (Series.steps A C a dual z)

def total (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (hL : 240 ≤ Fan.Request.level z) (v : Signal z) :=
  ∑ i ∈ Finset.range (Series.steps A C a dual z),
    cost A C a dual z i θ t hL (path A C a dual z θ t v i)

theorem schedule
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population false z ≤ limit z) (hl : population true z ≤ limit z)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (v : Signal z) :
    let E := encode A C a dual z θ' t u hL he false
    Two (Dynamic.program coeff A C a dual z) (E v)
      (E (final A C a dual z θ' t v)) (total A C a dual z θ' t H.1 v) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Safe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full length and matrix-tail accounting for a coherent bank of groups. -/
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

theorem safeLeft (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : inside K (2^w) b c ≤ extent K (2^w) b q c N)
    (hu : CellWorks hr hb (physical_room (cellOrder K (2^w) b c).symm h)
      (logical (cellOrder K (2^w) b c) h (token coeff K (2^w) b q c F)) (2^p) q δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    let V := dispatch k K p w b q c (side l p w) (live p) F
    let E := PulseSlot.header dual y (clockWord (ticks c) t)
    let x := super K b q N E (f v)
    let z := super K b q N E (f (groupedPulse k l op b t v))
    let ε := ((2^p:ℕ):ℝ) * rowBound k l hr op q (Deploy.fractionAt c) t δ v
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

theorem safeRight (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : inside K (2^w) b c ≤ extent K (2^w) b q c N)
    (hu : CellWorks hr hb (physical_room (cellOrder K (2^w) b c).symm h)
      (logical (cellOrder K (2^w) b c) h (token coeff K (2^w) b q c F)) (2^p) q δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    let V := dispatch l K p w b q c (side k p w) (live p) F
    let E := PulseSlot.header dual y (clockWord (ticks c) t)
    let x := super K b q N E (f v)
    let z := super K b q N E (f (groupedPulse k l op b t v))
    let ε := ((2^p:ℕ):ℝ) * rowBound k l hr op q (Deploy.fractionAt c) t δ v
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Coherent Session
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The retained packet is loaded and uncomputed only once per
chronological list. Both the direct and inverse circuits use the same
wire order and the same register of signed times. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Dispatch.Coordinate (installed Records Maps sampleLeft estimate)
open Interlock.Packet (Two attachAll)

open Interlock.Packet (Sent source actual DataInput)
open DigitalPulse.Edge.Echo.Explicit (coeff_fast)
open DigitalPulse.Edge.Guard (Trace inverted)

theorem conjugate (V U : Circuit n) (x y : Space n) (δ : ℝ) (h : Two U x y δ) :
    Two (Interlock.close V U) (run (dagger V) x) (run (dagger V) y) δ := by sorry

def unloaded (A C a : ℝ) (dual : Bool) (z : ℕ) (V : ∀ x, Circuit (Port.size A C a dual x))
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (u : Aux a z) (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (v : Signal z) :=
  run (dagger (Dynamic.load A C a dual V z)) (encode A C a dual z θ t u hL he false v)

theorem session (V : ∀ x, Circuit (Port.size A C a dual x))
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population false z ≤ limit z) (hl : population true z ≤ limit z)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (v : Signal z) :
    let E := unloaded A C a dual z V θ' t u hL he
    Two (Dynamic.session coeff A C a dual V z) (E v)
      (E (final A C a dual z θ' t v)) (total A C a dual z θ' t H.1 v) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert All Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! First-word comparison with the true flow on unrestricted oscillator and letter states, with both tail terms retained. -/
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

theorem entireLeft (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {T : Circuit N} (hs : Valid hb (digits A C L) T (Real.exp (-(A+1+C+2)*L)))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1)
    (u : Bool) (v : W k l (2^p) (2^w)) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let v' := (op.groupH k l).U t v
    let V := circuit k l K p w b q d T y.2.1 u op.momentum
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := sampleLeft K b q d (N+N) E u v
    let z := sampleLeft K b q d (N+N) E u v'
    let ε := loss (2*d) u op.momentum v +
      totalBound k l hr op q (Deploy.fractionAt d) t (Real.exp (-A*L)) v +
      loss (2*d) u op.momentum v'
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Coherent Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Single binary parameter input for the complete dense pulse list.
The delivered state, retained times, and chronological pulse errors
all refer to the same generated physical circuit. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Coherent
open Model Control NandCompiler
open ClockLift
open ClockLift.Cell (head rowState tailState)
open GroupRows (field enough)
open PulseRoute (Source widthN allGroups all_unique)
open PulseSparse (Requests)
open PulseSlot (Header cap_letters)
open Fan (Planes)
open ShuffleLift (slot)
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open DigitalPulse.Edge.Dispatch (frame cut spanAt command prefixMap)
open RowMove.Matrix (batch)
open scoped Classical InnerProductSpace
variable {k l g p w b q c N K m s n : ℕ}
variable {ι : Type} [Fintype ι]

open Port (span)
open Fan (bytes)
open BitCircuit (code)
open GridTensorCore (read)

variable {r : ℕ}

open Retained
open GridPrinter.Request (Input)
open Interlock (Packet)
open Interlock.Packet (Times ClockInput)
open PulseAddress.Bank
variable {A C a : ℝ} {dual side : Bool} {x : Input}
variable {θ : Times A C a dual x}

open Fan.Request
open ClockLift.Request (population capacity alphabet)
open Rack (block groupBits localBits)
open Interlock (raw beginAt payload patch atWord)
open Interlock.Packet (Matrices)
open DigitalPulse.Arithmetic (Request)
open DigitalPulse.Edge.Echo.Local (trigger)
variable {z i : ℕ}

open Device (gates)
open Interlock.Packet (DataState)
variable {θ' : Times A C a dual (Fan.Request.input z)}

open Interlock.Packet (Grid view)
open PulseSlot (GridAmplitudes)
open Dispatch (Pair)
open PulseCoordinate (Axis)

open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open HaarFinalParam (power)
open PaddedPhysical (countPower)
open FourierSchur.DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open PulseSlot (wavesLeft wavesRight)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed

open HighestWeight (powerMatrix)
open FourierSchur.OriginalAlphabet.Dynamic (Letters)
open Dispatch.Ma (twist)
open Interlock (joint)

open Dispatch.Ma (dataLeft dataRight twist_left twist_right)

open Dispatch.Coordinate (installed Records Maps sampleLeft estimate)
open Interlock.Packet (Two attachAll)

open Interlock.Packet (Sent source actual DataInput)
open DigitalPulse.Edge.Echo.Explicit (coeff_fast)
open DigitalPulse.Edge.Guard (Trace inverted)

open EffectiveLibraryBits EffectiveLibraryTime
def certified (A C a : ℝ) (dual flip : Bool)
    (W : ∀ x, Circuit (Port.size A C a dual x)) (P : Polynomial ℕ) (z : ℕ) : Prop :=
  let x := Fan.Request.input z
  let n := Series.uses A C a dual z
  let F := trigger (gates A a z)
  let V := Dynamic.session coeff A C a dual W z
  Trace F V n ∧ Trace (dagger F) (dagger V) n ∧
    ∀ (hk : x.1 ≤ limit z) (hl : x.2.1 ≤ limit z),
      (power countPower:ℝ) ≤ a → 0 < A → 1 ≤ x.2.2.2.1 →
      (x.2.2.2.1:ℝ) ≤ Real.exp (a*x.2.2.1) → ∀ hL : 240 ≤ x.2.2.1,
      RationalPair.library.constant ≤ x.2.2.1 → 80*(a+1)+1 ≤ (x.2.2.1:ℝ) →
      ∀ hj : x.2.2.2.2 ≤ x.2.2.2.1,
      n * (rank z)^2 ≤ limit z * (Series.totalPoly A C a dual).eval (Fan.Request.level z) ∧
      (W x).length + (dagger (W x)).length ≤ limit z * P.eval x.2.2.1 ∧
      ∃ θ : Times A C a dual x, Sent A C a dual flip x hL hj (W x) θ ∧
        ∀ (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
          (he : 2^(Fan.Request.exponent z) ≤ limit z),
          ∀ (t : ClockInput A C x) (u : Aux a z) (v : Signal z),
          let E := unloaded A C a dual z W θ t u ((by decide : 1 ≤ 240).trans hL) (Rack.dense he)
          Two V (E v) (E (final A C a dual z θ t v)) (total A C a dual z θ t H.1 v)

theorem machine (A C a : ℝ) (dual flip : Bool) :
    ∃ (P : Polynomial ℕ) (W : ∀ x, Circuit (Port.size A C a dual x)),
      Generation.Uniform GridPrinter.Request.parameters _ W ∧
      let S := fun x => Dynamic.tape A C a dual (Series.issue x)
      let V := fun x => Dynamic.session coeff A C a dual W (Series.issue x)
      Fast S ∧ Generation.Uniform GridPrinter.Request.parameters S V ∧
      Generation.Uniform GridPrinter.Request.parameters S (fun x => dagger (V x)) ∧
      ∀ x : Input, certified A C a dual flip W P (Series.issue x) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert All Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Second-word comparison with the true flow on unrestricted oscillator and letter states, with both tail terms retained. -/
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

theorem entireRight (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {T : Circuit N} (hs : Valid hb (digits A C L) T (Real.exp (-(A+1+C+2)*L)))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1)
    (u : Bool) (v : W k l (2^p) (2^w)) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let v' := (op.groupH k l).U t v
    let V := circuit l k K p w b q d T y.2.1 u op.momentum
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := sampleRight K b q d (N+N) E u v
    let z := sampleRight K b q d (N+N) E u v'
    let ε := loss (2*d) u op.momentum v +
      totalBound k l hr op q (Deploy.fractionAt d) t (Real.exp (-A*L)) v +
      loss (2*d) u op.momentum v'
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Feed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Joint-state error of the actual occupied-key sorter, including retained header and grid. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

open Binary.Order (physical_room cellOrder)
open RowMove.Matrix (token)
open Dispatch (live)
open FourierSchur.OriginalAlphabet.Coherent (Points scan)

def error (b q : ℕ) (F : Circuit (N+1)) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) :=
  let U := Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) (live p) F
  ‖run U (super A₀ A₁ b q N v X) - super A₀ A₁ b q N v Y‖

def places (side : Bool) (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (n*span c))
    (u : Coherent.Cell k l p w c) :=
  ready b q N (pair side (A₀.fill u.2.1) (A₁.fill u.2.2)) y z
    (Loss.observed (Fin.cast he) u.1)

theorem feed (side : Bool) (b q : ℕ) (F : Circuit (N+1)) (he : g = 2^p)
    (hg : 1 ≤ g) (i : Fin n) (y : Bits m) (z : Bits (n*span c))
    (v : Header c) (h : read (Hot.rows n (span c)) z i = code v)
    (X Y : GridAmplitudes k l p w (2*c)) :
    distance (route side K p w m b q c hg i F)
        (places A₀ A₁ side b q N he y z) (scan X) (scan Y) =
      error A₀ A₁ b q F (lift v) X Y := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Profile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Squared errors on a retained seed and an arbitrary reference system. No finite-support condition on the reference is needed. -/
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

def mass (f : I → Fin n → ℝ) (i : I) := ∑ j, (f i j)^2

def Profile (f : I → Fin n → ℝ) (ε : ℝ) : Prop :=
  Summable (mass f) ∧ √(∑' i, mass f i) ≤ ε

theorem positive (f : I → Fin n → ℝ) (i : I) : 0 ≤ mass f i := by sorry

variable {f g : I → Fin n → ℝ}
theorem Profile.mono (h : Profile f α) (hab : α ≤ β) : Profile f β := by sorry

theorem Profile.reduce (h : Profile f α) (hg : ∀ i z, 0 ≤ g i z ∧ g i z ≤ f i z) :
    Profile g α := by sorry

theorem Profile.scale (h : Profile f α) (ht : 0 ≤ β) :
    Profile (fun i z => β * f i z) (β*α) := by sorry

theorem Profile.combine (hf : Profile f α) (hg : Profile g β) :
    Profile (fun i z => f i z + g i z) (2*(α+β)) := by sorry

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Processed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both orientations of the verified arithmetic gate on the active frames. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

open Binary.Order (physical_room cellOrder)
open RowMove.Matrix (token)
open Dispatch (live)
open FourierSchur.OriginalAlphabet.Coherent (Points scan)

theorem arbitraryLeft {δ t : ℝ} (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (hu : RowMove.Matrix.good coeff F (2^p) hr hb h δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    error A₀ A₁ b q F (Loss.wave c dual y t) (f v) (f (groupedPulse k l op b t v)) ≤
      ((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v := by sorry

theorem arbitraryRight {δ t : ℝ} (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (hu : RowMove.Matrix.good coeff F (2^p) hr hb h δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    error A₁ A₀ b q F (Loss.wave c dual y t) (f v) (f (groupedPulse k l op b t v)) ≤
      ((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unit norm and ordered coordinate error on the actual prefix of the scheduled evolution. -/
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

theorem multi {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : I → Multi (Fin n) E)
    (hx : (Summable fun i => ‖x i‖^2) ∧ √(∑' i, ‖x i‖^2) ≤ α) :
    Profile (fun i z => ‖x i z‖) α := by sorry

def state (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (seq : ℕ → Pulse g r) (time : ℕ → ℝ) (h : ℕ) (i : I) (z : Fin dist.n) :=
  pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) seq time h z

theorem unit (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (seq : ℕ → Pulse g r) (time : ℕ → ℝ) (h : ℕ) (hx : HasSum (fun i => ‖x i‖^2) 1) :
    Profile (fun i z => ‖state dual dist x seq time h i z‖) 1 := by sorry

theorem coord [NeZero g] [NeZero r] (dual : Bool) (dist : Haar.Design (g*r))
    (x : I → States k l g r) (seq : ℕ → Pulse g r) (time : ℕ → ℝ)
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hA : 0 < A)
    (hs : ((g*r:ℕ):ℝ) ≤ exp ((a+1)*L₀)) (hh : h ≤ cap L₀ c₀)
    (hk : k ≤ g*r*r) (hl : l ≤ g*r*r)
    (hphase : ∀ i < h, ‖(seq i).phase‖ ≤ 1) (ht : ∀ i < h, |time i| ≤ duration L₀ c₀)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (u v : Bool) :
    Profile (fun i z => loss (2*clockDepth a A L₀ c₀) u v
      (state dual dist x seq time h i z)) (exp (-(A*L₀))) := by sorry

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Register
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A wire-level extension of the compiled two-word change of basis to the complete clock, query and matrix registers. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

open Binary.Order (physical_room cellOrder)
open RowMove.Matrix (token)
open Dispatch (live)
open FourierSchur.OriginalAlphabet.Coherent (Points scan)

open Interlock.Packet (attachAll Two)
open Interlock (joint)
open PulseCoordinate (basisMap)
open PulseGrid (average)
open PulseSlot.Variable (registerPair paired)

abbrev total (K p w m n g b q c N : ℕ) :=
  top K p w m n g c + space K g p w b q c N

def register (K p w b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Planes (2^w) (2*c)) (u : Space (Masked.total K p w)) :
    Space (total K p w m n g b q c N) :=
  attachAll (start K p w m) n g (2^w) c (space K g p w b q c N) B
    (slot (flat _ (n*span c)) z (slot (flat _ m) y u))

theorem register_sum (b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Planes (2^w) (2*c)) (f : ι → ℂ) (X : ι → Space (Masked.total K p w)) :
    register K p w b q N y z B (∑ i, f i • X i) =
      ∑ i, f i • register K p w b q N y z B (X i) := by sorry

def more (u : ℕ) (V : Circuit s) : Circuit (s+u) := place (flat s u) V

def initial (K p w m n g b q c N : ℕ) (V : Circuit (Masked.total K p w)) :
    Circuit (total K p w m n g b q c N) :=
  let d := bytes (2^w) (2*c)
  let u := more (g*d) (more (n*span c) (more m V))
  let t := more (g*head (2^w) c) (more 1 (more (g*(span c+d)) u))
  more (space K g p w b q c N) t

theorem initial_run (b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Planes (2^w) (2*c)) (V : Circuit (Masked.total K p w))
    (u : Space (Masked.total K p w)) :
    run (initial K p w m n g b q c N V) (register K p w b q N y z B u) =
      register K p w b q N y z B (run V u) := by sorry

theorem register_at (b q N : ℕ) (x : Pair p w K) (y : Bits m)
    (z : Bits (n*span c)) (B : Fin g → Planes (2^w) (2*c)) :
    register K p w b q N y z B (ket (join (packed x) (zeros (Masked.Link.scratch K)))) =
      ready b q N x y z B := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Combining the matrix tail with the length tail on the original joint state. No matrix test is inserted in the circuit. -/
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

def middle (g : ℕ) (ε : ℝ) := 2*((g:ℝ)*(2*(ε + (2*g)*ε)) + 2*ε)
def outer (g : ℕ) (ε : ℝ) := 2*(2*(ε + middle g ε) + ε)

theorem tail_bound (hr : 0 < r) (hq : 0 < q) (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (hrb : 2*r ≤ b) (op : Pulse g r) (ht : |t| ≤ 1) (x : W k l g r) :
    rowBound k l hrb op q (Deploy.fractionAt d) t δ x ≤
      δ * ‖x‖ + (2*g) * ‖failed k l op (q/2) x‖ := by sorry

theorem total (hr : 0 < r) (hq : 0 < q) (hbd : b ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (hrb : 2*r ≤ b) (op : Pulse g r) (ht : |t| ≤ 1) (x : I → Fin n → W k l g r)
    (hx : Profile (fun i z => ‖x i z‖) 1)
    (h₁ : Profile (fun i z => ‖failed k l op (q/2) (x i z)‖) α)
    (h₂ : Profile (fun i z => ‖overflow k l op b (x i z)‖) α)
    (hδ : 0 ≤ δ) (he : δ ≤ α) :
    Profile (fun i z => totalBound k l hrb op q (Deploy.fractionAt d) t δ (x i z))
      (middle g α) := by sorry

theorem absorb (hL : 240 ≤ L) (hg : (g:ℝ) ≤ exp ((a+1)*L)) (hg₁ : 1 ≤ g)
    (hβ : A+2*(a+1)+1 ≤ β) :
    outer g (exp (-(β*L))) ≤ exp (-(A*L)) := by sorry

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Head
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The emitted Walsh gates and occupancy-bit exchange, acting on the full-sized physical input. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

open Binary.Order (physical_room cellOrder)
open RowMove.Matrix (token)
open Dispatch (live)
open FourierSchur.OriginalAlphabet.Coherent (Points scan)

open Interlock.Packet (attachAll Two)
open Interlock (joint)
open PulseCoordinate (basisMap)
open PulseGrid (average)
open PulseSlot.Variable (registerPair paired)

def rotate (K p w m n g b q c N : ℕ) (u : PulseChoice) :=
  initial K p w m n g b q c N (Masked.Link.head K p w u.2.1 u.1)

def openState (b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Planes (2^w) (2*c)) (v : States k l (2^p) (2^w)) :=
  register K p w b q N y z B (Masked.loaded K p w (registerPair A₀ A₁ v))

theorem at_keys (b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Planes (2^w) (2*c)) (v : States k l (2^p) (2^w)) :
    register K p w b q N y z B (Masked.Link.entered A₀ A₁ v) =
      ∑ j, v.val j • ready b q N (paired A₀ A₁ j) y z B := by sorry

theorem turned (b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Planes (2^w) (2*c)) (dual : Bool) (u : PulseChoice)
    (v : States k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual u
    run (rotate K p w m n g b q c N u) (openState A₀ A₁ b q N y z B v) =
      ∑ j, (routeBasis k l op v).val j • ready b q N (paired A₀ A₁ j) y z B := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Tails
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two Appendix H.3 estimates on the actual evolving state, expressed on the physical seed indices. -/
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

set_option maxHeartbeats 910000 in
theorem tails
    (hg : g = Moments.groupCount K (bits L₀ c₀ D₀)) (hr : r = Moments.groupSize K (bits L₀ c₀ D₀))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (seq : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L₀)
    (hD : (D₀:ℝ) ≤ exp (a*L₀)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*HaarFinalParam.cut L₀ c₀) (exp (-(C*HaarFinalParam.cut L₀ c₀*L₀))))
    (hh : h ≤ cap L₀ c₀) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L₀ c₀)
    (y : PulseChoice) (hβ : exp (β+4*(a+1)) ≤ L₀) :
    let op := chosen r (chosen_count hg) dual
    let v := state dual dist x (op ∘ seq) time h
    let q := repeats L₀ (degree c₀)
    let b := capacity r L₀ c₀
    let ε := exp (-(β*L₀))
    Profile (fun i z => ‖failed k l (op y) (q/2) (v i z)‖) ε ∧
    Profile (fun i z => ‖overflow k l (op y) b (v i z)‖) ε := by sorry

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Signal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expansion of both active words at each sampled grid point, before and after the compiled basis operation. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open PulseRoute (Source)
open PulseSparse (Requests)
open PulseSlot.Variable (Initial Frame)
open PulseSlot.Variable.Physical
open PulseSlot.Variable.Physical.Masked.Link (source out packed matchWidth)
open Unpack (raw plain)
open Interlock (Writes Located)
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open Fan (Planes bytes)
open Port (span)
open ShuffleLift (slot)
open scoped Classical
variable {k l g p w b q c N K m s n r i : ℕ}
variable {side : Bool}
variable {ι : Type} [Fintype ι]

open FourierSchur.OriginalAlphabet.Coherent (held withPort)
open ClockLift.Cell (head)
open PulseRoutePlace (transport_ket relabel run_relabel)

open FourierSchur.OriginalAlphabet.Coherent (distance intertwines stage fan sorted transfer)
open PulseSlot (Header)
open Dispatch (spanAt)
open GridTensorCore (read)
open BitCircuit (code)

open PulseSlot.Variable (Pair)
open PulseSlot.Variable.Physical.Masked.Link (data_inj mask_source body_source group_eq)
open PulseRoute (mask)
open Interlock (joinMap entered)
open Tape (attach)

open PulseRoute (widthN bank)
open PulseSlot.Variable (slots slots_unique tag keep)
open PulseSlot.Variable.Physical.Masked.Link (rows_eq header_iff)
open BitCircuit (width Encoding)
open RowMove.Matrix (batch)
open scoped InnerProductSpace

open PulseSlot.Variable (idleWidth tableState tableBits)
open Dispatch (frame fields entry restoredRow restored portBits fit logicalRow physicalRow atRow)
open Dispatch (mark_product updated_product fields_iff norm_exchange slot_product)
open SmallCycleControl (tagged)
open PulseCompact (defect beside)
open GridTensorCore (state)
open ShuffleLift (slot_run)
open Binary.Order (logical)
variable (A₀ : Frame p w K k) (A₁ : Frame p w K l)

open Dispatch (PairAmp Line simple_after pythagoras samples_inj)
open PulseRoute (allGroups all_unique)
open PulseSlot (GridAmplitudes)
open PulseCoordinate (Axis)
open RoutingRecord (Word)

open HaarDynamics HaarFinalParam HaarPulse HaarPulse.Pulse HaarTail
open PulseCompact (gridBits allCells allCells_error)
open PulseSlot (rowWidth signals)
open PulseSlot.Variable (inputGrid)
open RowMove.Matrix (rowSize)

open HaarLoops FockUnitary
open PulseSlot (wavesLeft wavesRight faithful)
open PulseCompact (clockWord totalWidth)
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {H M κ τ : ℕ} {δ t : ℝ}

open Dispatch (rows_applied all_groups applied rating)

open Binary.Order (physical_room cellOrder)
open RowMove.Matrix (token)
open Dispatch (live)
open FourierSchur.OriginalAlphabet.Coherent (Points scan)

open Interlock.Packet (attachAll Two)
open Interlock (joint)
open PulseCoordinate (basisMap)
open PulseGrid (average)
open PulseSlot.Variable (registerPair paired)

def signal (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (n*span c))
    (d : Bool) (v : W k l (2^p) (2^w)) :=
  ∑ η : Points p w c, openState A₀ A₁ b q N y z (Loss.observed (Fin.cast he) η)
    (average (basisMap k l (2^p) (2^w) d v) η)

theorem mapLeft (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (n*span c))
    (dual : Bool) (u : PulseChoice) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual u
    let X := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual u v
    run (rotate K p w m n g b q c N u) (signal A₀ A₁ b q N he y z op.momentum v) =
      joint (scan X) (places A₀ A₁ false b q N he y z) := by sorry

theorem mapRight (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (n*span c))
    (dual : Bool) (u : PulseChoice) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual u
    let X := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual u v
    run (rotate K p w m n g b q c N u) (signal A₀ A₁ b q N he y z op.momentum v) =
      joint (scan X) (places A₁ A₀ true b q N he y z) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Parameters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Capacity, repetition count, digital precision and clock on the schedule of equation (7.2). -/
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

def target (a A : ℝ) := A+2*(a+1)+1
def scale (a : ℝ) (c : ℕ) := a + degree c + 2
def threshold (a A : ℝ) (c : ℕ) :=
  7*((target a A + 1 + 2 + 4*scale a c + 2)/Real.log 2 + 4)

theorem limits [NeZero r]
    (hg : g = Moments.groupCount K (bits L₀ c₀ D₀)) (hr : r = Moments.groupSize K (bits L₀ c₀ D₀))
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hD : (D₀:ℝ) ≤ exp (a*L₀))
    (hA : 0 < A) (hl : threshold a A c₀ ≤ L₀) :
    let B := scale a c₀
    let b := capacity r L₀ c₀
    let q := repeats L₀ (degree c₀)
    let d := clockDepth a (target a A) L₀ c₀
    0 < target a A ∧ 2 ≤ B ∧ 1 ≤ (L₀:ℝ) ∧ 2 ≤ b ∧ 0 < q ∧
      (b:ℝ) ≤ exp (B*L₀) ∧ (q:ℝ) ≤ exp (B*L₀) ∧ b ≤ 2^d ∧ 256*slack r d ≤ 1 := by sorry

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
