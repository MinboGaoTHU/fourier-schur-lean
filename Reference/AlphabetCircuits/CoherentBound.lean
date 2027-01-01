import Reference.PulseGeneration.RouteSwitchMass
import Reference.PulseCircuits.VariableVacuum
import Reference.AlphabetCircuits.InterlockApplication

-- Original Alphabet Coherent Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The accumulated coherent norm is bounded by the Euclidean mass
of the state and the number of groups, using the manufactured tensor
call and the real signed clock selected at this step. -/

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

theorem coefficients : Request.valid coeff := by sorry

theorem gate (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    Request.guaranteed coeff A a z H.1 (gates A a z) := by sorry

abbrev Signal (z : ℕ) := W (population false z) (population true z)
  (2^groupBits z) (2^localBits z)

def label (A C a : ℝ) (dual : Bool) (z i : ℕ) :=
  Series.label A C a dual (Fan.Request.input z) i

def op (A C a : ℝ) (dual : Bool) (z i : ℕ) :=
  chosen (g:=2^groupBits z) (2^localBits z) ⟨groupBits z,rfl⟩ dual (label A C a dual z i)

def time (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z)) :=
  Series.duration A C a dual (Fan.Request.input z) θ t i

def evolve (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (v : Signal z) :=
  ((op A C a dual z i).groupH (population false z) (population true z)).U
    (time A C a dual z i θ t) v

def valid (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (hL : 240 ≤ Fan.Request.level z) (v : Signal z) :=
  Promise (r:=2^localBits z) (g:=2^groupBits z) (population false z) (population true z) (Request.room z hL)
    (op A C a dual z i) (Request.rounds z) (fractionAt (depth A a z))
    (time A C a dual z i θ t) v

def budget (A a : ℝ) (z : ℕ) (v : Signal z) :=
  ‖v‖ * (((2^groupBits z:ℕ):ℝ)*Request.error A a z)

theorem duration (i : ℕ) (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) : |time A C a dual z i θ' t| ≤ 1 := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Quantitative control of the two physical coordinate changes in the grouped pulse. -/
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

theorem loss_bound (κ : ℕ) (u v : Bool) (x : W k l g r) : loss κ u v x ≤ 2*‖x‖ := by sorry

theorem loss_resolved (hN : Even (2^κ : ℕ)) (hn : 16 ≤ 2^κ)
    (u v : Bool) (x : W k l g r) :
    loss κ u v x ≤ ∑ m : Axis g r, 12 * Grid.spacing (2^κ) * (‖x‖ +
        ‖PulseGrid.qPhysical k l false m x‖ + ‖PulseGrid.qPhysical k l true m x‖) := by sorry

def estimate (κ : ℕ) (δ : ℝ) (u v : Bool) (x y : W k l g r) :=
  loss κ u v x + ‖x‖ * δ + loss κ u v y

theorem estimate_same (κ : ℕ) (δ : ℝ) (u : Bool) (x y : W k l g r) :
    estimate κ δ u u x y = ‖x‖ * δ := by sorry

theorem estimate_bound (κ : ℕ) (hδ : 0 ≤ δ) (u v : Bool) (x y : W k l g r)
    (hy : ‖y‖ = ‖x‖) :
    0 ≤ estimate κ δ u v x y ∧ estimate κ δ u v x y ≤ ‖x‖ * (δ+4) := by sorry

universe z
open scoped Real
theorem sum_bound {I : Type z} {D F : I → ℝ}
    (hs : Summable (fun i => (D i)^2)) (h : ∀ i, 0 ≤ F i ∧ F i ≤ D i) :
    Summable (fun i => (F i)^2) ∧ √(∑' i, (F i)^2) ≤ √(∑' i, (D i)^2) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Equality of the entire prepared row state depends only on the
contents of the banks, including any over-capacity or absent requests. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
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

theorem rows_of_eq (q N : ℕ) (a a' : Requests p g) (ha : PulseRoute.Unique a)
    (ha' : PulseRoute.Unique a') (x x' : Source p w K)
    (h : (bank (b^2) a x).2 = (bank (b^2) a' x').2)
    (v : Header (ticks c)) (B : Fin g → Planes (2^w) (2*c)) :
    Coherent.rows (Nat.le_refl K) b q N a x v B =
      Coherent.rows (Nat.le_refl K) b q N a' x' v B := by sorry

theorem mark_of_iff (q N : ℕ) (a a' : Requests p g) (x y x' y' : Source p w K)
    (u v : Bits m) (u' v' : Bits s)
    (h : (bank (b^2) a x).1 = (bank (b^2) a y).1 ∧ u = v ↔
      (bank (b^2) a' x').1 = (bank (b^2) a' y').1 ∧ u' = v')
    (d : Header (ticks c)) (B D : Fin g → Planes (2^w) (2*c))
    (X Y : Space (g*Dispatch.frame K g K w b q c N)) :
    ⟪Dispatch.mark K b q N a x u d B X,Dispatch.mark K b q N a y v d D Y⟫_ℂ =
    ⟪Dispatch.mark K b q N a' x' u' d B X,Dispatch.mark K b q N a' y' v' d D Y⟫_ℂ := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Turn
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The generated basis change acts on the whole grid of amplitudes
and both words, leaving the other word unexamined. -/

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

def twisted (dual : Bool) (y : PulseChoice) (X : GridAmplitudes k l p w (2*c)) :=
  fun b => twist (p:=p) (w:=w) (k:=k) (l:=l) dual y (X b)

theorem turned (U : Circuit n) (D : Cell k l p w c → Space n)
    (dual : Bool) (y : PulseChoice)
    (h : ∀ b (x : Pair k l p w), run U (D (b,x)) =
      joint (fun j => powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val j x.1)
        (fun j => D (b,j,x.2)))
    (X : GridAmplitudes k l p w (2*c)) :
    run U (joint (scan X) D) = joint (scan (twisted dual y X)) D := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual error on the left-hand word after the Walsh change. -/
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

theorem numericalLeft {δ t : ℝ} (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (hu : RowMove.Matrix.good coeff F (2^p) hr hb h δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y) q (fractionAt c) t v) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    tableDist K b q F (Loss.wave c dual y t) (f v) (f ((op.groupH k l).U t v)) ≤
      ‖v‖ * (((2^p:ℕ):ℝ) * δ) := by sorry

def wavesLeftAt (A C a : ℝ) (dual : Bool) (z i : ℕ) (v : Signal z) : Amplitudes A a false z :=
  wavesLeft (k:=population false z) (l:=population true z) (w:=localBits z)
    (2*depth A a z) ⟨groupBits z,rfl⟩ dual (label A C a dual z i) v

theorem boundLeft (i : ℕ)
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
    (v : Signal z) (hv : valid A C a dual z i θ' t H.1 v) :
    loss (A:=A) (C:=C) (a:=a) (dual:=dual) (z:=z)
        (Dynamic.onSide coeff A C a dual false z i) false θ' t u hL he
        (wavesLeftAt A C a dual z i v)
        (wavesLeftAt A C a dual z i (evolve A C a dual z i θ' t v)) ≤ budget A a z v := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual error on the right-hand word after the Walsh change. -/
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

theorem numericalRight {δ t : ℝ} (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (hu : RowMove.Matrix.good coeff F (2^p) hr hb h δ)
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y) q (fractionAt c) t v) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y
    tableDist K b q F (Loss.wave c dual y t) (f v) (f ((op.groupH k l).U t v)) ≤
      ‖v‖ * (((2^p:ℕ):ℝ) * δ) := by sorry

def wavesRightAt (A C a : ℝ) (dual : Bool) (z i : ℕ) (v : Signal z) : Amplitudes A a true z :=
  wavesRight (k:=population false z) (l:=population true z) (w:=localBits z)
    (2*depth A a z) ⟨groupBits z,rfl⟩ dual (label A C a dual z i) v

theorem boundRight (i : ℕ)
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
    (v : Signal z) (hv : valid A C a dual z i θ' t H.1 v) :
    loss (A:=A) (C:=C) (a:=a) (dual:=dual) (z:=z)
        (Dynamic.onSide coeff A C a dual true z i) true θ' t u hL he
        (wavesRightAt A C a dual z i v)
        (wavesRightAt A C a dual z i (evolve A C a dual z i θ' t v)) ≤ budget A a z v := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Reference Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Left physical pulse on square-summable families with an arbitrary external basis. -/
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

theorem referenceLeft (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a u m : Bool)
    (hy : ∀ i, (y i).1 = false) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : Summable (fun i => ‖x i‖^2))
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits A C L)) (t i) (x i)) :
    let d := Arithmetic.digits A C L
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := full k l K p w q d hb a u m
    let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
    let z := fun i => ((op i).groupH k l).U (t i) (x i)
    let src := fun i => sampleLeft K b q d (extra hb d) (H i) u (x i)
    let out := fun i => sampleLeft K b q d (extra hb d) (H i) u (z i)
    let δ := ((2^p:ℕ):ℝ)*Real.exp (-A*L)
    let D := fun i => estimate (2*d) δ u m (x i) (z i)
    let η := √(∑' i, (D i)^2)
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    Summable (fun i => (D i)^2) ∧
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Exchange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A change of the retained description preserves arbitrary
superpositions when its header partition and all bank records agree. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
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

theorem exchange (q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g)
    (a a' : Requests p g) (ha : PulseRoute.Unique a) (ha' : PulseRoute.Unique a')
    (x x' : ι → Source p w K) (u : ι → Bits m) (u' : ι → Bits s)
    (he : ∀ i, (bank (b^2) a (x i)).2 = (bank (b^2) a' (x' i)).2)
    (ht : ∀ i j, (bank (b^2) a (x i)).1 = (bank (b^2) a (x j)).1 ∧ u i = u j ↔
      (bank (b^2) a' (x' i)).1 = (bank (b^2) a' (x' j)).1 ∧ u' i = u' j)
    (d : Header (ticks c)) (B : ι → Fin g → Planes (2^w) (2*c)) (f h : ι → ℂ) :
    distance (Dispatch.dispatch K K p w b q c m hg F)
        (fun j => Dispatch.source K b q N a (x j) (u j) d (B j)) f h =
      distance (Dispatch.dispatch K K p w b q c s hg F)
        (fun j => Dispatch.source K b q N a' (x' j) (u' j) d (B j)) f h := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Rotate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialize the coherent basis-change law to the real word register
and physical gate sequence selected by a chronological address. -/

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

theorem edit (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs side z) (b : Letters side z) :
    Dynamic.changeWord (input A C a dual z θ t u (pair side z hL x)) side b =
      input A C a dual z θ t u (pair side z hL (b,x.2)) := by sorry

theorem entry (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs side z) :
    Dynamic.coefficient (input A C a dual z θ t u (pair side z hL x)) side hL i =
      fun b => powerMatrix (population side z) (op A C a dual z i).change.val b x.1 := by sorry

theorem activated (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Grid A a z) (x : Pairs side z) :
    let D := vector A C a dual side z θ t u hL he
    run (Dynamic.rotate A C a dual side z i) (D (b,x)) =
      joint (fun j => powerMatrix (population side z) (op A C a dual z i).change.val j x.1)
        (fun j => D (b,j,x.2)) := by sorry

theorem rotated (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (X : Amplitudes A a side z) :
    let F := assemble A C a dual side z θ t u hL he
    run (Dynamic.rotate A C a dual side z i) (F X) = F (twisted dual (label A C a dual z i) X) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Reference Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Right physical pulse on square-summable families with an arbitrary external basis. -/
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

theorem referenceRight (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a u m : Bool)
    (hy : ∀ i, (y i).1 = true) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : Summable (fun i => ‖x i‖^2))
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits A C L)) (t i) (x i)) :
    let d := Arithmetic.digits A C L
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := full l k K p w q d hb a u m
    let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
    let z := fun i => ((op i).groupH k l).U (t i) (x i)
    let src := fun i => sampleRight K b q d (extra hb d) (H i) u (x i)
    let out := fun i => sampleRight K b q d (extra hb d) (H i) u (z i)
    let δ := ((2^p:ℕ):ℝ)*Real.exp (-A*L)
    let D := fun i => estimate (2*d) δ u m (x i) (z i)
    let η := √(∑' i, (D i)^2)
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    Summable (fun i => (D i)^2) ∧
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Referred
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct comparison to the variable-length tag semantics. All spare
letters, the mask and the untouched word survive coherent routing. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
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

def memory (x a : Initial p w K) := code ((x.1,keep x.1 x.2),a)

theorem mem_iff (x a y d : Initial p w K) :
    memory x a = memory y d ↔ x.1 = y.1 ∧ keep x.1 x.2 = keep y.1 y.2 ∧ a = d := by sorry

theorem ref_iff (u : Requests p g) (hu : PulseRoute.Unique u) (b : ℕ)
    (x a y d : Initial p w K) :
    (bank b (list u) (source x)).1 = (bank b (list u) (source y)).1 ∧
        plain (source a) = plain (source d) ↔
    (bank b (slots u) (tag x.1 x.2)).1 = (bank b (slots u) (tag y.1 y.2)).1 ∧
        memory x a = memory y d := by sorry

theorem referred (q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g) (u : Requests p g)
    (hu : PulseRoute.Unique u) (x a : ι → Initial p w K)
    (d : Header (ticks c)) (B : ι → Fin g → Planes (2^w) (2*c)) (f h : ι → ℂ) :
    distance (Dispatch.dispatch K K (p+1) w b q c (raw K (p+1) w) hg F)
        (fun j => Dispatch.source K b q N (list u) (source (x j))
          (plain (source (a j))) d (B j)) f h =
      distance (Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) hg F)
        (fun j => Dispatch.source K b q N (slots u) (tag (x j).1 (x j).2)
          (memory (x j) (a j)) d (B j)) f h := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both orientations use the same materialized state. The interchange
below is a change of summation variable only. -/

set_option autoImplicit false
set_option maxHeartbeats 210000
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

def pairsSwap (k l p w c : ℕ) : Cell k l p w c ≃ Cell l k p w c :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

def weighted (D : Cell k l p w c → Space n) (X : GridAmplitudes k l p w (2*c)) :=
  ∑ i, scan X i • D i

theorem as_weighted (side : Bool)
    (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (X : Amplitudes A a side z) :
    assemble A C a dual side z θ t u hL he X =
      weighted (vector A C a dual side z θ t u hL he) X := by sorry

theorem exchanged (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Bundle A a true z) :
    vector A C a dual true z θ t u hL he b =
      vector A C a dual false z θ t u hL he (b.1,b.2.swap) := by sorry

theorem transpose (D : Cell k l p w c → Space n) (E : Cell l k p w c → Space n)
    (h : ∀ b, E b = D (pairsSwap l k p w c b)) (d : Bool) (v : W k l (2^p) (2^w)) :
    weighted D (dataLeft (2*c) d v) =
      weighted E (dataRight (2*c) d v) := by sorry

def encode (A C a : ℝ) (dual : Bool) (z : ℕ) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (d : Bool) (v : Signal z) :=
  assemble A C a dual false z θ t u hL he
    (dataLeft (k:=population false z) (l:=population true z) (p:=groupBits z) (w:=localBits z) (2*depth A a z) d v)

theorem interchangeable (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (d : Bool) (v : Signal z) :
    encode A C a dual z θ t u hL he d v =
      assemble A C a dual true z θ t u hL he
        (dataRight (k:=population false z) (l:=population true z) (p:=groupBits z) (w:=localBits z) (2*depth A a z) d v) := by sorry

theorem matrix_left (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (v : W k l (2^p) (2^w)) (c : ℕ) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    twisted dual y (dataLeft (2*c) op.momentum v) =
      wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y v := by sorry

theorem matrix_right (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (v : W k l (2^p) (2^w)) (c : ℕ) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    twisted dual y (dataRight (2*c) op.momentum v) =
      wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y v := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Issued
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary printer for the complete pulse, its inverse, and their exact marked costs. -/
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

def Issued (k l K p w q d : ℕ) (hb : 2 ≤ b) (a u v : Bool) : Prop :=
  let W := BinaryKey.width
  let F := BinaryKey.program
  let z := BinaryKey.key k l K p w b q d a u v
  let Z := full k l K p w q d hb a u v
  let T := Deploy.table hb d
  let P := expense k K p w b d a
  (Fast W ∧ Uniform parameters W F ∧ Uniform parameters W (fun j => dagger (F j))) ∧
  (W z = area k l K p w q d hb ∧ HEq (F z) Z ∧ HEq (dagger (F z)) (dagger Z)) ∧
  (Trace (ctrl hb d) Z (2^p*q) ∧ Trace (dagger (ctrl hb d)) (dagger Z) (2^p*q) ∧
    Trace (dagger T) Z (2^p*q) ∧ Trace T (dagger Z) (2^p*q) ∧
    Trace (Echo.Local.selected T) Z (2^p*q) ∧
    Trace (dagger (Echo.Local.selected T)) (dagger Z) (2^p*q)) ∧
  (∃ t ≤ P, Z.length = t+2^p*q*(ctrl hb d).length) ∧
    Z.length ≤ P + 2^p*q*(30*T.length) ∧
    Z.length ≤ P + 2^p*q*(30*(64000000000000*b^5*d^3)) ∧ (dagger Z).length = Z.length

theorem issue (k l K p : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L) (he : (b:ℝ) ≤ Real.exp (C*L))
    (a u v : Bool) : Issued k l K p w q (Arithmetic.digits A C L) hb a u v := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Rest
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The variable-frame spectator is the unqueried portion of the
physical bank together with the actual inactive letters and mask. -/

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
variable (C : Frame p w K k) (D : Frame p w K l)

def word (x : Dispatch.Pair k l p w) := tag (C.fill x.1).1 (C.fill x.1).2

def heldPair (x : Dispatch.Pair k l p w) := memory (C.fill x.1) (D.fill x.2)

def label (a : Requests p g) (i : Fin g) (b : ℕ) (x : Dispatch.Pair k l p w) :
    Bits (idleWidth K p w g b i) := code (D.fill x.2,C.rest a i (b^2) x.1)

theorem label_eq (a : Requests p g) (i : Fin g) (b : ℕ) (x y : Dispatch.Pair k l p w) :
    label C D a i b x = label C D a i b y ↔
      (bank (b^2) (slots a) (word C x)).1 = (bank (b^2) (slots a) (word C y)).1 ∧
      heldPair C D x = heldPair C D y ∧
      ∀ j, j ≠ i → (bank (b^2) (slots a) (word C x)).2 j =
        (bank (b^2) (slots a) (word C y)).2 j := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Close a generated Walsh sandwich in both directions without any
hypothesis on the action outside its physical input sector. -/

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

theorem sandwich (V U : Circuit n) (i o : Space n) (d : ι → Space n) (f h : ι → ℂ)
    (δ : ℝ) (hi : run V i = joint f d) (ho : run V o = joint h d) (hd : distance U d f h ≤ δ) :
    Two (Interlock.close V U) i o δ := by sorry

theorem before (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (v : Signal z) (X Y : Amplitudes A a side z)
    (h : encode A C a dual z θ t u hL he (op A C a dual z i).momentum v =
      assemble A C a dual side z θ t u hL he X)
    (hy : twisted dual (label A C a dual z i) X = Y) :
    run (Dynamic.rotate A C a dual side z i)
        (encode A C a dual z θ t u hL he (op A C a dual z i).momentum v) =
      joint (scan Y) (vector A C a dual side z θ t u hL he) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Algorithm Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.2 acting on the first word, including both coordinate changes, generation and cost. -/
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

theorem algorithmLeft (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a u m : Bool)
    (hy : ∀ i, (y i).1 = false) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : Summable (fun i => ‖x i‖^2))
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits A C L)) (t i) (x i)) :
    let d := Arithmetic.digits A C L
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := full k l K p w q d hb a u m
    let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
    let z := fun i => ((op i).groupH k l).U (t i) (x i)
    let src := fun i => sampleLeft K b q d (extra hb d) (H i) u (x i)
    let out := fun i => sampleLeft K b q d (extra hb d) (H i) u (z i)
    let δ := ((2^p:ℕ):ℝ)*Real.exp (-A*L)
    let D := fun i => estimate (2*d) δ u m (x i) (z i)
    let η := √(∑' i, (D i)^2)
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    Issued k l K p w q d hb a u m ∧
    Summable (fun i => (D i)^2) ∧
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Updated
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Replacing a live row is an isometry on each spectator subspace.
These subspaces remain pairwise orthogonal after all row operations. -/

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
variable (C : Frame p w K k) (D : Frame p w K l)

def updated (b q N : ℕ) (a : Requests p g) (i : Fin g) (x : Dispatch.Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c))
    (X : Space (frame K g K w b q c N)) :=
  Dispatch.mark K b q N (slots a) (word C x) (heldPair C D x) v z
    (state (Hot.rows g (frame K g K w b q c N))
      (Function.update (fun j => ket (fields K b q N (slots a) (word C x) v z j)) i X))

theorem compare_updated (b q N : ℕ) (a : Requests p g) (i : Fin g) (x y : Dispatch.Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c))
    (X Y : Space (frame K g K w b q c N)) :
    ⟪updated C D b q N a i x v z X,updated C D b q N a i y v z Y⟫_ℂ =
      if label C D a i b x = label C D a i b y then ⟪X,Y⟫_ℂ else 0 := by sorry

def stack (b q c N : ℕ) (a : Requests p g) (i : Fin g) (x : Dispatch.Pair k l p w)
    (X : Space (frame K g K w b q c N)) :=
  tagged (label C D a i b x) (restoredRow K K g w b q c N X)

theorem replace (b q N : ℕ) (a : Requests p g) (i : Fin g)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c))
    (x y : Dispatch.Pair k l p w → Space (frame K g K w b q c N))
    (f h : Dispatch.Pair k l p w → ℂ) :
    ‖(∑ j, f j • updated C D b q N a i j v z (x j)) -
      ∑ j, h j • updated C D b q N a i j v z (y j)‖ =
    ‖(∑ j, f j • stack C D b q c N a i j (x j)) -
      ∑ j, h j • stack C D b q c N a i j (y j)‖ := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Including both Walsh basis changes preserves the full error
on the joint superposition, as well as its inverse. -/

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

theorem fold (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (Y : Signal z → Amplitudes A a side z)
    (h : ∀ v, run (Dynamic.rotate A C a dual side z i)
        (encode A C a dual z θ t u hL he (op A C a dual z i).momentum v) =
      joint (scan (Y v)) (vector A C a dual side z θ t u hL he))
    (v : Signal z)
    (hv : loss (A:=A) (C:=C) (a:=a) (dual:=dual) (z:=z)
        (Dynamic.onSide coeff A C a dual side z i) side θ t u hL he
        (Y v) (Y (evolve A C a dual z i θ t v)) ≤ budget A a z v) :
    let E := encode A C a dual z θ t u hL he (op A C a dual z i).momentum
    Two (Interlock.close (Dynamic.rotate A C a dual side z i)
      (Dynamic.onSide coeff A C a dual side z i)) (E v) (E (evolve A C a dual z i θ t v))
      (budget A a z v) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Algorithm Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.2 acting on the second word, including both coordinate changes, generation and cost. -/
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

theorem algorithmRight (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {I : Type v} (dual : I → Bool) (y : I → PulseChoice) (t : I → ℝ) (a u m : Bool)
    (hy : ∀ i, (y i).1 = true) (ha : ∀ i, (y i).2.1 = a)
    (hm : ∀ i, (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)).momentum = m)
    (ht : ∀ i, |t i| ≤ 1)
    (x : I → W k l (2^p) (2^w)) (hx : Summable (fun i => ‖x i‖^2))
    (hv : ∀ i, Promise k l hr (chosen (2^w) ⟨p,rfl⟩ (dual i) (y i))
      q (Deploy.fractionAt (Arithmetic.digits A C L)) (t i) (x i)) :
    let d := Arithmetic.digits A C L
    let op := fun i => chosen (2^w) ⟨p,rfl⟩ (dual i) (y i)
    let V := full l k K p w q d hb a u m
    let H := fun i => PulseSlot.header (dual i) (y i) (clockWord (ticks d) (t i))
    let z := fun i => ((op i).groupH k l).U (t i) (x i)
    let src := fun i => sampleRight K b q d (extra hb d) (H i) u (x i)
    let out := fun i => sampleRight K b q d (extra hb d) (H i) u (z i)
    let δ := ((2^p:ℕ):ℝ)*Real.exp (-A*L)
    let D := fun i => estimate (2*d) δ u m (x i) (z i)
    let η := √(∑' i, (D i)^2)
    let ef := fun i => ‖run V (src i) - out i‖^2
    let er := fun i => ‖run (dagger V) (out i) - src i‖^2
    Issued l k K p w q d hb a u m ∧
    Summable (fun i => (D i)^2) ∧
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Stack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical row ordering matches the variable-frame table register
even when both the capacity and its count field exceed the occupied size. -/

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
variable (C : Frame p w K k) (D : Frame p w K l)

theorem stacked (b q N : ℕ) (a : Requests p g) (i : Fin g) (x : Dispatch.Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) :
    stack C D b q c N a i x (ket (fields K b q N (slots a) (word C x) v z i)) =
      ReachPad (Nat.add_le_add_left (fit K K g w b q c N) (idleWidth K p w g b i))
        (ket (tableBits C D a i b (v,z i) x.1 x.2)) := by sorry

theorem stack_run (b q c : ℕ) (a : Requests p g) (i : Fin g) (x : Dispatch.Pair k l p w)
    (F : Circuit (N+1)) (X : Space (frame K g K w b q c N)) :
    run (beside (idleWidth K p w g b i) (logicalRow K K g w b q c F))
      (stack C D b q c N a i x X) =
      stack C D b q c N a i x (run (physicalRow K K g w b q c F) X) := by sorry

theorem stacked_run (b q : ℕ) (a : Requests p g) (i : Fin g) (x : Dispatch.Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) (F : Circuit (N+1)) :
    stack C D b q c N a i x
        (run (physicalRow K K g w b q c F) (ket (fields K b q N (slots a) (word C x) v z i))) =
      run (beside (idleWidth K p w g b i) (logicalRow K K g w b q c F))
        (ReachPad (Nat.add_le_add_left (fit K K g w b q c N) (idleWidth K p w g b i))
          (ket (tableBits C D a i b (v,z i) x.1 x.2))) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Applied Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual selected left word, including forward and inverse
Walsh circuits, satisfies the reference pulse bound. -/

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

theorem mappedLeft (i : ℕ) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (hy : (label A C a dual z i).1 = false) (v : Signal z) :
    run (Dynamic.rotate A C a dual false z i)
        (encode A C a dual z θ t u hL he (op A C a dual z i).momentum v) =
      joint (scan (wavesLeftAt A C a dual z i v)) (vector A C a dual false z θ t u hL he) := by sorry

theorem executeLeft (i : ℕ)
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
    (v : Signal z) (hv : valid A C a dual z i θ' t H.1 v) :
    let E := encode A C a dual z θ' t u hL he (op A C a dual z i).momentum
    Two (Interlock.close (Dynamic.rotate A C a dual false z i)
      (Dynamic.onSide coeff A C a dual false z i)) (E v) (E (evolve A C a dual z i θ' t v))
      (budget A a z v) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Applied Right
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual selected right word, including forward and inverse
Walsh circuits, satisfies the reference pulse bound. -/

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

theorem mappedRight (i : ℕ) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (hy : (label A C a dual z i).1 = true) (v : Signal z) :
    run (Dynamic.rotate A C a dual true z i)
        (encode A C a dual z θ t u hL he (op A C a dual z i).momentum v) =
      joint (scan (wavesRightAt A C a dual z i v)) (vector A C a dual true z θ t u hL he) := by sorry

theorem executeRight (i : ℕ)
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
    (v : Signal z) (hv : valid A C a dual z i θ' t H.1 v) :
    let E := encode A C a dual z θ' t u hL he (op A C a dual z i).momentum
    Two (Interlock.close (Dynamic.rotate A C a dual true z i)
      (Dynamic.onSide coeff A C a dual true z i)) (E v) (E (evolve A C a dual z i θ' t v))
      (budget A a z v) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Design
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Installing an arbitrary physical tensor-power program at its own width. The only replicated list is the local controlled call. -/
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

abbrev wires (k l K p w b q d N : ℕ) :=
  widthAt k (2^p) K p w b q d (side l p w) (N+N)

def invoke (k l K p w b q d : ℕ) (T : Circuit N) : Circuit (wires k l K p w b q d N) :=
  dispatch k K p w b q d (side l p w) (live p) (trigger T)

def stage (k l K p w b q d : ℕ) (T : Circuit N) (a : Bool) :
    Circuit (wires k l K p w b q d N) :=
  conjugate k l K p w b q d (N+N) a (invoke k l K p w b q d T)

def circuit (k l K p w b q d : ℕ) (T : Circuit N) (a u v : Bool) :
    Circuit (wires k l K p w b q d N) :=
  let P := sourceMove k l K p w b q d (N+N) u v
  P ++ stage k l K p w b q d T a ++ dagger P

theorem direct (k l K p w q d : ℕ) (hb : 2 ≤ b) (a u v : Bool) :
    circuit k l K p w b q d (Deploy.table hb d) a u v = full k l K p w q d hb a u v := by sorry

theorem traces (k l K p w b q d : ℕ) (T : Circuit N) (a u v : Bool) :
    let V := circuit k l K p w b q d T a u v
    Trace (trigger T) V (2^p*q) ∧ Trace (dagger (trigger T)) (dagger V) (2^p*q) ∧
    Trace (dagger T) V (2^p*q) ∧ Trace T (dagger V) (2^p*q) ∧
    Trace (selected T) V (2^p*q) ∧
    Trace (dagger (selected T)) (dagger V) (2^p*q) := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Single row error in the original masked two-word Hilbert space. -/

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

def tabulate (b q N : ℕ) (a : Requests p g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X : PairAmp k l p w) (D : Line K g K w b q c N) :=
  ∑ x, X x • Dispatch.mark K b q N (slots a) (word A₀ x) (heldPair A₀ A₁ x) v z
    (run D (state (Hot.rows g (frame K g K w b q c N))
      (fun j => ket (fields K b q N (slots a) (word A₀ x) v z j))))

theorem table_before (b q N : ℕ) (a : Requests p g) (i : Fin g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X : PairAmp k l p w) :
    tabulate A₀ A₁ b q N a v z X [] = ∑ x, X x • updated A₀ A₁ b q N a i x v z
      (ket (fields K b q N (slots a) (word A₀ x) v z i)) := by sorry

theorem table_after (b q : ℕ) (a : Requests p g) (i : Fin g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X : PairAmp k l p w) (F : Circuit (N+1)) :
    tabulate A₀ A₁ b q N a v z X (atRow K K w b q c i F) =
      ∑ x, X x • updated A₀ A₁ b q N a i x v z
        (run (physicalRow K K g w b q c F) (ket (fields K b q N (slots a) (word A₀ x) v z i))) := by sorry

theorem table_norm (b q : ℕ) (a : Requests p g) (i : Fin g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X Y : PairAmp k l p w) (F : Circuit (N+1)) :
    ‖tabulate A₀ A₁ b q N a v z X (atRow K K w b q c i F) - tabulate A₀ A₁ b q N a v z Y []‖ =
      ‖defect (beside (idleWidth K p w g b i) (logicalRow K K g w b q c F))
        (Nat.add_le_add_left (fit K K g w b q c N) (idleWidth K p w g b i))
        (PulseSlot.Variable.tableState A₀ A₁ a i b (v,z i) X) (PulseSlot.Variable.tableState A₀ A₁ a i b (v,z i) Y)‖ := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological physical pulse, including the true choice of word,
Walsh axis and time, on the entire sampled reference state. -/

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

theorem act (i : ℕ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ')
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ')
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1)
    (hk : population false z ≤ limit z) (hl : population true z ≤ limit z)
    (he : slots z = 2^groupBits z)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (v : Signal z) (hv : valid A C a dual z i θ' t H.1 v) :
    let E := encode A C a dual z θ' t u hL he (op A C a dual z i).momentum
    Two (Dynamic.pulse coeff A C a dual z i) (E v)
      (E (evolve A C a dual z i θ' t v)) (budget A a z v) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary uniform transformation of a tensor-power printer. The same input is passed to the subroutine and its adjoint. -/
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

theorem generated (hk : Fast S) (hl : Fast T) (hK : Fast J)
    (hp : Fast P) (hw : Fast R) (hg : Fast (fun z => 2^P z)) (hr : Fast (fun z => 2^R z))
    (hB : Fast B') (hq : Fast Q) (hq₁ : ∀ z, 1 ≤ Q z) (hd : Fast D)
    (ha : Fast A₀) (hu : Fast U) (hv : Fast V) (hd₀ : ∀ z, 0 < D z)
    (hj : Fast Y) (hf : Uniform parameters Y Z) :
    let w := fun z => wires (S z) (T z) (J z) (P z) (R z) (B' z) (Q z) (D z) (Y z)
    let F := fun z => circuit (S z) (T z) (J z) (P z) (R z) (B' z) (Q z) (D z) (Z z)
      (A₀ z) (U z) (V z)
    Fast w ∧ Uniform parameters w F ∧ Uniform parameters w (fun z => dagger (F z)) := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Orthogonality of the retained grid and exact squared masked row loss. -/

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

theorem table_orthogonal (b q N : ℕ) (a : Requests p g)
    (v : Header (ticks c)) (X Y : PairAmp k l p w)
    {z y : Axis g (2^w) → ZMod (2^(2*c))} (hn : z ≠ y)
    (C D : Line K g K w b q c N) :
    ⟪tabulate A₀ A₁ b q N a v (samples z) X C,
      tabulate A₀ A₁ b q N a v (samples y) Y D⟫_ℂ = 0 := by sorry

def grid (b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X : GridAmplitudes k l p w (2*c)) (D : Line K (2^p) K w b q c N) :=
  ∑ z, tabulate A₀ A₁ b q N a v (samples z) (X z) D

theorem separated (b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (C D : Line K (2^p) K w b q c N) :
    ‖grid A₀ A₁ b q N a v X C - grid A₀ A₁ b q N a v Y D‖^2 =
      ∑ z, ‖tabulate A₀ A₁ b q N a v (samples z) (X z) C - tabulate A₀ A₁ b q N a v (samples z) (Y z) D‖^2 := by sorry

theorem grid_loss_raw (b q : ℕ) (i : Word p) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    ‖grid A₀ A₁ b q N (allGroups p) v X (atRow K K w b q c i F) -
      grid A₀ A₁ b q N (allGroups p) v Y []‖^2 =
    ∑ z, ‖defect (beside (idleWidth K p w (2^p) b i) (logicalRow K K (2^p) w b q c F))
      (Nat.add_le_add_left (fit K K (2^p) w b q c N) (idleWidth K p w (2^p) b i))
      (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (v,samples z i) (X z))
      (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (v,samples z i) (Y z))‖^2 := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical Fourier grid change extends across the whole retained
command and data register. Its two errors are the exact change defects. -/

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

def cell (m n g s : ℕ) (he : g = 2^p)
    (f : Pair k l p w → Bits (m+n*span c)) (j : Cell k l p w c) :=
  attachAll m n g (2^w) c s (Loss.observed (Fin.cast he) j.1) (ket (f j.2))

def changeLoss (U : Circuit m) (x y : Space m) := ‖run U x-y‖

theorem registers (m n s : ℕ)
    (f : Pair k l p w → Bits (m+n*span c)) (hf : Function.Injective f) :
    Records (fun (i : Pair k l p w) b => cell m n (2^p) s rfl f (b,i)) := by sorry

theorem moved (m n s : ℕ) (he : g = 2^p) (hc : 0 < c)
    (f : Pair k l p w → Bits (m+n*span c)) (hf : Function.Injective f)
    (u v : Bool) (x : W k l (2^p) (2^w)) :
    let Y := fun d => weighted (cell m n g s he f) (dataLeft (2*c) d x)
    let U := Dispatch.Coordinate.lift s (installed m n g (2^w) c u v)
    changeLoss U (Y u) (Y v) = Dispatch.Coordinate.loss (2*c) u v x := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The exact extra charge is the complete overhead of the pulse with an empty replacement, independent of tensor gate count. -/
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

def ordinary (k l K p w b q d N : ℕ) (a u v : Bool) :=
  (circuit k l K p w b q d ([] : Circuit N) a u v).length

theorem charge (k l K p w b q d : ℕ) (T : Circuit N) (a u v : Bool) :
    (circuit k l K p w b q d T a u v).length =
      ordinary k l K p w b q d N a u v + 2^p*q*(trigger T).length := by sorry

theorem stage_cost (k l K p : ℕ) (hr : 2*2^w ≤ b) (hq : 0 < q)
    (hd : 0 < d) (T : Circuit N) (a : Bool) :
    (stage k l K p w b q d T a).length ≤
      Ma.budget k K p w b d a + 2^p*q*(trigger T).length := by sorry

theorem cost (k l K p : ℕ) (hr : 2*2^w ≤ b) (hq : 0 < q) (hd : 0 < d)
    (T : Circuit N) (a u v : Bool) :
    let Z := circuit k l K p w b q d T a u v
    let P := expense k K p w b d a
    ordinary k l K p w b q d N a u v ≤ P ∧
      Z.length ≤ P + 2^p*q*(30*T.length) ∧ (dagger Z).length = Z.length := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Suffix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A product of all actual row operations preserves prior joint-state errors. -/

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

theorem table_suffix (b q N : ℕ) (a : Requests p g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X Y : PairAmp k l p w)
    (C D V : Line K g K w b q c N) :
    ‖tabulate A₀ A₁ b q N a v z X (C++V) - tabulate A₀ A₁ b q N a v z Y (D++V)‖ =
      ‖tabulate A₀ A₁ b q N a v z X C - tabulate A₀ A₁ b q N a v z Y D‖ := by sorry

theorem suffix (b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (C D V : Line K (2^p) K w b q c N) :
    ‖grid A₀ A₁ b q N a v X (C++V) - grid A₀ A₁ b q N a v Y (D++V)‖ =
      ‖grid A₀ A₁ b q N a v X C - grid A₀ A₁ b q N a v Y D‖ := by sorry

theorem combine {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b q : ℕ) (v : Header (ticks c)) (F : Circuit (N+1))
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E) (x : E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      let y := groupProduct T l x
      ‖grid A₀ A₁ b q N (allGroups p) v (f y) (atRow K K w b q c i F) -
        grid A₀ A₁ b q N (allGroups p) v (f (T i y)) []‖ ≤ ε) (is : List (Word p)) :
    ‖grid A₀ A₁ b q N (allGroups p) v (f x)
        (PulseGrid.chain (fun i : Word p => atRow K K w b q c i F) is) -
      grid A₀ A₁ b q N (allGroups p) v (f (groupProduct T is x)) []‖ ≤ is.length*ε := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Grid Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The orthogonal labels in the grid error lemma are the actual
shuffled data and walk seed, together with their timing registers. -/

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

def signalBits (A C a : ℝ) (dual : Bool) (x : Input)
    (θ : Times A C a dual x) (t : ClockInput A C x)
    (u : Bits (Opening.seed a x)) (d : Bits (Opening.data x)) :=
  join (record A C a dual x θ t (join d u ∘ (RawShuffle.perm a x).symm))
    (Port.snapshot A C a dual x t θ)

theorem signal_inj (θ : Times A C a dual x) (t : ClockInput A C x)
    (u : Bits (Opening.seed a x)) :
    Function.Injective (signalBits A C a dual x θ t u) := by sorry

theorem signal_ket (θ : Times A C a dual x) (t : ClockInput A C x)
    (u : Bits (Opening.seed a x)) (d : Bits (Opening.data x)) :
    Interlock.loaded A C a dual x θ t
      (PulseRoutePlace.transport (RawShuffle.perm a x) (ket (join d u))) =
      ket (signalBits A C a dual x θ t u d) := by sorry

def codeAt (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs false z) :=
  signalBits A C a dual (Fan.Request.input z) θ t u (pair false z hL x)

theorem code_inj (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) :
    Function.Injective (codeAt A C a dual z θ t u hL) := by sorry

theorem vector_eq (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z) :
    vector A C a dual false z θ t u hL he =
      cell (prefixSize A C a dual z) (Fan.Request.count A C a dual z)
        (slots z) (Dynamic.scratch A a z) he (codeAt A C a dual z θ t u hL) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Certified
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Input convention for the real physical subprogram. Both the direct routine and the Section 8 interface enter on actual ordered wires. -/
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

def Valid (hb : 2 ≤ b) (d : ℕ) (T : Circuit N) (ε : ℝ) :=
  ∃ h : outSize b (Deploy.fractionAt d+3) ≤ N,
    Guard.Solves hb (physical_room (Deploy.order b d).symm h) (logical (Deploy.order b d) h T) ε

theorem certified (hb : 2 ≤ b) (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L) :
    Valid hb (digits A C L) (Deploy.table hb (digits A C L)) (Real.exp (-(A+1+C+2)*L)) := by sorry

theorem encode (hb : 2 ≤ b) {h : Guard.widthAt b (Deploy.fractionAt d) ≤ N}
    {T : Circuit N} (hs : Guard.Solves hb h T δ) :
    Valid hb d (ordered (Deploy.order b d) h T) δ := by sorry

theorem installed (K g : ℕ) (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hK : 0 < K) (hr : 0 < r)
    (hq : 0 < q) (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {T : Circuit N} (hs : Valid hb (digits A C L) T (Real.exp (-(A+1+C+2)*L))) :
    let d := digits A C L
    let e := cellOrder K r b d
    let U := token coeff K r b q d (trigger T)
    ∃ h, CellWorks hrb hb (physical_room e.symm h) (logical e h U) g q (Real.exp (-A*L)) := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical norm equals the full variable-frame grid defect. -/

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

def logicalLoss (b : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice) (u : BitVec (τ+2))
    (X Y : GridAmplitudes k l p w κ) (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (T : Circuit M) :=
    let f := inputGrid A₀ A₁ (κ:=κ) (allGroups p) i b i dual y u
    let n := idleWidth K p w (2^p) b i
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n T)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f X) (f Y)‖

theorem via_table (b : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice)
    (u : BitVec (τ+2)) (X Y : GridAmplitudes k l p w κ)
    (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (T : Circuit M) :
    logicalLoss A₀ A₁ b i dual y u X Y e T ^2 =
      ∑ z, ‖defect (beside (idleWidth K p w (2^p) b i) T)
        (Nat.add_le_add_left e (idleWidth K p w (2^p) b i))
        (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (signals i dual y u z) (X z))
        (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (signals i dual y u z) (Y z))‖^2 := by sorry

theorem convert (b : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice)
    (u : BitVec (τ+2)) (X Y : GridAmplitudes k l p w κ)
    (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (T : Circuit M) (x : ℝ) (hx : 0 ≤ x)
    (h : x^2 =
      ∑ z, ‖defect (beside (idleWidth K p w (2^p) b i) T)
        (Nat.add_le_add_left e (idleWidth K p w (2^p) b i))
        (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (PulseSlot.header dual y u,samples z i) (X z))
        (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (PulseSlot.header dual y u,samples z i) (Y z))‖^2) : x = logicalLoss A₀ A₁ b i dual y u X Y e T := by sorry

theorem grid_loss (b q : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice) (u : BitVec (ticks c+2)) (X Y : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    ‖grid A₀ A₁ b q N (allGroups p) (PulseSlot.header dual y u) X (atRow K K w b q c i F) -
      grid A₀ A₁ b q N (allGroups p) (PulseSlot.header dual y u) Y []‖ =
    logicalLoss A₀ A₁ (M:=rowSize K (2^widthN (K+2^p)) (2^(w+1)) (2^w) b q c N) b i dual y u X Y (fit K K (2^p) w b q c N) (logicalRow K K (2^p) w b q c F) := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Grid Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact coordinate-change loss for the emitted physical switch,
with retained timing and original-alphabet data at the same position. -/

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

theorem momentum (dual : Bool) (y : PulseChoice) (p w : ℕ) :
    (chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y).momentum = y.2.2.1 := by sorry

theorem grid_motion (i : ℕ) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z) (v : Signal z) :
    let E := encode A C a dual z θ t u hL he
    let d := (op A C a dual z i).momentum
    changeLoss (Dynamic.change A C a dual z i) (E false v) (E d v) =
      Dispatch.Coordinate.loss (2*depth A a z) false d v := by sorry

theorem triangle (x y z : Space n) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by sorry

theorem prism (U V : Circuit n) (x y v w : Space n) (a b c : ℝ)
    (hx : changeLoss U x v = a) (hy : changeLoss U y w = c)
    (h : Two V v w b) : Two (Interlock.close U V) x y (a+b+c) := by sorry

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert First
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! End-to-end first-word accuracy of the installed local routine and of its adjoint. -/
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

theorem implementLeft (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {T : Circuit N} (hs : Valid hb (digits A C L) T (Real.exp (-(A+1+C+2)*L)))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1)
    (u : Bool) (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y)
      q (Deploy.fractionAt (Arithmetic.digits A C L)) t v) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let v' := (op.groupH k l).U t v
    let V := circuit k l K p w b q d T y.2.1 u op.momentum
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := sampleLeft K b q d (N+N) E u v
    let z := sampleLeft K b q d (N+N) E u v'
    let ε := loss (2*d) u op.momentum v + ‖v‖ * (((2^p:ℕ):ℝ) * Real.exp (-A*L)) +
      loss (2*d) u op.momentum v'
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by sorry

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Waves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both word orientations, for each actual occupied frame. -/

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

theorem waveLeft (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ H) (U : Circuit H)
    (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (t : ℝ) (a : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y
    logicalLoss A₀ A₁ b a dual y (clockWord τ t) (f v) (f (guardedBlock k l op b t a v)) e V =
      PulseCompact.groupCost hr hb h U hg a dual y hk hl t v := by sorry

theorem waveRight (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ H) (U : Circuit H)
    (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (t : ℝ) (a : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y
    logicalLoss A₁ A₀ b a dual y (clockWord τ t) (f v) (f (guardedBlock k l op b t a v)) e V =
      PulseCompact.groupCost hr hb h U hg a dual y hk hl t v := by sorry

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
