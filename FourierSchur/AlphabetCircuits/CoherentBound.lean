import FourierSchur.PulseGeneration.RouteSwitchMass
import FourierSchur.PulseCircuits.VariableVacuum
import FourierSchur.AlphabetCircuits.InterlockApplication

-- Original Alphabet Coherent Bound
section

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

theorem coefficients : Request.valid coeff := coefficient_plan.choose_spec.2.2.2

theorem gate (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    Request.guaranteed coeff A a z H.1 (gates A a z) :=
  Request.calibrate coefficients ha hA z H hD _ (Device.solved ha hA z H.1)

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
    (t : ClockInput A C (Fan.Request.input z)) : |time A C a dual z i θ' t| ≤ 1 :=
  (witnessed hr hs t (Series.atTime A C a dual (Fan.Request.input z) i)).1

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Stable
section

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

theorem loss_bound (κ : ℕ) (u v : Bool) (x : W k l g r) : loss κ u v x ≤ 2*‖x‖ := by
  unfold loss PulseGrid.changeDefect
  refine (PulseGrid.coordDiff_le _ _ _ _ _ _).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map,two_mul ‖x‖]
  exact add_le_add (PulseGrid.encodeBasis_norm _ _ _) (PulseGrid.encodeBasis_norm _ _ _)

theorem loss_resolved (hN : Even (2^κ : ℕ)) (hn : 16 ≤ 2^κ)
    (u v : Bool) (x : W k l g r) :
    loss κ u v x ≤ ∑ m : Axis g r, 12 * Grid.spacing (2^κ) * (‖x‖ +
        ‖PulseGrid.qPhysical k l false m x‖ + ‖PulseGrid.qPhysical k l true m x‖) := by
  unfold loss PulseGrid.changeDefect
  exact (PulseGrid.coordDiff_le _ _ _ _ _ _).trans
    (PulseGrid.graph_error _ hN hn _ (all_axes _ _).1 (all_axes _ _).2 x)

def estimate (κ : ℕ) (δ : ℝ) (u v : Bool) (x y : W k l g r) :=
  loss κ u v x + ‖x‖ * δ + loss κ u v y

theorem estimate_same (κ : ℕ) (δ : ℝ) (u : Bool) (x y : W k l g r) :
    estimate κ δ u u x y = ‖x‖ * δ := by simp [estimate,loss_self]

theorem estimate_bound (κ : ℕ) (hδ : 0 ≤ δ) (u v : Bool) (x y : W k l g r)
    (hy : ‖y‖ = ‖x‖) :
    0 ≤ estimate κ δ u v x y ∧ estimate κ δ u v x y ≤ ‖x‖ * (δ+4) := by
  unfold estimate
  constructor
  · unfold loss
    positivity
  · have hx := loss_bound κ u v x
    have hh := loss_bound κ u v y
    rw [hy] at hh
    linarith

universe z
open scoped Real
theorem sum_bound {I : Type z} {D F : I → ℝ}
    (hs : Summable (fun i => (D i)^2)) (h : ∀ i, 0 ≤ F i ∧ F i ≤ D i) :
    Summable (fun i => (F i)^2) ∧ √(∑' i, (F i)^2) ≤ √(∑' i, (D i)^2) := by
  simpa only [mul_one] using compare_reference (D:=F) (v:=D) (ε:=1)
    zero_le_one hs (fun i => by rw [mul_one]; exact h i)

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Rows
section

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
      Coherent.rows (Nat.le_refl K) b q N a' x' v B := by
  unfold Coherent.rows
  rw [Dispatch.rows_applied _ _ _ _ a ha,Dispatch.rows_applied _ _ _ _ a' ha']
  simp only [Dispatch.fields,Dispatch.entry,h]

theorem mark_of_iff (q N : ℕ) (a a' : Requests p g) (x y x' y' : Source p w K)
    (u v : Bits m) (u' v' : Bits s)
    (h : (bank (b^2) a x).1 = (bank (b^2) a y).1 ∧ u = v ↔
      (bank (b^2) a' x').1 = (bank (b^2) a' y').1 ∧ u' = v')
    (d : Header (ticks c)) (B D : Fin g → Planes (2^w) (2*c))
    (X Y : Space (g*Dispatch.frame K g K w b q c N)) :
    ⟪Dispatch.mark K b q N a x u d B X,Dispatch.mark K b q N a y v d D Y⟫_ℂ =
    ⟪Dispatch.mark K b q N a' x' u' d B X,Dispatch.mark K b q N a' y' v' d D Y⟫_ℂ := by
  rw [Dispatch.mark_product,Dispatch.mark_product]
  simp only [← ite_and,← and_assoc,h]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Turn
section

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
    run U (joint (scan X) D) = joint (scan (twisted dual y X)) D := by
  unfold joint
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  simp only [map_smul,h,joint,Finset.smul_sum,smul_smul,scan,twisted,twist,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Left
section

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
      ‖v‖ * (((2^p:ℕ):ℝ) * δ) :=
  (Dispatch.bindLeft hk hl hr hb F h hu dual y hy ht hδ v hv).1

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
        (wavesLeftAt A C a dual z i (evolve A C a dual z i θ' t v)) ≤ budget A a z v := by
  obtain ⟨e,hg⟩ := gate ha hA H hD
  have hd : 0 ≤ Request.error A a z := (Real.exp_pos _).le
  have h := numericalLeft (k:=population false z) (l:=population true z)
    (p:=groupBits z) (w:=localBits z) (b:=capacity z) (q:=Request.rounds z)
    (c:=depth A a z) (N:=Rack.workspace A a z) hk hl (Request.room z H.1)
    (Request.two z H.1) (trigger (gates A a z)) e hg dual (label A C a dual z i) hy
    (duration i hs hr t) hd v hv
  exact (pulse i false hr hs t u hL hk he (wavesLeftAt A C a dual z i v)
    (wavesLeftAt A C a dual z i (evolve A C a dual z i θ' t v))).trans_le h

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Right
section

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
      ‖v‖ * (((2^p:ℕ):ℝ) * δ) :=
  (Dispatch.bindRight hk hl hr hb F h hu dual y hy ht hδ v hv).1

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
        (wavesRightAt A C a dual z i (evolve A C a dual z i θ' t v)) ≤ budget A a z v := by
  obtain ⟨e,hg⟩ := gate ha hA H hD
  have hd : 0 ≤ Request.error A a z := (Real.exp_pos _).le
  have h := numericalRight (k:=population false z) (l:=population true z)
    (p:=groupBits z) (w:=localBits z) (b:=capacity z) (q:=Request.rounds z)
    (c:=depth A a z) (N:=Rack.workspace A a z) hk hl (Request.room z H.1)
    (Request.two z H.1) (trigger (gates A a z)) e hg dual (label A C a dual z i) hy
    (duration i hs hr t) hd v hv
  exact (pulse i true hr hs t u hL hl he (wavesRightAt A C a dual z i v)
    (wavesRightAt A C a dual z i (evolve A C a dual z i θ' t v))).trans_le h

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Reference Left
section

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
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  intro d op V H z src out δ D η ef er
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hD : Summable (fun i => (D i)^2) :=
    (compare_reference (v:=fun i => ‖x i‖) (D:=D) (ε:=δ+4)
      (by positivity) hx (fun i => estimate_bound (2*d) hd u m (x i) (z i)
        (((op i).groupH k l).U (t i) |>.norm_map _))).1
  have hs (i : I) :
      ‖run V (src i) - out i‖ ≤ D i ∧ ‖run (dagger V) (out i) - src i‖ ≤ D i := by
    have h := fullLeft hk hl hK hr hb hq hA hc hL hu he hq' (dual i) (y i)
      (hy i) (ht i) u (x i) (hv i)
    dsimp only at h
    unfold V D estimate
    rw [← ha i, ← hm i]
    unfold src out
    with_reducible exact h
  exact ⟨hD,sum_bound (F:=fun i => ‖run V (src i) - out i‖)
      hD (fun i => ⟨norm_nonneg _,(hs i).1⟩),
    sum_bound (F:=fun i => ‖run (dagger V) (out i) - src i‖)
      hD (fun i => ⟨norm_nonneg _,(hs i).2⟩)⟩

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Exchange
section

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
        (fun j => Dispatch.source K b q N a' (x' j) (u' j) d (B j)) f h := by
  let U := batch coeff g K (2^widthN (K+g)) (2^(w+1)) (2^w) b q c F
  let J := fun i => Coherent.rows (Nat.le_refl K) b q N a (x i) d (B i)
  let T := fun i X => Dispatch.mark K b q N a (x i) (u i) d (B i) X
  let S := fun i X => Dispatch.mark K b q N a' (x' i) (u' i) d (B i) X
  rw [Coherent.expose _ (Dispatch.expose K K p w b q c m N hg) _ _ _
    T (fun i => run U (J i)) J (fun i => Dispatch.output (Nat.le_refl K) hg b q F a ha
      (x i) (u i) d (B i))]
  have hr (i : ι) : J i = Coherent.rows (Nat.le_refl K) b q N a' (x' i) d (B i) :=
    rows_of_eq q N a a' ha ha' (x i) (x' i) (he i) d (B i)
  rw [Coherent.expose _ (Dispatch.expose K K p w b q c s N hg) _ _ _
    S (fun i => run U (J i)) J (fun i => by
      rw [hr]
      exact Dispatch.output (Nat.le_refl K) hg b q F a' ha' (x' i) (u' i) d (B i))]
  exact Dispatch.norm_exchange T S _ _ _ _ (fun i j =>
    mark_of_iff q N a a' (x i) (x j) (x' i) (x' j) (u i) (u j) (u' i) (u' j)
      (ht i j) d (B i) (B j))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Rotate
section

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
      input A C a dual z θ t u (pair side z hL (b,x.2)) :=
  congrArg (input A C a dual z θ t u) (modify side hL x b)

theorem entry (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs side z) :
    Dynamic.coefficient (input A C a dual z θ t u (pair side z hL x)) side hL i =
      fun b => powerMatrix (population side z) (op A C a dual z i).change.val b x.1 := by
  funext b
  unfold Dynamic.coefficient op label
  simp only [input,Interlock.Packet.data,(pair_at side hL x).1]

theorem activated (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Grid A a z) (x : Pairs side z) :
    let D := vector A C a dual side z θ t u hL he
    run (Dynamic.rotate A C a dual side z i) (D (b,x)) =
      joint (fun j => powerMatrix (population side z) (op A C a dual z i).change.val j x.1)
        (fun j => D (b,j,x.2)) := by
  intro D
  have h := Dynamic.rotate_run (input A C a dual z θ t u (pair side z hL x))
    side hL (view he b) i
  rw [entry] at h
  simp only [edit] at h
  exact h

theorem rotated (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (X : Amplitudes A a side z) :
    let F := assemble A C a dual side z θ t u hL he
    run (Dynamic.rotate A C a dual side z i) (F X) = F (twisted dual (label A C a dual z i) X) :=
  turned (Dynamic.rotate A C a dual side z i) (vector A C a dual side z θ t u hL he)
    dual (label A C a dual z i) (activated i side θ t u hL he) X

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Reference Right
section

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
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  intro d op V H z src out δ D η ef er
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hD : Summable (fun i => (D i)^2) :=
    (compare_reference (v:=fun i => ‖x i‖) (D:=D) (ε:=δ+4)
      (by positivity) hx (fun i => estimate_bound (2*d) hd u m (x i) (z i)
        (((op i).groupH k l).U (t i) |>.norm_map _))).1
  have hs (i : I) :
      ‖run V (src i) - out i‖ ≤ D i ∧ ‖run (dagger V) (out i) - src i‖ ≤ D i := by
    have h := fullRight hk hl hK hr hb hq hA hc hL hu he hq' (dual i) (y i)
      (hy i) (ht i) u (x i) (hv i)
    dsimp only at h
    unfold V D estimate
    rw [← ha i, ← hm i]
    unfold src out
    with_reducible exact h
  exact ⟨hD,sum_bound (F:=fun i => ‖run V (src i) - out i‖)
      hD (fun i => ⟨norm_nonneg _,(hs i).1⟩),
    sum_bound (F:=fun i => ‖run (dagger V) (out i) - src i‖)
      hD (fun i => ⟨norm_nonneg _,(hs i).2⟩)⟩

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Referred
section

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
    memory x a = memory y d ↔ x.1 = y.1 ∧ keep x.1 x.2 = keep y.1 y.2 ∧ a = d := by
  constructor
  · intro h
    have t := Encoding.inj h
    exact ⟨congrArg (fun x => x.1.1) t,congrArg (fun x => x.1.2) t,congrArg Prod.snd t⟩
  rintro ⟨h,e,rfl⟩
  unfold memory
  rw [e,h]

theorem ref_iff (u : Requests p g) (hu : PulseRoute.Unique u) (b : ℕ)
    (x a y d : Initial p w K) :
    (bank b (list u) (source x)).1 = (bank b (list u) (source y)).1 ∧
        plain (source a) = plain (source d) ↔
    (bank b (slots u) (tag x.1 x.2)).1 = (bank b (slots u) (tag y.1 y.2)).1 ∧
        memory x a = memory y d := by
  rw [header_iff x y hu b,mem_iff]
  exact ⟨fun ⟨⟨e,h,h'⟩,t⟩ => ⟨e,h,h',plain_inj t⟩,
    fun ⟨e,h,h',t⟩ => ⟨⟨e,h,h'⟩,congrArg (fun x => plain (source x)) t⟩⟩

theorem referred (q : ℕ) (F : Circuit (N+1)) (hg : 1 ≤ g) (u : Requests p g)
    (hu : PulseRoute.Unique u) (x a : ι → Initial p w K)
    (d : Header (ticks c)) (B : ι → Fin g → Planes (2^w) (2*c)) (f h : ι → ℂ) :
    distance (Dispatch.dispatch K K (p+1) w b q c (raw K (p+1) w) hg F)
        (fun j => Dispatch.source K b q N (list u) (source (x j))
          (plain (source (a j))) d (B j)) f h =
      distance (Dispatch.dispatch K K (p+1) w b q c (width (Pair p w K)) hg F)
        (fun j => Dispatch.source K b q N (slots u) (tag (x j).1 (x j).2)
          (memory (x j) (a j)) d (B j)) f h :=
  exchange (b:=b) q F hg (list u) (slots u) (unique hu) (slots_unique hu)
    (fun i => source (x i)) (fun i => tag (x i).1 (x i).2)
    (fun i => plain (source (a i))) (fun i => memory (x i) (a i))
    (fun i => rows_eq (x i) hu (b^2)) (fun i j => ref_iff u hu (b^2) (x i) (a i) (x j) (a j))
    d B f h

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Basis
section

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
      weighted (vector A C a dual side z θ t u hL he) X := rfl

theorem exchanged (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (b : Bundle A a true z) :
    vector A C a dual true z θ t u hL he b =
      vector A C a dual false z θ t u hL he (b.1,b.2.swap) := by
  have hp : pair true z hL b.2 = pair false z hL b.2.swap := by
    apply (oriented false z hL).injective
    rw [oriented_at]
    have he := pair_at true hL b.2
    have hx := congrArg₂ Prod.mk he.2 he.1
    have hs := (oriented false z hL).apply_symm_apply b.2.swap
    exact hx.trans hs.symm
  exact congrArg (fun d => Dynamic.state (input A C a dual z θ t u d) (view he b.1)) hp

theorem transpose (D : Cell k l p w c → Space n) (E : Cell l k p w c → Space n)
    (h : ∀ b, E b = D (pairsSwap l k p w c b)) (d : Bool) (v : W k l (2^p) (2^w)) :
    weighted D (dataLeft (2*c) d v) =
      weighted E (dataRight (2*c) d v) := by
  simp only [weighted,h]
  exact ((pairsSwap l k p w c).sum_comp
    (fun j => scan (dataLeft (2*c) d v) j • D j)).symm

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
        (dataRight (k:=population false z) (l:=population true z) (p:=groupBits z) (w:=localBits z) (2*depth A a z) d v) := by
  have h₁ := as_weighted (z:=z) (A:=A) (C:=C) (a:=a) (dual:=dual) false θ t u hL he
    (dataLeft (k:=population false z) (l:=population true z) (p:=groupBits z) (w:=localBits z) (2*depth A a z) d v)
  have h₂ := as_weighted (z:=z) (A:=A) (C:=C) (a:=a) (dual:=dual) true θ t u hL he
    (dataRight (k:=population false z) (l:=population true z) (p:=groupBits z) (w:=localBits z) (2*depth A a z) d v)
  have h := transpose (k:=population false z) (l:=population true z) (p:=groupBits z)
    (w:=localBits z) (c:=depth A a z) (vector A C a dual false z θ t u hL he)
    (vector A C a dual true z θ t u hL he) (exchanged θ t u hL he) d v
  exact h₁.trans (h.trans h₂.symm)

theorem matrix_left (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (v : W k l (2^p) (2^w)) (c : ℕ) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    twisted dual y (dataLeft (2*c) op.momentum v) =
      wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y v := by
  intro op
  funext b
  exact twist_left dual y hy (PulseGrid.average (basisMap k l (2^p) (2^w) op.momentum v) b)

theorem matrix_right (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (v : W k l (2^p) (2^w)) (c : ℕ) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    twisted dual y (dataRight (2*c) op.momentum v) =
      wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y v := by
  intro op
  funext b
  exact twist_right dual y hy (PulseGrid.average (basisMap k l (2^p) (2^w) op.momentum v) b)

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Issued
section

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
    (a u v : Bool) : Issued k l K p w q (Arithmetic.digits A C L) hb a u v := by
  obtain ⟨hd,hd',_⟩ := Arithmetic.bits_control hA hc hL
  have hd₀ : b ≤ 2^Arithmetic.digits A C L := by exact_mod_cast he.trans hd'
  exact ⟨BinaryKey.printed,BinaryKey.identifies k l K hr hb hq hd p a u v,
    counts k l K p w q _ hb a u v,full_cost k l K p hr hb hq hd hd₀ a u v⟩

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Rest
section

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
        (bank (b^2) (slots a) (word C y)).2 j := by
  constructor
  · intro h
    have e := Encoding.inj h
    refine ⟨congrArg (fun z => z.2.1.2) e,?_,fun j hj => congrArg (fun z => z.2.2 ⟨j,hj⟩) e⟩
    exact congrArg (fun z => BitCircuit.code (z.2.1.1,z.1)) e
  rintro ⟨h,t,j⟩
  have e := Encoding.inj t
  unfold label
  apply congrArg BitCircuit.code
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
  · exact congrArg Prod.snd e
  · have h₀ := congrArg Prod.fst e
    exact h₀
  · exact h
  exact funext fun r => j _ r.property

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Gate
section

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
    Two (Interlock.close V U) i o δ := by
  have hp : ‖run (Interlock.close V U) i - o‖ ≤ δ := by
    rw [Interlock.close,run_append,run_append,run_dagger,← LinearIsometryEquiv.norm_map
      (run V) (_-_),map_sub,LinearIsometryEquiv.apply_symm_apply,hi,ho]
    exact hd
  exact ⟨hp,(Interlock.opposite _ _ _).trans_le hp⟩

theorem before (i : ℕ) (side : Bool) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z)
    (v : Signal z) (X Y : Amplitudes A a side z)
    (h : encode A C a dual z θ t u hL he (op A C a dual z i).momentum v =
      assemble A C a dual side z θ t u hL he X)
    (hy : twisted dual (label A C a dual z i) X = Y) :
    run (Dynamic.rotate A C a dual side z i)
        (encode A C a dual z θ t u hL he (op A C a dual z i).momentum v) =
      joint (scan Y) (vector A C a dual side z θ t u hL he) := by
  subst Y
  rw [h]
  exact rotated i side θ t u hL he X

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Algorithm Left
section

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
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  exact ⟨issue k l K p hr hb hq hA hc hL he a u m,
    referenceLeft hk hl hK hr hb hq hA hc hL hu he hq' dual y t a u m hy ha hm ht x hx hv⟩

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Updated
section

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
      if label C D a i b x = label C D a i b y then ⟪X,Y⟫_ℂ else 0 := by
  unfold updated
  rw [mark_product,updated_product]
  simp only [label_eq,and_true,fields_iff,← ite_and,← and_assoc]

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
      ∑ j, h j • stack C D b q c N a i j (y j)‖ := by
  apply norm_exchange (fun j => updated C D b q N a i j v z) (stack C D b q c N a i) x y f h
  intro j r X Y
  rw [compare_updated,stack,stack,tagged,tagged,slot_product,LinearIsometryEquiv.inner_map_map]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Fold
section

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
      (budget A a z v) := by
  intro E
  let w := evolve A C a dual z i θ t v
  unfold loss at hv
  exact sandwich (ι:=Bundle A a side z) (n:=Dynamic.tape A C a dual z)
    (Dynamic.rotate A C a dual side z i) (Dynamic.onSide coeff A C a dual side z i)
    (E v) (E w) (vector A C a dual side z θ t u hL he)
    (scan (Y v)) (scan (Y w)) (budget A a z v) (h v) (h w) hv

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Switch Algorithm Right
section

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
      (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  exact ⟨issue l k K p hr hb hq hA hc hL he a u m,
    referenceRight hk hl hK hr hb hq hA hc hL hu he hq' dual y t a u m hy ha hm ht x hx hv⟩

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Stack
section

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
        (ket (tableBits C D a i b (v,z i) x.1 x.2)) := by
  rw [stack,restoredRow,fields,portBits,restored]
  exact Dispatch.tagged_pair (D.fill x.2,C.rest a i (b^2) x.1)
    (entry b (slots a) (word C x) v z i) (fit K K g w b q c N)

theorem stack_run (b q c : ℕ) (a : Requests p g) (i : Fin g) (x : Dispatch.Pair k l p w)
    (F : Circuit (N+1)) (X : Space (frame K g K w b q c N)) :
    run (beside (idleWidth K p w g b i) (logicalRow K K g w b q c F))
      (stack C D b q c N a i x X) =
      stack C D b q c N a i x (run (physicalRow K K g w b q c F) X) := by
  rw [stack,stack,tagged,tagged,beside,slot_run]
  unfold logicalRow physicalRow RowMove.Matrix.through logical Binary.Order.ordered restoredRow
  rw [run_relabel]

theorem stacked_run (b q : ℕ) (a : Requests p g) (i : Fin g) (x : Dispatch.Pair k l p w)
    (v : Header (ticks c)) (z : Fin g → Planes (2^w) (2*c)) (F : Circuit (N+1)) :
    stack C D b q c N a i x
        (run (physicalRow K K g w b q c F) (ket (fields K b q N (slots a) (word C x) v z i))) =
      run (beside (idleWidth K p w g b i) (logicalRow K K g w b q c F))
        (ReachPad (Nat.add_le_add_left (fit K K g w b q c N) (idleWidth K p w g b i))
          (ket (tableBits C D a i b (v,z i) x.1 x.2))) := by
  rw [← stack_run,stacked]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Applied Left
section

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
      joint (scan (wavesLeftAt A C a dual z i v)) (vector A C a dual false z θ t u hL he) :=
  before i false θ t u hL he v
    (dataLeft (p:=groupBits z) (w:=localBits z) (2*depth A a z) (op A C a dual z i).momentum v)
    (wavesLeftAt A C a dual z i v)
    rfl
    (matrix_left dual (label A C a dual z i) hy v (depth A a z))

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
      (budget A a z v) := by
  exact fold i false θ' t u hL he (wavesLeftAt A C a dual z i)
    (mappedLeft i θ' t u hL he hy) v (boundLeft i hr hs t u hL hk hl he ha hA H hD hy v hv)

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Original Alphabet Coherent Applied Right
section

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
      joint (scan (wavesRightAt A C a dual z i v)) (vector A C a dual true z θ t u hL he) :=
  before i true θ t u hL he v
    (dataRight (p:=groupBits z) (w:=localBits z) (2*depth A a z) (op A C a dual z i).momentum v)
    (wavesRightAt A C a dual z i v)
    (interchangeable θ t u hL he _ v)
    (matrix_right dual (label A C a dual z i) hy v (depth A a z))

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
      (budget A a z v) := by
  exact fold i true θ' t u hL he (wavesRightAt A C a dual z i)
    (mappedRight i θ' t u hL he hy) v (boundRight i hr hs t u hL hk hl he ha hA H hD hy v hv)

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Design
section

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
    circuit k l K p w b q d (Deploy.table hb d) a u v = full k l K p w q d hb a u v := rfl

theorem traces (k l K p w b q d : ℕ) (T : Circuit N) (a u v : Bool) :
    let V := circuit k l K p w b q d T a u v
    Trace (trigger T) V (2^p*q) ∧ Trace (dagger (trigger T)) (dagger V) (2^p*q) ∧
    Trace (dagger T) V (2^p*q) ∧ Trace T (dagger V) (2^p*q) ∧
    Trace (selected T) V (2^p*q) ∧
    Trace (dagger (selected T)) (dagger V) (2^p*q) := by
  intro V
  have h : Trace (trigger T) V (2^p*q) :=
    Guard.both_sides _ (Guard.both_sides _ (Unpack.shell_trace
      (traced k K p w b q d (side l p w) (live p) (trigger T))))
  have hl := Scanned.local_marks T
  have t₁ := Scanned.substitute hl.1 h
  have t₂ := Scanned.substitute hl.2 h
  rw [Nat.mul_one] at t₁ t₂
  have t₃ := Guard.inverted t₁
  rw [TMAdjoint.involutive] at t₃
  exact ⟨h,Guard.inverted h,t₁,t₃,t₂,Guard.inverted t₂⟩

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Table
section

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
      (ket (fields K b q N (slots a) (word A₀ x) v z i)) := by
  unfold tabulate updated
  simp only [Function.update_eq_self]
  rfl

theorem table_after (b q : ℕ) (a : Requests p g) (i : Fin g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X : PairAmp k l p w) (F : Circuit (N+1)) :
    tabulate A₀ A₁ b q N a v z X (atRow K K w b q c i F) =
      ∑ x, X x • updated A₀ A₁ b q N a i x v z
        (run (physicalRow K K g w b q c F) (ket (fields K b q N (slots a) (word A₀ x) v z i))) := by
  unfold tabulate updated atRow
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun t => X x • Dispatch.mark K b q N (slots a) (word A₀ x) (heldPair A₀ A₁ x) v z t)
    (simple_after i (fields K b q N (slots a) (word A₀ x) v z) (physicalRow K K g w b q c F))

theorem table_norm (b q : ℕ) (a : Requests p g) (i : Fin g) (v : Header (ticks c))
    (z : Fin g → Planes (2^w) (2*c)) (X Y : PairAmp k l p w) (F : Circuit (N+1)) :
    ‖tabulate A₀ A₁ b q N a v z X (atRow K K w b q c i F) - tabulate A₀ A₁ b q N a v z Y []‖ =
      ‖defect (beside (idleWidth K p w g b i) (logicalRow K K g w b q c F))
        (Nat.add_le_add_left (fit K K g w b q c N) (idleWidth K p w g b i))
        (PulseSlot.Variable.tableState A₀ A₁ a i b (v,z i) X) (PulseSlot.Variable.tableState A₀ A₁ a i b (v,z i) Y)‖ := by
  rw [table_after,table_before A₀ A₁ b q N a i]
  refine (replace A₀ A₁ b q N a i v z
    (fun x => run (physicalRow K K g w b q c F) (ket (fields K b q N (slots a) (word A₀ x) v z i)))
    (fun x => ket (fields K b q N (slots a) (word A₀ x) v z i)) X Y).trans ?_
  simp only [stacked_run,stacked,defect,PulseSlot.Variable.tableState,map_sum,map_smul]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Action
section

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
      (E (evolve A C a dual z i θ' t v)) (budget A a z v) := by
  intro E
  let select := fun side => Interlock.close (Dynamic.rotate A C a dual side z i)
    (Dynamic.onSide coeff A C a dual side z i)
  let correct := fun side => Two (select side) (E v) (E (evolve A C a dual z i θ' t v))
    (budget A a z v)
  change correct (label A C a dual z i).1
  cases hy : (label A C a dual z i).1
  · exact executeLeft i hr hs t u hL hk hl he ha hA H hD hy v hv
  · exact executeRight i hr hs t u hL hk hl he ha hA H hD hy v hv

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Printer
section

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
    Fast w ∧ Uniform parameters w F ∧ Uniform parameters w (fun z => dagger (F z)) := by
  have h₁ : Fast (fun z => Nat.clog 2 (2^widthN (S z+2^P z))) := by
    simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact RankScan.width_fast (fadd hk hg)
  have h₂ : Fast (fun z => Nat.clog 2 (2^(R z+1))) := by
    simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact fadd hw (fast_const 1)
  have hF := Echo.Local.uniform_trigger hf
  have hn := Cell.width_fast coeff_fast hK h₁ h₂ hr hB hd (fadd hj hj) hq hq₁ hF
  have hB₂ : Fast (fun z => B' z^2) := by simp only [sq]; exact fmul hB hB
  have h₀ := mover_uniform hk hl hp hw hg hr hB₂ (fmul hg hn) hd hu hv hd₀
  have hs := (shared (side_fast hl hp hw) hg (fun _ => live _) hr hd).2.1
  have hh := (printer hk hK hp hw hr hB hq hq₁ hd (side_fast hl hp hw) hg (fun _ => live _)
    (fadd hj hj) hF).2.1
  obtain ⟨ht,hi,_⟩ := Ma.compiled hs hk hg hp hw hB₂ (fmul hg hn) ha (fun _ => live _) hh
  have h := TMAdjoint.uniform_append (TMAdjoint.uniform_append h₀ hi) (TMAdjoint.uniform_dagger h₀)
  exact ⟨ht,h,TMAdjoint.uniform_dagger h⟩

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Grid
section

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
      tabulate A₀ A₁ b q N a v (samples y) Y D⟫_ℂ = 0 := by
  unfold tabulate
  have he := samples_inj.ne hn
  rw [sum_inner]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [inner_smul_left,inner_smul_right,mark_product]
  simp [he]

def grid (b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X : GridAmplitudes k l p w (2*c)) (D : Line K (2^p) K w b q c N) :=
  ∑ z, tabulate A₀ A₁ b q N a v (samples z) (X z) D

theorem separated (b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (C D : Line K (2^p) K w b q c N) :
    ‖grid A₀ A₁ b q N a v X C - grid A₀ A₁ b q N a v Y D‖^2 =
      ∑ z, ‖tabulate A₀ A₁ b q N a v (samples z) (X z) C - tabulate A₀ A₁ b q N a v (samples z) (Y z) D‖^2 := by
  rw [grid,grid,← Finset.sum_sub_distrib]
  apply pythagoras
  intro i j h
  simp only [inner_sub_left,inner_sub_right,table_orthogonal A₀ A₁ b q N a v _ _ h,sub_zero]

theorem grid_loss_raw (b q : ℕ) (i : Word p) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    ‖grid A₀ A₁ b q N (allGroups p) v X (atRow K K w b q c i F) -
      grid A₀ A₁ b q N (allGroups p) v Y []‖^2 =
    ∑ z, ‖defect (beside (idleWidth K p w (2^p) b i) (logicalRow K K (2^p) w b q c F))
      (Nat.add_le_add_left (fit K K (2^p) w b q c N) (idleWidth K p w (2^p) b i))
      (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (v,samples z i) (X z))
      (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (v,samples z i) (Y z))‖^2 := by
  refine (separated A₀ A₁ b q N (allGroups p) v X Y (atRow K K w b q c i F) []).trans ?_
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg (fun u : ℝ => u^2) (table_norm A₀ A₁ b q (allGroups p) i v
    (samples z) (X z) (Y z) F)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Grid
section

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
    Records (fun (i : Pair k l p w) b => cell m n (2^p) s rfl f (b,i)) := by
  obtain ⟨F,hF,h⟩ := Dispatch.Coordinate.registered (c:=c) m n f hf
  refine ⟨fun j => join (F j) (zeros s),fun _ _ he => hF (Dispatch.read_join he).1,?_⟩
  intro i b
  change Tape.attach (Dispatch.Coordinate.table (c:=c) m n f i b) (ket (zeros s)) = _
  rw [h,Interlock.prepend_join]

theorem moved (m n s : ℕ) (he : g = 2^p) (hc : 0 < c)
    (f : Pair k l p w → Bits (m+n*span c)) (hf : Function.Injective f)
    (u v : Bool) (x : W k l (2^p) (2^w)) :
    let Y := fun d => weighted (cell m n g s he f) (dataLeft (2*c) d x)
    let U := Dispatch.Coordinate.lift s (installed m n g (2^w) c u v)
    changeLoss U (Y u) (Y v) = Dispatch.Coordinate.loss (2*c) u v x := by
  subst g
  intro Y U
  let F := fun (i : Pair k l p w) b => cell m n (2^p) s rfl f (b,i)
  have hm (i) : Maps (F i) u v U :=
    fun b => Dynamic.translated (m:=m) (p:=n) s u v b (ket (f i))
  have hy (d) : Y d = Dispatch.Coordinate.sampled F d x := by
    unfold Y weighted
    rw [Fintype.sum_prod_type]
    rfl
  rw [hy,hy]
  exact (Dispatch.Coordinate.defect (by omega) u v F (registers m n s f hf) U hm x).1

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Charge
section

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
      ordinary k l K p w b q d N a u v + 2^p*q*(trigger T).length := by
  have he : (trigger ([] : Circuit N)).length = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using (Echo.Local.trigger_bound ([] : Circuit N)).2)
  simp only [ordinary,circuit,stage,conjugate,Unpack.shell,List.length_append,
    dagger_cost,Unpack.price,invoke,Dispatch.length,he,Nat.mul_zero,Nat.add_zero]
  omega

theorem stage_cost (k l K p : ℕ) (hr : 2*2^w ≤ b) (hq : 0 < q)
    (hd : 0 < d) (T : Circuit N) (a : Bool) :
    (stage k l K p w b q d T a).length ≤
      Ma.budget k K p w b d a + 2^p*q*(trigger T).length := by
  have hs := Unpack.shell_price (invoke k l K p w b q d T)
  have ht : (invoke k l K p w b q d T).length ≤
      Ma.routeBill k (2^p) K p w b d + 2^p*q*(trigger T).length := by
    rw [invoke,Dispatch.length]
    exact Nat.add_le_add_right (Ma.routeBounded _ _ _ _ hr hq hd) _
  have hm := hs.trans (Nat.add_le_add_left ht _)
  unfold stage conjugate Ma.basisGates front Ma.budget
  rw [List.length_append,List.length_append,dagger_cost,beside,place_length,widen_length,Ma.count]
  refine (Nat.add_le_add_right (Nat.add_le_add_left hm _) _).trans_eq ?_
  omega

theorem cost (k l K p : ℕ) (hr : 2*2^w ≤ b) (hq : 0 < q) (hd : 0 < d)
    (T : Circuit N) (a u v : Bool) :
    let Z := circuit k l K p w b q d T a u v
    let P := expense k K p w b d a
    ordinary k l K p w b q d N a u v ≤ P ∧
      Z.length ≤ P + 2^p*q*(30*T.length) ∧ (dagger Z).length = Z.length := by
  intro Z P
  have hp := stage_cost k l K p hr hq hd T a
  have hm := price k l p w (b^2) (Ma.tail k K p w b q d (N+N)) d u v
  have hz : Z.length ≤ P + 2^p*q*(trigger T).length := by
    unfold Z circuit sourceMove P expense
    rw [List.length_append,List.length_append,dagger_cost]
    omega
  have hh : Z.length = _ := charge k l K p w b q d T a u v
  exact ⟨Nat.le_of_add_le_add_right (hh ▸ hz),
    hz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Echo.Local.trigger_bound T).2) _),
    dagger_cost Z⟩

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Suffix
section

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
      ‖tabulate A₀ A₁ b q N a v z X C - tabulate A₀ A₁ b q N a v z Y D‖ := by
  let f := fun x : Dispatch.Pair k l p w =>
    Dispatch.mark K b q N (slots a) (word A₀ x) (heldPair A₀ A₁ x) v z
  let e := fun J (x : Dispatch.Pair k l p w) => run J (state (Hot.rows g (frame K g K w b q c N))
      (fun j => ket (fields K b q N (slots a) (word A₀ x) v z j)))
  unfold tabulate
  simp only [run_append]
  apply norm_exchange (fun x W => f x (run V W)) (fun x W => f x W) (e C) (e D) X Y
  intro i j U W
  unfold f
  rw [mark_product,mark_product,LinearIsometryEquiv.inner_map_map]

theorem suffix (b q N : ℕ) (a : Requests p (2^p)) (v : Header (ticks c))
    (X Y : GridAmplitudes k l p w (2*c)) (C D V : Line K (2^p) K w b q c N) :
    ‖grid A₀ A₁ b q N a v X (C++V) - grid A₀ A₁ b q N a v Y (D++V)‖ =
      ‖grid A₀ A₁ b q N a v X C - grid A₀ A₁ b q N a v Y D‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [separated,separated]
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (fun d : ℝ => d^2) (table_suffix A₀ A₁ b q N a v (samples z) (X z) (Y z) C D V)

theorem combine {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b q : ℕ) (v : Header (ticks c)) (F : Circuit (N+1))
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E) (x : E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      let y := groupProduct T l x
      ‖grid A₀ A₁ b q N (allGroups p) v (f y) (atRow K K w b q c i F) -
        grid A₀ A₁ b q N (allGroups p) v (f (T i y)) []‖ ≤ ε) (is : List (Word p)) :
    ‖grid A₀ A₁ b q N (allGroups p) v (f x)
        (PulseGrid.chain (fun i : Word p => atRow K K w b q c i F) is) -
      grid A₀ A₁ b q N (allGroups p) v (f (groupProduct T is x)) []‖ ≤ is.length*ε := by
  induction is with
  | nil =>
    simp [groupProduct,PulseGrid.chain]
  | cons i l ih =>
    let V := atRow K K w b q c i F
    let y := groupProduct T l x
    let z := grid A₀ A₁ b q N (allGroups p) v (f y) V
    have e := suffix A₀ A₁ b q N (allGroups p) v (f x) (f y)
      (PulseGrid.chain (fun i : Word p => atRow K K w b q c i F) l) [] V
    rw [List.nil_append] at e
    rw [PulseGrid.chain,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add (e.trans_le ih) (h i l))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Grid Port
section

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
    Function.Injective (signalBits A C a dual x θ t u) := by
  intro d d' h
  have hd := record_injective θ t (Dispatch.read_join h).1
  have hu : join d u = join d' u :=
    (Equiv.arrowCongr (RawShuffle.perm a x) (Equiv.refl Bool)).injective hd
  exact (Dispatch.read_join hu).1

theorem signal_ket (θ : Times A C a dual x) (t : ClockInput A C x)
    (u : Bits (Opening.seed a x)) (d : Bits (Opening.data x)) :
    Interlock.loaded A C a dual x θ t
      (PulseRoutePlace.transport (RawShuffle.perm a x) (ket (join d u))) =
      ket (signalBits A C a dual x θ t u d) := by
  erw [PulseRoutePlace.transport_ket,Interlock.loaded,record_ket]
  unfold Series.readyWord Port.withPort
  erw [ShuffleLift.slot_ket]
  rfl

def codeAt (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (x : Pairs false z) :=
  signalBits A C a dual (Fan.Request.input z) θ t u (pair false z hL x)

theorem code_inj (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) :
    Function.Injective (codeAt A C a dual z θ t u hL) :=
  (signal_inj θ t u).comp (oriented false z hL).symm.injective

theorem vector_eq (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z) :
    vector A C a dual false z θ t u hL he =
      cell (prefixSize A C a dual z) (Fan.Request.count A C a dual z)
        (slots z) (Dynamic.scratch A a z) he (codeAt A C a dual z θ t u hL) := by
  funext j
  let F := attachAll (prefixSize A C a dual z) (Fan.Request.count A C a dual z)
    (slots z) (rank z) (depth A a z) (Dynamic.scratch A a z) (view he j.1)
  exact congrArg F (signal_ket θ t u (pair false z hL j.2))

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert Certified
section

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
    Valid hb (digits A C L) (Deploy.table hb (digits A C L)) (Real.exp (-(A+1+C+2)*L)) :=
  ⟨Deploy.room hb _,fun x => (Deploy.solved hb _ x).trans (Deploy.controlled_error hA hc hL)⟩

theorem encode (hb : 2 ≤ b) {h : Guard.widthAt b (Deploy.fractionAt d) ≤ N}
    {T : Circuit N} (hs : Guard.Solves hb h T δ) :
    Valid hb d (ordered (Deploy.order b d) h T) δ := by
  refine ⟨physical_room (Deploy.order b d) h,?_⟩
  rw [Echo.inverse_logical]
  exact hs

theorem installed (K g : ℕ) (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hK : 0 < K) (hr : 0 < r)
    (hq : 0 < q) (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    {T : Circuit N} (hs : Valid hb (digits A C L) T (Real.exp (-(A+1+C+2)*L))) :
    let d := digits A C L
    let e := cellOrder K r b d
    let U := token coeff K r b q d (trigger T)
    ∃ h, CellWorks hrb hb (physical_room e.symm h) (logical e h U) g q (Real.exp (-A*L)) := by
  intro d e U
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (A+2+4*C+2)/Real.log 2 := by positivity
  obtain ⟨hd,hrd,hbd,hqd,hm,hδ⟩ := fractional hA hc hL (by linarith) hrb hb hq he hq'
  have hz := coefficient_plan.choose_spec.2.2.2 r q d hr hq hrd hqd
  obtain ⟨hl,_⟩ := at_request coeff hr hrb hq hd
  obtain ⟨h,hT⟩ := hs
  let W := Deploy.order b d
  let w := h.trans (Nat.le_add_right N N)
  let Y := logical W w (Echo.twin T)
  have hY : Guard.Solves hb (physical_room W.symm w) Y (Real.exp (-(A+C+2)*L)) :=
    fun x => (physical_solves (e:=W) (h:=h) (C:=T) hT x).trans (slack_two hL)
  have hF : PulseSparsePlace.Controls (ordered W (physical_room W.symm w) Y) (trigger T) := by
    unfold Y
    rw [inverse_order]
    exact controls _
  exact cell g hK hr hq hd hrb hb hbd hm hz hl hY hF (Real.exp_pos _).le hδ

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Error
section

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
        (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (signals i dual y u z) (Y z))‖^2 := by
  unfold logicalLoss
  dsimp only
  unfold inputGrid
  exact allCells_error _ _ _ (Nat.add_le_add_left e (idleWidth K p w (2^p) b i))

theorem convert (b : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice)
    (u : BitVec (τ+2)) (X Y : GridAmplitudes k l p w κ)
    (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (T : Circuit M) (x : ℝ) (hx : 0 ≤ x)
    (h : x^2 =
      ∑ z, ‖defect (beside (idleWidth K p w (2^p) b i) T)
        (Nat.add_le_add_left e (idleWidth K p w (2^p) b i))
        (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (PulseSlot.header dual y u,samples z i) (X z))
        (PulseSlot.Variable.tableState A₀ A₁ (allGroups p) i b (PulseSlot.header dual y u,samples z i) (Y z))‖^2) : x = logicalLoss A₀ A₁ b i dual y u X Y e T := by
  apply (sq_eq_sq₀ hx (show 0 ≤ logicalLoss A₀ A₁ b i dual y u X Y e T from norm_nonneg _)).mp
  exact h.trans (via_table A₀ A₁ b i dual y u X Y e T).symm

theorem grid_loss (b q : ℕ) (i : Word p) (dual : Bool) (y : PulseChoice) (u : BitVec (ticks c+2)) (X Y : GridAmplitudes k l p w (2*c)) (F : Circuit (N+1)) :
    ‖grid A₀ A₁ b q N (allGroups p) (PulseSlot.header dual y u) X (atRow K K w b q c i F) -
      grid A₀ A₁ b q N (allGroups p) (PulseSlot.header dual y u) Y []‖ =
    logicalLoss A₀ A₁ (M:=rowSize K (2^widthN (K+2^p)) (2^(w+1)) (2^w) b q c N) b i dual y u X Y (fit K K (2^p) w b q c N) (logicalRow K K (2^p) w b q c F) := by
  have h0 := grid_loss_raw A₀ A₁ b q i (PulseSlot.header dual y u) X Y F
  refine convert A₀ A₁ (κ:=2*c) (τ:=ticks c) (M:=rowSize K (2^widthN (K+2^p)) (2^(w+1)) (2^w) b q c N)
    b i dual y u X Y (fit K K (2^p) w b q c N) (logicalRow K K (2^p) w b q c F) _
    (norm_nonneg _) ?_
  with_reducible exact h0

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Coherent Grid Step
section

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
    (chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y).momentum = y.2.2.1 := rfl

theorem grid_motion (i : ℕ) (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (u : Aux a z)
    (hL : 1 ≤ (Fan.Request.input z).2.2.1) (he : slots z = 2^groupBits z) (v : Signal z) :
    let E := encode A C a dual z θ t u hL he
    let d := (op A C a dual z i).momentum
    changeLoss (Dynamic.change A C a dual z i) (E false v) (E d v) =
      Dispatch.Coordinate.loss (2*depth A a z) false d v := by
  intro E d
  have h (b : Bool) := as_weighted (z:=z) (A:=A) (C:=C) (a:=a) (dual:=dual) false
    θ t u hL he (dataLeft (k:=population false z) (l:=population true z)
      (p:=groupBits z) (w:=localBits z) (2*depth A a z) b v)
  have h' (b : Bool) := (h b).trans (congrArg
    (fun D => weighted D (dataLeft (k:=population false z) (l:=population true z)
      (p:=groupBits z) (w:=localBits z) (2*depth A a z) b v))
    (vector_eq θ t u hL he))
  have hi := moved (prefixSize A C a dual z) (Fan.Request.count A C a dual z)
    (Dynamic.scratch A a z) he (Dynamic.depth_positive A a z)
    (k:=population false z) (l:=population true z) (w:=localBits z)
    (codeAt A C a dual z θ t u hL) (code_inj θ t u hL) false d v
  have h₀ := congrArg₂ (changeLoss (Dynamic.change A C a dual z i)) (h' false) (h' d)
  refine h₀.trans ?_
  unfold Dynamic.change Dynamic.tape Rack.command Request.base Request.lead
    prefixSize Fan.Request.count planesPerRow bitsPerRow Cell.head
  dsimp only at hi
  unfold Dispatch.Coordinate.width ClockLift.size prefixSize Fan.Request.count at hi
  have hd : d = Dynamic.quadrature A C a dual z i := by
    unfold d op label Dynamic.quadrature
    exact momentum dual (Series.label A C a dual (Fan.Request.input z) i) (groupBits z) (localBits z)
  rw [hd] at hi ⊢
  unfold rank Moments.groupSize localBits
  unfold localBits at hi
  exact hi

theorem triangle (x y z : Space n) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem prism (U V : Circuit n) (x y v w : Space n) (a b c : ℝ)
    (hx : changeLoss U x v = a) (hy : changeLoss U y w = c)
    (h : Two V v w b) : Two (Interlock.close U V) x y (a+b+c) := by
  have hh : changeLoss (Interlock.close U V) x y ≤ a+b+c := by
    unfold changeLoss
    rw [Interlock.close,run_append,run_append,run_dagger,
      ← LinearIsometryEquiv.norm_map (run U) (_-_),map_sub,
      LinearIsometryEquiv.apply_symm_apply]
    refine (triangle _ w _).trans (add_le_add ?_ ?_)
    · refine (triangle _ (run V v) _).trans (add_le_add ?_ h.1)
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact hx.le
    rw [norm_sub_rev]
    exact hy.le
  exact ⟨hh,(Interlock.opposite _ _ _).trans_le hh⟩

end FourierSchur.OriginalAlphabet.Coherent

end
end

-- Digital Pulse Edge TM Route Insert First
section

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
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by
  intro d op v' V E x z ε
  obtain ⟨h,hworks⟩ := installed K (2^p) hr hb hK (by positivity : 0 < 2^w)
    hq hA hc hL hu he hq' hs
  have hi := bindLeft hk hl hr hb (trigger T) h hworks dual y hy ht (Real.exp_pos _).le v hv
  have hX := Ma.loadLeft K b q d (N+N) dual y hy E v
  have hY := Ma.loadLeft K b q d (N+N) dual y hy E v'
  dsimp only at hX hY
  have hm := preserved (invoke k l K p w b q d T) E _ _ _ _ hX hY
  dsimp only at hi hm
  have hd : 0 < d := (Arithmetic.bits_control hA hc hL).1
  have h₁ := move_left K b q (N+N) hd E u op.momentum v
  have h₂ := move_left K b q (N+N) hd E u op.momentum v'
  have h₃ := hm.1.trans_le hi.1
  have hh := compare _ (stage k l K p w b q d T y.2.1) _ _ _ _ h₁ h₂ h₃
  unfold V circuit
  with_reducible exact hh

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Waves
section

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
      PulseCompact.groupCost hr hb h U hg a dual y hk hl t v := by
  intro op f
  unfold PulseCompact.groupCost
  rw [if_neg (by simp [hy])]
  unfold logicalLoss f
  have he := PulseSlot.Variable.wavesLeft_error A₀ A₁ (k:=k) (l:=l) (w:=w) (a:=a) hk (allGroups p)
    (PulseRoute.all_unique p) a rfl hr hb h U e V hf hg dual y t v
  dsimp only at he ⊢
  with_reducible exact he

theorem waveRight (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ H) (U : Circuit H)
    (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (t : ℝ) (a : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y
    logicalLoss A₁ A₀ b a dual y (clockWord τ t) (f v) (f (guardedBlock k l op b t a v)) e V =
      PulseCompact.groupCost hr hb h U hg a dual y hk hl t v := by
  intro op f
  unfold PulseCompact.groupCost
  rw [if_pos hy]
  unfold logicalLoss f
  have he := PulseSlot.Variable.wavesRight_error A₀ A₁ (k:=k) (l:=l) (w:=w) (a:=a) hl (allGroups p)
    (PulseRoute.all_unique p) a rfl hr hb h U e V hf hg dual y t v
  dsimp only at he ⊢
  with_reducible exact he

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
