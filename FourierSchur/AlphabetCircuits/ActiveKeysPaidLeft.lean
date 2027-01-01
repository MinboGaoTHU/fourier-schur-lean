import FourierSchur.AlphabetCircuits.ActiveKeysPulse
import FourierSchur.AlphabetCircuits.Port

-- Original Alphabet Active Keys Paid Left
section

/-! Unconditional transfer from the calibrated group error to each sorted physical row. -/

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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

theorem paidLeft (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (dual : Bool) (u : PulseChoice) (sample t : ℝ)
    (x : I → Fin n → W k l (2^p) (2^w)) (ε : ℝ) (h₁ : Charge hr hb F h dual u sample t x ε A₀.le A₁.le)
    (hy : u.1 = false) (i : Word p) (as : List (Word p)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual u
    let v := Loss.wave c dual u sample
    let f := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual u
    let T := guardedBlock k l op b t
    CoherentBound (fun j z =>
      grid A₀ A₁ b q N (allGroups p) v (f (groupProduct T as (x j z))) (atRow K K w b q c i F) -
      grid A₀ A₁ b q N (allGroups p) v (f (T i (groupProduct T as (x j z)))) []) ε := by
  intro op v f T
  refine consume (h₁ i as) ?_
  intro j z
  have h₀ := physical_room (cellOrder K (2^w) b c).symm h
  have hf := RowMove.Matrix.slot coeff F h hr hb K (2^p) h₀ (fit K K (2^p) w b q c N)
  let X := groupProduct T as (x j z)
  have he := realLeft A₀ A₁ A₀.le A₁.le hr hb h₀
    (logical (cellOrder K (2^w) b c) h (token coeff K (2^w) b q c F))
    (fit K K (2^p) w b q c N) (logicalRow K K (2^p) w b q c F) hf ⟨p,rfl⟩ dual u hy sample t i X
  exact ((grid_loss A₀ A₁ b q i dual u (clockWord (ticks c) sample) (f X) (f (T i X)) F).trans he).le

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Paid Right
section

/-! Unconditional transfer from the calibrated group error to each sorted physical row. -/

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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

theorem paidRight (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (dual : Bool) (u : PulseChoice) (sample t : ℝ)
    (x : I → Fin n → W k l (2^p) (2^w)) (ε : ℝ) (h₁ : Charge hr hb F h dual u sample t x ε A₀.le A₁.le)
    (hy : u.1 = true) (i : Word p) (as : List (Word p)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual u
    let v := Loss.wave c dual u sample
    let f := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual u
    let T := guardedBlock k l op b t
    CoherentBound (fun j z =>
      grid A₁ A₀ b q N (allGroups p) v (f (groupProduct T as (x j z))) (atRow K K w b q c i F) -
      grid A₁ A₀ b q N (allGroups p) v (f (T i (groupProduct T as (x j z)))) []) ε := by
  intro op v f T
  refine consume (h₁ i as) ?_
  intro j z
  have h₀ := physical_room (cellOrder K (2^w) b c).symm h
  have hf := RowMove.Matrix.slot coeff F h hr hb K (2^p) h₀ (fit K K (2^p) w b q c N)
  let X := groupProduct T as (x j z)
  have he := realRight A₀ A₁ A₀.le A₁.le hr hb h₀
    (logical (cellOrder K (2^w) b c) h (token coeff K (2^w) b q c F))
    (fit K K (2^p) w b q c N) (logicalRow K K (2^p) w b q c F) hf ⟨p,rfl⟩ dual u hy sample t i X
  exact ((grid_loss A₁ A₀ b q i dual u (clockWord (ticks c) sample) (f X) (f (T i X)) F).trans he).le

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Modal
section

/-! The same generated circuit, with the dyadic clock left in place, against a real-time guarded pulse. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

def diff (U : Circuit n) (x y : Space n) := run U x - y

theorem restore_all {J : Type} (V U : Circuit N)
    (E : J → Space N) (d : ι → Space N) (f : J → ι → ℂ)
    (hf : ∀ j, run V (E j) = joint (f j) d) (x : I → Fin n → J) (o : J → J)
    (h : Credits (fun j r => distance U d (f (x j r)) (f (o (x j r)))) α) :
    CoherentBound (fun j r => diff (Interlock.close V U) (E (x j r)) (E (o (x j r)))) α := by
  refine consume h ?_
  intro j r
  exact (restored_norm V U (E (x j r)) (E (o (x j r))) d (f (x j r)) (f (o (x j r))) (hf _) (hf _)).le

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Chain
section

/-! Chronological telescoping on one bus, including arbitrary finite and infinite reference systems. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}
open PulseGrid (CircuitBound circuit_append circuit_weaken circuit_idle quality quality_pos track_budget)

theorem chain_bound (U : ℕ → Circuit N) (X : ℕ → I → Fin n → Space N)
    (hh : ∀ i < h, CircuitBound (U i) (X i) (X (i+1)) α) :
    CircuitBound ((List.range h).flatMap U) (X 0) (X h) (h*α) := by
  induction h with
  | zero => simpa only [List.range_zero,List.flatMap_nil,Nat.cast_zero,zero_mul] using circuit_idle (X 0)
  | succ h ih =>
    have hi := ih fun i he => hh i (Nat.lt_succ_of_lt he)
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.cast_succ,add_mul,one_mul]
    exact circuit_append hi (hh h (Nat.lt_succ_self h))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Axes
section

/-! Both Fourier changes at the physical enumeration of axes. Errors are measured coherently over retained seeds. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
variable {D P : ℕ} {a A C : ℝ}

theorem axes (hg : (2^p) = Moments.groupCount K (bits L P D)) (hr : (2^w) = Moments.groupSize K (bits L P D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power P:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L P) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ HaarFinalParam.duration L P)
    (u v : Bool) (hA : 0 < A) :
    let op := chosen (2^w) (chosen_count hg) dual
    let X := fun i => pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x i) (op ∘ seq) t h
    Credits (fun i z => loss (2*clockDepth a A L P) u v (X i z)) (Real.exp (-(A*L))) := by
  obtain ⟨_,hs,_⟩ := chosen_regime hL ha hD hg hr
  have h₁ := reference_error (k:=k) (l:=l) (g:=2^p) (r:=2^w) (h:=h)
    (clockDepth a A L P) (clock_bounds hL ha hA).1 (axesOrder (2^p) (2^w))
    (all_axes _ _).1 (all_axes _ _).2 ((chosen (2^w) (chosen_count hg) dual) ∘ seq) t
    hk hk' (fun i _ => (chosen_allowed (2^w) (chosen_count hg) dual (seq i)).phase)
    (duration_range hL P).1.le ht u v dual dist x hx
  exact ⟨h₁.1,h₁.2.trans (loss_clock hL ha hA hs hh)⟩

theorem coordinates (hg : (2^p) = Moments.groupCount K (bits L P D)) (hr : (2^w) = Moments.groupSize K (bits L P D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power P:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L P) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ HaarFinalParam.duration L P)
    (u v : Bool) (hA : 0 < A) (hc : c = clockDepth a A L P) (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (B*span c)) :
    let op := chosen (2^w) (chosen_count hg) dual
    let X := fun i => pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x i) (op ∘ seq) t h
    let E := signal A₀ A₁ b q N he y z
    let S := shift K p w m B g b q c N u v
    CoherentBound (fun i j => diff S (E u (X i j)) (E v (X i j))) (Real.exp (-(A*L))) := by
  intro op X E S
  subst c
  refine consume (axes (h:=h) hg hr dual dist x seq t hL ha hD hh hk hk' hx ht u v hA) ?_
  intro i j
  exact (motion A₀ A₁ b q N he (lt_of_lt_of_le (by decide : 0 < 2) (clock_bounds hL ha hA).1) y z u v (X i j)).le

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Projected
section

/-! Return from a sorted port after summing all row budgets. -/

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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

theorem project (side : Bool) (b q : ℕ) (F : Circuit (N+1)) (he : g = 2^p)
    (hg : 1 ≤ g) (i : Fin B) (y : Bits m) (z : Bits (B*span c))
    (a : Header c) (ha : read (Hot.rows B (span c)) z i = code a)
    (v : Header (ticks c)) (hw : lift a = v)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E)
    (x : I → Fin n → E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      CoherentBound (fun j z =>
        grid A₀ A₁ b q N (allGroups p) v (f (groupProduct T l (x j z))) (atRow K K w b q c i F) -
        grid A₀ A₁ b q N (allGroups p) v (f (T i (groupProduct T l (x j z)))) []) ε)
    (V : Circuit (total K p w m B g b q c N))
    (Y : E → Space (total K p w m B g b q c N))
    (hV : ∀ v, run V (Y v) = joint (scan (f v)) (places A₀ A₁ side b q N he y z)) :
    let R := route side K p w m b q c hg i F
    CoherentBound (fun j t => diff (Interlock.close V R) (Y (x j t))
      (Y (groupProduct T Finset.univ.toList (x j t)))) (((2^p:ℕ):ℝ)*ε) := by
  intro R
  have h₂ := blend A₀ A₁ side b q F he hg i y z a ha v hw f T x ε h
  exact restore_all V R Y (places A₀ A₁ side b q N he y z) (fun v => scan (f v))
    hV x (groupProduct T Finset.univ.toList) h₂

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Layout
section

/-! The signal metric agrees with the sampled Fock metric exactly, including occupied and spare symbols. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}
open PulseGrid (CircuitBound circuit_append circuit_weaken circuit_idle quality quality_pos track_budget)

open FourierSchur.OriginalAlphabet.Coherent (registers)
open PulseGrid (samplePrepared initialGrid orbit_reference traceLabels traceTimes)
open PaddedPhysical (countPower orbit orbit_norm orbit_end preparation schedule SetZero blockHamiltonian repetitions schedule_budget)

theorem exact_norm (m n s : ℕ) (he : g = 2^p)
    (f : Dispatch.Pair k l p w → Bits (m+n*span c)) (hf : Function.Injective f)
    (u : Bool) (x y : W k l (2^p) (2^w)) :
    let Y := fun v => weighted (cell m n g s he f) (dataLeft (2*c) u v)
    distState (Y x) (Y y) =
      ‖initialGrid (2*c) k l (2^p) (2^w) u x - initialGrid (2*c) k l (2^p) (2^w) u y‖ := by
  subst g
  intro Y
  let F := fun (i : Dispatch.Pair k l p w) b => cell m n (2^p) s rfl f (b,i)
  have hy (v) : Y v = Dispatch.Coordinate.sampled F u v := by
    unfold Y weighted
    rw [Fintype.sum_prod_type]
    rfl
  rw [hy,hy,distState,Dispatch.Coordinate.sampled,Dispatch.Coordinate.sampled,
    Dispatch.Coordinate.difference F (registers m n s f hf),initialGrid,initialGrid,
    ← map_sub (PulseGrid.digitalWires (2*c) k l (2^p) (2^w)),LinearIsometry.norm_map]

theorem layout (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (B*span c))
    (u : Bool) (x x' : W k l (2^p) (2^w)) :
    ‖signal A₀ A₁ b q N he y z u x - signal A₀ A₁ b q N he y z u x'‖ =
      ‖initialGrid (2*c) k l (2^p) (2^w) u x - initialGrid (2*c) k l (2^p) (2^w) u x'‖ := by
  rw [signal_eq,signal_eq]
  exact exact_norm (start K p w m) B (space K g p w b q c N) he (seed A₀ A₁ y z)
    (seed_inj A₀ A₁ y z) u x x'

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Correction
section

/-! Transport the ideal overflow bound to the physically serialized grid without conditioning on a cell. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
variable {D P : ℕ} {a A C : ℝ}

theorem contract (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (B*span c)) (u : Bool)
    (X Y : I → Multi (Fin n) (W k l (2^p) (2^w)))
    (h : (Summable fun i => ‖X i - Y i‖^2) ∧ Real.sqrt (∑' i, ‖X i - Y i‖^2) ≤ α) :
    let E := signal A₀ A₁ b q N he y z u
    CoherentBound (fun i j => E (X i j) - E (Y i j)) α := by
  intro E
  have hp (i : I) : ∑ j, ‖E (X i j) - E (Y i j)‖^2 ≤ ‖X i - Y i‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      (distance_le A₀ A₁ b q N he y z u (X i j) (Y i j)) 2
  have hs := Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hp h.1
  exact ⟨hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum hp h.1)).trans h.2⟩

theorem correction (hg : (2^p) = Moments.groupCount K (bits L P D)) (hr : (2^w) = Moments.groupSize K (bits L P D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power P:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L P) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ HaarFinalParam.duration L P)
    (hl : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L P) (Real.exp (-(C*cut L P*L))))
    (hA : Real.exp (A+4*(a+1)) ≤ L) (q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (B*span c)) :
    let op := chosen (2^w) (chosen_count hg) dual
    let X := fun j i => pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x i) (op ∘ seq) t j
    let b := HaarTail.capacity (2^w) L P
    let E := signal A₀ A₁ b q N he y z (op (seq h)).momentum
    let R := groupedPulse k l (op (seq h)) b (t h)
    CoherentBound (fun i j => E (R (X h i j)) - E (X (h+1) i j)) (2*Real.exp (-(A*L))) := by
  intro op X b E R
  have hp := schedule_grouped_error (k:=k) (l:=l) (h:=h) hg hr dual dist x seq t
    hL ha hl hD hC hd hh hk hk' hx ht (seq h) (t h) hA
  exact contract (I:=I) (n:=dist.n) A₀ A₁ b q N he y z (op (seq h)).momentum
    (fun i => repeatU (Fin dist.n) R (X h i)) (X (h+1)) hp

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Real Pulse
section

/-! The same generated circuit, with the dyadic clock left in place, against a real-time guarded pulse. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

theorem real_pulse (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (dual : Bool) (u : PulseChoice) (sample t : ℝ)
    (x : I → Fin n → W k l (2^p) (2^w)) (ε : ℝ)
    (h₁ : Charge hr hb F h dual u sample t x ε A₀.le A₁.le)
    (he : g = 2^p) (hg : 1 ≤ g) (i : Fin B) (y : Bits m) (z : Bits (B*span c))
    (a : Header c) (ha : read (Hot.rows B (span c)) z i = code a)
    (hw : lift a = Loss.wave c dual u sample) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual u
    let E := signal A₀ A₁ b q N he y z op.momentum
    let V := pulse K p w m b q c hg i u F
    CoherentBound (fun j r => diff V (E (x j r)) (E (groupedPulse k l op b t (x j r))))
      (((2^p:ℕ):ℝ)*ε) := by
  intro op E V
  let T := guardedBlock k l op b t
  let R := rotate K p w m B g b q c N u
  unfold V pulse groupedPulse
  cases hy : u.1
  · let X := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual u
    have hp := paidLeft A₀ A₁ hr hb F h dual u sample t x ε h₁ hy
    dsimp only at hp
    have ht := project (E:=W k l (2^p) (2^w)) A₀ A₁ false b q F he hg i y z a ha
      (Loss.wave c dual u sample) hw X T x ε hp R E (mapLeft A₀ A₁ b q N he y z dual u)
    dsimp only at ht
    with_reducible exact ht
  let X := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual u
  have hp := paidRight A₀ A₁ hr hb F h dual u sample t x ε h₁ hy
  dsimp only at hp
  have ht := project (E:=W k l (2^p) (2^w)) A₁ A₀ true b q F he hg i y z a ha
    (Loss.wave c dual u sample) hw X T x ε hp R E (mapRight A₀ A₁ b q N he y z dual u)
  dsimp only at ht
  with_reducible exact ht

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Iterations
section

/-! Quartic repetition in chronological order. All inputs, including arbitrary idle letters, are held on the same bus. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}
open PulseGrid (CircuitBound circuit_append circuit_weaken circuit_idle quality quality_pos track_budget)

open FourierSchur.OriginalAlphabet.Coherent (registers)
open PulseGrid (samplePrepared initialGrid orbit_reference traceLabels traceTimes)
open PaddedPhysical (countPower orbit orbit_norm orbit_end preparation schedule SetZero blockHamiltonian repetitions schedule_budget)

theorem iterations (dual : Bool) (encode : States k l g r → Fin n → Model.Space κ)
    (U : ℕ → Circuit κ) (y : ℝ) (m : ℕ) (hm : 0 < m)
    (x : I → States k l g r) (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (he : ∀ j < m, ∀ w : I → States k l g r, (∀ i, SetZero (w i)) →
      HasSum (fun i => ‖w i‖^2) 1 →
      CircuitBound (U j) (fun i z => encode (w i) z)
        (fun i z => encode (orbit dual y (w i) (PaddedTime.scale y m ^ 4)) z) α) :
    CircuitBound ((List.range m).flatMap U) (fun i z => encode (x i) z)
      (fun i z => encode
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i)) z)
      (m*α) := by
  let f := fun w : States k l g r => orbit dual y w (PaddedTime.scale y m ^ 4)
  let v := fun j i => f^[j] (x i)
  have hv (j : ℕ) (i : I) : SetZero (v j i) ∧ ‖v j i‖ = ‖x i‖ := by
    induction j with
    | zero => exact ⟨hx i,rfl⟩
    | succ j ih =>
      have heq : v (j+1) i = f (v j i) := Function.iterate_succ_apply' f j (x i)
      rw [heq]
      exact ⟨ih.1.orbit _ _ _,(orbit_norm _ _ _ _).trans ih.2⟩
  let S := fun j i z => encode (v j i) z
  have hs (j : ℕ) (hj : j < m) : CircuitBound (U j) (S j) (S (j+1)) α := by
    have hnorm : HasSum (fun i => ‖v j i‖^2) 1 := by
      simpa only [fun i => (hv j i).2] using hn
    have hS : S (j+1) = fun i z => encode (f (v j i)) z := by
      funext i z
      simp only [S,v,Function.iterate_succ_apply']
    rw [hS]
    exact he j hj (v j) (fun i => (hv j i).1) hnorm
  have hh := chain_bound U S hs
  have hend (i : I) : v m i =
      QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i) :=
    orbit_end dual y m hm (x i)
  have hS : S m = fun i z => encode
      (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i)) z := by
    funext i z
    simp only [S,hend]
  rw [hS] at hh
  exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Frame
section

/-! Transport the coherent hybrid bound through a conjugation, keeping all three intermediate states. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
variable {D P : ℕ} {a A C : ℝ}

theorem conjugate (S U : Circuit N) (X X' Y Y' Z : I → Fin n → Space N)
    (h₀ : CoherentBound (fun i j => diff S (X i j) (Y i j)) α)
    (h₁ : CoherentBound (fun i j => diff U (Y i j) (Z i j)) β)
    (h₂ : CoherentBound (fun i j => Z i j - Y' i j) (2*α))
    (h₃ : CoherentBound (fun i j => diff S (X' i j) (Y' i j)) α) :
    CoherentBound (fun i j => diff (Interlock.close S U) (X i j) (X' i j)) (4*α+β) := by
  let V := fun i j => run U (run S (X i j))
  have h₄ : CoherentBound (fun i j => V i j - run U (Y i j)) α := by
    refine match_error ?_ h₀
    intro i j
    rw [show V i j = run U (run S (X i j)) from rfl,← map_sub,LinearIsometryEquiv.norm_map]
    rfl
  have he := coherent_triangle (x:=V) (y:=fun i j => run U (Y i j)) (z:=Z) h₄ h₁
  have h₅ : CoherentBound (fun i j => Y' i j - run S (X' i j)) α := by
    refine match_error ?_ h₃
    intro i j
    exact norm_sub_rev _ _
  have h₆ := coherent_triangle (x:=Z) (y:=Y') (z:=fun i j => run S (X' i j)) h₂ h₅
  rw [show 4*α+β = α+β+(2*α+α) from by ring]
  refine match_error ?_ (coherent_triangle he h₆)
  intro i j
  rw [diff,Interlock.close,run_append,run_append,run_dagger,← LinearIsometryEquiv.norm_map
    (run S) (_-_),map_sub,LinearIsometryEquiv.apply_symm_apply]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Orbit
section

/-! One complete small step compared with the ideal quartic orbit at real time. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}
open PulseGrid (CircuitBound circuit_append circuit_weaken circuit_idle quality quality_pos track_budget)

open FourierSchur.OriginalAlphabet.Coherent (registers)
open PulseGrid (samplePrepared initialGrid orbit_reference traceLabels traceTimes)
open PaddedPhysical (countPower orbit orbit_norm orbit_end preparation schedule SetZero blockHamiltonian repetitions schedule_budget smallPower)

def prepared (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (B*span c))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (v : States k l (2^p) (2^w)) (j : Fin dist.n) :=
  signal A₀ A₁ b q N he y z false ((preparation k l (2^p) (2^w) dual dist v) j)

theorem finish (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hn : HasSum (fun i => ‖x i‖^2) 1) (hx : ∀ i, SetZero (x i))
    (hl : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (r₀ u : ℝ) (hu : |u| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹) (b : ℕ)
    (q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (B*span c)) :
    let op := chosen (2^w) (chosen_count hg) dual
    let X := fun i => pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x i)
      (op ∘ traceLabels L dual r₀) (traceTimes L dual r₀ u) (PaddedPhysical.schedule L dual r₀).length
    let E := signal A₀ A₁ b q N he y z false
    let J := prepared A₀ A₁ b q N he y z dual dist
    CoherentBound (fun i j => E (X i j) - J (orbit dual r₀ (x i) (u^4)) j)
      (Real.exp (-A*L)) := by
  intro op X E J
  have hfirst := orbit_reference (k:=k) (l:=l) (A:=A) (2*c) false hg hr dual dist x hx hn hL ha hl
    hD hC hd hk hk' r₀ u hu
  refine match_error ?_ hfirst
  intro i j
  exact layout A₀ A₁ b q N he y z false (X i j)
    ((preparation k l (2^p) (2^w) dual dist (orbit dual r₀ (x i) (u^4))) j)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Ratings
section

/-! Bound a single actual group on an unconditioned ideal trajectory. The clock is charged at its computed precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}

def rated (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (ε : ℝ) (g : ℕ) : Prop :=
  let h₀ := physical_room (cellOrder K (2^w) b c).symm h
  let U := logical (cellOrder K (2^w) b c) h (token coeff K (2^w) b q c F)
  Calibrated hr hb h₀ U g q c ε

theorem ratings (hg : (2^p) = Moments.groupCount K (bits L P D)) (hr : (2^w) = Moments.groupSize K (bits L P D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power P:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L P) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ HaarFinalParam.duration L P)
    (hl : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L P) (Real.exp (-(C*cut L P*L))))
    (hA : 0 < A) (hA' : Real.exp (A+1+4*(a+1)) ≤ L)
    (hc : c = clockDepth a A L P) (hq : q = DigitalPulse.repeats L (HaarFinalParam.degree P))
    (F : Circuit (N+1)) (h₀ : RowMove.Matrix.inside K (2^w) (HaarTail.capacity (2^w) L P) c ≤
      RowMove.Matrix.extent K (2^w) (HaarTail.capacity (2^w) L P) q c N)
    (hF : rated (capacity_room (2^w) hL P) (capacity_two hL P) F h₀
      (Real.exp (-(A+1)*L)) (2^p))
    (sample : ℝ) (hs : Represents c sample (t h)) :
    let op := chosen (2^w) (chosen_count hg) dual
    let X := fun i j => pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x i) (op ∘ seq) t h j
    Charge (capacity_room (2^w) hL P) (capacity_two hL P) F h₀ dual (seq h) sample (t h) X
      (Real.exp (-(A*L))) A₀.le A₁.le := by
  subst c
  subst q
  intro op X j as
  have hm := physical_room (cellOrder K (2^w) (HaarTail.capacity (2^w) L P) (clockDepth a A L P)).symm h₀
  rw [←neg_mul]
  exact PulseCompact.Program.Expanded.achieve (a:=a) (A:=A) hg hr hL ha hl hD hC hA hA' hm hF
    (h:=h) dual dist x seq t hd hh hk hk' hx ht (seq h) j sample (t h) as A₀.le A₁.le hs

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Instrument
section

/-! Obtain all precision promises from the printed matrix circuit and the request size, with no assumption on its truth table. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

theorem target_pos (hA : 0 < A) (a : ℝ) : 0 < Request.target A a := by
  have h := PulseAddress.accuracy_large (Tape.inner A) a
  unfold Tape.inner at h
  unfold Request.target Tape.inner
  linarith

theorem depth_eq (A a : ℝ) (z : ℕ) :
    depth A a z = clockDepth a (quality ((Request.target A a+1)+1) a countPower)
      (Fan.Request.level z) countPower :=
  (Request.digit_count A a z).symm

theorem instrument (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z)) :
    ∃ h : RowMove.Matrix.inside (limit z) (rank z) (capacity z) (depth A a z) ≤
      RowMove.Matrix.extent (limit z) (rank z) (capacity z) (Request.rounds z)
        (depth A a z) (Rack.workspace A a z),
      rated (w:=localBits z) (Request.room z H.1) (Request.two z H.1)
        (trigger (gates A a z)) h (Request.error A a z) (2^groupBits z) := by
  obtain ⟨h,hu⟩ := Coherent.gate ha hA H hD
  have h₁ : 1 ≤ (Fan.Request.level z:ℝ) := by exact_mod_cast (by have hh := H.1; omega : 1 ≤ Fan.Request.level z)
  have hq := DigitalPulse.Edge.fractional (Request.rate_pos ha hA) (PulseSlot.callFactor_two ha)
    h₁ H.2.2.2.1 (Request.room z H.1) (Request.two z H.1) (Request.rounds_pos z)
    (Request.capacity_le z H.1 ha hD) (Request.rounds_le z h₁ ha)
  dsimp only at hq
  rw [Request.digit_count A a z] at hq
  exact ⟨h,hu,rfl,Request.rounds_pos z,hq.2.2.1,hq.2.2.2.2.1⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Transition
section

/-! Real-time transition on one common masked physical bus with a retained, computed command and no condition on intermediate register values. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}

theorem transition (hg : (2^p) = Moments.groupCount K (bits L P D)) (hr : (2^w) = Moments.groupSize K (bits L P D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power P:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h+1 ≤ cap L P) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |t i| ≤ HaarFinalParam.duration L P)
    (hl : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L P) (Real.exp (-(C*cut L P*L))))
    (hA : 0 < A) (hA' : Real.exp (A+1+4*(a+1)) ≤ L)
    (hc : c = clockDepth a A L P) (hq : q = DigitalPulse.repeats L (HaarFinalParam.degree P))
    (F : Circuit (N+1)) (h₀ : RowMove.Matrix.inside K (2^w) (HaarTail.capacity (2^w) L P) c ≤
      RowMove.Matrix.extent K (2^w) (HaarTail.capacity (2^w) L P) q c N)
    (hF : rated (capacity_room (2^w) hL P) (capacity_two hL P) F h₀
      (Real.exp (-(A+1)*L)) (2^p))
    (sample : ℝ) (hs : Represents c sample (t h))
    (he : g = 2^p) (hg₁ : 1 ≤ g) (i : Fin B) (y : Bits m) (z : Bits (B*span c))
    (u : Header c) (hu : read (Hot.rows B (span c)) z i = code u)
    (hw : lift u = Loss.wave c dual (seq h) sample) :
    let op := chosen (2^w) (chosen_count hg) dual
    let X := fun j v => pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x v) (op ∘ seq) t j
    let b := HaarTail.capacity (2^w) L P
    let E := signal A₀ A₁ b q N he y z false
    let U := step K p w m b q c hg₁ i (seq h) F
    CoherentBound (fun v j => diff U (E (X h v j)) (E (X (h+1) v j)))
      (4*Real.exp (-(A*L)) + ((2^p:ℕ):ℝ)*Real.exp (-(A*L))) := by
  intro op X b E U
  let d := (op (seq h)).momentum
  let P' := signal A₀ A₁ b q N he y z d
  let Z := groupedPulse k l (op (seq h)) b (t h)
  have hh' := (Nat.le_succ h).trans hh
  have ht' : ∀ i < h, |t i| ≤ HaarFinalParam.duration L P := fun i hi => ht i (Nat.lt_succ_of_lt hi)
  have hw₀ := coordinates A₀ A₁ (h:=h) hg hr dual dist x seq t hL ha hD hh' hk hk' hx ht'
    false d hA hc b q N he y z
  have hw₃ := coordinates A₀ A₁ (h:=h+1) hg hr dual dist x seq t hL ha hD hh hk hk' hx ht
    false d hA hc b q N he y z
  have hu' := ratings A₀ A₁ (h:=h) hg hr dual dist x seq t hL ha hD hh' hk hk' hx ht'
    hl hC hd hA hA' hc hq F h₀ hF sample hs
  dsimp only at hu'
  have hw₁ := real_pulse A₀ A₁ (capacity_room (2^w) hL P) (capacity_two hL P)
    F h₀ dual (seq h) sample (t h) (fun i j => X h i j) (Real.exp (-(A*L)))
    hu' he hg₁ i y z u hu hw
  have hA'' : Real.exp (A+4*(a+1)) ≤ L := (Real.exp_le_exp.mpr
    (add_le_add_left (show A ≤ A+1 from le_add_of_nonneg_right zero_le_one) _)).trans hA'
  have hw₂ := correction A₀ A₁ (h:=h) hg hr dual dist x seq t hL ha hD hh' hk hk' hx ht'
    hl hC hd hA'' q N he y z
  dsimp only at hw₀ hw₁ hw₂ hw₃
  unfold U step
  have heq : d = (seq h).2.2.1 := rfl
  rw [← heq]
  refine conjugate (N:=total K p w m B g b q c N) (α:=Real.exp (-(A*L))) (β:=((2^p:ℕ):ℝ)*Real.exp (-(A*L))) (shift K p w m B g b q c N false d) (pulse K p w m b q c hg₁ i (seq h) F)
    (fun v j => E (X h v j)) (fun v j => E (X (h+1) v j)) (fun v j => P' (X h v j))
    (fun v j => P' (X (h+1) v j)) (fun v j => P' (Z (X h v j))) ?_ ?_ ?_ ?_
  · with_reducible exact hw₀
  · with_reducible exact hw₁
  · with_reducible exact hw₂
  · with_reducible exact hw₃

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Address
section

/-! Each selected port represents the real time of its trace, with no extra precision assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

def location (A C a : ℝ) (dual : Bool) (ρ : Input)
    (h : Fin (All.digits A C (Tape.request ρ)))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request ρ))) (j : ℕ) :=
  Series.atTime A C a dual ρ
    (((h.val * All.outer (Tape.outer A a) a dual (Tape.request ρ) + o.val) *
      Series.repeats A a ρ)*PulseAddress.total (All.L (Tape.request ρ))+j)

theorem locate (t : ClockInput A C ρ)
    (h : Fin (All.digits A C (Tape.request ρ)))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request ρ)))
    (i : Fin (PulseAddress.total (All.L (Tape.request ρ)))) (hn : 0 < Series.repeats A a ρ) :
    location A C a dual ρ h o i.val = All.address h o i ∧
      Series.pick A C a dual ρ (location A C a dual ρ h o i.val) =
        traceLabels (All.L (Tape.request ρ)) dual (Select.chosenTime A C a dual ρ t h o) i.val := by
  have e := (Series.numbered (A:=A) (a:=a) (C:=C) (dual:=dual) (x:=ρ) h o ⟨0,hn⟩ i).2
  rw [Series.number, Nat.add_zero] at e
  unfold location
  rw [e,Series.pick_eq,PulseAddress.trace_choice dual _ i.isLt]
  exact ⟨rfl,rfl⟩

theorem represents {s : Times A C a dual ρ} (hr : Commands.Records A C a dual ρ s)
    (hs : Select.Controls A C a dual ρ s)
    (t : ClockInput A C ρ)
    (h : Fin (All.digits A C (Tape.request ρ)))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request ρ)))
    (i : Fin (PulseAddress.total (All.L (Tape.request ρ)))) :
    let L := All.L (Tape.request ρ)
    let y := Select.chosenTime A C a dual ρ t h o
    let v := PaddedTime.scale y (Series.repeats A a ρ)
    Represents (Tape.depth A a ρ) (Select.take A C a dual ρ t s (All.address h o i))
      (traceTimes L dual y v i.val) := by
  obtain ⟨_,_,_,_,h₁⟩ := hr t h o i
  rw [PulseAddress.clock_eq] at h₁
  exact ⟨h₁,(hs t h o i).2.1⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Track
section

/-! The full bounded-length word on the original words, with both their mask and the prepared command table retained. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}
open PulseGrid (CircuitBound circuit_append circuit_weaken circuit_idle quality quality_pos track_budget)

theorem track (hg : (2^p) = Moments.groupCount K (bits L P D)) (hr : (2^w) = Moments.groupSize K (bits L P D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power P:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hh : h ≤ cap L P) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ HaarFinalParam.duration L P)
    (hl : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L P) (Real.exp (-(C*cut L P*L))))
    (hA : 0 < A) (hA' : Real.exp (quality A a P+1+4*(a+1)) ≤ L)
    (hc : c = clockDepth a (quality A a P) L P) (hq : q = DigitalPulse.repeats L (HaarFinalParam.degree P))
    (F : Circuit (N+1)) (h₀ : RowMove.Matrix.inside K (2^w) (HaarTail.capacity (2^w) L P) c ≤
      RowMove.Matrix.extent K (2^w) (HaarTail.capacity (2^w) L P) q c N)
    (hF : rated (capacity_room (2^w) hL P) (capacity_two hL P) F h₀
      (Real.exp (-(quality A a P+1)*L)) (2^p))
    (sample : ℕ → ℝ) (hs : ∀ j < h, Represents c (sample j) (t j))
    (he : g = 2^p) (hg₁ : 1 ≤ g) (i : ℕ → Fin B) (y : Bits m) (z : Bits (B*span c))
    (u : ℕ → Header c) (hu : ∀ j < h, read (Hot.rows B (span c)) z (i j) = code (u j))
    (hw : ∀ j < h, lift (u j) = Loss.wave c dual (seq j) (sample j)) :
    let op := chosen (2^w) (chosen_count hg) dual
    let b := HaarTail.capacity (2^w) L P
    let E := signal A₀ A₁ b q N he y z false
    let X := fun j v s => E (pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x v) (op ∘ seq) t j s)
    let U := fun j => step K p w m b q c hg₁ (i j) (seq j) F
    CircuitBound ((List.range h).flatMap U) (X 0) (X h) (Real.exp (-A*L)) := by
  intro op b E X U
  refine circuit_weaken (chain_bound U X ?_) (track_budget hg hr hL ha hD hh A)
  intro j hj
  exact transition A₀ A₁ (h:=j) hg hr dual dist x seq t hL ha hD (Nat.le_trans hj hh) hk hk' hx
    (fun i hi => ht i (lt_of_lt_of_le hi hj)) hl hC hd (quality_pos hA ha) hA' hc hq F h₀ hF
    (sample j) (hs j hj) he hg₁ (i j) y z (u j) (hu j hj) (hw j hj)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Header Table
section

/-! The physical header table supplies every small step in a real-time evolution. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

theorem headers {s : Times A C a dual ρ} (hr : Commands.Records A C a dual ρ s)
    (hs : Select.Controls A C a dual ρ s)
    (t : ClockInput A C ρ)
    (h : Fin (All.digits A C (Tape.request ρ)))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request ρ))) (hn : 0 < Series.repeats A a ρ) :
    let L := All.L (Tape.request ρ)
    let y := Select.chosenTime A C a dual ρ t h o
    let d := Tape.depth A a ρ
    let c := Tape.index A C a dual ρ
    let z := Port.snapshot A C a dual ρ t s
    let J := location A C a dual ρ h o
    let v := PaddedTime.scale y (Series.repeats A a ρ)
    ∃ (sample : ℕ → ℝ) (u : ℕ → Header d),
      (∀ j < (PaddedPhysical.schedule L dual y).length,
        Represents d (sample j) (traceTimes L dual y v j)) ∧
      (∀ j < (PaddedPhysical.schedule L dual y).length,
        read (Hot.rows c (span d)) z (J j) = code (u j)) ∧
      (∀ j < (PaddedPhysical.schedule L dual y).length,
        lift (u j) = Loss.wave d dual (traceLabels L dual y j) (sample j)) := by
  intro L y d c z J v
  let sample := fun j => Select.take A C a dual ρ t s (J j)
  have hx (j : ℕ) := (Coherent.witnessed hr hs t (J j)).2
  choose u hu hw using hx
  rw [PulseAddress.count]
  refine ⟨sample,u,?_,fun j _ => hu j,?_⟩
  · intro j hj
    let i : Fin (PulseAddress.total L) := ⟨j,hj⟩
    have hloc := (locate t h o i hn).1
    unfold sample J
    change Represents d (Select.take A C a dual ρ t s (location A C a dual ρ h o i.val)) _
    rw [hloc]
    exact represents hr hs t h o i
  intro j hj
  let i : Fin (PulseAddress.total L) := ⟨j,hj⟩
  have hloc := (locate t h o i hn).2
  exact (hw j).trans (congrArg (fun x => Loss.wave d dual x (sample j)) hloc)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Visit
section

/-! A complete signed word uses the slot of each of its actual physical commands. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}
open PulseGrid (CircuitBound circuit_append circuit_weaken circuit_idle quality quality_pos track_budget)

open FourierSchur.OriginalAlphabet.Coherent (registers)
open PulseGrid (samplePrepared initialGrid orbit_reference traceLabels traceTimes)
open PaddedPhysical (countPower orbit orbit_norm orbit_end preparation schedule SetZero blockHamiltonian repetitions schedule_budget smallPower)

def visit (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : ℕ → Fin B)
    (F : Circuit (N+1)) (L : ℕ) (dual : Bool) (r₀ : ℝ) :=
  (List.range (PaddedPhysical.schedule L dual r₀).length).flatMap (fun j =>
    step K p w m b q c hg (i j) (traceLabels L dual r₀ j) F)

theorem visit_bound (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hn : HasSum (fun i => ‖x i‖^2) 1) (hx : ∀ i, SetZero (x i))
    (hl : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hA : 0 < A) (hA' : Real.exp (quality A a countPower+1+4*(a+1)) ≤ L)
    (hc : c = clockDepth a (quality A a countPower) L countPower) (hq : q = DigitalPulse.repeats L (HaarFinalParam.degree countPower))
    (F : Circuit (N+1)) (h₀ : RowMove.Matrix.inside K (2^w) (HaarTail.capacity (2^w) L countPower) c ≤
      RowMove.Matrix.extent K (2^w) (HaarTail.capacity (2^w) L countPower) q c N)
    (hF : rated (capacity_room (2^w) hL countPower) (capacity_two hL countPower) F h₀
      (Real.exp (-(quality A a countPower+1)*L)) (2^p))
    (r₀ v : ℝ) (hv : |v| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (sample : ℕ → ℝ) (hs : ∀ j < (PaddedPhysical.schedule L dual r₀).length,
      Represents c (sample j) (traceTimes L dual r₀ v j))
    (he : g = 2^p) (hg₁ : 1 ≤ g) (i : ℕ → Fin B) (y : Bits m) (z : Bits (B*span c))
    (u : ℕ → Header c) (hu : ∀ j < (PaddedPhysical.schedule L dual r₀).length,
      read (Hot.rows B (span c)) z (i j) = code (u j))
    (hw : ∀ j < (PaddedPhysical.schedule L dual r₀).length,
      lift (u j) = Loss.wave c dual (traceLabels L dual r₀ j) (sample j)) :
    let b := HaarTail.capacity (2^w) L countPower
    let J := prepared A₀ A₁ b q N he y z dual dist
    let U := visit K p w m b q c hg₁ i F L dual r₀
    CircuitBound U (fun i j => J (x i) j)
      (fun i j => J (orbit dual r₀ (x i) (v^4)) j) (2*Real.exp (-A*L)) := by
  intro b J U
  let m' := (PaddedPhysical.schedule L dual r₀).length
  let seq := traceLabels L dual r₀
  let t := traceTimes L dual r₀ v
  have ht : ∀ i < m', |t i| ≤ HaarFinalParam.duration L countPower := fun i _ =>
    PulseGrid.traceTimes_bound hL hv dual r₀ i
  have h₁ := track A₀ A₁ (h:=m') hg hr dual dist x seq t hL ha hD
    (schedule_budget hL dual r₀).1 hk hk' hn ht hl hC hd hA hA' hc hq F h₀ hF
    sample hs he hg₁ i y z u hu hw
  have h₂ := finish A₀ A₁ hg hr dual dist x hL ha hD hk hk' hn hx hl hC hd r₀ v hv b q N he y z
  let op := chosen (2^w) (chosen_count hg) dual
  let E := signal A₀ A₁ b q N he y z false
  let X := fun i j => E (pulseState (k:=k) (l:=l) (g:=2^p) (r:=2^w) dual dist (x i)
    (op ∘ seq) t m' j)
  rw [two_mul]
  exact coherent_triangle (x:=fun i j => run U (J (x i) j)) (y:=X)
    (z:=fun i j => J (orbit dual r₀ (x i) (v^4)) j) h₁ h₂

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Timer
section

/-! Compute the clock table independently of the data, leaving the mask, retained seed, and data ready for coherent use. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot slot_run slot_ket)
open NandCompiler (ket zeros)
open PulseAddress.Bank
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open scoped Classical
variable {A C a : ℝ} {dual : Bool} {n p m : ℕ}
variable {Q : Tape.Loader A C a dual}

def timeBanks (A C a : ℝ) (dual : Bool) (Q : Tape.Loader A C a dual) (x : Input) :
    Circuit (Tape.width A C a dual x) :=
  Tape.together (Timed.clock A C x) ([] : Circuit (Opening.width a x)) (Q x)

theorem time_banks_uniform (hQ : Uniform parameters _ Q) :
    Uniform parameters _ (timeBanks A C a dual Q) := by
  have h := Tape.work_fast A C a dual
  have hh := Timed.beside_uniform (Timed.clock_fast A C) (GridPrinter.fadd (Opening.fast_width a) h)
    (Timed.beside_uniform (Opening.fast_width a) h hQ)
  have he : timeBanks A C a dual Q = Timed.beside (Timed.clock A C) (Timed.beside (Opening.width a) Q) := by
    funext x
    rfl
  rw [he]
  exact hh

def timeRead (A C a : ℝ) (dual : Bool) (Q : Tape.Loader A C a dual) (x : Input) :
    Circuit (Select.width A C a dual x) :=
  List.append (α:=Gate (Select.width A C a dual x))
    (Timed.extend (Tape.work A C a dual) (timeBanks A C a dual Q) x) (Select.gates A C a dual x)

theorem time_read_uniform (hQ : Uniform parameters _ Q) :
    Uniform parameters _ (timeRead A C a dual Q) :=
  TMAdjoint.uniform_append (Timed.extend_uniform (Tape.work_fast A C a dual)
    (Select.width_fast A C a dual) (time_banks_uniform hQ)) (Select.gates_uniform A C a dual)

def clockCircuit (A C a : ℝ) (dual : Bool) (Q : Tape.Loader A C a dual) :=
  Port.stream A C a dual (Commands.combine A C a dual (timeRead A C a dual Q))

theorem clock_uniform (hQ : Uniform parameters _ Q) :
    Uniform parameters _ (clockCircuit A C a dual Q) :=
  Port.stream_uniform (Commands.combined_uniform (time_read_uniform hQ))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Evolution
section

/-! Complete real-time evolution on one signed command, including all subdivisions and the two coordinate transforms at every pulse. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open PulseGrid (reference_error clock_bounds loss_clock)
open Dispatch.Coordinate (axesOrder all_axes loss)
open HaarQuadrature
open DigitalPulse (capacity_room capacity_two)
variable {D P : ℕ} {a A C : ℝ}
open PulseGrid (CircuitBound circuit_append circuit_weaken circuit_idle quality quality_pos track_budget)

open FourierSchur.OriginalAlphabet.Coherent (registers)
open PulseGrid (samplePrepared initialGrid orbit_reference traceLabels traceTimes)
open PaddedPhysical (countPower orbit orbit_norm orbit_end preparation schedule SetZero blockHamiltonian repetitions schedule_budget smallPower)

def execute (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : ℕ → Fin B)
    (F : Circuit (N+1)) (L : ℕ) (A a : ℝ) (dual : Bool) (r₀ : ℝ) :=
  (List.range (repetitions L (A+1) a)).flatMap (fun _ => visit K p w m b q c hg i F L dual r₀)

theorem evolution_bound (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hn : HasSum (fun i => ‖x i‖^2) 1) (hx : ∀ i, SetZero (x i))
    (hl : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hA : 0 < A) (hA' : Real.exp (quality ((A+1)+1) a countPower+1+4*(a+1)) ≤ L)
    (hc : c = clockDepth a (quality ((A+1)+1) a countPower) L countPower) (hq : q = DigitalPulse.repeats L (HaarFinalParam.degree countPower))
    (F : Circuit (N+1)) (h₀ : RowMove.Matrix.inside K (2^w) (HaarTail.capacity (2^w) L countPower) c ≤
      RowMove.Matrix.extent K (2^w) (HaarTail.capacity (2^w) L countPower) q c N)
    (hF : rated (capacity_room (2^w) hL countPower) (capacity_two hL countPower) F h₀
      (Real.exp (-(quality ((A+1)+1) a countPower+1)*L)) (2^p))
    (hD₁ : 1 ≤ D) (r₀ : ℝ) (hr₀ : |r₀| ≤ (((2^p)*(2^w):ℕ):ℝ)/D)
    (hs₀ : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (sample : ℕ → ℝ) (hs : ∀ j < (PaddedPhysical.schedule L dual r₀).length,
      Represents c (sample j) (traceTimes L dual r₀ (PaddedTime.scale r₀ (repetitions L (A+1) a)) j))
    (he : g = 2^p) (hg₁ : 1 ≤ g) (i : ℕ → Fin B) (y : Bits m) (z : Bits (B*span c))
    (u : ℕ → Header c) (hu : ∀ j < (PaddedPhysical.schedule L dual r₀).length,
      read (Hot.rows B (span c)) z (i j) = code (u j))
    (hw : ∀ j < (PaddedPhysical.schedule L dual r₀).length,
      lift (u j) = Loss.wave c dual (traceLabels L dual r₀ j) (sample j)) :
    let b := HaarTail.capacity (2^w) L countPower
    let J := prepared A₀ A₁ b q N he y z dual dist
    let U := execute K p w m b q c hg₁ i F L A a dual r₀
    let Y := QueryPrecision.evolution (blockHamiltonian k l ((2^p)*(2^w)) dual) ((2^p)*(2^w):ℕ) r₀
    CircuitBound U (fun i j => J (x i) j) (fun i j => J (Y (x i)) j) (Real.exp (-A*L)) := by
  intro b J U Y
  let n := repetitions L (A+1) a
  let v := PaddedTime.scale r₀ n
  have hgr : (2^p)*(2^w) = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hv : |v| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 r₀ hr₀).1
  let V := visit K p w m b q c hg₁ i F L dual r₀
  refine circuit_weaken (iterations (g:=2^p) (r:=2^w) dual J (fun _ => V) r₀ n hN.1 x hx hn ?_)
    (groupLoop_budget hL A a hs₀)
  intro j _ w₀ hw₀ hn₀
  exact visit_bound A₀ A₁ (A:=(A+1)+1) hg hr dual dist w₀ hL ha hD hk hk' hn₀ hw₀
    hl hC hd (by linarith only [hA]) hA' hc hq F h₀ hF r₀ v hv sample hs he hg₁ i y z u hu hw

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Timer State
section

/-! A bare input clock occupies the leading pins of the clock workspace. Every other bit starts clean. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot slot_run slot_ket)
open NandCompiler (ket zeros join clean_ket)
open PulseAddress.Bank
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open scoped Classical
variable {A C a : ℝ} {dual : Bool} {n p m : ℕ}
variable {Q : Tape.Loader A C a dual}

def clockReady (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x)) :
    Bits (Commands.size A C a dual x) :=
  let n := Tape.work A C a dual x
  join (join (join t (join (zeros (Opening.width a x)) (zeros n))) (zeros n))
    (zeros (Commands.extra A C a dual x))

def clockLoaded (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) : Bits (Commands.size A C a dual x) :=
  let d := Tape.depth A a x
  join (join (join t (join (zeros (Opening.width a x)) (Select.words d s)))
    (Select.words d (Select.take A C a dual x t s))) (Commands.staticBits A C a dual x)

theorem time_read (Q : Tape.Loader A C a dual) (x : Input)
    (s : Fin (Tape.index A C a dual x) → ℝ)
    (hs : run (Q x) (blank (Tape.index A C a dual x) (Tape.depth A a x)) =
      loaded (Tape.index A C a dual x) (Tape.depth A a x) s)
    (t : Bits (Timed.clock A C x)) :
    let n := Tape.work A C a dual x
    let m := Opening.width a x
    let F := front (Timed.clock A C x) (m+n)
    run (timeRead A C a dual Q x)
      (clean _ n (slot F t (ReachPad (Nat.le_add_right m n) (ket (zeros m))))) =
      Select.result A C a dual x t s (ket (zeros m)) := by
  intro n m F
  rw [Tape.clean_blank,Select.loaded_ket] at hs
  have ht := Select.together_slot ([] : Circuit m) (Q x) t (ket (zeros m)) (ket (zeros m)) _ rfl hs
  erw [Select.attach_ket] at ht
  erw [timeRead,run_append,Timed.extend,← ReachPad_add]
  erw [PulseGrid.extend_action,timeBanks,ht,ReachPad_add]
  have he := Select.select_run (Select.work_pos A C a dual x) (Select.retained A C a dual x) t
    (Select.words (Tape.depth A a x) s) (ket (zeros m))
  erw [Select.active,Select.enabled_words] at he
  exact he

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Phase
section

/-! Each signed phase is represented by its real-time circuit on the actual stored command word. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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

abbrev dimension (z : ℕ) := (2^groupBits z)*(2^localBits z)

theorem dimension_eq (z : ℕ) : dimension z = 2^Fan.Request.exponent z :=
  Moments.group_partition (limit z) (Fan.Request.exponent z)

theorem requested_dim (ρ : Input) : All.d (Tape.request ρ) = ρ.2.2.2.1 := by
  exact Tape.dimension _ _ _ _ _

theorem amplitude (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))))
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    |Select.chosenTime A C a dual (Fan.Request.input z) t h o| ≤
      (dimension z : ℝ) / Fan.Request.dim z := by
  have e := Select.chosen_bound A C a dual (Fan.Request.input z) t hL
    (by rw [requested_dim]; exact hd) h o
  rw [requested_dim] at e
  rw [dimension_eq]
  exact e

theorem repeats_pos (A a : ℝ) (z : ℕ)
    (hL : 240 ≤ Fan.Request.level z) (hd : 1 ≤ Fan.Request.dim z) :
    0 < Series.repeats A a (Fan.Request.input z) :=
  (PaddedTime.fixed_subdivision (c:=countPower) hL hd (dimension_eq z)
    (smallPower ((Request.target A a+1)+1) (a+1))).1

def packet (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z))
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l) (dist : Haar.Design (dimension z))
    (v : States k l (2^groupBits z) (2^localBits z)) (j : Fin dist.n) : Space (extent A C a dual M z) :=
  enter A C a dual M z θ t he u L R
    ((preparation k l (2^groupBits z) (2^localBits z) dual dist v) j)

def phase (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) : Circuit (extent A C a dual M z) :=
  execute (limit z) (groupBits z) (localBits z) (M z) (capacity z)
    (Request.rounds z) (depth A a z) (slots_pos z)
    (location A C a dual (Fan.Request.input z) h o) (trigger (gates A a z)) (Fan.Request.level z)
    (Request.target A a) a dual (Select.chosenTime A C a dual (Fan.Request.input z) t h o)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Timer Run
section

/-! Clock computation produces the chosen headers without touching either active word. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot slot_run slot_ket)
open NandCompiler (ket zeros join clean_ket)
open PulseAddress.Bank
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open scoped Classical
variable {A C a : ℝ} {dual : Bool} {n p m : ℕ}
variable {Q : Tape.Loader A C a dual}

theorem put (x : Bits m) (y : Bits n) (v : Space m) (h : v = ket x) :
    slot (flat m n) y v = ket (join x y) := by
  rw [h,slot_ket]
  rfl

theorem clock_end (x : Input) (s : Fin (Tape.index A C a dual x) → ℝ)
    (t : Bits (Timed.clock A C x)) :
    Port.withPort A C a dual x t s (Commands.endState A C a dual x
      (Select.result A C a dual x t s (ket (zeros (Opening.width a x))))) =
      ket (join (clockLoaded A C a dual x t s) (Port.snapshot A C a dual x t s)) := by
  let d := Tape.depth A a x
  let w := Select.words d s
  let v := Select.words d (Select.take A C a dual x t s)
  let b := zeros (Opening.width a x)
  let e := Commands.staticBits A C a dual x
  have h₁ := put (join t (join b w)) v _ (Select.prepared_ket t w b)
  have h₂ := put (join (join t (join b w)) v) e _ h₁
  have h₃ := put (join (join (join t (join b w)) v) e) (Port.snapshot A C a dual x t s) _ h₂
  exact h₃

theorem timer_run (Q : Tape.Loader A C a dual) (x : Input)
    (s : Fin (Tape.index A C a dual x) → ℝ)
    (hs : run (Q x) (blank (Tape.index A C a dual x) (Tape.depth A a x)) =
      loaded (Tape.index A C a dual x) (Tape.depth A a x) s)
    (t : Bits (Timed.clock A C x)) :
    run (clockCircuit A C a dual Q x)
      (ket (join (clockReady A C a dual x t) (zeros (Port.extra A C a dual x)))) =
    ket (join (clockLoaded A C a dual x t s) (Port.snapshot A C a dual x t s)) := by
  have ht := time_read Q x s hs t
  dsimp only at ht
  have hc := Commands.combined_run (timeRead A C a dual Q) x ht
  let m := Opening.width a x
  let n := Tape.work A C a dual x
  let E := front (Timed.clock A C x) (m+n)
  let w := clean _ (Commands.extra A C a dual x)
    (clean _ n (slot E t (ReachPad (Nat.le_add_right m n) (ket (zeros m)))))
  have hw : w = ket (clockReady A C a dual x t) := by
    unfold w clockReady
    rw [ReachPad_add,clean_ket,slot_ket,clean_ket,clean_ket]
    unfold E front
    rw [GridFlagAux.pack_turn]
    rfl
  have he : run (clockCircuit A C a dual Q x) (clean _ (Port.extra A C a dual x) w) =
      Port.withPort A C a dual x t s
        (Commands.endState A C a dual x (Select.result A C a dual x t s (ket (zeros m)))) := by
    erw [clockCircuit,Port.stream,run_append,Timed.extend,← ReachPad_add,PulseGrid.extend_action,hc,ReachPad_add]
    exact Port.dispatch_run A C a dual x t s (ket (zeros m))
  rw [hw,clean_ket] at he
  exact he.trans (clock_end x s t)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Segment
section

/-! Program text is independent of the value of the control clock. Time dependence resides entirely in the computed word. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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

def base (A a : ℝ) (dual : Bool) (z h o : ℕ) :=
  ((h*All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))+o) *
    Series.repeats A a (Fan.Request.input z))*PulseAddress.total (Fan.Request.level z)

def slice (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) : Circuit (extent A C a dual M z) :=
  (List.range (PulseAddress.total (Fan.Request.level z))).flatMap
    (fun j => unit A C a dual M z (base A a dual z h o+j))

def segment (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) : Circuit (extent A C a dual M z) :=
  (List.range (Series.repeats A a (Fan.Request.input z))).flatMap (fun _ => slice A C a dual M z h o)

theorem segment_eq (M : ℕ → ℕ) (t : ClockInput A C (Fan.Request.input z))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) (hn : 0 < Series.repeats A a (Fan.Request.input z)) :
    segment A C a dual M z h.val o.val = phase A C a dual M z t h o := by
  let ρ := Fan.Request.input z
  let y := Select.chosenTime A C a dual ρ t h o
  let L := Fan.Request.level z
  have hp : slice A C a dual M z h.val o.val =
      visit (limit z) (groupBits z) (localBits z) (M z) (capacity z) (Request.rounds z)
        (depth A a z) (slots_pos z) (location A C a dual ρ h o) (trigger (gates A a z)) L dual y := by
    unfold visit slice
    rw [PulseAddress.count]
    apply List.flatMap_congr
    intro j hj
    let i : Fin (PulseAddress.total L) := ⟨j,List.mem_range.mp hj⟩
    have hh := (locate t h o i hn).2
    exact congrArg (fun u => step (limit z) (groupBits z) (localBits z) (M z)
      (capacity z) (Request.rounds z) (depth A a z) (slots_pos z)
      (location A C a dual ρ h o j) u (trigger (gates A a z))) hh
  unfold phase execute segment
  rw [hp]
  rfl

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Realized
section

/-! A generated subprogram for a single selected time, uniformly valid for all occupancies and reference systems. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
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

theorem row_dimension (z : ℕ) : rank z = 2^localBits z := rfl

theorem realized (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : I → States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : HasSum (fun i => ‖x i‖^2) 1) (hx : ∀ i, SetZero (x i))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := QueryPrecision.evolution (blockHamiltonian k l (dimension z) dual) (dimension z:ℕ) y
    let J := packet A C a dual M z θ t he u L R dist
    CircuitBound (phase A C a dual M z t h o) (fun i j => J (x i) j)
      (fun i j => J (Y (x i)) j) (Real.exp (-(Request.target A a)*Fan.Request.level z)) := by
  intro y Y J
  obtain ⟨h₀,hF⟩ := instrument ha hA H hD
  obtain ⟨v,d,hv,hd',hw⟩ := headers hr hs t h o (repeats_pos A a z H.1 hD₁)
  have h₁ : 2^groupBits z =
      Moments.groupCount (limit z) (bits (Fan.Request.level z) countPower (Fan.Request.dim z)) := rfl
  have h₂ : 2^localBits z =
      Moments.groupSize (limit z) (bits (Fan.Request.level z) countPower (Fan.Request.dim z)) := rfl
  have hh := evolution_bound (K:=limit z) (p:=groupBits z) (w:=localBits z)
    (c:=depth A a z) (B:=Fan.Request.count A C a dual z) (q:=Request.rounds z)
    (N:=Rack.workspace A a z) (A:=Request.target A a)
    L R h₁ h₂ dual dist x H.1 ha hD hk hl hn hx H.2.1 hC hd (target_pos hA a)
    H.2.2.1 (depth_eq A a z) (Request.rounds_eq z).symm (trigger (gates A a z)) h₀
    hF hD₁ y (amplitude t h o H.1 hD₁) H.2.2.2.2 v hv he (slots_pos z)
    (location A C a dual (Fan.Request.input z) h o) u
    (Port.snapshot A C a dual (Fan.Request.input z) t θ) d hd' hw
  dsimp only at hh
  unfold J packet enter phase Y extent Request.capacity
  dsimp only [row_dimension,dimension,y]
  unfold prepared at hh
  dsimp only [total, top, Coherent.held, Active.offset, Cell.head] at ⊢
  dsimp only [DigitalPulse.Edge.Dispatch.Coordinate.width, ClockLift.size, y] at hh
  with_reducible exact hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Time Wire
section

/-! Clock computation is placed between the two-word prefix and matrix registers by reassociating the same contiguous wires. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Control Retained
open GridPrinter.Request (Input parameters)
open ShuffleLift (slot slot_run slot_ket)
open NandCompiler (ket zeros join clean_ket)
open PulseAddress.Bank
open Model.Generation EffectiveLibraryBits EffectiveLibraryTime
open scoped Classical
variable {A C a : ℝ} {dual : Bool} {n p m : ℕ}
variable {Q : Tape.Loader A C a dual}

open PulseCompact (beside)
open FourierSchur.OriginalAlphabet.Empty (Same)
open Fan (Planes bytes)
open ClockLift
open Port (span)
variable {k l K B g b q N w c s r d : ℕ}

def relocate (h : n = m) (U : Circuit n) : Circuit m := h ▸ U

theorem relocated {x y : Bits n} {x' y' : Bits m}
    (h : n = m) (hx : Same x x') (hy : Same y y') (U : Circuit n)
    (hu : run U (ket x) = ket y) :
    run (relocate h U) (ket x') = ket y' := by
  subst m
  rw [← eq_of_heq hx.bits,← eq_of_heq hy.bits]
  exact hu

theorem reassociate (x : Bits k) (y : Bits m) (a : Bits n) (b : Bits p) :
    Same (join x (join y (join a b))) (join (join x (join y a)) b) := by
  have h := ((Same.assoc x y (join a b)).trans (Same.assoc (join x y) a b))
  have e := (Same.assoc x y a).append b
  exact h.trans ⟨e.width.symm,e.bits.symm⟩

theorem with_prefix (x : Bits k) (a b : Bits n) (V : Circuit n)
    (h : run V (ket a) = ket b) :
    run (beside k V) (ket (join x a)) = ket (join x b) := by
  have he (v : Bits n) : slot (front k n) x (ket v) = ket (join x v) := by
    rw [slot_ket,front,GridFlagAux.pack_turn]
    rfl
  rw [← he,← he,beside,front,slot_run,h]

def timed (k m : ℕ) (n p : ℕ) (V : Circuit (n+p)) : Circuit (k+(m+n)+p) :=
  relocate (by omega : k+(m+(n+p)) = k+(m+n)+p) (beside k (beside m V))

theorem timed_run (x : Bits k) (y : Bits m) (a a' : Bits n) (b b' : Bits p)
    (V : Circuit (n+p)) (hv : run V (ket (join a b)) = ket (join a' b')) :
    run (timed k m n p V) (ket (join (join x (join y a)) b)) =
      ket (join (join x (join y a')) b') :=
  relocated (by omega : k+(m+(n+p)) = k+(m+n)+p) (reassociate x y a b) (reassociate x y a' b') _
    (with_prefix x _ _ _ (with_prefix y _ _ V hv))

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Segment Uniform
section

/-! Binary indexed generation and exact trace for every individual command, suitable for a nonconstant outer schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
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

variable {Z H O : ℕ → ℕ}
theorem outer_fast (A a : ℝ) (dual : Bool) :
    Fast (fun z => All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z))) := by
  cases dual
  · exact fast_const 1
  · exact (PulseAddress.Outer.fast_length (Tape.outer A a+1) (a+1)).comp Fan.Request.level_fast

theorem base_fast (A a : ℝ) (dual : Bool) (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Fast (fun z => base A a dual (Z z) (H z) (O z)) :=
  fmul (fmul (fadd (fmul hh ((outer_fast A a dual).comp hz)) ho)
    ((Series.repeat_fast A a).comp (input_fast.comp hz)))
    (PulseAddress.fast_total.comp (Fan.Request.level_fast.comp hz))

theorem transpose_index {W : ℕ → ℕ} (U : ∀ z, ℕ → Circuit (W z))
    (hU : Uniform parameters _ (indexed U)) (hz : Fast Z) (hh : Fast H) :
    Uniform parameters (fun t => W (Z t.unpair.1))
      (indexed (fun z j => U (Z z) (H z+j))) := by
  have f := TMPair.unpair.fst
  have hn := TMPair.pair.comp ((hz.comp f).pair (fadd (hh.comp f) TMPair.unpair.snd))
  have he := uniform_reindex hU hn
  let b := fun t : ℕ => Nat.unpair (Nat.pair (Z t.unpair.1) (H t.unpair.1+t.unpair.2))
  have hb : b = fun t => (Z t.unpair.1,H t.unpair.1+t.unpair.2) := by
    funext t
    exact Nat.unpair_pair _ _
  change Uniform parameters (fun t => W (b t).1) (fun t => U (b t).1 (b t).2) at he
  rw [hb] at he
  exact he

theorem slice_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    Uniform parameters (fun z => extent A C a dual M (Z z))
      (fun z => slice A C a dual M (Z z) (H z) (O z)) :=
  uniform_range (fun z j => unit A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j))
    ((extent_fast A C a dual hm).comp hz) (PulseAddress.fast_total.comp (Fan.Request.level_fast.comp hz))
    (fun z => Series.expand_length (fun j => unit A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j)) (PulseAddress.total (Fan.Request.level (Z z))) (fun j => unit_length A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j)))
    (transpose_index (unit A C a dual M) (unit_uniform A C a dual hm) hz (base_fast A a dual hz hh ho))

theorem segment_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M)
    (hz : Fast Z) (hh : Fast H) (ho : Fast O) :
    let U := fun z => segment A C a dual M (Z z) (H z) (O z)
    Uniform parameters (fun z => extent A C a dual M (Z z)) U ∧
      Uniform parameters (fun z => extent A C a dual M (Z z)) (fun z => dagger (U z)) := by
  have hs := slice_uniform A C a dual hm hz hh ho
  have hlen (z : ℕ) : 1 ≤ (slice A C a dual M (Z z) (H z) (O z)).length :=
    Nat.le_trans (PulseAddress.Bank.total_pos (L:=Fan.Request.level (Z z)) (Nat.succ_pos _))
      (Series.expand_length (fun j => unit A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j)) (PulseAddress.total (Fan.Request.level (Z z))) (fun j => unit_length A C a dual M (Z z) (base A a dual (Z z) (H z) (O z)+j)))
  have hp := uniform_range (fun z _ => slice A C a dual M (Z z) (H z) (O z))
    ((extent_fast A C a dual hm).comp hz) ((Series.repeat_fast A a).comp (input_fast.comp hz))
    (fun z => Series.expand_length (fun _ => slice A C a dual M (Z z) (H z) (O z)) _ (fun _ => hlen z)) (uniform_reindex hs TMPair.unpair.fst)
  exact ⟨hp,TMAdjoint.uniform_dagger hp⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Time Load
section

/-! The physical clock is installed on a sampled state, leaving all design and data amplitudes untouched. -/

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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open NandCompiler (ket join zeros)
open GridPrinter.Request (Input)
open Interlock (loader loaded_once)
open SmallEraseTM (uniform_flat)
open Model.Generation Computability
variable {d : ℕ}

def load (K p w m d B g b q c N : ℕ) (V : Circuit (d+B*span c)) :
    Circuit (total K p w (m+d) B g b q c N) :=
  loader g (2^w) c (space K g p w b q c N) (timed (Masked.total K p w) m d (B*span c) V)

theorem load_signal (b q N : ℕ) (he : g = 2^p) (y : Bits m)
    (a a' : Bits d) (z z' : Bits (B*span c))
    (V : Circuit (d+B*span c)) (hv : run V (ket (join a z)) = ket (join a' z'))
    (u : Bool) (v : W k l (2^p) (2^w)) :
    run (load K p w m d B g b q c N V)
      (signal A₀ A₁ b q N he (join y a) z u v) =
      signal A₀ A₁ b q N he (join y a') z' u v := by
  rw [signal_eq,signal_eq,weighted,weighted,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  refine congrArg (fun U => scan (dataLeft (2*c) u v) j • U) ?_
  let e := start K p w (m+d)
  let s := space K g p w b q c N
  let H := Loss.observed (Fin.cast he) j.1
  let T := timed (Masked.total K p w) m d (B*span c) V
  let x := Masked.ready (paired A₀ A₁ j.2)
  have hh := loaded_once (m:=e) (p:=B) s H T (ket (join (join x (join y a)) z))
  rw [show run T (ket (join (join x (join y a)) z)) =
      ket (join (join x (join y a')) z') from timed_run x y a a' z z' V hv] at hh
  unfold load cell seed Interlock.Packet.attachAll
  dsimp only [total,top,Coherent.held,Active.offset,carry,ClockLift.pre,Fan.body]
  dsimp only [e,s,T,H,x] at hh
  exact hh

theorem load_length (K p w m d B g b q c N : ℕ) (V : Circuit (d+B*span c)) :
    (load K p w m d B g b q c N V).length = V.length := by
  have hl {j r : ℕ} (h : j = r) (U : Circuit j) : (relocate h U).length = U.length := by
    subst r
    rfl
  rw [load,Interlock.loader_price,timed,hl,beside,place_length,beside,place_length]

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Time Print
section

/-! Uniform placement of the clock loader via a contiguous change of parentheses and the shared work area. -/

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

open FourierSchur.OriginalAlphabet.Coherent (weighted cell moved contracted distState changeLoss)
open Dispatch.Ma (dataLeft)

open PulseGrid (CoherentBound coherent_triangle coherent_zero coherent_mono clockDepth)
open PulseCompact.Program.Expanded (Calibrated Represents)
variable {I : Type*} {d L B h : ℕ} {α β γ : ℝ}

open NandCompiler (ket join zeros)
open GridPrinter.Request (Input)
open Interlock (loader loaded_once)
open SmallEraseTM (uniform_flat)
open Model.Generation Computability
variable {d : ℕ}

theorem relocate_uniform {M N : ℕ → ℕ} (he : ∀ z, M z = N z) (U : ∀ z, Circuit (M z))
    (hU : Uniform parameters _ U) :
    Uniform parameters N (fun z => relocate (he z) (U z)) := by
  have e := funext he
  subst N
  exact hU

theorem timed_uniform {K M D P : ℕ → ℕ} {V : ∀ z, Circuit (D z+P z)}
    (hk : Fast K) (hm : Fast M) (hd : Fast D) (hp : Fast P) (hv : Uniform parameters _ V) :
    Uniform parameters (fun z => K z+(M z+D z)+P z)
      (fun z => timed (K z) (M z) (D z) (P z) (V z)) :=
  relocate_uniform (fun z => by omega : ∀ z, K z+(M z+(D z+P z)) = K z+(M z+D z)+P z) _
    (RowMove.beside_uniform hk (fadd hm (fadd hd hp))
      (RowMove.beside_uniform hm (fadd hd hp) hv))

theorem loader_uniform {M L G R T N : ℕ → ℕ}
    {V : ∀ z, Circuit (M z + L z * span (T z))}
    (hm : Fast M) (hl : Fast L) (hg : Fast G) (hr : Fast (fun z => 2^R z))
    (ht : Fast T) (hn : Fast N) (hv : Uniform parameters _ V) :
    Uniform parameters _
      (fun z => loader (G z) (2^R z) (T z) (N z) (V z)) := by
  have hp := Port.span_fast ht
  have hu := planes_fast hr ht
  have ha := fadd (fadd hm (fmul hl hp)) (fmul hg hu)
  have h₁ := uniform_flat hv (fun z => G z*bytes (2^R z) (2*T z)) ha
  have hb := fadd ha (fmul hg (fadd hp hu))
  have h₂ := uniform_flat h₁ (fun z => G z*(span (T z)+bytes (2^R z) (2*T z))) hb
  have hc := fadd hb (fast_const 1)
  have h₃ := uniform_flat h₂ (fun _ => 1) hc
  have hd := fadd hc (fmul hg (Cell.head_fast hr ht))
  have h₄ := uniform_flat h₃ (fun z => G z*Cell.head (2^R z) (T z)) hd
  exact uniform_flat h₄ N (fadd hd hn)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Signed
section

/-! True-time gate-level signed operation, evaluated at one outer index and one bit of the retained request. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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

theorem signed (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (hD₁ : 1 ≤ Fan.Request.dim z) (hC : 128*(a+1) ≤ C)
    (dist : Haar.Design (dimension z)) (x : I → States k l (2^groupBits z) (2^localBits z))
    (hd : dist.Good (4*cut (Fan.Request.level z) countPower)
      (Real.exp (-(C*cut (Fan.Request.level z) countPower*Fan.Request.level z))))
    (hk : k ≤ dimension z * 2^localBits z) (hl : l ≤ dimension z * 2^localBits z)
    (hn : HasSum (fun i => ‖x i‖^2) 1) (hx : ∀ i, SetZero (x i))
    (h : Fin (All.digits A C (Tape.request (Fan.Request.input z))))
    (o : Fin (All.outer (Tape.outer A a) a dual (Tape.request (Fan.Request.input z)))) :
    let y := Select.chosenTime A C a dual (Fan.Request.input z) t h o
    let Y := QueryPrecision.evolution (blockHamiltonian k l (dimension z) dual) (dimension z:ℕ) y
    let J := packet A C a dual M z θ t he u L R dist
    CircuitBound (segment A C a dual M z h.val o.val) (fun i j => J (x i) j)
      (fun i j => J (Y (x i)) j) (Real.exp (-(Request.target A a)*Fan.Request.level z)) := by
  rw [segment_eq M t h o (repeats_pos A a z H.1 hD₁)]
  exact realized hr hs t he u L R ha hA H hD hD₁ hC dist x hd hk hl hn hx h o

theorem segment_trace (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z h o : ℕ) :
    Trace (trigger (gates A a z)) (segment A C a dual M z h o)
      (Series.repeats A a (Fan.Request.input z) *
        (PulseAddress.total (Fan.Request.level z) * (slots z * Request.rounds z))) := by
  exact Series.trace_range (D:=fun _ => slice A C a dual M z h o)
    (fun _ => Series.trace_range (D:=fun j => unit A C a dual M z (base A a dual z h o+j))
      (fun j => unit_calls A C a dual M z (base A a dual z h o+j)) _) _

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Prepare
section

/-! One real table computation is shared by every occurrence of an angle. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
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

def spectator (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :=
  M z + Commands.size A C a dual (Fan.Request.input z)

def arm (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (Q : Tape.Loader A C a dual) (z : ℕ) :
    Circuit (extent A C a dual (spectator A C a dual M) z) :=
  load (limit z) (groupBits z) (localBits z) (M z)
    (Commands.size A C a dual (Fan.Request.input z)) (Fan.Request.count A C a dual z)
    (slots z) (capacity z) (Request.rounds z) (depth A a z) (Rack.workspace A a z)
    (clockCircuit A C a dual Q (Fan.Request.input z))

theorem spectator_fast (A C a : ℝ) (dual : Bool) (hm : Fast M) :
    Fast (spectator A C a dual M) :=
  fadd hm ((Port.cmd_fast A C a dual).comp input_fast)

theorem arm_uniform (hm : Fast M)
    (hQ : Uniform GridPrinter.Request.parameters _ Q) :
    Uniform parameters _ (arm A C a dual M Q) := by
  have hV := Fan.Request.pull input_fast (clock_uniform hQ)
  have hc := depth_fast A a
  have hn := Fan.Request.count_fast A C a dual
  have hm₀ := initial_fast limit_fast Rack.group_fast Rack.local_fast
  have hh := timed_uniform (D:=fun z => prefixSize A C a dual z)
    (P:=fun z => Port.extra A C a dual (Fan.Request.input z))
    hm₀ hm ((Port.cmd_fast A C a dual).comp input_fast)
    ((Port.extra_fast A C a dual).comp input_fast) hV
  have hs := space_fast (F:=fun z => trigger (gates A a z)) limit_fast slots_fast
    Rack.group_fast Rack.local_fast rank_fast capacity_fast Request.rounds_fast hc
    (Rack.workspace_fast A a) Request.rounds_pos (uniform_trigger (Device.printed A a))
  exact loader_uniform (R:=localBits) (fadd hm₀ (spectator_fast A C a dual hm)) hn
    slots_fast rank_fast hc hs hh

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
