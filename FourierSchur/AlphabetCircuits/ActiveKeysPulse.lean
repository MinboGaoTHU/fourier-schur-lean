import FourierSchur.AlphabetCircuits.CoherentUnrestricted
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.Interactions.LedgerChosen
import FourierSchur.PulseCircuits.VariableVacuum
import FourierSchur.CircuitPrimitives.SmallUniformPathUpdate
import FourierSchur.CircuitPrimitives.PulseCompactPhysical

-- Original Alphabet Active Keys Pulse
section

/-! The actual emitted Ma, occupancy swap, packed real-group query, matrix batch and inverse sequence. This estimate uses the complete superposition and all over-capacity rows. -/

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

def pulse (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : Fin n) (u : PulseChoice)
    (F : Circuit (N+1)) :=
  Interlock.close (rotate K p w m n g b q c N u) (route u.1 K p w m b q c hg i F)

theorem applied (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (hu : RowMove.Matrix.good coeff F (2^p) hr hb h δ)
    (dual : Bool) (u : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (he : g = 2^p) (hg : 1 ≤ g) (i : Fin n) (y : Bits m) (z : Bits (n*span c))
    (a : Header c) (ha : read (Hot.rows n (span c)) z i = code a)
    (hw : lift a = Loss.wave c dual u t) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual u
    let E := signal A₀ A₁ b q N he y z op.momentum
    let V := pulse K p w m b q c hg i u F
    Two V (E v) (E (groupedPulse k l op b t v))
      (((2^p:ℕ):ℝ) * rowBound k l hr op q (frac (2*c) (ticks c)) t δ v) := by
  intro op E V
  let o := groupedPulse k l op b t v
  let R := rotate K p w m n g b q c N u
  unfold V pulse
  cases hy : u.1
  · let X := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual u
    refine Coherent.sandwich R (route false K p w m b q c hg i F) (E v) (E o)
      (places A₀ A₁ false b q N he y z) (scan (X v)) (scan (X o)) _
      (mapLeft A₀ A₁ b q N he y z dual u v) (mapLeft A₀ A₁ b q N he y z dual u o) ?_
    refine (feed A₀ A₁ false b q F he hg i y z a ha (X v) (X o)).trans_le ?_
    rw [hw]
    exact arbitraryLeft A₀ A₁ hr hb F h hu dual u hy ht hδ v
  let X := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual u
  refine Coherent.sandwich R (route true K p w m b q c hg i F) (E v) (E o)
    (places A₁ A₀ true b q N he y z) (scan (X v)) (scan (X o)) _
    (mapRight A₀ A₁ b q N he y z dual u v) (mapRight A₀ A₁ b q N he y z dual u o) ?_
  refine (feed A₁ A₀ true b q F he hg i y z a ha (X v) (X o)).trans_le ?_
  rw [hw]
  exact arbitraryRight A₀ A₁ hr hb F h hu dual u hy ht hδ v

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Bounds
section

/-! All three error terms along Appendix H.3 trajectories, including the loss in returning to the original basis. -/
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
theorem bounds [NeZero g] [NeZero r]
    (hg : g = Moments.groupCount K (bits L₀ c₀ D₀)) (hr : r = Moments.groupSize K (bits L₀ c₀ D₀))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (seq : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hL : 240 ≤ L₀) (ha : (power c₀:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L₀)
    (hD : (D₀:ℝ) ≤ exp (a*L₀)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*HaarFinalParam.cut L₀ c₀) (exp (-(C*HaarFinalParam.cut L₀ c₀*L₀))))
    (hh : h+1 ≤ cap L₀ c₀) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h+1, |time i| ≤ duration L₀ c₀)
    (u : Bool) (hA : 0 < A) (hβ : exp (target a A+4*(a+1)) ≤ L₀)
    (hu : threshold a A c₀ ≤ L₀) :
    let op := chosen r (chosen_count hg) dual
    let P := op (seq h)
    let x₀ := state dual dist x (op ∘ seq) time h
    let x₁ := state dual dist x (op ∘ seq) time (h+1)
    let q := repeats L₀ (degree c₀)
    let d := clockDepth a (target a A) L₀ c₀
    let δ := exp (-(target a A+1)*L₀)
    Profile (fun i z =>
      loss (2*d) u P.momentum (x₀ i z) +
      totalBound k l (capacity_room r hL c₀) P q (Deploy.fractionAt d) (time h) δ (x₀ i z) +
      loss (2*d) u P.momentum (x₁ i z)) (exp (-(A*L₀))) := by
  intro op P x₀ x₁ q d δ
  let ε := exp (-(target a A*L₀))
  have hx₀ := unit dual dist x (op ∘ seq) time h hx
  have hs := (chosen_regime hL ha hD hg hr).2.1
  obtain ⟨hp,_,_,_,hq,_,_,hw,hm⟩ := limits hg hr hL ha hD hA hu
  have h₀ := Nat.le_of_succ_le hh
  have ht₀ (i : ℕ) (hi : i < h) := ht i (by omega)
  have hh₀ (i : ℕ) (_ : i < h) : ‖((op ∘ seq) i).phase‖ ≤ 1 :=
    (chosen_allowed r (chosen_count hg) dual (seq i)).phase
  have hh₁ (i : ℕ) (_ : i < h+1) : ‖((op ∘ seq) i).phase‖ ≤ 1 :=
    (chosen_allowed r (chosen_count hg) dual (seq i)).phase
  have h₁ := coord dual dist x (op ∘ seq) time hL ha hp hs h₀ hk hk' hh₀ ht₀ hx u P.momentum
  have h₂ := coord dual dist x (op ∘ seq) time hL ha hp hs hh hk hk' hh₁ ht hx u P.momentum
  obtain ⟨hf,ho⟩ := tails hg hr dual dist x seq time hL ha hl hD hC hd h₀ hk hk' hx ht₀ (seq h) hβ
  have hδ : δ ≤ ε := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) L₀])
  have hm' := total (NeZero.pos r) hq hw hm (capacity_room r hL c₀) P
    ((ht h (by omega)).trans (duration_range hL c₀).2) x₀ hx₀ hf ho (Real.exp_pos _).le hδ
  have hg₀ : (g:ℝ) ≤ exp ((a+1)*L₀) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (NeZero.pos r))).trans hs
  have hL₀ : (240:ℝ) ≤ L₀ := by exact_mod_cast hL
  exact ((h₁.combine hm').combine h₂).mono (absorb hL₀ hg₀ NeZero.one_le le_rfl)

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Seed
section

/-! The original two-word register is left in place for every grid change. Injectivity includes unused symbols and the retained clock. -/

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

def seed (y : Bits m) (z : Bits (n*span c)) (x : Dispatch.Pair k l p w) :
    Bits (start K p w m+n*span c) :=
  join (join (Masked.ready (paired A₀ A₁ x)) y) z

theorem seed_inj (y : Bits m) (z : Bits (n*span c)) :
    Function.Injective (seed A₀ A₁ y z) := by
  intro u v h
  have he : Masked.ready (paired A₀ A₁ u) = Masked.ready (paired A₀ A₁ v) :=
    (Dispatch.read_join (Dispatch.read_join h).1).1
  have ht := (Masked.organized (paired A₀ A₁ u)).symm.trans (by
    rw [he,Masked.organized])
  have hh := Dispatch.read_join ht
  exact PulseSlot.Variable.paired_inj A₀ A₁
    (Prod.ext (Masked.strip_inj hh.1) (Masked.strip_inj hh.2))

theorem pre (b q N : ℕ) (y : Bits m) (z : Bits (n*span c))
    (B : Fin g → Planes (2^w) (2*c)) (x : Dispatch.Pair k l p w) :
    register K p w b q N y z B (Masked.loaded K p w (ket (code (paired A₀ A₁ x)))) =
      attachAll (start K p w m) n g (2^w) c (space K g p w b q c N) B
        (ket (seed A₀ A₁ y z x)) := by
  have h (v : Bits (Masked.total K p w)) :
      register K p w b q N y z B (ket v) =
        attachAll (start K p w m) n g (2^w) c (space K g p w b q c N) B
          (ket (join (join v y) z)) := by
    unfold register
    rw [ShuffleLift.slot_ket,ShuffleLift.slot_ket]
    rfl
  exact (congrArg (register K p w b q N y z B) (Masked.loaded_ket _)).trans (h _)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Comparison
section

/-! Transfer of the trajectory bound to both directions of a concrete physical list. -/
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

def Compared (V : Circuit m) (x y : I → Fin n → Space m) (η : ℝ) : Prop :=
  Profile (fun i z => ‖run V (x i z) - y i z‖) η ∧
  Profile (fun i z => ‖run (dagger V) (y i z) - x i z‖) η

theorem transfer {f : I → Fin n → ℝ} (hf : Profile f α) (V : Circuit m)
    (x y : I → Fin n → Space m)
    (h : ∀ i z, ‖run V (x i z) - y i z‖ ≤ f i z ∧
      ‖run (dagger V) (y i z) - x i z‖ ≤ f i z) :
    Compared V x y α :=
  ⟨hf.reduce (fun i z => ⟨norm_nonneg _,(h i z).1⟩),
    hf.reduce (fun i z => ⟨norm_nonneg _,(h i z).2⟩)⟩

theorem state_step (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (seq : ℕ → Pulse g r) (time : ℕ → ℝ) (h : ℕ) (i : I) (z : Fin dist.n) :
    state dual dist x seq time (h+1) i z =
      ((seq h).groupH k l).U (time h) (state dual dist x seq time h i z) := rfl

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Motion
section

/-! A simultaneous, exact loss identity for the physical Fourier coordinate change and a norm bound for the sampled masked register. -/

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

def shift (K p w m n g b q c N : ℕ) (u v : Bool) :=
  Dispatch.Coordinate.lift (space K g p w b q c N)
    (Dispatch.Coordinate.installed (start K p w m) n g (2^w) c u v)

theorem signal_eq (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (n*span c))
    (d : Bool) (v : W k l (2^p) (2^w)) :
    signal A₀ A₁ b q N he y z d v =
      weighted (cell (start K p w m) n g (space K g p w b q c N) he (seed A₀ A₁ y z))
        (dataLeft (2*c) d v) := by
  rw [signal,weighted,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro η _
  unfold openState registerPair
  rw [map_sum]
  simp only [map_smul]
  erw [register_sum]
  apply Finset.sum_congr rfl
  intro j _
  let h := average (basisMap k l (2^p) (2^w) d v) η
  exact congrArg (fun x => h.val j • x)
    (pre A₀ A₁ b q N y z (Loss.observed (Fin.cast he) η) j)

theorem motion (b q N : ℕ) (he : g = 2^p) (hc : 0 < c) (y : Bits m) (z : Bits (n*span c))
    (u v : Bool) (x : W k l (2^p) (2^w)) :
    let E := signal A₀ A₁ b q N he y z
    changeLoss (shift K p w m n g b q c N u v) (E u x) (E v x) =
      Dispatch.Coordinate.loss (2*c) u v x := by
  intro E
  unfold E
  rw [signal_eq,signal_eq]
  exact moved (start K p w m) n (space K g p w b q c N) he hc (seed A₀ A₁ y z)
    (seed_inj A₀ A₁ y z) u v x

theorem distance_le (b q N : ℕ) (he : g = 2^p) (y : Bits m) (z : Bits (n*span c))
    (u : Bool) (x y' : W k l (2^p) (2^w)) :
    let E := signal A₀ A₁ b q N he y z u
    distState (E x) (E y') ≤ ‖x-y'‖ := by
  intro E
  unfold E
  rw [signal_eq,signal_eq]
  exact contracted (start K p w m) n (space K g p w b q c N) he (seed A₀ A₁ y z)
    (seed_inj A₀ A₁ y z) u x y'

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Left
section

/-! Physical first-word pulse on the actual trajectory with its retained design and arbitrary external reference. -/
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

set_option maxHeartbeats 1250000 in
theorem comparisonLeft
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
    (hK : 0 < K) (hk₀ : k ≤ K) (hl₀ : l ≤ K) (hy : (seq h).1 = false)
    {T : Circuit N}
    (hs : Valid (capacity_two (r:=2^w) hL c₀) (clockDepth a (target a A) L₀ c₀) T
      (exp (-(target a A+1+1+scale a c₀+2)*L₀))) :
    let op := chosen (2^w) (chosen_count hg) dual
    let P := op (seq h)
    let d := clockDepth a (target a A) L₀ c₀
    let q := repeats L₀ (degree c₀)
    let b := capacity (2^w) L₀ c₀
    let E := PulseSlot.header dual (seq h) (clockWord (ticks d) (time h))
    let V := circuit k l K p w b q d T (seq h).2.1 u P.momentum
    let f := fun j i z => sampleLeft K b q d (N+N) E u
      (state dual dist x (op ∘ seq) time j i z)
    Compared V (f h) (f (h+1)) (exp (-(A*L₀))) := by
  intro op P d q b E V f
  obtain ⟨hp,hc,hL₀,hb,hq,he,hq',_,_⟩ := limits hg hr hL ha hD hA hu
  have htime := (ht h (by omega)).trans (duration_range hL c₀).2
  have hh₀ := bounds hg hr dual dist x seq time hL ha hl hD hC hd hh hk hk' hx ht u hA hβ hu
  refine transfer hh₀ V (f h) (f (h+1)) ?_
  intro i z
  have h₀ := entireLeft hk₀ hl₀ hK (capacity_room (2^w) hL c₀) hb hq
    (by linarith : 0 < target a A+1) hc hL₀ hu he hq' hs dual (seq h) hy htime u
    (state dual dist x (op ∘ seq) time h i z)
  dsimp only at h₀
  unfold f V E P op d q b
  simp only [state_step,Function.comp_apply]
  unfold clockDepth
  unfold scale at h₀
  with_reducible exact h₀

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Step
section

/-! One true pulse on the original masked register, including both coordinate changes and comparison to the unrestricted Hamiltonian. -/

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

def step (K p w m b q c : ℕ) (hg : 1 ≤ g) (i : Fin n) (u : PulseChoice)
    (F : Circuit (N+1)) :=
  Interlock.close (shift K p w m n g b q c N false u.2.2.1) (pulse K p w m b q c hg i u F)

def cost (hr : 2*(2^w) ≤ b) (q c : ℕ) (dual : Bool) (u : PulseChoice) (t δ : ℝ)
    (v : W k l (2^p) (2^w)) :=
  let op := chosen (2^w) ⟨p,rfl⟩ dual u
  let loss := Dispatch.Coordinate.loss (k:=k) (l:=l) (g:=2^p) (r:=2^w) (2*c) false op.momentum
  loss v + (((2^p:ℕ):ℝ)*rowBound k l hr op q (frac (2*c) (ticks c)) t δ v +
    2*‖overflow k l op b v‖) + loss ((op.groupH k l).U t v)

theorem exact_step (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hc : 0 < c)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (hu : RowMove.Matrix.good coeff F (2^p) hr hb h δ)
    (dual : Bool) (u : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (he : g = 2^p) (hg : 1 ≤ g) (i : Fin n) (y : Bits m) (z : Bits (n*span c))
    (a : Header c) (ha : read (Hot.rows n (span c)) z i = code a)
    (hw : lift a = Loss.wave c dual u t) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual u
    let E := signal A₀ A₁ b q N he y z false
    let V := step K p w m b q c hg i u F
    Two V (E v) (E ((op.groupH k l).U t v)) (cost hr q c dual u t δ v) := by
  intro op E V
  let w' := (op.groupH k l).U t v
  let d := op.momentum
  let P := signal A₀ A₁ b q N he y z d
  let U := pulse K p w m b q c hg i u F
  have hp := applied A₀ A₁ hr hb F h hu dual u ht hδ he hg i y z a ha hw v
  have ht' := (distance_le A₀ A₁ b q N he y z d (groupedPulse k l op b t v) w').trans
    (groupedPulse_error op b t v)
  have he' := Coherent.correct U (P v) (P (groupedPulse k l op b t v)) (P w') _ _ hp ht'
  exact Coherent.prism (shift K p w m n g b q c N false d) U (E v) (E w') (P v) (P w')
    _ _ _ (motion A₀ A₁ b q N he hc y z false d v)
    (motion A₀ A₁ b q N he hc y z false d w') he'

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Right
section

/-! Physical second-word pulse on the actual trajectory with retained design and arbitrary external reference. -/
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

set_option maxHeartbeats 1250000 in
theorem comparisonRight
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
    (hK : 0 < K) (hk₀ : k ≤ K) (hl₀ : l ≤ K) (hy : (seq h).1 = true)
    {T : Circuit N}
    (hs : Valid (capacity_two (r:=2^w) hL c₀) (clockDepth a (target a A) L₀ c₀) T
      (exp (-(target a A+1+1+scale a c₀+2)*L₀))) :
    let op := chosen (2^w) (chosen_count hg) dual
    let P := op (seq h)
    let d := clockDepth a (target a A) L₀ c₀
    let q := repeats L₀ (degree c₀)
    let b := capacity (2^w) L₀ c₀
    let E := PulseSlot.header dual (seq h) (clockWord (ticks d) (time h))
    let V := circuit l k K p w b q d T (seq h).2.1 u P.momentum
    let f := fun j i z => sampleRight K b q d (N+N) E u
      (state dual dist x (op ∘ seq) time j i z)
    Compared V (f h) (f (h+1)) (exp (-(A*L₀))) := by
  intro op P d q b E V f
  obtain ⟨hp,hc,hL₀,hb,hq,he,hq',_,_⟩ := limits hg hr hL ha hD hA hu
  have htime := (ht h (by omega)).trans (duration_range hL c₀).2
  have hh₀ := bounds hg hr dual dist x seq time hL ha hl hD hC hd hh hk hk' hx ht u hA hβ hu
  refine transfer hh₀ V (f h) (f (h+1)) ?_
  intro i z
  have h₀ := entireRight hk₀ hl₀ hK (capacity_room (2^w) hL c₀) hb hq
    (by linarith : 0 < target a A+1) hc hL₀ hu he hq' hs dual (seq h) hy htime u
    (state dual dist x (op ∘ seq) time h i z)
  dsimp only at h₀
  unfold f V E P op d q b
  simp only [state_step,Function.comp_apply]
  unfold clockDepth
  unfold scale at h₀
  with_reducible exact h₀

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Printer Head
section

/-! Binary request decoding, width calculations and the real retained-address preparation machine. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
open PulseSlot.Variable.Physical
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open Fan (bytes)
open Port (span)
open Interlock (Computed)
open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open PulseRoutePlace (relabel)
open scoped Classical
variable {K G P W M L B Q T N S : ℕ → ℕ}
variable {I : ∀ z, Fin (L z)}
variable {F : ∀ z, Circuit (N z+1)}
variable {U : ℕ → HaarDynamics.PulseChoice}

theorem idle (hs : Fast S) : Uniform parameters S (fun _ => []) := by
  have hk := Retained.Printer.read_key (Function.Embedding.refl ℕ) (n:=S) (fun _ => [])
  have he := (fast_unsigned.comp hs).apply (u:=fun t : ℕ × ℕ => t.1) hk
  apply (uniform_iff _ _).mpr
  refine ⟨_,he,?_⟩
  intro t
  refine ⟨[],List.Forall₂.nil,?_⟩
  rw [List.flatten_nil,List.append_nil]
  rfl

theorem planes_fast (hr : Fast (fun z => 2^W z)) (hc : Fast T) :
    Fast (fun z => bytes (2^W z) (2*T z)) := by
  simp only [Fan.bytes_eq,sq]
  exact fmul (fast_const 4) (fmul (fmul hr hr) (fmul (fast_const 2) hc))

theorem initial_fast (hk : Fast K) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => Masked.total (K z) (P z) (W z)) :=
  fadd (fmul (fadd hk hk) (fadd (fadd hp hw) (fast_const 2))) (fmul (fadd hk hk) (fast_const 1))

theorem fan_fast (hm : Fast M) (hn : Fast L) (hg : Fast G)
    (hr : Fast (fun z => 2^W z)) (hc : Fast T) :
    Fast (fun z => Active.offset (M z) (L z) (G z) (2^W z) (T z)) := by
  have ht := Port.span_fast hc
  have hd := planes_fast hr hc
  exact fadd (fadd (fadd (fadd hm (fmul hn ht)) (fmul hg hd)) (fmul hg (fadd ht hd)))
    (fast_const 1)

theorem printed_fan (hm : Fast M) (hn : Fast L) (hg : Fast G)
    (hr : Fast (fun z => 2^W z)) (hc : Fast T)
    (hg₁ : ∀ z, 1 ≤ G z) (hi : Fast (fun z => (I z).val)) :
    Uniform parameters _ (fun z => Coherent.fan (M z) (2^W z) (T z) (hg₁ z) (I z)) := by
  have ht := Port.span_fast hc
  have hd := planes_fast hr hc
  have hf := Fan.launch_uniform hg₁ (fun z => show 1 ≤ span (T z) by unfold span; omega) I
    hm hn hg ht hd hi (idle (fadd hm (fmul hn ht)))
  exact launch_uniform (fadd (fadd hm (fmul hn ht)) (fmul hg hd)) hg hc hd hg₁ hf

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Issued Left
section

/-! The binary-generated pulse on the first word achieves the scheduled exponential tolerance, including both tails and both coordinate changes. -/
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
theorem binaryLeft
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
    (hK : 0 < K) (hk₀ : k ≤ K) (hl₀ : l ≤ K) (hy : (seq h).1 = false) :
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
    Issued k l K p w q d hb (seq h).2.1 u P.momentum ∧
      Compared V (f h) (f (h+1)) (exp (-(A*L₀))) := by
  intro op P d q b hb E V f
  obtain ⟨hp,hc,hL₀,_,hq,he,_,_,_⟩ := limits hg hr hL ha hD hA hu
  have hp' : 0 < target a A+1 := by linarith
  have hs := certified hb hp' hc hL₀
  have h₁ := issue k l K p (capacity_room (2^w) hL c₀) hb hq hp' hc hL₀ he (seq h).2.1 u P.momentum
  have h₂ := comparisonLeft hg hr dual dist x seq time hL ha hl hD hC hd hh hk hk'
    hx ht u hA hβ hu hK hk₀ hl₀ hy hs
  dsimp only at h₂
  unfold V f E b q d P op extra
  unfold scale at h₁ h₂
  unfold clockDepth at h₂ ⊢
  rw [direct] at h₂
  with_reducible exact ⟨h₁,h₂⟩

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Printer Cell
section

/-! Both count fields and the full row width are computed from the binary family, without enumerating groups or times. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
open PulseSlot.Variable.Physical
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open Fan (bytes)
open Port (span)
open Interlock (Computed)
open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open PulseRoutePlace (relabel)
open scoped Classical
variable {K G P W M L B Q T N S : ℕ → ℕ}
variable {I : ∀ z, Fin (L z)}
variable {F : ∀ z, Circuit (N z+1)}
variable {U : ℕ → HaarDynamics.PulseChoice}

variable (hk : Fast K) (hg : Fast G) (hp : Fast P) (hw : Fast W) (hr : Fast (fun z => 2^W z))
variable (hm : Fast M) (hn : Fast L) (hb : Fast B) (hq : Fast Q) (hc : Fast T) (hj : Fast N)
variable (hg₁ : ∀ z, 1 ≤ G z) (hq₁ : ∀ z, 1 ≤ Q z)
variable (hi : Fast (fun z => (I z).val)) (hf : Uniform parameters _ F)

include hk hg in
theorem count_fast :
    Fast (fun z => Nat.clog 2 (2^widthN (K z+G z))) := by
  simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
  exact fast_clog.comp (fadd (fadd hk hg) (fast_const 1))

include hw in
theorem alphabet_fast :
    Fast (fun z => Nat.clog 2 (2^(W z+1))) := by
  simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
  exact fadd hw (fast_const 1)

include hk hg hp hw hr hm hn hc in
theorem top_fast :
    Fast (fun z => top (K z) (P z) (W z) (M z) (L z) (G z) (T z)) :=
  fadd (fan_fast (fadd (initial_fast hk hp hw) hm) hn hg hr hc) (fmul hg (Cell.head_fast hr hc))

include hk hg hw hr hb hq hc hj hq₁ hf in
theorem span_fast :
    Fast (fun z => spanAt (K z) (G z) (K z) (W z) (B z) (Q z) (T z) (N z)) :=
  Cell.width_fast (D:=fun z => 2^widthN (K z+G z)) (U:=fun z => 2^(W z+1))
    coeff_fast hk (count_fast hk hg) (alphabet_fast hw) hr hb hc hj hq hq₁ hf

include hk hg hp hw hr hm hn hb hq hc hj hg₁ hq₁ hi hf in
theorem stage_uniform :
    Uniform parameters _
      (fun z => Coherent.stage (K z) (K z) (P z+1) (W z) (B z) (Q z) (T z)
        (Coherent.fan (start (K z) (P z) (W z) (M z)) (2^W z) (T z) (hg₁ z) (I z)) (F z)) := by
  have hm' := fadd (initial_fast hk hp hw) hm
  have ht := top_fast hk hg hp hw hr hm hn hc
  have hw' := span_fast hk hg hw hr hb hq hc hj hq₁ hf
  have hp' := printed_fan hm' hn hg hr hc hg₁ hi
  have hu := Cell.generated (D:=fun z => 2^widthN (K z+G z)) (U:=fun z => 2^(W z+1))
    coeff_fast (fan_fast hm' hn hg hr hc) hg hg₁ hk
    (count_fast hk hg) (alphabet_fast hw) hr hb hc hj hq hq₁ hp' hf
  exact (Window.compiler hk hg (fadd hp (fast_const 1)) hw hb ht hw'
    (fun z => GroupRows.enough (K z) (G z) (K z) (W z) (B z) (Q z) (T z) (N z)) hu.2.1).2.1

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Schedule Issued Right
section

/-! The binary-generated pulse on the second word achieves the scheduled exponential tolerance, including both tails and both coordinate changes. -/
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
theorem binaryRight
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
    (hK : 0 < K) (hk₀ : k ≤ K) (hl₀ : l ≤ K) (hy : (seq h).1 = true) :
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
    Issued l k K p w q d hb (seq h).2.1 u P.momentum ∧
      Compared V (f h) (f (h+1)) (exp (-(A*L₀))) := by
  intro op P d q b hb E V f
  obtain ⟨hp,hc,hL₀,_,hq,he,_,_,_⟩ := limits hg hr hL ha hD hA hu
  have hp' : 0 < target a A+1 := by linarith
  have hs := certified hb hp' hc hL₀
  have h₁ := issue l k K p (capacity_room (2^w) hL c₀) hb hq hp' hc hL₀ he (seq h).2.1 u P.momentum
  have h₂ := comparisonRight hg hr dual dist x seq time hL ha hl hD hC hd hh hk hk'
    hx ht u hA hβ hu hK hk₀ hl₀ hy hs
  dsimp only at h₂
  unfold V f E b q d P op extra
  unfold scale at h₁ h₂
  unfold clockDepth at h₂ ⊢
  rw [direct] at h₂
  with_reducible exact ⟨h₁,h₂⟩

end Schedule

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Printer Route
section

/-! The uniform compiler writes real high-bit queries then reversibly brings the addressed physical word into the packed-row router. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
open PulseSlot.Variable.Physical
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open Fan (bytes)
open Port (span)
open Interlock (Computed)
open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open PulseRoutePlace (relabel)
open scoped Classical
variable {K G P W M L B Q T N S : ℕ → ℕ}
variable {I : ∀ z, Fin (L z)}
variable {F : ∀ z, Circuit (N z+1)}
variable {U : ℕ → HaarDynamics.PulseChoice}

variable (hk : Fast K) (hg : Fast G) (hp : Fast P) (hw : Fast W) (hr : Fast (fun z => 2^W z))
variable (hm : Fast M) (hn : Fast L) (hb : Fast B) (hq : Fast Q) (hc : Fast T) (hj : Fast N)
variable (hg₁ : ∀ z, 1 ≤ G z) (hq₁ : ∀ z, 1 ≤ Q z)
variable (hi : Fast (fun z => (I z).val)) (hf : Uniform parameters _ F)

theorem unchanged (hs : Fast S) : Computed S (fun z => Equiv.refl (Fin (S z))) :=
  ⟨hs,fun _ i => i,(fast_id (α:=ℕ × ℕ)).snd,fun _ _ => rfl⟩

theorem offset_fast {D : ℕ → Bool} (hd : Fast D) (hs : Fast S) :
    Fast (fun z => offset (D z) (S z)) := by
  have e : Fast (fun z => decide (D z = true)) := by simpa using hd
  exact A2TM.choose (p:=fun z => D z = true) e hs (fast_const 0)

include hk hg hp hw hr hb hq hc hj hq₁ hf in
theorem space_fast :
    Fast (fun z => space (K z) (G z) (P z) (W z) (B z) (Q z) (T z) (N z)) := by
  have hb' : Fast (fun z => (B z)^2) := by simpa only [sq] using fmul hb hb
  exact fadd (GroupFlat.room_fast hk hg (fadd hp (fast_const 1)) hw hb')
    (fmul hg (span_fast hk hg hw hr hb hq hc hj hq₁ hf))

include hk hg hp hw hr hm hn hb hq hc hj hg₁ hq₁ hi hf in
theorem route_uniform {D : ℕ → Bool} (hd : Fast D) :
    Uniform parameters _
      (fun z => route (D z) (K z) (P z) (W z) (M z) (B z) (Q z) (T z) (hg₁ z) (I z) (F z)) := by
  have ht := top_fast hk hg hp hw hr hm hn hc
  have hv := fmul hg (span_fast hk hg hw hr hb hq hc hj hq₁ hf)
  have hb' : Fast (fun z => (B z)^2) := by simpa only [sq] using fmul hb hb
  have hs := stage_uniform hk hg hp hw hr hm hn hb hq hc hj hg₁ hq₁ hi hf
  have hu := (shell_uniform ht hk hg hp hw hb' hv hg₁ hs).2.1
  have hw' := space_fast hk hg hp hw hr hb hq hc hj hq₁ hf
  have hR : Fast (fun z => Unpack.raw (K z) (P z+1) (W z)) :=
    fmul hk (fadd (fadd (fadd hp (fast_const 1)) hw) (fast_const 1))
  have he := (unchanged ht).grow (offset_fast hd hR) hR hw' (fun z =>
    Unpack.lower_bound (K z) (G z) (P z+1) (W z) ((B z)^2)
      (G z*spanAt (K z) (G z) (K z) (W z) (B z) (Q z) (T z) (N z)))
  exact he.generated hu

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Rate Cell
section

/-! Local arithmetic, both loader passes, the length comparator and the retained register bank have only quadratic dependence on the tensor dimension. -/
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

def signals {X : Type} [CommSemiring X] (R : X) := R+6 + 4*R
def localCost {X : Type} [CommSemiring X] (R : X) :=
  100000*shiftAllowance R + 2*(5000*R) + 2*loadAllowance R + 2*signals R

theorem face_le (hb : 0 < b) (hr : r ≤ b) (hc : ticks d ≤ R₀) :
    face d + bytes r (2*d) ≤ b^2 * signals R₀ := by
  have h₁ : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
  have h₂ : 2*d ≤ R₀ := le_trans (by unfold ticks; omega : 2*d ≤ ticks d) hc
  have h₃ : face d ≤ R₀+6 := by unfold face Port.span; omega
  rw [Fan.bytes_eq]
  refine (Nat.add_le_add (h₃.trans (Nat.le_mul_of_pos_left _ h₁))
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.pow_le_pow_left hr _) h₂))).trans_eq ?_
  unfold signals
  ring

theorem cell (k g K : ℕ) (hb : 0 < b) (hr : 2^w ≤ b)
    (hK : Nat.clog 2 (K+b^2+1) ≤ R₀) (hkw : widthN (k+g) ≤ R₀)
    (hw : w+1 ≤ R₀) (hc : ticks d ≤ R₀) :
    rowBill k g K w b d ≤ b^2 * localCost R₀ := by
  have h₁ : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
  have hR : 1 ≤ R₀ := by omega
  have hB : Nat.clog 2 (b^2+1) ≤ R₀ := (Nat.clog_mono_right _ (by omega)).trans hK
  have hτ : 2*d ≤ R₀ := le_trans (by unfold ticks; omega : 2*d ≤ ticks d) hc
  have hl := PulseGrid.row_bound hb hr (by positivity : 0 < 2^widthN (k+g))
    (by positivity : 0 < 2^(w+1)) hK
    (by rw [Nat.clog_pow _ _ (by decide)]; exact hkw)
    (by rw [Nat.clog_pow _ _ (by decide)]; exact hw) hτ hc hR
  have hs := (PulseGrid.flag_charge hK hR).trans (Nat.le_mul_of_pos_left _ h₁)
  have ha := (stage_mono (2^w) b (time_capacity d) (le_refl (ticks d))).trans
    (PulseGrid.stage_load hb hr hB hc hR)
  have hp := face_le hb hr hc
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hl (Nat.mul_le_mul_left 2 hs))
    (Nat.mul_le_mul_left 2 ha)) (Nat.mul_le_mul_left 2 hp)).trans_eq ?_
  unfold localCost
  ring

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Printer Initial
section

/-! Uniform placement of the original-alphabet change and its surrounding Fourier coordinate transforms. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
open PulseSlot.Variable.Physical
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open Fan (bytes)
open Port (span)
open Interlock (Computed)
open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open PulseRoutePlace (relabel)
open scoped Classical
variable {K G P W M L B Q T N S : ℕ → ℕ}
variable {I : ∀ z, Fin (L z)}
variable {F : ∀ z, Circuit (N z+1)}
variable {U : ℕ → HaarDynamics.PulseChoice}

open SmallEraseTM (uniform_flat)
open DigitalPulse.Edge.Guard (Trace)
open HaarDynamics (PulseChoice)

variable (hk : Fast K) (hg : Fast G) (hp : Fast P) (hw : Fast W) (hr : Fast (fun z => 2^W z))
variable (hm : Fast M) (hn : Fast L) (hb : Fast B) (hq : Fast Q) (hc : Fast T) (hj : Fast N)
variable (hg₁ : ∀ z, 1 ≤ G z) (hq₁ : ∀ z, 1 ≤ Q z)
variable (hi : Fast (fun z => (I z).val)) (hf : Uniform parameters _ F)

theorem more_uniform (hs : Fast S) (hm : Fast M) {V : ∀ z, Circuit (S z)}
    (hv : Uniform parameters _ V) : Uniform parameters _ (fun z => more (M z) (V z)) :=
  uniform_flat hv M (fadd hs hm)

include hk hg hp hw hr hm hn hb hq hc hj hq₁ hf in
theorem total_fast :
    Fast (fun z => total (K z) (P z) (W z) (M z) (L z) (G z) (B z) (Q z) (T z) (N z)) :=
  fadd (top_fast hk hg hp hw hr hm hn hc) (space_fast hk hg hp hw hr hb hq hc hj hq₁ hf)

include hk hg hp hw hr hm hn hb hq hc hj hq₁ hf in
theorem initial_uniform {V : ∀ z, Circuit (Masked.total (K z) (P z) (W z))}
    (hv : Uniform parameters _ V) : Uniform parameters _
      (fun z => initial (K z) (P z) (W z) (M z) (L z) (G z) (B z) (Q z) (T z) (N z) (V z)) := by
  have h₀ := initial_fast hk hp hw
  have h₁ := fadd h₀ hm
  have ht := Port.span_fast hc
  have hd := planes_fast hr hc
  have h₂ := fadd h₁ (fmul hn ht)
  have h₃ := fadd h₂ (fmul hg hd)
  have h₄ := fadd h₃ (fmul hg (fadd ht hd))
  have h₅ := fadd h₄ (fast_const 1)
  have h₆ := fadd h₅ (fmul hg (Cell.head_fast hr hc))
  have hs := space_fast hk hg hp hw hr hb hq hc hj hq₁ hf
  have ha := more_uniform h₀ hm hv
  have he := more_uniform h₁ (fmul hn ht) ha
  have hz := more_uniform h₂ (fmul hg hd) he
  have hf' := more_uniform h₃ (fmul hg (fadd ht hd)) hz
  have hd' := more_uniform h₄ (fast_const 1) hf'
  exact more_uniform h₆ hs (more_uniform h₅ (fmul hg (Cell.head_fast hr hc)) hd')

include hk hg hp hw hr hm hn hb hq hc hj hg₁ hq₁ hf in
theorem shift_uniform (hc₁ : ∀ z, 0 < T z) {D E : ℕ → Bool} (hd : Fast D) (he : Fast E) :
    Uniform parameters _
      (fun z => shift (K z) (P z) (W z) (M z) (L z) (G z) (B z) (Q z) (T z) (N z) (D z) (E z)) := by
  have ht := total_fast hk hg hp hw hr hm hn hb hq hc hj hq₁ hf
  have hu := Dispatch.Coordinate.installed_uniform (fadd (initial_fast hk hp hw) hm)
    hn hg hr hc hd he hg₁ (fun _ => by positivity) hc₁
  exact uniform_flat hu.2.1 (fun z =>
    space (K z) (G z) (P z) (W z) (B z) (Q z) (T z) (N z)) ht

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Rate Lookup
section

/-! Stable sort and predecessor-lookup gates in the forward and reverse compaction. Empty and singleton input lengths are included. -/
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

def sorter {X : Type} [CommSemiring X] (R : X) :=
  2 + 2*(1+11*(10*R))*R^2

def lookup {X : Type} [CommSemiring X] (R : X) :=
  2 + (sorter R + ((2+4*(4*R)) + sorter R) + (1+7*(2*R)+((1+7*(2*R))+6))) + 4*R

theorem steps (m w : ℕ) :
    sortSteps m w ≤ m * (2*(1+11*w)*(Nat.clog 2 m)^2) := by
  by_cases hm : 1 < m
  · exact SmallUniform.sort_limit hm w
  have h : SmallValid.bits m = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (Nat.clog_mono_right 2 (by omega : m ≤ 1)).trans_eq (by decide : Nat.clog 2 1 = 0)
  simp [sortSteps,h]

theorem stable (hn : 0 < n) (hm : m ≤ n) (hw : widthN m ≤ R₀)
    (hab : k+b+widthN m+1 ≤ 10*R₀) : stableCost m k b ≤ n * sorter R₀ := by
  have h₁ : SmallUniform.packedSize k b m + 1 ≤ 10*R₀ := by
    unfold packedSize SmallValid.bits
    unfold widthN at hab
    omega
  have h₂ : Nat.clog 2 m ≤ R₀ := (Nat.clog_mono_right _ (Nat.le_succ _)).trans hw
  rw [sorter,Nat.mul_add,stableCost]
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ hn) ((steps _ _).trans ?_)
  gcongr

theorem query (hn : 0 < n) (hm : k+m ≤ n) (hw : widthN (k+m) ≤ R₀)
    (ha : p ≤ 2*R₀) (hb : b ≤ R₀) (hR : 1 ≤ R₀) :
    GroupQuery.total k m p b ≤ n * lookup R₀ := by
  have h₁ := stable (k:=p+1) (b:=b) hn hm hw (by omega)
  have h₂ := stable (k:=SmallValid.bits (k+m+1)) (b:=reportWidth p b) hn hm hw (by
    unfold reportWidth SmallValid.bits
    unfold widthN at hw ⊢
    omega)
  have h₃ : scanCost (k+m) (reportWidth p b) ≤ n*(2+4*(4*R₀)) := by
    have h : reportWidth p b ≤ 4*R₀ := by unfold reportWidth; omega
    rw [scanCost,Nat.mul_add n,mul_comm n (4*(4*R₀))]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hn)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) hm)
  have h₄ : exactCost p*(k+m) ≤ n*exactCost (2*R₀) := by
    rw [mul_comm n]
    exact Nat.mul_le_mul (by unfold exactCost; omega) hm
  have h₅ : 4*b*m ≤ n*(4*R₀) := by rw [mul_comm n]; gcongr; omega
  unfold GroupQuery.total GroupQuery.fee answerCost historyCost recentCost archiveCost
  refine (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ hn)
    (Nat.add_le_add (Nat.add_le_add h₁ (Nat.add_le_add h₃ h₂)) h₄)) h₅).trans_eq ?_
  unfold lookup exactCost
  ring

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Printer Step
section

/-! One binary uniform family for the forward and inverse occupied pulse, including direction, quadrature, phase choice and header position. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
open PulseSlot.Variable.Physical
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open Fan (bytes)
open Port (span)
open Interlock (Computed)
open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open PulseRoutePlace (relabel)
open scoped Classical
variable {K G P W M L B Q T N S : ℕ → ℕ}
variable {I : ∀ z, Fin (L z)}
variable {F : ∀ z, Circuit (N z+1)}
variable {U : ℕ → HaarDynamics.PulseChoice}

open SmallEraseTM (uniform_flat)
open DigitalPulse.Edge.Guard (Trace)
open HaarDynamics (PulseChoice)

variable (hk : Fast K) (hg : Fast G) (hp : Fast P) (hw : Fast W) (hr : Fast (fun z => 2^W z))
variable (hm : Fast M) (hn : Fast L) (hb : Fast B) (hq : Fast Q) (hc : Fast T) (hj : Fast N)
variable (hg₁ : ∀ z, 1 ≤ G z) (hq₁ : ∀ z, 1 ≤ Q z)
variable (hi : Fast (fun z => (I z).val)) (hf : Uniform parameters _ F)

include hk hg hp hw hr hm hn hb hq hc hj hg₁ hq₁ hi hf in
theorem step_uniform (hk₁ : ∀ z, 0 < K z) (hc₁ : ∀ z, 0 < T z) (hu : Fast U) :
    let W₀ := fun z => total (K z) (P z) (W z) (M z) (L z) (G z) (B z) (Q z) (T z) (N z)
    let V := fun z => step (K z) (P z) (W z) (M z) (B z) (Q z) (T z) (hg₁ z) (I z) (U z) (F z)
    Fast W₀ ∧ Uniform parameters W₀ V ∧ Uniform parameters W₀ (fun z => dagger (V z)) := by
  have ht := total_fast hk hg hp hw hr hm hn hb hq hc hj hq₁ hf
  have hs := shift_uniform hk hg hp hw hr hm hn hb hq hc hj hg₁ hq₁ hf
    hc₁ (fast_const false) hu.snd.snd.fst
  have hh := Masked.Link.head_uniform hk₁ hk hp hw hu.snd.fst hu.fst
  have he := initial_uniform hk hg hp hw hr hm hn hb hq hc hj hq₁ hf hh
  have hv := route_uniform hk hg hp hw hr hm hn hb hq hc hj hg₁ hq₁ hi hf hu.fst
  have ho := TMAdjoint.uniform_append (TMAdjoint.uniform_append he hv)
    (TMAdjoint.uniform_dagger he)
  have hx := TMAdjoint.uniform_append (TMAdjoint.uniform_append hs ho)
    (TMAdjoint.uniform_dagger hs)
  exact ⟨ht,hx,TMAdjoint.uniform_dagger hx⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Rate Rank
section

/-! Ranking, length comparison and group-address assembly are linear in the record count times a polynomial in their bit width. -/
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

def scan {X : Type} [CommSemiring X] (R : X) := 2+(1+7*R + ((1+5*R)+4*R))
def indexRate {X : Type} [CommSemiring X] (R : X) :=
  sorter R + (scan R+sorter R) + 4*R + (2 + ((1+7*R)+4*R))
def scratchRate {X : Type} [CommSemiring X] (R : X) := (indexRate R + lookup R) + (indexRate R + lookup R)

theorem ranks (hn : 0 < n) (hm : k+m ≤ n) (hw : widthN (k+m) ≤ R₀)
    (hp : p+1 ≤ R₀) :
    GroupWire.cost k m p ≤ n * indexRate R₀ := by
  have h₁ := stable (k:=p+1) (b:=0) hn hm hw (by omega)
  have h₂ := stable (k:=widthN (k+m)) (b:=widthN (k+m)) hn hm hw (by omega)
  have h₃ : RankScan.cost (k+m) (p+1) ≤ n * scan R₀ := by
    have h : RankScan.unit (p+1) (k+m) ≤ 1+7*R₀ + ((1+5*R₀)+4*R₀) := by
      unfold RankScan.unit incrementCost
      omega
    rw [RankScan.cost,scan,Nat.mul_add n,mul_comm n (1+7*R₀+_)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hn) (Nat.mul_le_mul h (by omega))
  have h₄ : 4*widthN (k+m)*m ≤ n*(4*R₀) := by rw [mul_comm n]; gcongr; omega
  have h₅ : GroupWire.price k m p ≤ n*(2+((1+7*R₀)+4*R₀)) := by
    rw [GroupWire.price,GroupWire.effort,Nat.mul_add n,Nat.mul_add n (1+7*R₀),
      mul_comm n (1+7*R₀),mul_comm n (4*R₀)]
    refine Nat.add_le_add (Nat.le_mul_of_pos_left _ hn) ?_
    gcongr <;> omega
  unfold GroupWire.cost GroupWire.count GroupWire.ranks RankScan.fee
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ (Nat.add_le_add h₃ h₂)) h₄)
    h₅).trans_eq ?_
  unfold indexRate
  ring

theorem width_mono (h : m ≤ n) : widthN m ≤ widthN n :=
  Nat.clog_mono_right _ (Nat.succ_le_succ h)

theorem scratch_le (hn : 0 < k+m*b) (hb : 0 < b) (h : widthN (k+m*b) ≤ R₀)
    (hp : p+1 ≤ R₀) (hw : w+1 ≤ R₀) :
    scratch k m p w b ≤ (k+m*b)*scratchRate R₀ := by
  have hm := Nat.add_le_add_left (Nat.le_mul_of_pos_right m hb) k
  have h₀ := (width_mono hm).trans h
  have ht := ranks hn hm h₀ hp
  have hu : GroupWire.span k m p ≤ 2*R₀ := by unfold GroupWire.span; omega
  have ha := query hn (le_refl (k+m*b)) h hu hw (by omega)
  have hc := query hn (by rw [add_comm] : m*b+k ≤ k+m*b)
    (by rw [add_comm]; exact h) hu hw (by omega)
  unfold scratch GroupWire.Read.fee GroupWire.Write.fee
  rw [scratchRate,Nat.mul_add (k+m*b),Nat.mul_add (k+m*b) (indexRate _)]
  exact Nat.add_le_add (Nat.add_le_add ht ha) (Nat.add_le_add ht hc)

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Printer Calls
section

/-! Exact call count inside both nested reversals. Every printed iteration emits a positive number of gates. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.ActiveKeys
open Model Model.Generation Control NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open TMPlaceCore (fast_unsigned)
open PulseSlot.Variable.Physical
open ClockLift
open DigitalPulse.Edge
open DigitalPulse.Edge.Echo.Explicit (coeff coeff_fast)
open Dispatch (spanAt)
open Fan (bytes)
open Port (span)
open Interlock (Computed)
open Hot.Actual (fast_clog)
open PulseRoute (widthN)
open PulseRoutePlace (relabel)
open scoped Classical
variable {K G P W M L B Q T N S : ℕ → ℕ}
variable {I : ∀ z, Fin (L z)}
variable {F : ∀ z, Circuit (N z+1)}
variable {U : ℕ → HaarDynamics.PulseChoice}

open SmallEraseTM (uniform_flat)
open DigitalPulse.Edge.Guard (Trace)
open HaarDynamics (PulseChoice)

variable {k g p w m n b q c j : ℕ}
open Control (place_length)

theorem route_trace (side : Bool) (k p w m b q c : ℕ) (hg : 1 ≤ g)
    (i : Fin n) (F : Circuit (j+1)) : Trace F (route side k p w m b q c hg i F) (g*q) := by
  have hu := Cell.calls coeff (Active.offset (start k p w m) n g (2^w) c)
    g k (2^widthN (k+g)) (2^(w+1)) (2^w) b q c (Coherent.fan (start k p w m) (2^w) c hg i) F
  have hs := Window.trace (p+1) (GroupRows.enough k g k w b q c j) hu
  have ht := shell_trace (s:=top k p w m n g c) (k:=k) (m:=g) (p:=p) (w:=w) (B:=b^2)
    (n:=g*spanAt k g k w b q c j) hs
  exact Trace.permute _ ht

theorem step_trace (k p w m b q c : ℕ) (hg : 1 ≤ g)
    (i : Fin n) (u : PulseChoice) (F : Circuit (j+1)) :
    Trace F (step k p w m b q c hg i u F) (g*q) :=
  Interlock.marked _ (Interlock.marked _ (route_trace u.1 k p w m b q c hg i F))

theorem rotate_length (k p w m n g b q c j : ℕ) (u : PulseChoice) :
    (rotate k p w m n g b q c j u).length = k*Masked.cost p u.2.1+(k+k)*3 := by
  simp only [rotate,initial,more,place_length,Masked.Link.head_price]

theorem step_min (hk : 0 < k) (p w m b q c : ℕ) (hg : 1 ≤ g)
    (i : Fin n) (u : PulseChoice) (F : Circuit (j+1)) :
    1 ≤ (step k p w m b q c hg i u F).length := by
  rw [step,pulse,Interlock.close,Interlock.close]
  simp only [List.length_append,rotate_length]
  omega

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Rate Route
section

/-! Both stable routing passes and every row of the physical drive are charged once per allocated group. -/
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

def routing {X : Type} [CommSemiring X] (R : X) :=
  2*(2*(12*scratchRate R + (3*R+1))) + (2*signals R+localCost R)

theorem portions (k g B : ℕ) (hb : 0 < B) (h : widthN (k+g*B) ≤ R₀)
    (hp : p+1 ≤ R₀) (hw : w+1 ≤ R₀) :
    half k g w B ≤ (k+g*B)*(3*R₀) ∧ Unpack.used k g p w ≤ (k+g*B)*(2*R₀) := by
  have hn := Nat.le_mul_of_pos_right g hb
  have hn₀ : k ≤ k+g*B := by omega
  have hn₁ : g ≤ k+g*B := by omega
  have hn₂ : g*B ≤ k+g*B := by omega
  have hn₃ : k+g ≤ k+g*B := by omega
  have h₀ := Nat.mul_le_mul hn₀ hw
  have h₁ := Nat.mul_le_mul hn₁ ((width_mono hn₃).trans h)
  have h₂ := Nat.mul_le_mul hn₂ hw
  have h₃ := Nat.mul_le_mul hn₃ hp
  unfold half GroupFlat.packed GroupFlat.lens Unpack.used GroupFlat.header GroupFlat.letters
  exact ⟨(Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)).trans_eq (by ring),
    (Nat.add_le_add h₃ h₀).trans_eq (by ring)⟩

theorem route (hg : 0 < g) (hb : 0 < b) (hr : 2^w ≤ b)
    (hK : Nat.clog 2 (K+b^2+1) ≤ R₀) (h : widthN (k+g*b^2) ≤ R₀)
    (hp : p+1 ≤ R₀) (hw : w+1 ≤ R₀) (hc : ticks d ≤ R₀) :
    routeBill k g K p w b d ≤ (k+g*b^2)*routing R₀ := by
  have hn : 1 ≤ k+g*b^2 := by exact Nat.succ_le_of_lt (by positivity)
  have h₀ := (width_mono (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right g (pow_pos hb 2)) k)).trans h
  have hs := scratch_le hn (pow_pos hb 2) h hp hw
  have hm := (portions k g (b^2) (pow_pos hb 2) h hp hw).1
  have hg₀ : g*b^2 ≤ k+g*b^2 := by omega
  have ht : g*(face d+bytes (2^w) (2*d)) ≤ (k+g*b^2)*signals R₀ :=
    (Nat.mul_le_mul_left g (face_le hb hr hc)).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hg₀)
  have hr₀ : g*rowBill k g K w b d ≤ (k+g*b^2)*localCost R₀ :=
    (Nat.mul_le_mul_left g (cell k g K hb hr hK h₀ hw hc)).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hg₀)
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.mul_le_mul_left 12 hs) (Nat.add_le_add hm hn))))
    (Nat.add_le_add (Nat.mul_le_mul_left 2 ht) hr₀)).trans_eq ?_
  unfold routing
  ring

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Flow
section

/-! The concrete time sequence. The gate list is independent of the occupied lengths, their masks, the spare symbols, and the quantum clock value. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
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

def extent (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :=
  total (limit z) (groupBits z) (localBits z) (M z) (Fan.Request.count A C a dual z)
    (slots z) (capacity z) (Request.rounds z) (depth A a z) (Rack.workspace A a z)

def unit (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ) : Circuit (extent A C a dual M z) :=
  step (limit z) (groupBits z) (localBits z) (M z) (capacity z) (Request.rounds z) (depth A a z)
    (slots_pos z) (Series.atTime A C a dual (Fan.Request.input z) i)
    (Series.label A C a dual (Fan.Request.input z) i) (trigger (gates A a z))

def program (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) : Circuit (extent A C a dual M z) :=
  (List.range (Series.steps A C a dual z)).flatMap (unit A C a dual M z)

theorem extent_fast (A C a : ℝ) (dual : Bool) (hm : Fast M) : Fast (extent A C a dual M) :=
  total_fast (F:=fun z => trigger (gates A a z)) limit_fast slots_fast Rack.group_fast
    Rack.local_fast rank_fast hm (Fan.Request.count_fast A C a dual) capacity_fast
    Request.rounds_fast (depth_fast A a) (Rack.workspace_fast A a) Request.rounds_pos
    (uniform_trigger (Device.printed A a))

theorem unit_uniform (A C a : ℝ) (dual : Bool) (hm : Fast M) :
    Uniform parameters _ (indexed (unit A C a dual M)) := by
  have h := TMPair.unpair.fst
  have hu := uniform_trigger (Device.printed A a)
  have hs := (step_uniform (N:=fun z => Rack.workspace A a z.unpair.1)
    (L:=fun z => Fan.Request.count A C a dual z.unpair.1)
    (W:=fun z => localBits z.unpair.1) (F:=fun z => trigger (gates A a z.unpair.1))
    (I:=Series.readAt A C a dual) (U:=Dynamic.instruction A C a dual)
    (limit_fast.comp h) (slots_fast.comp h) (Rack.group_fast.comp h) (Rack.local_fast.comp h)
    (rank_fast.comp h) (hm.comp h) ((Fan.Request.count_fast A C a dual).comp h)
    (capacity_fast.comp h) (Request.rounds_fast.comp h) ((depth_fast A a).comp h)
    ((Rack.workspace_fast A a).comp h) (fun z => slots_pos z.unpair.1)
    (fun z => Request.rounds_pos z.unpair.1) (Series.read_fast A C a dual)
    (uniform_reindex (C:=fun z => trigger (gates A a z)) hu h)
    (fun z => Nat.succ_pos _) (fun z => Dynamic.depth_positive A a z.unpair.1)
    (Dynamic.instruction_fast A C a dual)).2.1
  unfold indexed unit extent
  unfold Series.readAt Dynamic.instruction at hs
  exact hs

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Rate Ordinary
section

/-! A single polynomial in the largest record width bounds every ordinary gate per active letter or allocated tensor slot. -/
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

def allowance {X : Type} [CommSemiring X] (R : X) :=
  2*(4*(R^2+3*R+2)) + (2*R + 4*(2*R) + routing R)

theorem modes (hr : r ≤ b) : dim g r ≤ (k+g*b^2)*4 := by
  calc
    _ = g*r^2*4 := by unfold dim block; ring
    _ ≤ g*b^2*4 := by gcongr
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem ordinary_le (hb : 0 < b) (hr : 2^w ≤ b)
    (hK : Nat.clog 2 (K+b^2+1) ≤ R₀) (h : widthN (k+2^p*b^2) ≤ R₀)
    (hp : p+1 ≤ R₀) (hw : w+1 ≤ R₀) (hc : ticks d ≤ R₀) (a : Bool) :
    expense k K p w b d a ≤ (k+2^p*b^2)*allowance R₀ := by
  have h₀ : 2*d ≤ R₀ := le_trans (by unfold ticks; omega : 2*d ≤ ticks d) hc
  have hv : (2*d)^2+3*(2*d)+2 ≤ R₀^2+3*R₀+2 := by gcongr
  have hi : (if a then p else 1) ≤ R₀ := by split <;> omega
  have h₁ := (portions k (2^p) (b^2) (pow_pos hb 2) h hp hw).2
  have h₂ := route (by positivity : 0 < 2^p) hb hr hK h hp hw hc
  have h₃ := Nat.mul_le_mul (modes (k:=k) (g:=2^p) hr) hv
  have h₄ := Nat.mul_le_mul (Nat.le_add_right k (2^p*b^2)) hi
  refine (Nat.add_le_add (Nat.mul_le_mul_left 2 h₃) (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 2 h₄) (Nat.mul_le_mul_left 4 h₁)) h₂)).trans_eq ?_
  unfold allowance
  ring

def cubic : Polynomial ℕ := allowance Polynomial.X

theorem cubic_eval (R : ℕ) : cubic.eval R = allowance R := by
  unfold cubic allowance routing scratchRate signals localCost indexRate lookup scan sorter
    loadAllowance PulseGrid.wordAllowance shiftAllowance
  simp [signals]

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Full
section

/-! The complete repeated list and its inverse are printed from one binary input. Each iteration has exactly g times q physical marked subcalls. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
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

theorem unit_length (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ) :
    1 ≤ (unit A C a dual M z i).length :=
  step_min (k:=limit z) (Nat.succ_pos _) (groupBits z) (localBits z) (M z) (capacity z)
    (Request.rounds z) (depth A a z) (slots_pos z)
    (Series.atTime A C a dual (Fan.Request.input z) i)
    (Series.label A C a dual (Fan.Request.input z) i) (trigger (gates A a z))

theorem unit_calls (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z i : ℕ) :
    Trace (trigger (gates A a z)) (unit A C a dual M z i) (slots z * Request.rounds z) :=
  step_trace (limit z) (groupBits z) (localBits z) (M z) (capacity z)
    (Request.rounds z) (depth A a z) (slots_pos z)
    (Series.atTime A C a dual (Fan.Request.input z) i)
    (Series.label A C a dual (Fan.Request.input z) i) (trigger (gates A a z))

theorem program_calls (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ) :
    Trace (trigger (gates A a z)) (program A C a dual M z) (Series.uses A C a dual z) :=
  Series.trace_range (D:=unit A C a dual M z) (unit_calls A C a dual M z) _

theorem printed (A C a : ℝ) (dual : Bool) (hm : Fast M) :
    let V := program A C a dual M
    Uniform parameters _ V ∧ Uniform parameters _ (fun z => dagger (V z)) := by
  have h := uniform_range (unit A C a dual M) (extent_fast A C a dual hm)
    (Series.steps_fast A C a dual)
    (fun z => Series.expand_length _ _ (unit_length A C a dual M z)) (unit_uniform A C a dual hm)
  exact ⟨h,TMAdjoint.uniform_dagger h⟩

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Digital Pulse Edge TM Route Insert Rate Widths
section

/-! A common bit ceiling for all record types, starting from the binary dimension and capacity bounds. -/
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

theorem addresses (hk : k ≤ 2^d) (hg : g ≤ 2^d) (hb : b ≤ 2^d) :
    widthN (k+g*b^2) ≤ 4*(d+1) := by
  have hd : 1 ≤ 2^d := by exact Nat.one_le_pow _ _ (by decide)
  have hz : k+g*b^2+1 ≤ 2^(d*3+2) := by
    have h₁ : k ≤ (2^d)^3 := hk.trans (Nat.le_self_pow (by decide) _)
    have h₂ : g*b^2 ≤ (2^d)^3 :=
      (Nat.mul_le_mul hg (Nat.pow_le_pow_left hb 2)).trans_eq (by ring)
    have h₃ : 1 ≤ (2^d)^3 := Nat.one_le_pow _ _ hd
    rw [pow_add,pow_mul]
    omega
  exact (Nat.clog_le_of_le_pow hz).trans (by omega)

theorem width_bound (hk : k ≤ K) (hK : K ≤ 2^d) (hg : 2^p ≤ 2^d)
    (hr : 2^w ≤ b) (hb : 0 < b) (hb' : b ≤ 2^d) (a : Bool) :
    expense k K p w b d a ≤ (k+2^p*b^2)*cubic.eval (4*(d+1)) := by
  have hp : p ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hg
  have hw : w ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hr.trans hb')
  have ht : ticks d ≤ 4*(d+1) := by unfold ticks; omega
  have hh := addresses hK (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^d) hb'
  rw [one_mul] at hh
  rw [cubic_eval]
  exact ordinary_le hb hr hh (addresses (hk.trans hK) hg hb') (by omega) (by omega) ht a

end Rates

end Inline

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Original Alphabet Active Keys Unrestricted
section

/-! Every mask sector uses the same printed gates. The ideal trajectory depends on the frame only through its actual occupied lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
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

abbrev Wave (k l z : ℕ) := W k l (2^groupBits z) (2^localBits z)
abbrev Sector (z k : ℕ) := Frame (groupBits z) (localBits z) (limit z) k

def advance (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (v : Wave k l z) :=
  ((Coherent.op A C a dual z i).groupH k l).U (Coherent.time A C a dual z i θ t) v

def price (A C a : ℝ) (dual : Bool) (z i : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (hL : 240 ≤ Fan.Request.level z) (v : Wave k l z) :=
  cost (p:=groupBits z) (w:=localBits z) (Request.room z hL) (Request.rounds z)
    (depth A a z) dual (Coherent.label A C a dual z i) (Coherent.time A C a dual z i θ t)
      (Request.error A a z) v

def enter (A C a : ℝ) (dual : Bool) (M : ℕ → ℕ) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (he : slots z = 2^groupBits z) (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (v : Wave k l z) : Space (extent A C a dual M z) :=
  signal (c:=depth A a z) (n:=Fan.Request.count A C a dual z)
    L R (capacity z) (Request.rounds z) (Rack.workspace A a z) he u
    (Port.snapshot A C a dual (Fan.Request.input z) t θ) false v

theorem unrestricted (i : ℕ)
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (v : Wave k l z) :
    let E := enter A C a dual M z θ t he u L R
    Two (unit A C a dual M z i) (E v) (E (advance A C a dual z i θ t v))
      (price A C a dual z i θ t H.1 v) := by
  let j := Series.atTime A C a dual (Fan.Request.input z) i
  obtain ⟨ht,d,hd,hw⟩ := Coherent.witnessed hr hs t j
  obtain ⟨hgate,hgood⟩ := Coherent.gate ha hA H hD
  have hδ : 0 ≤ Request.error A a z := (Real.exp_pos _).le
  exact exact_step (K:=limit z) (p:=groupBits z) (w:=localBits z)
    (c:=depth A a z) (n:=Fan.Request.count A C a dual z) (q:=Request.rounds z)
    (N:=Rack.workspace A a z) L R (Request.room z H.1) (Request.two z H.1)
    (Dynamic.depth_positive A a z) (trigger (gates A a z)) hgate hgood dual
    (Coherent.label A C a dual z i) (Coherent.duration i hs hr t) hδ he (slots_pos z)
    j u (Port.snapshot A C a dual (Fan.Request.input z) t θ) d hd hw v

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Run
section

/-! The complete printed dynamic program on every occupied frame, with its actual inverse and total leakage, overflow and transform errors. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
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

noncomputable def walk (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (v : Wave k l z) : ℕ → Wave k l z
  | 0 => v
  | i+1 => advance A C a dual z i θ t (walk A C a dual z θ t v i)

def final (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (v : Wave k l z) := walk A C a dual z θ t v (Series.steps A C a dual z)

def bill (A C a : ℝ) (dual : Bool) (z : ℕ)
    (θ : Times A C a dual (Fan.Request.input z)) (t : ClockInput A C (Fan.Request.input z))
    (hL : 240 ≤ Fan.Request.level z) (v : Wave k l z) :=
  ∑ i ∈ Finset.range (Series.steps A C a dual z),
    price A C a dual z i θ t hL (walk A C a dual z θ t v i)

theorem schedule
    (hr : Commands.Records A C a dual (Fan.Request.input z) θ)
    (hs : Select.Controls A C a dual (Fan.Request.input z) θ)
    (t : ClockInput A C (Fan.Request.input z)) (he : slots z = 2^groupBits z)
    (u : Bits (M z)) (L : Sector z k) (R : Sector z l)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (Request.target A a) (Fan.Request.level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*Fan.Request.level z))
    (v : Wave k l z) :
    let E := enter A C a dual M z θ t he u L R
    Two (program A C a dual M z) (E v) (E (final A C a dual z θ t v))
      (bill A C a dual z θ t H.1 v) := by
  intro E
  let y := walk A C a dual z θ t v
  let δ := fun i => price A C a dual z i θ t H.1 (y i)
  exact Coherent.series (unit A C a dual M z) (fun i => E (y i)) δ
    (fun i => unrestricted (M:=M) i hr hs t he u L R ha hA H hD (y i)) (Series.steps A C a dual z)

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Expanded Quantized
section

/-! Precision of a computed dyadic sample and width of its zero-extended physical clock are distinct. The rounding error is charged at the original precision. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseCompact.Program.Expanded
variable {d : ℕ}
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open Tableaux
open HaarDynamics HaarPulse PulseCoordinate
open scoped Classical Matrix Matrix.Norms.L2Operator
variable {K n N b g r q κ τ : ℕ} {δ t : ℝ}

structure Calibrated (hr : 2*r ≤ b) (hb : 2 ≤ b) (h : totalWidth K r b κ τ ≤ N)
    (U : Circuit N) (g q d : ℕ) (δ : ℝ) : Prop where
  gates : Edge.CellWorks hr hb h U g q δ
  width : κ = 2*d
  positive : 0 < q
  room : b ≤ 2^d
  slack : 256*Edge.slack r d ≤ 1

def Represents (d : ℕ) (sample t : ℝ) : Prop :=
  Resolution d sample t ∧ clock d sample = sample

variable {sample : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem expanded_real_amplitude [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x : V n (2*r)) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ sample) z)
    let T := applyTensor n (chosen r hg dual y) a t u
    ‖run U (ReachPad h (P x)) - ReachPad h (P (T x))‖ ≤ ‖x‖ * penalty b q d δ := by
  intro P T
  let T' := applyTensor n (chosen r hg dual y) a sample u
  have hs := ht.1.1
  rw [ht.2] at hs
  have hZ : ‖block (chosen r hg dual y) a u‖ ≤ q/2 :=
    le_of_not_gt fun e => hz ⟨a,e⟩
  have hp := Edge.bound_from_grid (n:=n) (τ:=τ) (NeZero.pos r) hw.positive hw.room
    hw.slack (Fin.castLEEmb hr) hs (Z:=block (chosen r hg dual y) a u) (by linarith)
  have he : Edge.frac κ τ = work d+τ := by
    rw [Edge.frac,hw.width,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [← he] at hp
  have he : ‖run U (ReachPad h (P x)) - ReachPad h (P (T' x))‖ ≤ ‖x‖ * δ :=
    hw.gates.cell hg a dual y hn hs z u hu hp x
  rw [penalty,mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ReachPad h (P (T' x))) _).trans
    (add_le_add he ?_)
  rw [← map_sub,LinearIsometry.norm_map,← map_sub]
  have he := time_tensor (chosen r hg dual y) a u ht.1 hn hz x
  rw [ht.2] at he
  exact (inlet_norm K hr hb hn _ _).le.trans he

theorem expanded_real_word [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ b^2)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2))
    (v w : Word n (2*r) → ℂ)
    (he : w = tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let P := inlet K hr hb hn (register a dual y n (clockWord τ sample) z)
    ‖run U (ReachPad h (P (WithLp.toLp 2 v))) - ReachPad h (P (WithLp.toLp 2 w))‖^2 ≤
      (∑ i, ‖v i‖^2) * (penalty b q d δ)^2 := by
  intro P
  subst w
  have he := expanded_real_amplitude hw hg a dual y hn ht z u hu hz (WithLp.toLp 2 v)
  have hb' := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq (WithLp.toLp 2 v : V n (2*r))] at hb'
  exact hb'

end FourierSchur.PulseCompact.Program.Expanded

end
end

-- Original Alphabet Active Keys Expanded Registers
section

/-! Expanded-clock row bound, including coherent superpositions of all occupied lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.PulseCompact.Program.Expanded
variable {d : ℕ}
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse PulseCoordinate Tableaux Finset
open ShuffleLift (slot slot_run)
open Control (flat place)
open GridFlagAux (turn)
open TensorCall (controlled controlled_norm)
open scoped Classical Matrix
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ} {I : Type} [Fintype I]
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

theorem expanded_packet_error [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hn : n ≤ K)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2))
    (v w : Word n (2*r) → ℂ)
    (he : w = if b^2 < n then v else tensor n (chosen r hg dual y) a t u *ᵥ v) :
    let R := register a dual y n (clockWord τ sample) z
    let P := packetPart hr hb hn R
    ∑ i, ‖defect U h (P v i) (P w i)‖^2 ≤ (∑ i, ‖v i‖^2) * (penalty b q d δ)^2 := by
  intro R P
  simp only [Fintype.sum_option]
  by_cases hs : n ≤ b^2
  · rw [if_neg (not_lt.mpr hs)] at he
    simp only [P,packetPart,dif_pos hs,if_pos hs,defect,map_zero,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
    exact expanded_real_word hw hg a dual y hs ht z u hu hz v w he
  · have hlt : b^2 < n := lt_of_not_ge hs
    rw [if_pos hlt] at he
    subst w
    have hskip (c : Space (payloadWidth r b κ τ)) :=
      hw.gates.bypass (⟨n,by omega⟩ : Digit (K+b^2)) hlt c
    simp only [P,packetPart,dif_neg hs,if_neg hs,defect,hskip,map_zero,sub_self,norm_zero,
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
    positivity

theorem expanded_distribute_error [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let D := distribute (k:=k) (l:=l) (a:=a) hr hb hk
      (fun n => register a dual y n (clockWord τ sample) z)
    ∑ i, ‖defect U h (D x i) (D w i)‖^2 ≤ mass x * (penalty b q d δ)^2 := by
  intro D
  rw [mass,Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro j _
  rw [Fintype.sum_sigma,sum_mul]
  apply sum_le_sum
  intro s _
  rw [Fintype.sum_prod_type,sum_mul]
  exact sum_le_sum fun i _ => expanded_packet_error hw hg a dual y (mask_le hk s) ht z u hu hz
    (x j s i) (w j s i) (he j s i)

theorem expanded_assembled_error [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hk : k ≤ K)
    (p : Index k l r a → Bits m) (hp : Function.Injective p)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (x w : Distribution k l r a)
    (he : ∀ j s i, w j s i = if b^2 < s.card then x j s i else
      tensor s.card (chosen r hg dual y) a t u *ᵥ x j s i) :
    let A := assembled hr hb hk p dual y (clockWord τ sample) z
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m) (A x) (A w)‖^2 ≤
      mass x * (penalty b q d δ)^2 := by
  intro A
  unfold A assembled
  rw [join_error p hp]
  exact expanded_distribute_error hw hg a dual y hk ht z u hu hz x w he

end FourierSchur.PulseCompact.Program.Expanded

end
end

-- Original Alphabet Active Keys Expanded Wire
section

/-! The expanded physical clock controls the intended real time in both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 285000
noncomputable section
namespace FourierSchur.PulseCompact.Program.Expanded
variable {d : ℕ}
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open MeasureTheory
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

theorem expanded_physicalLeft [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels k l g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q d δ)^2 := by
  intro A m
  let p := chosen r hg dual y
  let F := dataLeft (k:=k) (l:=l) p a
  have hp : p.which = false := hy
  rw [left_mass p a v]
  exact expanded_assembled_error hw hg a dual y hk _ (address_inj a) ht z u hu hz
    (F v) (F (branch (k:=k) (l:=l) p b t a u v))
    (fun j s x => guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u
      (takeLeft p a s x.val j) (takeLeft_unit p hp a s x.val x.property j)
      (takeLeft_flag p hp a s x.val x.property j b) v)

theorem expanded_physicalLeft_ae [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels k l g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q d δ)^2 := by
  intro p T A m
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u he hu hz
  rw [he]
  exact expanded_physicalLeft (k:=k) (l:=l) hw hg a dual y hy hk ht z u hu hz (T v u)

theorem expanded_physicalRight [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) (q/2)) (v : States k l g r) :
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels l k g r)
    ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A v) (A (branch (k:=k) (l:=l) (chosen r hg dual y) b t a u v))‖^2 ≤
        ‖v‖^2 * (penalty b q d δ)^2 := by
  intro A m
  let p := chosen r hg dual y
  let F := dataRight (k:=k) (l:=l) p a
  have hp : p.which = true := hy
  rw [right_mass p a v]
  exact expanded_assembled_error hw hg a dual y hk _ (address_inj a) ht z u hu hz
    (F v) (F (branch (k:=k) (l:=l) p b t a u v))
    (fun j s x => guarded_read (k:=k) (l:=l) (n:=s.card) p a b t u
      (takeRight p a s x.val j) (takeRight_unit p hp a s x.val x.property j)
      (takeRight_flag p hp a s x.val x.property j b) v)

theorem expanded_physicalRight_ae [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Represents d sample t) (z : Axis g r → ZMod (2^κ)) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z
    let m := width (Labels l k g r)
    ∀ᵐ u ∂volume, u ∈ box z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A (T v u)) (A (T (guardedBlock k l p b t a v) u))‖^2 ≤
        ‖T v u‖^2 * (penalty b q d δ)^2 := by
  intro p T A m
  filter_upwards [branch_ae (k:=k) (l:=l) p b t a v] with u he hu hz
  rw [he]
  exact expanded_physicalRight (k:=k) (l:=l) hw hg a dual y hy hk ht z u hu hz (T v u)

end FourierSchur.PulseCompact.Program.Expanded

end
end

-- Original Alphabet Active Keys Expanded Integral
section

/-! Average over physical cells with the expanded clock held fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact.Program.Expanded
variable {d : ℕ}
open MeasureTheory hiding average
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

theorem expanded_averageLeft [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : Represents d sample t) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
    let m := width (Labels k l g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q d δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by
  intro p T A m V
  let B := fun z : Axis g r → ZMod (2^κ) =>
    assemblyMap (E:=States k l g r) (k:=k) (l:=l) hr hb hk a dual y (clockWord τ sample) z
      (fun j s x => takeLeft p a s x.val j)
  have hBA (z x) : B z x = A z x := rfl
  have ha (z x) : ‖A z x‖ = ‖x‖ :=
    wireLeft_norm (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z x
  have hu (z : Axis g r → ZMod (2^κ)) : ∀ᵐ u ∂volume, u ∈ cube z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A z (T v u)) (A z (T V u))‖^2 ≤ ‖T v u‖^2 * (penalty b q d δ)^2 := by
    filter_upwards [expanded_physicalLeft_ae (k:=k) (l:=l) hw hg a dual y hy hk ht z v] with u he hz hu
    exact he (fun i => hz i (Set.mem_univ _)) hu
  have hc := integrated_fn (M:=Axis g r) (E:=States k l g r) (L:=2^κ)
    (T v) (T V) (bad_measurable p (q/2)) (Nat.add_le_add_left h m)
    (place (turn (flat m N)) U) (penalty b q d δ) A B hBA ha
    (guard_point_norm (k:=k) (l:=l) p a b t v) hu
  rw [T.norm_map] at hc
  exact hc

theorem expanded_averageRight [NeZero r] (hw : Calibrated hr hb h U g q d δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : Represents d sample t) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y sample
    let m := width (Labels l k g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * (penalty b q d δ)^2 + 4 * ‖failed k l p (q/2) v‖^2 := by
  intro p T A m V
  let B := fun z : Axis g r → ZMod (2^κ) =>
    assemblyMap (E:=States k l g r) (k:=l) (l:=k) hr hb hk a dual y (clockWord τ sample) z
      (fun j s x => takeRight p a s x.val j)
  have hBA (z x) : B z x = A z x := rfl
  have ha (z x) : ‖A z x‖ = ‖x‖ :=
    wireRight_norm (k:=k) (l:=l) (τ:=τ) hr hb hk hg a dual y sample z x
  have hu (z : Axis g r → ZMod (2^κ)) : ∀ᵐ u ∂volume, u ∈ cube z → u ∉ bad p (q/2) →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A z (T v u)) (A z (T V u))‖^2 ≤ ‖T v u‖^2 * (penalty b q d δ)^2 := by
    filter_upwards [expanded_physicalRight_ae (k:=k) (l:=l) hw hg a dual y hy hk ht z v] with u he hz hu
    exact he (fun i => hz i (Set.mem_univ _)) hu
  have hc := integrated_fn (M:=Axis g r) (E:=States k l g r) (L:=2^κ)
    (T v) (T V) (bad_measurable p (q/2)) (Nat.add_le_add_left h m)
    (place (turn (flat m N)) U) (penalty b q d δ) A B hBA ha
    (guard_point_norm (k:=k) (l:=l) p a b t v) hu
  rw [T.norm_map] at hc
  exact hc

end FourierSchur.PulseCompact.Program.Expanded

end
end

-- Original Alphabet Active Keys Expanded Cost
section

/-! The actual matrix group's error at the original dyadic precision. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseCompact.Program.Expanded
variable {d : ℕ}
open MeasureTheory hiding average
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}
variable {sample : ℝ}

theorem expanded_costLeft_bound [NeZero r] (hw : Calibrated hr hb h U g q d δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (hk : k ≤ K) (ht : Represents d sample t) (v : W k l g r) :
    (costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample t v)^2 ≤
        ‖v‖^2 * (penalty b q d δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold costLeft
  refine (allCells_error _ _ _ (Nat.add_le_add_left h (width (Labels k l g r)))).trans_le ?_
  exact expanded_averageLeft (k:=k) (l:=l) hw hg a dual y hy hk ht v

theorem expanded_costRight_bound [NeZero r] (hw : Calibrated hr hb h U g q d δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (hk : l ≤ K) (ht : Represents d sample t) (v : W k l g r) :
    (costRight (k:=k) (l:=l) hr hb h U hg a dual y hk sample t v)^2 ≤
        ‖v‖^2 * (penalty b q d δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold costRight
  refine (allCells_error _ _ _ (Nat.add_le_add_left h (width (Labels l k g r)))).trans_le ?_
  exact expanded_averageRight (k:=k) (l:=l) hw hg a dual y hy hk ht v

theorem expanded_groupCost_bound [NeZero r] (hw : Calibrated hr hb h U g q d δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hk : k ≤ K) (hl : l ≤ K) (ht : Represents d sample t) (v : W k l g r) :
    (groupCost hr hb h U hg a dual y hk hl sample t v)^2 ≤
        ‖v‖^2 * (penalty b q d δ)^2 + 4 * ‖failed k l (chosen r hg dual y) (q/2) v‖^2 := by
  unfold groupCost
  cases hy : y.1
  · exact expanded_costLeft_bound (k:=k) (l:=l) hw hg a dual y hy hk ht v
  · exact expanded_costRight_bound (k:=k) (l:=l) hw hg a dual y hy hl ht v

end FourierSchur.PulseCompact.Program.Expanded

end
end

-- Original Alphabet Active Keys Expanded Achieved
section

/-! Coherent group estimate using the hardware's expanded dyadic clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseCompact.Program.Expanded
variable {d : ℕ}
open Model DigitalPulse BitCircuit DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ L c D h : ℕ} {A a C : ℝ}

universe u

def estimate (d : ℕ) (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N)
    (A C : ℝ) : Prop :=
  ∀ {I : Type u} {k l h : ℕ} (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ),
    (letI : NeZero (g*r) := chosen_nonzero hg hr
     dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
    h ≤ cap L c → k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
    (∀ i < h, |t i| ≤ duration L c) →
    ∀ (y : PulseChoice) (j : Fin g) (sample u : ℝ) (as : List (Fin g)) (hk : k ≤ K) (hl : l ≤ K),
    Represents d sample u →
    let op := chosen r (chosen_count hg) dual
    let V := groupProduct (guardedBlock k l (op y) b u) as
    let f := groupCost hrb hb hw U (chosen_count hg) j dual y hk hl sample u
    let e := fun i => ∑ z, (f (V (pulseState (k:=k) (l:=l) (g:=g) (r:=r)
      dual dist (x i) (op ∘ p) t h z)))^2
    Summable e ∧ Real.sqrt (∑' i, e i) ≤ Real.exp (-A*L)

theorem achieve [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (hA' : Real.exp (A+1+4*(a+1)) ≤ L)
    (hw : totalWidth K r (capacity r L c) κ τ ≤ N)
    {U : Circuit N} (hu : Calibrated (capacity_room r hL c) (capacity_two hL c) hw U g
      (repeats L (degree c)) (digits (A+1) (a+degree c+2) L) (Real.exp (-(A+1)*L))) :
    estimate.{u} (digits (A+1) (a+degree c+2) L) hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C := by
  intro I k l h dual dist x p t hd hh hk hl' hx ht y j sample u as h₁ h₂ hu'
  refine apply_schedule (k:=k) (l:=l) (A:=A) (h:=h) hg hr dual dist x p t hL ha hl hD hC
    hd hh hk hl' hx ht y hA' (capacity r L c) u as _
    (penalty_nonneg _ _ _ (Real.exp_pos _).le)
    (group_accuracy (A:=A+1) (by linarith) ha hL hg hr hD)
    (groupCost (capacity_room r hL c) (capacity_two hL c) hw U (chosen_count hg) j dual y h₁ h₂ sample u) ?_
  intro v
  have e := expanded_groupCost_bound hu (chosen_count hg) j dual y h₁ h₂ hu' v
  rw [cutoff_exact] at e
  exact e

end FourierSchur.PulseCompact.Program.Expanded

end
end

-- Original Alphabet Active Keys Real
section

/-! Compare to the real-time ideal pulse while the physical clock contains only the selected dyadic sample. -/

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

theorem realLeft (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ H) (U : Circuit H)
    (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (s t : ℝ) (a : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y
    logicalLoss A₀ A₁ b a dual y (clockWord τ s) (f v) (f (guardedBlock k l op b t a v)) e V =
      PulseCompact.Program.groupCost hr hb h U hg a dual y hk hl s t v := by
  intro op f
  unfold PulseCompact.Program.groupCost
  rw [if_neg (by simp [hy])]
  unfold logicalLoss f
  have he := PulseSlot.Variable.sampleLeft_error A₀ A₁ (k:=k) (l:=l) (w:=w) (a:=a) hk (allGroups p)
    (PulseRoute.all_unique p) a rfl hr hb h U e V hf hg dual y s t v
  dsimp only at he ⊢
  with_reducible exact he

theorem realRight (hk : k ≤ K) (hl : l ≤ K) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ H) (U : Circuit H)
    (e : PulseSlot.rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (s t : ℝ) (a : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y
    logicalLoss A₁ A₀ b a dual y (clockWord τ s) (f v) (f (guardedBlock k l op b t a v)) e V =
      PulseCompact.Program.groupCost hr hb h U hg a dual y hk hl s t v := by
  intro op f
  unfold PulseCompact.Program.groupCost
  rw [if_pos hy]
  unfold logicalLoss f
  have he := PulseSlot.Variable.sampleRight_error A₀ A₁ (k:=k) (l:=l) (w:=w) (a:=a) hl (allGroups p)
    (PulseRoute.all_unique p) a rfl hr hb h U e V hf hg dual y s t v
  dsimp only at he ⊢
  with_reducible exact he

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Mix
section

/-! Summation over the live groups takes place after the full reference and design seed are included in the norm. -/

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

theorem match_error {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    {f : I → Fin n → E} {g' : I → Fin n → E'} (he : ∀ i z, ‖g' i z‖ = ‖f i z‖)
    (hf : CoherentBound f α) : CoherentBound g' α := by
  simp only [CoherentBound,he]
  exact hf

theorem mix (b q : ℕ) (v : Header (ticks c)) (F : Circuit (N+1))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E)
    (x : I → Fin n → E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      CoherentBound (fun j z =>
        grid A₀ A₁ b q N (allGroups p) v (f (groupProduct T l (x j z))) (atRow K K w b q c i F) -
        grid A₀ A₁ b q N (allGroups p) v (f (T i (groupProduct T l (x j z)))) []) ε)
    (is : List (Word p)) :
    CoherentBound (fun j z =>
      grid A₀ A₁ b q N (allGroups p) v (f (x j z))
        (PulseGrid.chain (fun i : Word p => atRow K K w b q c i F) is) -
      grid A₀ A₁ b q N (allGroups p) v (f (groupProduct T is (x j z))) []) (is.length*ε) := by
  induction is with
  | nil => simp [groupProduct,PulseGrid.chain,CoherentBound]
  | cons i l ih =>
    let V := atRow K K w b q c i F
    let W := PulseGrid.chain (fun i : Word p => atRow K K w b q c i F) l
    let y := fun j z => groupProduct T l (x j z)
    let Y := fun j z => grid A₀ A₁ b q N (allGroups p) v (f (y j z)) V
    rw [PulseGrid.chain,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine coherent_triangle (y:=Y) ?_ (h i l)
    refine match_error ?_ ih
    intro j z
    have e := suffix A₀ A₁ b q N (allGroups p) v (f (x j z)) (f (y j z)) W [] V
    rw [List.nil_append] at e
    exact e

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Blend
section

/-! Transport the accumulated routed error through the masked-word permutation and row-loader inverse. -/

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

def Credits (f : I → Fin n → ℝ) (ε : ℝ) :=
  Summable (fun i => ∑ z, (f i z)^2) ∧ Real.sqrt (∑' i, ∑ z, (f i z)^2) ≤ ε

theorem consume {E : Type*} [NormedAddCommGroup E] {f : I → Fin n → ℝ}
    {g : I → Fin n → E} (hf : Credits f α) (h : ∀ i z, ‖g i z‖ ≤ f i z) :
    CoherentBound g α := by
  have hp (i : I) : ∑ z, ‖g i z‖^2 ≤ ∑ z, (f i z)^2 :=
    Finset.sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (h i z) _
  have hs := Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hp hf.1
  exact ⟨hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum hp hf.1)).trans hf.2⟩

theorem restored_norm (V U : Circuit n) (i o : Space n) (d : ι → Space n) (f h : ι → ℂ)
    (hi : run V i = joint f d) (ho : run V o = joint h d) :
    ‖run (Interlock.close V U) i - o‖ = distance U d f h := by
  rw [Interlock.close,run_append,run_append,run_dagger,← LinearIsometryEquiv.norm_map
    (run V) (_-_),map_sub,LinearIsometryEquiv.apply_symm_apply,hi,ho]
  rfl

theorem of_grid {E : Type*} [NormedAddCommGroup E] {f : I → Fin n → ℝ}
    {g : I → Fin n → E} (h : ∀ i z, f i z = ‖g i z‖) (hg : CoherentBound g α) :
    Credits f α := by
  simp only [Credits, h]
  exact hg

theorem blend (side : Bool) (b q : ℕ) (F : Circuit (N+1)) (he : g = 2^p)
    (hg : 1 ≤ g) (i : Fin B) (y : Bits m) (z : Bits (B*span c))
    (a : Header c) (ha : read (Hot.rows B (span c)) z i = code a)
    (v : Header (ticks c)) (hw : lift a = v)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : E → GridAmplitudes k l p w (2*c)) (T : Word p → E ≃ₗᵢ[ℂ] E)
    (x : I → Fin n → E) (ε : ℝ)
    (h : ∀ i : Word p, ∀ l : List (Word p),
      CoherentBound (fun j z =>
        grid A₀ A₁ b q N (allGroups p) v (f (groupProduct T l (x j z))) (atRow K K w b q c i F) -
        grid A₀ A₁ b q N (allGroups p) v (f (T i (groupProduct T l (x j z)))) []) ε) :
    let R := route side K p w m b q c hg i F
    Credits (fun j t => distance R (places A₀ A₁ side b q N he y z)
      (scan (f (x j t))) (scan (f (groupProduct T Finset.univ.toList (x j t)))))
      (((2^p:ℕ):ℝ)*ε) := by
  intro R
  have hs := mix A₀ A₁ b q v F f T x ε h Finset.univ.toList
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at hs
  refine of_grid ?_ hs
  intro j t
  let X := f (x j t)
  let Y := f (groupProduct T Finset.univ.toList (x j t))
  have e := feed A₀ A₁ side b q F he hg i y z a ha X Y
  rw [hw] at e
  exact e.trans (measured A₀ A₁ b q (live p) v X Y F).1

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end

-- Original Alphabet Active Keys Charge
section

/-! A charge refers to the same computed time in every invocation on a given seed and reference. -/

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

def Charge (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (F : Circuit (N+1)) (h : RowMove.Matrix.inside K (2^w) b c ≤ RowMove.Matrix.extent K (2^w) b q c N)
    (dual : Bool) (u : PulseChoice) (sample t : ℝ)
    (x : I → Fin n → W k l (2^p) (2^w)) (ε : ℝ)
    (hk : k ≤ K) (hl : l ≤ K) : Prop :=
  let op := chosen (2^w) ⟨p,rfl⟩ dual u
  let T := guardedBlock k l op b t
  let h₀ := physical_room (cellOrder K (2^w) b c).symm h
  let U := logical (cellOrder K (2^w) b c) h (token coeff K (2^w) b q c F)
  ∀ i : Word p, ∀ l : List (Word p), Credits (fun j z =>
    PulseCompact.Program.groupCost hr hb h₀ U ⟨p,rfl⟩ i dual u hk hl sample t
      (groupProduct T l (x j z))) ε

end FourierSchur.OriginalAlphabet.ActiveKeys

end
end
