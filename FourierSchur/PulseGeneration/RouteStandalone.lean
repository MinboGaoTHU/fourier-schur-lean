import FourierSchur.AlphabetCircuits.SourceMachine
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.AlphabetCircuits.HotControl

-- Digital Pulse Edge TM Route Standalone
section

/-! A single Definition 2.1 program indexed by the ordinary binary dimensions alone. -/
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

open A2TM
namespace Standalone
open Echo.Explicit.Request (groups bound boundS boundU rank dim repeats depth positive)

def key (k l K p w b q d : ℕ) := Echo.Explicit.Request.name (2^p) K k l (2^w) b q d
def P (t : ℕ) := Nat.clog 2 (Echo.Explicit.Request.groups t)
def R (t : ℕ) := Nat.clog 2 (Echo.Explicit.Request.rank t)
def width (t : ℕ) := area (boundS t) (boundU t) (bound t) (P t) (R t) (Echo.Explicit.Request.repeats t)
  (Echo.Explicit.Request.depth t) (Echo.Explicit.Request.positive t)
def gates (t : ℕ) : Circuit (width t) :=
  execute (boundS t) (boundU t) (bound t) (P t) (R t) (Echo.Explicit.Request.repeats t) (Echo.Explicit.Request.depth t) (Echo.Explicit.Request.positive t)

theorem printed :
    Fast width ∧ Uniform parameters width gates ∧
    Uniform parameters width (fun t => dagger (gates t)) := by
  obtain ⟨hg,hK,hk,hl,hr,hb,hq,hd⟩ := Echo.Explicit.Request.fast
  have hp := Printer.clog.comp hg
  have hw := Printer.clog.comp hr
  exact generated (P:=P) (R:=R) hk hl hK (Printer.clog.binary.comp hg) (Printer.clog.binary.comp hr) (A2TMSqrt.power hp) (A2TMSqrt.power hw)
    hb positive hq (fun _ => Nat.succ_pos _) hd

theorem identifies (k l K : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (p : ℕ) :
    let t := key k l K p w b q d
    width t = area k l K p w q d hb ∧
    HEq (gates t) (execute k l K p w q d hb) ∧
    HEq (dagger (gates t)) (dagger (execute k l K p w q d hb)) := by
  intro t
  obtain ⟨eg,eK,ek,el,er,eb,eq,ed⟩ := Echo.Explicit.Request.parse
    (by positivity : 0 < 2^p) K k l (by positivity : 0 < 2^w) hr hq hd
  have ep : P t = p := by unfold P t key; rw [eg,Nat.clog_pow _ _ (by decide)]
  have ew : R t = w := by unfold R t key; rw [er,Nat.clog_pow _ _ (by decide)]
  have same {S T J X Y B Q D : ℕ} (h : 2 ≤ B) (e₁ : S = k) (e₂ : T = l) (e₃ : J = K)
      (e₄ : X = p) (e₅ : Y = w) (e₆ : B = b) (e₇ : Q = q) (e₈ : D = d) :
      area S T J X Y Q D h = area k l K p w q d hb ∧
      HEq (execute S T J X Y Q D h) (execute k l K p w q d hb) ∧
      HEq (dagger (execute S T J X Y Q D h)) (dagger (execute k l K p w q d hb)) := by
    subst S T J X Y B Q D
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  exact same (Echo.Explicit.Request.positive t) ek el eK ep ew eb eq ed

end Standalone

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Price
section

/-! Every routing, comparison, loading and uncomputation gate, apart from marked tensor gates. -/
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

open Binary.Requests (loader index)
def charge (k g K p w b q c : ℕ) :=
  let r := 2^w
  let d := 2^widthN (k+g)
  let u := 2^(w+1)
  2*(GroupFlat.circuit k g p w (b^2)).length +
    (2*(g*(face c+bytes r (2*c))) + g*(
      2*(RowMove.Loader.circuit K d u r b (2*c) (ticks c)).length +
      2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
      2*(loader coeff (index r b q c)).length + 2*head r c))

theorem length (k K p w b q c m : ℕ) (hg : 1 ≤ g) (F : Circuit (N+1)) :
    (dispatch k K p w b q c m hg F).length =
      charge k g K p w b q c + g*q*F.length := by
  unfold dispatch active charge
  rw [Window.count_gates,Cell.price,prepare,Fan.length,Nat.add_assoc,Nat.add_assoc]
  simp only [Nat.add_assoc]

theorem price (k l K p w q c : ℕ) (hb : 2 ≤ b) :
    let V := execute k l K p w q c hb
    let x := charge k (2^p) K p w b q c
    let y := 2^p*q*(Deploy.table hb c).length
    x+16*y ≤ V.length ∧ V.length ≤ x+30*y ∧ (dagger V).length = V.length := by
  intro V x y
  refine ⟨?_,?_,dagger_cost V⟩
  · unfold V execute x y
    rw [length,Nat.mul_left_comm 16]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Echo.Local.trigger_bound _).1) _
  · unfold V execute x y
    rw [length,Nat.mul_left_comm 30]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Echo.Local.trigger_bound _).2) _

end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Letters
section

/-! Physical basis-change letters on the consecutive low-to-high wires of the source. -/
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

abbrev alphabet (p w : ℕ) := Letter (2^p) (2^w)
def resize (p w : ℕ) : Fin (width (alphabet p w)) ≃ Fin (p+w+1) :=
  finCongr ((letter_width (g:=2^p) (r:=2^w) (b:=p) (t:=w) rfl rfl).trans (by omega))

def letter (p w : ℕ) (a : Bool) : Circuit (p+w+1) :=
  relabel (resize p w) (PulseGrid.letterCircuit rfl rfl a)

def atLetter (j : alphabet p w) : Bits (p+w+1) := BitCircuit.code j ∘ (resize p w).symm

theorem atLetter_read (x : Source p w k) (i : Fin k) :
    GridTensorCore.read (Hot.rows k (p+w+1)) (plain x) i = atLetter (x i) := by
  funext j
  have h := Unpack.at_axis (plain x) i j
  rw [Unpack.axis_plain] at h
  rw [atLetter,Function.comp_apply,LabelRankBits.code_fin]
  exact h.symm

theorem matrix (dual : Bool) (y : PulseChoice) (x z : alphabet p w) :
    run (letter p w y.2.1) (ket (atLetter x)) (atLetter z) =
      (chosen (2^w) ⟨p,rfl⟩ dual y).change.val z x := by
  have hx : ket (atLetter x) = transport (resize p w) (ket (BitCircuit.code x)) :=
    (transport_ket _ _).symm
  rw [letter,hx,run_relabel,transport_apply]
  have h : atLetter z ∘ resize p w = BitCircuit.code z := by
    funext j
    simp only [atLetter,Function.comp_apply,Equiv.symm_apply_apply]
  rw [h]
  exact letter_chosen (b:=p) (t:=w) rfl rfl dual y x z

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Bank
section

/-! Exact M₁ and M₂ on all active letters in consecutive source order. -/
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

def gates (k p w : ℕ) (a : Bool) : Circuit (raw k p w) :=
  PulseAddress.Bank.bank (fun _ : Fin k => letter p w a)

theorem count (k p w : ℕ) (a : Bool) :
    (gates k p w a).length = k * (if a then p else 1) := by
  have h : (letter p w a).length = if a then p else 1 := by
    rw [letter,relabel_length,letter_length]
  have ha := length_bank (fun _ : Fin k => letter p w a)
    (fun _ => ⟨h.ge,h.le⟩)
  exact le_antisymm ha.2 ha.1

theorem entry (dual : Bool) (y : PulseChoice) (x z : Source p w k) :
    run (gates k p w y.2.1) (ket (plain x)) (plain z) =
      powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val z x := by
  erw [← OriginalAlphabet.product_ket (Hot.rows k (p+w+1)) (plain x),
    gates,run_bank,state_at]
  simp only [atLetter_read,matrix dual y,powerMatrix,Matrix.of_apply,Branching.tensorPower]

theorem plain_inj : Function.Injective (@plain k p w) :=
  Function.LeftInverse.injective (g:=axis k p w) Unpack.axis_plain

theorem apply_ket (dual : Bool) (y : PulseChoice) (x : Source p w k) :
    run (gates k p w y.2.1) (ket (plain x)) =
      ∑ z : Source p w k,
        powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val z x • ket (plain z) := by
  apply PiLp.ext
  intro v
  obtain ⟨z,rfl⟩ : ∃ z : Source p w k, plain z = v :=
    ⟨axis k p w v,Unpack.plain_axis v⟩
  rw [entry dual y,BinaryQFT.sum_at]
  simp only [PiLp.smul_apply,smul_eq_mul,ket]
  simp [plain_inj.eq_iff]

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Front
section

/-! A source starts with its original binary letters followed by clean workspace. Group labels are synthesized internally. -/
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

def front (k p w s g B n : ℕ) (a : Bool) :=
  beside s (widen (lower_bound k g p w B n) (gates k p w a))

def exterior (k p w B n : ℕ) (x : Source p w k) (z : Space s) :=
  attach z (ReachPad (lower_bound k (2^p) p w B n) (ket (plain x)))

theorem front_apply (dual : Bool) (y : PulseChoice) (B n : ℕ) (x : Source p w k) (z : Space s) :
    run (front k p w s (2^p) B n y.2.1) (exterior k p w B n x z) =
      ∑ u : Source p w k,
        powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val u x • exterior k p w B n u z := by
  unfold front exterior
  rw [Bridge.last,widen_run,apply_ket dual y,map_sum]
  simp only [map_smul]
  rw [Reassemble.distribute]

theorem simple (B n : ℕ) (x : Source p w k) (z : Space s) :
    Unpack.change s k (2^p) p w B n (Window.input n B (allGroups p) x z) =
      exterior k p w B n x z :=
  Unpack.on_state (m:=2^p) rfl x z B n

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Pair
section

/-! Acting on the active word commutes with retaining arbitrary spectator registers. -/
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

def paired (B n : ℕ) (z : Source p w l → Space s) (X : PairWords k l (2^p) (2^w) → ℂ) :=
  ∑ x : PairWords k l (2^p) (2^w), X x • exterior k p w B n x.1 (z x.2)

def twist (dual : Bool) (y : PulseChoice) (X : PairWords k l (2^p) (2^w) → ℂ) :
    PairWords k l (2^p) (2^w) → ℂ :=
  fun x => ∑ j : Source p w k,
    powerMatrix k (chosen (2^w) ⟨p,rfl⟩ dual y).change.val x.1 j * X (j,x.2)

theorem rotated (dual : Bool) (y : PulseChoice) (B n : ℕ) (z : Source p w l → Space s)
    (X : PairWords k l (2^p) (2^w) → ℂ) :
    run (front k p w s (2^p) B n y.2.1) (paired B n z X) = paired B n z
      (twist (p:=p) (w:=w) (k:=k) (l:=l) dual y X) := by
  unfold paired
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  simp only [map_smul,front_apply dual y,Finset.smul_sum,smul_smul,twist,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Ma Basis
section

/-! The same real letter matrices serve primal and dual words in both orientations. -/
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

theorem twist_left (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (v : States k l (2^p) (2^w)) :
    twist (k:=k) (l:=l) (p:=p) (w:=w) dual y v.val =
      (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v).val := by
  let op := chosen (2^w) ⟨p,rfl⟩ dual y
  have hw : op.which = false := hy
  unfold op at hw
  simp only [routeBasis,hw,Bool.false_eq_true,if_false]
  funext ⟨x,z⟩
  change _ = HaarPair.changeLeft op.change.val (HaarPair.changeRight 1 v.val) (x,z)
  rw [OriginalAlphabet.left_apply]
  simp only [OriginalAlphabet.right_apply,powerMatrix_one,Matrix.one_apply,ite_mul,
    zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem real_second (p w : ℕ) (dual : Bool) (y : PulseChoice) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    HaarPair.secondUnitary op.change op.dual = op.change.val := by
  intro op
  unfold HaarPair.secondUnitary
  split
  · ext i j
    rw [Haar.bar_eq]
    exact PulseGrid.chosen_real ⟨p,rfl⟩ dual y j i
  · rfl

theorem twist_right (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (v : States k l (2^p) (2^w)) :
    twist (k:=l) (l:=k) (p:=p) (w:=w) dual y (fun x => v.val x.swap) =
      fun x => (routeBasis k l (chosen (2^w) ⟨p,rfl⟩ dual y) v).val x.swap := by
  let op := chosen (2^w) ⟨p,rfl⟩ dual y
  have hw : op.which = true := hy
  unfold op at hw
  have hs : HaarPair.secondUnitary op.change op.dual = op.change.val := real_second p w dual y
  unfold op at hs
  simp only [routeBasis,hw,if_true,hs]
  funext ⟨x,z⟩
  change _ = HaarPair.changeLeft 1 (HaarPair.changeRight op.change.val v.val) (z,x)
  rw [OriginalAlphabet.left_apply]
  simp only [powerMatrix_one,Matrix.one_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,OriginalAlphabet.right_apply]
  rfl

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Source
section

/-! Unchanged binary source and ordered coordinate matrix with clean routing workspace. -/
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

abbrev lead (l p w c : ℕ) := prefixSize (side l p w) (2^p) (2^w) c
abbrev tail (k K p w b q c N : ℕ) := 2^p*spanAt k (2^p) K w b q c N

def basisGates (k l K p w b q c N : ℕ) (a : Bool) :=
  front k p w (lead l p w c) (2^p) (b^2) (tail k K p w b q c N) a

def input (K b q N : ℕ) (v : Header (ticks c)) (X : GridAmplitudes k l p w (2*c)) :=
  ∑ z, paired (k:=k) (p:=p) (w:=w) (l:=l) (b^2) (tail k K p w b q c N)
    (fun y : Source p w l => start (BitCircuit.code y) v (samples z)) (X z)

def changed (k l K p w b q c N : ℕ) :=
  Unpack.change (lead l p w c) k (2^p) p w (b^2) (tail k K p w b q c N)

theorem entry_state (K b q N : ℕ) (v : Header (ticks c))
    (X : GridAmplitudes k l p w (2*c)) :
    changed k l K p w b q c N (super K b q N v X) = input K b q N v X := by
  unfold input changed super paired source
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul,simple]

theorem init (K b q N : ℕ) (dual : Bool) (y : PulseChoice)
    (v : Header (ticks c)) (X : GridAmplitudes k l p w (2*c)) :
    run (basisGates k l K p w b q c N y.2.1) (input K b q N v X) =
      input K b q N v
        (fun z => twist (k:=k) (l:=l) (p:=p) (w:=w) dual y (X z)) := by
  unfold input basisGates
  rw [map_sum]
  exact Finset.sum_congr rfl fun z _ => rotated dual y _ _ _ _

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Load
section

/-! Start in the specified coordinate representation with both physical words untouched. -/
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

def dataLeft (κ : ℕ) (momentum : Bool) (v : W k l (2^p) (2^w)) :
    GridAmplitudes k l p w κ :=
  fun z ij => (average (basisMap k l (2^p) (2^w) momentum v) z).val ij

theorem loadLeft (K b q c N : ℕ) (dual : Bool) (y : PulseChoice) (hy : y.1 = false)
    (u : Header (ticks c)) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let X := dataLeft (2*c) op.momentum v
    let Y := wavesLeft (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y v
    run (basisGates k l K p w b q c N y.2.1) (input K b q N u X) = input K b q N u Y := by
  intro op X Y
  rw [init K b q N dual y]
  apply congrArg (input K b q N u)
  funext z
  exact twist_left dual y hy (average (basisMap k l (2^p) (2^w) op.momentum v) z)

def dataRight (κ : ℕ) (momentum : Bool) (v : W k l (2^p) (2^w)) :
    GridAmplitudes l k p w κ :=
  fun z ij => (average (basisMap k l (2^p) (2^w) momentum v) z).val ij.swap

theorem loadRight (K b q c N : ℕ) (dual : Bool) (y : PulseChoice) (hy : y.1 = true)
    (u : Header (ticks c)) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let X := dataRight (2*c) op.momentum v
    let Y := wavesRight (k:=k) (l:=l) (w:=w) (2*c) ⟨p,rfl⟩ dual y v
    run (basisGates l k K p w b q c N y.2.1) (input K b q N u X) = input K b q N u Y := by
  intro op X Y
  rw [init K b q N dual y]
  apply congrArg (input K b q N u)
  funext z
  exact twist_right dual y hy (average (basisMap k l (2^p) (2^w) op.momentum v) z)

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Preserved
section

/-! Physical basis, label creation and their uncomputation preserve both comparison errors. -/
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

def conjugate (k l K p w b q c N : ℕ) (a : Bool)
    (U : Circuit (widthAt k (2^p) K p w b q c (side l p w) N)) :=
  let B := basisGates k l K p w b q c N a
  B ++ Unpack.shell (lead l p w c) k (2^p) p w (b^2) (tail k K p w b q c N) U ++ dagger B

theorem preserved {a : Bool} (U : Circuit (widthAt k (2^p) K p w b q c (side l p w) N))
    (v : Header (ticks c)) (X Y S T : GridAmplitudes k l p w (2*c))
    (hX : run (basisGates k l K p w b q c N a) (input K b q N v X) = input K b q N v S)
    (hY : run (basisGates k l K p w b q c N a) (input K b q N v Y) = input K b q N v T) :
    let V := conjugate k l K p w b q c N a U
    let x := input K b q N v X
    let y := input K b q N v Y
    let D := ‖run U (super K b q N v S) - super K b q N v T‖
    ‖run V x - y‖ = D ∧ ‖run (dagger V) y - x‖ = D := by
  intro V x y D
  have hm := (Unpack.same_error U (super K b q N v S) (super K b q N v T)).1
  have h : ‖run V x - y‖ = D := by
    let B := basisGates k l K p w b q c N a
    rw [← LinearIsometryEquiv.norm_map (run B) (_-_),map_sub]
    unfold V conjugate x y B
    rw [run_append,run_append,hX,hY,run_dagger,LinearIsometryEquiv.apply_symm_apply,
      ← entry_state,← entry_state]
    unfold changed D
    with_reducible exact hm
  exact ⟨h,(PulseGrid.adjoint_error V x y).trans h⟩

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Pulse Left
section

/-! Algorithm 7.2 on the original active left word. All routing registers are initialized to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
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

def pulse (k l K p w q d : ℕ) (hb : 2 ≤ b) (a : Bool) : Circuit (area k l K p w q d hb) :=
  conjugate k l K p w b q d (extra hb d) a (execute k l K p w q d hb)

theorem pulseLeft (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (ht : |t| ≤ 1)
    (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y)
      q (Deploy.fractionAt (Arithmetic.digits A C L)) t v) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := dataLeft (k:=k) (l:=l) (p:=p) (w:=w) (2*d) op.momentum
    let V := pulse k l K p w q d hb y.2.1
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := input K b q (extra hb d) E (f v)
    let z := input K b q (extra hb d) E (f ((op.groupH k l).U t v))
    let ε := ‖v‖ * (((2^p:ℕ):ℝ) * Real.exp (-A*L))
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by
  intro d op f V E x z ε
  have hi := executeLeft hk hl hK hr hb hq hA hc hL hu he hq' dual y hy ht v hv
  have hX := loadLeft K b q d (extra hb d) dual y hy E v
  have hY := loadLeft K b q d (extra hb d) dual y hy E ((op.groupH k l).U t v)
  dsimp only at hX hY
  have hm := preserved (execute k l K p w q d hb) E _ _ _ _ hX hY
  dsimp only at hi hm
  unfold V pulse
  with_reducible exact ⟨hm.1.trans_le hi.1,hm.2.trans_le hi.1⟩

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Pulse Right
section

/-! Algorithm 7.2 on the original active right word. All routing registers are initialized to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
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

theorem pulseRight (hk : k ≤ K) (hl : l ≤ K) (hK : 0 < K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ C) (hL : 1 ≤ L)
    (hu : 7*((A+2+4*C+2)/Real.log 2 + 4) ≤ L)
    (he : (b:ℝ) ≤ Real.exp (C*L)) (hq' : (q:ℝ) ≤ Real.exp (C*L))
    (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (ht : |t| ≤ 1)
    (v : W k l (2^p) (2^w))
    (hv : Promise k l hr (chosen (2^w) ⟨p,rfl⟩ dual y)
      q (Deploy.fractionAt (Arithmetic.digits A C L)) t v) :
    let d := Arithmetic.digits A C L
    let op := chosen (2^w) ⟨p,rfl⟩ dual y
    let f := dataRight (k:=k) (l:=l) (p:=p) (w:=w) (2*d) op.momentum
    let V := pulse l k K p w q d hb y.2.1
    let E := PulseSlot.header dual y (clockWord (ticks d) t)
    let x := input K b q (extra hb d) E (f v)
    let z := input K b q (extra hb d) E (f ((op.groupH k l).U t v))
    let ε := ‖v‖ * (((2^p:ℕ):ℝ) * Real.exp (-A*L))
    ‖run V x - z‖ ≤ ε ∧ ‖run (dagger V) z - x‖ ≤ ε := by
  intro d op f V E x z ε
  have hi := executeRight hk hl hK hr hb hq hA hc hL hu he hq' dual y hy ht v hv
  have hX := loadRight K b q d (extra hb d) dual y hy E v
  have hY := loadRight K b q d (extra hb d) dual y hy E ((op.groupH k l).U t v)
  dsimp only at hX hY
  have hm := preserved (execute l k K p w q d hb) E _ _ _ _ hX hY
  dsimp only at hi hm
  unfold V pulse
  with_reducible exact ⟨hm.1.trans_le hi.1,hm.2.trans_le hi.1⟩

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Print Matrix
section

/-! Binary precision printers of the one- and two-wire matrices in the physical basis changes. -/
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

namespace Print
open A2TM BinaryQFT
open SmallUniform (Printed)
open SmallEraseTM (Printable printable_exact matrix_printer hadamard_entry recordOne recordTwo Stream)

def control : UnitaryOn 2 :=
  multiplex (flat 1 1) (fun s => if s 0 then hadamard else LinearIsometryEquiv.refl _ _)

theorem at_control (s t x y : Bits 1) :
    Model.Generation.entry 2 control (Control.pack (flat 1 1) s x) (Control.pack (flat 1 1) t y) =
      if s = t then
        if s 0 then Model.Generation.entry 1 hadamard x y else if x = y then 1 else 0
      else 0 := by
  change control (ket (Control.pack (flat 1 1) t y)) (Control.pack (flat 1 1) s x) = _
  rw [← split_pack,control,multiplex_block,GridFlagAux.split_ket]
  by_cases h : s = t
  · rw [if_pos h,if_pos h]
    split
    · rfl
    · simp [ket]
  · rw [if_neg h,if_neg h,map_zero]; rfl

theorem controlled : Printed control := by
  apply matrix_printer (fun _ => control) (Small.of_fast (fast_id (α:=Ix)))
  intro u v
  obtain ⟨s,x,rfl⟩ := GridFlagAux.pack_surj (flat 1 1) u
  obtain ⟨t,y,rfl⟩ := GridFlagAux.pack_surj (flat 1 1) v
  rw [at_control]
  have h₀ := @printable_exact Ix _ _ Exact.zero
  have h₁ := @printable_exact Ix _ _ Exact.one
  split_ifs
  · obtain ⟨a,rfl⟩ := bitEquiv.surjective x
    obtain ⟨b,rfl⟩ := bitEquiv.surjective y
    change Printable (fun _ : Ix => (Model.Generation.entry 1 hadamard (oneBit a) (oneBit b)).re) ∧
      Printable (fun _ : Ix => (Model.Generation.entry 1 hadamard (oneBit a) (oneBit b)).im)
    have hc := @Printable.divide Ix _ _ _
      (@Printable.sqrt Ix _ _ (@printable_exact Ix _ _ Exact.two)) Exact.two (fun _ => by norm_num)
    simp only [hadamard_entry,Complex.ofReal_re,Complex.ofReal_im]
    split
    · exact ⟨@Printable.neg Ix _ _ hc,h₀⟩
    · exact ⟨hc,h₀⟩
  · exact ⟨h₁,h₀⟩
  · exact ⟨h₀,h₀⟩
  · exact ⟨h₀,h₀⟩

theorem flipped : Printed Flip.bitFlip := SmallUniform.print_perm _

end Print

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Print Wires
section

/-! The two printed wires of a marked Hadamard have offsets w+j and w+p within each consecutive letter. -/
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

namespace Print
open A2TM BinaryQFT
open SmallUniform (Printed)
open SmallEraseTM (Printable printable_exact matrix_printer hadamard_entry recordOne recordTwo Stream)

open PulseRoutePlace (onGate)
open Hot (bankLayout rows_at)
open PulseGrid (highLayout)

def maskAt (j : Fin p) := promote (nest (flat p 1) (localLayout (oneWire j))) (last _)

theorem targetAt (j : Fin p) : (maskAt j (.inl 0)).val = j.val := by
  have h : maskAt j (.inl (flat 1 1 (.inl 0))) = flat p 1 (.inl j) := by
    have ha : maskAt j (.inl (flat 1 1 (.inl 0))) =
        nest (flat p 1) (localLayout (oneWire j)) (.inl 0) := by
      simp [maskAt,promote,flat]
    rw [ha]
    change flat p 1 (.inl (localLayout (oneWire j) (.inl 0))) = _
    rw [layout_active]
    rfl
  exact congrArg Fin.val h

theorem flagAt (j : Fin p) : (maskAt j (.inl 1)).val = p := by
  have h : maskAt j (.inl (flat 1 1 (.inr 0))) = flat p 1 (.inr 0) := by
    simp [maskAt,promote,nest,flat,last]
  exact congrArg Fin.val h

def top (p w : ℕ) : Layout (width (alphabet p w)) (p+1) w :=
  highLayout (letter_width (b:=p) (t:=w) rfl rfl)

theorem topAt (p w : ℕ) (j : Fin (p+1)) : (resize p w (top p w (.inl j))).val = w+j.val := rfl

def pin (p w : ℕ) (i : Fin k) (g : Gate (p+1)) : Gate (raw k p w) :=
  placeGate (bankLayout (Hot.rows k (p+w+1)) i)
    (onGate (resize p w) (placeGate (top p w) g))

theorem pin_wire (p w : ℕ) (i : Fin k) (g : Gate (p+1)) (j : Fin g.active) :
    ((pin p w i g).wires (.inl j)).val = w+(g.wires (.inl j)).val+(p+w+1)*i.val := by
  change (bankLayout (Hot.rows k (p+w+1)) i
    (.inl (resize p w (top p w (.inl (g.wires (.inl j))))))).val = _
  rw [rows_at,topAt]

end Print

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Print Gate
section

/-! Matrix accuracy and exact consecutive wire headers for each record. -/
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

namespace Print
open A2TM BinaryQFT
open SmallUniform (Printed)
open SmallEraseTM (Printable printable_exact matrix_printer hadamard_entry recordOne recordTwo Stream)

open PulseRoutePlace (onGate)
open Hot (bankLayout rows_at)
open PulseGrid (highLayout)

structure Tables where
  X : Ix → Numerators 1
  M : Ix → Numerators 2
  fx : Fast X
  fm : Fast M
  ax : ∀ z, Accurate Flip.bitFlip (X z) z.val
  am : ∀ z, Accurate control (M z) z.val

theorem tables : Nonempty Tables := by
  obtain ⟨X,fx,hx⟩ := flipped
  obtain ⟨M,fm,hm⟩ := controlled
  exact ⟨X,M,fx,fm,hx,hm⟩

def cond (i : Fin p) : Gate (p+1) := placeGate (maskAt i)
  ⟨2,Or.inr rfl,0,Equiv.sumEmpty (Fin 2) (Fin 0),control⟩
def swap (p : ℕ) := placeGate (Control.last p) Flip.gate

def command (T : Tables) (p w i j d : ℕ) :=
  recordTwo (w+j+(p+w+1)*i) (w+p+(p+w+1)*i) (T.M ⟨d⟩)

theorem describes (T : Tables) (i : Fin k) (j : Fin p) (w d : ℕ) :
    Describes d (pin p w i (cond j)) (command T p w i.val j.val d) := by
  let g := pin p w i (cond j)
  have hw₀ : TMParse.wire g 0 = w+j.val+(p+w+1)*i.val := by
    refine (pin_wire p w i (cond j) (0 : Fin 2)).trans ?_
    change w+(maskAt j (.inl 0)).val+_ = _
    rw [targetAt]
  have hw₁ : TMParse.wire g 1 = w+p+(p+w+1)*i.val := by
    refine (pin_wire p w i (cond j) (1 : Fin 2)).trans ?_
    change w+(maskAt j (.inl 1)).val+_ = _
    rw [flagAt]
  refine ⟨_,T.am ⟨d⟩,?_⟩
  refine Eq.trans ?_ (TMMatrix.record_eq g (T.M ⟨d⟩)).symm
  rw [TMParse.two_heading g rfl,hw₀,hw₁]
  rfl

theorem one (T : Tables) (i : Fin k) (p w d : ℕ) :
    Describes d (pin p w i (swap p)) (recordOne (w+p+(p+w+1)*i.val) (T.X ⟨d⟩)) := by
  let g := pin p w i (swap p)
  have hw : TMParse.wire g 0 = w+p+(p+w+1)*i.val := by
    refine (pin_wire p w i (swap p) (0 : Fin 1)).trans ?_
    rfl
  refine ⟨_,T.ax ⟨d⟩,?_⟩
  refine Eq.trans ?_ (TMMatrix.record_eq g (T.X ⟨d⟩)).symm
  rw [(TMParse.one_heading g rfl).1,hw]
  rfl

end Print

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Print Tape
section

/-! Reverse bit order within a marked row and forward physical letter order across rows. -/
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

namespace Print
open A2TM BinaryQFT
open SmallUniform (Printed)
open SmallEraseTM (Printable printable_exact matrix_printer hadamard_entry recordOne recordTwo Stream)

open PulseRoutePlace (onGate)
open Hot (bankLayout rows_at)
open PulseGrid (highLayout)

def row (T : Tables) (p w i d : ℕ) (a : Bool) :=
  if a then (List.range p).flatMap (fun j => command T p w i (p-1-j) d)
  else recordOne (w+p+(p+w+1)*i) (T.X ⟨d⟩)

def tape (T : Tables) (k p w d : ℕ) (a : Bool) :=
  (List.range k).flatMap (fun i => row T p w i d a)

theorem printed_list (i : Fin k) (w : ℕ) (l : List (Fin p)) :
    (PulseGrid.conditionList l).map (pin p w i) =
      l.reverse.flatMap (fun j => [pin p w i (cond j)]) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [PulseGrid.conditionList,List.map_append,ih,List.reverse_cons,
      List.flatMap_append,List.flatMap_singleton]
    rfl

theorem printed_row (T : Tables) (p w d : ℕ) (a : Bool) (i : Fin k) :
    Stream d (place (bankLayout (Hot.rows k (p+w+1)) i) (letter p w a))
      (row T p w i.val d a) := by
  unfold letter PulseGrid.letterCircuit PulseRoutePlace.relabel place
  rw [List.map_map,List.map_map]
  change Stream d ((PulseGrid.setChange p a).map (pin p w i)) _
  cases a
  · exact Stream.single (one T i p w d)
  · rw [PulseGrid.setChange,if_pos rfl,printed_list]
    exact Hot.stream_reverse (fun j : Fin p => [pin p w i (cond j)])
      (fun j => command T p w i.val j d) (fun j => Stream.single (describes T i j w d))

theorem printed (T : Tables) (k p w d : ℕ) (a : Bool) :
    Stream d (gates k p w a) (tape T k p w d a) :=
  Hot.stream_range (fun i : Fin k => place (bankLayout (Hot.rows k (p+w+1)) i) (letter p w a))
    (fun i => row T p w i d a) (printed_row T p w d a)

end Print

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Print Fast
section

/-! Printing basis changes with binary register offsets and output-sensitive loop counters. -/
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

namespace Print
open A2TM BinaryQFT
open SmallUniform (Printed)
open SmallEraseTM (Printable printable_exact matrix_printer hadamard_entry recordOne recordTwo Stream)

open PulseRoutePlace (onGate)
open Hot (bankLayout rows_at)
open PulseGrid (highLayout)

open SmallEraseTM (fast_range fast_recordOne fast_recordTwo)
open SmallUniform (unary_budget binary_k)
open EffectiveLibraryInteger (tuple)
open TMPlaceCore (fast_unsigned)
variable {α : Type} [EffectiveLibraryBits.Data α] {L' P R D I : α → ℕ}

theorem fast_one (T : Tables) (hp : Fast P) (hw : Fast R) (hi : Fast I) (hd : Small D) :
    Fast (fun z => row T (P z) (R z) (I z) (D z) false) :=
  fast_recordOne (fadd (fadd hw hp) (fmul (fadd (fadd hp hw) (fast_const 1)) hi))
    (T.fx.comp hd)

theorem fast_many (T : Tables) (hp : Small P) (hw : Fast R) (hi : Fast I) (hd : Small D) :
    Fast (fun z => row T (P z) (R z) (I z) (D z) true) := by
  apply fast_range hp (fun z j => command T (P z) (R z) (I z) (P z-1-j) (D z))
  have h := fast_id (α:=α × Ix)
  have h₀ := hp.comp h.fst
  have hj := (h₀.sub (Small.const 1)).sub (Small.of_fast h.snd)
  have h₁ := hw.comp h.fst
  have ho := fmul (fadd (fadd h₀.binary h₁) (fast_const 1)) (hi.comp h.fst)
  exact fast_recordTwo (fadd (fadd h₁ hj.binary) ho) (fadd (fadd h₁ h₀.binary) ho)
    (T.fm.comp (hd.comp h.fst))

def emit (T : Tables) (k p w d r : ℕ) (a : Bool) :=
  if a then tape T k r w d true else tape T k p w d false

theorem fast_emit (T : Tables) (hk : Small L') (hp : Fast P) (hw : Fast R) (hd : Small D)
    (hi : Small I) {a : α → Bool} (ha : Fast a) :
    Fast (fun z => emit T (L' z) (P z) (R z) (D z) (I z) (a z)) := by
  have h := fast_id (α:=α × Ix)
  have hx := (Small.of_fast h.snd).binary
  exact ha.branch
    (fast_range hk (fun z i => row T (I z) (R z) i (D z) true)
      (fast_many T (hi.comp h.fst) (hw.comp h.fst) hx (hd.comp h.fst)))
    (fast_range hk (fun z i => row T (P z) (R z) i (D z) false)
      (fast_one T (hp.comp h.fst) (hw.comp h.fst) hx (hd.comp h.fst)))

end Print

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Print Cap
section

/-! Zero-length registers and one-group degeneracies require no unary expansion of binary parameters. -/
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

namespace Print
open A2TM BinaryQFT
open SmallUniform (Printed)
open SmallEraseTM (Printable printable_exact matrix_printer hadamard_entry recordOne recordTwo Stream)

open PulseRoutePlace (onGate)
open Hot (bankLayout rows_at)
open PulseGrid (highLayout)

open SmallEraseTM (fast_range fast_recordOne fast_recordTwo)
open SmallUniform (unary_budget binary_k)
open EffectiveLibraryInteger (tuple)
open TMPlaceCore (fast_unsigned)
variable {S P R : ℕ → ℕ} {A₀ : ℕ → Bool}

def steps (k p : ℕ) (a : Bool) := k*(if a then p else 1)
def limit (k p : ℕ) (a : Bool) := min k (steps k p a)
def bits (k p : ℕ) (a : Bool) := min p (steps k p a)

theorem cap (T : Tables) (k p w d : ℕ) (a : Bool) :
    Stream d (gates k p w a)
      (emit T (limit k p a) p w d (bits k p a) a) := by
  by_cases hz : steps k p a = 0
  · have he := List.eq_nil_of_length_eq_zero ((count k p w a).trans hz)
    rw [he]
    cases a <;> simp only [emit,limit,hz,Nat.min_zero,tape,List.range_zero,List.flatMap_nil,
      Bool.false_eq_true,if_true,if_false] <;> exact Stream.empty _ _
  have hk : k ≤ steps k p a := Nat.le_mul_of_pos_right _ (by
    by_contra! h; apply hz; rw [steps,Nat.eq_zero_of_le_zero h,mul_zero])
  rw [limit,min_eq_left hk,emit]
  cases a
  · exact printed T k p w d false
  · have hp : p ≤ steps k p true := Nat.le_mul_of_pos_left _ (by
      by_contra! h; exact hz (by simp [steps,Nat.eq_zero_of_le_zero h]))
    rw [bits,min_eq_left hp]
    exact printed T k p w d true

theorem capped (hk : Fast S) (hp : Fast P) (ha : Fast A₀) :
    Fast (fun z => limit (S z) (P z) (A₀ z)) ∧ Fast (fun z => bits (S z) (P z) (A₀ z)) := by
  have h := fmul hk (ha.branch hp (fast_const 1))
  exact ⟨SmallUniform.min_fast.comp (hk.pair h),SmallUniform.min_fast.comp (hp.pair h)⟩

abbrev Item := Ix × ℕ × ℕ × Ix × Ix × Bool
def text (T : Tables) (x : Item) :=
  emit T x.1.val x.2.1 x.2.2.1 x.2.2.2.1.val x.2.2.2.2.1.val x.2.2.2.2.2

theorem quick (T : Tables) : Fast (text T) := by
  have h := fast_id (α:=Item)
  exact fast_emit T (Small.of_fast h.fst) h.snd.fst h.snd.snd.fst (Small.of_fast h.snd.snd.snd.fst)
    (Small.of_fast h.snd.snd.snd.snd.fst) h.snd.snd.snd.snd.snd

end Print

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Print Machine
section

/-! Uniform TM2 generation for all word lengths, group counts and choices of physical basis, including empty circuits. -/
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

namespace Print
open A2TM BinaryQFT
open SmallUniform (Printed)
open SmallEraseTM (Printable printable_exact matrix_printer hadamard_entry recordOne recordTwo Stream)

open PulseRoutePlace (onGate)
open Hot (bankLayout rows_at)
open PulseGrid (highLayout)

open SmallEraseTM (fast_range fast_recordOne fast_recordTwo)
open SmallUniform (unary_budget binary_k)
open EffectiveLibraryInteger (tuple)
open TMPlaceCore (fast_unsigned)
variable {S P R : ℕ → ℕ} {A₀ : ℕ → Bool}

def item (S P R : ℕ → ℕ) (A₀ : ℕ → Bool) (q : ℕ × ℕ) : Item :=
  (⟨limit (S q.1) (P q.1) (A₀ q.1)⟩,P q.1,R q.1,⟨q.2⟩,
    ⟨bits (S q.1) (P q.1) (A₀ q.1)⟩,A₀ q.1)

theorem uniform (hk : Fast S) (hp : Fast P) (hw : Fast R) (ha : Fast A₀) :
    Uniform parameters (fun z => raw (S z) (P z) (R z))
      (fun z => gates (S z) (P z) (R z) (A₀ z)) := by
  obtain ⟨T⟩ := tables
  let U := fun z => gates (S z) (P z) (R z) (A₀ z)
  obtain ⟨hk',hp'⟩ := capped hk hp ha
  have ht := binary_k U
  have h₁ := unary_budget U hk' (fun z => by
    rw [show (U z).length = steps (S z) (P z) (A₀ z) from count _ _ _ _]
    exact min_le_right _ _)
  have h₂ := unary_budget U hp' (fun z => by
    rw [show (U z).length = steps (S z) (P z) (A₀ z) from count _ _ _ _]
    exact min_le_right _ _)
  have h₃ := (fast_id (α:=Ix × Ix)).snd.apply (u:=SmallEraseTM.input) (SmallEraseTM.parse U)
  have hi : Writes (EffectiveLibraryTime.charge parameters U) (query parameters)
      (fun q => EffectiveLibraryBits.code (item S P R A₀ q)) :=
    tuple h₁ (tuple (hp.apply (u:=Prod.fst) ht)
      (tuple (hw.apply (u:=Prod.fst) ht) (tuple h₃ (tuple h₂ (ha.apply (u:=Prod.fst) ht)))))
  have hsize := (fast_unsigned.comp (fmul hk (fadd (fadd hp hw) (fast_const 1)))).apply
    (u:=Prod.fst) ht
  apply (uniform_iff parameters U).mpr
  refine ⟨_,hsize.append ((quick T).apply (u:=item S P R A₀) hi),?_⟩
  intro q
  obtain ⟨s,hs,he⟩ := cap T (S q.1) (P q.1) (R q.1) q.2 (A₀ q.1)
  exact ⟨s,hs,congrArg (fun r => unsigned (raw (S q.1) (P q.1) (R q.1)) ++ r) he⟩

end Print

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
