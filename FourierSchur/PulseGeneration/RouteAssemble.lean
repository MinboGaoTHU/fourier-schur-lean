import FourierSchur.PulseGeneration.RouteStandalone
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.AlphabetCircuits.GridRequestTM

-- Digital Pulse Edge TM Route Assemble
section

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
      Uniform parameters width (fun z => dagger (V z)) := by
  have hm := fadd (GroupFlat.room_fast hk hg hp hw hb) hn
  have hf := RowMove.beside_uniform hs hm (widen_uniform (Print.uniform hk hp hw ha) hm
    (fun z => lower_bound (S z) (G' z) (P z) (R z) (B' z) (N' z)))
  have hx := (Unpack.shell_uniform hs hk hg hp hw hb hn h hu).2.1
  have hv := TMAdjoint.uniform_append (TMAdjoint.uniform_append hf hx)
    (TMAdjoint.uniform_dagger hf)
  exact ⟨fadd hs hm,hv,TMAdjoint.uniform_dagger hv⟩

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Generated
section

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
      Uniform parameters width (fun z => dagger (V z)) := by
  have hs := (shared (side_fast hl hp hw) hg (fun _ => live _) hr hd).2.1
  obtain ⟨hj,hf,_⟩ := Deploy.raw_uniform hb hB hd
  have h₁ : Fast (fun z => Nat.clog 2 (2^widthN (S z+2^P z))) := by
    simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact RankScan.width_fast (fadd hk hg)
  have h₂ : Fast (fun z => Nat.clog 2 (2^(R z+1))) := by
    simp only [Nat.clog_pow _ _ (by decide : 1 < 2)]
    exact fadd hw (fast_const 1)
  have hn := Cell.width_fast coeff_fast hK h₁ h₂ hr hB hd (fadd hj hj) hq hq₁
    (Echo.Local.uniform_trigger hf)
  have hB₂ : Fast (fun z => B' z^2) := by simp only [sq]; exact fmul hB hB
  have hv := (generated hk hl hK hp hw hg hr hB hb hq hq₁ hd).2.1
  exact compiled hs hk hg hp hw hB₂ (fmul hg hn) ha (fun _ => live _) hv

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Binary
section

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
      Uniform parameters width (fun z => dagger (program z)) := by
  obtain ⟨hg,hK,hk,hl,hr,hb,hq,hd⟩ := Echo.Explicit.Request.fast
  have ht := TMPair.unpair.fst
  have hp := Printer.clog.comp (hg.comp ht)
  have hw := Printer.clog.comp (hr.comp ht)
  have ha : Fast select := EffectiveLibraryBinary.nat_eq.comp
    (TMPair.unpair.snd.pair (fast_const 1))
  exact uniform (P:=fun z => Standalone.P z.unpair.1) (R:=fun z => Standalone.R z.unpair.1)
    (hk.comp ht) (hl.comp ht) (hK.comp ht)
    (Printer.clog.binary.comp (hg.comp ht)) (Printer.clog.binary.comp (hr.comp ht))
    (A2TMSqrt.power hp) (A2TMSqrt.power hw)
    (hb.comp ht) (fun z => Echo.Explicit.Request.positive z.unpair.1)
    (hq.comp ht) (fun _ => Nat.succ_pos _) (hd.comp ht) ha

theorem identifies (k l K : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b) (hq : 0 < q) (hd : 0 < d)
    (p : ℕ) (a : Bool) :
    let z := key k l K p w b q d a
    width z = area k l K p w q d hb ∧
    HEq (program z) (pulse k l K p w q d hb a) ∧
    HEq (dagger (program z)) (dagger (pulse k l K p w q d hb a)) := by
  intro z
  let t := z.unpair.1
  have et : t = Standalone.key k l K p w b q d := by simp only [t,z,key,Nat.unpair_pair]
  obtain ⟨eg,eK,ek,el,er,eb,eq,ed⟩ := Echo.Explicit.Request.parse
    (by positivity : 0 < 2^p) K k l (by positivity : 0 < 2^w) hr hq hd
  have ep : Standalone.P t = p := by unfold Standalone.P; rw [et,Standalone.key,eg,Nat.clog_pow _ _ (by decide)]
  have ew : Standalone.R t = w := by unfold Standalone.R; rw [et,Standalone.key,er,Nat.clog_pow _ _ (by decide)]
  have ea : select z = a := by cases a <;> simp [select,z,key]
  have same {S T J X Y B Q D : ℕ} {e : Bool} (h : 2 ≤ B) (e₁ : S = k) (e₂ : T = l)
      (e₃ : J = K) (e₄ : X = p) (e₅ : Y = w) (e₆ : B = b) (e₇ : Q = q) (e₈ : D = d)
      (e₉ : e = a) :
      area S T J X Y Q D h = area k l K p w q d hb ∧
      HEq (pulse S T J X Y Q D h e) (pulse k l K p w q d hb a) ∧
      HEq (dagger (pulse S T J X Y Q D h e)) (dagger (pulse k l K p w q d hb a)) := by
    subst S T J X Y B Q D e
    exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  exact same (Echo.Explicit.Request.positive t)
    ((congrArg boundS et).trans ek) ((congrArg boundU et).trans el)
    ((congrArg bound et).trans eK) ep ew ((congrArg Echo.Explicit.Request.dim et).trans eb)
    ((congrArg Echo.Explicit.Request.repeats et).trans eq)
    ((congrArg Echo.Explicit.Request.depth et).trans ed) ea

end BinaryKey

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Routing Cost
section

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
      2*(loader coeff (index r b q d)).length + 2*head r d ≤ rowBill k g K w b d := by
  intro r a u
  have hx := RowMove.Loader.cost K a u r b (2*d) (ticks d)
  rw [dagger_cost,← two_mul] at hx
  have hc := (SmallUniform.compareDigit_bounds (K+b^2) (b^2+1)).2.1
  have hm := (Binary.Order.at_request coeff (by positivity : 0 < 2^w) hr hq hd).2
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hx (Nat.mul_le_mul_left 2 hc))
    (Nat.mul_le_mul_left 2 hm)) _

theorem routeBounded (k g K p : ℕ) (hr : 2*2^w ≤ b) (hq : 0 < q) (hd : 0 < d) :
    charge k g K p w b q d ≤ routeBill k g K p w b d :=
  Nat.add_le_add (Nat.mul_le_mul_left 2 (GroupFlat.gates _ _ _ _ _))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rowBounded k g K hr hq hd)) _)

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Bill
section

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
    Trace (dagger (Echo.Local.selected F)) (dagger V) (2^p*q) := by
  intro V F
  have h : Trace (ctrl hb d) V (2^p*q) :=
    Guard.both_sides _ (Unpack.shell_trace (calls k l K p w q d hb))
  have hl := Scanned.local_marks F
  have t₁ := Scanned.substitute hl.1 h
  have t₂ := Scanned.substitute hl.2 h
  rw [Nat.mul_one] at t₁ t₂
  have t₃ := Guard.inverted t₁
  rw [TMAdjoint.involutive] at t₃
  exact ⟨h,Guard.inverted h,t₁,t₃,t₂,Guard.inverted t₂⟩

theorem price (k l K p : ℕ) (hr : 2*2^w ≤ b) (hb : 2 ≤ b)
    (hq : 0 < q) (hd : 0 < d) (a : Bool) :
    (pulse k l K p w q d hb a).length ≤ budget k K p w b d a + 2^p*q*(ctrl hb d).length := by
  have hs := Unpack.shell_price (execute k l K p w q d hb)
  have ht : (execute k l K p w q d hb).length ≤
      routeBill k (2^p) K p w b d + 2^p*q*(ctrl hb d).length := by
    rw [execute,Dispatch.length]
    exact Nat.add_le_add_right (routeBounded _ _ _ _ hr hq hd) _
  have hm := hs.trans (Nat.add_le_add_left ht _)
  unfold pulse conjugate basisGates front budget
  rw [List.length_append,List.length_append,dagger_cost,beside,place_length,widen_length,count]
  refine (Nat.add_le_add_right (Nat.add_le_add_left hm _) _).trans_eq ?_
  omega

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Total
section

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
      V.length ≤ allowance k K p w b q d a ∧ (dagger V).length = V.length := by
  intro V
  have ht := (counted k l K p w q d hb a).1
  have hp := price k l K p hr hb hq hd a
  have hu := hp.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Echo.Local.trigger_bound (Deploy.table hb d)).2) _)
  have hv := (Nat.le_add_right _ _).trans (Deploy.Bill.bill hb hd hd')
  exact ⟨Guard.unmarked ht hp,hu,
    hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)) _),
    dagger_cost V⟩

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Reference Left
section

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
    (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  intro d op V src out η ef er
  have hs (i : I) :
      ‖run V (src i) - out i‖ ≤ ‖x i‖ * (((2^p:ℕ):ℝ)*Real.exp (-A*L)) ∧
      ‖run (dagger V) (out i) - src i‖ ≤ ‖x i‖ * (((2^p:ℕ):ℝ)*Real.exp (-A*L)) := by
    have h := pulseLeft hk hl hK hr hb hq hA hc hL hu he hq' (dual i) (y i)
      (hy i) (ht i) (x i) (hv i)
    dsimp only at h
    rw [ha i] at h
    unfold V src out encodeLeft
    with_reducible exact h
  exact ⟨compare_reference (v:=fun i => ‖x i‖) (D:=fun i => ‖run V (src i) - out i‖)
      (by positivity) hx (fun i => ⟨norm_nonneg _,(hs i).1⟩),
    compare_reference (v:=fun i => ‖x i‖) (D:=fun i => ‖run (dagger V) (out i) - src i‖)
      (by positivity) hx (fun i => ⟨norm_nonneg _,(hs i).2⟩)⟩

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Reference Right
section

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
    (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  intro d op V src out η ef er
  have hs (i : I) :
      ‖run V (src i) - out i‖ ≤ ‖x i‖ * (((2^p:ℕ):ℝ)*Real.exp (-A*L)) ∧
      ‖run (dagger V) (out i) - src i‖ ≤ ‖x i‖ * (((2^p:ℕ):ℝ)*Real.exp (-A*L)) := by
    have h := pulseRight hk hl hK hr hb hq hA hc hL hu he hq' (dual i) (y i)
      (hy i) (ht i) (x i) (hv i)
    dsimp only at h
    rw [ha i] at h
    unfold V src out encodeRight
    with_reducible exact h
  exact ⟨compare_reference (v:=fun i => ‖x i‖) (D:=fun i => ‖run V (src i) - out i‖)
      (by positivity) hx (fun i => ⟨norm_nonneg _,(hs i).1⟩),
    compare_reference (v:=fun i => ‖x i‖) (D:=fun i => ‖run (dagger V) (out i) - src i‖)
      (by positivity) hx (fun i => ⟨norm_nonneg _,(hs i).2⟩)⟩

end Ma
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Axis
section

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
    index g r (finProdFinEquiv (a,s)) = shuffle g r (a,(signalOrder r).symm s) := by
  rw [index,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem planeWidth (g r κ : ℕ) : dim g r*κ = g*bytes r κ := by
  unfold dim block
  rw [Nat.mul_assoc,controlsWidth]

theorem fetch (z : Axis g r → ZMod (2^κ)) (a : Fin g) (s : Fin (block r)) (i : Fin κ) :
    arrays (samples z) a (finCongr (controlsWidth r κ) (finProdFinEquiv (s,i))) =
      BitCircuit.code ((toMod κ).symm (z (index g r (finProdFinEquiv (a,s))))) i := by
  rw [position]
  unfold arrays Binary.Order.axes
  rw [Function.comp_apply,Equiv.trans_apply]
  change BitCircuit.code (samples z a) (signalMap r κ (finProdFinEquiv (s,i))) = _
  rw [signalMap,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply,
    Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]
  let x : Input r κ 0 := ((false,false,false,false,false,0),samples z a)
  generalize (signalOrder r).symm s = t
  rcases t with ⟨arr,im,u,v⟩
  have h := four_read x arr im u v i
  refine h.trans ?_
  cases arr <;> cases im <;> rfl

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Packing
section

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
    gridCode z ∘ (layout g r κ).symm = bundle (arrays (samples z)) := by
  funext t
  obtain ⟨j,rfl⟩ := (finCongr (planeWidth g r κ)).surjective t
  obtain ⟨⟨u,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨a,s⟩,rfl⟩ := (finProdFinEquiv : Fin g × Fin (block r) ≃ Fin (dim g r)).surjective u
  have h : finCongr (planeWidth g r κ) (finProdFinEquiv (finProdFinEquiv (a,s),i)) =
      Hot.rows g (bytes r κ)
        ⟨a,finCongr (controlsWidth r κ) (finProdFinEquiv (s,i))⟩ := by
    apply Fin.ext
    change i.val+κ*(s.val+block r*a.val) = i.val+κ*s.val+bytes r κ*a.val
    rw [← controlsWidth]
    unfold block
    ring
  have ht : (layout g r κ).symm
      (finCongr (planeWidth g r κ) (finProdFinEquiv (finProdFinEquiv (a,s),i))) =
      BitCircuit.loc (Axis g r) κ (index g r (finProdFinEquiv (a,s)),i) := by
    simp only [layout,GridPrinter.rename,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
    rfl
  rw [Function.comp_apply,ht,grid_at,h,← GridTensorCore.read_at (Hot.rows g (bytes r κ)) (bundle (arrays (samples z))) a _,bundle,
    Equiv.apply_symm_apply,fetch]

theorem packed (z : Axis g r → ZMod (2^κ)) :
    transport (layout g r κ) (ket (gridCode z)) = ket (bundle (arrays (samples z))) := by
  rw [transport_ket,plane]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Basis
section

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
    (axesOrder g r).Nodup ∧ (axesOrder g r).toFinset = Finset.univ :=
  ⟨GridPrinter.order_nodup _,GridPrinter.order_full _⟩

def forward (g r κ : ℕ) : Circuit (g*bytes r κ) :=
  PulseRoutePlace.relabel (finCongr (planeWidth g r κ)) (GridPrinter.bank (dim g r) κ)

def change (g r c : ℕ) (u v : Bool) : Circuit (g*bytes r (2*c)) :=
  if u = v then [] else if v then forward g r (2*c) else dagger (forward g r (2*c))

def standard (g r κ : ℕ) (u v : Bool) :=
  let F := gridSequence κ (axesOrder g r)
  if u = v then [] else if v then F else dagger F

theorem forward_run (x : Space (gridBits g r κ)) :
    run (forward g r κ) (transport (layout g r κ) x) =
      transport (layout g r κ) (run (gridSequence κ (axesOrder g r)) x) := by
  let f := transport (finCongr (planeWidth g r κ))
  let e := transport (GridPrinter.rename (index g r) κ)
  have he (v : Space (gridBits g r κ)) : transport (layout g r κ) v = f (e v) := by
    apply PiLp.ext
    intro i
    rfl
  rw [he,he,forward]
  unfold f e
  rw [run_relabel]
  exact congrArg (transport (finCongr (planeWidth g r κ)))
    (GridPrinter.batch_run (index g r) (List.finRange _) x)

theorem changing (u v : Bool) (x : Space (gridBits g r (2*c))) :
    run (change g r c u v) (transport (layout g r (2*c)) x) =
      transport (layout g r (2*c)) (run (standard g r (2*c) u v) x) := by
  unfold change standard
  split_ifs
  · rfl
  · exact forward_run x
  · rw [run_dagger,run_dagger]
    apply (run (forward g r (2*c))).injective
    rw [LinearIsometryEquiv.apply_symm_apply,forward_run,LinearIsometryEquiv.apply_symm_apply]

theorem cost (g r c : ℕ) (u v : Bool) :
    (change g r c u v).length ≤ dim g r * ((2*c)^2+3*(2*c)+2) := by
  have h : (forward g r (2*c)).length ≤ dim g r * ((2*c)^2+3*(2*c)+2) := by
    rw [forward,relabel_length,GridPrinter.bank_length]
    exact Nat.mul_le_mul_left _ (PulseGrid.centered_length _)
  unfold change
  split_ifs
  · exact Nat.zero_le _
  · exact h
  · rwa [dagger_cost]

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end

-- Digital Pulse Edge TM Route Switch Printer
section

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
    HEq C (PulseRoutePlace.relabel (finCongr h) C) := by
  subst m
  have he : C = PulseRoutePlace.relabel (finCongr (rfl : n=n)) C := by
    induction C with
    | nil => rfl
    | cons a C ih =>
      rw [PulseRoutePlace.relabel,List.map_cons]
      exact congrArg₂ List.cons rfl ih
  exact heq_of_eq he

def key (g r c : ℕ) := Nat.pair (2*c-1) (Nat.pair (dim g r-2) 0)

theorem sizes (hg : 0 < g) (hr : 0 < r) (hc : 0 < c) :
    GridPrinter.count (key g r c)+2 = dim g r ∧ GridPrinter.bits (key g r c) = 2*c := by
  have hs : 2 ≤ dim g r := by
    unfold dim block
    have h : 1 ≤ g*(2*(r*r)) := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [Nat.mul_left_comm g 2]
    omega
  simp only [GridPrinter.count,GridPrinter.bits,key,Nat.unpair_pair]
  exact ⟨Nat.sub_add_cancel hs,Nat.sub_add_cancel (by omega)⟩

theorem dim_fast (hg : Fast G) (hr : Fast R) : Fast (fun z => dim (G z) (R z)) :=
  fmul hg (fmul (fast_const 2) (fmul (fast_const 2) (fmul hr hr)))

theorem generated (hg : Fast G) (hr : Fast R) (hc : Fast D)
    (hg₀ : ∀ z, 0 < G z) (hr₀ : ∀ z, 0 < R z) (hc₀ : ∀ z, 0 < D z) :
    Uniform parameters (fun z => G z*bytes (R z) (2*D z))
      (fun z => forward (G z) (R z) (2*D z)) := by
  have hk : Fast (fun z => key (G z) (R z) (D z)) :=
    pair_nat (nat_sub.comp ((fmul (fast_const 2) hc).pair (fast_const 1)))
      (pair_nat (nat_sub.comp ((dim_fast hg hr).pair (fast_const 2))) (fast_const 0))
  have hu := SmallUniform.uniform_reindex GridPrinter.bank_uniform hk
  refine GridPrinter.Request.change_width hu ?_ ?_
  · intro z
    obtain ⟨hs,hd⟩ := sizes (hg₀ z) (hr₀ z) (hc₀ z)
    unfold GridPrinter.grid
    rw [hs,hd,planeWidth]
  · intro z
    obtain ⟨hs,hd⟩ := sizes (hg₀ z) (hr₀ z) (hc₀ z)
    unfold GridPrinter.grid
    rw [hs,hd]
    exact cast_id (planeWidth _ _ _) _

end Coordinate
end FourierSchur.DigitalPulse.Edge.Dispatch

end
end
