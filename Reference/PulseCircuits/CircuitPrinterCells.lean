import Reference.PulseCircuits.CircuitPrinterAssemble
import Reference.SchurTransform.TrimmingCost
import Reference.Interactions.ShareNarrow
import Reference.SchurTransform.RefinementCircuit
import Reference.MainResults.TransformDefinitions
import Reference.PulseCircuits.RegisterBusProgram
import Reference.PulseCircuits.RetainedRegistersPath
import Reference.CircuitAssembly.PhysicalIdle
import Reference.Gaussian.Sign
import Reference.AlphabetCircuits.GridRequestTM
import Reference.CircuitPrimitives.PulseCompactPhysical
import Reference.ExteriorPowers.WireOperations
import Reference.Interactions.PhaseLogarithm
import Reference.Interactions.WindowMarks
import Reference.QueryCircuits.QueryNarrowBoth
import Reference.Uniformity.AssemblyTM
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.Interactions.LedgerNarrow
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.AlphabetCircuits.GridSurround
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.Interactions.NextPrintGrid
import Reference.Interactions.NextTracePlan
import Reference.CircuitPrimitives.SmallQFTLog

-- Circuit Printer Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open ExactPanel InteractionLayerNext
open BitCircuit (width)
open InteractionLayerRoute (Instruction)
open OriginalAlphabet.Hot (rows)
open GridTensorCore (read)
def Matches (M D k : ℕ) (en : Field) (f : Fin (2*M) → Instruction (2*M)) :=
  ∀ i, (if en k then info M D i.val k else empty M) = val (f i)

theorem instruction {M : ℕ} (v : Instruction (2*M)) :
    bits (head M + 3) (window M 0 (val v)) = BitCircuit.code v := by sorry

variable {n w M k D : ℕ} {X : ℕ → ℕ} {en : Field} {v : ℕ → Bool}
    {f : Fin (2*M) → Instruction (2*M)}
theorem bank_run (hx : Accepts n w X) (hk : k ≤ M) (hw : M < 2^w)
    (ha : Matches M D k en f) (he : Encodes v w X k)
    (hr : Runs n (cost M w (head M+3)) (bank n w M D X hx en).rows v) :
    Reads v (bank n w M D X hx en).taps
      ((read (rows (2*M) (head M+3))).symm (fun i => BitCircuit.code (f i))) := by sorry

def armRule (n w M D : ℕ) (X : ℕ → ℕ) (hx : Accepts n w X) (en : Field) :
    WireRule n (2*M) (cost M w 1) where
  rows := (sides n w M D X hx en).rows
  taps := (sides n w M D X hx en).taps
  live := (sides n w M D X hx en).live
  before := by simpa only [Nat.mul_one] using (sides n w M D X hx en).before

def value (M D : ℕ) (en : Field) (k : ℕ) : Bits (2*M) :=
  fun i => (if en k then info M D i.val k else empty M).2.2.1

theorem arms_run (hx : Accepts n w X) (hk : k ≤ M) (hw : M < 2^w)
    (he : Encodes v w X k)
    (hr : Runs n (cost M w 1) (armRule n w M D X hx en).rows v) :
    Reads v (armRule n w M D X hx en).taps (value M D en k) := by sorry

theorem armRule_printed {n w M D : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {en : ℕ → Field}
    (hn : Fast n) (hw : Fast w) (hm : Fast M) (hd : Fast D)
    (hx : TableBits (fun z : ℕ => X z.unpair.1))
    (he : FieldFast (fun z => en z.unpair.1)) (ha : ∀ z, Accepts (n z) (w z) (X z)) :
    WireRule.Printed (fun q => armRule (n q) (w q) (M q) (D q)
      (X q) (ha q) (en q)) := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Retained Registers Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep the plane index separate from the physical request. Recovering
the public time uses the very same unary parameter on every bit plane. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.RetainedRegisters.Address
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext CircuitPrinter
open SmallUniform (unaryIndex unaryIndex_print uniform_generated_index small_of_cap)
open OriginalAlphabet.Hot.Actual (pair_nat)

def base (z : ℕ) := Nat.pair z.unpair.1.unpair.1 z.unpair.2
def req (z : ℕ) := funded (base z)
def bit (t z : ℕ) := min z.unpair.1.unpair.2 (CircuitPrinter.work (req z)^t)
def padding (q : ℕ) := CircuitPrinter.work q.unpair.1
def larger := unaryIndex padding

theorem base_fast : Fast base := by sorry

theorem req_fast : Fast req := by sorry

theorem work_small : Small (fun z => CircuitPrinter.work (req z)) := by sorry

theorem capped {f g : ℕ → ℕ} (hf : Fast f) (hg : Small g) (t : ℕ) :
    Small (fun z => min (f z) (g z ^ t)) := by sorry

theorem bit_small (t : ℕ) : Small (bit t) := by sorry

theorem base_larger (q : ℕ) : base (larger q) = CircuitPrinter.extend q.unpair.1 := by sorry

theorem req_larger (q : ℕ) : req (larger q) = q.unpair.1 := by sorry

theorem bit_larger {q i t : ℕ} (hi : i ≤ CircuitPrinter.work q ^ t) :
    bit t (larger (Nat.pair q i)) = i := by sorry

theorem recover {U : ℕ → Σ n, Circuit n} (hu : Printed U)
    (hw : Fast (fun q => (U (larger q)).1))
    (hc : ∀ q, padding q ≤ (U (larger q)).2.length) :
    Printed (fun q => U (larger q)) := by sorry

end FourierSchur.RetainedRegisters.Address

end
end

-- Register Bus Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Decoding the actual padded request recovers the promised clock at
the interpolation node. The vacuum row is the all-zero bit vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open CircuitPrinter InteractionLayerNext
open NandCompiler (join zeros)
open ElementaryFixed (quant)
variable {N M d w D a b i j r c s : ℕ} {u : ℕ → ℝ}

theorem enabled_zero (z : ℕ) : enabled z 0 = false := by sorry

omit [Timing] in
theorem pair_zero (p : ℕ) : Clock.pair p false 0 = zeros (Clock.span p) := by sorry

theorem empty_row (u : ℕ → ℝ) (Z : ℕ → ℕ) (z : ℕ) :
    Clock.row (table Z u z) 0 (width (Z z)) = zeros (width (Z z)) := by sorry

theorem vacuum (u : ℕ → ℝ) (z : ℕ) :
    Clock.row (table funded u (extend z)) 0 (width z) = zeros (width z) := by sorry

def node (N a b i j : ℕ) :=
  CircuitPrinter.angle (PhaseTaylorSchedule.cuts (-((a:ℝ)/b)) (nLevel N)) (nLevel N+1) (pLevel N) i j

def rowClock (u : ℕ → ℝ) (q i j r c s : ℕ) :=
  u (extend (itemKey q i j r c s))

theorem node_time (hN : least ≤ N) (hab : a ≤ b) (hj : j < pLevel N) :
    signal (itemKey (request N M d w D a b) i j r c s) =
      value N M d c s (-(D:ℝ) * node N a b i j) := by sorry

theorem node_active (hN : least ≤ N) (k : ℕ) :
    enabled (itemKey (request N M d w D a b) i j r c s) k = active N M d r c s k := by sorry

theorem accurate (hu : Good funded u) (hN : least ≤ N) (hab : a ≤ b) (hj : j < pLevel N) :
    Accurate N M d (-(D:ℝ) * node N a b i j) (rowClock u (request N M d w D a b) i j) := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One extra address bit switches time off on the zero branch.
The length tag and panel arms are retained on both branches. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RetainedRegisters.Choice
open Model CircuitPrinter RegisterBus SmallUniform EffectiveLibraryBits A2TM
open NandCompiler (ket join bits_ext join_left join_right)

variable {b w M h D k : ℕ} {en : Panel.Field}

def addr (s : Bool) (k : ℕ) := 2*k + s.toNat
def key (s : Bool) (y : Bits w) := join (fun _ : Fin 1 => s) y
def select (T Z : Clock.Plan) : Clock.Plan :=
  fun r j => if r.testBit 0 then T (r/2) j else Z (r/2) j

theorem low (s : Bool) (k : ℕ) : (addr s k).testBit 0 = s := by sorry

theorem high (s : Bool) (k : ℕ) : addr s k / 2 = k := by sorry

theorem read (s : Bool) (k h : ℕ) (T Z : Clock.Plan) :
    Clock.row (select T Z) (addr s k) h = if s then Clock.row T k h else Clock.row Z k h := by sorry

theorem key_test (s : Bool) {y : Bits w} (hk : ∀ i : Fin w, y i = k.testBit i.val) :
    ∀ j : Fin (1+w), key s y j = (addr s k).testBit j.val := by sorry

theorem wires (b w : ℕ) : Accepts (b+(1+w)) w (fun i => b+1+i) := by sorry

def arms (b w M D : ℕ) (en : Panel.Field) :=
  Panel.armRule (b+(1+w)) w M D (fun i => b+1+i) (wires b w) en

theorem arm_map (s : Bool) (x : Bits b) (y : Bits w)
    (hk : ∀ i : Fin w, y i = k.testBit i.val) (hi : k ≤ M) (hw : M < 2^w) :
    (arms b w M D en).Maps (join x (key s y)) (Panel.value M D en k) := by sorry

def router (b w M D h : ℕ) (en : Panel.Field) (T Z : Clock.Plan) :=
  Prepare.pack (arms b w M D en) (select T Z) (2*M+1) h (by omega)

theorem run_router (T Z : Clock.Plan) (s : Bool) (x : Bits b) (y : Bits w)
    (hk : ∀ i : Fin w, y i = k.testBit i.val) (hi : k ≤ M) (hw : M < 2^w)
    (hin : b+(1+w) ≤ (router b w M D h en T Z).1)
    (hout : Prepare.target b (1+w) (2*M) h ≤ (router b w M D h en T Z).1) :
    run (router b w M D h en T Z).2 (ReachPad hin (ket (join x (key s y)))) =
      ReachPad hout (ket (Prepare.encoded (key s y) x
        (if s then Clock.row T k h else Clock.row Z k h) (Panel.value M D en k))) := by sorry

theorem bound (b w M D h : ℕ) (en : Panel.Field) (T Z : Clock.Plan) :
    (router b w M D h en T Z).2.length ≤
      24*(Panel.cost M w 1 + Clock.count (1+w) h (2*M+1)) +
        (b+(1+w))+2*Prepare.target b (1+w) (2*M) h := by sorry

end FourierSchur.RetainedRegisters.Choice

end
end

-- Circuit Printer Feeder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Funding and printing a genuine length-coherent band input circuit.
The clock header is shared by all lanes and no branch value is an
extra classical argument of the public printer. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

namespace Prepare
variable [RegisterBus.Schedule.Timing]
open SmallUniform
open RegisterBus.Schedule (enabled enabled_fast limit limit_fast width width_fast table)
def alphabet (z : ℕ) := reqd (requestAt z)
def headSize (z : ℕ) := max 1 (Nat.clog 2 (limit z+1))
def payload (z : ℕ) := 2*limit z*Nat.clog 2 (alphabet z)
def path (z : ℕ) := cell (limit z) (alphabet z) (bandAt z) / Nat.clog 2 (alphabet z)
def mask (z k : ℕ) :=
  if isTurn (limit z) (alphabet z) (bandAt z) then false else enabled z k
def spend (z : ℕ) := Panel.cost (limit z) (headSize z) 1
def program (z : ℕ) : WireRule (payload z+headSize z) (2*limit z) (spend z) :=
  Panel.armRule _ _ _ (path z) (fun i => payload z+i) (seq_at _ _) (mask z)
theorem headSize_pos (z : ℕ) : 0 < headSize z := by sorry

def feeder (z : ℕ) (T : RegisterBus.Clock.Plan) :=
  pack (program z) T (limit z) (width z) (headSize_pos z)
def ready (u : ℕ → ℝ) (z : ℕ) :=
  feeder z (table funded u (extend z))

theorem alphabet_fast : Fast alphabet := by sorry

theorem headSize_fast : Fast headSize := by sorry

theorem payload_fast : Fast payload := by sorry

theorem path_fast : Fast path := by sorry

theorem spend_fast : Fast spend := by sorry

attribute [local irreducible] enabled limit alphabet headSize payload path

theorem program_fast {f : ℕ → ℕ} (hf : Fast f) :
    WireRule.Printed (fun z => program (f z)) := by sorry

theorem feeder_print {f : ℕ → ℕ} {T : ℕ → RegisterBus.Clock.Plan} (hf : Fast f)
    (ht : RegisterBus.Clock.Indexed (fun z => T z.unpair.1)) :
    Printed (fun z => feeder (f z) (T z)) := by sorry

theorem feeder_floor (z : ℕ) (T : RegisterBus.Clock.Plan) : work z ≤ (feeder z T).2.length := by sorry

theorem feeder_width (q : ℕ) (T : RegisterBus.Clock.Plan) :
    (feeder q T).1 = (feeder q (fun _ _ => false)).1 := by sorry

theorem feeder_unpad (T : ℕ → RegisterBus.Clock.Plan)
    (ht : RegisterBus.Clock.Indexed (fun z => T z.unpair.1)) :
    Printed (fun q => feeder q (T (extend q))) := by sorry

theorem ready_print {u : ℕ → ℝ}
    (ht : RegisterBus.Clock.Indexed (fun z => table funded u z.unpair.1)) :
    Printed (ready u) := by sorry

theorem available : ∃ u : ℕ → ℝ, RegisterBus.Schedule.Good funded u ∧ Printed (ready u) := by sorry

end Prepare
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Align
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical block at row i carries the panel record of the site
ordering M i. Lanes on an inactive length always carry the idle record. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open ExactPanel
open QueryKey (Layer interval)
open PrefixCoordinates (Sites)
open InteractionLayerRoute (Instruction panel)
open InteractionLayerShare (Clock ordering)
open QueryCutLevelRows (Cuts)
open InteractionLayerLink (liftList)
open InteractionLayerNext.BandTree (Complete)
open InteractionLayerLedger.Comb (tree)

theorem location {M : ℕ} (i : Fin (2*M)) :
    localX M i.val = (ordering M i).2.val ∧ east M i.val = (ordering M i).1 := by sorry

theorem skip {M k r : ℕ} (x d : ℕ) (b : Bool) (hr : Nat.clog 2 k ≤ r) :
    stack M k x b r d = stack M k x b (Nat.clog 2 k) d := by sorry

variable {M m i d : ℕ} {k : Clock M} {en : Field} {rs : Layer (Sites k.val) d}

theorem matches_cut (hk : 0 < k.val) (he : en k.val = true)
    (ht : Complete (tree k.val) m i rs) (hc : Cuts rs)
    (hw : ∃ j : Fin d, 2 ≤ (interval (i%m) j).card) :
    Matches M (i/m) k.val en (panel (ordering M) Prod.fst (liftList k rs)) := by sorry

theorem matches_none (he : en k.val = false) (D : ℕ) :
    Matches M D k.val en (panel (ordering M) Prod.fst (liftList k ([] : Layer (Sites k.val) d))) := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Register Bus Tag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two clocks read from the padded address supplied to the Boolean
machine.  Disabled positions preserve the length but receive zero times. -/
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
variable [Timing]
open CircuitPrinter InteractionLayerNext
open NandCompiler (join)
attribute [local irreducible] enabled active table extend funded

theorem ready_row (u : ℕ → ℝ) (z : ℕ) (k : Fin (limit z+1)) :
    Clock.row (table funded u (extend z)) k.val (width z) =
      join (BitCircuit.code k) (Clock.pair (digits z) (enabled z k.val)
        (if enabled z k.val then u (extend z) else 0)) := by sorry

variable {N M d w D a b i j r c s : ℕ}

theorem item_row (u : ℕ → ℝ) (hN : least ≤ N) (k : Fin (M+1)) :
    Clock.row (table funded u (extend (itemKey (request N M d w D a b) i j r c s))) k.val
        (Clock.header (Slot.bits N) M) =
      join (BitCircuit.code k) (Clock.pair (Slot.bits N) (active N M d r c s k.val)
        (if active N M d r c s k.val then rowClock u (request N M d w D a b) i j r c s else 0)) := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Choice TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The active and idle tables share one polynomial-time wire printer.
The extra address bit is a qubit of the retained register. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.RetainedRegisters.Choice
open CircuitPrinter RegisterBus SmallUniform EffectiveLibraryBits A2TM
open InteractionLayerNext (Printed bandLog_small)
variable {b w M h D : ℕ → ℕ} {en : ℕ → Panel.Field} {T Z : ℕ → Clock.Plan}

theorem indexed (ht : Clock.Indexed T) (hz : Clock.Indexed Z) :
    Clock.Indexed (fun q => select (T q) (Z q)) := by sorry

theorem arms_print (hb : Fast b) (hw : Fast w) (hm : Fast M) (hd : Fast D)
    (he : Panel.FieldFast (fun z : ℕ => en z.unpair.1)) :
    WireRule.Printed (fun z => arms (b z) (w z) (M z) (D z) (en z)) := by sorry

theorem print (hb : Fast b) (hw : Fast w) (hm : Fast M) (hd : Fast D) (hh : Fast h)
    (he : Panel.FieldFast (fun z : ℕ => en z.unpair.1))
    (ht : Clock.Indexed (fun z => T z.unpair.1)) (hz : Clock.Indexed (fun z => Z z.unpair.1)) :
    Printed (fun z => router (b z) (w z) (M z) (D z) (h z) (en z) (T z) (Z z)) := by sorry

theorem floor (b w M D h : ℕ) (en : Panel.Field) (T Z : Clock.Plan) :
    h ≤ (router b w M D h en T Z).2.length := by sorry

end FourierSchur.RetainedRegisters.Choice

end
end

-- Retained Registers Feed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One uniform generator for all public (request, bit plane) pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.RetainedRegisters.Address
open EffectiveLibraryBits A2TM InteractionLayerNext CircuitPrinter
open RegisterBus RegisterBus.Schedule
open ElementaryFixed (W val)
open NandCompiler (join)
open BitCircuit (code)

def shifted (t : ℕ) (u : ℕ → ℝ) (z : ℕ) := ((2:ℝ)^bit t z)⁻¹ * u (base z)

theorem shifted_exact (t : ℕ) {u : ℕ → ℝ} (h : Exact u) : Exact (shifted t u) := by sorry

variable [Timing]

def input (t : ℕ) (u : ℕ → ℝ) (z : ℕ) :=
  Prepare.feeder (req z) (Schedule.table req (shifted t u) z)

def feed (t : ℕ) (u : ℕ → ℝ) (q : ℕ) := input t u (larger q)

theorem feed_print (t : ℕ) {u : ℕ → ℝ} (hu : Exact u) : Printed (feed t u) := by sorry

theorem all_planes :
    ∃ u : ℕ → ℝ, Good funded u ∧ Exact u ∧ ∀ t : ℕ, Printed (feed t u) := by sorry

theorem plane {q i t : ℕ} (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t)
    (k : Fin (limit q+1)) :
    Clock.row (Schedule.table req (shifted t u) (larger (Nat.pair q i))) k.val (width q) =
      join (code k) (Clock.pair (digits q) (enabled q k.val)
        (if enabled q k.val then ((2:ℝ)^i)⁻¹ * u (extend q) else 0)) := by sorry

theorem plane_digit {q i t m : ℕ} (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t)
    (k : Fin (limit q+1)) (hk : enabled q k.val = true)
    {x : W m} (hx : val x = u (extend q)) (hp : m+i ≤ digits q) :
    Clock.row (Schedule.table req (shifted t u) (larger (Nat.pair q i))) k.val (width q) =
      join (code k) (join (code true) (join (code (up (digits q) m i x.toInt))
        (code (up (digits q) m i (-x.toInt))))) := by sorry

end FourierSchur.RetainedRegisters.Address

end
end

-- Circuit Printer Item
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

namespace Prepare
open RegisterBus.Schedule (limit width steps digits enabled least active)

@[simp] theorem limit_item (N M d w D a b i j r c s : ℕ) :
    limit (itemKey (request N M d w D a b) i j r c s) = M := by sorry

@[simp] theorem width_item (N M d w D a b i j r c s : ℕ) :
    width (itemKey (request N M d w D a b) i j r c s) = RegisterBus.Clock.header (Slot.bits N) M := by sorry

@[simp] theorem alphabet_item (N M d w D a b i j r c s : ℕ) :
    alphabet (itemKey (request N M d w D a b) i j r c s) = d := by sorry

@[simp] theorem path_item (N M d w D a b i j r c s : ℕ) :
    path (itemKey (request N M d w D a b) i j r c s) = cell M d s / Nat.clog 2 d := by sorry

theorem mask_item {N : ℕ} (M d w D a b i j r c s : ℕ) (hN : least ≤ N) :
    mask (itemKey (request N M d w D a b) i j r c s) =
      if isTurn M d s then (fun _ => false) else active N M d r c s := by sorry

end Prepare
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Wide
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open QueryKey (interval Layer side)
open InteractionLayerShare (Positive ordering)
open QueryCutLevelRows (Cuts)
open InteractionLayerLedger.Comb (tree)
open InteractionLayerNext.BandTree (Complete)
open InteractionLayerCommonPhase (Exact Rows)
open InteractionLayerRoute (panel)
open InteractionLayerLink (liftList)
open PrefixCoordinates (Sites)
variable {M d i r : ℕ}

theorem rightmost {lo : ℕ} (hp : lo + 2^r < d) :
    2 ≤ (QueryKey.locate (d-1) r lo d).2 - (QueryKey.locate (d-1) r lo d).1 := by sorry

theorem interval_wide (hi : i < Nat.clog 2 d) :
    ∃ j : Fin d, 2 ≤ (interval i j).card := by sorry

def Assigned (rs : Rows M d) (en : Field) (i : ℕ) :=
  ∀ k : Positive M, if en k.val.val then
    Complete (tree k.val.val) (Nat.clog 2 d) i (rs k) ∧ Cuts (rs k)
  else rs k = []

variable {rs : Rows M d} {en : Field}

theorem Assigned.matches (h : Assigned rs en i) (hd : 1 < d) (k : Positive M) :
    Matches M (i/Nat.clog 2 d) k.val.val en
      (panel (ordering M) Prod.fst (liftList k.val (rs k))) := by sorry

theorem Assigned.exact (h : Assigned rs en i) (hd : 1 < d) :
    Exact rs (fun k => value M (i/Nat.clog 2 d) en k.val.val) := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Register Bus Device
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A wider device clock changes only the serialization width. The analytic
clock and actual rational pulse remain invariant. This is useful when the
polynomial bound on the total time requires a larger precision. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
open CircuitPrinter InteractionLayerNext
open NandCompiler (join zeros)
open EffectiveLibraryBits A2TM SmallEraseTM
open SmallUniform (nprod)

def slots (m z : ℕ) := Slot.bits (m*reqN (requestAt z))
def registerWidth (m z : ℕ) := Clock.header (slots m z) (limit z)

theorem slots_fast (m : ℕ) : Fast (slots m) := by sorry

theorem registerWidth_fast (m : ℕ) : Fast (registerWidth m) := by sorry

theorem slots_small {Z : ℕ → ℕ} (m : ℕ) (hN : Small (fun z => reqN (requestAt (Z z)))) :
    Small (fun z => slots m (Z z)) := by sorry

variable [Timing]

def deviceTable (m : ℕ) (Z : ℕ → ℕ) (u : ℕ → ℝ) :=
  Clock.headTable (fun z => slots m (Z z)) (fun z => limit (Z z))
    (fun q => enabled (Z q.1) q.2) (wave Z u)

theorem device_read (m : ℕ) (Z : ℕ → ℕ) (u : ℕ → ℝ) (z : ℕ) (k : Fin (limit (Z z)+1)) :
    Clock.row (deviceTable m Z u z) k.val (registerWidth m (Z z)) =
      join (BitCircuit.code k) (Clock.pair (slots m (Z z)) (enabled (Z z) k.val)
        (wave Z u (z,k.val))) := by sorry

theorem device_ready (m : ℕ) (u : ℕ → ℝ) (z : ℕ) (k : Fin (limit z+1)) :
    Clock.row (deviceTable m funded u (extend z)) k.val (registerWidth m z) =
      join (BitCircuit.code k) (Clock.pair (slots m z) (enabled z k.val)
        (if enabled z k.val then u (extend z) else 0)) := by sorry

theorem device_vacuum (m : ℕ) (u : ℕ → ℝ) (z : ℕ) :
    Clock.row (deviceTable m funded u (extend z)) 0 (registerWidth m z) =
      zeros (registerWidth m z) := by sorry

variable {N M d w D a b i j r c s : ℕ}

theorem device_item (m : ℕ) (u : ℕ → ℝ) (hN : least ≤ N) (k : Fin (M+1)) :
    Clock.row (deviceTable m funded u (extend (itemKey (request N M d w D a b) i j r c s)))
        k.val (Clock.header (Slot.bits (m*N)) M) =
      join (BitCircuit.code k) (Clock.pair (Slot.bits (m*N)) (active N M d r c s k.val)
        (if active N M d r c s k.val then rowClock u (request N M d w D a b) i j r c s else 0)) := by sorry

theorem device_print {Z : ℕ → ℕ} (m : ℕ) (hz : Fast Z)
    (hN : Small (fun z => reqN (requestAt (Z z)))) :
    ∃ u : ℕ → ℝ, Good Z u ∧ Clock.Indexed (fun z => deviceTable m Z u z.unpair.1) := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both values of the retained qubit pass through the same length
decoder and panel. They differ only in the signed time pair. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.RetainedRegisters.Address
open Model EffectiveLibraryBits A2TM InteractionLayerNext CircuitPrinter
open RegisterBus RegisterBus.Schedule
open NandCompiler (join ket)
open BitCircuit (code)
variable [Timing]

def mask (z k : ℕ) :=
  if isTurn (limit z) (Prepare.alphabet z) (bandAt z) then false else enabled z k

def panel (z : ℕ) (T Z : Clock.Plan) :=
  Choice.router (Prepare.payload z) (Prepare.headSize z) (limit z)
    (Prepare.path z) (width z) (mask z) T Z

theorem panel_print {f : ℕ → ℕ} {T Z : ℕ → Clock.Plan} (hf : Fast f)
    (ht : Clock.Indexed (fun z => T z.unpair.1))
    (hz : Clock.Indexed (fun z => Z z.unpair.1)) :
    Printed (fun q => panel (f q) (T q) (Z q)) := by sorry

theorem cost_floor (q : ℕ) (T Z : Clock.Plan) :
    CircuitPrinter.work q ≤ (panel q T Z).2.length := by sorry

def activeRows (t : ℕ) (u : ℕ → ℝ) := Schedule.table req (shifted t u)
def idleRows := Schedule.table req (fun _ => 0)
def full (t : ℕ) (u : ℕ → ℝ) (z : ℕ) :=
  panel (req z) (activeRows t u z) (idleRows z)
def physical (t : ℕ) (u : ℕ → ℝ) (q : ℕ) := full t u (larger q)

theorem panel_width (q : ℕ) (T Z : Clock.Plan) :
    (panel q T Z).1 = (panel q (fun _ _ => false) (fun _ _ => false)).1 := by sorry

theorem physical_print (t : ℕ) {u : ℕ → ℝ} (hu : Exact u) :
    Printed (physical t u) := by sorry

theorem generated :
    ∃ u : ℕ → ℝ, Good funded u ∧ Exact u ∧ ∀ t : ℕ, Printed (physical t u) := by sorry

end FourierSchur.RetainedRegisters.Address

end
end

-- Circuit Printer Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The comparison circuit supplies exactly the phase arms on all
branches of a complete cut. This includes the no-cut trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Panel
open SmallUniform InteractionLayerWindow Model A2TM EffectiveLibraryBits
open RegisterBus.Clock (start gate word)

open InteractionLayerShare (Positive FullFamily collect)
open InteractionLayerCommonPhase (Rows)
open QueryCutLevelRows (Cuts)
open QueryCutLevel (Level)
open InteractionLayerNext (PortAction)
open RegisterBus (moduleAt carry_run changed packed)
variable {M d i n : ℕ} {en : Field} {rs : Rows M d}

theorem Assigned.cuts (h : Assigned rs en i) (l : Positive M) : Cuts (rs l) := by sorry

theorem Assigned.depth (h : Assigned rs en i) (l : Positive M) :
    Level (i%Nat.clog 2 d) (rs l) := by sorry

theorem Assigned.ports {X : Type} (h : Assigned rs en i) (hm : 0 < M)
    (hd : 1 < d) (tag : X × Positive M → Bits n)
    (p : Fin 3) (back : Bool) (x : FullFamily M d X) (u : X → ℂ) :
    let a := fun l : Positive M => value M (i/Nat.clog 2 d) en l.val.val
    PortAction (moduleAt M d n (i%Nat.clog 2 d) hm p back).2
      (collect u (packed (by omega : 1 ≤ d) a tag x))
      (collect u (packed (by omega) a tag (changed rs p back x))) 0 := by sorry

end FourierSchur.CircuitPrinter.Panel

end
end

-- Interaction Layer General Wide
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Caller and device use different linear clocks. The arm rule
and enabled bit read the caller clock. The serialization of both
signed words uses the device clock, including the retained length. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.CircuitPrinter
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open InteractionLayerNext
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow)
open EffectiveLibraryBinary (nat_sub nat_lt nat_eq)
open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerLedger.Comb (Band enumerate)

namespace Prepare.Wide
open SmallUniform
open RegisterBus.Schedule (Timing enabled enabled_fast limit limit_fast registerWidth registerWidth_fast deviceTable slots)
variable [Timing]
def mask (z k : ℕ) :=
  if isTurn (limit z) (alphabet z) (bandAt z) then false else enabled z k
def program (z : ℕ) : WireRule (payload z+headSize z) (2*limit z) (spend z) :=
  Panel.armRule _ _ _ (path z) (fun i => payload z+i) (seq_at _ _) (mask z)
variable (L : ℕ)
def feeder (z : ℕ) (T : RegisterBus.Clock.Plan) :=
  pack (program z) T (limit z) (registerWidth L z) (headSize_pos z)
def ready (u : ℕ → ℝ) (z : ℕ) :=
  feeder L z (deviceTable L funded u (extend z))

theorem program_fast {f : ℕ → ℕ} (hf : Fast f) :
    WireRule.Printed (fun z => program (f z)) := by sorry

theorem feeder_print {f : ℕ → ℕ} {T : ℕ → RegisterBus.Clock.Plan} (hf : Fast f)
    (ht : RegisterBus.Clock.Indexed (fun z => T z.unpair.1)) :
    Printed (fun z => feeder L (f z) (T z)) := by sorry

theorem feeder_floor (hL : 0 < L) (z : ℕ) (T : RegisterBus.Clock.Plan) : work z ≤ (feeder L z T).2.length := by sorry

theorem feeder_width (q : ℕ) (T : RegisterBus.Clock.Plan) :
    (feeder L q T).1 = (feeder L q (fun _ _ => false)).1 := by sorry

theorem feeder_unpad (hL : 0 < L) (T : ℕ → RegisterBus.Clock.Plan)
    (ht : RegisterBus.Clock.Indexed (fun z => T z.unpair.1)) :
    Printed (fun q => feeder L q (T (extend q))) := by sorry

theorem ready_print (hL : 0 < L) {u : ℕ → ℝ}
    (ht : RegisterBus.Clock.Indexed (fun z => deviceTable L funded u z.unpair.1)) :
    Printed (ready L u) := by sorry

theorem available (hL : 0 < L) : ∃ u : ℕ → ℝ, RegisterBus.Schedule.Good funded u ∧ Printed (ready L u) := by sorry

end Prepare.Wide
end FourierSchur.CircuitPrinter

end
end

-- Register Bus Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single indexed Boolean table serves all supported columns, all
interpolation nodes and all requests in the stated time range. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7200
noncomputable section
namespace FourierSchur.RegisterBus.Schedule
open CircuitPrinter InteractionLayerNext
open InteractionLayerShare (FullFamily)
open QueryNarrow (Supported)
open InteractionLayerLedger (evolveAll)
open Set
variable {N M d D w a b i j : ℕ}

theorem enclosed (hab : a ≤ b) (N i j : ℕ) :
    node N a b i j ∈ Icc (-((a:ℝ)/b)) 0 := by sorry

variable [Timing]
theorem time_range (hab : a ≤ b) (h : D*((a:ℝ)/b) ≤ (N:ℝ)^Timing.power) (i j : ℕ) :
    -1 ≤ node N a b i j ∧ node N a b i j ≤ 0 ∧
      D*|node N a b i j| ≤ (N:ℝ)^Timing.power := by sorry

def Covers (u : ℕ → ℝ) :=
  ∀ {N M d D w a b i j : ℕ} [Nonempty (Fin d)],
    least ≤ N → 0 < d → d ≤ D → M ≤ D^2 → w ≤ D →
    (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
    a ≤ b → D*((a:ℝ)/b) ≤ (N:ℝ)^Timing.power → j < pLevel N →
    ∀ {X : Type} (v : FullFamily M d X), (∀ k l, Supported w (v k l)) →
      Track N M d D w (-(D:ℝ)*node N a b i j) (rowClock u (request N M d w D a b) i j)
        v (evolveAll (node N a b i j) v)

theorem Good.covers {u : ℕ → ℝ} (hu : Good funded u) : Covers u := by sorry

theorem supply :
    ∃ u : ℕ → ℝ, Clock.Indexed (fun z => table funded u z.unpair.1) ∧ Covers u := by sorry

theorem supply_device (m : ℕ) :
    ∃ u : ℕ → ℝ, Clock.Indexed (fun z => deviceTable m funded u z.unpair.1) ∧ Covers u := by sorry

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Access
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact action of one plane of a printed pulse. Every clock value
occurs in the same statement, using the same input circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.RetainedRegisters.Address
open Model RegisterBus RegisterBus.Schedule CircuitPrinter
open Prepare (headSize payload path)
open NandCompiler (ket join)
open BitCircuit (code)

variable [Timing] {t q i : ℕ}

def cells (q : ℕ) := payload q + (1 + headSize q)
def fields (q : ℕ) := Prepare.target (payload q) (1+headSize q) (2*limit q) (width q)

def header (u : ℕ → ℝ) (q i : ℕ) (s : Bool) (k : Fin (limit q+1)) :=
  join (code k) (Clock.pair (digits q) (enabled q k.val)
    (if s then (if enabled q k.val then ((2:ℝ)^i)⁻¹ * u (CircuitPrinter.extend q) else 0) else 0))

theorem loaded (t : ℕ) (u : ℕ → ℝ) (q i : ℕ) :
    physical t u (Nat.pair q i) =
      panel q (activeRows t u (larger (Nat.pair q i))) (idleRows (larger (Nat.pair q i))) := by sorry

theorem idle_row (q z : ℕ) (hz : req z = q) (k : Fin (limit q+1)) :
    Clock.row (idleRows z) k.val (width q) =
      join (code k) (Clock.pair (digits q) (enabled q k.val) 0) := by sorry

theorem select (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t) (s : Bool)
    (k : Fin (limit q+1)) :
    (if s then Clock.row (activeRows t u (larger (Nat.pair q i))) k.val (width q)
          else Clock.row (idleRows (larger (Nat.pair q i))) k.val (width q)) =
      header u q i s k := by sorry

theorem room (t : ℕ) (u : ℕ → ℝ) (q i : ℕ) :
    cells q ≤ (physical t u (Nat.pair q i)).1 ∧
    fields q ≤ (physical t u (Nat.pair q i)).1 := by sorry

attribute [local irreducible] activeRows idleRows limit physical mask payload path

theorem run_physical (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t)
    (x : Bits (payload q)) (s : Bool) (k : Fin (limit q+1)) (y : Bits (headSize q))
    (hk : ∀ j, y j = k.val.testBit j.val)
    (hin : cells q ≤ (physical t u (Nat.pair q i)).1)
    (hout : fields q ≤ (physical t u (Nat.pair q i)).1) :
    run (physical t u (Nat.pair q i)).2 (ReachPad hin (ket (join x (Choice.key s y)))) =
      ReachPad hout (ket (Prepare.encoded (Choice.key s y) x (header u q i s k)
        (Panel.value (limit q) (path q) (mask q) k.val))) := by sorry

end FourierSchur.RetainedRegisters.Address

end
end

-- Interaction Layer General Face
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Registers on the two sides of the load transformation. The same
signed time and arm bits appear in the preserved low-order tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive FullFamily collect)
open RegisterBus.Clock (header)
open NandCompiler (join)
open BitCircuit (code)
open scoped Classical

variable {M d : ℕ} {X : Type}

def stamp (N : ℕ) (en : ℕ → Bool) (τ : ℝ) (k : ℕ) :=
  RegisterBus.Clock.pair (Slot.bits N) (en k) (if en k then τ else 0)

def headTag (N : ℕ) (en : ℕ → Bool) (τ : ℝ) (z : X × Positive M) :
    Bits (header (Slot.bits N) M) :=
  join (code z.2.val) (stamp N en τ z.2.val.val)

def arms (M h : ℕ) (on : ℕ → Bool) (k : Positive M) :=
  Panel.value M h on k.val.val

def keep (N h : ℕ) (on en : ℕ → Bool) (τ : ℝ) (z : X × Positive M) :=
  join (headTag N en τ z) (arms M h on z.2)

def bus (N h : ℕ) (on en : ℕ → Bool) (τ : ℝ) (hd : 1 ≤ d)
    (a : X → ℂ) (x : FullFamily M d X) :=
  collect a (RegisterBus.packed hd (arms M h on) (headTag N en τ) x)

def turnBus (N : ℕ) (en : ℕ → Bool) (τ : ℝ) (hd : 1 ≤ d)
    (a : X → ℂ) (x : FullFamily M d X) :=
  bus N 0 (fun _ => false) en τ hd a x

def cutBus (N i : ℕ) (en : ℕ → Bool) (τ : ℝ) (hd : 1 ≤ d)
    (a : X → ℂ) (x : FullFamily M d X) :=
  bus N (i/Nat.clog 2 d) en en τ hd a x

def turnTarget (N g e j : ℕ) (b : Bool) (en : ℕ → Bool) (τ : ℝ) (hd : 1 ≤ d)
    (a : X → ℂ) (x : FullFamily M d X) :=
  turnState N hd g e j b en τ (keep N 0 (fun _ => false) en τ) a x

def cutTarget (N i : ℕ) (en : ℕ → Bool) (τ : ℝ) (hd : 1 ≤ d)
    (hm : i % Nat.clog 2 d ≤ Nat.clog 2 d) (rs : InteractionLayerLink.Strips M d)
    (a : X → ℂ) (x : FullFamily M d X) :=
  cutState N hd hm rs (fun k => if en k.val.val then -τ else 0)
    (keep N (i/Nat.clog 2 d) en en τ) a x

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Cut
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The enable bit selects the phase arms and the signed time on the
same cut. The clock here is the actual printed real, including when
its value happens to be zero on an enabled branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open InteractionLayerShare (FullFamily Positive)
open InteractionLayerLedger.Comb (tree)
open InteractionLayerNext (bandCount)
open InteractionLayerLink (Branch applyPhase)
open RegisterBus (Fired changed)
open CircuitPrinter (cuts)
open CircuitPrinter.Panel (Assigned)
open QueryCutLevelRows (Cuts)
open QuerySegmentsLayer (Full)
open QuerySegmentsRows (cut)
open ElementaryFixed (val)
attribute [local instance 2500] InnerProductSpace.toNormedSpace
attribute [local irreducible] QueryFlow.Y QueryFlow.pulses QueryFlow.coord QueryFlow.chart
  QueryFlow.embed QueryFlow.skewOp QueryFlow.global
open scoped Classical

variable {M k d D w m : ℕ} {X : Type} {τ : ℝ} {j : Fin 3}

theorem cut_branch {xs : QueryKey.Layer (PrefixCoordinates.Sites k) d}
    {x y : X → Full k d} (hr : Cuts xs)
    (h : RegisterBus.Action w m (cut D xs) j τ x y) :
    Branch D w j xs (-τ) x y := by sorry

theorem cut_rows {x y : FullFamily M d X} {g : Fin (bandCount M)} {i : Fin (cuts M d)}
    {en : ℕ → Bool}
    (h : ∀ k : Positive M, Fired D w m (g,.inr (i,j)) (en k.val.val) τ (x k) (y k)) :
    ∃ xs : InteractionLayerCommonPhase.Rows M d, Assigned xs en i.val ∧
      ∀ k : Positive M, Branch D w j (xs k) (if en k.val.val then -τ else 0) (x k) (y k) := by sorry

theorem changed_cancel (xs : InteractionLayerCommonPhase.Rows M d) (j : Fin 3)
    (x : FullFamily M d X) : changed xs j false (changed xs j true x) = x := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Ordering Circuit Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two halves of a contiguous alphabet bank. These coordinates do
not use a chosen enumeration of the finite set of sites. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model NandCompiler
open PrefixCoordinates (β Sites)
open BitCircuit (code width)
open Tableaux (Word)
open LabelConversion (Packed)
open EffectiveLibraryBits
open scoped Classical
variable {M n d : ℕ}

def sumSites (M : ℕ) : Sites M ≃ Fin M ⊕ Fin M where
  toFun t := if t.1 then Sum.inr t.2 else Sum.inl t.2
  invFun t := t.elim (fun i => (false,i)) (fun i => (true,i))
  left_inv t := by rcases t with ⟨b,i⟩; cases b <;> rfl
  right_inv t := by cases t <;> rfl

def halves (M : ℕ) : Sites M ≃ Fin (2*M) :=
  (sumSites M).trans (finSumFinEquiv.trans (finCongr (two_mul M).symm))

theorem halves_left (i : Fin M) : (halves M (false,i)).val = i.val := by sorry

theorem halves_right (i : Fin M) : (halves M (true,i)).val = M+i.val := by sorry

def sitePosition (M : ℕ) (b : Bool) (i : ℕ) := if b then M+i else i
def siteSide (M i : ℕ) := !decide (i < M)
def siteOffset (M i : ℕ) := if i < M then i else i-M

theorem halves_position (t : Sites M) :
    (halves M t).val = sitePosition M t.1 t.2.val := by sorry

theorem halves_inverse (i : Fin (2*M)) :
    ((halves M).symm i).1 = siteSide M i.val ∧
      ((halves M).symm i).2.val = siteOffset M i.val := by sorry

theorem sitePosition_fast {α : Type} [Data α] {m i : α → ℕ} {b : α → Bool}
    (hm : Fast m) (hb : Fast b) (hi : Fast i) :
    Fast (fun q => sitePosition (m q) (b q) (i q)) := by sorry

theorem siteSide_fast {α : Type} [Data α] {m i : α → ℕ}
    (hm : Fast m) (hi : Fast i) : Fast (fun q => siteSide (m q) (i q)) := by sorry

theorem siteOffset_fast {α : Type} [Data α] {m i : α → ℕ}
    (hm : Fast m) (hi : Fast i) : Fast (fun q => siteOffset (m q) (i q)) := by sorry

def concat (x y : Word M d) : Word (2*M) d := (β M d).symm (x,y) ∘ (halves M).symm

theorem concat_index (x y : Word M d) (b : Bool) (i : Fin M) :
    concat x y (halves M (b,i)) = (if b then y else x) i := by sorry

theorem concat_width (M n : ℕ) : M*n+M*n = (2*M)*n := by sorry

theorem concat_code (x y : Word M d) :
    code (Packed.mk (concat x y)) ∘ finCongr (concat_width M (Nat.clog 2 d)) =
      join (code (Packed.mk x)) (code (Packed.mk y)) := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Circuit Printer Planes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain a digital clock during each installed call. A plane uses the
shared primary register, its reverse and exactly one unguarded pulse.
The chronological loop reads the integer bit before the fractions. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open RegisterBus.Schedule (Timing width width_fast limit limit_fast)
open RegisterBus (itemPhase itemPhase_printed)
open RetainedRegisters.Address (physical physical_print)
open OriginalAlphabet.Hot.Actual (pair_nat)
variable [Timing] {V B : Family} {u : ℕ → ℝ}

def middle (V B : Family) (t z : ℕ) :=
  chain (chain (itemPhase width true z)
    (frame B (itemPulse V (t+2) (retainAt width)) z)) (itemPhase width false z)

def one (V B : Family) (u : ℕ → ℝ) (t : ℕ) :=
  frame (physical t u) (fun q => attach 1 0 1 (middle V B t q.unpair.1))

def shot (V B : Family) (u : ℕ → ℝ) (t : ℕ) (z a i : ℕ) :=
  attach a (Prepare.payload z) i (one V B u t (Nat.pair z i))

def extent (t z a : ℕ) := a + limit z * work z ^ (t+20)

def full (V B : Family) (u : ℕ → ℝ) (t q : ℕ) :=
  stream (extent t q.unpair.1 q.unpair.2) q.unpair.2
    (shot V B u t q.unpair.1 q.unpair.2)

omit [Timing] in
theorem middle_printed (hv : Printed V) (hb : Printed B) (t : ℕ) :
    Printed (middle V B t) := by sorry

theorem one_printed (hv : Printed V) (hb : Printed B) (hu : Exact u) (t : ℕ) :
    Printed (one V B u t) := by sorry

theorem shot_printed (hv : Printed V) (hb : Printed B) (hu : Exact u) (t : ℕ)
    {Z A I : ℕ → ℕ} (hz : Fast Z) (ha : Fast A) (hi : Fast I) :
    Printed (fun q => shot V B u t (Z q) (A q) (I q)) := by sorry

theorem full_eq (V B : Family) (u : ℕ → ℝ) (t z a : ℕ) :
    full V B u t (Nat.pair z a) = stream (extent t z a) a (shot V B u t z a) := by sorry

theorem full_printed (hv : Printed V) (hb : Printed B) (hu : Exact u) (t : ℕ) :
    Printed (full V B u t) := by sorry

theorem generated (hv : Printed V) (hb : Printed B) (t : ℕ) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧ Exact u ∧ Printed (full V B u t) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Interaction Layer General Wiring
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The load port is specified on the clock and arm layout itself.
Its alphabet scratch space follows the printable order RegisterLoading.tag. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive FullFamily)
open InteractionLayerLedger.Comb (enumerate)
open InteractionLayerLength (UnitInput)
open RegisterBus.Schedule (active)
open scoped Classical

variable {M d : ℕ} {X : Type}

def cutPacked (N i : ℕ) (en : ℕ → Bool) (τ : ℝ) (hd : 1 ≤ d)
    (hm : i % Nat.clog 2 d ≤ Nat.clog 2 d) (rs : InteractionLayerLink.Strips M d)
    (a : X → ℂ) (x : FullFamily M d X) :=
  cutReordered N hd hm (RegisterLoading.retag _ M d) rs
    (fun k => if en k.val.val then -τ else 0) (keep N (i/Nat.clog 2 d) en en τ) a x

def TurnLayout [RegisterBus.Schedule.Timing] (B : Family) (H N M d w D a b : ℕ) (hd : 1 ≤ d) :=
  ∀ i j r c, ∀ g : Fin (bandCount M), ∀ side : Bool, ∀ e l : Fin (bandCount M),
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    let en := active N M d r c s
    ∀ τ : ℝ, ∀ α : UnitInput M d w → ℂ, ∀ x : FullFamily M d (UnitInput M d w),
      PortAction (B z).2 (turnBus H en τ hd α x)
        (turnTarget H g.val e.val l.val side en τ hd α x) 0

def CutLayout [RegisterBus.Schedule.Timing] (B : Family) (H N M d w D a b : ℕ) (hd : 1 ≤ d) :=
  ∀ i j r c, ∀ g : Fin (bandCount M), ∀ l : Fin (cuts M d), ∀ p : Fin 3,
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    let en := active N M d r c s
    ∀ τ : ℝ, ∀ α : UnitInput M d w → ℂ, ∀ x : FullFamily M d (UnitInput M d w),
      ∀ rs : InteractionLayerLink.Strips M d, Panel.Assigned rs en l.val →
      ∀ hm : l.val % Nat.clog 2 d ≤ Nat.clog 2 d,
      PortAction (B z).2 (cutBus H l.val en τ hd α x) (cutPacked H l.val en τ hd hm rs α x) 0

abbrev Turns (B : Family) (N M d w D a b : ℕ) (hd : 1 ≤ d) :=
  TurnLayout B N N M d w D a b hd

abbrev Splits (B : Family) (N M d w D a b : ℕ) (hd : 1 ≤ d) :=
  CutLayout B N N M d w D a b hd

end FourierSchur.InteractionLayerGeneral

end
end

-- Ordering Circuit Register
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reversible removal of the second copy of the length. Both words are
placed next to each other at the low addresses of the target register.
One additional clean wire allows the same printer even for empty words. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order.Register
open Model NandCompiler SmallUniform
open Model.Generation EffectiveLibraryBits SmallEraseTM
variable {h p : ℕ}

abbrev before (h p : ℕ) := (h+p)+(h+p)
abbrev after (h p : ℕ) := (p+p)+h

def down (h p : ℕ) : ℕ → ℕ :=
  joinAt (after h p)
    (joinAt (p+p) (joinAt p (fun i => h+i) (fun i => h+p+h+i)) id)
    (fun i => before h p+i)

def up (h p : ℕ) : ℕ → ℕ :=
  joinAt (before h p)
    (joinAt (h+p) (joinAt h (fun i => p+p+i) id)
      (joinAt h (fun i => p+p+i) (fun i => p+i)))
    (fun i => after h p+i)

theorem down_safe (h p : ℕ) : Accepts (before h p+1+2) (after h p+1) (down h p) := by sorry

theorem up_safe (h p : ℕ) : Accepts (after h p+1+2) (before h p+1) (up h p) := by sorry

def dropRule (h p : ℕ) := tapRule (down_safe h p)
def copyRule (h p : ℕ) := tapRule (up_safe h p)

theorem drop_read (k : Bits h) (x y : Bits p) (b : Bits 1) :
    (dropRule h p).Maps (join (join (join k x) (join k y)) b)
      (join (join (join x y) k) b) := by sorry

theorem copy_read (k : Bits h) (x y : Bits p) (b : Bits 1) :
    (copyRule h p).Maps (join (join (join x y) k) b)
      (join (join (join k x) (join k y)) b) := by sorry

def room (h p : ℕ) := before h p + 1 + (after h p + 1) + 3

theorem space (h p : ℕ) : before h p + 1 + (after h p + 1) + 2 < room h p := by sorry

def route (h p : ℕ) : Circuit (room h p) :=
  wireBridge (dropRule h p) (copyRule h p) (Nat.succ_pos _) (Nat.succ_pos _) (space h p)

theorem fee (h p : ℕ) : 1 ≤ (route h p).length ∧
    (route h p).length ≤ 51+4*h+6*p := by sorry

theorem run_route (k : Bits h) (x y : Bits p)
    (hi : before h p ≤ room h p) (ho : after h p ≤ room h p) :
    run (route h p) (ReachPad hi (ket (join (join k x) (join k y)))) =
      ReachPad ho (ket (join (join x y) k)) := by sorry

section
variable {H P : ℕ → ℕ}

theorem before_fast (hh : Fast H) (hp : Fast P) :
    Fast (fun q => before (H q) (P q)) := by sorry

theorem after_fast (hh : Fast H) (hp : Fast P) :
    Fast (fun q => after (H q) (P q)) := by sorry

theorem room_fast (hh : Fast H) (hp : Fast P) :
    Fast (fun q => room (H q) (P q)) := by sorry

theorem taps_fast {F : ℕ → ℕ} (hf : Fast F) : TableBits (fun q i => F q+i) := by sorry

theorem low_fast : TableBits (fun _ : ℕ => id) := by sorry

theorem down_fast (hh : Fast H) (hp : Fast P) :
    TableBits (fun q => down (H q) (P q)) := by sorry

theorem up_fast (hh : Fast H) (hp : Fast P) :
    TableBits (fun q => up (H q) (P q)) := by sorry

theorem printed (hh : Fast H) (hp : Fast P) :
    Uniform parameters (fun q => room (H q) (P q)) (fun q => route (H q) (P q)) := by sorry

theorem reverse_printed (hh : Fast H) (hp : Fast P) :
    Uniform parameters (fun q => room (H q) (P q)) (fun q => dagger (route (H q) (P q))) := by sorry

end
end FourierSchur.InteractionLayerNext.Order.Register

end
end

-- Register Loading Mark
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Marking any encoded scan input, whether it is a turn key or a
cut key. The stable sort and all auxiliary rows are included. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow
open QueryScan (Input marks)
open BitCircuit (code)
variable {n z m w : ℕ} {A : DataBank} {v : ℕ → Bool}

def markCount (m w : ℕ) := scanCount m w + sweepCount m w
def markRows (n z m w : ℕ) (A : DataBank) :=
  let B := scanBank n m w A
  concatAt (scanCount m w) (InteractionLayerWindow.scanRows n m w A)
    (sweepRows (n+scanCount m w) z m w (keyBank 1 m B) (placeBank 1 B) (firstSide B))

def markBank (n z m w : ℕ) (A : DataBank) :=
  let B := scanBank n m w A
  sweepBank (n+scanCount m w) z m w (placeBank 1 B) (firstSide B)

theorem mark_safe (hz : z+2 ≤ n) (ha : Available n m (w+1) A) :
    Live n (markCount m w) (markRows n z m w A) ∧
    Available (n+markCount m w) m (markWidth m) (markBank n z m w A) := by sorry

theorem mark_run (q : Input m w) (hz : FixedPair v z)
    (ha : ∀ i, Reads v (A i.val) (code (q i)))
    (hr : Runs n (markCount m w) (markRows n z m w A) v) :
    ∀ i, Reads v (markBank n z m w A i.val) (code (marks q i)) := by sorry

section
open A2TM EffectiveLibraryBits
variable {n z m w : ℕ → ℕ} {A : ℕ → DataBank}

theorem markCount_fast (hm : Fast m) (hw : Fast w) :
    Fast (fun q => markCount (m q) (w q)) := by sorry

theorem markRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hw : Fast w)
    (ha : BinaryBank A) : TableRows (fun q => markRows (n q) (z q) (m q) (w q) (A q)) := by sorry

theorem markBank_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hw : Fast w)
    (ha : BinaryBank A) : BinaryBank (fun q => markBank (n q) (z q) (m q) (w q) (A q)) := by sorry

end
end FourierSchur.RegisterLoading

end
end

-- Register Bus Turn Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single comparison at each site chooses between an active rotation
key and an isolated singleton. All sites share the actual enable bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RegisterLoading
open InteractionLayerAddress InteractionLayerWindow SmallUniform
open InteractionLayerShare (ordering)
open BitCircuit (code)
open CircuitPrinter.Panel (lane span mask)
open scoped Classical

abbrev turnWidth (M g : ℕ) := TurnPair.width M g + 1
abbrev turnStep (M g : ℕ) := CircuitPrinter.Panel.span (Nat.clog 2 (M+1)) (turnWidth M g) 0
def turnCost (M g : ℕ) := turnStep M g * (2*M)
def turnBank (n M g : ℕ) : DataBank := fun i =>
  muxWord (mask (n + turnStep M g * i) (Nat.clog 2 (M+1)) (turnWidth M g) 0)

def turnKeys (n M g e j : ℕ) (side : Bool) (K : ℕ → ℕ) (en : ℕ) :=
  tile (turnStep M g) (fun i =>
    lane (n + turnStep M g * i) (Nat.clog 2 (M+1)) (turnWidth M g) 0 en K
      (fun _ => TurnPair.edge M e i)
      (fun _ => TurnPair.word (TurnPair.width M g) (TurnPair.record M g e j i side))
      (TurnPair.word (TurnPair.width M g) (TurnPair.off g i)))

variable {n M g e j en : ℕ} {side : Bool} {K : ℕ → ℕ} {v : ℕ → Bool}

theorem turnBank_before (n M g : ℕ) :
    Available (n+turnCost M g) (2*M) (turnWidth M g) (turnBank n M g) := by sorry

theorem turnKeys_safe (hg : Accepts n (Nat.clog 2 (M+1)) K) (hen : en < n)
    (g e j : ℕ) (side : Bool) : Live n (turnCost M g) (turnKeys n M g e j side K en) := by sorry

theorem turnKeys_run {k : Fin (M+1)} (hk : Reads v K (code k))
    (hr : Runs n (turnCost M g) (turnKeys n M g e j side K en) v) :
    ∀ i : Fin (2*M), Reads v (turnBank n M g i.val)
      (code (readKeys (ordering M) e side (InteractionLayerCommon.index g j) (v en) k i)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Circuit Printer Planes Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact tariff for physical insertion of a bit, per plane. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open RegisterBus.Schedule (Timing width limit)
open RetainedRegisters.Address (physical)
open Prepare (alphabet payload path headSize pair_budget)
open QueryPhysical (Library)
variable [Timing] {V B : Family} {u : ℕ → ℝ} {lib : Library} {δ : ℝ}
  {N M d D w G R r c j k α β z : ℕ}

theorem panel_budget (t : ℕ) (u : ℕ → ℝ) (z i : ℕ)
    (hN : QueryPulseThreshold.threshold ((1:ℝ)+4+6) 1 10 ≤ work z)
    (hp : Slot.bits 1 ≤ work z)
    (hm : 0 < limit z) (hM : (limit z:ℝ) ≤ Real.exp (work z))
    (hd : (alphabet z:ℝ) ≤ Real.exp (work z)) :
    width z ≤ limit z * work z ^ 10 ∧
    boundedAt (physical t u) (Nat.pair z i) (limit z * work z ^ 11) := by sorry

theorem one_trace (hi : Installed V lib N M D G R δ)
    (ht : 11 ≤ t) (hp : Slot.bits 1 ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    {l : ℕ}
    (hb : boundedAt B (itemKey (request N M d w D α β) l j r c k) (M*N^t)) (i : ℕ) :
    let z := itemKey (request N M d w D α β) l j r c k
    ∃ v, Trace V lib N M d D (M*N^(t+20)) (cap M D N (t+20))
      (one V B u t (Nat.pair z i)) v := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes Script
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The retained register size travels with the public binary key.
The same register is reused across rows, cycles, bands and calls. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open OriginalAlphabet.Hot.Actual (pair_nat)
open InteractionLayerGeneral (sweep script iterations)
open RegisterBus.Schedule (Timing)
variable [Timing] {V B : Family} {u : ℕ → ℝ}

def item (V B : Family) (u : ℕ → ℝ) (t a z : ℕ) :=
  full V B u t (Nat.pair z a)

def digital (V B : Family) (u : ℕ → ℝ) (t p s q : ℕ) :=
  script (item V B u t q.unpair.2) p s q.unpair.1

theorem digital_pair (V B : Family) (u : ℕ → ℝ) (t p s q a : ℕ) :
    digital V B u t p s (Nat.pair q a) = script (item V B u t a) p s q := by sorry

omit [Timing] in
theorem stream_params {F : ℕ → Family} {w r : ℕ → ℕ}
    (hw : Fast w) (hr : Fast r)
    (hf : Printed (fun z : ℕ => F z.unpair.1 z.unpair.2)) :
    Printed (fun z => stream (w z) (r z) (F z)) := by sorry

theorem sweep_params (hv : Printed V) (hb : Printed B) (hu : Exact u)
    (t p s : ℕ) {Z A : ℕ → ℕ} (hz : Fast Z) (ha : Fast A) :
    Printed (fun q => sweep (item V B u t (A q)) p s (Z q)) := by sorry

theorem issue_params (hv : Printed V) (hb : Printed B) (hu : Exact u)
    (t p s : ℕ) {Q A R : ℕ → ℕ} (hq : Fast Q) (ha : Fast A) (hr : Fast R) :
    Printed (fun z => issue (sweep (item V B u t (A z)) p s) (Q z) (R z)) := by sorry

theorem digital_printed (hv : Printed V) (hb : Printed B) (hu : Exact u)
    (t p s : ℕ) : Printed (digital V B u t p s) := by sorry

theorem digital_width (V B : Family) (u : ℕ → ℝ) (t p s N M d w D h l a : ℕ) :
    (digital V B u t p s (Nat.pair (request N M d w D h l) a)).1 = M*N^s+1 := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The first plane is the integer bit. Later planes are binary
fractions in decreasing order. All spectator bits stay in situ. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open RegisterBus.Schedule (Timing)
open SchurControl (store)
open Prepare (payload headSize)
variable [Timing] {V B : Family} {u : ℕ → ℝ} {z : ℕ}
  {J : Type} [Fintype J] {τ : J → Bits a} {ε : ℝ}

theorem room (t z i : ℕ) :
    payload z + (1 + headSize z) ≤ (one V B u t (Nat.pair z i)).1 := by sorry

attribute [local irreducible] payload headSize one extent

theorem full_step (hτ : Function.Injective τ)
    (hb : payload z = b) (hn : headSize z = n)
    (hw : a + (b + n) ≤ extent t z a + 1)
    (hf : ∀ i < a, (shot V B u t z a i).1 ≤ extent t z a + 1)
    (x : ℕ → J → Space (b + n))
    (hx : ∀ i < a, ‖store τ (x i)‖ ≤ 1) (hε : 0 ≤ ε)
    (he : ∀ i : Fin a, ∀ j, step (one V B u t (Nat.pair z i.val))
      (insert b n (τ j i) (x i.val j))
      (insert b n (τ j i) (x (i.val+1) j))
      (ε*‖x i.val j‖)) :
    step (full V B u t (Nat.pair z a)) (store τ (x 0)) (store τ (x a)) (a*(2*ε)) := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Bus Lift Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both physical loaders use the spectator bits and the actual ordered
slot permutation. Basis certificates quantify over every full input word. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive ordering FullFamily)
open InteractionLayerLedger.Comb (enumerate)
open RegisterBus.Schedule (active)
open InteractionLayerAddress (readKeys)
open InteractionLayerRoute (fullBits)
open InteractionLayerEvolve (clocks cutBits cutTag)
open PrefixCoordinates (Sites)
open scoped Classical
variable {M N d w D a b : ℕ}

def headerAt (N : ℕ) (en : ℕ → Bool) (τ : ℝ) (k : Positive M) :=
  headTag N en τ ((),k)

def turnOutput (N g e j : ℕ) (side : Bool) (en : ℕ → Bool) (τ : ℝ) (hd : 1 ≤ d)
    (k : Positive M) (x : Sites M → Fin d) :=
  let t := if en k.val.val then -τ else 0
  let z := readKeys (ordering M) e side (InteractionLayerCommon.index g j) (en k.val.val) k.val
  let u := fullBits (Slot.bits N) (fun _ => t) z (ordering M) ⟨0,hd⟩ (fun _ => false) x
  Slot.rows₀ (Slot.bits N) (Slot.payload u) (keep N 0 (fun _ => false) en τ ((),k))
    (Slot.orderedTable M (Slot.two d d))

def cutOutput (N i : ℕ) (en : ℕ → Bool) (τ : ℝ) (rs : InteractionLayerLink.Strips M d)
    (k : Positive M) (x : Sites M → Fin d) :=
  let t := if en k.val.val then -τ else 0
  let m := i % Nat.clog 2 d
  let r := InteractionLayerLink.full rs k
  let z := QueryKey.encode (ordering M) r m (x ∘ ordering M)
  let u := cutBits (Slot.bits N) (clocks t) (ordering M) Prod.fst r m z x
  let tag := cutTag (ordering M) z x (keep N (i/Nat.clog 2 d) en en τ ((),k))
  Slot.rows₀ (Slot.bits N) (Slot.payload u) (RegisterLoading.retag _ M d tag)
    (Slot.orderedTable M (Slot.widthsAt d m))

def BasisTurns (B : Family) (N M d w D a b : ℕ) (hd : 1 ≤ d) :=
  ∀ i j r c, ∀ g : Fin (bandCount M), ∀ side : Bool, ∀ e l : Fin (bandCount M),
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    let en := active N M d r c s
    ∀ τ : ℝ, RegisterBus.basisPort (arms M 0 (fun _ => false)) (headerAt N en τ)
      (turnOutput N g.val e.val l.val side en τ hd) (B z).2

def BasisSplits (B : Family) (N M d w D a b : ℕ) :=
  ∀ i j r c, ∀ g : Fin (bandCount M), ∀ l : Fin (cuts M d), ∀ p : Fin 3,
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    let en := active N M d r c s
    ∀ τ : ℝ, ∀ rs : InteractionLayerLink.Strips M d, Panel.Assigned rs en l.val →
      RegisterBus.basisPort (arms M (l.val/Nat.clog 2 d) en) (headerAt N en τ)
        (cutOutput N l.val en τ rs) (B z).2

variable {B : Family} {hd : 1 ≤ d}

theorem BasisTurns.lift (h : BasisTurns B N M d w D a b hd) :
    Turns B N M d w D a b hd := by sorry

theorem BasisSplits.lift (h : BasisSplits B N M d w D a b) (hd : 1 ≤ d) :
    Splits B N M d w D a b hd := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Real
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both signed phase sweeps and the middle pulse are taken from the
same item address, with the same retained tag. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter QueryPhysical
open InteractionLayerShare (Positive FullFamily)

open InteractionLayerLedger.Comb (enumerate)
open RegisterBus (Fired itemPhase changed)
open RegisterBus.Clock (header)
open scoped Classical

variable {N M d w D m t G R : ℕ} {V : Family} {lib : Library} {X : Type}
  {δ τ : ℝ} {x y : FullFamily M d X} {en : ℕ → Bool}

theorem turn_phase (hm : 0 < M) (hd : 1 ≤ d) (N w D a b i j r c : ℕ)
    (g : Fin (bandCount M)) (side : Bool) (e l : Fin (bandCount M)) (back : Bool)
    (en : ℕ → Bool) (τ : ℝ) (α : X → ℂ) (x : FullFamily M d X) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    PortAction (itemPhase RegisterBus.Schedule.width back z).2
      (turnBus N en τ hd α x) (turnBus N en τ hd α x) 0 := by sorry

theorem cut_phase (hm : 0 < M) (hd : 2 ≤ d) (N w D a b i j r c : ℕ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3) (back : Bool)
    (en : ℕ → Bool) (τ : ℝ) {rs : InteractionLayerLink.Strips M d}
    (ha : Panel.Assigned rs en l.val) (α : X → ℂ) (x : FullFamily M d X) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    PortAction (itemPhase RegisterBus.Schedule.width back z).2
      (cutBus N l.val en τ (by omega : 1 ≤ d) α x)
      (cutBus N l.val en τ (by omega) α (changed rs p back x)) 0 := by sorry

theorem turn_device (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    {g : Fin (bandCount M)} {side : Bool} {e l : Fin (bandCount M)}
    (h : ∀ k : Positive M, Fired D w m (g,.inl (side,e,l)) (en k.val.val) τ (x k) (y k)) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (itemPulse V t (retainAt RegisterBus.Schedule.width) z)
      (turnTarget N g.val e.val l.val side en τ hd α x)
      (turnTarget N g.val e.val l.val side en τ hd α y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

theorem cut_device (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3)
    (hk : l.val % Nat.clog 2 d ≤ Nat.clog 2 d)
    {rs : InteractionLayerLink.Strips M d} (ha : Panel.Assigned rs en l.val)
    (hb : ∀ k, InteractionLayerLink.Branch D w p (rs k)
      (if en k.val.val then -τ else 0) (x k) (y k)) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (itemPulse V t (retainAt RegisterBus.Schedule.width) z)
      (cutPacked N l.val en τ hd hk rs α (changed rs p true x))
      (cutPacked N l.val en τ hd hk rs α (changed rs p true y))
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Ordering Circuit Packed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single packed boundary for the rectangle, variable-length column and
alphabet reduction. The coordinates on both sides of each physical interface
are the same. The equivalence to the original function encoding occurs only
in the comparison of logical states. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model PulseRoutePlace
open NandCompiler (ket join)
open BitCircuit (code width)
open CutWidthProjection (Inputs)
open LabelConversion (Packed)
open Tableaux (Word)
open scoped Classical
variable {M d w : ℕ}

theorem payload_packed (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    payload hd k x = code (Packed.mk (padded hd k x)) := by sorry

theorem concrete_word (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    join (code k) ((concreteEncoding (Fin M) (Fin d)).code (padded hd k x) ∘
      finCongr (congrArg (· * width (Fin d)) (Fintype.card_fin M).symm)) =
      word hd k x := by sorry

def side (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) : RowHalvingPrint.Block M d :=
  (k,⟨padded hd k x⟩)

theorem word_code (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    word hd k x = code (side hd k x) := by sorry

theorem pair_code (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d) :
    pair hd k x y = code (side hd k x,side hd k y) := by sorry

def output (hd : 1 ≤ d) (q : RectEncoder.Label M d w) : Space (pairSize M d) :=
  ∑ x, ∑ y, RectTrace.W1 q.val.2.2.1 q.val.2.2.2 q.property.1 x y •
    ket (pair hd q.val.1 x y)

theorem output_eq (hd : 1 ≤ d) (q : RectEncoder.Label M d w) :
    transport (order M d).symm (RectEncoder.output hd q) = output hd q := by sorry

theorem output_label (hd : 1 ≤ d) (q : Inputs M d w) :
    output hd (AppendPort.label q) = column hd 1 q := by sorry

def load (hd : 1 ≤ d) (a : InteractionLayerLength.Amps M d) : Space (pairSize M d) :=
  ∑ j : InteractionLayerLength.Block M d, a j.1 j.2 • ket (pair hd j.1 j.2.1 j.2.2)

theorem load_eq (hd : 1 ≤ d) (a : InteractionLayerLength.Amps M d) :
    transport (order M d).symm (InteractionLayerLength.load hd a) = load hd a := by sorry

theorem column_sum (hd : 1 ≤ d) (t : ℝ) (x : Inputs M d w → ℂ) :
    ∑ q, x q • column hd t q = load hd (InteractionLayerLength.encoded t
      (InteractionLayerLength.extend x)) := by sorry

theorem column_norm (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (x : Inputs M d w → ℂ) :
    ‖∑ q, x q • column (by omega) t q‖^2 = ∑ q, ‖x q‖^2 := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Register Loading Directory
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A generated sorted join by bucket rank. The answer consists of both
the validity bit and a payload that is zero whenever the rank is absent. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryScan (Input bits marks)
open InteractionLayerRoute (ticket HeaderKey directory)
open QueryCapacity (buckets)
open QueryCapacityPack (Letters)
open Capacity (idx Index)
open BitCircuit (code width Encoding)
open RectMark (addr)
variable {n z a b K N M w : ℕ} {X Y : DataBank} {v : ℕ → Bool}

/-- Typed wire reading of the natural-number address corresponding to a label. -/
theorem encoded_addr {A : Type} [Encoding A] {x : A} {p : ℕ → ℕ} (h : Reads v p (code x)) :
    Encodes v (width A) p (addr x).val := by sorry

def pin (z i : ℕ) := joinAt 1 (fun _ => z+1) (fixedWord z i)
def requestCount (M N b : ℕ) := lookupCount (2*M) N (1+bits (2*M)) b
def ask (n z M N b : ℕ) (X Y : DataBank) :=
  lookupRows n (2*M) N (1+bits (2*M)) b X Y (pin z)
def valid (n M N b : ℕ) := lookupFlag n (2*M) N (1+bits (2*M)) b
def value (n M N b : ℕ) := lookupBank n (2*M) N (1+bits (2*M)) b

theorem pins_safe (hz : z+2 ≤ n) (M N : ℕ) : Available n N (1+bits (2*M)) (pin z) := by sorry

theorem pins_run (hx : FixedPair v z) (hn : N ≤ 4*M) :
    Carries v (pin z) (fun i : Fin N => addr (true,idx (2*M) i.val)) := by sorry

section
variable (hz : z+2 ≤ n) (hx : Available n (2*M) (1+bits (2*M)) X) (hy : Available n (2*M) b Y)
include hz hx hy

theorem ask_safe (N : ℕ) : Live n (requestCount M N b) (ask n z M N b X Y) := by sorry

theorem ask_before (N : ℕ) :
    Accepts (n+requestCount M N b) N (valid n M N b) ∧
    Available (n+requestCount M N b) N b (value n M N b) := by sorry

omit hz hx hy in
theorem ask_run (q : Input (2*M) w) (K : ℕ) (t : Letters (2*M) b)
    (hn : N ≤ 4*M) (hp : FixedPair v z)
    (ht : ∀ i : Fin (2*M), Reads v (X i.val) (code (ticket q K i))) (hv : Carries v Y t)
    (hr : Runs n (requestCount M N b) (ask n z M N b X Y) v) :
    ∀ i : Fin N, v (valid n M N b i.val) = (InteractionLayerRoute.search q K N t i).1 ∧
      Encodes v b (value n M N b i.val) (InteractionLayerRoute.search q K N t i).2.val := by sorry

end

section
variable {n m k a b : ℕ → ℕ} {X Y A : ℕ → DataBank}

theorem lookupCount_fast (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    Fast (fun q => lookupCount (m q) (k q) (a q) (b q)) := by sorry

theorem lookupFlag_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    TableBits (fun q => lookupFlag (n q) (m q) (k q) (a q) (b q)) := by sorry

theorem lookupBase_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    TableBits (fun q => lookupBase (n q) (m q) (k q) (a q) (b q)) := by sorry

theorem lookupBank_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    BinaryBank (fun q => lookupBank (n q) (m q) (k q) (a q) (b q)) := by sorry

theorem payloads_fast (hn : Fast n) (hm : Fast m) (hy : BinaryBank Y) :
    BinaryBank (fun q => payloads (n q) (m q) (Y q)) := by sorry

theorem lookupRows_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b)
    (hx : BinaryBank X) (hy : BinaryBank Y) (hu : BinaryBank A) :
    TableRows (fun q => lookupRows (n q) (m q) (k q) (a q) (b q) (X q) (Y q) (A q)) := by sorry

end

end FourierSchur.RegisterLoading

end
end

-- Register Loading Tag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same address banks are used in the forward and inverse sorted
joins. An absent slot cannot alias a live row, including row zero. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryScan (Input bits marks)
open InteractionLayerRoute (Head Pick heads)
open QueryCapacityPack (Letters row pos face)
open Capacity (idx Index)
open BitCircuit (code width Encoding)
open RectMark (addr)
variable {n z b K N M w : ℕ} {A H : DataBank} {v : ℕ → Bool}

theorem head_width (M : ℕ) : width (Head M) = 1+bits (2*M) := by sorry

theorem pick_width (M : ℕ) : width (Pick M) = 1+bits (2*M)+(bits (2*M)+1) := by sorry

def itemTag (z M : ℕ) (A : DataBank) (i : ℕ) :=
  let t := bits (2*M)
  let B := beyond t (A i)
  joinAt (width (Head M)) (joinAt 1 (fun _ => z+1) (A i)) (joinAt t (beyond 1 B) B)

def slotTag (z M K : ℕ) (H : DataBank) (c : Bool) (i : ℕ) :=
  joinAt (width (Head M)) (H (i/K)) (joinAt (bits (2*M)) (fixedWord z (i%K))
    (fun _ => bitAddr z c))

theorem itemTag_safe (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A) :
    Available n (2*M) (width (Pick M)) (itemTag z M A) := by sorry

theorem slotTag_safe (hz : z+2 ≤ n) (hh : Available n N (width (Head M)) H) (K : ℕ) (c : Bool) :
    Available n (N*K) (width (Pick M)) (slotTag z M K H c) := by sorry

theorem itemTag_read (q : Input (2*M) w) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i))) (i : Fin (2*M)) :
    Reads v (itemTag z M A i.val) (code
      (((true,addr (row (marks q) i)) : Head M),pos (marks q) i,face (marks q) i)) := by sorry

theorem slotTag_read (q : Input (2*M) w) (hz : FixedPair v z) (hk : K ≤ 2*(2*M))
    (hh : ∀ i : Fin N, Reads v (H i.val) (code (heads q K N i))) (c : Bool) (i : Fin (N*K)) :
    let a := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).symm i
    Reads v (slotTag z M K H c i.val) (code (heads q K N a.1,idx (2*M) a.2.val,c)) := by sorry

section
variable {z M K : ℕ → ℕ} {A H : ℕ → DataBank} {c : ℕ → Bool}

theorem head_fast (hm : Fast M) : Fast (fun q => width (Head (M q))) := by sorry

theorem pick_fast (hm : Fast M) : Fast (fun q => width (Pick (M q))) := by sorry

theorem itemTag_fast (hz : Fast z) (hm : Fast M) (ha : BinaryBank A) :
    BinaryBank (fun q => itemTag (z q) (M q) (A q)) := by sorry

theorem slotTag_fast (hz : Fast z) (hm : Fast M) (hk : Fast K) (hh : BinaryBank H) (hc : Fast c) :
    BinaryBank (fun q => slotTag (z q) (M q) (K q) (H q) (c q)) := by sorry

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary-address generation and two-sided billing for the same slot loader. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.RegisterLoading
open Model Model.Generation SmallUniform A2TM EffectiveLibraryBits InteractionLayerWindow
open SmallEraseTM (parameters)
open InteractionLayerNext (Printed Trace)
variable {n a b c w s h : ℕ → ℕ} {X Y Z : ℕ → ℕ → ℕ}

theorem conj_fast (hn : Fast n) (ha : Fast a) (hb : Fast b) :
    TableRows (fun q => conjunction (n q) (a q) (b q)) := by sorry

theorem screen_fast (hn : Fast n) (ha : Fast a) (hx : TableBits X) :
    TableRows (fun q => screen (n q) (a q) (X q)) := by sorry

theorem channel_fast (hn : Fast n) : TableBits (fun q => channel (n q)) := by sorry

theorem append_fast {A B : ℕ → ℕ → Step} (hn : Fast n) (ha : TableRows A) (hb : TableRows B) :
    TableRows (fun q => concatAt (n q) (A q) (B q)) := by sorry

theorem runRows_fast (hn : Fast n) (hw : Fast w) (ha : Fast a) (hb : Fast b) (hc : Fast c)
    (hx : TableBits X) (hy : TableBits Y) (hz : TableBits Z) :
    TableRows (fun q => runRows (n q) (w q) (a q) (b q) (c q) (X q) (Y q) (Z q)) := by sorry

theorem bank_fast (hn : Fast n) (hw : Fast w) (hs : Fast s) :
    TableBits (fun q => bank (n q) (w q) (s q)) := by sorry

variable (hw : Fast w) (hs : Fast s) (hh : Fast h)

include hw hs hh

theorem input_fast : Fast (fun q => input (w q) (s q) (h q)) := by sorry

theorem span_fast : Fast (fun q => span (w q) (s q) (h q)) := by sorry

theorem steps_fast : Fast (fun q => steps (w q) (s q) (h q)) := by sorry

theorem rows_fast : TableRows (fun q => rows (w q) (s q) (h q)) := by sorry

theorem outputs_fast : TableBits (fun q => outputs (w q) (s q) (h q)) := by sorry

def device (w s h : ℕ) : Σ n, Circuit n := ⟨space w s h,circuit w s h⟩

theorem printed : Printed (fun q => device (w q) (s q) (h q)) := by sorry

omit hw hs hh in
theorem trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N M d D : ℕ} {H : ℝ}
    (w s h : ℕ) : Trace V lib N M d D (96*(w+s+h+1)) H (device w s h) [] := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Bus Turn Keys TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Static addressing is binary, with powers evaluated only on the
clipped stage and the clipped group index. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.RegisterLoading
open InteractionLayerWindow SmallUniform A2TM EffectiveLibraryBits
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open CircuitPrinter.Panel (FieldFast)
namespace TurnPair
variable {α : Type} [Data α] {M g e j i x p w : α → ℕ} {a b : α → Bool} {t : α → ℕ × Bool}

theorem pos_fast (hm : Fast M) (hi : Fast i) :
    Fast (fun q => pos (M q) (i q)) := by sorry

theorem edge_fast (hm : Fast M) (he : Small e) (hi : Fast i) :
    Fast (fun q => edge (M q) (e q) (i q)) := by sorry

theorem hop_small (hg : Small g) (hj : Fast j) : Small (fun q => hop (g q) (j q)) := by sorry

theorem same_fast (ha : Fast a) (hb : Fast b) : Fast (fun q => decide (a q = b q)) := by sorry

theorem raw_fast (hg : Small g) (hx : Fast x) (hp : Small p) (hi : Fast i)
    (hb : Fast b) (ha : Fast a) :
    Fast (fun q => raw (g q) (x q) (p q) (i q) (b q) (a q)) := by sorry

theorem record_fast (hm : Fast M) (hg : Small g) (he : Small e) (hj : Fast j)
    (hi : Fast i) (hb : Fast b) :
    Fast (fun q => record (M q) (g q) (e q) (j q) (i q) (b q)) := by sorry

theorem word_fast (hw : Fast w) (ht : Fast t) (hi : Fast i) :
    Fast (fun q => word (w q) (t q) (i q)) := by sorry

theorem width_fast (hm : Fast M) (hg : Small g) : Fast (fun q => width (M q) (g q)) := by sorry

end TurnPair

variable {M g e j n en : ℕ → ℕ} {side : ℕ → Bool} {K : ℕ → ℕ → ℕ}

theorem turnStep_fast (hm : Fast M) (hg : Small g) : Fast (fun q => turnStep (M q) (g q)) := by sorry

theorem turnCost_fast (hm : Fast M) (hg : Small g) : Fast (fun q => turnCost (M q) (g q)) := by sorry

theorem turnBank_fast (hn : Fast n) (hm : Fast M) (hg : Small g) :
    BinaryBank (fun q => turnBank (n q) (M q) (g q)) := by sorry

theorem turnKeys_fast (hn : Fast n) (hm : Fast M) (hg : Small g) (he : Small e)
    (hj : Fast j) (hb : Fast side) (hk : TableBits K) (hen : Fast en) :
    TableRows (fun q => turnKeys (n q) (M q) (g q) (e q) (j q) (side q) (K q) (en q)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Bus Turn Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Total number of NAND gates for the rotation key bank, including
the idle and duplicate-control cases. -/
set_option autoImplicit false
set_option maxHeartbeats 410000
noncomputable section
namespace FourierSchur.RegisterLoading
variable {M g : ℕ}

theorem turnWidth_le (hm : 0 < M) (hg : g ≤ Nat.clog 2 M) :
    turnWidth M g ≤ Nat.clog 2 (4*M)+1 := by sorry

theorem turnCost_le (hm : 0 < M) (hg : g ≤ Nat.clog 2 M) :
    turnCost M g ≤ 36*M*(Nat.clog 2 (4*M)+1) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Circuit Printer Planes Bill
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One chronological trace for all clock bits at a single band,
with a charge independent of the number of possible label values. -/
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.CircuitPrinter.Planes
open Model Control ShuffleLift InteractionLayerNext
open NandCompiler (ket join zeros clean_ket)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open SmallUniform (nplus nprod npow uniform_place binary_k)
open EffectiveLibraryBinary (nat_lt nat_eq nat_sub)
open scoped Classical
variable {a b i m n t : ℕ}

open RegisterBus.Schedule (Timing limit)
open QueryPhysical (Library)
variable [Timing] {V B : Family} {u : ℕ → ℝ} {lib : Library} {δ : ℝ}
  {N M d D w G R r c j k α β z : ℕ}

def exponent (t : ℕ) := t+21+t+2

omit [Timing] in
theorem extent_item (N M d D w α β l j r c k t a : ℕ) :
    extent t (itemKey (request N M d w D α β) l j r c k) a =
      a + M*N^(t+20) := by sorry

theorem full_trace (hi : Installed V lib N M D G R δ)
    (ht : 11 ≤ t) (hp : Slot.bits 1 ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (ha : a ≤ N^t) {l : ℕ}
    (hb : boundedAt B (itemKey (request N M d w D α β) l j r c k) (M*N^t)) :
    let z := itemKey (request N M d w D α β) l j r c k
    ∃ v, Trace V lib N M d D (M*N^exponent t) (cap M D N (exponent t))
      (full V B u t (Nat.pair z a)) v := by sorry

end FourierSchur.CircuitPrinter.Planes

end
end

-- Main Swap Load Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common loader handles the default timing and also a wire clock
with any fixed positive precision multiplier. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading.Guard
open InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerShare (Positive ordering FullFamily)
open InteractionLayerLedger.Comb (enumerate)
open RegisterBus.Schedule (active)
open InteractionLayerAddress (readKeys)
open InteractionLayerRoute (fullBits)
open InteractionLayerEvolve (clocks cutBits cutTag)
open PrefixCoordinates (Sites)
open scoped Classical
variable [RegisterBus.Schedule.Timing] {H M N d w D a b : ℕ}

def TurnRows (B : Family) (H N M d w D a b : ℕ) (hd : 1 ≤ d) :=
  ∀ i j r c, ∀ g : Fin (bandCount M), ∀ side : Bool, ∀ e l : Fin (bandCount M),
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    let en := active N M d r c s
    ∀ τ : ℝ, RegisterBus.basisPort (arms M 0 (fun _ => false)) (headerAt H en τ)
      (turnOutput H g.val e.val l.val side en τ hd) (B z).2

def CutRows (B : Family) (H N M d w D a b : ℕ) :=
  ∀ i j r c, ∀ g : Fin (bandCount M), ∀ l : Fin (cuts M d), ∀ p : Fin 3,
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    let en := active N M d r c s
    ∀ τ : ℝ, ∀ rs : InteractionLayerLink.Strips M d, Panel.Assigned rs en l.val →
      RegisterBus.basisPort (arms M (l.val/Nat.clog 2 d) en) (headerAt H en τ)
        (cutOutput H l.val en τ rs) (B z).2

variable {B : Family} {hd : 1 ≤ d}

theorem TurnRows.lift (h : TurnRows B H N M d w D a b hd) :
    TurnLayout B H N M d w D a b hd := by sorry

theorem CutRows.lift (h : CutRows B H N M d w D a b) (hd : 1 ≤ d) :
    CutLayout B H N M d w D a b hd := by sorry

end FourierSchur.RegisterLoading.Guard

end
end

-- Ordering Circuit Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The installed length interface. The packed input, both exact runs,
the two transcripts and the binary machine refer to the very same list.
The low word of the compact state is the array read by the query printer. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model NandCompiler SmallUniform
open BitCircuit (code width)
open Tableaux (Word)
open LabelConversion (Packed)
open CutWidthProjection (Inputs)
open RowHalvingPrint (headBits)
open EffectiveLibraryBits
open scoped Classical
variable {M d w n m p N : ℕ}

def bank (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d) : Word (2*M) d :=
  concat (padded hd k x) (padded hd k y)

def compactSize (M d : ℕ) := (2*M)*Nat.clog 2 d + headBits M

def compact (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d) :
    Bits (compactSize M d) :=
  join (code (Packed.mk (bank hd k x y))) (code k)

theorem compact_at (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d)
    (b : Bool) (i : Fin M) (t : Fin (Nat.clog 2 d)) :
    compact hd k x y (left _ (headBits M) (finProdFinEquiv (halves M (b,i),t))) =
      if h : i.val < k.val then ((if b then y else x) ⟨i,h⟩).val.testBit t.val else false := by sorry

theorem compact_head (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d)
    (i : Fin (headBits M)) :
    compact hd k x y (right ((2*M)*Nat.clog 2 d) _ i) = k.val.testBit i.val := by sorry

theorem same_bits (e : n = m) {x : Bits n} {y : Bits m}
    (h : y ∘ finCongr e = x) (b : Bits p)
    (hx : n+p ≤ N) (hy : m+p ≤ N) :
    ReachPad hx (ket (join x b)) = ReachPad hy (ket (join y b)) := by sorry

def gather (M d : ℕ) : Σ n, Circuit n :=
  ⟨Register.room (headBits M) (M*Nat.clog 2 d),Register.route (headBits M) (M*Nat.clog 2 d)⟩

theorem gather_left (M d : ℕ) : pairSize M d ≤ (gather M d).1 := by sorry

theorem gather_right (M d : ℕ) : compactSize M d ≤ (gather M d).1 := by sorry

theorem gather_run (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d)
    (hi : pairSize M d ≤ (gather M d).1) (ho : compactSize M d ≤ (gather M d).1) :
    run (gather M d).2 (ReachPad hi (ket (pair hd k x y))) =
      ReachPad ho (ket (compact hd k x y)) := by sorry

theorem scatter_run (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d)
    (hi : pairSize M d ≤ (gather M d).1) (ho : compactSize M d ≤ (gather M d).1) :
    run (dagger (gather M d).2) (ReachPad ho (ket (compact hd k x y))) =
      ReachPad hi (ket (pair hd k x y)) := by sorry

def compactColumn (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d w) : Space (compactSize M d) :=
  ∑ x, ∑ y, HeckeFactor.encode q.1.val d t (x,y) q.2.val • ket (compact hd q.1 x y)

theorem gather_columns (hd : 1 ≤ d) (t : ℝ) :
    PortAction (gather M d).2 (column (M:=M) (w:=w) hd t) (compactColumn hd t) 0 := by sorry

theorem scatter_columns (hd : 1 ≤ d) (t : ℝ) :
    PortAction (dagger (gather M d).2) (compactColumn (M:=M) (w:=w) hd t) (column hd t) 0 := by sorry

theorem gather_output (hd : 1 ≤ d) :
    PortAction (gather M d).2 (fun q : Inputs M d w => output hd (AppendPort.label q))
      (compactColumn hd 1) 0 := by sorry

def compactLoad (hd : 1 ≤ d) (a : InteractionLayerLength.Amps M d) : Space (compactSize M d) :=
  ∑ j : InteractionLayerLength.Block M d, a j.1 j.2 • ket (compact hd j.1 j.2.1 j.2.2)

theorem gather_load (M : ℕ) (hd : 1 ≤ d) :
    PortAction (gather M d).2 (load (M:=M) hd) (compactLoad hd) 0 := by sorry

def gatherBill (M d : ℕ) := 51+4*headBits M+6*(M*Nat.clog 2 d)

theorem gather_fee (M d : ℕ) :
    (gather M d).1 ≤ gatherBill M d ∧
      1 ≤ (gather M d).2.length ∧ (gather M d).2.length ≤ gatherBill M d := by sorry

theorem gather_trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {D : ℕ} {H : ℝ}
    (M d : ℕ) :
    Trace V lib N M d D (gatherBill M d) H (gather M d) [] := by sorry

theorem gather_printed {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b) :
    Printed (fun q => gather (a q) (b q)) := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Register Loading Book
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Scan real representative tickets, then sort by the eligible rank.
For any attached payload this returns precisely the physical directory
validity and value bits, including all unused positions. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open QueryScan (Input bits marks)
open QueryCapacity (buckets)
open QueryCapacityPack (Letters)
open InteractionLayerRoute (Head search serial heads)
open BitCircuit (code width)
variable {n z K M N b w : ℕ} {A Y : DataBank} {v : ℕ → Bool}

def bookCount (M N b : ℕ) := ticketCost (2*M) + requestCount M N b
def bookRows (n z M N K b : ℕ) (A Y : DataBank) :=
  concatAt (ticketCost (2*M)) (ticketRows n z (2*M) K A)
    (ask (n+ticketCost (2*M)) z M N b (ticketBank n (2*M)) Y)
def bookFlag (n M N b : ℕ) := valid (n+ticketCost (2*M)) M N b
def bookWord (n M N b : ℕ) := value (n+ticketCost (2*M)) M N b
def bookCell (n M N b i : ℕ) :=
  joinAt 1 (fun _ => bookFlag n M N b i) (bookWord n M N b i)

theorem book_safe (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A)
    (hy : Available n (2*M) b Y) (N K : ℕ) :
    Live n (bookCount M N b) (bookRows n z M N K b A Y) := by sorry

theorem book_before (hz : z+2 ≤ n) (hy : Available n (2*M) b Y) (N : ℕ) :
    Available (n+bookCount M N b) N (1+b) (bookCell n M N b) := by sorry

theorem readWord {X : ℕ → ℕ} {x : RoutingRecord.Word b} (h : Encodes v b X x.val) :
    Reads v X (code x) := by sorry

theorem book_run (q : Input (2*M) w) (hk : K ∈ buckets M) (hn : N ≤ 4*M)
    (t : Letters (2*M) b) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i))) (hy : Carries v Y t)
    (hr : Runs n (bookCount M N b) (bookRows n z M N K b A Y) v) (i : Fin N) :
    Reads v (bookCell n M N b i.val) (code (search q K N t i)) := by sorry

theorem serial_run (hz : FixedPair v z) (M : ℕ) : Carries v (fixedWord z) (serial M) := by sorry

def indexRows (n z M N K : ℕ) (A : DataBank) := bookRows n z M N K (bits (2*M)) A (fixedWord z)
def indexCount (M N : ℕ) := bookCount M N (bits (2*M))
def indexCell (n M N : ℕ) := bookCell n M N (bits (2*M))

theorem index_safe (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A) (N K : ℕ) :
    Live n (indexCount M N) (indexRows n z M N K A) := by sorry

theorem index_before (hz : z+2 ≤ n) (M N : ℕ) :
    Available (n+indexCount M N) N (width (Head M)) (indexCell n M N) := by sorry

theorem index_run (q : Input (2*M) w) (hk : K ∈ buckets M) (hn : N ≤ 4*M)
    (hz : FixedPair v z) (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hr : Runs n (indexCount M N) (indexRows n z M N K A) v) (i : Fin N) :
    Reads v (indexCell n M N i.val) (code (heads q K N i)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The raw input words of the emitted controller and the actual Hot.rows
slot layout. The interval offset has been removed by the sorted read. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading
open Model OriginalAlphabet NandCompiler InteractionLayerRoute
open BitCircuit (code)
open InteractionLayerNext.Slot (code₀ payload payload_at)
open ElementaryFixed (W quant)
variable {p K j b M m d w N : ℕ}

def masks (l r : Bits K) : Bits ((K+K)*1) :=
  (GridTensorCore.read (Hot.rows (K+K) 1)).symm (fun i => code (join l r i))

def letters (x : Fin (K+K) → Fin j) : Bits ((K+K)*Nat.clog 2 j) :=
  (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).symm (fun i => code (x i))

theorem masks_off (K : ℕ) :
    masks (zeros K) (zeros K) = zeros ((K+K)*1) := by sorry

theorem letters_off (K : ℕ) (hj : 0 < j) :
    letters (fun _ : Fin (K+K) => (⟨0,hj⟩ : Fin j)) = zeros ((K+K)*Nat.clog 2 j) := by sorry

def located (hj : 0 < j) (r : Patch K b) (i : Fin (K+K)) :=
  digit hj (InteractionLayerRoute.field r i).2

def maskInput (r : Patch K b) := masks (fun i => (r.2.1 i).1) (fun i => (r.2.2 i).1)

def cutInput (hj : 0 < j) (t : ClockPair p) (r : Patch K b) :=
  raw r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
    (code t.1) (code t.2) (maskInput r) (letters (located hj r))

theorem masks_enabled (r : Patch K b) :
    (fun i => enable r.1 && maskInput r i) =
      masks (fun i => enable r.1 && (r.2.1 i).1) (fun i => enable r.1 && (r.2.2 i).1) := by sorry

theorem letters_enabled (hj : 0 < j) (r : Patch K b) :
    (fun i => enable r.1 && letters (located hj r) i) = letters (readDigit hj r) := by sorry

theorem cut_word (hj : 0 < j) (t : ClockPair p) (r : Patch K b) :
    out r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
      (code t.1) (code t.2) (maskInput r) (letters (located hj r)) =
      code₀ (build hj t r) := by sorry

abbrev inputSlot (p K j : ℕ) := input (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)
abbrev load (p K j : ℕ) := circuit (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)
abbrev ports (p K j : ℕ) := target (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)
abbrev src (p K j : ℕ) := base (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)
abbrev scratch (p K j : ℕ) := temp (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)
abbrev wires (p K j : ℕ) := space (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)

def Writes (v : Bits (wires p K j)) (u : Bits (InteractionLayerNext.Slot.width p K j)) :=
  ∃ y, run (load p K j) (ket v) = ket y ∧ run (dagger (load p K j)) (ket y) = ket v ∧
    Frame (ports p K j) v y ∧
    ∀ i, y (ports p K j i) = (v (ports p K j i) ^^ join u (zeros 1) i)

theorem load_build (hj : 0 < j) (t : ClockPair p) (r : Patch K b) (v : Bits (wires p K j))
    (hi : ∀ i, v (src p K j i) = cutInput hj t r i) (ht : ZeroOn (scratch p K j) v) :
    Writes (p:=p) (K:=K) (j:=j) v (code₀ (build hj t r)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Site TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary access to the dynamic panel selector, with positions for
the arm index, live flag, side, and idle-row fallback. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6300
noncomputable section
namespace FourierSchur.RegisterLoading.Site
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
open InteractionLayerFlag (stepCount_fast stepOut_fast wideRows_fast)
variable {n z m d i : ℕ → ℕ} {P L U : ℕ → ℕ → ℕ}

theorem head_fast (hm : Fast m) : Fast (fun q => head (m q)) := by sorry

theorem fee_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => fee (m q) (d q)) := by sorry

theorem field_fast (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hp : TableBits P) (hl : TableBits L) (hu : TableBits U) :
    TableBits (fun q => field (z q) (m q) (d q) (P q) (L q) (U q)) := by sorry

theorem cell_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hp : TableBits P) :
    TableBits (fun q => cell (n q) (m q) (d q) (P q)) := by sorry

theorem rows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d) (hi : Fast i)
    (hp : TableBits P) (hl : TableBits L) (hu : TableBits U) :
    TableRows (fun q => rows (n q) (z q) (m q) (d q) (i q) (P q) (L q) (U q)) := by sorry

end FourierSchur.RegisterLoading.Site

end
end

-- Ordering Circuit Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Request-level interface for the entrance and exit of the ordered
deformation program. Both directions use only the capacity and alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5900
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerNext.Order
open Model PulseRoutePlace
open InteractionLayerLength (Amps Block UnitInput encoded extend)
open CutWidthProjection (Inputs)
open scoped Classical
variable {M d N s w : ℕ}

def adapter (q : ℕ) := gather (reqM q) (reqd q)

theorem adapter_printed : Printed adapter := by sorry

theorem adapter_request (N M d w D a b : ℕ) :
    adapter (request N M d w D a b) = gather M d := by sorry

theorem gather_bound (hm : 1 ≤ M) (hn : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) (hs : 4 ≤ s) :
    (gather M d).1 ≤ M*N^s ∧ (gather M d).2.length ≤ M*N^s := by sorry

theorem adapter_columns (N M w D a b : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    PortAction (adapter (request N M d w D a b)).2
      (column (M:=M) (w:=w) hd t) (compactColumn hd t) 0 ∧
    PortAction (Slot.undoCall (adapter (request N M d w D a b))).2
      (compactColumn (M:=M) (w:=w) hd t) (column hd t) 0 := by sorry

theorem adapter_trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {H : ℝ}
    (w D a b : ℕ) (hm : 1 ≤ M) (hn : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) (hs : 4 ≤ s) :
    Trace V lib N M d D (M*N^s) H (adapter (request N M d w D a b)) [] ∧
      Trace V lib N M d D (M*N^s) H (Slot.undoCall (adapter (request N M d w D a b))) [] := by sorry

theorem gather_amplitudes (hd : 1 ≤ d) (z : Amps M d)
    (hi : pairSize M d ≤ (gather M d).1) (ho : compactSize M d ≤ (gather M d).1) :
    run (gather M d).2 (ReachPad hi (load hd z)) = ReachPad ho (compactLoad hd z) := by sorry

theorem compact_sum (hd : 1 ≤ d) (t : ℝ) (x : Inputs M d w → ℂ) :
    ∑ q, x q • compactColumn hd t q = compactLoad hd (encoded t (extend x)) := by sorry

theorem compact_norm (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (x : Inputs M d w → ℂ) :
    ‖∑ q, x q • compactColumn (by omega) t q‖^2 = ∑ q, ‖x q‖^2 := by sorry

theorem adapter_basis (N D a b : ℕ) (hd : 1 ≤ d) (t : ℝ) (x : UnitInput M d w)
    (hi : pairSize M d ≤ (adapter (request N M d w D a b)).1)
    (ho : compactSize M d ≤ (adapter (request N M d w D a b)).1) :
    run (adapter (request N M d w D a b)).2
        (ReachPad hi (transport (order M d).symm (InteractionLayerLength.basis hd t x))) =
      ReachPad ho (compactLoad hd (encoded t (extend x.val))) := by sorry

theorem scatter_result [Nonempty (Fin d)] (hd : 1 ≤ d) (l : List PhaseLogCalls.Query)
    (x : UnitInput M d w) (hi : pairSize M d ≤ (gather M d).1)
    (ho : compactSize M d ≤ (gather M d).1) :
    run (Slot.undoCall (gather M d)).2
      (ReachPad ho (compactLoad hd (InteractionLayerLength.applied l (extend x.val)))) =
    ReachPad hi (transport (order M d).symm (InteractionLayerLength.result hd l x)) := by sorry

end FourierSchur.InteractionLayerNext.Order

end
end

-- Interaction Layer General Packed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The packed ports of the chronological generator carry positive-length
slices and the vacuum on the same register. The four orientations below
are exact transformations of the physical list at its original width. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerGeneral
open Model InteractionLayerNext CircuitPrinter
open InteractionLayerLength (Amps UnitInput applied extend)
open InteractionLayerShare (Positive FullFamily weight)
open InteractionLayerLedger (reflect before action output)
open QuerySegmentsConjugate (bar bar_apply bar_sub bar_norm bar_twice bar_smul run_bar)
open QueryCapacityPack (bar_ket bar_sum)
open QuerySegmentsFlags (mirror gate_start family_unitary)
open InteractionLayerPrice (pad_bar)
open PrefixCoordinates (op β)
open PhaseLogCalls (Query)
open scoped Classical ComplexConjugate

variable {n M d w : ℕ} {v : Σ n, Circuit n} {ε : ℝ} {X : Type}

theorem undo {x y : Space n} (hv : step v x y ε) :
    step (Slot.undoCall v) y x ε := by sorry

theorem reflected {x y : Space n} (hv : step v x y ε) :
    step (Slot.reflectCall v) (bar x) (bar y) ε := by sorry

def amplitudes (a : X → ℂ) (x : FullFamily M d X) (i : X) : Amps M d :=
  fun k u => if hk : 0 < k.val then x ⟨k,hk⟩ i ((β k.val d).symm u) else a i

def packed (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X) :=
  Order.compactLoad hd (amplitudes a x i)

theorem packed_bar (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X) :
    bar (packed hd a x i) = packed hd (fun j => conj (a j)) (fun k j => bar (x k j)) i := by sorry

theorem step_reflected (hd : 1 ≤ d) (b : Bool) (a : X → ℂ) (x y : FullFamily M d X) (i : X)
    (h : step v (packed hd (reflect b a) (fun k j => mirror b (x k j)) i)
      (packed hd (reflect b a) (fun k j => mirror b (y k j)) i) ε) :
    step (if b then Slot.reflectCall v else v) (packed hd a x i) (packed hd a y i) ε := by sorry

variable [Nonempty (Fin d)]

def advance (z : ℝ) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => op k.val.val d (TwoGroupsCoherent.family k.val.val d z) (x k i)

theorem oriented (hd : 1 ≤ d) (q : Query) (a : X → ℂ) (x : FullFamily M d X) (i : X)
    (hs : step v (packed hd (reflect q.conjugate a) (before q x) i)
      (packed hd (reflect q.conjugate a) (advance q.parameter (before q x)) i) ε) :
    step (Slot.selectCall v q.conjugate q.inverse) (packed hd a x i)
      (packed hd a (action q x) i) ε := by sorry

theorem packed_output (hd : 1 ≤ d) (l : List Query) (x : UnitInput M d w) :
    packed hd weight (output l InteractionLayerLedger.data) x =
      Order.compactLoad hd (applied l (extend x.val)) := by sorry

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct basis action on the compact physical input, with matching
field positions in the common phase register. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 7600
noncomputable section
namespace FourierSchur.CircuitPrinter.Prepare
open Model SmallUniform InteractionLayerNext
open NandCompiler (ket join zeros)

open InteractionLayerShare (Clock Positive widened ordering)
open AlphabetMask (Pair)
open OriginalAlphabet.Hot (rows)
open GridTensorCore (read)
open SmallCycleControl (off registers)
variable {M d D h k w n : ℕ} {en : Panel.Field}

theorem same_word (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    Order.bank hd k u.1 u.2 = widened hd k u ∘ ordering M := by sorry

theorem same_row (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    BitCircuit.code (LabelConversion.Packed.mk (Order.bank hd k u.1 u.2)) =
      (read (rows (2*M) (Nat.clog 2 d))).symm
        (fun i => BitCircuit.code ((widened hd k u ∘ ordering M) i)) := by sorry

def armInput (b w M D : ℕ) (en : Panel.Field) :=
  Panel.armRule (b+w) w M D (fun i => b+i) (seq_at _ _) en

theorem armInput_maps {b : ℕ} (x : Bits b) (y : Bits w)
    (hk : ∀ i : Fin w, y i = k.testBit i.val)
    (hi : k ≤ M) (hw : M < 2^w) :
    (armInput b w M D en).Maps (join x y) (Panel.value M D en k) := by sorry

def into (M d D h : ℕ) (en : Panel.Field) (T : RegisterBus.Clock.Plan)
    (hw : 0 < Nat.clog 2 (M+1)) :=
  pack (armInput (2*M*Nat.clog 2 d) _ M D en) T M h hw

theorem fits (M d D h : ℕ) (en : Panel.Field) (T : RegisterBus.Clock.Plan)
    (hw : 0 < Nat.clog 2 (M+1)) :
    Order.compactSize M d ≤ (into M d D h en T hw).1 ∧
    registers M + RegisterBus.input h (2*M) d ≤ (into M d D h en T hw).1 := by sorry

theorem into_word (hd : 1 ≤ d) (l : Clock M) (u : Pair l.val d)
    (D h : ℕ) (en : Panel.Field) (T : RegisterBus.Clock.Plan) (hw : 0 < Nat.clog 2 (M+1))
    (hin : Order.compactSize M d ≤ (into M d D h en T hw).1)
    (hout : registers M + RegisterBus.input h (2*M) d ≤ (into M d D h en T hw).1) :
    run (into M d D h en T hw).2 (ReachPad hin (ket (Order.compact hd l u.1 u.2))) =
      ReachPad hout (ket (join (off l) (RegisterBus.bits (RegisterBus.Clock.row T l.val h)
        (Panel.value M D en l.val) (widened hd l u ∘ ordering M)))) := by sorry

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Register Loading Book TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Random access to individual NANDs and output wire numbers of the
eligible-rank lookup. Both source count and slot count are binary inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
variable {n z K M N b : ℕ → ℕ} {A Y : ℕ → DataBank}

theorem pin_fast (hz : Fast z) : BinaryBank (fun q => pin (z q)) := by sorry

theorem requestCount_fast (hm : Fast M) (hn : Fast N) (hb : Fast b) :
    Fast (fun q => requestCount (M q) (N q) (b q)) := by sorry

theorem ask_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N) (hb : Fast b)
    (ha : BinaryBank A) (hy : BinaryBank Y) :
    TableRows (fun q => ask (n q) (z q) (M q) (N q) (b q) (A q) (Y q)) := by sorry

theorem bookCount_fast (hm : Fast M) (hn : Fast N) (hb : Fast b) :
    Fast (fun q => bookCount (M q) (N q) (b q)) := by sorry

theorem bookRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hb : Fast b) (ha : BinaryBank A) (hy : BinaryBank Y) :
    TableRows (fun q => bookRows (n q) (z q) (M q) (N q) (K q) (b q) (A q) (Y q)) := by sorry

theorem bookCell_fast (hu : Fast n) (hm : Fast M) (hn : Fast N) (hb : Fast b) :
    BinaryBank (fun q => bookCell (n q) (M q) (N q) (b q)) := by sorry

theorem indexCount_fast (hm : Fast M) (hn : Fast N) :
    Fast (fun q => indexCount (M q) (N q)) := by sorry

theorem indexRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (ha : BinaryBank A) : TableRows (fun q => indexRows (n q) (z q) (M q) (N q) (K q) (A q)) := by sorry

theorem indexCell_fast (hu : Fast n) (hm : Fast M) (hn : Fast N) :
    BinaryBank (fun q => indexCell (n q) (M q) (N q)) := by sorry

end FourierSchur.RegisterLoading

end
end

-- Register Loading Dock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both packet kinds use the same printed controller. A turn receives
the sorted indicator/letter array and the sorted clock. A cut receives
the interval's two flags, both arms and the two signed clock values. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5800
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RegisterLoading
open Model OriginalAlphabet NandCompiler InteractionLayerRoute
open InteractionLayerNext.Slot (code₀ payload payload_at)
open QueryCapacity (buckets)
open QueryScan (Input len)
open BitCircuit (code)
open InteractionLayerEvolve (fiber cutBits signAt)
open InteractionLayerDynamic (Buffer sheet packet buffer packet_code packet_sign sheet_exact)
open ElementaryFixed (W quant)
open RectMark (addr digits)
open QueryKey (Static Layer)
open QueryCutLevel (Level)
open QuerySegmentsStatic (Regular)
variable {S : Type} {p K j b M m d w N : ℕ} {e : Fin (2*M) ≃ S} {x : S → Fin d}

def turnInput (r : Buffer N p K d) (q : Fin N) : Bits (inputSlot p K d) :=
  let a := sheet r q
  raw true true false (digits (2*p+4) a.1) (digits (2*p+4) a.1)
    (masks a.2.1 a.2.2.1)
    ((GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 d))).symm
      (fun i => digits (Nat.clog 2 d) (a.2.2.2 i)))

theorem clock_addr (t : W p) : digits (2*p+4) (addr t) = code t := by sorry

theorem letter_addr (x : Fin d) : digits (Nat.clog 2 d) (addr x) = code x := by sorry

section
variable {z : Input (2*M) w} (hd : 1 ≤ d) (hz : ∀ i, len z i ≤ M)
  (hk : K ∈ buckets M) (q : Fin N) (hq : q.val < 4*M/K)

include hz hk hq in
theorem turn_input (t : W p) (e : Fin (2*M) ≃ S) (x : S → Fin d) :
    let a := packet hd z t e x K q.val
    turnInput (buffer z t (x ∘ e) K N) q =
      raw true true false (code a.1.1) (code a.1.1) (masks a.1.2.2.1 a.1.2.2.2)
        (letters a.2) := by sorry

include hz hk hq in
theorem turn_slot (t : ℝ) (e : Fin (2*M) ≃ S) (x : S → Fin d) (v : Bits (wires p K d))
    (hi : ∀ i, v (src p K d i) = turnInput (buffer z (quant p t) (x ∘ e) K N) q i)
    (ht : ZeroOn (scratch p K d) v) :
    Writes (p:=p) (K:=K) (j:=d) v (payload
      (fullBits p (fun _ => t) z e ⟨0,hd⟩ (fun _ => false) x) ⟨K,d,q.val⟩) := by sorry

end

variable [Fintype S] [DecidableEq S]
  {rs : Layer S d} {z : Keys (2*M) d} {o : S → Bool}

theorem cut_slot (hl : Level m rs) (hs : Static rs) (hx : fiber e rs m z x)
    (hz : ∀ i, len z i ≤ M) (hr : Regular o rs)
    (hk : K ∈ buckets M) (q : Fin N) (hq : q.val < 4*M/K)
    (hj : 0 < j) (hd : j ≤ d) (s : Bool → ℝ) (v : Bits (wires p K j))
    (hi : ∀ i, v (src p K j i) =
      cutInput hj (times p s) (scanned K N j (signAt o rs ∘ e) z (x ∘ e) q) i)
    (ht : ZeroOn (scratch p K j) v) :
    Writes (p:=p) (K:=K) (j:=j) v (payload (cutBits p s e o rs m z x) ⟨K,j,q.val⟩) := by sorry

open A2TM SmallUniform EffectiveLibraryBits InteractionLayerNext

def loader (p K j : ℕ) := device (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)

theorem printed_loader {p K j : ℕ → ℕ} (hp : Fast p) (hk : Fast K) (hj : Fast j) :
    Printed (fun q => loader (p q) (K q) (j q)) := by sorry

theorem trace_loader {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N M d D : ℕ}
    {H : ℝ} (p K j : ℕ) :
    Trace V lib N M d D (96*(2*p+4+(K+K)*1+(K+K)*Nat.clog 2 j+1)) H (loader p K j) [] := by sorry

end FourierSchur.RegisterLoading

end
end
