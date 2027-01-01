import FourierSchur.PulseCircuits.CircuitPrinterAssemble
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Interactions.ShareNarrow
import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.PulseCircuits.RegisterBusProgram
import FourierSchur.PulseCircuits.RetainedRegistersPath
import FourierSchur.CircuitAssembly.PhysicalIdle
import FourierSchur.Gaussian.Sign
import FourierSchur.AlphabetCircuits.GridRequestTM
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.Interactions.PhaseLogarithm
import FourierSchur.Interactions.WindowMarks
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.Uniformity.AssemblyTM
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.Interactions.LedgerNarrow
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.RowOperations.RowHalvingScaleLayer
import FourierSchur.Interactions.NextPrintGrid
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.CircuitPrimitives.SmallQFTLog

-- Circuit Printer Cells
section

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
    bits (head M + 3) (window M 0 (val v)) = BitCircuit.code v := by
  funext i
  refine Fin.addCases (m:=head M) (n:=3) ?_ ?_ i
  · intro j
    change atBit (head M) (0+j.val) (val v) =
      Fin.append (BitCircuit.code v.1) (BitCircuit.code v.2) (Fin.castAdd 3 j)
    erw [Fin.append_left,LabelRankBits.code_fin,Nat.zero_add,atBit,if_pos j.isLt]
    rfl
  · intro j
    change atBit (head M) (0+(head M+j.val)) (val v) =
      Fin.append (BitCircuit.code v.1) (BitCircuit.code v.2) (Fin.natAdd (head M) j)
    erw [Fin.append_right,Nat.zero_add]
    fin_cases j <;> simp [atBit,val] <;> rfl

variable {n w M k D : ℕ} {X : ℕ → ℕ} {en : Field} {v : ℕ → Bool}
    {f : Fin (2*M) → Instruction (2*M)}
theorem bank_run (hx : Accepts n w X) (hk : k ≤ M) (hw : M < 2^w)
    (ha : Matches M D k en f) (he : Encodes v w X k)
    (hr : Runs n (cost M w (head M+3)) (bank n w M D X hx en).rows v) :
    Reads v (bank n w M D X hx en).taps
      ((read (rows (2*M) (head M+3))).symm (fun i => BitCircuit.code (f i))) := by
  have ht := extract_run (D:=D) (p:=0) (h:=head M+3) (en:=en) hx hk hw he hr
  simpa only [bank,ha _,instruction] using ht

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
    Reads v (armRule n w M D X hx en).taps (value M D en k) := by
  have ht := extract_run (D:=D) (p:=head M+1) (h:=1) (en:=en) hx hk hw he hr
  intro i
  have hi := ht (rows (2*M) 1 ⟨i,0⟩)
  let U := fun j : Fin (2*M) =>
    bits 1 (window M (head M+1) (if en k then info M D j.val k else empty M))
  have hrw : (read (rows (2*M) 1)).symm U (rows (2*M) 1 ⟨i,0⟩) = U i 0 := by
    rw [← GridTensorCore.read_at (rows (2*M) 1) ((read (rows (2*M) 1)).symm U) i 0,
      Equiv.apply_symm_apply]
  have hs := hi.trans hrw
  have hj : (rows (2*M) 1 ⟨i,0⟩).val = i.val := by
    change 0+1*i.val = i.val
    omega
  rw [hj] at hs
  refine hs.trans ?_
  simp [U,bits,window,atBit,value]

theorem armRule_printed {n w M D : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {en : ℕ → Field}
    (hn : Fast n) (hw : Fast w) (hm : Fast M) (hd : Fast D)
    (hx : TableBits (fun z : ℕ => X z.unpair.1))
    (he : FieldFast (fun z => en z.unpair.1)) (ha : ∀ z, Accepts (n z) (w z) (X z)) :
    WireRule.Printed (fun q => armRule (n q) (w q) (M q) (D q)
      (X q) (ha q) (en q)) :=
  extract_printed hn hw hm hd (nplus (head_fast hm) (fast_const 1))
    (fast_const 1) hx he ha

end FourierSchur.CircuitPrinter.Panel

end
end

-- Retained Registers Address
section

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

theorem base_fast : Fast base :=
  pair_nat (TMPair.unpair.fst.comp TMPair.unpair.fst) TMPair.unpair.snd

theorem req_fast : Fast req := funded_fast.comp base_fast
theorem work_small : Small (fun z => CircuitPrinter.work (req z)) := funded_small.comp base_fast

theorem capped {f g : ℕ → ℕ} (hf : Fast f) (hg : Small g) (t : ℕ) :
    Small (fun z => min (f z) (g z ^ t)) := by
  have h := hg.pow t
  have hm : Fast (fun z => min (f z) (g z ^ t)) :=
    SmallUniform.min_fast.comp (hf.pair h.binary)
  exact small_of_cap hm h (fun z => min_le_right _ _)

theorem bit_small (t : ℕ) : Small (bit t) :=
  capped (f:=fun z => z.unpair.1.unpair.2) (g:=fun z => CircuitPrinter.work (req z))
    (TMPair.unpair.snd.comp TMPair.unpair.fst) work_small t

theorem base_larger (q : ℕ) : base (larger q) = CircuitPrinter.extend q.unpair.1 := by
  simp only [base,larger,unaryIndex,Nat.unpair_pair,padding,CircuitPrinter.extend]

theorem req_larger (q : ℕ) : req (larger q) = q.unpair.1 := by
  rw [req,base_larger,CircuitPrinter.restore]

theorem bit_larger {q i t : ℕ} (hi : i ≤ CircuitPrinter.work q ^ t) :
    bit t (larger (Nat.pair q i)) = i := by
  rw [bit,req_larger,Nat.unpair_pair,larger,unaryIndex,Nat.unpair_pair,Nat.unpair_pair]
  exact min_eq_left hi

theorem recover {U : ℕ → Σ n, Circuit n} (hu : Printed U)
    (hw : Fast (fun q => (U (larger q)).1))
    (hc : ∀ q, padding q ≤ (U (larger q)).2.length) :
    Printed (fun q => U (larger q)) := by
  have hf : Fast padding := CircuitPrinter.work_fast.comp TMPair.unpair.fst
  have ht := uniform_generated_index (f:=larger) hu.2.1 (unaryIndex_print hf hc)
  exact ⟨hw,ht,TMAdjoint.uniform_dagger ht⟩

end FourierSchur.RetainedRegisters.Address

end
end

-- Register Bus Read
section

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

theorem enabled_zero (z : ℕ) : enabled z 0 = false := by simp [enabled,active]

omit [Timing] in
theorem pair_zero (p : ℕ) : Clock.pair p false 0 = zeros (Clock.span p) := by
  have hz : BitCircuit.code (quant p 0) = zeros (2*p+4) := by
    funext i
    change (quant p 0).toNat.testBit i.val = false
    simp [quant]
  rw [Clock.pair,neg_zero,hz,show BitCircuit.code false = zeros 1 from rfl,
    FlagFourier.join_zero,FlagFourier.join_zero]
  rfl

theorem empty_row (u : ℕ → ℝ) (Z : ℕ → ℕ) (z : ℕ) :
    Clock.row (table Z u z) 0 (width (Z z)) = zeros (width (Z z)) := by
  refine (read Z u z 0).trans ?_
  simp only [Fin.val_zero,wave,enabled_zero,Bool.false_eq_true,if_false,pair_zero,
    InteractionLayerLayout.code_zero]
  exact FlagFourier.join_zero _ _

theorem vacuum (u : ℕ → ℝ) (z : ℕ) :
    Clock.row (table funded u (extend z)) 0 (width z) = zeros (width z) := by
  have ht := empty_row u funded (extend z)
  rw [restore] at ht
  exact ht

def node (N a b i j : ℕ) :=
  CircuitPrinter.angle (PhaseTaylorSchedule.cuts (-((a:ℝ)/b)) (nLevel N)) (nLevel N+1) (pLevel N) i j

def rowClock (u : ℕ → ℝ) (q i j r c s : ℕ) :=
  u (extend (itemKey q i j r c s))

theorem node_time (hN : least ≤ N) (hab : a ≤ b) (hj : j < pLevel N) :
    signal (itemKey (request N M d w D a b) i j r c s) =
      value N M d c s (-(D:ℝ) * node N a b i j) := by
  have hh := Numeric.bounded_eq (itemKey (request N M d w D a b) i j r c s)
    (by simpa) (by simpa)
  simp only [signal,hh,sampleAngle,node,steps,limit,requestAt_itemKey,pieceAt_itemKey,
    nodeAt_itemKey,cycleAt_itemKey,bandAt_itemKey,reqN_request,reqM_request,reqd_request,
    reqD_request,reqa_request,reqb_request,max_eq_right hN]

theorem node_active (hN : least ≤ N) (k : ℕ) :
    enabled (itemKey (request N M d w D a b) i j r c s) k = active N M d r c s k := by
  simp [enabled,steps,limit,max_eq_right hN]

theorem accurate (hu : Good funded u) (hN : least ≤ N) (hab : a ≤ b) (hj : j < pLevel N) :
    Accurate N M d (-(D:ℝ) * node N a b i j) (rowClock u (request N M d w D a b) i j) := by
  intro r c s
  have ht := hu (extend (itemKey (request N M d w D a b) i j r c s))
  rw [restore,node_time hN hab hj,steps,requestAt_itemKey,reqN_request,max_eq_right hN] at ht
  exact ht

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Choice
section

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

theorem low (s : Bool) (k : ℕ) : (addr s k).testBit 0 = s := by
  rw [addr,Nat.testBit_zero]
  cases s <;> simp [Nat.add_mod]

theorem high (s : Bool) (k : ℕ) : addr s k / 2 = k := by
  unfold addr
  cases s <;> simp <;> omega

theorem read (s : Bool) (k h : ℕ) (T Z : Clock.Plan) :
    Clock.row (select T Z) (addr s k) h = if s then Clock.row T k h else Clock.row Z k h := by
  funext i
  cases s <;> simp only [Clock.row,select,low,high,if_true,if_false,Bool.false_eq_true]

theorem key_test (s : Bool) {y : Bits w} (hk : ∀ i : Fin w, y i = k.testBit i.val) :
    ∀ j : Fin (1+w), key s y j = (addr s k).testBit j.val := by
  suffices h : key s y = fun j => (addr s k).testBit j.val from congrFun h
  apply bits_ext
  · intro i
    rw [key,join_left]
    change s = (addr s k).testBit i.val
    rw [Subsingleton.elim i 0,Fin.val_zero,low]
  intro i
  rw [key,join_right]
  change y i = (addr s k).testBit (1+i.val)
  rw [Nat.add_comm,Nat.testBit_succ,high,hk]

theorem wires (b w : ℕ) : Accepts (b+(1+w)) w (fun i => b+1+i) := by
  simpa only [Nat.add_assoc] using seq_at (b+1) w

def arms (b w M D : ℕ) (en : Panel.Field) :=
  Panel.armRule (b+(1+w)) w M D (fun i => b+1+i) (wires b w) en

theorem arm_map (s : Bool) (x : Bits b) (y : Bits w)
    (hk : ∀ i : Fin w, y i = k.testBit i.val) (hi : k ≤ M) (hw : M < 2^w) :
    (arms b w M D en).Maps (join x (key s y)) (Panel.value M D en k) := by
  intro v hx hr
  have hy := (at_join.mp (at_join.mp hx).2).2
  rw [Nat.zero_add] at hy
  exact Panel.arms_run (wires b w) hi hw
    (fun j hj => (hy ⟨j,hj⟩).trans (hk ⟨j,hj⟩)) hr

def router (b w M D h : ℕ) (en : Panel.Field) (T Z : Clock.Plan) :=
  Prepare.pack (arms b w M D en) (select T Z) (2*M+1) h (by omega)

theorem run_router (T Z : Clock.Plan) (s : Bool) (x : Bits b) (y : Bits w)
    (hk : ∀ i : Fin w, y i = k.testBit i.val) (hi : k ≤ M) (hw : M < 2^w)
    (hin : b+(1+w) ≤ (router b w M D h en T Z).1)
    (hout : Prepare.target b (1+w) (2*M) h ≤ (router b w M D h en T Z).1) :
    run (router b w M D h en T Z).2 (ReachPad hin (ket (join x (key s y)))) =
      ReachPad hout (ket (Prepare.encoded (key s y) x
        (if s then Clock.row T k h else Clock.row Z k h) (Panel.value M D en k))) := by
  have hi' : addr s k ≤ 2*M+1 := by unfold addr; cases s <;> simp <;> omega
  have hw' : 2*M+1 < 2^(1+w) := by rw [pow_add,pow_one]; omega
  rw [← read]
  exact Prepare.pack_run (select T Z) h (by omega : 0 < 1+w)
    hi' hw' (key_test s hk) (arm_map (D:=D) (en:=en) s x y hk hi hw) hin hout

theorem bound (b w M D h : ℕ) (en : Panel.Field) (T Z : Clock.Plan) :
    (router b w M D h en T Z).2.length ≤
      24*(Panel.cost M w 1 + Clock.count (1+w) h (2*M+1)) +
        (b+(1+w))+2*Prepare.target b (1+w) (2*M) h :=
  Prepare.pack_cost _ _ _ _ _

end FourierSchur.RetainedRegisters.Choice

end
end

-- Circuit Printer Feeder
section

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
theorem headSize_pos (z : ℕ) : 0 < headSize z := Nat.lt_of_succ_le (le_max_left 1 _)
def feeder (z : ℕ) (T : RegisterBus.Clock.Plan) :=
  pack (program z) T (limit z) (width z) (headSize_pos z)
def ready (u : ℕ → ℝ) (z : ℕ) :=
  feeder z (table funded u (extend z))

theorem alphabet_fast : Fast alphabet := reqd_fast.comp requestAt_fast
theorem headSize_fast : Fast headSize :=
  max_fast (fast_const 1) (bandLog_small (nplus limit_fast (fast_const 1))).binary
theorem payload_fast : Fast payload :=
  nprod (nprod (fast_const 2) limit_fast) (bandLog_small alphabet_fast).binary
theorem path_fast : Fast path :=
  quot_fast (cell_fast limit_fast alphabet_fast bandAt_fast) (bandLog_small alphabet_fast).binary
theorem spend_fast : Fast spend :=
  Panel.fee_fast headSize_fast (fast_const 1) limit_fast (bandLog_small limit_fast).binary
attribute [local irreducible] enabled limit alphabet headSize payload path

theorem program_fast {f : ℕ → ℕ} (hf : Fast f) :
    WireRule.Printed (fun z => program (f z)) := by
  have ht := hf.comp TMPair.unpair.fst
  have he : Panel.FieldFast (fun z : ℕ => mask (f z.unpair.1)) :=
    fun {_} hk => ((isTurn_fast limit_fast alphabet_fast bandAt_fast).comp ht).branch
      (fast_const false) (enabled_fast ht hk)
  exact Panel.armRule_printed (X:=fun z i => payload (f z)+i) (en:=fun z => mask (f z))
    (n:=fun z => payload (f z)+headSize (f z)) (w:=fun z => headSize (f z))
    (M:=fun z => limit (f z)) (D:=fun z => path (f z)) ((nplus payload_fast headSize_fast).comp hf)
    (headSize_fast.comp hf) (limit_fast.comp hf) (path_fast.comp hf)
    (side_fast (payload_fast.comp ht)) he (fun _ => seq_at _ _)

theorem feeder_print {f : ℕ → ℕ} {T : ℕ → RegisterBus.Clock.Plan} (hf : Fast f)
    (ht : RegisterBus.Clock.Indexed (fun z => T z.unpair.1)) :
    Printed (fun z => feeder (f z) (T z)) :=
  pack_printed (A:=fun z => program (f z)) (T:=T) (payload_fast.comp hf) (headSize_fast.comp hf)
    ((nprod (fast_const 2) limit_fast).comp hf) (width_fast.comp hf)
    (spend_fast.comp hf) (limit_fast.comp hf) (program_fast hf) ht (fun _ => headSize_pos _)

theorem feeder_floor (z : ℕ) (T : RegisterBus.Clock.Plan) : work z ≤ (feeder z T).2.length := by
  apply le_trans _ (pack_floor (program z) T (headSize_pos z))
  have h : reqN (requestAt z) ≤ RegisterBus.Schedule.digits z := by
    rw [RegisterBus.Schedule.digits,Slot.bits_linear]
    apply Nat.le_mul_of_pos_left
    unfold Slot.bits QueryPulseThreshold.callBits QueryPulseThreshold.bits QueryPrecision.bits
    positivity
  unfold work width RegisterBus.Clock.header RegisterBus.Clock.span
  omega

theorem feeder_width (q : ℕ) (T : RegisterBus.Clock.Plan) :
    (feeder q T).1 = (feeder q (fun _ _ => false)).1 := rfl

theorem feeder_unpad (T : ℕ → RegisterBus.Clock.Plan)
    (ht : RegisterBus.Clock.Indexed (fun z => T z.unpair.1)) :
    Printed (fun q => feeder q (T (extend q))) := by
  have hw := (feeder_print (T:=fun _ _ _ => false) (fast_id (α:=ℕ))
      (fun {_ _} _ _ => fast_const false)).1
  have hu := feeder_print (T:=T) funded_fast ht
  have h₁ : Fast (fun q => (feeder (funded (extend q)) (T (extend q))).1) := by
    simp only [restore,feeder_width]
    exact hw
  have h₂ (q : ℕ) : work q ≤ (feeder (funded (extend q)) (T (extend q))).2.length := by
    rw [restore]
    exact feeder_floor _ _
  have he := unpad (U:=fun z => feeder (funded z) (T z)) hu h₁ h₂
  simp only [restore] at he
  exact he

theorem ready_print {u : ℕ → ℝ}
    (ht : RegisterBus.Clock.Indexed (fun z => table funded u z.unpair.1)) :
    Printed (ready u) := feeder_unpad (table funded u) ht

theorem available : ∃ u : ℕ → ℝ, RegisterBus.Schedule.Good funded u ∧ Printed (ready u) := by
  obtain ⟨u,hu,ht⟩ := RegisterBus.Schedule.print funded_fast funded_small
  exact ⟨u,hu,ready_print ht⟩

end Prepare
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Align
section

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
    localX M i.val = (ordering M i).2.val ∧ east M i.val = (ordering M i).1 := by
  have h := InteractionLayerPanel.position (ordering M i)
  rw [Equiv.symm_apply_apply] at h
  have hm := (ordering M i).2.isLt
  unfold localX east
  cases he : (ordering M i).1 <;> simp [he] at h ⊢ <;> split <;> omega

theorem skip {M k r : ℕ} (x d : ℕ) (b : Bool) (hr : Nat.clog 2 k ≤ r) :
    stack M k x b r d = stack M k x b (Nat.clog 2 k) d := by
  induction r,hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have hu := (Nat.le_pow_clog (by decide : 1 < 2) k).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    have hs : k ≤ fork x r := hu.trans (Nat.le_mul_of_pos_left _ (by omega))
    rw [stack_more,if_neg (not_lt.mpr hs)]
    exact ih

variable {M m i d : ℕ} {k : Clock M} {en : Field} {rs : Layer (Sites k.val) d}

theorem matches_cut (hk : 0 < k.val) (he : en k.val = true)
    (ht : Complete (tree k.val) m i rs) (hc : Cuts rs)
    (hw : ∃ j : Fin d, 2 ≤ (interval (i%m) j).card) :
    Matches M (i/m) k.val en (panel (ordering M) Prod.fst (liftList k rs)) := by
  intro a
  have hr := read_eq hk rfl ht hc hw (ordering M a)
  rw [InteractionLayerPanel.read,Equiv.symm_apply_apply] at hr
  rw [if_pos he,hr,info,(location a).1,(location a).2]
  have h := Nat.clog_mono_right 2 (Nat.le_of_lt_succ k.isLt)
  simp only [eval,skip (M:=M) _ _ _ h]

theorem matches_none (he : en k.val = false) (D : ℕ) :
    Matches M D k.val en (panel (ordering M) Prod.fst (liftList k ([] : Layer (Sites k.val) d))) := by
  intro a
  have hr := InteractionLayerPanel.unobserved k ([] : Layer (Sites k.val) d)
    (ordering M a) (by simp [liftList])
  rw [InteractionLayerPanel.read,Equiv.symm_apply_apply] at hr
  rw [if_neg (by simp [he]),hr]
  rfl

end FourierSchur.CircuitPrinter.Panel

end
end

-- Register Bus Tag
section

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
        (if enabled z k.val then u (extend z) else 0)) := by
  suffices ∀ y, funded y = z →
      Clock.row (table funded u y) k.val (width z) =
        join (BitCircuit.code k) (Clock.pair (digits z) (enabled z k.val)
          (if enabled z k.val then u y else 0)) from this (extend z) (restore z)
  intro y hy
  subst z
  exact read funded u y k

variable {N M d w D a b i j r c s : ℕ}

theorem item_row (u : ℕ → ℝ) (hN : least ≤ N) (k : Fin (M+1)) :
    Clock.row (table funded u (extend (itemKey (request N M d w D a b) i j r c s))) k.val
        (Clock.header (Slot.bits N) M) =
      join (BitCircuit.code k) (Clock.pair (Slot.bits N) (active N M d r c s k.val)
        (if active N M d r c s k.val then rowClock u (request N M d w D a b) i j r c s else 0)) := by
  have ht := ready_row u (itemKey (request N M d w D a b) i j r c s)
  unfold width digits limit at ht
  rw [requestAt_itemKey,reqM_request,reqN_request] at ht
  have he := ht k
  rw [node_active hN] at he
  exact he

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Choice TM
section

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
    Clock.Indexed (fun q => select (T q) (Z q)) := by
  intro i j hi hj
  have hk := quot_fast hi (fast_const 2)
  exact (testbit_two hi (fast_const 0)).branch (ht hk hj) (hz hk hj)

theorem arms_print (hb : Fast b) (hw : Fast w) (hm : Fast M) (hd : Fast D)
    (he : Panel.FieldFast (fun z : ℕ => en z.unpair.1)) :
    WireRule.Printed (fun z => arms (b z) (w z) (M z) (D z) (en z)) :=
  Panel.armRule_printed (X:=fun z i => b z + 1 + i) (en:=en) (nplus hb (nplus (fast_const 1) hw)) hw hm hd
    (Prepare.side_fast ((nplus hb (fast_const 1)).comp TMPair.unpair.fst))
    he (fun z => wires (b z) (w z))

theorem print (hb : Fast b) (hw : Fast w) (hm : Fast M) (hd : Fast D) (hh : Fast h)
    (he : Panel.FieldFast (fun z : ℕ => en z.unpair.1))
    (ht : Clock.Indexed (fun z => T z.unpair.1)) (hz : Clock.Indexed (fun z => Z z.unpair.1)) :
    Printed (fun z => router (b z) (w z) (M z) (D z) (h z) (en z) (T z) (Z z)) := by
  have h₂ := nprod (fast_const 2) hm
  exact Prepare.pack_printed hb (nplus (fast_const 1) hw) h₂ hh
    (Panel.fee_fast hw (fast_const 1) hm (bandLog_small hm).binary)
    (nplus h₂ (fast_const 1)) (arms_print hb hw hm hd he)
    (indexed ht hz) (fun _ => by omega)

theorem floor (b w M D h : ℕ) (en : Panel.Field) (T Z : Clock.Plan) :
    h ≤ (router b w M D h en T Z).2.length :=
  Prepare.pack_floor _ _ _

end FourierSchur.RetainedRegisters.Choice

end
end

-- Retained Registers Feed
section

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

theorem shifted_exact (t : ℕ) {u : ℕ → ℝ} (h : Exact u) : Exact (shifted t u) :=
  (Exact.two.pow (bit_small t)).inv.mul (h.comp base_fast)

variable [Timing]

def input (t : ℕ) (u : ℕ → ℝ) (z : ℕ) :=
  Prepare.feeder (req z) (Schedule.table req (shifted t u) z)

def feed (t : ℕ) (u : ℕ → ℝ) (q : ℕ) := input t u (larger q)

theorem feed_print (t : ℕ) {u : ℕ → ℝ} (hu : Exact u) : Printed (feed t u) := by
  have hn : Small (fun z => reqN (requestAt (req z))) := work_small
  have hp : Printed (input t u) :=
    Prepare.feeder_print (T:=Schedule.table req (shifted t u)) req_fast
      (table_indexed req_fast hn (shifted_exact t hu))
  have hw : Fast (fun q => (Prepare.feeder q (fun _ _ => false)).1) :=
    (Prepare.feeder_print (T:=fun _ _ _ => false) (fast_id (α:=ℕ))
      (fun {_ _} _ _ => fast_const false)).1
  apply recover hp
  · simp only [input,req_larger,Prepare.feeder_width]
    exact hw.comp TMPair.unpair.fst
  · intro q
    rw [input,req_larger]
    exact Prepare.feeder_floor _ _

theorem all_planes :
    ∃ u : ℕ → ℝ, Good funded u ∧ Exact u ∧ ∀ t : ℕ, Printed (feed t u) := by
  obtain ⟨u,hu,he⟩ := Clock.fit (signal_print funded_fast funded_small)
    (prec_small (fixed funded_small))
  exact ⟨u,he,hu,fun t => feed_print t hu⟩

theorem plane {q i t : ℕ} (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t)
    (k : Fin (limit q+1)) :
    Clock.row (Schedule.table req (shifted t u) (larger (Nat.pair q i))) k.val (width q) =
      join (code k) (Clock.pair (digits q) (enabled q k.val)
        (if enabled q k.val then ((2:ℝ)^i)⁻¹ * u (extend q) else 0)) := by
  suffices ∀ y, req y = q → shifted t u y = ((2:ℝ)^i)⁻¹ * u (extend q) →
      Clock.row (Schedule.table req (shifted t u) y) k.val (width q) =
        join (code k) (Clock.pair (digits q) (enabled q k.val)
          (if enabled q k.val then ((2:ℝ)^i)⁻¹ * u (extend q) else 0)) by
    apply this (larger (Nat.pair q i))
    · rw [req_larger,Nat.unpair_pair]
    · rw [shifted,bit_larger hi,base_larger,Nat.unpair_pair]
  intro y hy hv
  subst q
  rw [← hv]
  exact read req (shifted t u) y k

theorem plane_digit {q i t m : ℕ} (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t)
    (k : Fin (limit q+1)) (hk : enabled q k.val = true)
    {x : W m} (hx : val x = u (extend q)) (hp : m+i ≤ digits q) :
    Clock.row (Schedule.table req (shifted t u) (larger (Nat.pair q i))) k.val (width q) =
      join (code k) (join (code true) (join (code (up (digits q) m i x.toInt))
        (code (up (digits q) m i (-x.toInt))))) := by
  rw [plane u hi k,hk,if_pos rfl,← hx,signed_up true i x hp]
  rfl

end FourierSchur.RetainedRegisters.Address

end
end

-- Circuit Printer Item
section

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
    limit (itemKey (request N M d w D a b) i j r c s) = M := by
  simp [limit]

@[simp] theorem width_item (N M d w D a b i j r c s : ℕ) :
    width (itemKey (request N M d w D a b) i j r c s) = RegisterBus.Clock.header (Slot.bits N) M := by
  simp [width,digits,limit]

@[simp] theorem alphabet_item (N M d w D a b i j r c s : ℕ) :
    alphabet (itemKey (request N M d w D a b) i j r c s) = d := by
  simp [alphabet]

@[simp] theorem path_item (N M d w D a b i j r c s : ℕ) :
    path (itemKey (request N M d w D a b) i j r c s) = cell M d s / Nat.clog 2 d := by
  simp [path,alphabet,limit]

theorem mask_item {N : ℕ} (M d w D a b i j r c s : ℕ) (hN : least ≤ N) :
    mask (itemKey (request N M d w D a b) i j r c s) =
      if isTurn M d s then (fun _ => false) else active N M d r c s := by
  funext k
  by_cases h : isTurn M d s = true <;>
    simp [mask,enabled,steps,h,max_eq_right hN]

end Prepare
end FourierSchur.CircuitPrinter

end
end

-- Circuit Printer Wide
section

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
    2 ≤ (QueryKey.locate (d-1) r lo d).2 - (QueryKey.locate (d-1) r lo d).1 := by
  induction r generalizing lo with
  | zero =>
    simp only [QueryKey.locate,pow_zero] at hp ⊢
    omega
  | succ r ih =>
    rw [pow_succ] at hp
    simp only [QueryKey.locate,if_neg (by omega : ¬d-1 < (lo+d)/2)]
    exact ih (by omega)

theorem interval_wide (hi : i < Nat.clog 2 d) :
    ∃ j : Fin d, 2 ≤ (interval i j).card := by
  have hp := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hi
  have hd : 0 < d := (Nat.two_pow_pos i).trans hp
  refine ⟨⟨d-1,by omega⟩,?_⟩
  rw [QueryCutLevel.interval_card]
  exact rightmost (by simpa using hp : 0+2^i < d)

def Assigned (rs : Rows M d) (en : Field) (i : ℕ) :=
  ∀ k : Positive M, if en k.val.val then
    Complete (tree k.val.val) (Nat.clog 2 d) i (rs k) ∧ Cuts (rs k)
  else rs k = []

variable {rs : Rows M d} {en : Field}

theorem Assigned.matches (h : Assigned rs en i) (hd : 1 < d) (k : Positive M) :
    Matches M (i/Nat.clog 2 d) k.val.val en
      (panel (ordering M) Prod.fst (liftList k.val (rs k))) := by
  have hh := h k
  by_cases ha : en k.val.val = true
  · rw [if_pos ha] at hh
    have hp : 0 < Nat.clog 2 d :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hd
    exact matches_cut k.property ha hh.1 hh.2 (interval_wide (Nat.mod_lt i hp))
  · rw [if_neg ha] at hh
    rw [hh]
    exact matches_none (Bool.eq_false_iff.mpr ha) _

theorem Assigned.exact (h : Assigned rs en i) (hd : 1 < d) :
    Exact rs (fun k => value M (i/Nat.clog 2 d) en k.val.val) := by
  have hv : (fun k : Positive M => value M (i/Nat.clog 2 d) en k.val.val) =
      (fun k j => side (liftList k.val (rs k)) (ordering M j)) := by
    funext k j
    exact congrArg (fun u : ExactPanel.Code => u.2.2.1) (h.matches hd k j)
  rw [hv]
  exact InteractionLayerCommonPhase.exact_arms rs

end FourierSchur.CircuitPrinter.Panel

end
end

-- Register Bus Device
section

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

theorem slots_fast (m : ℕ) : Fast (slots m) :=
  Slot.bits_fast (nprod (fast_const m) (reqN_fast.comp requestAt_fast))

theorem registerWidth_fast (m : ℕ) : Fast (registerWidth m) :=
  Clock.header_fast (slots_fast m) (reqM_fast.comp requestAt_fast)

theorem slots_small {Z : ℕ → ℕ} (m : ℕ) (hN : Small (fun z => reqN (requestAt (Z z)))) :
    Small (fun z => slots m (Z z)) := by
  have h : (fun z => slots m (Z z)) =
      (fun z => Slot.bits 1 * (m*reqN (requestAt (Z z)))) := funext fun _ => Slot.bits_linear _
  rw [h]
  exact (Small.const _).mul ((Small.const _).mul hN)

variable [Timing]

def deviceTable (m : ℕ) (Z : ℕ → ℕ) (u : ℕ → ℝ) :=
  Clock.headTable (fun z => slots m (Z z)) (fun z => limit (Z z))
    (fun q => enabled (Z q.1) q.2) (wave Z u)

theorem device_read (m : ℕ) (Z : ℕ → ℕ) (u : ℕ → ℝ) (z : ℕ) (k : Fin (limit (Z z)+1)) :
    Clock.row (deviceTable m Z u z) k.val (registerWidth m (Z z)) =
      join (BitCircuit.code k) (Clock.pair (slots m (Z z)) (enabled (Z z) k.val)
        (wave Z u (z,k.val))) :=
  Clock.headTable_read _ _ _ _ _ _

theorem device_ready (m : ℕ) (u : ℕ → ℝ) (z : ℕ) (k : Fin (limit z+1)) :
    Clock.row (deviceTable m funded u (extend z)) k.val (registerWidth m z) =
      join (BitCircuit.code k) (Clock.pair (slots m z) (enabled z k.val)
        (if enabled z k.val then u (extend z) else 0)) := by
  suffices ∀ y, funded y = z →
      Clock.row (deviceTable m funded u y) k.val (registerWidth m z) =
        join (BitCircuit.code k) (Clock.pair (slots m z) (enabled z k.val)
          (if enabled z k.val then u y else 0)) from this (extend z) (restore z)
  intro y hy
  subst z
  exact device_read m funded u y k

theorem device_vacuum (m : ℕ) (u : ℕ → ℝ) (z : ℕ) :
    Clock.row (deviceTable m funded u (extend z)) 0 (registerWidth m z) =
      zeros (registerWidth m z) := by
  have ht := device_ready m u z 0
  simp only [Fin.val_zero,enabled_zero,Bool.false_eq_true,if_false,
    pair_zero,InteractionLayerLayout.code_zero,FlagFourier.join_zero] at ht
  exact ht

variable {N M d w D a b i j r c s : ℕ}

theorem device_item (m : ℕ) (u : ℕ → ℝ) (hN : least ≤ N) (k : Fin (M+1)) :
    Clock.row (deviceTable m funded u (extend (itemKey (request N M d w D a b) i j r c s)))
        k.val (Clock.header (Slot.bits (m*N)) M) =
      join (BitCircuit.code k) (Clock.pair (Slot.bits (m*N)) (active N M d r c s k.val)
        (if active N M d r c s k.val then rowClock u (request N M d w D a b) i j r c s else 0)) := by
  have ht := device_ready m u (itemKey (request N M d w D a b) i j r c s)
  unfold registerWidth slots limit at ht
  rw [requestAt_itemKey,reqM_request,reqN_request] at ht
  have he := ht k
  rw [node_active hN] at he
  exact he

theorem device_print {Z : ℕ → ℕ} (m : ℕ) (hz : Fast Z)
    (hN : Small (fun z => reqN (requestAt (Z z)))) :
    ∃ u : ℕ → ℝ, Good Z u ∧ Clock.Indexed (fun z => deviceTable m Z u z.unpair.1) := by
  obtain ⟨u,hu,he⟩ := Clock.fit (signal_print hz hN) (prec_small (fixed hN))
  have hf := TMPair.unpair.fst
  let hi := fast_id (α:=ℕ × ℕ)
  have hk := hz.comp hf
  refine ⟨u,he,?_⟩
  intro i j hi' hj'
  refine indexed_head_comp (p:=fun z => slots m (Z z)) (M:=fun z => limit (Z z))
    (b:=fun q => enabled (Z q.1) q.2) (t:=wave Z u) (f:=fun z => z.unpair.1)
    ?_ ?_ ?_ ?_ hi' hj'
  · exact (slots_small m hN).comp hf
  · exact limit_fast.comp hk
  · exact enabled_fast (hk.comp hi.fst) hi.snd
  · exact wave_exact (Z:=fun z => Z z.unpair.1) (u:=fun z => u z.unpair.1) hk (hu.comp hf)

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Physical
section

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
    Printed (fun q => panel (f q) (T q) (Z q)) := by
  have hq := hf.comp TMPair.unpair.fst
  have he : Panel.FieldFast (fun z : ℕ => mask (f z.unpair.1)) :=
    fun {_} hk => ((isTurn_fast limit_fast Prepare.alphabet_fast bandAt_fast).comp hq).branch
      (fast_const false) (enabled_fast hq hk)
  exact Choice.print (Prepare.payload_fast.comp hf) (Prepare.headSize_fast.comp hf)
    (limit_fast.comp hf) (Prepare.path_fast.comp hf) (width_fast.comp hf) he ht hz

theorem cost_floor (q : ℕ) (T Z : Clock.Plan) :
    CircuitPrinter.work q ≤ (panel q T Z).2.length := by
  refine le_trans ?_ (Choice.floor _ _ _ _ _ _ _ _)
  have hd : reqN (requestAt q) ≤ digits q := by
    rw [digits,Slot.bits_linear]
    apply Nat.le_mul_of_pos_left
    unfold Slot.bits QueryPulseThreshold.callBits QueryPulseThreshold.bits QueryPrecision.bits
    positivity
  unfold CircuitPrinter.work width Clock.header Clock.span
  omega

def activeRows (t : ℕ) (u : ℕ → ℝ) := Schedule.table req (shifted t u)
def idleRows := Schedule.table req (fun _ => 0)
def full (t : ℕ) (u : ℕ → ℝ) (z : ℕ) :=
  panel (req z) (activeRows t u z) (idleRows z)
def physical (t : ℕ) (u : ℕ → ℝ) (q : ℕ) := full t u (larger q)

theorem panel_width (q : ℕ) (T Z : Clock.Plan) :
    (panel q T Z).1 = (panel q (fun _ _ => false) (fun _ _ => false)).1 := rfl

theorem physical_print (t : ℕ) {u : ℕ → ℝ} (hu : Exact u) :
    Printed (physical t u) := by
  have hn : A2TM.Small (fun z => reqN (requestAt (req z))) := work_small
  have hp : Printed (full t u) :=
    panel_print (T:=activeRows t u) (Z:=idleRows) req_fast
      (table_indexed req_fast hn (shifted_exact t hu))
      (table_indexed req_fast hn Exact.zero)
  have hw : Fast (fun q => (panel q (fun _ _ => false) (fun _ _ => false)).1) :=
    (panel_print (T:=fun _ _ _ => false) (Z:=fun _ _ _ => false)
      (fast_id (α:=ℕ)) (fun {_ _} _ _ => fast_const false)
      (fun {_ _} _ _ => fast_const false)).1
  apply recover hp
  · simp only [full,req_larger,panel_width]
    exact hw.comp TMPair.unpair.fst
  · intro q
    rw [full,req_larger]
    exact cost_floor _ _ _

theorem generated :
    ∃ u : ℕ → ℝ, Good funded u ∧ Exact u ∧ ∀ t : ℕ, Printed (physical t u) := by
  obtain ⟨u,hu,he,_⟩ := all_planes
  exact ⟨u,hu,he,fun t => physical_print t he⟩

end FourierSchur.RetainedRegisters.Address

end
end

-- Circuit Printer Phase
section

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

theorem Assigned.cuts (h : Assigned rs en i) (l : Positive M) : Cuts (rs l) := by
  have ha := h l
  split at ha
  · exact ha.2
  · rw [ha]
    exact InteractionLayerLink.idle _ _

theorem Assigned.depth (h : Assigned rs en i) (l : Positive M) :
    Level (i%Nat.clog 2 d) (rs l) := by
  have ha := h l
  split at ha
  · exact ha.1.level
  · rw [ha]
    exact Level.empty _

theorem Assigned.ports {X : Type} (h : Assigned rs en i) (hm : 0 < M)
    (hd : 1 < d) (tag : X × Positive M → Bits n)
    (p : Fin 3) (back : Bool) (x : FullFamily M d X) (u : X → ℂ) :
    let a := fun l : Positive M => value M (i/Nat.clog 2 d) en l.val.val
    PortAction (moduleAt M d n (i%Nat.clog 2 d) hm p back).2
      (collect u (packed (by omega : 1 ≤ d) a tag x))
      (collect u (packed (by omega) a tag (changed rs p back x))) 0 := by
  intro a
  exact PortAction.of_exact (RegisterBus.fits _ _ _ _) (RegisterBus.fits _ _ _ _)
    (carry_run hm (by omega) (h.exact hd) h.cuts h.depth tag p back x u)

end FourierSchur.CircuitPrinter.Panel

end
end

-- Interaction Layer General Wide
section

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
    WireRule.Printed (fun z => program (f z)) := by
  exact Prepare.program_fast hf

theorem feeder_print {f : ℕ → ℕ} {T : ℕ → RegisterBus.Clock.Plan} (hf : Fast f)
    (ht : RegisterBus.Clock.Indexed (fun z => T z.unpair.1)) :
    Printed (fun z => feeder L (f z) (T z)) :=
  pack_printed (A:=fun z => program (f z)) (T:=T) (payload_fast.comp hf) (headSize_fast.comp hf)
    ((nprod (fast_const 2) limit_fast).comp hf) ((registerWidth_fast L).comp hf)
    (spend_fast.comp hf) (limit_fast.comp hf) (program_fast hf) ht (fun _ => headSize_pos _)

theorem feeder_floor (hL : 0 < L) (z : ℕ) (T : RegisterBus.Clock.Plan) : work z ≤ (feeder L z T).2.length := by
  apply le_trans _ (pack_floor (program z) T (headSize_pos z))
  have h : reqN (requestAt z) ≤ slots L z := by
    rw [slots,Slot.bits_linear]
    refine (Nat.le_mul_of_pos_left _ hL).trans ?_
    apply Nat.le_mul_of_pos_left
    unfold Slot.bits QueryPulseThreshold.callBits QueryPulseThreshold.bits QueryPrecision.bits
    positivity
  unfold work registerWidth RegisterBus.Clock.header RegisterBus.Clock.span
  omega

theorem feeder_width (q : ℕ) (T : RegisterBus.Clock.Plan) :
    (feeder L q T).1 = (feeder L q (fun _ _ => false)).1 := rfl

theorem feeder_unpad (hL : 0 < L) (T : ℕ → RegisterBus.Clock.Plan)
    (ht : RegisterBus.Clock.Indexed (fun z => T z.unpair.1)) :
    Printed (fun q => feeder L q (T (extend q))) := by
  have hw := (feeder_print L (T:=fun _ _ _ => false) (fast_id (α:=ℕ))
      (fun {_ _} _ _ => fast_const false)).1
  have hu := feeder_print L (T:=T) funded_fast ht
  have h₁ : Fast (fun q => (feeder L (funded (extend q)) (T (extend q))).1) := by
    simp only [restore,feeder_width]
    exact hw
  have h₂ (q : ℕ) : work q ≤ (feeder L (funded (extend q)) (T (extend q))).2.length := by
    rw [restore]
    exact feeder_floor L hL _ _
  have he := unpad (U:=fun z => feeder L (funded z) (T z)) hu h₁ h₂
  simp only [restore] at he
  exact he

theorem ready_print (hL : 0 < L) {u : ℕ → ℝ}
    (ht : RegisterBus.Clock.Indexed (fun z => deviceTable L funded u z.unpair.1)) :
    Printed (ready L u) := feeder_unpad L hL (deviceTable L funded u) ht

theorem available (hL : 0 < L) : ∃ u : ℕ → ℝ, RegisterBus.Schedule.Good funded u ∧ Printed (ready L u) := by
  obtain ⟨u,hu,ht⟩ := RegisterBus.Schedule.device_print L funded_fast funded_small
  exact ⟨u,hu,ready_print L hL ht⟩

end Prepare.Wide
end FourierSchur.CircuitPrinter

end
end

-- Register Bus Supply
section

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
    node N a b i j ∈ Icc (-((a:ℝ)/b)) 0 := by
  have h := Numeric.ratio hab
  have hm : ∀ s, PhaseTaylorSchedule.cuts (-((a:ℝ)/b)) (nLevel N) s ∈ Icc (-((a:ℝ)/b)) 0 := by
    intro s
    rcases (neg_nonpos.mpr h.1).eq_or_lt with he|ht
    · rw [he]
      cases s <;> simp [PhaseTaylorSchedule.cuts]
    · exact PhaseTaylorSchedule.cut_mem ht _ _
  unfold node CircuitPrinter.angle
  split
  · exact hm _
  · exact PhaseLogCalls.node_mem (hm _) (hm _) _ _

variable [Timing]
theorem time_range (hab : a ≤ b) (h : D*((a:ℝ)/b) ≤ (N:ℝ)^Timing.power) (i j : ℕ) :
    -1 ≤ node N a b i j ∧ node N a b i j ≤ 0 ∧
      D*|node N a b i j| ≤ (N:ℝ)^Timing.power := by
  have hs := enclosed hab N i j
  refine ⟨(neg_le_neg (Numeric.ratio hab).2).trans hs.1,hs.2,?_⟩
  rw [abs_of_nonpos hs.2]
  exact (mul_le_mul_of_nonneg_left (show -node N a b i j ≤ (a:ℝ)/b by linarith [hs.1]) (Nat.cast_nonneg _)).trans h

def Covers (u : ℕ → ℝ) :=
  ∀ {N M d D w a b i j : ℕ} [Nonempty (Fin d)],
    least ≤ N → 0 < d → d ≤ D → M ≤ D^2 → w ≤ D →
    (M:ℝ) ≤ Real.exp N → (D:ℝ) ≤ Real.exp N →
    a ≤ b → D*((a:ℝ)/b) ≤ (N:ℝ)^Timing.power → j < pLevel N →
    ∀ {X : Type} (v : FullFamily M d X), (∀ k l, Supported w (v k l)) →
      Track N M d D w (-(D:ℝ)*node N a b i j) (rowClock u (request N M d w D a b) i j)
        v (evolveAll (node N a b i j) v)

theorem Good.covers {u : ℕ → ℝ} (hu : Good funded u) : Covers u := by
  intro N M d D w a b i j inst hN hd hdD hMD hw hM hD hab hs hj X v hv
  exact track hN hd hdD hMD hw hM hD (time_range hab hs i j)
    (accurate hu hN hab hj) v hv

theorem supply :
    ∃ u : ℕ → ℝ, Clock.Indexed (fun z => table funded u z.unpair.1) ∧ Covers u := by
  obtain ⟨u,hu,hp⟩ := print funded_fast funded_small
  exact ⟨u,hp,hu.covers⟩

theorem supply_device (m : ℕ) :
    ∃ u : ℕ → ℝ, Clock.Indexed (fun z => deviceTable m funded u z.unpair.1) ∧ Covers u := by
  obtain ⟨u,hu,hp⟩ := device_print m funded_fast funded_small
  exact ⟨u,hp,hu.covers⟩

end FourierSchur.RegisterBus.Schedule

end
end

-- Retained Registers Access
section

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
      panel q (activeRows t u (larger (Nat.pair q i))) (idleRows (larger (Nat.pair q i))) := by
  rw [physical,full,req_larger,Nat.unpair_pair]

theorem idle_row (q z : ℕ) (hz : req z = q) (k : Fin (limit q+1)) :
    Clock.row (idleRows z) k.val (width q) =
      join (code k) (Clock.pair (digits q) (enabled q k.val) 0) := by
  subst q
  refine (Schedule.read req (fun _ => 0) z k).trans ?_
  simp only [wave,ite_self]
  rfl

theorem select (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t) (s : Bool)
    (k : Fin (limit q+1)) :
    (if s then Clock.row (activeRows t u (larger (Nat.pair q i))) k.val (width q)
          else Clock.row (idleRows (larger (Nat.pair q i))) k.val (width q)) =
      header u q i s k := by
  cases s
  · simp only [header,Bool.false_eq_true,if_false]
    exact idle_row q _ (by rw [req_larger,Nat.unpair_pair]) k
  · simp only [header,if_true]
    exact plane u hi k

theorem room (t : ℕ) (u : ℕ → ℝ) (q i : ℕ) :
    cells q ≤ (physical t u (Nat.pair q i)).1 ∧
    fields q ≤ (physical t u (Nat.pair q i)).1 := by
  rw [loaded]
  dsimp only [panel,Choice.router,Prepare.pack,cells,fields,Prepare.bank,Prepare.source]
  constructor <;> omega

attribute [local irreducible] activeRows idleRows limit physical mask payload path

theorem run_physical (u : ℕ → ℝ) (hi : i ≤ CircuitPrinter.work q ^ t)
    (x : Bits (payload q)) (s : Bool) (k : Fin (limit q+1)) (y : Bits (headSize q))
    (hk : ∀ j, y j = k.val.testBit j.val)
    (hin : cells q ≤ (physical t u (Nat.pair q i)).1)
    (hout : fields q ≤ (physical t u (Nat.pair q i)).1) :
    run (physical t u (Nat.pair q i)).2 (ReachPad hin (ket (join x (Choice.key s y)))) =
      ReachPad hout (ket (Prepare.encoded (Choice.key s y) x (header u q i s k)
        (Panel.value (limit q) (path q) (mask q) k.val))) := by
  have hlog : Nat.clog 2 (limit q+1) ≤ headSize q := le_max_right 1 _
  have hw : limit q < 2^headSize q :=
    Nat.lt_of_succ_le ((Nat.le_pow_clog (by decide : 1 < 2) (limit q+1)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hlog))
  revert hin hout
  rw [loaded,← select u hi s k]
  intro hin hout
  exact Choice.run_router (b:=payload q) (w:=headSize q) (M:=limit q) (D:=path q)
    (h:=width q) (en:=mask q) (k:=k.val)
    (activeRows t u (larger (Nat.pair q i))) (idleRows (larger (Nat.pair q i)))
    s x y hk (Nat.le_of_lt_succ k.isLt) hw hin hout

end FourierSchur.RetainedRegisters.Address

end
end

-- Interaction Layer General Face
section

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
    Branch D w j xs (-τ) x y := by
  obtain ⟨hi,ha,t,rfl,ht,u,rfl,rfl⟩ := h
  refine ⟨hr,by simpa using ht,?_,?_⟩
  · intro a
    obtain ⟨v,hv⟩ := InteractionLayerEvolve.phase_stable (e:=QuerySegmentsRotation.source k)
      (w:=w) hr (-QuerySegments.sample j) (u a)
    exact ⟨v,hv.symm⟩
  intro a
  let L : QuerySegmentsLayer.Layer Unit k d w m :=
    ⟨cut D xs,fun _ => 1,fun _ => one_mem _,hi,ha,fun _ => []⟩
  have hb := InteractionLayerWire.ambient L j (val t) (u a)
  simp only [InteractionLayerWire.operator,L,cut] at hb
  rw [InteractionLayerWire.cut_pulse hr] at hb
  dsimp only [applyPhase,cut]
  rw [hb]
  conv_rhs =>
    rw [← mul_apply_eq_comp,← mul_assoc,← mul_assoc,TwistSites.rot_cancel,one_mul,
      mul_apply_eq_comp]

theorem cut_rows {x y : FullFamily M d X} {g : Fin (bandCount M)} {i : Fin (cuts M d)}
    {en : ℕ → Bool}
    (h : ∀ k : Positive M, Fired D w m (g,.inr (i,j)) (en k.val.val) τ (x k) (y k)) :
    ∃ xs : InteractionLayerCommonPhase.Rows M d, Assigned xs en i.val ∧
      ∀ k : Positive M, Branch D w j (xs k) (if en k.val.val then -τ else 0) (x k) (y k) := by
  have hk (k : Positive M) :
      ∃ rs : QueryKey.Layer (PrefixCoordinates.Sites k.val.val) d,
        (if en k.val.val then InteractionLayerNext.BandTree.Complete (tree k.val.val)
          (Nat.clog 2 d) i.val rs ∧ Cuts rs else rs = []) ∧
        Branch D w j rs (if en k.val.val then -τ else 0) (x k) (y k) := by
    have hc := h k
    by_cases ha : en k.val.val = true
    · rw [Fired,if_pos ha] at hc
      obtain ⟨_,rs,hr,_,hl,hb⟩ := hc
      simp only [if_pos ha]
      exact ⟨rs,⟨hl,hr⟩,cut_branch hr hb⟩
    · rw [Fired,if_neg ha] at hc
      simp only [if_neg ha,hc]
      exact ⟨[],rfl,InteractionLayerLink.quiet D w j _⟩
  choose xs ha hb using hk
  exact ⟨xs,ha,hb⟩

theorem changed_cancel (xs : InteractionLayerCommonPhase.Rows M d) (j : Fin 3)
    (x : FullFamily M d X) : changed xs j false (changed xs j true x) = x := by
  funext k i
  simp only [changed,RegisterBus.angle,Bool.false_eq_true,if_false,if_true]
  have hc := TwistSites.rot_cancel (InteractionLayerWire.field (xs k)) (-QuerySegments.sample j)
  rw [neg_neg] at hc
  rw [← mul_apply_eq_comp,hc]
  rfl

end FourierSchur.InteractionLayerGeneral

end
end

-- Ordering Circuit Sites
section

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

theorem halves_left (i : Fin M) : (halves M (false,i)).val = i.val := rfl

theorem halves_right (i : Fin M) : (halves M (true,i)).val = M+i.val := rfl

def sitePosition (M : ℕ) (b : Bool) (i : ℕ) := if b then M+i else i
def siteSide (M i : ℕ) := !decide (i < M)
def siteOffset (M i : ℕ) := if i < M then i else i-M

theorem halves_position (t : Sites M) :
    (halves M t).val = sitePosition M t.1 t.2.val := by
  rcases t with ⟨b,i⟩
  cases b <;> rfl

theorem halves_inverse (i : Fin (2*M)) :
    ((halves M).symm i).1 = siteSide M i.val ∧
      ((halves M).symm i).2.val = siteOffset M i.val := by
  obtain ⟨⟨b,j⟩,rfl⟩ := (halves M).surjective i
  rw [Equiv.symm_apply_apply]
  cases b
  · simp [halves_left,siteSide,siteOffset,j.isLt]
  · simp [halves_right,siteSide,siteOffset]

theorem sitePosition_fast {α : Type} [Data α] {m i : α → ℕ} {b : α → Bool}
    (hm : Fast m) (hb : Fast b) (hi : Fast i) :
    Fast (fun q => sitePosition (m q) (b q) (i q)) :=
  hb.branch (EffectiveLibraryBinary.nat_add.comp (hm.pair hi)) hi

theorem siteSide_fast {α : Type} [Data α] {m i : α → ℕ}
    (hm : Fast m) (hi : Fast i) : Fast (fun q => siteSide (m q) (i q)) :=
  (EffectiveLibraryBinary.nat_lt.comp (hi.pair hm)).not

theorem siteOffset_fast {α : Type} [Data α] {m i : α → ℕ}
    (hm : Fast m) (hi : Fast i) : Fast (fun q => siteOffset (m q) (i q)) :=
  A2TM.choose (p:=fun q => i q < m q) (EffectiveLibraryBinary.nat_lt.comp (hi.pair hm))
    hi (EffectiveLibraryBinary.nat_sub.comp (hi.pair hm))

def concat (x y : Word M d) : Word (2*M) d := (β M d).symm (x,y) ∘ (halves M).symm

theorem concat_index (x y : Word M d) (b : Bool) (i : Fin M) :
    concat x y (halves M (b,i)) = (if b then y else x) i := by
  rw [concat,Function.comp_apply,Equiv.symm_apply_apply]
  cases b <;> rfl

theorem concat_width (M n : ℕ) : M*n+M*n = (2*M)*n := by rw [two_mul,add_mul]

theorem concat_code (x y : Word M d) :
    code (Packed.mk (concat x y)) ∘ finCongr (concat_width M (Nat.clog 2 d)) =
      join (code (Packed.mk x)) (code (Packed.mk y)) := by
  apply bits_ext
  · intro j
    obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : Fin M × Fin (Nat.clog 2 d) ≃ _).surjective j
    rw [Function.comp_apply]
    refine Eq.trans ?_ (join_left (n:=M*Nat.clog 2 d) (m:=M*Nat.clog 2 d)
      (code (Packed.mk x)) (code (Packed.mk y)) (finProdFinEquiv (i,b))).symm
    have h : finCongr (concat_width M (Nat.clog 2 d))
        (left _ _ (finProdFinEquiv (i,b))) = finProdFinEquiv (halves M (false,i),b) := by
      apply Fin.ext
      rfl
    rw [h]
    exact (SchurCode.pack_bit (fun i => code (concat x y i)) _ b).trans
      ((congrArg (fun z => code z b) (concat_index x y false i)).trans
        (SchurCode.pack_bit (fun i => code (x i)) i b).symm)
  · intro j
    obtain ⟨⟨i,b⟩,rfl⟩ := (finProdFinEquiv : Fin M × Fin (Nat.clog 2 d) ≃ _).surjective j
    rw [Function.comp_apply]
    refine Eq.trans ?_ (join_right (n:=M*Nat.clog 2 d) (m:=M*Nat.clog 2 d)
      (code (Packed.mk x)) (code (Packed.mk y)) (finProdFinEquiv (i,b))).symm
    have h : finCongr (concat_width M (Nat.clog 2 d))
        (right _ _ (finProdFinEquiv (i,b))) = finProdFinEquiv (halves M (true,i),b) := by
      apply Fin.ext
      change M*Nat.clog 2 d + (b.val + Nat.clog 2 d*i.val) =
        b.val + Nat.clog 2 d * (M+i.val)
      ring
    rw [h]
    exact (SchurCode.pack_bit (fun i => code (concat x y i)) _ b).trans
      ((congrArg (fun z => code z b) (concat_index x y true i)).trans
        (SchurCode.pack_bit (fun i => code (y i)) i b).symm)

end FourierSchur.InteractionLayerNext.Order

end
end

-- Circuit Printer Planes
section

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
    Printed (middle V B t) :=
  chain_printed (chain_printed (itemPhase_printed width_fast true)
    (frame_printed hb (itemPulse_printed hv (t+2) (retainAt_fast width_fast))))
    (itemPhase_printed width_fast false)

theorem one_printed (hv : Printed V) (hb : Printed B) (hu : Exact u) (t : ℕ) :
    Printed (one V B u t) :=
  frame_printed (physical_print t hu)
    (attach_printed (fast_const 1) (fast_const 0) (fast_const 1)
      ((middle_printed hv hb t).reindex TMPair.unpair.fst))

theorem shot_printed (hv : Printed V) (hb : Printed B) (hu : Exact u) (t : ℕ)
    {Z A I : ℕ → ℕ} (hz : Fast Z) (ha : Fast A) (hi : Fast I) :
    Printed (fun q => shot V B u t (Z q) (A q) (I q)) :=
  attach_printed ha (Prepare.payload_fast.comp hz) hi
    ((one_printed hv hb hu t).reindex (pair_nat hz hi))

theorem full_eq (V B : Family) (u : ℕ → ℝ) (t z a : ℕ) :
    full V B u t (Nat.pair z a) = stream (extent t z a) a (shot V B u t z a) := by
  rw [full,Nat.unpair_pair]

theorem full_printed (hv : Printed V) (hb : Printed B) (hu : Exact u) (t : ℕ) :
    Printed (full V B u t) := by
  let W := fun q : ℕ => extent t q.unpair.1 q.unpair.2
  let U := fun q : ℕ =>
    shot V B u t q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2
  have hf := TMPair.unpair.fst
  have hs := TMPair.unpair.snd
  have hw : Fast W :=
    nplus hs (nprod (limit_fast.comp hf) (npow (work_fast.comp hf) (t+20)))
  have hp : Printed U := shot_printed hv hb hu t (hf.comp hf) (hs.comp hf) hs
  have he : full V B u t = loop W (fun q => q.unpair.2) U := by
    funext q
    simp only [full,loop,U,W,Nat.unpair_pair]
  rw [he]
  exact loop_printed hw hs hp

theorem generated (hv : Printed V) (hb : Printed B) (t : ℕ) :
    ∃ u, RegisterBus.Schedule.Good funded u ∧ Exact u ∧ Printed (full V B u t) := by
  obtain ⟨u,hu,hex,_⟩ := RetainedRegisters.Address.generated
  exact ⟨u,hu,hex,full_printed hv hb hex t⟩

end FourierSchur.CircuitPrinter.Planes

end
end

-- Interaction Layer General Wiring
section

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

theorem down_safe (h p : ℕ) : Accepts (before h p+1+2) (after h p+1) (down h p) := by
  apply join_safe _ ((seq_at (before h p) 1).weaken (by omega))
  apply join_safe _ ((seq_safe h).weaken (by unfold before; omega))
  exact join_safe ((seq_at h p).weaken (by unfold before; omega))
    ((seq_at (h+p+h) p).weaken (by unfold before; omega))

theorem up_safe (h p : ℕ) : Accepts (after h p+1+2) (before h p+1) (up h p) := by
  apply join_safe _ ((seq_at (after h p) 1).weaken (by omega))
  have h₀ := (seq_at (p+p) h).weaken (show p+p+h ≤ after h p + 1 + 2 by unfold after; omega)
  exact join_safe (join_safe h₀ ((seq_safe p).weaken (by unfold after; omega)))
    (join_safe h₀ ((seq_at p p).weaken (by unfold after; omega)))

def dropRule (h p : ℕ) := tapRule (down_safe h p)
def copyRule (h p : ℕ) := tapRule (up_safe h p)

theorem drop_read (k : Bits h) (x y : Bits p) (b : Bits 1) :
    (dropRule h p).Maps (join (join (join k x) (join k y)) b)
      (join (join (join x y) k) b) := by
  intro v ha _
  obtain ⟨ha,hb⟩ := at_join.mp ha
  obtain ⟨hx,hy⟩ := at_join.mp ha
  obtain ⟨hk,hx⟩ := at_join.mp hx
  obtain ⟨_,hy⟩ := at_join.mp hy
  rw [Nat.zero_add] at hx hy hb
  exact (((reads_at hx).joined (reads_at hy)).joined (reads_seq hk)).joined (reads_at hb)

theorem copy_read (k : Bits h) (x y : Bits p) (b : Bits 1) :
    (copyRule h p).Maps (join (join (join x y) k) b)
      (join (join (join k x) (join k y)) b) := by
  intro v ha _
  obtain ⟨ha,hb⟩ := at_join.mp ha
  obtain ⟨ha,hk⟩ := at_join.mp ha
  obtain ⟨hx,hy⟩ := at_join.mp ha
  rw [Nat.zero_add] at hy hk hb
  exact (((reads_at hk).joined (reads_seq hx)).joined
    ((reads_at hk).joined (reads_at hy))).joined (reads_at hb)

def room (h p : ℕ) := before h p + 1 + (after h p + 1) + 3

theorem space (h p : ℕ) : before h p + 1 + (after h p + 1) + 2 < room h p :=
  Nat.lt_succ_self _

def route (h p : ℕ) : Circuit (room h p) :=
  wireBridge (dropRule h p) (copyRule h p) (Nat.succ_pos _) (Nat.succ_pos _) (space h p)

theorem fee (h p : ℕ) : 1 ≤ (route h p).length ∧
    (route h p).length ≤ 51+4*h+6*p := by
  have hf := wireBridge_fee (dropRule h p) (copyRule h p)
    (Nat.succ_pos _) (Nat.succ_pos _) (space h p)
  refine ⟨hf.1,hf.2.trans ?_⟩
  unfold before after
  omega

theorem run_route (k : Bits h) (x y : Bits p)
    (hi : before h p ≤ room h p) (ho : after h p ≤ room h p) :
    run (route h p) (ReachPad hi (ket (join (join k x) (join k y)))) =
      ReachPad ho (ket (join (join x y) k)) := by
  have h₁ : before h p+1 ≤ room h p := by unfold room; omega
  have h₂ : after h p+1 ≤ room h p := by unfold room; omega
  rw [← ReachPad_comp (Nat.le_add_right _ 1) h₁,← ReachPad_comp (Nat.le_add_right _ 1) h₂,
    ReachPad_add,ReachPad_add,clean_ket,clean_ket]
  exact wireBridge_run _ _ _ h₁ h₂ (drop_read k x y (zeros 1)) (copy_read k x y (zeros 1))

section
variable {H P : ℕ → ℕ}

theorem before_fast (hh : Fast H) (hp : Fast P) :
    Fast (fun q => before (H q) (P q)) :=
  nplus (nplus hh hp) (nplus hh hp)

theorem after_fast (hh : Fast H) (hp : Fast P) :
    Fast (fun q => after (H q) (P q)) :=
  nplus (nplus hp hp) hh

theorem room_fast (hh : Fast H) (hp : Fast P) :
    Fast (fun q => room (H q) (P q)) :=
  nplus (nplus (nplus (before_fast hh hp) (fast_const 1))
    (nplus (after_fast hh hp) (fast_const 1))) (fast_const 3)

theorem taps_fast {F : ℕ → ℕ} (hf : Fast F) : TableBits (fun q i => F q+i) :=
  fun {_} hi => nplus hf hi

theorem low_fast : TableBits (fun _ : ℕ => id) := fun {_} hi => hi

theorem down_fast (hh : Fast H) (hp : Fast P) :
    TableBits (fun q => down (H q) (P q)) :=
  joinAt_fast (after_fast hh hp)
    (joinAt_fast (nplus hp hp)
      (joinAt_fast hp (taps_fast hh) (taps_fast (nplus (nplus hh hp) hh))) low_fast)
    (taps_fast (before_fast hh hp))

theorem up_fast (hh : Fast H) (hp : Fast P) :
    TableBits (fun q => up (H q) (P q)) :=
  joinAt_fast (before_fast hh hp)
    (joinAt_fast (nplus hh hp)
      (joinAt_fast hh (taps_fast (nplus hp hp)) low_fast)
      (joinAt_fast hh (taps_fast (nplus hp hp)) (taps_fast hp)))
    (taps_fast (after_fast hh hp))

theorem printed (hh : Fast H) (hp : Fast P) :
    Uniform parameters (fun q => room (H q) (P q)) (fun q => route (H q) (P q)) :=
  wireBridge_print (r:=fun q => dropRule (H q) (P q)) (s:=fun q => copyRule (H q) (P q))
    (nplus (before_fast hh hp) (fast_const 1)) (nplus (after_fast hh hp) (fast_const 1))
    (fast_const 2) (room_fast hh hp)
    (tapRule_print (fun q => down_safe (H q) (P q))
      (down_fast (hh.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst)))
    (tapRule_print (fun q => up_safe (H q) (P q))
      (up_fast (hh.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst)))
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) (fun _ => space _ _)

theorem reverse_printed (hh : Fast H) (hp : Fast P) :
    Uniform parameters (fun q => room (H q) (P q)) (fun q => dagger (route (H q) (P q))) :=
  TMAdjoint.uniform_dagger (printed hh hp)

end
end FourierSchur.InteractionLayerNext.Order.Register

end
end

-- Register Loading Mark
section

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
    Available (n+markCount m w) m (markWidth m) (markBank n z m w A) := by
  let t := n+scanCount m w
  let Y := scanBank n m w A
  have hb : Available t m (scanWidth m w) Y := scan_before ha
  have hj (i : ℕ) (hi : i < m) :
      Accepts t (SmallValid.bits (m+1)+w) (placeBank 1 Y i) :=
    beyond_safe (hb i hi) (Nat.le_succ _)
  have h := sweep_correct_addresses (K:=keyBank 1 m Y) (J:=placeBank 1 Y)
    (X:=firstSide Y) (m:=m) (a:=w) (hz.trans (Nat.le_add_right n (scanCount m w)))
    (fun i hi => (split_safe (hj i hi)).2)
    (fun i hi => (split_safe (hj i hi)).1) (fun i hi => hb i hi 0 (Nat.succ_pos _))
  rw [markCount,← Nat.add_assoc]
  exact ⟨concat_safe (scan_safe ha) h.1,h.2⟩

theorem mark_run (q : Input m w) (hz : FixedPair v z)
    (ha : ∀ i, Reads v (A i.val) (code (q i)))
    (hr : Runs n (markCount m w) (markRows n z m w A) v) :
    ∀ i, Reads v (markBank n z m w A i.val) (code (marks q i)) := by
  obtain ⟨hs,ht⟩ := concat_run hr
  have hf := scan_fields q ha hs
  exact sweep_run q (n:=n+scanCount m w) (K:=keyBank 1 m (scanBank n m w A))
    (J:=placeBank 1 (scanBank n m w A)) (X:=firstSide (scanBank n m w A)) hz
    (fun i => (hf i).2.2) (fun i => (hf i).2.1) (fun i => (hf i).1) ht

section
open A2TM EffectiveLibraryBits
variable {n z m w : ℕ → ℕ} {A : ℕ → DataBank}

theorem markCount_fast (hm : Fast m) (hw : Fast w) :
    Fast (fun q => markCount (m q) (w q)) :=
  nplus (scanCount_fast hm hw) (sweepCount_fast hm hw)

theorem markRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hw : Fast w)
    (ha : BinaryBank A) : TableRows (fun q => markRows (n q) (z q) (m q) (w q) (A q)) := by
  have hs := scanCount_fast hm hw
  let Y := fun q => scanBank (n q) (m q) (w q) (A q)
  have hY : BinaryBank Y := scanBank_fast hn hm hw ha
  have hj : BinaryBank (fun q => placeBank 1 (Y q)) := placeIndex_fast hY
  have hk : BinaryBank (fun q => keyBank 1 (m q) (Y q)) :=
    fun {_} hi => beyond_fast (clog_fast.comp (nplus hm (fast_const 1))) (hj hi)
  intro i hi
  exact concat_fast hs (InteractionLayerWindow.scanRows_fast hn hm hw ha)
    (sweepRows_fast (K:=fun q => keyBank 1 (m q) (Y q)) (J:=fun q => placeBank 1 (Y q))
      (nplus hn hs) hz hm hw hk hj (firstSide_fast (Y:=Y) hY)) hi

theorem markBank_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hw : Fast w)
    (ha : BinaryBank A) : BinaryBank (fun q => markBank (n q) (z q) (m q) (w q) (A q)) := by
  let Y := fun q => scanBank (n q) (m q) (w q) (A q)
  have hY : BinaryBank Y := scanBank_fast hn hm hw ha
  intro i hi j hj
  exact sweepBank_fast (nplus hn (scanCount_fast hm hw)) hz hm hw
    (placeIndex_fast (Y:=Y) hY) (firstSide_fast (Y:=Y) hY) hi hj

end
end FourierSchur.RegisterLoading

end
end

-- Register Bus Turn Keys
section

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
    Available (n+turnCost M g) (2*M) (turnWidth M g) (turnBank n M g) := by
  intro i hi
  apply (CircuitPrinter.Panel.lane_before _ _ _ _).weaken
  have h := Nat.mul_le_mul_left (turnStep M g) (show i+1 ≤ 2*M from hi)
  rw [Nat.mul_succ] at h
  rw [turnCost,Nat.add_assoc]
  exact Nat.add_le_add_left h _

theorem turnKeys_safe (hg : Accepts n (Nat.clog 2 (M+1)) K) (hen : en < n)
    (g e j : ℕ) (side : Bool) : Live n (turnCost M g) (turnKeys n M g e j side K en) := by
  apply tile_safe
  intro i _
  exact CircuitPrinter.Panel.lane_safe (hg.weaken (Nat.le_add_right _ _))
    (hen.trans_le (Nat.le_add_right _ _)) _ _ _ _ _

theorem turnKeys_run {k : Fin (M+1)} (hk : Reads v K (code k))
    (hr : Runs n (turnCost M g) (turnKeys n M g e j side K en) v) :
    ∀ i : Fin (2*M), Reads v (turnBank n M g i.val)
      (code (readKeys (ordering M) e side (InteractionLayerCommon.index g j) (v en) k i)) := by
  intro i
  have hc : M < 2^Nat.clog 2 (M+1) := Nat.le_pow_clog (by decide : 1 < 2) _
  have h : Encodes v (Nat.clog 2 (M+1)) K k.val :=
    fun r hr => (hk ⟨r,hr⟩).trans (LabelRankBits.code_fin k _)

  have he : TurnPair.edge M e i.val < 2^Nat.clog 2 (M+1) :=
    (min_le_left M _).trans_lt hc
  have ht := CircuitPrinter.Panel.lane_run
    (Y:=fun _ => TurnPair.edge M e i.val)
    (T:=fun _ => TurnPair.word (TurnPair.width M g) (TurnPair.record M g e j i.val side))
    (u:=TurnPair.word (TurnPair.width M g) (TurnPair.off g i.val))
    (c:=en) (n:=n + turnStep M g * i.val) (h:=turnWidth M g) (r:=0)
    h ((Nat.le_of_lt_succ k.isLt).trans_lt hc) (fun _ _ => he)
    (tile_run hr i.val i.isLt)
  have hcut := TurnPair.edge_eq e i k
  unfold turnBank
  simp only [CircuitPrinter.Panel.choose_more] at ht
  by_cases hy : cutoff e (ordering M i) < k.val
  · have hy' := hcut.mpr hy
    cases hx : v en
    · simp only [readKeys,chooseKeys,hy,hx,Bool.false_eq_true,if_false,if_true] at ht ⊢
      exact TurnPair.idle_word (g:=g) i ht
    · simp only [readKeys,chooseKeys,hy,hy',hx,if_true] at ht ⊢
      exact TurnPair.live_word (g:=g) e j side i ht
  · have hy' := mt hcut.mp hy
    simp only [readKeys,chooseKeys,hy,hy',if_false] at ht ⊢
    cases hx : v en <;> simp only [hx,Bool.false_eq_true,if_true,if_false] at ht <;>
      exact TurnPair.idle_word (g:=g) i ht

end FourierSchur.RegisterLoading

end
end

-- Circuit Printer Planes Cost
section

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
    boundedAt (physical t u) (Nat.pair z i) (limit z * work z ^ 11) := by
  have hn := (QueryPulseThreshold.base hN).1
  obtain ⟨h₁,h₂⟩ := QueryPulseThreshold.digits hN (by rw [one_mul]; exact hM :
    (limit z:ℝ) ≤ Real.exp (1*work z))
  have h₃ := (QueryPulseThreshold.digits hN (by rw [one_mul]; exact hd :
    (alphabet z:ℝ) ≤ Real.exp (1*work z))).1
  have hw := (Nat.clog_mono_right 2 (by omega :
    limit z+1 ≤ 2*(2*limit z))).trans h₂
  have hl : 1 ≤ work z ^ 2 := Nat.pow_pos (by omega)
  have ht : RegisterBus.Schedule.digits z ≤ work z ^ 2 := by
    rw [RegisterBus.Schedule.digits,Slot.bits_linear,pow_two]
    exact Nat.mul_le_mul_right _ hp
  have hh : width z ≤ 14*work z^2 := by
    unfold width RegisterBus.Clock.header RegisterBus.Clock.span
    omega
  have hb : payload z ≤ 2*limit z*work z^2 :=
    Nat.mul_le_mul_left _ (by omega)
  have hv : headSize z ≤ work z^2 := max_le hl hw
  unfold boundedAt
  rw [RetainedRegisters.Address.loaded]
  have he := pair_budget (n:=Nat.clog 2 (limit z))
    (RetainedRegisters.Choice.arms (payload z) (headSize z) (limit z) (path z)
      (RetainedRegisters.Address.mask z))
    (RetainedRegisters.Choice.select (RetainedRegisters.Address.activeRows t u
      (RetainedRegisters.Address.larger (Nat.pair z i)))
      (RetainedRegisters.Address.idleRows (RetainedRegisters.Address.larger (Nat.pair z i))))
    hn hm hb hv h₁ hh
  refine ⟨hh.trans ?_,he⟩
  have h₄ : 14 ≤ work z ^ 8 := (by decide : 14 ≤ 4^8).trans (Nat.pow_le_pow_left hn _)
  rw [show 10=8+2 by decide,pow_add]
  exact (Nat.mul_le_mul_right _ h₄).trans (Nat.le_mul_of_pos_left _ hm)

theorem one_trace (hi : Installed V lib N M D G R δ)
    (ht : 11 ≤ t) (hp : Slot.bits 1 ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    {l : ℕ}
    (hb : boundedAt B (itemKey (request N M d w D α β) l j r c k) (M*N^t)) (i : ℕ) :
    let z := itemKey (request N M d w D α β) l j r c k
    ∃ v, Trace V lib N M d D (M*N^(t+20)) (cap M D N (t+20))
      (one V B u t (Nat.pair z i)) v := by
  intro z₀
  have hN := (QueryPulseThreshold.base hi.1).1
  have hr : work z₀ = N := by simp [work,z₀]
  have ha : limit z₀ = M := by simp [z₀]
  have he : alphabet z₀ = d := by simp [z₀]
  have hx := panel_budget t u z₀ i (by rw [hr]; exact hi.1) (by rw [hr]; exact hp)
    (by rw [ha]; exact hM) (by rw [ha,hr]; exact hm) (by rw [he,hr]; exact hd')
  rw [ha,hr] at hx
  have h : width (itemKey (request N M d w D α β) l j r c k) ≤ M*N^t :=
    hx.1.trans (lift_bound (by omega) (by omega))
  have hv := retainAt_bound (n:=width) hi (by omega : 2 ≤ t) hM hm hd' h
  obtain ⟨l₀,hl⟩ := (itemPulse_trace (n:=retainAt width) hi hd hD hm
    (hg.trans (Nat.pow_le_pow_right (by omega) (by omega : t ≤ t+2))) hv).1
  let H := cap M D N (t+20)
  have hl' := hl.mono le_rfl (cap_bound (M:=M) (D:=D) hN (by omega : t+2+6 ≤ t+20))
  have h₁ : Trace V lib N M d D (M*N^11) H (physical t u (Nat.pair z₀ i)) [] :=
    Trace.gates _ hx.2.1 hx.2.2
  have h₂ : Trace V lib N M d D (M*N^t) H (B z₀) [] := Trace.gates _ hb.1 hb.2
  have h₃ (back : Bool) : Trace V lib N M d D (M*N^(t+15)) H
      (RegisterBus.itemPhase width back z₀) [] :=
    RegisterBus.itemPhase_trace (n:=width) back hi.1 (by omega) hM hm hd' h
  have hs := chain_trace (chain_trace h₂ hl') h₂.dagger
  have hc := chain_trace (chain_trace (h₃ true) hs) (h₃ false)
  have hw := chain_trace (chain_trace h₁ (attach_trace hc 1 0 1)) h₁.dagger
  have hu : M*N^11 ≤ M*N^(t+15) := lift_bound (by omega) (by omega)
  have ht' : M*N^t ≤ M*N^(t+15) := lift_bound (by omega) (by omega)
  have hv' : M*N^(t+2+6) ≤ M*N^(t+15) := lift_bound (by omega) (by omega)
  have hf : M*N^(t+15)*8 ≤ M*N^(t+20) := by
    calc
      _ ≤ M*N^(t+15)*N^5 := Nat.mul_le_mul_left _
        ((by decide : 8 ≤ 4^5).trans (Nat.pow_le_pow_left hN 5))
      _ = _ := by rw [show t+20=t+15+5 by omega,pow_add N (t+15),mul_assoc]
  have h₀ : 1 ≤ M*N^(t+15) := Nat.mul_pos hM (Nat.pow_pos (by omega))
  have h' := hw.mono (by omega : _ ≤ M*N^(t+20)) le_rfl
  simp only [one,frame,Nat.unpair_pair]
  exact ⟨_,h'⟩

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes Script
section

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
    digital V B u t p s (Nat.pair q a) = script (item V B u t a) p s q := by
  rw [digital,Nat.unpair_pair]

omit [Timing] in
theorem stream_params {F : ℕ → Family} {w r : ℕ → ℕ}
    (hw : Fast w) (hr : Fast r)
    (hf : Printed (fun z : ℕ => F z.unpair.1 z.unpair.2)) :
    Printed (fun z => stream (w z) (r z) (F z)) := by
  have he := loop_printed hw hr hf
  have eq : loop w r (fun z : ℕ => F z.unpair.1 z.unpair.2) =
      (fun z => stream (w z) (r z) (F z)) := by
    funext z
    simp only [loop,Nat.unpair_pair]
  rw [← eq]
  exact he

theorem sweep_params (hv : Printed V) (hb : Printed B) (hu : Exact u)
    (t p s : ℕ) {Z A : ℕ → ℕ} (hz : Fast Z) (ha : Fast A) :
    Printed (fun q => sweep (item V B u t (A q)) p s (Z q)) := by
  have hm := reqM_fast.comp (requestOf_fast.comp hz)
  have hn := reqN_fast.comp (requestOf_fast.comp hz)
  have hw := nprod hm (npow hn s)
  have hr := npow hn 6
  have hc := npow hn (QueryPulseThreshold.pulseDegree (1+4+6) 1 p)
  have hd := bandSize_fast hm (reqd_fast.comp (requestOf_fast.comp hz))
  have hf := TMPair.unpair.fst
  have hs := TMPair.unpair.snd
  unfold sweep slab
  apply stream_params hw hr
  apply stream_params (hw.comp hf) (hc.comp hf)
  apply stream_params ((hw.comp hf).comp hf) ((hd.comp hf).comp hf)
  have hz' := pair_nat (hz.comp hf) hs
  have hr' := pair_nat (hz'.comp hf) hs
  have hc' := pair_nat (hr'.comp hf) hs
  exact (full_printed hv hb hu t).reindex (pair_nat hc' (((ha.comp hf).comp hf).comp hf))

theorem issue_params (hv : Printed V) (hb : Printed B) (hu : Exact u)
    (t p s : ℕ) {Q A R : ℕ → ℕ} (hq : Fast Q) (ha : Fast A) (hr : Fast R) :
    Printed (fun z => issue (sweep (item V B u t (A z)) p s) (Q z) (R z)) := by
  have hp := pLevel_fast (reqN_fast.comp hq)
  have hi := indexI_fast hp hr
  have hj := indexJ_fast hp hr
  exact Slot.selectCall_printed (sweep_params hv hb hu t p s (placeKey_fast hq hi hj) ha)
    (barred_fast hj hr) (adjoint_fast hr)

theorem digital_printed (hv : Printed V) (hb : Printed B) (hu : Exact u)
    (t p s : ℕ) : Printed (digital V B u t p s) := by
  have hf := TMPair.unpair.fst
  have hs := TMPair.unpair.snd
  have hn := reqN_fast.comp hf
  unfold digital script
  exact stream_params (nprod (reqM_fast.comp hf) (npow hn s)) (visitCount_fast hn)
    (issue_params hv hb hu t p s (hf.comp hf) (hs.comp hf) hs)

theorem digital_width (V B : Family) (u : ℕ → ℝ) (t p s N M d w D h l a : ℕ) :
    (digital V B u t p s (Nat.pair (request N M d w D h l) a)).1 = M*N^s+1 := by
  simp only [digital_pair,script,stream,reqN_request,reqM_request]

end FourierSchur.CircuitPrinter.Planes

end
end

-- Circuit Printer Planes Action
section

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
    payload z + (1 + headSize z) ≤ (one V B u t (Nat.pair z i)).1 :=
  (RetainedRegisters.Address.room t u z i).1.trans
    ((le_max_left _ _).trans (le_max_left _ _))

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
    step (full V B u t (Nat.pair z a)) (store τ (x 0)) (store τ (x a)) (a*(2*ε)) := by
  subst b n
  rw [full_eq]
  refine ⟨hw,stream_step (w:=extent t z a) (n:=a+(payload z+headSize z)) (f:=shot V B u t z a) (r:=a) (ε:=2*ε)
    (fun i => store τ (x i)) hw ?_⟩
  intro i hi
  refine ⟨hf i hi,?_⟩
  obtain ⟨h,h'⟩ := attach_step (b:=payload z) (n:=headSize z) (one V B u t (Nat.pair z i)) hτ ⟨i,hi⟩ (x i)
    (x (i+1)) hε (room (V:=V) (B:=B) (u:=u) t z i) (he ⟨i,hi⟩)
  exact ⟨h,h'.trans (mul_le_of_le_one_right (by positivity) (hx i hi))⟩

end FourierSchur.CircuitPrinter.Planes

end
end

-- Register Bus Lift Ports
section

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
    Turns B N M d w D a b hd := by
  intro i j r c g side e l s z en τ α x
  have ht := (h i j r c g side e l τ).lift hd α x
  have he : turnTarget N g.val e.val l.val side en τ hd α x =
      InteractionLayerShare.collect α (RegisterBus.finished hd
        (turnOutput N g.val e.val l.val side en τ hd) x) := by
    unfold turnTarget turnState
    apply congrArg (InteractionLayerShare.collect α)
    funext u
    simp only [InteractionLayerRoute.fullFrame,map_sum,map_smul,Slot.realize_rows]
    rfl
  rw [he]
  exact ht

theorem BasisSplits.lift (h : BasisSplits B N M d w D a b) (hd : 1 ≤ d) :
    Splits B N M d w D a b hd := by
  intro i j r c g l p s z en τ α x rs ha hm
  have ht := (h i j r c g l p τ rs ha).lift hd α x
  have he : cutPacked N l.val en τ hd hm rs α x =
      InteractionLayerShare.collect α (RegisterBus.finished hd (cutOutput N l.val en τ rs) x) := by
    unfold cutPacked cutReordered
    apply congrArg (InteractionLayerShare.collect α)
    funext u
    simp only [InteractionLayerEvolve.cutFrame,InteractionLayerEvolve.cutRow,
      LinearIsometryEquiv.trans_apply,map_sum,map_smul,Slot.realize_rows,Slot.retag_rows]
    rfl
  rw [he]
  exact ht

end FourierSchur.InteractionLayerGeneral

end
end

-- Interaction Layer General Real
section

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
      (turnBus N en τ hd α x) (turnBus N en τ hd α x) 0 := by
  intro s z
  have he := RegisterBus.itemPhase_eq RegisterBus.Schedule.width back N M d w D a b i j r c s hm
  simp only [s,Prepare.width_item,RegisterBus.index_turn] at he
  rw [he]
  exact RegisterBus.idle_action hm hd (arms M 0 (fun _ => false))
    (headTag N en τ) back x α

theorem cut_phase (hm : 0 < M) (hd : 2 ≤ d) (N w D a b i j r c : ℕ)
    (g : Fin (bandCount M)) (l : Fin (cuts M d)) (p : Fin 3) (back : Bool)
    (en : ℕ → Bool) (τ : ℝ) {rs : InteractionLayerLink.Strips M d}
    (ha : Panel.Assigned rs en l.val) (α : X → ℂ) (x : FullFamily M d X) :
    let s := (enumerate M d (g,.inr (l,p))).val
    let z := itemKey (request N M d w D a b) i j r c s
    PortAction (itemPhase RegisterBus.Schedule.width back z).2
      (cutBus N l.val en τ (by omega : 1 ≤ d) α x)
      (cutBus N l.val en τ (by omega) α (changed rs p back x)) 0 := by
  intro s z
  have he := RegisterBus.itemPhase_eq RegisterBus.Schedule.width back N M d w D a b i j r c s hm
  simp only [s,Prepare.width_item,RegisterBus.index_cut,(cut_eq g l p).2.2.2] at he
  rw [he]
  exact ha.ports hm hd (headTag N en τ) p back x α

theorem turn_device (hi : Installed V lib N M D G R δ) (hg : G ≤ N^t) (hd : 1 ≤ d)
    (hj : d ≤ D) (hw : w ≤ D) (a b i j r c : ℕ) (α : X → ℂ)
    {g : Fin (bandCount M)} {side : Bool} {e l : Fin (bandCount M)}
    (h : ∀ k : Positive M, Fired D w m (g,.inl (side,e,l)) (en k.val.val) τ (x k) (y k)) :
    let s := (enumerate M d (g,.inl (side,e,l))).val
    let z := itemKey (request N M d w D a b) i j r c s
    Pointwise (itemPulse V t (retainAt RegisterBus.Schedule.width) z)
      (turnTarget N g.val e.val l.val side en τ hd α x)
      (turnTarget N g.val e.val l.val side en τ hd α y)
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  have hm := (hi.2.2.1 d hd hj).sites
  have he := turn_eq (d:=d) g side e l
  simp only [itemPulse_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,retainAt,retain,
    Prepare.width_item,requestAt_itemKey,bandAt_itemKey,reqM_request,reqd_request,
    he.1,if_true,he.2.1]
  exact turn_pulse hi hg hd hj hw h (keep N 0 (fun _ => false) en τ) α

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
      (QueryPhysical.accuracy (Slot.bits N) M d D δ) := by
  have hm := (hi.2.2.1 d hd hj).sites
  have he := cut_eq g l p
  simp only [itemPulse_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm,retainAt,retain,
    Prepare.width_item,requestAt_itemKey,bandAt_itemKey,reqM_request,reqd_request,
    he.1,Bool.false_eq_true,if_false,he.2.2.2]
  exact retag_pulse hi hg hd hj hw hk ha.depth hb (keep N (l.val/Nat.clog 2 d) en en τ) α
    (RegisterLoading.retag _ M d)

end FourierSchur.InteractionLayerGeneral

end
end

-- Ordering Circuit Packed
section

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
    payload hd k x = code (Packed.mk (padded hd k x)) := by
  apply (GridTensorCore.read (OriginalAlphabet.Hot.rows M (Nat.clog 2 d))).injective
  rw [payload,Equiv.apply_symm_apply]
  funext i b
  exact (SchurCode.pack_bit (fun i => code (padded hd k x i)) i b).symm

theorem concrete_word (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    join (code k) ((concreteEncoding (Fin M) (Fin d)).code (padded hd k x) ∘
      finCongr (congrArg (· * width (Fin d)) (Fintype.card_fin M).symm)) =
      word hd k x :=
  congrArg (join (code k)) (concreteCode_rows (padded hd k x))

def side (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) : RowHalvingPrint.Block M d :=
  (k,⟨padded hd k x⟩)

theorem word_code (hd : 1 ≤ d) (k : Fin (M+1)) (x : Word k.val d) :
    word hd k x = code (side hd k x) := by
  rw [word,payload_packed,side,RectOne.pair_code]

theorem pair_code (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d) :
    pair hd k x y = code (side hd k x,side hd k y) := by
  rw [pair,word_code,word_code]
  exact (RectOne.pair_code (side hd k x) (side hd k y)).symm

def output (hd : 1 ≤ d) (q : RectEncoder.Label M d w) : Space (pairSize M d) :=
  ∑ x, ∑ y, RectTrace.W1 q.val.2.2.1 q.val.2.2.2 q.property.1 x y •
    ket (pair hd q.val.1 x y)

theorem output_eq (hd : 1 ≤ d) (q : RectEncoder.Label M d w) :
    transport (order M d).symm (RectEncoder.output hd q) = output hd q := by
  simp only [RectEncoder.output,output,map_sum,map_smul,transport_ket,Equiv.symm_symm,pair_eq]

theorem output_label (hd : 1 ≤ d) (q : Inputs M d w) :
    output hd (AppendPort.label q) = column hd 1 q :=
  (output_eq hd (AppendPort.label q)).symm.trans (input_eq hd q)

def load (hd : 1 ≤ d) (a : InteractionLayerLength.Amps M d) : Space (pairSize M d) :=
  ∑ j : InteractionLayerLength.Block M d, a j.1 j.2 • ket (pair hd j.1 j.2.1 j.2.2)

theorem load_eq (hd : 1 ≤ d) (a : InteractionLayerLength.Amps M d) :
    transport (order M d).symm (InteractionLayerLength.load hd a) = load hd a := by
  simp only [InteractionLayerLength.load,InteractionLayerLength.addresses,RowRecursion.wires,
    load,map_sum,map_smul,transport_ket,Equiv.symm_symm,pair_eq]

theorem column_sum (hd : 1 ≤ d) (t : ℝ) (x : Inputs M d w → ℂ) :
    ∑ q, x q • column hd t q = load hd (InteractionLayerLength.encoded t
      (InteractionLayerLength.extend x)) := by
  rw [← load_eq,← InteractionLayerLength.column_sum]
  simp only [map_sum,map_smul,column_eq]

theorem column_norm (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (x : Inputs M d w → ℂ) :
    ‖∑ q, x q • column (by omega) t q‖^2 = ∑ q, ‖x q‖^2 := by
  rw [← (transport (order M d)).norm_map]
  exact (congrArg (fun v => ‖v‖^2) (superposition (by omega : 1 ≤ d) t id x)).trans
    (InteractionLayerLength.column_norm hd ht x)

end FourierSchur.InteractionLayerNext.Order

end
end

-- Register Loading Directory
section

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
    Encodes v (width A) p (addr x).val := by
  intro i hi
  let k : Fin (width (RoutingRecord.Word (width A))) :=
    ⟨i,hi.trans_eq (SortedJoin.width_word _).symm⟩
  exact ((addr_reads h) k).trans (SortedJoin.code_word _ k)

def pin (z i : ℕ) := joinAt 1 (fun _ => z+1) (fixedWord z i)
def requestCount (M N b : ℕ) := lookupCount (2*M) N (1+bits (2*M)) b
def ask (n z M N b : ℕ) (X Y : DataBank) :=
  lookupRows n (2*M) N (1+bits (2*M)) b X Y (pin z)
def valid (n M N b : ℕ) := lookupFlag n (2*M) N (1+bits (2*M)) b
def value (n M N b : ℕ) := lookupBank n (2*M) N (1+bits (2*M)) b

theorem pins_safe (hz : z+2 ≤ n) (M N : ℕ) : Available n N (1+bits (2*M)) (pin z) :=
  fun i _ => join_safe (fun _ _ => by omega) ((fixedWord_safe z i _).weaken hz)

theorem pins_run (hx : FixedPair v z) (hn : N ≤ 4*M) :
    Carries v (pin z) (fun i : Fin N => addr (true,idx (2*M) i.val)) := by
  intro i
  have h : Reads v (fixedWord z i.val) (code (idx (2*M) i.val)) :=
    mark_index (by omega) (fixedWord_run hx _ _)
  have hf : Reads v (fun _ => z+1) (code true) := fun _ => hx.2
  exact encoded_addr (hf.paired h)

section
variable (hz : z+2 ≤ n) (hx : Available n (2*M) (1+bits (2*M)) X) (hy : Available n (2*M) b Y)
include hz hx hy

theorem ask_safe (N : ℕ) : Live n (requestCount M N b) (ask n z M N b X Y) :=
  lookup_safe ⟨hx,hy⟩ (pins_safe hz M N)

theorem ask_before (N : ℕ) :
    Accepts (n+requestCount M N b) N (valid n M N b) ∧
    Available (n+requestCount M N b) N b (value n M N b) :=
  lookup_before ⟨hx,hy⟩ (pins_safe hz M N)

omit hz hx hy in
theorem ask_run (q : Input (2*M) w) (K : ℕ) (t : Letters (2*M) b)
    (hn : N ≤ 4*M) (hp : FixedPair v z)
    (ht : ∀ i : Fin (2*M), Reads v (X i.val) (code (ticket q K i))) (hv : Carries v Y t)
    (hr : Runs n (requestCount M N b) (ask n z M N b X Y) v) :
    ∀ i : Fin N, v (valid n M N b i.val) = (InteractionLayerRoute.search q K N t i).1 ∧
      Encodes v b (value n M N b i.val) (InteractionLayerRoute.search q K N t i).2.val := by
  have hi : RecordInputs v (directory q K N t).1 X Y :=
    fun i => ⟨encoded_addr (ht i),hv i⟩
  exact lookup_run (directory q K N t) hi (pins_run hp hn) hr

end

section
variable {n m k a b : ℕ → ℕ} {X Y A : ℕ → DataBank}

theorem lookupCount_fast (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    Fast (fun q => lookupCount (m q) (k q) (a q) (b q)) :=
  nplus (fast_const 2) (nplus (answerCost_fast (nplus hm hk) ha hb)
    (nprod (nprod (fast_const 4) hb) hk))

theorem lookupFlag_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    TableBits (fun q => lookupFlag (n q) (m q) (k q) (a q) (b q)) :=
  fun {_} hi => answerAddr_fast (nplus hn (fast_const 2)) (nplus hm hk) ha hb (nplus hm hi)

theorem lookupBase_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    TableBits (fun q => lookupBase (n q) (m q) (k q) (a q) (b q)) :=
  fun {_} hi => nplus (nplus (nplus hn (fast_const 2)) (answerCost_fast (nplus hm hk) ha hb))
    (nprod (nprod (fast_const 4) hb) hi)

theorem lookupBank_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b) :
    BinaryBank (fun q => lookupBank (n q) (m q) (k q) (a q) (b q)) :=
  fun {_} hi {_} hj => moved_fast (lookupBase_fast hn hm hk ha hb hi) hj

theorem payloads_fast (hn : Fast n) (hm : Fast m) (hy : BinaryBank Y) :
    BinaryBank (fun q => payloads (n q) (m q) (Y q)) :=
  mixBanks_fast hm hy (D:=fun q _ => fixedWord (n q) 0)
    (fun {_} _ => fixedWord_fast hn (fast_const 0))

theorem lookupRows_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) (ha : Fast a) (hb : Fast b)
    (hx : BinaryBank X) (hy : BinaryBank Y) (hu : BinaryBank A) :
    TableRows (fun q => lookupRows (n q) (m q) (k q) (a q) (b q) (X q) (Y q) (A q)) := by
  have ht : BinaryBank (fun q => mixKeys (n q) (m q) (X q) (A q)) := mixKeys_fast hn hm hx hu
  have hp : BinaryBank (fun q => payloads (n q) (m q) (Y q)) := payloads_fast hn hm hy
  have he := nplus hn (fast_const 2)
  have hf := nplus hm hk
  intro j hj
  refine concat_fast (fast_const 2) firstPair_fast ?_ hj
  intro l hl
  refine concat_fast (answerCost_fast hf ha hb)
    (answerRows_fast he hf ha hb ht hp) ?_ hl
  intro u hu'
  apply tile_fast (nprod (fast_const 4) hb) hu'
  intro i r hi hr
  exact move_fast (lookupBase_fast hn hm hk ha hb hi)
    (lookupFlag_fast hn hm hk ha hb hi) (historyBank_fast he hf ha hb ht hp (nplus hm hi))
    (fixedWord_fast hn (fast_const 0)) hr

end

end FourierSchur.RegisterLoading

end
end

-- Register Loading Tag
section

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

theorem head_width (M : ℕ) : width (Head M) = 1+bits (2*M) := by
  change 1 + width (RoutingRecord.Word (width (Index (2*M)))) = _
  exact congrArg (1+·) (SortedJoin.width_word _)

theorem pick_width (M : ℕ) : width (Pick M) = 1+bits (2*M)+(bits (2*M)+1) := by
  exact congrArg (· + (bits (2*M)+1)) (head_width M)

def itemTag (z M : ℕ) (A : DataBank) (i : ℕ) :=
  let t := bits (2*M)
  let B := beyond t (A i)
  joinAt (width (Head M)) (joinAt 1 (fun _ => z+1) (A i)) (joinAt t (beyond 1 B) B)

def slotTag (z M K : ℕ) (H : DataBank) (c : Bool) (i : ℕ) :=
  joinAt (width (Head M)) (H (i/K)) (joinAt (bits (2*M)) (fixedWord z (i%K))
    (fun _ => bitAddr z c))

theorem itemTag_safe (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A) :
    Available n (2*M) (width (Pick M)) (itemTag z M A) := by
  intro i hi
  have h := ha i hi
  unfold markWidth at h
  obtain ⟨hl,hr⟩ := split_safe h
  obtain ⟨hf,hp⟩ := split_safe hr
  have hd : Accepts n (width (Head M)) (joinAt 1 (fun _ => z+1) (A i)) := by
    rw [head_width]
    exact join_safe (fun _ _ => by omega) hl
  exact join_safe hd (join_safe (split_safe hp).1 hf)

theorem slotTag_safe (hz : z+2 ≤ n) (hh : Available n N (width (Head M)) H) (K : ℕ) (c : Bool) :
    Available n (N*K) (width (Pick M)) (slotTag z M K H c) := by
  intro i hi
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro he; simp [he] at hi)
  have hb : Accepts n 1 (fun _ => bitAddr z c) := by
    intro j hj
    unfold bitAddr
    split <;> dsimp only <;> omega
  exact join_safe (hh _ ((Nat.div_lt_iff_lt_mul hk).mpr hi))
    (join_safe ((fixedWord_safe z (i%K) (bits (2*M))).weaken hz) hb)

theorem itemTag_read (q : Input (2*M) w) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i))) (i : Fin (2*M)) :
    Reads v (itemTag z M A i.val) (code
      (((true,addr (row (marks q) i)) : Head M),pos (marks q) i,face (marks q) i)) := by
  have h : Reads v (fun _ => z+1) (code true) := fun _ => hz.2
  obtain ⟨hr,hs⟩ := (ha i).parts
  obtain ⟨hf,hp⟩ := hs.parts
  exact (h.paired (addr_reads hr)).paired (hp.parts.1.paired hf)

theorem slotTag_read (q : Input (2*M) w) (hz : FixedPair v z) (hk : K ≤ 2*(2*M))
    (hh : ∀ i : Fin N, Reads v (H i.val) (code (heads q K N i))) (c : Bool) (i : Fin (N*K)) :
    let a := (finProdFinEquiv : Fin N × Fin K ≃ Fin (N*K)).symm i
    Reads v (slotTag z M K H c i.val) (code (heads q K N a.1,idx (2*M) a.2.val,c)) := by
  intro a
  have h : Reads v (fun _ => bitAddr z c) (code c) := fun _ => bitAddr_run hz c
  have ht : Reads v (fixedWord z a.2.val) (code (idx (2*M) a.2.val)) :=
    mark_index (a.2.isLt.le.trans hk) (fixedWord_run hz _ _)
  exact (hh a.1).paired (ht.paired h)

section
variable {z M K : ℕ → ℕ} {A H : ℕ → DataBank} {c : ℕ → Bool}

theorem head_fast (hm : Fast M) : Fast (fun q => width (Head (M q))) := by
  simp only [head_width]
  exact nplus (fast_const 1) (scanBits_fast (nprod (fast_const 2) hm))

theorem pick_fast (hm : Fast M) : Fast (fun q => width (Pick (M q))) := by
  simp only [pick_width]
  have h := scanBits_fast (nprod (fast_const 2) hm)
  exact nplus (nplus (fast_const 1) h) (nplus h (fast_const 1))

theorem itemTag_fast (hz : Fast z) (hm : Fast M) (ha : BinaryBank A) :
    BinaryBank (fun q => itemTag (z q) (M q) (A q)) := by
  intro i hi j hj
  have ht := scanBits_fast (nprod (fast_const 2) hm)
  have hb : TableBits (fun q => beyond (bits (2*M q)) (A q (i q))) := beyond_fast ht (ha hi)
  exact joinAt_fast (head_fast hm)
    (joinAt_fast (A:=fun q _ => z q + 1) (fast_const 1) (fun {_} _ => nplus hz (fast_const 1)) (ha hi))
    (joinAt_fast ht (beyond_fast (fast_const 1) hb) hb) hj

theorem slotTag_fast (hz : Fast z) (hm : Fast M) (hk : Fast K) (hh : BinaryBank H) (hc : Fast c) :
    BinaryBank (fun q => slotTag (z q) (M q) (K q) (H q) (c q)) := by
  intro i hi
  exact joinAt_fast (head_fast hm) (hh (TMDiv.nat_div.comp (hi.pair hk)))
    (joinAt_fast (scanBits_fast (nprod (fast_const 2) hm))
      (fixedWord_fast hz (TMDiv.nat_mod.comp (hi.pair hk))) (fun {_} _ => bitAddr_fast hz hc))

end
end FourierSchur.RegisterLoading

end
end

-- Register Loading Print
section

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
    TableRows (fun q => conjunction (n q) (a q) (b q)) :=
  fun {_} hi => fast_if_eq (z:=0) hi (fast_nand ha hb) (fast_nand hn hn)

theorem screen_fast (hn : Fast n) (ha : Fast a) (hx : TableBits X) :
    TableRows (fun q => screen (n q) (a q) (X q)) := by
  intro i hi
  apply tile_fast (fast_const 2) hi
  intro j k hj hk
  exact conj_fast (nplus hn (nprod (fast_const 2) hj)) ha (hx hj) hk

theorem channel_fast (hn : Fast n) : TableBits (fun q => channel (n q)) :=
  fun {_} hi => nplus (nplus hn (nprod (fast_const 2) hi)) (fast_const 1)

theorem append_fast {A B : ℕ → ℕ → Step} (hn : Fast n) (ha : TableRows A) (hb : TableRows B) :
    TableRows (fun q => concatAt (n q) (A q) (B q)) :=
  fun {_} hi => concat_fast hn ha hb hi

theorem runRows_fast (hn : Fast n) (hw : Fast w) (ha : Fast a) (hb : Fast b) (hc : Fast c)
    (hx : TableBits X) (hy : TableBits Y) (hz : TableBits Z) :
    TableRows (fun q => runRows (n q) (w q) (a q) (b q) (c q) (X q) (Y q) (Z q)) := by
  have h₂ := nplus hn (fast_const 2)
  have h₄ := nplus h₂ (fast_const 2)
  have he := nplus hn (fast_const 1)
  have hm := nplus (fast_const 1) (nprod (fast_const 3) hw)
  intro i hi
  exact append_fast (fast_const 2) (conj_fast hn ha hb)
    (append_fast (fast_const 2) (conj_fast h₂ he hc)
      (append_fast hm (muxRows_fast h₄ (nplus h₂ (fast_const 1)) hy hx)
        (screen_fast (nplus h₄ hm) he hz))) hi

theorem bank_fast (hn : Fast n) (hw : Fast w) (hs : Fast s) :
    TableBits (fun q => bank (n q) (w q) (s q)) := by
  have h₂ := nplus hn (fast_const 2)
  have h₄ := nplus h₂ (fast_const 2)
  have ht := nplus h₄ (nplus (fast_const 1) (nprod (fast_const 3) hw))
  have hc : TableBits (fun q _ => n q+2+1) := fun {_} _ => nplus h₂ (fast_const 1)
  intro i hi
  exact joinAt_fast (nplus hw (nplus (fast_const 1) hs))
    (joinAt_fast hw (muxWord_fast h₄) (joinAt_fast (A:=fun q _ => n q+2+1) (fast_const 1) hc (channel_fast ht)))
    (beyond_fast hs (channel_fast ht)) hi

variable (hw : Fast w) (hs : Fast s) (hh : Fast h)

include hw hs hh

theorem input_fast : Fast (fun q => input (w q) (s q) (h q)) :=
  nplus (fast_const 1) (nplus (fast_const 1) (nplus (fast_const 1) (nplus hw (nplus hw (nplus hs hh)))))

theorem span_fast : Fast (fun q => span (w q) (s q) (h q)) :=
  nplus (nplus hw (nplus (fast_const 1) hs)) hh

theorem steps_fast : Fast (fun q => steps (w q) (s q) (h q)) :=
  nplus (fast_const 1) (nplus (fast_const 2) (nplus (fast_const 2)
    (nplus (nplus (fast_const 1) (nprod (fast_const 3) hw)) (nprod (fast_const 2) (nplus hs hh)))))

theorem rows_fast : TableRows (fun q => rows (w q) (s q) (h q)) := by
  have h₀ : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  have h₁ : TableBits (fun _ : ℕ => beyond 1 id) := beyond_fast (fast_const 1) h₀
  have ha : TableBits (fun _ : ℕ => start) := beyond_fast (fast_const 1) (beyond_fast (fast_const 1) h₁)
  have hf : TableRows (fun _ _ : ℕ => fixedStep false) := fun {_} _ => fast_fixed (fast_const false)
  intro i hi
  exact append_fast (A:=fun _ _ => fixedStep false) (fast_const 1) hf (runRows_fast (nplus (input_fast hw hs hh) (fast_const 1))
    hw (fast_const 0) (fast_const 1) (fast_const 2) (X:=fun _ => start) ha (beyond_fast hw ha)
      (beyond_fast hw (beyond_fast hw ha))) hi

theorem outputs_fast : TableBits (fun q => outputs (w q) (s q) (h q)) := by
  have hi := input_fast hw hs hh
  have ho : TableBits (fun q _ => input (w q) (s q) (h q)) := fun {_} _ => hi
  intro i hi'
  exact joinAt_fast (B:=fun q _ => input (w q) (s q) (h q))
    (span_fast hw hs hh) (bank_fast (nplus hi (fast_const 1)) hw hs) ho hi'

def device (w s h : ℕ) : Σ n, Circuit n := ⟨space w s h,circuit w s h⟩

theorem printed : Printed (fun q => device (w q) (s q) (h q)) := by
  have hi := input_fast hw hs hh
  have ho := span_fast hw hs hh
  have ht := steps_fast hw hs hh
  have hw' := hw.comp TMPair.unpair.fst
  have hs' := hs.comp TMPair.unpair.fst
  have hh' := hh.comp TMPair.unpair.fst
  have hc : Uniform parameters (fun q => space (w q) (s q) (h q))
      (fun q => circuit (w q) (s q) (h q)) :=
    flat_print (R:=fun q => rows (w q) (s q) (h q)) (O:=fun q => outputs (w q) (s q) (h q))
      hi ho ht (rows_fast hw' hs' hh' TMPair.unpair.snd)
      (outputs_fast hw' hs' hh' (min_binary TMPair.unpair.snd (ho.comp TMPair.unpair.fst)))
      (fun q => rows_safe _ _ _) (fun q => outputs_safe _ _ _)
  exact ⟨flatWidth_fast hi ho ht,hc,TMAdjoint.uniform_dagger hc⟩

omit hw hs hh in
theorem trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N M d D : ℕ} {H : ℝ}
    (w s h : ℕ) : Trace V lib N M d D (96*(w+s+h+1)) H (device w s h) [] := by
  apply InteractionLayerNext.Trace.gates
  · unfold space flatWidth scratchSize steps count span input
    omega
  · exact (circuit_cost w s h).trans (by unfold steps count span; omega)

end FourierSchur.RegisterLoading

end
end

-- Register Bus Turn Keys TM
section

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
    Fast (fun q => pos (M q) (i q)) :=
  A2TM.choose (p:=fun q => i q < M q) (nat_lt.comp (hi.pair hm)) hi
    (nat_sub.comp (hi.pair hm))

theorem edge_fast (hm : Fast M) (he : Small e) (hi : Fast i) :
    Fast (fun q => edge (M q) (e q) (i q)) := by
  have hx := pos_fast hm hi
  have hp := A2TMSqrt.power he
  have hu := TMDiv.nat_div.comp (hx.pair hp)
  have hv := TMDiv.nat_div.comp (hu.pair (fast_const 2))
  exact min_binary hm (max_fast hx (nprod (nplus (nprod (fast_const 2) hv) (fast_const 1)) hp))

theorem hop_small (hg : Small g) (hj : Fast j) : Small (fun q => hop (g q) (j q)) := by
  refine small_of_cap (A2TM.choose (p:=fun q => j q < g q+1)
    (nat_lt.comp (hj.pair (nplus hg.binary (fast_const 1)))) hj (fast_const 0)) hg ?_
  intro q
  unfold hop
  split <;> omega

theorem same_fast (ha : Fast a) (hb : Fast b) : Fast (fun q => decide (a q = b q)) := by
  have ht (x y : Bool) : decide (x = y) = !(x ^^ y) := by cases x <;> cases y <;> rfl
  simp only [ht]
  exact (ha.xor hb).not

theorem raw_fast (hg : Small g) (hx : Fast x) (hp : Small p) (hi : Fast i)
    (hb : Fast b) (ha : Fast a) :
    Fast (fun q => raw (g q) (x q) (p q) (i q) (b q) (a q)) := by
  have hu := TMDiv.nat_div.comp (hx.pair (A2TMSqrt.power hp))
  have hv := TMDiv.nat_div.comp (hu.pair (fast_const 2))
  have hr := TMDiv.nat_mod.comp (hu.pair (fast_const 2))
  have ht := TMDiv.nat_mod.comp (hx.pair (fast_const 2))
  have hh := A2TMSqrt.power hg
  have hc := ((nat_eq.comp (hr.pair (fast_const 0))).or
    (nat_eq.comp (hp.binary.pair (fast_const 0)))).or (nat_eq.comp (ht.pair (fast_const 0)))
  have hs := ((same_fast ha hb).and (nat_lt.comp (hv.pair hh))).and hc
  exact hs.branch (hv.pair (nat_eq.comp (hr.pair (fast_const 1))))
    ((nplus hh hi).pair (fast_const false))

theorem record_fast (hm : Fast M) (hg : Small g) (he : Small e) (hj : Fast j)
    (hi : Fast i) (hb : Fast b) :
    Fast (fun q => record (M q) (g q) (e q) (j q) (i q) (b q)) :=
  raw_fast hg (TMDiv.nat_div.comp ((pos_fast hm hi).pair (A2TMSqrt.power he)))
    (hop_small hg hj) hi hb (nat_lt.comp (hi.pair hm)).not

theorem word_fast (hw : Fast w) (ht : Fast t) (hi : Fast i) :
    Fast (fun q => word (w q) (t q) (i q)) :=
  A2TM.choose (p:=fun q => i q < w q) (nat_lt.comp (hi.pair hw))
    (bit_fast.comp (ht.fst.pair hi)) ht.snd

theorem width_fast (hm : Fast M) (hg : Small g) : Fast (fun q => width (M q) (g q)) :=
  clog_fast.comp (nplus (A2TMSqrt.power hg) (nprod (fast_const 2) hm))

end TurnPair

variable {M g e j n en : ℕ → ℕ} {side : ℕ → Bool} {K : ℕ → ℕ → ℕ}

theorem turnStep_fast (hm : Fast M) (hg : Small g) : Fast (fun q => turnStep (M q) (g q)) :=
  CircuitPrinter.Panel.span_fast (clog_fast.comp (nplus hm (fast_const 1)))
    (nplus (TurnPair.width_fast hm hg) (fast_const 1)) (fast_const 0)

theorem turnCost_fast (hm : Fast M) (hg : Small g) : Fast (fun q => turnCost (M q) (g q)) :=
  nprod (turnStep_fast hm hg) (nprod (fast_const 2) hm)

theorem turnBank_fast (hn : Fast n) (hm : Fast M) (hg : Small g) :
    BinaryBank (fun q => turnBank (n q) (M q) (g q)) := by
  intro i hi j hj
  have h := RegisterBus.Clock.count_fast (clog_fast.comp (nplus hm (fast_const 1)))
    (nplus (TurnPair.width_fast hm hg) (fast_const 1)) (fast_const 0)
  exact muxWord_fast (nplus (nplus hn (nprod (turnStep_fast hm hg) hi)) h) hj

theorem turnKeys_fast (hn : Fast n) (hm : Fast M) (hg : Small g) (he : Small e)
    (hj : Fast j) (hb : Fast side) (hk : TableBits K) (hen : Fast en) :
    TableRows (fun q => turnKeys (n q) (M q) (g q) (e q) (j q) (side q) (K q) (en q)) := by
  have hw := TurnPair.width_fast hm hg
  have hs := turnStep_fast hm hg
  intro i hi
  unfold turnKeys
  apply tile_fast hs hi
  intro a l ha hl
  have hf := TurnPair.record_fast hm hg he hj ha hb
  have ho := (nplus (A2TMSqrt.power hg) ha).pair (fast_const false)
  exact CircuitPrinter.Panel.lane_fast
    (Y:=fun q _ => TurnPair.edge (M q) (e q) (a q))
    (T:=fun q _ => TurnPair.word (TurnPair.width (M q) (g q))
      (TurnPair.record (M q) (g q) (e q) (j q) (a q) (side q)))
    (u:=fun q => TurnPair.word (TurnPair.width (M q) (g q)) (TurnPair.off (g q) (a q)))
    (nplus hn (nprod hs ha))
    (clog_fast.comp (nplus hm (fast_const 1))) (nplus hw (fast_const 1))
    (fast_const 0) hen hk (fun {_} _ => TurnPair.edge_fast hm he ha)
    (fun {_ _} _ hr => TurnPair.word_fast hw hf hr)
    (fun {_} hr => TurnPair.word_fast hw ho hr) hl

end FourierSchur.RegisterLoading

end
end

-- Register Bus Turn Fee
section

/-! Total number of NAND gates for the rotation key bank, including
the idle and duplicate-control cases. -/
set_option autoImplicit false
set_option maxHeartbeats 410000
noncomputable section
namespace FourierSchur.RegisterLoading
variable {M g : ℕ}

theorem turnWidth_le (hm : 0 < M) (hg : g ≤ Nat.clog 2 M) :
    turnWidth M g ≤ Nat.clog 2 (4*M)+1 := by
  have hu := (Nat.pow_le_pow_right (by decide : 0 < 2) hg).trans
    (QuerySegmentsRotation.power hm)
  exact Nat.succ_le_succ (Nat.clog_mono_right 2 (by omega : 2^g+2*M ≤ 4*M))

theorem turnCost_le (hm : 0 < M) (hg : g ≤ Nat.clog 2 M) :
    turnCost M g ≤ 36*M*(Nat.clog 2 (4*M)+1) := by
  have hu := turnWidth_le hm hg
  have hv := Nat.clog_mono_right 2 (by omega : M+1 ≤ 4*M)
  have hh : turnStep M g ≤ 18 * (Nat.clog 2 (4*M)+1) := by
    unfold turnStep CircuitPrinter.Panel.span RegisterBus.Clock.count RegisterBus.Clock.fee
    omega
  exact (Nat.mul_le_mul_right (2*M) hh).trans_eq (by ring)

end FourierSchur.RegisterLoading

end
end

-- Circuit Printer Planes Bill
section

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
      a + M*N^(t+20) := by
  simp [extent,work]

theorem full_trace (hi : Installed V lib N M D G R δ)
    (ht : 11 ≤ t) (hp : Slot.bits 1 ≤ N)
    (hM : 0 < M) (hm : (M:ℝ) ≤ Real.exp N)
    (hd : 0 < d) (hD : d ≤ D) (hd' : (d:ℝ) ≤ Real.exp N) (hg : G ≤ N^t)
    (ha : a ≤ N^t) {l : ℕ}
    (hb : boundedAt B (itemKey (request N M d w D α β) l j r c k) (M*N^t)) :
    let z := itemKey (request N M d w D α β) l j r c k
    ∃ v, Trace V lib N M d D (M*N^exponent t) (cap M D N (exponent t))
      (full V B u t (Nat.pair z a)) v := by
  intro z₀
  have hN := (QueryPulseThreshold.base hi.1).1
  have hW : extent t z₀ a = a+M*N^(t+20) := extent_item ..
  rw [full_eq,hW]
  have hs (i : ℕ) : ∃ v, Trace V lib N M d D (a+M*N^(t+20)) (cap M D N (t+20))
      (shot V B u t z₀ a i) v := by
    obtain ⟨v,hv⟩ := one_trace (u:=u) hi ht hp hM hm hd hD hd' hg hb i
    exact ⟨v,attach_trace hv a (Prepare.payload z₀) i⟩
  have hw : a+M*N^(t+20) ≤ M*N^(t+21) := by
    have h₁ : a ≤ M*N^(t+20) := ha.trans ((Nat.le_mul_of_pos_left _ hM).trans
      (lift_bound (by omega) (by omega)))
    rw [show t+21=t+20+1 by omega,pow_succ N (t+20),← mul_assoc]
    exact (by omega : a+M*N^(t+20) ≤ M*N^(t+20)*2).trans (Nat.mul_le_mul_left _ (by omega : 2 ≤ N))
  have hf := fee_bound hN hM hw ha hw
  obtain ⟨v,hv⟩ := stream_trace (f:=shot V B u t z₀ a) (r:=a) (w:=a+M*N^(t+20))
    (fun i _ => ⟨(hs i).choose_spec.1.trans (Nat.le_succ _),hs i⟩)
  exact ⟨v,hv.mono hf (cap_bound hN (by unfold exponent; omega))⟩

end FourierSchur.CircuitPrinter.Planes

end
end

-- Main Swap Load Layout
section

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
    TurnLayout B H N M d w D a b hd := by
  intro i j r c g side e l s z en τ α x
  have ht := (h i j r c g side e l τ).lift hd α x
  have he : turnTarget H g.val e.val l.val side en τ hd α x =
      InteractionLayerShare.collect α (RegisterBus.finished hd
        (turnOutput H g.val e.val l.val side en τ hd) x) := by
    unfold turnTarget turnState
    apply congrArg (InteractionLayerShare.collect α)
    funext u
    simp only [InteractionLayerRoute.fullFrame,map_sum,map_smul,Slot.realize_rows]
    rfl
  rw [he]
  exact ht

theorem CutRows.lift (h : CutRows B H N M d w D a b) (hd : 1 ≤ d) :
    CutLayout B H N M d w D a b hd := by
  intro i j r c g l p s z en τ α x rs ha hm
  have ht := (h i j r c g l p τ rs ha).lift hd α x
  have he : cutPacked H l.val en τ hd hm rs α x =
      InteractionLayerShare.collect α (RegisterBus.finished hd (cutOutput H l.val en τ rs) x) := by
    unfold cutPacked cutReordered
    apply congrArg (InteractionLayerShare.collect α)
    funext u
    simp only [InteractionLayerEvolve.cutFrame,InteractionLayerEvolve.cutRow,
      LinearIsometryEquiv.trans_apply,map_sum,map_smul,Slot.realize_rows,Slot.retag_rows]
    rfl
  rw [he]
  exact ht

end FourierSchur.RegisterLoading.Guard

end
end

-- Ordering Circuit Flow
section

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
      if h : i.val < k.val then ((if b then y else x) ⟨i,h⟩).val.testBit t.val else false := by
  refine (join_left (n:=(2*M)*Nat.clog 2 d) (m:=headBits M)
    (code (Packed.mk (bank hd k x y))) (code k) (finProdFinEquiv (halves M (b,i),t))).trans ?_
  refine (SchurCode.pack_bit (fun i => code (bank hd k x y i)) _ t).trans ?_
  rw [bank,concat_index]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    rw [LabelRankBits.code_fin] <;> unfold padded <;> split <;> simp

theorem compact_head (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d)
    (i : Fin (headBits M)) :
    compact hd k x y (right ((2*M)*Nat.clog 2 d) _ i) = k.val.testBit i.val :=
  (join_right (n:=(2*M)*Nat.clog 2 d) (m:=headBits M)
    (code (Packed.mk (bank hd k x y))) (code k) i).trans (LabelRankBits.code_fin k i)

theorem same_bits (e : n = m) {x : Bits n} {y : Bits m}
    (h : y ∘ finCongr e = x) (b : Bits p)
    (hx : n+p ≤ N) (hy : m+p ≤ N) :
    ReachPad hx (ket (join x b)) = ReachPad hy (ket (join y b)) := by
  subst m
  have h' : y = x := h
  rw [h']

def gather (M d : ℕ) : Σ n, Circuit n :=
  ⟨Register.room (headBits M) (M*Nat.clog 2 d),Register.route (headBits M) (M*Nat.clog 2 d)⟩

theorem gather_left (M d : ℕ) : pairSize M d ≤ (gather M d).1 := by
  change Register.before (headBits M) (M*Nat.clog 2 d) ≤ Register.room (headBits M) (M*Nat.clog 2 d)
  unfold Register.room
  omega

theorem gather_right (M d : ℕ) : compactSize M d ≤ (gather M d).1 := by
  change compactSize M d ≤ Register.room (headBits M) (M*Nat.clog 2 d)
  unfold compactSize Register.room Register.after
  rw [← concat_width]
  omega

theorem gather_run (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d)
    (hi : pairSize M d ≤ (gather M d).1) (ho : compactSize M d ≤ (gather M d).1) :
    run (gather M d).2 (ReachPad hi (ket (pair hd k x y))) =
      ReachPad ho (ket (compact hd k x y)) := by
  have hn : Register.after (headBits M) (M*Nat.clog 2 d) ≤ (gather M d).1 := by
    unfold Register.after
    rw [concat_width]
    exact ho
  refine (Register.run_route (code k) (payload hd k x) (payload hd k y) hi hn).trans ?_
  exact same_bits (concat_width M (Nat.clog 2 d))
    (show code (Packed.mk (bank hd k x y)) ∘ finCongr (concat_width M (Nat.clog 2 d)) =
      join (payload hd k x) (payload hd k y) by
        rw [payload_packed,payload_packed]
        exact concat_code _ _) (code k) hn ho

theorem scatter_run (hd : 1 ≤ d) (k : Fin (M+1)) (x y : Word k.val d)
    (hi : pairSize M d ≤ (gather M d).1) (ho : compactSize M d ≤ (gather M d).1) :
    run (dagger (gather M d).2) (ReachPad ho (ket (compact hd k x y))) =
      ReachPad hi (ket (pair hd k x y)) :=
  reverse_exact (gather_run hd k x y hi ho)

def compactColumn (hd : 1 ≤ d) (t : ℝ) (q : Inputs M d w) : Space (compactSize M d) :=
  ∑ x, ∑ y, HeckeFactor.encode q.1.val d t (x,y) q.2.val • ket (compact hd q.1 x y)

theorem gather_columns (hd : 1 ≤ d) (t : ℝ) :
    PortAction (gather M d).2 (column (M:=M) (w:=w) hd t) (compactColumn hd t) 0 := by
  apply PortAction.of_exact (gather_left M d) (gather_right M d)
  intro i
  have h (x y : Word i.1.val d) := gather_run hd i.1 x y (gather_left M d) (gather_right M d)
  simp only [column,compactColumn,map_sum,map_smul,h]

theorem scatter_columns (hd : 1 ≤ d) (t : ℝ) :
    PortAction (dagger (gather M d).2) (compactColumn (M:=M) (w:=w) hd t) (column hd t) 0 :=
  (gather_columns hd t).symm

theorem gather_output (hd : 1 ≤ d) :
    PortAction (gather M d).2 (fun q : Inputs M d w => output hd (AppendPort.label q))
      (compactColumn hd 1) 0 := by
  simp only [output_label]
  exact gather_columns hd 1

def compactLoad (hd : 1 ≤ d) (a : InteractionLayerLength.Amps M d) : Space (compactSize M d) :=
  ∑ j : InteractionLayerLength.Block M d, a j.1 j.2 • ket (compact hd j.1 j.2.1 j.2.2)

theorem gather_load (M : ℕ) (hd : 1 ≤ d) :
    PortAction (gather M d).2 (load (M:=M) hd) (compactLoad hd) 0 := by
  apply PortAction.of_exact (gather_left M d) (gather_right M d)
  intro a
  have h (j : InteractionLayerLength.Block M d) :=
    gather_run hd j.1 j.2.1 j.2.2 (gather_left M d) (gather_right M d)
  simp only [load,compactLoad,map_sum,map_smul,h]

def gatherBill (M d : ℕ) := 51+4*headBits M+6*(M*Nat.clog 2 d)

theorem gather_fee (M d : ℕ) :
    (gather M d).1 ≤ gatherBill M d ∧
      1 ≤ (gather M d).2.length ∧ (gather M d).2.length ≤ gatherBill M d := by
  refine ⟨?_,Register.fee _ _⟩
  simp only [gather,gatherBill,Register.room,Register.before,Register.after]
  omega

theorem gather_trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {D : ℕ} {H : ℝ}
    (M d : ℕ) :
    Trace V lib N M d D (gatherBill M d) H (gather M d) [] :=
  Trace.gates _ (gather_fee M d).1 (gather_fee M d).2.2

theorem gather_printed {a b : ℕ → ℕ} (ha : Fast a) (hb : Fast b) :
    Printed (fun q => gather (a q) (b q)) := by
  have hh := RowHalvingPrint.headBits_fast ha
  have hp := nprod ha (RowHalvingPrint.small_clog.binary.comp hb)
  exact ⟨Register.room_fast hh hp,Register.printed hh hp,Register.reverse_printed hh hp⟩

end FourierSchur.InteractionLayerNext.Order

end
end

-- Register Loading Book
section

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
    Live n (bookCount M N b) (bookRows n z M N K b A Y) :=
  concat_safe (ticket_safe hz ha K)
    (ask_safe (hz.trans (Nat.le_add_right _ _)) (ticket_before n (2*M))
      (fun i hi => (hy i hi).weaken (Nat.le_add_right _ _)) N)

theorem book_before (hz : z+2 ≤ n) (hy : Available n (2*M) b Y) (N : ℕ) :
    Available (n+bookCount M N b) N (1+b) (bookCell n M N b) := by
  rw [bookCount,← Nat.add_assoc]
  obtain ⟨hf,he⟩ := ask_before (hz.trans (Nat.le_add_right _ _)) (ticket_before n (2*M))
    (b:=b) (Y:=Y) (fun i hi => (hy i hi).weaken (Nat.le_add_right _ _)) N
  intro i hi
  exact join_safe (fun _ _ => hf i hi) (he i hi)

theorem readWord {X : ℕ → ℕ} {x : RoutingRecord.Word b} (h : Encodes v b X x.val) :
    Reads v X (code x) := by
  intro i
  exact (h i.val (i.isLt.trans_eq (SortedJoin.width_word b))).trans
    (SortedJoin.code_word _ i).symm

theorem book_run (q : Input (2*M) w) (hk : K ∈ buckets M) (hn : N ≤ 4*M)
    (t : Letters (2*M) b) (hz : FixedPair v z)
    (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i))) (hy : Carries v Y t)
    (hr : Runs n (bookCount M N b) (bookRows n z M N K b A Y) v) (i : Fin N) :
    Reads v (bookCell n M N b i.val) (code (search q K N t i)) := by
  obtain ⟨ht,hs⟩ := concat_run hr
  obtain ⟨hf,he⟩ := ask_run q K t hn hz (ticket_scan q hk hz ha ht) hy hs i
  have hh : Reads v (fun _ => bookFlag n M N b i.val) (code (search q K N t i).1) :=
    fun _ => hf
  exact hh.paired (readWord he)

theorem serial_run (hz : FixedPair v z) (M : ℕ) : Carries v (fixedWord z) (serial M) := by
  intro i
  have h : Reads v (fixedWord z i.val) (code (Capacity.idx (2*M) i.val)) :=
    mark_index (by omega) (fixedWord_run hz _ _)
  exact encoded_addr h

def indexRows (n z M N K : ℕ) (A : DataBank) := bookRows n z M N K (bits (2*M)) A (fixedWord z)
def indexCount (M N : ℕ) := bookCount M N (bits (2*M))
def indexCell (n M N : ℕ) := bookCell n M N (bits (2*M))

theorem index_safe (hz : z+2 ≤ n) (ha : Available n (2*M) (markWidth (2*M)) A) (N K : ℕ) :
    Live n (indexCount M N) (indexRows n z M N K A) :=
  book_safe hz ha (fun i _ => (fixedWord_safe z i _).weaken hz) N K

theorem index_before (hz : z+2 ≤ n) (M N : ℕ) :
    Available (n+indexCount M N) N (width (Head M)) (indexCell n M N) := by
  rw [head_width]
  exact book_before hz (M:=M) (Y:=fixedWord z) (b:=bits (2*M))
    (fun i _ => (fixedWord_safe z i _).weaken hz) N

theorem index_run (q : Input (2*M) w) (hk : K ∈ buckets M) (hn : N ≤ 4*M)
    (hz : FixedPair v z) (ha : ∀ i : Fin (2*M), Reads v (A i.val) (code (marks q i)))
    (hr : Runs n (indexCount M N) (indexRows n z M N K A) v) (i : Fin N) :
    Reads v (indexCell n M N i.val) (code (heads q K N i)) :=
  book_run q hk hn (serial M) hz ha (serial_run hz M) hr i

end FourierSchur.RegisterLoading

end
end

-- Register Loading Slot
section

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
    masks (zeros K) (zeros K) = zeros ((K+K)*1) := by
  apply (GridTensorCore.read (Hot.rows (K+K) 1)).injective
  rw [masks,Equiv.apply_symm_apply]
  funext i l
  change join (zeros K) (zeros K) i = false
  obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin K ⊕ Fin K ≃ Fin (K+K)).surjective i
  cases a with
  | inl a => exact join_left _ _ a
  | inr a => exact join_right _ _ a

theorem letters_off (K : ℕ) (hj : 0 < j) :
    letters (fun _ : Fin (K+K) => (⟨0,hj⟩ : Fin j)) = zeros ((K+K)*Nat.clog 2 j) := by
  apply (GridTensorCore.read (Hot.rows (K+K) (Nat.clog 2 j))).injective
  rw [letters,Equiv.apply_symm_apply]
  funext i l
  change code (⟨0,hj⟩ : Fin j) l = false
  rw [LabelRankBits.code_fin]
  simp

def located (hj : 0 < j) (r : Patch K b) (i : Fin (K+K)) :=
  digit hj (InteractionLayerRoute.field r i).2

def maskInput (r : Patch K b) := masks (fun i => (r.2.1 i).1) (fun i => (r.2.2 i).1)

def cutInput (hj : 0 < j) (t : ClockPair p) (r : Patch K b) :=
  raw r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
    (code t.1) (code t.2) (maskInput r) (letters (located hj r))

theorem masks_enabled (r : Patch K b) :
    (fun i => enable r.1 && maskInput r i) =
      masks (fun i => enable r.1 && (r.2.1 i).1) (fun i => enable r.1 && (r.2.2 i).1) := by
  cases enable r.1
  · simp only [Bool.false_and]
    exact (masks_off K).symm
  · simp only [Bool.true_and,maskInput]

theorem letters_enabled (hj : 0 < j) (r : Patch K b) :
    (fun i => enable r.1 && letters (located hj r) i) = letters (readDigit hj r) := by
  by_cases he : enable r.1 = true
  · have hf : readDigit hj r = located hj r := by
      funext i
      rw [readDigit,if_pos he]
      rfl
    simp only [hf,he,Bool.true_and]
  · have hf : readDigit hj r = fun _ => (⟨0,hj⟩ : Fin j) := by
      funext i
      rw [readDigit,if_neg he]
    simp only [hf,Bool.eq_false_iff.mpr he,Bool.false_and]
    exact (letters_off K hj).symm

theorem cut_word (hj : 0 < j) (t : ClockPair p) (r : Patch K b) :
    out r.1.1 (switch.symm r.1.2).1 (switch.symm r.1.2).2
      (code t.1) (code t.2) (maskInput r) (letters (located hj r)) =
      code₀ (build hj t r) := by
  change join (join (if sign r.1 then code t.2 else code t.1)
    (join (code (sign r.1)) (fun i => enable r.1 && maskInput r i)))
    (fun i => enable r.1 && letters (located hj r) i) = _
  rw [masks_enabled,letters_enabled]
  rw [show (if sign r.1 then code t.2 else code t.1) = code (if sign r.1 then t.2 else t.1) by
    split <;> rfl]
  rfl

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
    Writes (p:=p) (K:=K) (j:=j) v (code₀ (build hj t r)) := by
  rw [← cut_word]
  exact RegisterLoading.xor (a:=r.1.1) (b:=(switch.symm r.1.2).1) (c:=(switch.symm r.1.2).2)
    (x:=code t.1) (y:=code t.2) (z:=maskInput r) (u:=letters (located hj r)) v hi ht

end FourierSchur.RegisterLoading

end
end

-- Register Loading Site TM
section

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

theorem head_fast (hm : Fast m) : Fast (fun q => head (m q)) :=
  clog_fast.comp (nplus hm (fast_const 1))

theorem fee_fast (hm : Fast m) (hd : Fast d) : Fast (fun q => fee (m q) (d q)) :=
  nplus (stepCount_fast (bits_fast hd)) (nplus (fast_const 2)
    (nplus (fast_const 1) (nprod (fast_const 3) (keyBits_fast hm hd))))

theorem field_fast (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hp : TableBits P) (hl : TableBits L) (hu : TableBits U) :
    TableBits (fun q => field (z q) (m q) (d q) (P q) (L q) (U q)) := by
  intro j hj
  exact joinAt_fast (nplus (fast_const 1) (head_fast hm))
    (joinAt_fast (A:=fun q _ => z q+1) (fast_const 1)
      (fun {_} _ => nplus hz (fast_const 1)) hp)
    (joinAt_fast (bits_fast hd) hl hu) hj

theorem cell_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hp : TableBits P) :
    TableBits (fun q => cell (n q) (m q) (d q) (P q)) := by
  have ht := nplus hn (stepCount_fast (bits_fast hd))
  intro j hj
  exact joinAt_fast (B:=fun q _ => P q (head (m q)+1))
    (keyBits_fast hm hd) (muxWord_fast (nplus ht (fast_const 2)))
    (fun {_} _ => hp (nplus (head_fast hm) (fast_const 1))) hj

theorem rows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d) (hi : Fast i)
    (hp : TableBits P) (hl : TableBits L) (hu : TableBits U) :
    TableRows (fun q => rows (n q) (z q) (m q) (d q) (i q) (P q) (L q) (U q)) := by
  have hw := bits_fast hd
  have hc := stepCount_fast hw
  have ht := nplus hn hc
  have he : TableBits (fun q _ => z q) := fun {_} _ => hz
  intro j hj
  exact concat_fast hc (wideRows_fast hn hz hw hl hu)
    (append_fast (fast_const 2) (conj_fast ht (hp (head_fast hm)) (stepOut_fast hn hw))
      (muxRows_fast (nplus ht (fast_const 2)) (nplus ht (fast_const 1))
        (field_fast hz hm hd hp hl hu)
        (rawWord_fast hz hm hd hi (fast_const false) he he))) hj

end FourierSchur.RegisterLoading.Site

end
end

-- Ordering Circuit Request
section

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

theorem adapter_printed : Printed adapter := gather_printed reqM_fast reqd_fast

theorem adapter_request (N M d w D a b : ℕ) :
    adapter (request N M d w D a b) = gather M d := by
  simp only [adapter,reqM_request,reqd_request]

theorem gather_bound (hm : 1 ≤ M) (hn : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) (hs : 4 ≤ s) :
    (gather M d).1 ≤ M*N^s ∧ (gather M d).2.length ≤ M*N^s := by
  have ht : RowHalvingPrint.headBits M ≤ M := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self)
  have hf : 16 ≤ N^2 := Nat.pow_le_pow_left hn 2
  have hg : 55+6*N^2 ≤ N^4 := by nlinarith only [hf,Nat.mul_le_mul_right (N^2) hf]
  have h : gatherBill M d ≤ M*N^s := by
    calc
      gatherBill M d ≤ 51*M+4*M+6*(M*N^2) := by
        unfold gatherBill
        have := Nat.mul_le_mul_left M hd
        omega
      _ = M*(55+6*N^2) := by ring
      _ ≤ M*N^s := Nat.mul_le_mul_left M (hg.trans (Nat.pow_le_pow_right (by omega) hs))
  exact ⟨(gather_fee M d).1.trans h,(gather_fee M d).2.2.trans h⟩

theorem adapter_columns (N M w D a b : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    PortAction (adapter (request N M d w D a b)).2
      (column (M:=M) (w:=w) hd t) (compactColumn hd t) 0 ∧
    PortAction (Slot.undoCall (adapter (request N M d w D a b))).2
      (compactColumn (M:=M) (w:=w) hd t) (column hd t) 0 := by
  rw [adapter_request]
  exact ⟨gather_columns hd t,scatter_columns hd t⟩

theorem adapter_trace {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {H : ℝ}
    (w D a b : ℕ) (hm : 1 ≤ M) (hn : 4 ≤ N) (hd : Nat.clog 2 d ≤ N^2) (hs : 4 ≤ s) :
    Trace V lib N M d D (M*N^s) H (adapter (request N M d w D a b)) [] ∧
      Trace V lib N M d D (M*N^s) H (Slot.undoCall (adapter (request N M d w D a b))) [] := by
  rw [adapter_request]
  obtain ⟨hw,hg⟩ := gather_bound hm hn hd hs
  have h : Trace V lib N M d D (M*N^s) H (gather M d) [] := Trace.gates _ hw hg
  exact ⟨h,h.dagger⟩

theorem gather_amplitudes (hd : 1 ≤ d) (z : Amps M d)
    (hi : pairSize M d ≤ (gather M d).1) (ho : compactSize M d ≤ (gather M d).1) :
    run (gather M d).2 (ReachPad hi (load hd z)) = ReachPad ho (compactLoad hd z) := by
  have h (j : Block M d) := gather_run hd j.1 j.2.1 j.2.2 hi ho
  simp only [load,compactLoad,map_sum,map_smul,h]

theorem compact_sum (hd : 1 ≤ d) (t : ℝ) (x : Inputs M d w → ℂ) :
    ∑ q, x q • compactColumn hd t q = compactLoad hd (encoded t (extend x)) := by
  rw [compactLoad,Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact InteractionLayerLength.collection x k (HeckeFactor.encode k.val d t)
    (fun p => NandCompiler.ket (compact hd k p.1 p.2))

theorem compact_norm (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (x : Inputs M d w → ℂ) :
    ‖∑ q, x q • compactColumn (by omega) t q‖^2 = ∑ q, ‖x q‖^2 := by
  obtain ⟨_,_,h⟩ := gather_columns (M:=M) (w:=w) (by omega : 1 ≤ d) t
  exact (congrArg (fun r : ℝ => r^2) (h (Inputs M d w) id x).1.symm).trans
    (column_norm hd ht x)

theorem adapter_basis (N D a b : ℕ) (hd : 1 ≤ d) (t : ℝ) (x : UnitInput M d w)
    (hi : pairSize M d ≤ (adapter (request N M d w D a b)).1)
    (ho : compactSize M d ≤ (adapter (request N M d w D a b)).1) :
    run (adapter (request N M d w D a b)).2
        (ReachPad hi (transport (order M d).symm (InteractionLayerLength.basis hd t x))) =
      ReachPad ho (compactLoad hd (encoded t (extend x.val))) := by
  rw [InteractionLayerLength.basis,InteractionLayerLength.column_sum,load_eq]
  have run_exact (v : Σ n, Circuit n) (hv : v = gather M d)
      (h₁ : pairSize M d ≤ v.1) (h₂ : compactSize M d ≤ v.1) (z : Amps M d) :
      run v.2 (ReachPad h₁ (load hd z)) = ReachPad h₂ (compactLoad hd z) := by
    subst v
    exact gather_amplitudes hd z h₁ h₂
  exact run_exact _ (adapter_request N M d w D a b) hi ho _

theorem scatter_result [Nonempty (Fin d)] (hd : 1 ≤ d) (l : List PhaseLogCalls.Query)
    (x : UnitInput M d w) (hi : pairSize M d ≤ (gather M d).1)
    (ho : compactSize M d ≤ (gather M d).1) :
    run (Slot.undoCall (gather M d)).2
      (ReachPad ho (compactLoad hd (InteractionLayerLength.applied l (extend x.val)))) =
    ReachPad hi (transport (order M d).symm (InteractionLayerLength.result hd l x)) := by
  rw [InteractionLayerLength.result,load_eq]
  exact SmallUniform.reverse_exact (gather_amplitudes hd _ hi ho)

end FourierSchur.InteractionLayerNext.Order

end
end

-- Interaction Layer General Packed
section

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
    step (Slot.undoCall v) y x ε := by
  obtain ⟨h,hs⟩ := hv
  refine ⟨h,?_⟩
  change ‖run (dagger v.2) (ReachPad h y) - ReachPad h x‖ ≤ ε
  rw [run_dagger,← (run v.2).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hs

theorem reflected {x y : Space n} (hv : step v x y ε) :
    step (Slot.reflectCall v) (bar x) (bar y) ε := by
  obtain ⟨h,hs⟩ := hv
  refine ⟨h,?_⟩
  change ‖run (v.2.map QuerySegmentsConjugate.gate) (ReachPad h (bar x)) -
    ReachPad h (bar y)‖ ≤ ε
  rw [pad_bar,pad_bar,run_bar,← bar_sub,bar_norm]
  exact hs

def amplitudes (a : X → ℂ) (x : FullFamily M d X) (i : X) : Amps M d :=
  fun k u => if hk : 0 < k.val then x ⟨k,hk⟩ i ((β k.val d).symm u) else a i

def packed (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X) :=
  Order.compactLoad hd (amplitudes a x i)

theorem packed_bar (hd : 1 ≤ d) (a : X → ℂ) (x : FullFamily M d X) (i : X) :
    bar (packed hd a x i) = packed hd (fun j => conj (a j)) (fun k j => bar (x k j)) i := by
  simp only [packed,Order.compactLoad,bar_sum,bar_smul,bar_ket]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold amplitudes
  split <;> rfl

theorem step_reflected (hd : 1 ≤ d) (b : Bool) (a : X → ℂ) (x y : FullFamily M d X) (i : X)
    (h : step v (packed hd (reflect b a) (fun k j => mirror b (x k j)) i)
      (packed hd (reflect b a) (fun k j => mirror b (y k j)) i) ε) :
    step (if b then Slot.reflectCall v else v) (packed hd a x i) (packed hd a y i) ε := by
  cases b
  · exact h
  · have hs := reflected h
    simp only [reflect,mirror,if_true,packed_bar,bar_twice,starRingEnd_apply,star_star] at hs
    exact hs

variable [Nonempty (Fin d)]

def advance (z : ℝ) (x : FullFamily M d X) : FullFamily M d X :=
  fun k i => op k.val.val d (TwoGroupsCoherent.family k.val.val d z) (x k i)

theorem oriented (hd : 1 ≤ d) (q : Query) (a : X → ℂ) (x : FullFamily M d X) (i : X)
    (hs : step v (packed hd (reflect q.conjugate a) (before q x) i)
      (packed hd (reflect q.conjugate a) (advance q.parameter (before q x)) i) ε) :
    step (Slot.selectCall v q.conjugate q.inverse) (packed hd a x i)
      (packed hd a (action q x) i) ε := by
  have e : before q x = fun k j => mirror q.conjugate
      (if q.inverse then action q x k j else x k j) := rfl
  have f : advance q.parameter (before q x) =
      fun k j => mirror q.conjugate (if q.inverse then x k j else action q x k j) := by
    funext k j
    exact gate_start q _ (family_unitary _ _ _) _
  rw [f,e] at hs
  unfold Slot.selectCall
  cases hb : q.inverse
  · simp only [hb,Bool.false_eq_true,if_false] at hs
    exact step_reflected hd q.conjugate a x (action q x) i hs
  · simp only [hb,if_true] at hs
    exact undo (step_reflected hd q.conjugate a (action q x) x i hs)

theorem packed_output (hd : 1 ≤ d) (l : List Query) (x : UnitInput M d w) :
    packed hd weight (output l InteractionLayerLedger.data) x =
      Order.compactLoad hd (applied l (extend x.val)) := by
  unfold packed
  congr 1
  funext k u
  by_cases hk : 0 < k.val
  · rw [amplitudes,dif_pos hk,output,InteractionLayerLedger.data,QuerySegmentsTargets.op_data,
      Equiv.apply_symm_apply,PhaseLogCoherent.Wref,PhaseLogHecke.at_zero,
      applied,if_neg (ne_of_gt hk)]
    rfl
  have kz : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos hk)
  subst k
  rw [amplitudes,dif_neg hk,applied,if_pos (show (0 : Fin (M+1)).val = 0 from rfl)]
  unfold weight InteractionLayerShare.vacuumAmp
  let : Subsingleton (AlphabetMask.Pair (0 : Fin (M+1)).val d) := by
    change Subsingleton (AlphabetMask.Pair 0 d)
    infer_instance
  exact Finset.sum_eq_single_of_mem u (Finset.mem_univ _)
    (fun z _ hz => (hz (Subsingleton.elim _ _)).elim)

end FourierSchur.InteractionLayerGeneral

end
end

-- Circuit Printer Bridge
section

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
    Order.bank hd k u.1 u.2 = widened hd k u ∘ ordering M := by
  rw [InteractionLayerShare.order_bits]
  funext i
  obtain ⟨⟨b,j⟩,rfl⟩ := (Order.halves M).surjective i
  rw [Order.bank,Order.concat_index,Function.comp_apply,InteractionLayerShare.combined]
  cases b
  · change _ = Fin.append _ _ (Fin.castAdd M j)
    rw [Fin.append_left]
    rfl
  · change _ = Fin.append _ _ (Fin.natAdd M j)
    rw [Fin.append_right]
    rfl

theorem same_row (hd : 1 ≤ d) (k : Clock M) (u : Pair k.val d) :
    BitCircuit.code (LabelConversion.Packed.mk (Order.bank hd k u.1 u.2)) =
      (read (rows (2*M) (Nat.clog 2 d))).symm
        (fun i => BitCircuit.code ((widened hd k u ∘ ordering M) i)) := by
  rw [same_word]
  apply (read (rows (2*M) (Nat.clog 2 d))).injective
  rw [Equiv.apply_symm_apply]
  funext i j
  exact SchurCode.pack_bit (fun i => BitCircuit.code ((widened hd k u ∘ ordering M) i)) i j

def armInput (b w M D : ℕ) (en : Panel.Field) :=
  Panel.armRule (b+w) w M D (fun i => b+i) (seq_at _ _) en

theorem armInput_maps {b : ℕ} (x : Bits b) (y : Bits w)
    (hk : ∀ i : Fin w, y i = k.testBit i.val)
    (hi : k ≤ M) (hw : M < 2^w) :
    (armInput b w M D en).Maps (join x y) (Panel.value M D en k) := by
  intro v hx hr
  have hy := (at_join.mp hx).2
  rw [Nat.zero_add] at hy
  exact Panel.arms_run (seq_at b w) hi hw
    (fun j hj => (hy ⟨j,hj⟩).trans (hk ⟨j,hj⟩)) hr

def into (M d D h : ℕ) (en : Panel.Field) (T : RegisterBus.Clock.Plan)
    (hw : 0 < Nat.clog 2 (M+1)) :=
  pack (armInput (2*M*Nat.clog 2 d) _ M D en) T M h hw

theorem fits (M d D h : ℕ) (en : Panel.Field) (T : RegisterBus.Clock.Plan)
    (hw : 0 < Nat.clog 2 (M+1)) :
    Order.compactSize M d ≤ (into M d D h en T hw).1 ∧
    registers M + RegisterBus.input h (2*M) d ≤ (into M d D h en T hw).1 := by
  let t := Panel.cost M (Nat.clog 2 (M+1)) 1
  let b := 2*M*Nat.clog 2 d
  let w := Nat.clog 2 (M+1)
  change b+w ≤ bank b w (2*M) h M t ∧ (w+1)+((h+2*M)+b) ≤ bank b w (2*M) h M t
  unfold bank source target
  constructor <;> omega

theorem into_word (hd : 1 ≤ d) (l : Clock M) (u : Pair l.val d)
    (D h : ℕ) (en : Panel.Field) (T : RegisterBus.Clock.Plan) (hw : 0 < Nat.clog 2 (M+1))
    (hin : Order.compactSize M d ≤ (into M d D h en T hw).1)
    (hout : registers M + RegisterBus.input h (2*M) d ≤ (into M d D h en T hw).1) :
    run (into M d D h en T hw).2 (ReachPad hin (ket (Order.compact hd l u.1 u.2))) =
      ReachPad hout (ket (join (off l) (RegisterBus.bits (RegisterBus.Clock.row T l.val h)
        (Panel.value M D en l.val) (widened hd l u ∘ ordering M)))) := by
  have hm : M < 2^(Nat.clog 2 (M+1)) := Nat.le_pow_clog (by decide) (M+1)
  have hi := Nat.le_of_lt_succ l.isLt
  have hc := armInput_maps (D:=D) (en:=en) (BitCircuit.code (LabelConversion.Packed.mk
    (Order.bank hd l u.1 u.2))) (BitCircuit.code l) (LabelRankBits.code_fin l) hi hm
  rw [SmallCycleControl.off,RectOne.pair_code,RegisterBus.bits,← same_row]
  exact pack_run T h hw hi hm (LabelRankBits.code_fin l) hc hin hout

end FourierSchur.CircuitPrinter.Prepare

end
end

-- Register Loading Book TM
section

/-! Random access to individual NANDs and output wire numbers of the
eligible-rank lookup. Both source count and slot count are binary inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.RegisterLoading
open SmallUniform InteractionLayerWindow A2TM EffectiveLibraryBits
variable {n z K M N b : ℕ → ℕ} {A Y : ℕ → DataBank}

theorem pin_fast (hz : Fast z) : BinaryBank (fun q => pin (z q)) :=
  fun {_} hi {_} hj => joinAt_fast (A:=fun q _ => z q + 1) (fast_const 1) (fun {_} _ => nplus hz (fast_const 1))
    (fixedWord_fast hz hi) hj

theorem requestCount_fast (hm : Fast M) (hn : Fast N) (hb : Fast b) :
    Fast (fun q => requestCount (M q) (N q) (b q)) :=
  lookupCount_fast (nprod (fast_const 2) hm) hn (nplus (fast_const 1)
    (scanBits_fast (nprod (fast_const 2) hm))) hb

theorem ask_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N) (hb : Fast b)
    (ha : BinaryBank A) (hy : BinaryBank Y) :
    TableRows (fun q => ask (n q) (z q) (M q) (N q) (b q) (A q) (Y q)) :=
  fun {_} hi => lookupRows_fast hu (nprod (fast_const 2) hm) hn
    (nplus (fast_const 1) (scanBits_fast (nprod (fast_const 2) hm))) hb ha hy (pin_fast hz) hi

theorem bookCount_fast (hm : Fast M) (hn : Fast N) (hb : Fast b) :
    Fast (fun q => bookCount (M q) (N q) (b q)) :=
  nplus (ticketCost_fast (nprod (fast_const 2) hm)) (requestCount_fast hm hn hb)

theorem bookRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (hb : Fast b) (ha : BinaryBank A) (hy : BinaryBank Y) :
    TableRows (fun q => bookRows (n q) (z q) (M q) (N q) (K q) (b q) (A q) (Y q)) := by
  have hm' := nprod (fast_const 2) hm
  have ht := ticketCost_fast hm'
  exact fun {_} hi => concat_fast ht (ticketRows_fast hu hz hm' hk ha)
    (ask_fast (nplus hu ht) hz hm hn hb (ticketBank_fast hu hm') hy) hi

theorem bookCell_fast (hu : Fast n) (hm : Fast M) (hn : Fast N) (hb : Fast b) :
    BinaryBank (fun q => bookCell (n q) (M q) (N q) (b q)) := by
  intro i hi j hj
  have hm' := nprod (fast_const 2) hm
  have ht := nplus hu (ticketCost_fast hm')
  have hw := nplus (fast_const 1) (scanBits_fast hm')
  exact joinAt_fast (A:=fun q _ => bookFlag (n q) (M q) (N q) (b q) (i q)) (fast_const 1)
    (fun {_} _ => lookupFlag_fast ht hm' hn hw hb hi)
    (lookupBank_fast ht hm' hn hw hb hi) hj

theorem indexCount_fast (hm : Fast M) (hn : Fast N) :
    Fast (fun q => indexCount (M q) (N q)) :=
  bookCount_fast hm hn (scanBits_fast (nprod (fast_const 2) hm))

theorem indexRows_fast (hu : Fast n) (hz : Fast z) (hm : Fast M) (hn : Fast N) (hk : Fast K)
    (ha : BinaryBank A) : TableRows (fun q => indexRows (n q) (z q) (M q) (N q) (K q) (A q)) :=
  fun {_} hj => bookRows_fast (Y:=fun q => fixedWord (z q)) hu hz hm hn hk
    (scanBits_fast (nprod (fast_const 2) hm)) ha
    (fun {_} hi => fixedWord_fast hz hi) hj

theorem indexCell_fast (hu : Fast n) (hm : Fast M) (hn : Fast N) :
    BinaryBank (fun q => indexCell (n q) (M q) (N q)) :=
  fun {_} hi {_} hj => bookCell_fast hu hm hn (scanBits_fast (nprod (fast_const 2) hm)) hi hj

end FourierSchur.RegisterLoading

end
end

-- Register Loading Dock
section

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

theorem clock_addr (t : W p) : digits (2*p+4) (addr t) = code t :=
  (digits (BitCircuit.width (W p))).apply_symm_apply (code t)

theorem letter_addr (x : Fin d) : digits (Nat.clog 2 d) (addr x) = code x :=
  (digits (BitCircuit.width (Fin d))).apply_symm_apply (code x)

section
variable {z : Input (2*M) w} (hd : 1 ≤ d) (hz : ∀ i, len z i ≤ M)
  (hk : K ∈ buckets M) (q : Fin N) (hq : q.val < 4*M/K)

include hz hk hq in
theorem turn_input (t : W p) (e : Fin (2*M) ≃ S) (x : S → Fin d) :
    let a := packet hd z t e x K q.val
    turnInput (buffer z t (x ∘ e) K N) q =
      raw true true false (code a.1.1) (code a.1.1) (masks a.1.2.2.1 a.1.2.2.2)
        (letters a.2) := by
  intro a
  rw [turnInput,sheet_exact hd z t e x hz hk q hq]
  simp only [a,InteractionLayerDynamic.fields,clock_addr,letter_addr,letters]

include hz hk hq in
theorem turn_slot (t : ℝ) (e : Fin (2*M) ≃ S) (x : S → Fin d) (v : Bits (wires p K d))
    (hi : ∀ i, v (src p K d i) = turnInput (buffer z (quant p t) (x ∘ e) K N) q i)
    (ht : ZeroOn (scratch p K d) v) :
    Writes (p:=p) (K:=K) (j:=d) v (payload
      (fullBits p (fun _ => t) z e ⟨0,hd⟩ (fun _ => false) x) ⟨K,d,q.val⟩) := by
  let a := packet hd z (quant p t) e x K q.val
  have he : a.1.2.1 = false := packet_sign _ _ _ _ _ _ _
  have ho : code₀ a =
      out true true false (code a.1.1) (code a.1.1) (masks a.1.2.2.1 a.1.2.2.2)
        (letters a.2) := by
    simp only [code₀,out,he, Bool.true_and,masks,letters]
    rfl
  rw [payload_at _ _ a (packet_code hd z e x p hz t K q.val),ho]
  simp_rw [turn_input hd hz hk q hq (quant p t) e x] at hi
  exact RegisterLoading.xor (a:=true) (b:=true) (c:=false)
    (x:=code a.1.1) (y:=code a.1.1) (z:=masks a.1.2.2.1 a.1.2.2.2) (u:=letters a.2) v hi ht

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
    Writes (p:=p) (K:=K) (j:=j) v (payload (cutBits p s e o rs m z x) ⟨K,j,q.val⟩) := by
  rw [payload_at _ _ _ (selected_eq hl hs hx hz hr hk q hq hj hd p s).symm]
  exact load_build hj (times p s) (scanned K N j (signAt o rs ∘ e) z (x ∘ e) q) v hi ht

open A2TM SmallUniform EffectiveLibraryBits InteractionLayerNext

def loader (p K j : ℕ) := device (2*p+4) ((K+K)*1) ((K+K)*Nat.clog 2 j)

theorem printed_loader {p K j : ℕ → ℕ} (hp : Fast p) (hk : Fast K) (hj : Fast j) :
    Printed (fun q => loader (p q) (K q) (j q)) :=
  printed (nplus (nprod (fast_const 2) hp) (fast_const 4))
    (nprod (nplus hk hk) (fast_const 1))
    (nprod (nplus hk hk) (InteractionLayerWindow.clog_fast.comp hj))

theorem trace_loader {V : ℕ → Σ n, Circuit n} {lib : QueryPhysical.Library} {N M d D : ℕ}
    {H : ℝ} (p K j : ℕ) :
    Trace V lib N M d D (96*(2*p+4+(K+K)*1+(K+K)*Nat.clog 2 j+1)) H (loader p K j) [] :=
  trace _ _ _

end FourierSchur.RegisterLoading

end
end
