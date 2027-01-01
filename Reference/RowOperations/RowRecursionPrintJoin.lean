import Reference.CircuitPrimitives.PermutationNetworkPair
import Reference.Interactions.NextTracePlan
import Reference.ExteriorPowers.WireOperations
import Reference.Interactions.SharePulse
import Reference.RowOperations.RowRecursionSplitLength
import Reference.Interactions.LinkPlan
import Reference.Uniformity.RankTM
import Reference.Uniformity.Program
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Interactions.NextBandFinish
import Reference.Recursion.RecursionNodeBatch
import Reference.AlphabetCircuits.GridRequestTM

-- Row Recursion Print Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stable sorting with explicit tags from the original sparse word.
The second sort inverts the stable permutation by its recorded positions. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open SmallUniform AppendRoute
variable {M n a b : ℕ} {X Y : DataBank} {v : ℕ → Bool}

abbrev digitWidth (M : ℕ) := bits (2*M)
def bank (v : ℕ → Bool) (X : DataBank) (x : Reg M) :=
  ∀ i : Fin M, Encodes v (digitWidth M) (X i.val) (x i).val

def cells (x y : Reg M) : RoutingRecord.Data (digitWidth M) (digitWidth M) M :=
  fun i => (⟨(x i).val,(x i).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩,
    ⟨(y i).val,(y i).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩)

def restore (σ : Equiv.Perm (Fin M)) (y : Reg M) :
    RoutingRecord.Data (bits M) (digitWidth M) M :=
  fun i => (⟨(σ i).val,(σ i).isLt.trans_le ((Nat.le_succ _).trans
    (Nat.le_pow_clog (by decide) _))⟩,
    ⟨(y i).val,(y i).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩)

theorem permute {x y : Reg M} (hx : bank v X x) (hy : bank v Y y)
    (h : Runs n (stableCost M (digitWidth M) (digitWidth M))
      (stableRows n M (digitWidth M) (digitWidth M) X Y) v) :
    let Z := stableBank n M (digitWidth M) (digitWidth M) X Y
    bank v Z (y ∘ Tuple.sort x) ∧
      ∀ i : Fin M, Encodes v (bits M) (placeBank (digitWidth M) Z i.val) ((Tuple.sort x) i).val := by sorry

theorem recover_order {y : Reg M} (σ : Equiv.Perm (Fin M))
    (hx : ∀ i : Fin M, Encodes v (bits M) (X i.val) (σ i).val) (hy : bank v Y y)
    (h : Runs n (stableCost M (bits M) (digitWidth M))
      (stableRows n M (bits M) (digitWidth M) X Y) v) :
    bank v (stableBank n M (bits M) (digitWidth M) X Y) (y ∘ σ.symm) := by sorry

theorem bank_extend (h : Available n M b Y) (hn : n ≤ a) : Available a M b Y := by sorry

theorem values_before (h : ReadyRows n a b M X Y) :
    Available (n+stableCost M a b) M b (stableBank n M a b X Y) := by sorry

theorem positions_before (h : ReadyRows n a b M X Y) :
    Available (n+stableCost M a b) M (bits M) (placeBank b (stableBank n M a b X Y)) := by sorry

end FourierSchur.RowRecursionPrint.Split

/-! A bank of independent strict comparisons and conditional digit moves.
The original digit positions stay readable throughout the chronological scan. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open Model SmallUniform AppendRoute EffectiveLibraryBits A2TM
variable {M n w : ℕ} {A B X Y : DataBank} {v : ℕ → Bool}
variable {a b x y : Reg M}

def chooseDigit (n w : ℕ) (a b x y : ℕ → ℕ) :=
  concatAt (1+7*w) (compareRows n a b) (moveRows (n+(1+7*w)) (n+7*w) x y)
def mux (n w : ℕ) (A B X Y : DataBank) :=
  tile (countPair w) fun i => chooseDigit (n+countPair w*i) w (A i) (B i) (X i) (Y i)
def picked (n w : ℕ) : DataBank :=
  fun i => pairResult (n+countPair w*i) w
def muxCost (M : ℕ) := countPair (digitWidth M)*M
def fixed (n d : ℕ) : DataBank := fun _ => fixedWord n d

theorem fixed_safe (n d M : ℕ) :
    Available (n+2) M (digitWidth M) (fixed n d) := by sorry

theorem fixed_bank (hz : FixedPair v n) (d : Digit M) :
    bank v (fixed n d.val) (fun _ => d) := by sorry

theorem mux_safe (ha : Available n M w A) (hb : Available n M w B)
    (hx : Available n M w X) (hy : Available n M w Y) :
    Live n (countPair w*M) (mux n w A B X Y) := by sorry

theorem picked_before (n M : ℕ) :
    Available (n+muxCost M) M (digitWidth M) (picked n (digitWidth M)) := by sorry

theorem fits (x : Digit M) : x.val < 2^digitWidth M := by sorry

theorem mux_run (ha : bank v A a) (hb : bank v B b)
    (hx : bank v X x) (hy : bank v Y y)
    (hr : Runs n (muxCost M) (mux n (digitWidth M) A B X Y) v) :
    bank v (picked n (digitWidth M)) (fun i => if a i < b i then x i else y i) := by sorry

section
variable {m l e : ℕ → ℕ} {U V W Z : ℕ → DataBank}
theorem digitWidth_fast (hm : Fast m) : Fast (fun q => digitWidth (m q)) := by sorry

theorem muxCost_fast (hm : Fast m) : Fast (fun q => muxCost (m q)) := by sorry

theorem fixed_fast (hl : Fast l) (he : Fast e) : BinaryBank (fun q => fixed (l q) (e q)) := by sorry

theorem picked_fast (hl : Fast l) (he : Fast e) :
    BinaryBank (fun q => picked (l q) (e q)) := by sorry

theorem mux_fast (hl : Fast l) (he : Fast e) (hu : BinaryBank U) (hv : BinaryBank V)
    (hw : BinaryBank W) (hz : BinaryBank Z) :
    TableRows (fun q => mux (l q) (e q) (U q) (V q) (W q) (Z q)) := by sorry

end

end FourierSchur.RowRecursionPrint.Split

/-! Stable split of a padded path. Small digits are compacted in their
original order. The complementary mask remains in its original positions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open Model SmallUniform AppendRoute
open BitCircuit (code)
open LabelConversion (Packed)
open NandCompiler (ket join)
variable {M n : ℕ} {v : ℕ → Bool} {X : DataBank}

def span (M : ℕ) := M*digitWidth M
def word (x : Reg M) : Bits (span M) := code (⟨x⟩ : Packed M (Digit M))
def wires (M : ℕ) := wordAt 0 (digitWidth M)
def wordCost (M : ℕ) := stableCost M (digitWidth M) (digitWidth M)
def posCost (M : ℕ) := stableCost M (bits M) (digitWidth M)
def fee (M : ℕ) := 2+(muxCost M+(muxCost M+(wordCost M+posCost M)))
def latch (M : ℕ) := span M+2
def headBase (M : ℕ) := latch M+muxCost M
def sortBase (M : ℕ) := headBase M+muxCost M
def low (M : ℕ) := picked (latch M) (digitWidth M)
def high (M : ℕ) := picked (headBase M) (digitWidth M)
def compacted (M : ℕ) :=
  stableBank (sortBase M) M (digitWidth M) (digitWidth M) (low M) (high M)
def ops (M d : ℕ) :=
  concatAt 2 firstPair (concatAt (muxCost M)
    (mux (latch M) (digitWidth M) (fixed (span M) d) (wires M)
      (wires M) (fixed (span M) 0))
    (concatAt (muxCost M)
      (mux (headBase M) (digitWidth M) (fixed (span M) d) (wires M)
        (fixed (span M) 0) (wires M))
      (concatAt (wordCost M)
        (stableRows (sortBase M) M (digitWidth M) (digitWidth M) (low M) (high M))
        (fun _ => fixedStep false))))

theorem pad (n t : ℕ) : Live n t (fun _ => fixedStep false) := by sorry

theorem wires_safe (M : ℕ) : Available (span M) M (digitWidth M) (wires M) := by sorry

theorem ready (M : ℕ) :
    ReadyRows (sortBase M) (digitWidth M) (digitWidth M) M (low M) (high M) := by sorry

theorem ops_safe (M d : ℕ) : Live (span M) (fee M) (ops M d) := by sorry

theorem taps_safe (M : ℕ) :
    Accepts (span M+fee M) (span M+span M)
      (joinAt (span M) (interleave (digitWidth M) (low M))
        (interleave (digitWidth M) (compacted M))) := by sorry

def forward (M d : ℕ) : WireRule (span M) (span M+span M) (fee M) where
  rows := ops M d
  taps := joinAt (span M) (interleave (digitWidth M) (low M))
    (interleave (digitWidth M) (compacted M))
  live := ops_safe M d
  before := taps_safe M

theorem read_word (x : Reg M) (h : AtBits v n (word x)) :
    bank v (wordAt n (digitWidth M)) x := by sorry

theorem write_word {x : Reg M} (hx : bank v X x) :
    Reads v (interleave (digitWidth M) X) (word x) := by sorry

theorem forward_run (u : Digit M) (x : Reg M) :
    (forward M u.val).Maps (word x) (join (word (bottom u x)) (word (recover u x))) := by sorry

end FourierSchur.RowRecursionPrint.Split

/-! Reverse the compaction on valid sparse masks. Sorting first on the
mask and then on its position tags gives exactly the inverse stable order. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open Model SmallUniform AppendRoute
open NandCompiler (ket join)
open RowRecursionSplit (marks compact whole aligned)
variable {M k r d m : ℕ}

def length (M : ℕ) := span M+span M
def tail (M : ℕ) := wordAt (span M) (digitWidth M)
def beginAt (M : ℕ) := length M+2
def nextAt (M : ℕ) := beginAt M+wordCost M
def pickAt (M : ℕ) := nextAt M+posCost M
def positions (M : ℕ) := placeBank (digitWidth M)
  (stableBank (beginAt M) M (digitWidth M) (digitWidth M) (wires M) (wires M))
def restored (M : ℕ) :=
  stableBank (nextAt M) M (bits M) (digitWidth M) (positions M) (tail M)
def combined (M : ℕ) := picked (pickAt M) (digitWidth M)
def rejoin (M : ℕ) :=
  concatAt 2 firstPair
    (concatAt (wordCost M)
      (stableRows (beginAt M) M (digitWidth M) (digitWidth M) (wires M) (wires M))
      (concatAt (posCost M)
        (stableRows (nextAt M) M (bits M) (digitWidth M) (positions M) (tail M))
        (concatAt (muxCost M)
          (mux (pickAt M) (digitWidth M) (fixed (length M) 0) (wires M)
            (wires M) (restored M)) (fun _ => fixedStep false))))

theorem reverse_fee (M : ℕ) :
    fee M = 2+(wordCost M+(posCost M+(muxCost M+muxCost M))) := by sorry

theorem initial_ready (M : ℕ) :
    ReadyRows (beginAt M) (digitWidth M) (digitWidth M) M (wires M) (wires M) := by sorry

theorem second_ready (M : ℕ) :
    ReadyRows (nextAt M) (bits M) (digitWidth M) M (positions M) (tail M) := by sorry

theorem rejoin_safe (M : ℕ) : Live (length M) (fee M) (rejoin M) := by sorry

def backward (M : ℕ) : WireRule (length M) (span M) (fee M) where
  rows := rejoin M
  taps := interleave (digitWidth M) (combined M)
  live := rejoin_safe M
  before := (interleave_safe (picked_before (pickAt M) M)).weaken
    (by unfold pickAt nextAt beginAt fee; omega)

theorem backward_run (x y : Reg M) :
    (backward M).Maps (join (word x) (word y)) (word (put y x)) := by sorry

def room (M : ℕ) := span M+length M+fee M+1

theorem pos (hm : 1 ≤ M) : 0 < span M := by sorry

theorem pos₂ (hm : 1 ≤ M) : 0 < length M := by sorry

theorem left (M : ℕ) : span M ≤ room M := by sorry

theorem right (M : ℕ) : length M ≤ room M := by sorry

def gates (hm : 1 ≤ M) (d : ℕ) : Circuit (room M) :=
  wireBridge (forward M d) (backward M) (pos hm) (pos₂ hm) (Nat.lt_succ_self _)

theorem silent (hm : 1 ≤ M) (d : ℕ) : quiet (gates hm d) := by sorry

theorem cost (hm : 1 ≤ M) (d : ℕ) :
    1 ≤ (gates hm d).length ∧ (gates hm d).length ≤ 24*fee M+span M+2*length M := by sorry

theorem aligned_run (hm : 1 ≤ M) {u : Digit M} {x y z : Reg M} (h : Aligned u y x z) :
    run (gates hm u.val) (ReachPad (left M) (ket (word z))) =
      ReachPad (right M) (ket (join (word x) (word y))) := by sorry

theorem split_word (hm : 1 ≤ M) (hk : k ≤ M) (hd : r+d ≤ 2*M)
    (a : AlphabetMask.Mask k r m) (x : Tableaux.Word m d) :
    let i := ReachPad (left M) (ket (word (whole M a x)))
    let o := ReachPad (right M) (ket (join (word (marks M d a)) (word (compact M x))))
    run (gates hm d) i = o ∧ run (dagger (gates hm d)) o = i := by sorry

end FourierSchur.RowRecursionPrint.Split

end
end
end
end
end

-- Row Recursion Print Mux
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two physical length fields can be resized independently of the
letter wires. The original ordering of every payload bit is preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (ket join)
variable {p s w e n a : ℕ}

def span (p s w : ℕ) := p+(w+s+(w+s))
def header (w u : ℕ) (x : Bits s) := join (fun i : Fin w => u.testBit i.val) x
def pair (w : ℕ) (t : Bits p) (u j : ℕ) (x y : Bits s) : Bits (span p s w) :=
  join t (join (header w u x) (header w j y))

def field (n a w e : ℕ) :=
  joinAt e (zeroHigh n w (fun j => a+j)) (fun j => a+w+j)

theorem field_safe (h : a+w+s ≤ n) (e : ℕ) : Accepts (n+2) (e+s) (field n a w e) := by sorry

theorem field_run {v : ℕ → Bool} {x : Bits s} {u : ℕ}
    (hu : u < 2^w) (hz : FixedPair v n) (hx : AtBits v a (header w u x)) (e : ℕ) :
    Reads v (field n a w e) (header e u x) := by sorry

def directed (p s w e : ℕ) : WireRule (span p s w) (span p s e) 2 where
  rows := firstPair
  taps := joinAt p id (joinAt (e+s)
    (field (span p s w) p w e) (field (span p s w) (p+(w+s)) w e))
  live := firstPair_safe _
  before := join_safe ((seq_safe p).weaken (by unfold span; omega))
    (join_safe (field_safe (by unfold span; omega) _) (field_safe (by unfold span; omega) _))

theorem map_pair (e : ℕ) (t : Bits p) (x y : Bits s) {u j : ℕ}
    (hu : u < 2^w) (hj : j < 2^w) :
    (directed p s w e).Maps (pair w t u j x y) (pair e t u j x y) := by sorry

def bank (p s w e : ℕ) := span p s w + span p s e + 2 + 1
def circuit (hp : 0<p) (s w e : ℕ) : Circuit (bank p s w e) :=
  wireBridge (directed p s w e) (directed p s e w)
    (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _)) (Nat.lt_succ_self _)

theorem silent (hp : 0<p) (s w e : ℕ) : quiet (circuit hp s w e) := by sorry

theorem cost (hp : 0<p) (s w e : ℕ) :
    (circuit hp s w e).length ≤ 48+span p s w+2*span p s e := by sorry

theorem left (p s w e : ℕ) : span p s w ≤ bank p s w e := by sorry

theorem right (p s w e : ℕ) : span p s e ≤ bank p s w e := by sorry

theorem action (hp : 0<p) (t : Bits p) (x y : Bits s) {u j : ℕ}
    (hu : u < 2^w) (hj : j < 2^w) (hu' : u < 2^e) (hj' : j < 2^e) :
    run (circuit hp s w e) (ReachPad (left p s w e) (ket (pair w t u j x y))) =
      ReachPad (right p s w e) (ket (pair e t u j x y)) := by sorry

section
variable {l d b f g : ℕ → ℕ}
theorem span_fast (hl : Fast l) (hd : Fast d) (hb : Fast b) :
    Fast (fun q => span (l q) (d q) (b q)) := by sorry

theorem bank_fast (hl : Fast l) (hd : Fast d) (hb : Fast b) (hf : Fast f) :
    Fast (fun q => bank (l q) (d q) (b q) (f q)) := by sorry

theorem field_fast (hl : Fast l) (hg : Fast g) (hb : Fast b) (hf : Fast f) :
    TableBits (fun q => field (l q) (g q) (b q) (f q)) := by sorry

theorem directed_print (hl : Fast l) (hd : Fast d) (hb : Fast b) (hf : Fast f) :
    WireRule.Printed (fun q => directed (l q) (d q) (b q) (f q)) := by sorry

theorem print (hl : Fast l) (hd : Fast d) (hb : Fast b) (hf : Fast f) (hp : ∀ q, 0<l q) :
    Uniform parameters (fun q => bank (l q) (d q) (b q) (f q))
      (fun q => circuit (hp q) (d q) (b q) (f q)) := by sorry

end

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Row Recursion Print Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Parallel execution in two adjacent work banks with exact binary printing. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model Model.Generation Control ShuffleLift EffectiveLibraryBits A2TM
open SmallUniform SmallEraseTM
open SchurControl (carry)
open NandCompiler (ket join)
open TMPlaceCore (fast_unsigned)
variable {n m N : ℕ}

def padBits (_h : n ≤ N) (x : Bits n) : Bits N :=
  fun i => if hi : i.val < n then x ⟨i.val,hi⟩ else false

theorem pad_eq (h : n ≤ N) (x : Bits n) : ket (padBits h x) = ReachPad h (ket x) := by sorry

def together (c : Circuit n) (d : Circuit m) : Circuit (n+m) :=
  place (flat n m) c ++ carry n d

theorem together_length (c : Circuit n) (d : Circuit m) :
    (together c d).length = c.length+d.length := by sorry

theorem together_quiet {c : Circuit n} {d : Circuit m} (hc : quiet c) (hd : quiet d) :
    quiet (together c d) := by sorry

theorem together_run {c : Circuit n} {d : Circuit m} {x x' : Bits n} {y y' : Bits m}
    (hc : run c (ket x) = ket x') (hd : run d (ket y) = ket y') :
    run (together c d) (ket (join x y)) = ket (join x' y') := by sorry

theorem together_print {u v : ℕ → ℕ} {C : ∀ q, Circuit (u q)} {D : ∀ q, Circuit (v q)}
    (hu : Fast u) (hv : Fast v) (hc : Uniform parameters u C) (hd : Uniform parameters v D) :
    Uniform parameters (fun q => u q+v q) (fun q => together (C q) (D q)) := by sorry

end FourierSchur.RowRecursionPrint

end
end

-- Row Recursion Print Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cost of the two-width scan for rebuilding the input clock. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace FourierSchur.RowRecursionPrint
open SmallUniform

theorem scan_cost_le {M : ℕ} (hm : 1 ≤ M) :
    2+(block (bits (2*M))+sumFee (bits M))*M ≤ 20*(M*(bits M+1)) := by sorry

end FourierSchur.RowRecursionPrint

end

-- Row Recursion Print Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bound a padded stable sort on one or two clock fields. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Stage
open SmallUniform

def allowance (M : ℕ) := M*(bits M+1)^3

theorem stable_bound {M a b : ℕ} (hm : 1 ≤ M)
    (ha : a ≤ bits M+1) (hb : b ≤ bits M+1) :
    stableCost M a b ≤ 100*allowance M := by sorry

end FourierSchur.RowRecursionPrint.Stage

end
end

-- Small Uniform Chronology Quiet Diagram
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Routing the diagram build, query loop and reversible path update -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

variable {c w L : ℕ}

theorem quiet_query (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) : quiet (chunkQuery h Q) := by sorry

theorem quiet_field (h : FieldArea N a b c k) (f : Option Bool) : quiet (fieldGate h f) := by sorry

theorem quiet_packetCell (h : PacketArea N a b c k) (j : Fin 4) : quiet (packetCell h j) := by sorry

theorem quiet_packetGate (h : PacketArea N a b c k) : quiet (packetGate h) := by sorry

theorem quiet_profile (h : ProfileArea N a b c k) : quiet (profileGate h) := by sorry

theorem quiet_group (h : GroupArea N a b c k) : quiet (groupGate h) := by sorry

theorem quiet_length (h : LengthArea N a b c k) : quiet (lengthGate h) := by sorry

theorem quiet_height (h : HeightArea N a b c k) : quiet (heightGate h) := by sorry

theorem quiet_diagram (h : DiagramArea N a b c k) : quiet (diagramGate h) := by sorry

theorem quiet_actualMap (hk : 0<k) (h : SmallGrowth.mapRoom k≤N) : quiet (actualMap hk h) := by sorry

theorem quiet_spinning (h : p+2≤u) {C : Circuit (n+1+u)} (hc : quiet C) :
    quiet (spinning h C) := by sorry

theorem quiet_cellSpin (k p : ℕ) : quiet (cellSpin k p) := by sorry

theorem quiet_actualCell (k p : ℕ) : quiet (actualCell k p) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Clock TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation of the actual clock reconstruction and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Scan
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_sub)
variable {m n a k : ℕ → ℕ}

theorem width_fast (hm : Fast m) : Fast (fun q => width (m q)) := by sorry

theorem fee_fast (hm : Fast m) : Fast (fun q => fee (m q)) := by sorry

theorem size_fast (hm : Fast m) : Fast (fun q => size (m q)) := by sorry

theorem base_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) :
    Fast (fun q => base (n q) (m q) (k q)) := by sorry

theorem prior_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) (hk : Fast k) :
    TableBits (fun q => prior (n q) (m q) (a q) (k q)) := by sorry

theorem bit_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) :
    TableBits (fun q => bit (n q) (m q) (k q)) := by sorry

theorem piece_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) (hk : Fast k) :
    TableRows (fun q => piece (n q) (m q) (a q) (k q)) := by sorry

theorem program_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    TableRows (fun q => program (n q) (m q) (a q)) := by sorry

theorem offset_fast (hm : Fast m) : Fast (fun q => offset (m q)) := by sorry

theorem span_fast (hm : Fast m) (hn : Fast n) : Fast (fun q => span (m q) (n q)) := by sorry

theorem full_fast (hm : Fast m) (hn : Fast n) : Fast (fun q => full (m q) (n q)) := by sorry

theorem space_fast (hm : Fast m) (hn : Fast n) : Fast (fun q => space (m q) (n q)) := by sorry

theorem forward_print (hm : Fast m) (hn : Fast n) :
    WireRule.Printed (fun q => forward (m q) (n q)) := by sorry

theorem backward_print (hm : Fast m) (n : ℕ → ℕ) :
    WireRule.Printed (fun q => backward (m q) (n q)) := by sorry

theorem gates_print (hm : Fast m) (hn : Fast n) (h : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => space (m q) (n q)) (fun q => gates (h q) (n q)) := by sorry

def capacity (q : ℕ) := q.unpair.1+1
def total (q : ℕ) := space (capacity q) q.unpair.2
def machine (q : ℕ) : Circuit (total q) := gates (Nat.succ_pos q.unpair.1) q.unpair.2
theorem print_all : Uniform parameters total machine := by sorry

theorem print_uncompute : Uniform parameters total (fun q => dagger (machine q)) := by sorry

end FourierSchur.RowRecursionPrint.Scan

end
end

-- Row Recursion Print Split TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary generation of the complete stable compaction bridge, its inverse,
and its zero-controlled version with the stopped branch untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (ket join)
open RowRecursionSplit (marks compact whole)
variable {m d : ℕ → ℕ}

theorem span_fast (hm : Fast m) : Fast (fun q => span (m q)) := by sorry

theorem length_fast (hm : Fast m) : Fast (fun q => length (m q)) := by sorry

theorem wordCost_fast (hm : Fast m) : Fast (fun q => wordCost (m q)) := by sorry

theorem posCost_fast (hm : Fast m) : Fast (fun q => posCost (m q)) := by sorry

theorem fee_fast (hm : Fast m) : Fast (fun q => fee (m q)) := by sorry

theorem room_fast (hm : Fast m) : Fast (fun q => room (m q)) := by sorry

theorem wires_fast (hm : Fast m) : BinaryBank (fun q => wires (m q)) := by sorry

theorem tail_fast (hm : Fast m) : BinaryBank (fun q => tail (m q)) := by sorry

theorem forward_print (hm : Fast m) (hd : Fast d) :
    WireRule.Printed (fun q => forward (m q) (d q)) := by sorry

theorem backward_print (hm : Fast m) :
    WireRule.Printed (fun q => backward (m q)) := by sorry

theorem gates_print (hm : Fast m) (hd : Fast d) (h : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => room (m q)) (fun q => gates (h q) (d q)) := by sorry

def capacity (q : ℕ) := q.unpair.1+1
def total (q : ℕ) := room (capacity q)
def machine (q : ℕ) : Circuit (total q) := gates (Nat.succ_pos q.unpair.1) q.unpair.2
theorem print_all : Uniform parameters total machine := by sorry

theorem print_inverse : Uniform parameters total (fun q => dagger (machine q)) := by sorry

theorem print_controlled :
    Uniform parameters (fun q => total q+3) (fun q => parkCircuit (machine q)) := by sorry

theorem print_controlled_inverse :
    Uniform parameters (fun q => total q+3) (fun q => dagger (parkCircuit (machine q))) := by sorry

theorem controlled_run {M k r d m : ℕ} (hm : 1 ≤ M) (hk : k ≤ M) (hd : r+d ≤ 2*M)
    (a : AlphabetMask.Mask k r m) (x : Tableaux.Word m d) (z : Space (room M)) :
    let u := skipSlot _ false (ReachPad (left M) (ket (word (whole M a x)))) + skipSlot _ true z
    let t := skipSlot _ false (ReachPad (right M)
      (ket (join (word (marks M d a)) (word (compact M x))))) + skipSlot _ true z
    let c := parkCircuit (gates hm d)
    run c u = t ∧ run (dagger c) t = u ∧
      c.length ≤ 29*(24*fee M+span M+2*length M) := by sorry

end FourierSchur.RowRecursionPrint.Split

end
end

-- Row Recursion Print Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A concrete quiet operation immediately after the length test.
On the active branch the two clock fields are narrowed to the boundary
capacity. All original letter and mask wires remain unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursion Control ShuffleLift
open BitCircuit (code)
open NandCompiler (ket join)
variable {M r d v : ℕ}

abbrev letter (M d : ℕ) := CosetCode.n M d

theorem header_eq (hd : 1 ≤ d) (x : SchurFront.VarWord M d) :
    RectOne.variableWord hd x.1 x.2 =
      header (bits M) x.1.val (blockOf hd x).2.val := by sorry

def changed (hd : 1 ≤ d) (N : ℕ) (i : Upper M r d) :
    Bits (span (tag M) (letter M d) (bits N)) :=
  pair (bits N) (code (clocks i)) (lengthField i).val (lengthField i).val
    (blockOf hd (contents i).1).2.val (blockOf hd (contents i).2).2.val

theorem original (hd : 1 ≤ d) (i : Upper M r d) :
    rawBits hd i = changed hd M i := by sorry

theorem tag_pos (hm : 1 ≤ M) : 0 < tag M := by sorry

abbrev extra (M d v : ℕ) := bank (tag M) (letter M d) (bits M) (bits (d*v))
abbrev total (M d v : ℕ) := max (room M d) (extra M d v)

def child (hm : 1 ≤ M) (d v : ℕ) : Circuit (total M d v) :=
  widen (le_max_right _ _) (circuit (tag_pos hm) (letter M d) (bits M) (bits (d*v)))

theorem child_quiet (hm : 1 ≤ M) (d v : ℕ) : quiet (child hm d v) := by sorry

def physical (hm : 1 ≤ M) (d v : ℕ) :=
  guardedTest (d*v) (M:=M) (d:=d) (le_max_left (room M d) (extra M d v)) (child hm d v)

theorem physical_fee (hm : 1 ≤ M) (d v : ℕ) :
    (physical hm d v).length ≤ price M (letter M d) +
      (2+29*(48+region M d+2*span (tag M) (letter M d) (bits (d*v)))) := by sorry

theorem old (M d v : ℕ) : region M d ≤ total M d v := by sorry

theorem new (M d v : ℕ) : span (tag M) (letter M d) (bits (d*v)) ≤ total M d v := by sorry

theorem widen_action {p s w e N : ℕ} (hp : 0<p) (hb : bank p s w e ≤ N)
    (t : Bits p) (x y : Bits s) {u : ℕ} (hu : u < 2^w) (hv : u < 2^e) :
    run (widen hb (circuit hp s w e))
        (ReachPad ((left p s w e).trans hb) (ket (pair w t u u x y))) =
      ReachPad ((right p s w e).trans hb) (ket (pair e t u u x y)) := by sorry

theorem active (hm : 1 ≤ M) (hd : 1 ≤ d) (i : Upper M r d) (h : (lengthField i).val ≤ d*v) :
    run (child hm d v) (ReachPad (old M d v) (ket (rawBits hd i))) =
      ReachPad (new M d v) (ket (changed hd (d*v) i)) := by sorry

theorem physical_run (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (i : Upper M r d) :
    let s := overflow (d*v) (lengthField i) (lengthField i)
    let a := ReachPad (old M d v) (ket (rawBits hd i))
    let b := ReachPad (new M d v) (ket (changed hd (d*v) i))
    let x := ReachPad ((old M d v).trans (Nat.le_add_right _ 3)) (ket (rawBits hd i))
    let y := slot (flat (total M d v+2) 1) (fun _ => s)
       (ReachPad (Nat.le_add_right _ 2) (if s then a else b))
    run (physical hm d v) x = y ∧ run (dagger (physical hm d v)) y = x := by sorry

section
variable {l b z : ℕ → ℕ}
theorem letter_fast (hl : Fast l) (hb : Fast b) :
    Fast (fun q => letter (l q) (b q)) := by sorry

theorem total_fast (hl : Fast l) (hb : Fast b) (hz : Fast z) :
    Fast (fun q => total (l q) (b q) (z q)) := by sorry

theorem physical_print (hl : Fast l) (hb : Fast b) (hz : Fast z) (h : ∀ q, 1 ≤ l q) :
    Uniform parameters (fun q => total (l q) (b q) (z q)+3)
      (fun q => physical (h q) (b q) (z q)) := by sorry

end

def lines (q : ℕ) := total (q.unpair.1+1) q.unpair.2.unpair.1 q.unpair.2.unpair.2+3
def runTable (q : ℕ) : Circuit (lines q) :=
  physical (Nat.succ_pos q.unpair.1) q.unpair.2.unpair.1 q.unpair.2.unpair.2
theorem print_all : Uniform parameters lines runTable := by sorry

theorem print_inverse : Uniform parameters lines (fun q => dagger (runTable q)) := by sorry

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Small Uniform Chronology Quiet QFT
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Every gate of the generated symmetric Fourier transform admits the exact control compiler -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

variable {w L : ℕ}

theorem quiet_use {U : Circuit (n+m+(b+w))} {C : Circuit (b+m+t)}
    (ht : t≤w) (hu : quiet U) (hc : quiet C) : quiet (useTable n m b ht U C) := by sorry

theorem quiet_treePart (h : 0 < LabelConversion.digits N) (L j : ℕ) :
    quiet (treePart h L j) := by sorry

theorem quiet_actualAddress (hk : 0<k) (hn : SmallGrowth.room k L≤N) :
    quiet (actualAddress hk hn) := by sorry

theorem quiet_cycleTag (k p d : ℕ) : quiet (cycleTag k p d) := by sorry

theorem quiet_cycle (hk : 0<k) (p : ℕ) : quiet (cycleList k p (allCores hk p (actualCell k p))) := by sorry

theorem quiet_sweep (hk : 0<k) (hy : wires k ≤ N) (hc : cycleWidth k p ≤ N)
    {B : Circuit N} (hb : quiet B) :
    quiet (sweep hy hc B (allCores hk p (actualCell k p))) := by sorry

theorem quiet_stage (hk : 0<k) (L p : ℕ) :
    quiet (actualStage k L p (directParts hk (growth_fits k L p) p)) := by sorry

theorem quiet_qftCell (q j : ℕ) : quiet (cell (built directComponents) q j) := by sorry

theorem quiet_generated (q : ℕ) : quiet (generatedQFT q) := by sorry

theorem quiet_packetQFT (hk : 2≤k) (h : k≤n) (q : ℕ) : quiet (packetQFT hk h q) := by sorry

def controlledPacket (hk : 2≤k) (h : k≤n) (q : ℕ) := parkCircuit (packetQFT hk h q)

theorem controlledPacket_run (hk : 2≤k) (h : k≤n) (q : ℕ) (s : Bool)
    (x : Space (frameWidth n q)) :
    run (controlledPacket hk h q) (skipSlot _ s x) = skipSlot _ s
      (if s then x else run (packetQFT hk h q) x) := by sorry

theorem controlledPacket_print {l e f : ℕ → ℕ} (hl : Fast l) (he : Fast e) (hf : Fast f)
    (hk : ∀ q, 2≤e q) (h : ∀ q, e q≤l q) :
    Uniform parameters (fun q => frameWidth (l q) (f q)+3)
      (fun q => controlledPacket (hk q) (h q) (f q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Clock restoration and the two stable path splits in one printed circuit.
The three work banks are independent. All ancillas return to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Stage
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (join ket zeros)
open AppendInsert (Source restrict)
open AlphabetMask (Mask Word)
open RowRecursionSplit (marks whole compact)
open BitCircuit (code)
open scoped Classical
variable {M k m r d h w : ℕ}

def room (M : ℕ) := Scan.space M 0+(Split.room M+Split.room M)
def gates (hm : 1 ≤ M) (d : ℕ) : Circuit (room M) :=
  together (Scan.gates hm 0) (together (Split.gates hm d) (Split.gates hm d))

theorem silent (hm : 1 ≤ M) (d : ℕ) : quiet (gates hm d) := by sorry

def cost (M : ℕ) := 24*Scan.size M+Scan.span M 0+2*Scan.full M 0+
  2*(24*Split.fee M+Split.span M+2*Split.length M)

theorem length_le (hm : 1 ≤ M) (d : ℕ) : (gates hm d).length ≤ cost M := by sorry

def joined (M : ℕ) (a : Mask k r m) (x : Word m d) :=
  padBits (Split.left M) (Split.word (whole M a x))
def apart (M : ℕ) (a : Mask k r m) (x : Word m d) :=
  padBits (Split.right M) (join (Split.word (marks M d a)) (Split.word (compact M x)))

theorem channel (hm : 1 ≤ M) (hk : k ≤ M) (hd : r+d ≤ 2*M) (a : Mask k r m) (x : Word m d) :
    run (Split.gates hm d) (ket (joined M a x)) = ket (apart M a x) := by sorry

structure Path (M r d h w : ℕ) where
  src : Source M r d h w
  len : ℕ
  a : Mask (restrict r d h src).1.val r len
  b : Mask (restrict r d h src).1.val r len
  x : Word len d
  y : Word len d

def initial (z : Path M r d h w) : Bits (room M) :=
  join (padBits (Scan.left M 0) (Scan.lower z.src (zeros 0)))
    (join (joined M z.a z.x) (joined M z.b z.y))

def final (z : Path M r d h w) : Bits (room M) :=
  join (padBits (Scan.right M 0) (join (code z.src.1) (Scan.lower z.src (zeros 0))))
    (join (apart M z.a z.x) (apart M z.b z.y))

theorem action (hm : 1 ≤ M) (hd : r+d ≤ 2*M) (z : Path M r d h w) :
    run (gates hm d) (ket (initial z)) = ket (final z) := by sorry

theorem control (hm : 1 ≤ M) (hd : r+d ≤ 2*M)
    {I : Type} [Fintype I] (z : I → Path M r d h w) (b : I → ℂ) (v : Space (room M)) :
    let c := parkCircuit (gates hm d)
    let x := skipSlot _ false (∑ i, b i • ket (initial (z i))) + skipSlot _ true v
    let y := skipSlot _ false (∑ i, b i • ket (final (z i))) + skipSlot _ true v
    run c x = y ∧ run (dagger c) y = x ∧ c.length ≤ 29*cost M := by sorry

theorem gates_print {l e : ℕ → ℕ} (hl : Fast l) (he : Fast e) (hm : ∀ q, 1 ≤ l q) :
    Uniform parameters (fun q => room (l q)) (fun q => gates (hm q) (e q)) := by sorry

def total (q : ℕ) := room (q.unpair.1+1)
def machine (q : ℕ) : Circuit (total q) := gates (Nat.succ_pos q.unpair.1) q.unpair.2
theorem print_all : Uniform parameters total machine := by sorry

theorem print_inverse : Uniform parameters total (fun q => dagger (machine q)) := by sorry

theorem print_controlled :
    Uniform parameters (fun q => total q+3) (fun q => parkCircuit (machine q)) := by sorry

theorem print_controlled_inverse :
    Uniform parameters (fun q => total q+3) (fun q => dagger (parkCircuit (machine q))) := by sorry

end FourierSchur.RowRecursionPrint.Stage

end
end

-- Row Recursion Print Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical test followed by a concrete controlled header conversion with
the exact cutoff of Algorithm 5.2. This bound compares the entire output,
including stopped columns, with the projected state on resized wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionPrint.Heads
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursion Control ShuffleLift
open NandCompiler (ket join)
open RowRecursionBoundary (packed)
open AppendInsert (Source parameter upperEncoder preGood)
open RowCut (Words)
open CutWidth (cutoff)
open CutLaw (act)
variable {M r d h w v Δ : ℕ} {L C A : ℝ}

def output (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (changed hd (M:=M) (r:=r) (d*v))
    (act (upperEncoder M r d t) (preGood M w r d h v t ψ))

theorem active_output (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    run (child hm d v) (ReachPad (old M d v) (packed hd t v ψ)) =
      ReachPad (new M d v) (output hd t v ψ) := by sorry

theorem padded_output (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    ReachPad (Nat.le_add_right (total M d v) 3)
      (run (child hm d v) (ReachPad (old M d v) (packed hd t v ψ))) =
    ReachPad ((new M d v).trans (Nat.le_add_right _ 3)) (output hd t v ψ) := by sorry

theorem exact_error (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) (B : ℝ) (he : ‖tested hd t v ψ - ideal hd t v ψ‖ ≤ B) :
    let x := ReachPad ((old M d v).trans (Nat.le_add_right _ 3)) (input hd t ψ)
    let y := ReachPad ((new M d v).trans (Nat.le_add_right _ 3)) (output hd t v ψ)
    let c := physical hm d v
    ‖run c x - y‖ ≤ B ∧ ‖run (dagger c) y - x‖ ≤ B := by sorry

theorem physical_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let hm : 1 ≤ M := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((old M (2*Δ) v).trans (Nat.le_add_right _ 3)) (input hd t ψ)
    let y := ReachPad ((new M (2*Δ) v).trans (Nat.le_add_right _ 3)) (output hd t v ψ)
    let c := physical hm (2*Δ) v
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by sorry

theorem physical_bound (hm : 1 ≤ M) (hd : d ≤ 2*M) (hn : d*v ≤ M) :
    let K := 8000*(M*(bits M+1))
    total M d v + 3 ≤ K ∧ (physical hm d v).length ≤ K ∧
      (dagger (physical hm d v)).length ≤ K := by sorry

def entry (M r d w : ℕ) : Σ n, Circuit n :=
  ⟨total (M+1) d (cutoff (M+1) (r+d) w)+3,
    physical (Nat.succ_pos M) d (cutoff (M+1) (r+d) w)⟩

def selected (q : ℕ) : Σ n, Circuit n :=
  entry q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem select_correct (hm : 1 ≤ M) (r d w : ℕ) :
    selected (request (M-1) r d w) =
      ⟨total M d (cutoff M (r+d) w)+3,physical hm d (cutoff M (r+d) w)⟩ := by sorry

theorem print_selected :
    Uniform parameters (fun q => (selected q).1) (fun q => (selected q).2) := by sorry

theorem print_selected_inverse :
    Uniform parameters (fun q => (selected q).1) (fun q => dagger (selected q).2) := by sorry

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Small Uniform Chronology Skip Tag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A clean mismatch flag read directly from the capacity record -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

def skipFee (w : ℕ) := 2+missSize w*1
def skipRows (w k : ℕ) := concatAt 2 firstPair
  (missRows (w+2) w w (fun _ => id) (fixedWord w k))
def skipOutput (w : ℕ) := missFlag (w+2) w
def skipWidth (V w : ℕ) := V+3+skipFee w+1

theorem skipRows_safe (w k : ℕ) : Live w (skipFee w) (skipRows w k) := by sorry

theorem skipOutput_before (w : ℕ) : Accepts (w+skipFee w) 1 (skipOutput w) := by sorry

theorem skipRows_run {j : ℕ} (hj : j<2^w) (hk : k<2^w) (hx : Encodes v w id j)
    (hr : Runs w (skipFee w) (skipRows w k) v) : v (skipOutput w 0) = !decide (j=k) := by sorry

theorem skipWin (h : w≤V) : Windows (skipWidth V w) 0 w V 1 (V+3) (skipFee w) := by sorry

def skipTag (h : w≤V) (k : ℕ) :=
  windowEmit (skipWin h) (skipRows_safe w k) (skipOutput_before w)

theorem skipTag_fee (h : w≤V) (k : ℕ) :
    1 ≤ (skipTag h k).length ∧ (skipTag h k).length ≤ 12*skipFee w+1 := by sorry

theorem skipFee_fast (hl : Fast l) : Fast (fun q => skipFee (l q)) := by sorry

theorem skipWidth_fast (hl : Fast l) (he : Fast e) :
    Fast (fun q => skipWidth (l q) (e q)) := by sorry

theorem skipRows_fast (hl : Fast l) (he : Fast e) :
    TableRows (fun q => skipRows (l q) (e q)) := by sorry

theorem skipTag_print (hl : Fast l) (he : Fast e) (hf : Fast f) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => skipWidth (l q) (e q)) (fun q => skipTag (h q) (f q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Cell
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A reversible word recoder for Algorithm 5.2. A comparison selects one
of two modular translations. The active clock suppresses every tail digit. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model SmallUniform EffectiveLibraryBits A2TM
open RowRecursionPrint.Split (chooseDigit)
variable {n w z x y k i a b p q : ℕ} {X K A B P Q : ℕ → ℕ} {v : ℕ → Bool}

theorem choose_safe (ha : Accepts n w A) (hb : Accepts n w B)
    (hp : Accepts n w P) (hq : Accepts n w Q) :
    Live n (countPair w) (chooseDigit n w A B P Q) := by sorry

theorem choose_run (ha : Encodes v w A a) (hb : Encodes v w B b)
    (hp : Encodes v w P p) (hq : Encodes v w Q q) (la : a < 2^w) (lb : b < 2^w)
    (hr : Runs n (countPair w) (chooseDigit n w A B P Q) v) :
    Encodes v w (pairResult n w) (if a < b then p else q) := by sorry

def fee (w : ℕ) := countPair w + (sumFee w + countPair w)
def addAt (n w : ℕ) := n + countPair w
def keepAt (n w : ℕ) := addAt n w + sumFee w
def cell (n z w i p q : ℕ) (K A B X : ℕ → ℕ) :=
  concatAt (countPair w) (chooseDigit n w A B (fixedWord z p) (fixedWord z q))
    (concatAt (sumFee w) (sumRows (addAt n w) X (pairResult n w))
      (chooseDigit (keepAt n w) w (fixedWord z i) K (sumWord (addAt n w)) (fixedWord z 0)))
def digit (n w : ℕ) := pairResult (keepAt n w) w

theorem cell_safe (hz : z+2 ≤ n) (hk : Accepts n w K) (ha : Accepts n w A)
    (hb : Accepts n w B) (hx : Accepts n w X) (i p q : ℕ) :
    Live n (fee w) (cell n z w i p q K A B X) := by sorry

theorem digit_before (n w : ℕ) : Accepts (n+fee w) w (digit n w) := by sorry

theorem stores_of_nat (hx : Encodes v w X x) : Stores v X (BitVec.ofNat w x) := by sorry

theorem cell_run (hz : FixedPair v z) (hk : Encodes v w K k)
    (ha : Encodes v w A a) (hb : Encodes v w B b) (hx : Encodes v w X x)
    (la : a < 2^w) (lb : b < 2^w) (li : i < 2^w) (lk : k < 2^w) (ly : y < 2^w)
    (he : i < k → BitVec.ofNat w x + BitVec.ofNat w (if a < b then p else q) = BitVec.ofNat w y)
    (ht : k ≤ i → y = 0) (hr : Runs n (fee w) (cell n z w i p q K A B X) v) :
    Encodes v w (digit n w) y := by sorry

def shift (w a b : ℕ) := a + 2^w - b
theorem shifted {a b : ℕ} (hl : b ≤ 2^w) (h : x+a = y+b) :
    BitVec.ofNat w x + BitVec.ofNat w (shift w a b) = BitVec.ofNat w y := by sorry

end FourierSchur.RowExtensionPrinter

end
end

-- Row Extension Printer Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count the live compact letters on the same physical wires. The extra
clock and the unused scan row start at zero and remain clean. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model SmallUniform RowRecursionPrint
open RowRecursionSplit (small residualLength)
open BitCircuit (code)
open NandCompiler (ket join zeros)
open AppendRoute (Reg Digit)
open scoped Classical
variable {M d r n m : ℕ}

theorem recount (z : RowRecursionSplit.Input M r d) (hd : d ≤ 2*M) :
    Scan.tallied (small z) M = (residualLength z).val := by sorry

theorem empty_word (M : ℕ) : Split.word (fun _ : Fin M => (0 : Digit M)) =
    zeros (Split.span M) := by sorry

theorem empty_clock (M : ℕ) : code (0 : Fin (M+1)) = zeros (bits M) := by sorry

theorem join_zero (n m : ℕ) : join (zeros n) (zeros m) = zeros (n+m) := by sorry

theorem recounted (hm : 1 ≤ M) (hd : d ≤ 2*M) (z : RowRecursionSplit.Input M r d) :
    run (Scan.gates hm 0) (basisPad (Scan.space M 0) (Split.word (small z))) =
      basisPad (Scan.space M 0) (join (code (residualLength z)) (Split.word (small z))) := by sorry

end FourierSchur.RowExtensionPrinter

end
end

-- Row Extension Printer Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Static routing between the three parallel work banks and the compact
two-clock port. Copying the upper clock is reversed by the same layout.
All padding is explicitly restored from the zero line. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Layout
open Model SmallUniform RowRecursionPrint
open NandCompiler (ket join)
variable {i a b u m w n P Q : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}

theorem read_pad {x : Bits n} (h : n ≤ P) (e : AtBits v i (padBits h x)) :
    AtBits v i x := by sorry

theorem out_pad {x : Bits n} (h : n ≤ P) (hz : FixedPair v a) (e : Reads v X x) :
    Reads v (zeroHigh a n X) (padBits h x) := by sorry

def compact (u w m n : ℕ) := (u+w+(m+m))+(n+n)
def work (P Q : ℕ) := P+(Q+Q)
def select (a : ℕ) := fun i => a+i
def put (u w m n P Q : ℕ) :=
  joinAt (u+w+(m+m)) (joinAt (u+w) id
    (joinAt m (select (P+w)) (select (P+Q+w))))
    (joinAt n (select (P+(w+m))) (select (P+Q+(w+m))))
def putRule (ha : u+w ≤ P) (hb : w+m+n ≤ Q) :
    WireRule (work P Q) (compact u w m n) 2 where
  rows := firstPair
  taps := put u w m n P Q
  live := firstPair_safe _
  before := by
    unfold put select work
    exact join_safe (join_safe ((seq_safe _).weaken (by omega))
      (join_safe ((seq_at _ _).weaken (by omega)) ((seq_at _ _).weaken (by omega))))
      (join_safe ((seq_at _ _).weaken (by omega)) ((seq_at _ _).weaken (by omega)))

def extract (u w m n j : ℕ) :=
  joinAt (w+m) (joinAt w (select u) (select (u+w+m*j)))
    (select (u+w+(m+m)+n*j))
def take (u w m n P Q : ℕ) :=
  let z := compact u w m n
  joinAt P (zeroHigh z (u+w) id)
    (joinAt Q (zeroHigh z (w+m+n) (extract u w m n 0))
      (zeroHigh z (w+m+n) (extract u w m n 1)))

theorem extract_safe (u w m n : ℕ) (hj : i ≤ 1) :
    Accepts (compact u w m n+2) (w+m+n) (extract u w m n i) := by sorry

def takeRule (u w m n P Q : ℕ) : WireRule (compact u w m n) (work P Q) 2 where
  rows := firstPair
  taps := take u w m n P Q
  live := firstPair_safe _
  before := join_safe (zeroHigh_safe (by omega)
    ((seq_safe _).weaken (by unfold compact; omega)) _)
    (join_safe (zeroHigh_safe (by omega) (extract_safe _ _ _ _ (by decide)) _)
      (zeroHigh_safe (by omega) (extract_safe _ _ _ _ (by decide)) _))

def banks (ha : u+w ≤ P) (hb : w+m+n ≤ Q) (l : Bits u) (k : Bits w)
    (x y : Bits m) (s t : Bits n) : Bits (work P Q) :=
  join (padBits ha (join l k))
    (join (padBits hb (join (join k x) s)) (padBits hb (join (join k y) t)))
def ports (l : Bits u) (k : Bits w) (x y : Bits m) (s t : Bits n) :
    Bits (compact u w m n) := join (join (join l k) (join x y)) (join s t)

theorem put_run (ha : u+w ≤ P) (hb : w+m+n ≤ Q) (l : Bits u) (k : Bits w)
    (x y : Bits m) (s t : Bits n) :
    (putRule ha hb).Maps (banks ha hb l k x y s t) (ports l k x y s t) := by sorry

theorem take_run (ha : u+w ≤ P) (hb : w+m+n ≤ Q) (l : Bits u) (k : Bits w)
    (x y : Bits m) (s t : Bits n) :
    (takeRule u w m n P Q).Maps (ports l k x y s t) (banks ha hb l k x y s t) := by sorry

end FourierSchur.RowExtensionPrinter.Layout

end
end

-- Row Recursion Ledger Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical connection of the binary clock and split printer to the
row-extension prefix. The same output is passed to the strict test of
the two residual lengths, without reading the retained masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5500
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger.Stage
open Model NandCompiler BitCircuit
open RowRecursionPrint
open AppendInsert (Source)
open RowCut (Words)
open RowRecursion (rawBits input tested entry)
open RowRecursionLength (unclocked)
open RowHalvingScale (Shift)
open QueryPhysical (Library)
variable {M r d h w : ℕ} {t G δ : ℝ} {lib : Library} {l : List ℕ}

def route (i : Basis M r d h w) : RowRecursionPrint.Stage.Path M r d h w :=
  ⟨i.1,i.2.1.1.val,i.2.1.2.1,i.2.1.2.2,i.2.2.1,i.2.2.2⟩

theorem padded_code {A : Type} [BitCircuit.Encoding A] {n : ℕ}
    (h : width A ≤ n) (x : A) :
    code (⟨x⟩ : Padded h) = padBits h (code x) := by sorry

theorem segment_code (i : Basis M r d h w) :
    code (segment (index i)) = Scan.lower i.1 (zeros 0) := by sorry

theorem scan_in (M : ℕ) : width (Low M) ≤ Scan.space M 0 := by sorry

theorem scan_out (M : ℕ) : width (Fin (M+1) × Low M) ≤ Scan.space M 0 := by sorry

theorem split_in (M : ℕ) : width (Block M) ≤ Split.room M := by sorry

theorem split_out (M : ℕ) : width (Block M × Block M) ≤ Split.room M := by sorry

theorem front_code (i : Basis M r d h w) :
    code (front (M:=M) (scan_in M) (split_in M) (index i)) =
      RowRecursionPrint.Stage.initial (route i) := by sorry

theorem back_code (i : Basis M r d h w) :
    code (back (M:=M) (scan_out M) (split_out M) (index i)) =
      RowRecursionPrint.Stage.final (route i) := by sorry

def amount (M r d : ℕ) :=
  preCost M r d (Scan.space M 0) (Split.room M) + RowRecursionPrint.Stage.cost M +
    postCost M d (Scan.space M 0) (Split.room M)

theorem block (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Reach (fun i : Basis M r d h w => ket (code (old hd (index i))))
      (fun i => ket (rawBits (d:=d) (by omega) (index i))) (amount M r d) := by sorry

theorem split (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w : ℕ) :
    Reach (unclocked (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (input (by omega) t) (amount M r d) := by sorry

def testAmount (M r d : ℕ) := amount M r d+RowRecursion.price M (CosetCode.n M d)

theorem test (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w v : ℕ) :
    Reach (unclocked (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (tested (by omega) t v) (testAmount M r d) := by sorry

theorem charged (hu : 1 ≤ r+d) (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (ht : 0 < t) (h v : ℕ)
    (hδ : 0 ≤ δ) (hc : Shift lib M (r+d) w hu t G δ l) :
    Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (entry hu) (tested (by omega) t v)
      (G + testAmount M r d) δ l := by sorry

end FourierSchur.RowRecursionLedger.Stage

end
end

-- Row Recursion Print Stage Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The three printed work banks, even with zero-control, fit the
stable-routing allowance of the ordinary split. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Stage
open SmallUniform

theorem stage_bounds {M : ℕ} (hm : 1 ≤ M) :
    cost M + 6*room M ≤ 100000*allowance M ∧ 29*cost M ≤ 2*AppendRoute.fee M := by sorry

theorem total_bound {M : ℕ} (hm : 1 ≤ M) :
    cost M + 6*room M ≤ 100000*allowance M := by sorry

theorem cost_bound {M : ℕ} (hm : 1 ≤ M) :
    29*cost M ≤ 2*AppendRoute.fee M := by sorry

end FourierSchur.RowRecursionPrint.Stage

end
end

-- Row Extension Printer Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The strict length test and a real controlled conversion for arbitrary
ordered payloads. No input promises are needed on the stopped branch. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Guard
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
open NandCompiler (ket join)
open RowRecursion (overflow pass_spec)
open DiscreteGaussianPrint (emit emit_bounds)
open Control (flat)
open ShuffleLift (slot)
variable {p s M v N : ℕ}

abbrev size (M p s : ℕ) := Heads.span p s (bits M)
abbrev work (M p s : ℕ) := size M p s + (1+memory M)
def table (M p s v : ℕ) :=
  RowRecursionPrint.rows (size M p s) (bits M) p (p+(bits M+s)) (min v M)
theorem safe (M p s v : ℕ) : Live (size M p s) (RowRecursionPrint.count (bits M)) (table M p s v) := by sorry

def test (M p s v : ℕ) : Circuit (work M p s) :=
  emit (Nat.lt_succ_self _) (safe M p s v) (output_lt _ _)
theorem test_fee (M p s v : ℕ) : (test M p s v).length ≤ 12*RowRecursionPrint.count (bits M)+1 := by sorry

def raw (t : Bits p) (i j : Fin (M+1)) (x y : Bits s) :=
  Heads.pair (bits M) t i.val j.val x y

theorem test_run (v : ℕ) (t : Bits p) (i j : Fin (M+1)) (x y : Bits s) :
    let z := raw t i j x y
    run (test M p s v) (ket (latched z false (memory M))) =
      ket (latched z (overflow v i j) (memory M)) := by sorry

theorem strict (h : work M p s ≤ N) : size M p s < N := by sorry

def prepare (v : ℕ) (h : work M p s ≤ N) :=
  widen (h.trans (Nat.le_add_right _ 3)) (test M p s v) ++ route (strict h)

theorem prepare_run (v : ℕ) (h : work M p s ≤ N)
    (t : Bits p) (i j : Fin (M+1)) (x y : Bits s) :
    run (prepare v h) (ReachPad ((strict h).le.trans (Nat.le_add_right _ 3))
      (ket (raw t i j x y))) =
      skipSlot N (overflow v i j) (ReachPad (strict h).le (ket (raw t i j x y))) := by sorry

abbrev extra (M p s v : ℕ) := Heads.bank p s (bits M) (bits v)
abbrev room (M p s v : ℕ) := max (work M p s) (extra M p s v)
theorem old (M p s v : ℕ) : size M p s ≤ room M p s v := by sorry

theorem new (M p s v : ℕ) : size v p s ≤ room M p s v := by sorry

def child (hp : 0<p) (M s v : ℕ) : Circuit (room M p s v) :=
  widen (le_max_right _ _) (Heads.circuit hp s (bits M) (bits v))
def gates (hp : 0<p) (M s v : ℕ) : Circuit (room M p s v+3) :=
  prepare v (le_max_left (work M p s) (extra M p s v)) ++
    parkCircuit (child hp M s v) ++ finish (room M p s v)
theorem silent (hp : 0<p) (M s v : ℕ) : quiet (child hp M s v) := by sorry

theorem active (hp : 0<p) (v : ℕ) (t : Bits p) (i j : Fin (M+1)) (x y : Bits s)
    (hi : i.val ≤ v) (hj : j.val ≤ v) :
    run (child hp M s v) (ReachPad (old M p s v) (ket (raw t i j x y))) =
      ReachPad (new M p s v) (ket (Heads.pair (bits v) t i.val j.val x y)) := by sorry

theorem action (hp : 0<p) (v : ℕ) (t : Bits p) (i j : Fin (M+1)) (x y : Bits s) :
    let b := overflow v i j
    let z := ReachPad (old M p s v) (ket (raw t i j x y))
    let z' := ReachPad (new M p s v) (ket (Heads.pair (bits v) t i.val j.val x y))
    let a := ReachPad ((old M p s v).trans (Nat.le_add_right _ 3)) (ket (raw t i j x y))
    let a' := slot (flat (room M p s v+2) 1) (fun _ => b)
      (ReachPad (Nat.le_add_right _ 2) (if b then z else z'))
    run (gates hp M s v) a = a' ∧ run (dagger (gates hp M s v)) a' = a := by sorry

end FourierSchur.RowExtensionPrinter.Guard

end
end

-- Small Uniform Chronology Skip Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The mismatch bit coherently tags the entire padded register -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

open NandCompiler (left right join_left join_right)

theorem observe_fill (h : n≤N) (x : Bits n) (j : ℕ) :
    observe (Reach.zeroFill N x) j = observe x j := by sorry

theorem observe_blank (x : Bits n) {j : ℕ} (h : n ≤ j) : observe x j = false := by sorry

theorem observe_skip (x : Bits V) (s : Bool) (j : ℕ) :
    observe (join x (skipper s)) j = if j=V then s else observe x j := by sorry

theorem skipRoom (V w : ℕ) : V+3≤skipWidth V w := by sorry

def armed (w : ℕ) (h : n≤V) (s : Bool) (x : Space n) : Space (skipWidth V w) :=
  ReachPad (skipRoom V w) (skipSlot V s (ReachPad h x))

theorem skipTag_run {j : ℕ} (ha : w≤V) (hn : n≤V)
    (hj : j<2^w) (hk : k<2^w) (x : Bits n) (hx : Encodes (observe x) w id j)
    (hb : n ≤ skipWidth V w) :
    run (skipTag ha k) (ReachPad hb (ket x)) = armed w hn (!decide (j=k)) (ket x) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The header and digit bank have an explicit row-major layout. Every tap
and every NAND row is a function of integer sizes and the row index. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model SmallUniform RowRecursionPrint
open RowRecursionPrint.Split (digitWidth)
open LabelConversion (Packed)
open BitCircuit (code)
open NandCompiler (join)
variable {M n m w t p q z : ℕ} {f : Bool} {v : ℕ → Bool}

abbrev dim (n : ℕ) := Nat.clog 2 n
def span (M n : ℕ) := bits M + M*dim n
def packet (k : Fin (M+1)) (x : Fin M → Fin n) : Bits (span M n) :=
  join (code k) (code (⟨x⟩ : Packed M (Fin n)))
def clock (z M : ℕ) := zeroHigh z (bits M) id
def readAt (z M n i : ℕ) := zeroHigh z (dim n) (wordAt (bits M) (dim n) i)
def start (z M i : ℕ) := z+2+fee (digitWidth M)*i
def amount (M : ℕ) := 2+fee (digitWidth M)*M
def keys (z M : ℕ) : DataBank := fun i => digit (start z M i) (digitWidth M)
def part (z M n : ℕ) (f : Bool) (t p q i : ℕ) :=
  let X := readAt z M n i
  let Y := fixedWord z t
  cell (start z M i) z (digitWidth M) i p q (clock z M)
    (if f then Y else X) (if f then X else Y) X
def rows (z M n : ℕ) (f : Bool) (t p q : ℕ) :=
  concatAt 2 firstPair (tile (fee (digitWidth M)) (part z M n f t p q))

theorem rows_safe (M n : ℕ) (f : Bool) (t p q : ℕ) :
    Live (span M n) (amount M) (rows (span M n) M n f t p q) := by sorry

theorem out_safe (z M : ℕ) (h : m ≤ 2*M+1) :
    Available (z+amount M) M (dim m) (keys z M) := by sorry

def rule (M n m : ℕ) (hm : m ≤ 2*M+1) (f : Bool) (t p q : ℕ) :
    WireRule (span M n) (span M m) (amount M) where
  rows := rows (span M n) M n f t p q
  taps := joinAt (bits M) id (interleave (dim m) (keys (span M n) M))
  live := rows_safe _ _ _ _ _ _
  before := join_safe ((seq_safe _).weaken (by unfold span; omega))
    (interleave_safe (out_safe _ M hm))

def branch (f : Bool) (x t : ℕ) : Prop := if f then t < x else x < t
open scoped Classical

variable {X K : ℕ → ℕ} {x y i k : ℕ}
theorem apply_cell (hx : Encodes v w X x) (ht : t < 2^w) (lx : x < 2^w)
    (hk : Encodes v w K k) (lk : k < 2^w) (hz : FixedPair v z)
    (li : i < 2^w) (ly : y < 2^w)
    (he : i < k → BitVec.ofNat w x +
      BitVec.ofNat w (if branch f x t then p else q) = BitVec.ofNat w y)
    (hs : k ≤ i → y = 0)
    (hr : Runs n (fee w) (cell n z w i p q K
      (if f then fixedWord z t else X) (if f then X else fixedWord z t) X) v) :
    Encodes v w (digit n w) y := by sorry

theorem rule_run {k : Fin (M+1)} {x : Fin M → Fin n} {y : Fin M → Fin m}
    (hn : n ≤ 2*M+1) (hm : m ≤ 2*M+1) (ht : t ≤ 2*M)
    (he : ∀ i : Fin M, i.val < k.val → BitVec.ofNat (digitWidth M) (x i).val +
      BitVec.ofNat (digitWidth M) (if branch f (x i).val t then p else q) =
        BitVec.ofNat (digitWidth M) (y i).val)
    (hs : ∀ i : Fin M, k.val ≤ i.val → (y i).val = 0) :
    (rule M n m hm f t p q).Maps (packet k x) (packet k y) := by sorry

end FourierSchur.RowExtensionPrinter

end
end

-- Row Extension Printer Layout TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reordering and its adjoint are printed by a single binary machine. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Layout
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (ket)
variable {u w m n P Q : ℕ} {U W M N A B : ℕ → ℕ}

def room (u w m n P Q : ℕ) := work P Q + compact u w m n + 2 + 1
theorem before (u w m n P Q : ℕ) : work P Q ≤ room u w m n P Q := by sorry

theorem after (u w m n P Q : ℕ) : compact u w m n ≤ room u w m n P Q := by sorry

theorem positive (ha : u+w ≤ P) (hw : 0<w) (Q : ℕ) : 0 < work P Q := by sorry

theorem nonempty (hw : 0<w) (u m n : ℕ) : 0 < compact u w m n := by sorry

def circuit (hw : 0<w) (ha : u+w ≤ P) (hb : w+m+n ≤ Q) : Circuit (room u w m n P Q) :=
  wireBridge (putRule ha hb) (takeRule u w m n P Q) (positive ha hw Q) (nonempty hw _ _ _)
    (Nat.lt_succ_self _)
theorem silent (hw : 0<w) (ha : u+w ≤ P) (hb : w+m+n ≤ Q) : quiet (circuit hw ha hb) := by sorry

theorem price (hw : 0<w) (ha : u+w ≤ P) (hb : w+m+n ≤ Q) :
    (circuit hw ha hb).length ≤ 48+work P Q+2*compact u w m n := by sorry

theorem run_layout (hw : 0<w) (ha : u+w ≤ P) (hb : w+m+n ≤ Q)
    (l : Bits u) (k : Bits w) (x y : Bits m) (s t : Bits n) :
    run (circuit hw ha hb)
      (ReachPad (before u w m n P Q) (ket (banks ha hb l k x y s t))) =
      ReachPad (after u w m n P Q) (ket (ports l k x y s t)) := by sorry

theorem compact_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N) :
    Fast (fun q => compact (U q) (W q) (M q) (N q)) := by sorry

theorem work_fast (ha : Fast A) (hb : Fast B) : Fast (fun q => work (A q) (B q)) := by sorry

theorem room_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N)
    (ha : Fast A) (hb : Fast B) :
    Fast (fun q => room (U q) (W q) (M q) (N q) (A q) (B q)) := by sorry

theorem select_fast (ha : Fast A) : TableBits (fun q => select (A q)) := by sorry

theorem put_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N)
    (ha : Fast A) (hb : Fast B) :
    TableBits (fun q => put (U q) (W q) (M q) (N q) (A q) (B q)) := by sorry

theorem extract_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N) (i : ℕ) :
    TableBits (fun q => extract (U q) (W q) (M q) (N q) i) := by sorry

theorem take_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N)
    (ha : Fast A) (hb : Fast B) :
    TableBits (fun q => take (U q) (W q) (M q) (N q) (A q) (B q)) := by sorry

theorem print (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N) (ha : Fast A) (hb : Fast B)
    (h : ∀ q, 0<W q) (j : ∀ q, U q+W q ≤ A q) (l : ∀ q, W q+M q+N q ≤ B q) :
    Uniform parameters (fun q => room (U q) (W q) (M q) (N q) (A q) (B q))
      (fun q => circuit (h q) (j q) (l q)) := by sorry

end FourierSchur.RowExtensionPrinter.Layout

end
end

-- Row Extension Printer Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Load an unpadded lower pair and the two upper packets. Their first
header supplies the clock used by the lower scan. The reverse taps discard
only the common clock and zero padding. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Load
open Model SmallUniform RowRecursionPrint
open NandCompiler (join)
open Layout (read_pad out_pad select)
variable {u w n P Q : ℕ}

def compact (u w n : ℕ) := u+((w+n)+(w+n))
def push (u w n P Q : ℕ) :=
  let z := compact u w n
  joinAt P (zeroHigh z (u+w) (joinAt u id (select u)))
    (joinAt Q (zeroHigh z (w+n) (select u)) (zeroHigh z (w+n) (select (u+(w+n)))))
def pull (u w n P Q : ℕ) :=
  joinAt u id (joinAt (w+n) (select P) (select (P+Q)))

def pushRule (u w n P Q : ℕ) : WireRule (compact u w n) (Layout.work P Q) 2 where
  rows := firstPair
  taps := push u w n P Q
  live := firstPair_safe _
  before := by
    unfold push compact select Layout.work
    exact join_safe (zeroHigh_safe (by omega) (join_safe
      ((seq_safe _).weaken (by omega)) ((seq_at _ _).weaken (by omega))) _)
      (join_safe (zeroHigh_safe (by omega) ((seq_at _ _).weaken (by omega)) _)
        (zeroHigh_safe (by omega) ((seq_at _ _).weaken (by omega)) _))

def pullRule (ha : u+w ≤ P) (hb : w+n ≤ Q) :
    WireRule (Layout.work P Q) (compact u w n) 2 where
  rows := firstPair
  taps := pull u w n P Q
  live := firstPair_safe _
  before := by
    unfold pull compact select Layout.work
    exact join_safe ((seq_safe _).weaken (by omega)) (join_safe
      ((seq_at _ _).weaken (by omega)) ((seq_at _ _).weaken (by omega)))

def flat (l : Bits u) (k : Bits w) (x y : Bits n) : Bits (compact u w n) :=
  join l (join (join k x) (join k y))

def banks (ha : u+w ≤ P) (hb : w+n ≤ Q) (l : Bits u) (k : Bits w) (x y : Bits n) :
    Bits (Layout.work P Q) :=
  join (padBits ha (join l k)) (join (padBits hb (join k x)) (padBits hb (join k y)))

theorem push_run (ha : u+w ≤ P) (hb : w+n ≤ Q) (l : Bits u) (k : Bits w) (x y : Bits n) :
    (pushRule u w n P Q).Maps (flat l k x y) (banks ha hb l k x y) := by sorry

theorem pull_run (ha : u+w ≤ P) (hb : w+n ≤ Q) (l : Bits u) (k : Bits w) (x y : Bits n) :
    (pullRule ha hb).Maps (banks ha hb l k x y) (flat l k x y) := by sorry

end FourierSchur.RowExtensionPrinter.Load

end
end

-- Row Extension Printer Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Adapters to the original typed API. The maps below reindex the
abstract function encoding into the explicit row-major layout. The
physical printer uses only the latter on its external wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Ports
open Model BitCircuit RoutingCircuit LabelConversion
open NandCompiler (ket)
open RowRecursionLedger.Stage (old)
open RowRecursionSplit (pairTarget)
open RowRecursion (Upper rawBits)
open AppendRoute (Digit)
open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance)
variable {M r d : ℕ}

def front (hd : 2 ≤ d) (i : Upper M r d) :=
  let a := old hd i
  ((Packed.mk a.1.1, Packed.mk a.1.2),
    (a.2.1.1,Packed.mk a.2.1.2),(a.2.2.1,Packed.mk a.2.2.2))

def back (hd : 2 ≤ d) (i : Upper M r d) :=
  let a := pairTarget hd i
  (((((a.1.1.1,Packed.mk a.1.1.2.1),Packed.mk a.1.1.2.2),a.1.2.1),
    (Packed.mk a.1.2.2.1,Packed.mk a.1.2.2.2)),
    (a.2.1.1,Packed.mk a.2.1.2),(a.2.2.1,Packed.mk a.2.2.2))

theorem compress (hd : 2 ≤ d) :
    From (old (M:=M) (r:=r) hd) (front hd) 0 := by sorry

theorem expand (hd : 2 ≤ d) :
    From (front (M:=M) (r:=r) hd) (old hd) 0 := by sorry

theorem collect (hd : 2 ≤ d) :
    From (pairTarget (M:=M) (r:=r) hd) (back hd) 0 := by sorry

theorem release (hd : 2 ≤ d) :
    From (back (M:=M) (r:=r) hd) (pairTarget hd) 0 := by sorry

theorem estimates (hm : 1 ≤ M) (hn : r+d ≤ 2*M) :
    bits M ≤ allowance M ∧ M*AppendRoute.size M ≤ allowance M ∧
      M*Nat.clog 2 (r+d) ≤ allowance M ∧ M*Nat.clog 2 d ≤ allowance M := by sorry

theorem enter (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun i : Upper M r d => ket (code (old hd i)))
      (fun i => ket (code (front hd i))) (60*allowance M) := by sorry

theorem exit (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun i : Upper M r d => ket (code (back hd i)))
      (fun i => ket (rawBits (d:=d) (by omega) i)) (60*allowance M) := by sorry

end FourierSchur.RowExtensionPrinter.Ports

end
end

-- Row Recursion Ledger Stage Joined
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integrate the explicit clock restoration, stable compaction and
overflow circuits in the extension. No increase in the ordinary charge
or tensor-call transcript is needed for the generated prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5400
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger.Stage
open Model NandCompiler AppendInsert QueryPhysical
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (entry ideal splitPrice tested_error linearPrice totalPrice clean_flag
  eight_errors packed_norm)
variable {M r d Δ h w : ℕ} {A B L G δ : ℝ} {lib : Library} {l : List ℕ}

theorem within (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : testAmount M r d ≤ splitPrice M := by sorry

theorem ready (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (hδ : 0 ≤ δ)
    (hc : Shift lib M (r+2*Δ) w (by omega) (parameter L Δ) G δ l) :
    Step lib (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (entry (by omega))
      (ideal (by omega) (parameter L Δ) (cutoff M (r+2*Δ) w))
      ((RowRecursionLength.cost M:ℝ)+G+splitPrice M) (δ + Real.exp (-A*L)) l := by sorry

theorem assemble (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE lF : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    0 ≤ η → Encoder lib M (2*Δ+h) v (by omega) E η lE →
    Fourier lib (2*Δ*v) w g (δ/80) lF →
    Extend lib M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF) ∧
    (η ≤ δ → Extend (Under lib) M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF)) := by sorry

end FourierSchur.RowRecursionLedger.Stage

end
end

-- Row Extension Printer Guard TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Gate prices and uniform generation of the exact test, control,
resizing, and both placements of the control flag. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Guard
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
variable {M P S V : ℕ → ℕ}

theorem price {p : ℕ} (hp : 0<p) (m s v : ℕ) :
    (gates hp m s v).length ≤ 12*RowRecursionPrint.count (bits m)+3+
      29*(48+size m p s+2*size v p s) := by sorry

theorem size_fast (hm : Fast M) (hp : Fast P) (hs : Fast S) :
    Fast (fun q => size (M q) (P q) (S q)) := by sorry

theorem work_fast (hm : Fast M) (hp : Fast P) (hs : Fast S) :
    Fast (fun q => work (M q) (P q) (S q)) := by sorry

theorem room_fast (hm : Fast M) (hp : Fast P) (hs : Fast S) (hv : Fast V) :
    Fast (fun q => room (M q) (P q) (S q) (V q)) := by sorry

theorem table_fast (hm : Fast M) (hp : Fast P) (hs : Fast S) (hv : Fast V) :
    TableRows (fun q => table (M q) (P q) (S q) (V q)) := by sorry

theorem test_print (hm : Fast M) (hp : Fast P) (hs : Fast S) (hv : Fast V) :
    Uniform parameters (fun q => work (M q) (P q) (S q))
      (fun q => test (M q) (P q) (S q) (V q)) := by sorry

theorem gates_print (hm : Fast M) (hp : Fast P) (hs : Fast S) (hv : Fast V)
    (h : ∀ q, 0<P q) :
    Uniform parameters (fun q => room (M q) (P q) (S q) (V q)+3)
      (fun q => gates (h q) (M q) (S q) (V q)) := by sorry

end FourierSchur.RowExtensionPrinter.Guard

end
end

-- Small Uniform Chronology Skip Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Input and output sector tags, including capacities zero and one -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

theorem tagSpan (n : ℕ) : bits n ≤ W n := by sorry

theorem record_tag (h : k≤n) (p : Fin k → Fin 4 → Fin k) :
    Encodes (observe (records h p)) (bits n) id k := by sorry

theorem room_data (h : n≤V) (w : ℕ) : n≤skipWidth V w := by sorry

def taggedAt (ha : w≤V) (hn : n≤V) (j k : ℕ) (x : Space n) :=
  run (skipTag ha k) (ReachPad (room_data hn w) x) = armed w hn (!decide (j=k)) x

theorem tagged_records (hn : W n ≤ V) (h : k≤n) (hk : m≤n) (p : Fin m → Fin 4 → Fin m) :
    taggedAt ((tagSpan n).trans hn) hn m k (ket (records hk p)) := by sorry

theorem tagged_sum {α : Type} [Fintype α] {ha : w≤V} {hn : n≤V} {j : ℕ} {x : α → Space n}
    (h : ∀ i, taggedAt ha hn j k (x i)) (a : α → ℂ) :
    taggedAt ha hn j k (∑ i, a i • x i) := by sorry

theorem tagged_inSum (hn : W n≤V) (h : k≤n) (hk : m≤n) (x : Perm m → ℂ) :
    taggedAt ((tagSpan n).trans hn) hn m k (inSum hk x) := by sorry

theorem tagged_outSum (hn : W n≤V) (h : k≤n) (hk : m≤n) (x : Perm m → ℂ) :
    taggedAt ((tagSpan n).trans hn) hn m k (outSum hk x) := by sorry

def routedTag (ha : w≤V) (k : ℕ) (U : Circuit V) :=
  skipTag ha k ++ widen (skipRoom V w) (parkCircuit U) ++ dagger (skipTag ha k)

theorem routedTag_fee (ha : w≤V) (k : ℕ) (U : Circuit V) :
    1 ≤ (routedTag ha k U).length ∧
    (routedTag ha k U).length ≤ 2*(12*skipFee w+1)+29*U.length := by sorry

theorem routedTag_print {C : ∀ q, Circuit (l q)} (hl : Fast l) (he : Fast e) (hf : Fast f)
    (h : ∀ q, e q ≤ l q) (hu : Uniform parameters l C) :
    Uniform parameters (fun q => skipWidth (l q) (e q)) (fun q => routedTag (h q) (f q) (C q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary addressing of every row, flag, and output cell. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model SmallUniform RowRecursionPrint EffectiveLibraryBits A2TM
open RowRecursionPrint.Split (digitWidth digitWidth_fast chooseDigit)
open EffectiveLibraryBinary (nat_sub)
variable {N M Z W T D R I P Q : ℕ → ℕ} {K X A B U V : ℕ → ℕ → ℕ}

theorem fee_fast (hw : Fast W) : Fast (fun u => fee (W u)) := by sorry

theorem span_fast (hm : Fast M) (hn : Fast N) : Fast (fun u => span (M u) (N u)) := by sorry

theorem amount_fast (hm : Fast M) : Fast (fun u => amount (M u)) := by sorry

theorem shift_fast (hm : Fast M) (hp : Fast P) (hq : Fast Q) :
    Fast (fun u => shift (digitWidth (M u)) (P u) (Q u)) := by sorry

theorem choose_fast (hn : Fast N) (hw : Fast W) (ha : TableBits A)
    (hb : TableBits B) (hu : TableBits U) (hv : TableBits V) :
    TableRows (fun u => chooseDigit (N u) (W u) (A u) (B u) (U u) (V u)) := by sorry

theorem cell_fast (hn : Fast N) (hz : Fast Z) (hw : Fast W) (hi : Fast I)
    (hp : Fast P) (hq : Fast Q) (hk : TableBits K) (ha : TableBits A)
    (hb : TableBits B) (hx : TableBits X) :
    TableRows (fun u => cell (N u) (Z u) (W u) (I u) (P u) (Q u)
      (K u) (A u) (B u) (X u)) := by sorry

theorem start_fast (hz : Fast Z) (hm : Fast M) (hi : Fast I) :
    Fast (fun u => start (Z u) (M u) (I u)) := by sorry

theorem keys_fast (hz : Fast Z) (hm : Fast M) :
    BinaryBank (fun u => keys (Z u) (M u)) := by sorry

theorem rows_fast (hz : Fast Z) (hm : Fast M) (hn : Fast N) (f : Bool) (ht : Fast T)
    (hp : Fast P) (hq : Fast Q) :
    TableRows (fun u => rows (Z u) (M u) (N u) f (T u) (P u) (Q u)) := by sorry

theorem rule_print (hm : Fast M) (hn : Fast N) (hd : Fast D) (f : Bool) (ht : Fast T)
    (hp : Fast P) (hq : Fast Q) (h : ∀ u, D u ≤ 2*M u+1) :
    WireRule.Printed (fun u => rule (M u) (N u) (D u) (h u) f (T u) (P u) (Q u)) := by sorry

end FourierSchur.RowExtensionPrinter

end
end

-- Row Extension Printer Load TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Indexed binary printing of the loader with a linear gate bound. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Load
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open Layout (select)
open NandCompiler (ket)
variable {u w n P Q : ℕ} {U W N A B : ℕ → ℕ}

theorem positive (ha : u+w ≤ P) (hw : 0<w) (Q : ℕ) : 0 < Layout.work P Q := by sorry

theorem work_fast (ha : Fast A) (hb : Fast B) : Fast (fun q => Layout.work (A q) (B q)) := by sorry

theorem select_fast (ha : Fast A) : TableBits (fun q => select (A q)) := by sorry

def room (u w n P Q : ℕ) := compact u w n + Layout.work P Q + 2 + 1
theorem before (u w n P Q : ℕ) : compact u w n ≤ room u w n P Q := by sorry

theorem after (u w n P Q : ℕ) : Layout.work P Q ≤ room u w n P Q := by sorry

theorem nonempty (hw : 0<w) (u n : ℕ) : 0 < compact u w n := by sorry

def circuit (hw : 0<w) (ha : u+w ≤ P) (hb : w+n ≤ Q) : Circuit (room u w n P Q) :=
  wireBridge (pushRule u w n P Q) (pullRule ha hb) (nonempty hw _ _) (positive ha hw Q)
    (Nat.lt_succ_self _)
theorem silent (hw : 0<w) (ha : u+w ≤ P) (hb : w+n ≤ Q) : quiet (circuit hw ha hb) := by sorry

theorem price (hw : 0<w) (ha : u+w ≤ P) (hb : w+n ≤ Q) :
    (circuit hw ha hb).length ≤ 48+compact u w n+2*Layout.work P Q := by sorry

theorem run_load (hw : 0<w) (ha : u+w ≤ P) (hb : w+n ≤ Q)
    (l : Bits u) (k : Bits w) (x y : Bits n) :
    run (circuit hw ha hb)
      (ReachPad (before u w n P Q) (ket (flat l k x y))) =
      ReachPad (after u w n P Q) (ket (banks ha hb l k x y)) := by sorry

theorem compact_fast (hu : Fast U) (hw : Fast W) (hn : Fast N) :
    Fast (fun q => compact (U q) (W q) (N q)) := by sorry

theorem room_fast (hu : Fast U) (hw : Fast W) (hn : Fast N) (ha : Fast A) (hb : Fast B) :
    Fast (fun q => room (U q) (W q) (N q) (A q) (B q)) := by sorry

theorem push_fast (hu : Fast U) (hw : Fast W) (hn : Fast N) (ha : Fast A) (hb : Fast B) :
    TableBits (fun q => push (U q) (W q) (N q) (A q) (B q)) := by sorry

theorem pull_fast (hu : Fast U) (hw : Fast W) (hn : Fast N) (ha : Fast A) (hb : Fast B) :
    TableBits (fun q => pull (U q) (W q) (N q) (A q) (B q)) := by sorry

theorem print (hu : Fast U) (hw : Fast W) (hn : Fast N) (ha : Fast A) (hb : Fast B)
    (h : ∀ q, 0<W q) (j : ∀ q, U q+W q ≤ A q) (l : ∀ q, W q+N q ≤ B q) :
    Uniform parameters (fun q => room (U q) (W q) (N q) (A q) (B q))
      (fun q => circuit (h q) (j q) (l q)) := by sorry

end FourierSchur.RowExtensionPrinter.Load

end
end

-- Row Encoding Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.1, lines 10–12. The signed transpose, the inverse
permutation and the forward permutation are compiled on a single
workspace. Daggers reverse the actual device lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
open scoped Classical
namespace FourierSchur.RowEncoding
open Model NandCompiler QueryPhysical RectShift RecursionNodeTrans
open RowHalvingScale (Trace TracedMove)
open RowRecursionLedger (Encoder)
open RowRecursionChild (cap)
open RectEncoder (Label input output)
open InitLaunch (Domain)
open RowHalving (permutation)
variable {M m d v : ℕ} {g G B δ ε η : ℝ} {lib : Library} {l i j : List ℕ}

theorem weaken {X : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b}
    (h : TracedMove lib x y g δ l) (hg : g ≤ G) (hd : δ ≤ ε) :
    TracedMove lib x y G ε l := by sorry

theorem reindex {X Y : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b}
    (h : Trace lib x y g δ l) (f : Y → X) :
    Trace lib (fun z => x (f z)) (fun z => y (f z)) g δ l := by sorry

theorem child (hd : 2 ≤ d)
    (h : TracedMove lib (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) g δ l) :
    Trace lib (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) g δ l := by sorry

theorem labels (hd : 2 ≤ d)
    (h : Trace lib (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) g δ l) :
    TracedMove lib (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) g δ l := by sorry

def V (lib : Library) (M d v : ℕ) (hd : 2 ≤ d) (g δ : ℝ) (l : List ℕ) :=
  Trace lib (fun x : Domain M d v => InitWires.src x.val) (permutation hd) g δ l

theorem of_certificate {F : ℕ} {H : ℝ} {hd : 2 ≤ d}
    (h : RowHalvingPaid.Certificate lib (fun x : Domain M d v => InitWires.src x.val)
      (permutation hd) g δ F H l) : V lib M d v hd g δ l := by sorry

theorem turn (hd : 2 ≤ d) (hv : 2 ≤ v)
    (enc : Encoder lib m v d (by omega) g δ l)
    (a : V lib (cap m v d) v d hv G ε i)
    (b : V lib (cap m d v) d v hd B η j) :
    Encoder lib m d v (by omega) (price (cap m d v) g G B) (δ+ε+η) (l++i.reverse++j) := by sorry

end FourierSchur.RowEncoding

/-! Algorithm 5.1, lines 16–18. The split, upper encoder and extension
use the same physical circuit as the ordered transcript. The row cut
keeps the lower positions and the two clocks as spectator data. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowEncoding
open Model NandCompiler QueryPhysical RectShift
open AppendInsert (Source restrict)
open AppendPort (label lower resize)
open RowRecursionChild (fits cap restore)
open RowRecursionLedger (Encoder)
open RowHalvingScale (TracedMove Extend)
variable {m M r d h w s v : ℕ} {G H δ ε : ℝ} {lib : Library} {l p : List ℕ}

theorem rebase (hm : M = min m (s*w)) (h : d*v ≤ s*w) {hd : 1 ≤ d} :
    Encoder lib M d v hd G δ l ↔ Encoder lib m d v hd G δ l := by sorry

theorem upper (hu : 1 ≤ r+d) (h : ℕ) (hδ : 0 ≤ δ)
    (he : Encoder lib M (r+d) w hu G δ l) :
    TracedMove lib (fun x : Source M r d h w => ket (join (lower r d h x)
      (RectEncoder.input (resize (restrict r d h x) (fits _)))))
      (fun x => front (lower r d h x) (RectEncoder.output hu (label (restrict r d h x))))
      (G+RowRecursionBoundary.price M (cap M (r+d) w) (r+d)) δ l := by sorry

theorem extend (hu : 2 ≤ r+d) (hs : r+(d+h) ≤ 2*M)
    (hm : M = min m ((r+(d+h))*w)) (hδ : 0 ≤ δ)
    {hu' : 1 ≤ r+d} {hs' : 1 ≤ r+(d+h)}
    (he : Encoder lib M (r+d) w hu' G δ l) (hx : Extend lib M r d h w hu' hs' H ε p) :
    ∀ hy : 1 ≤ r+(d+h), Encoder lib m (r+(d+h)) w hy
      (RecursionNodeRows.charge M (r+d) w G H) (δ+ε) (l++p) := by sorry

end FourierSchur.RowEncoding

end
end
end

-- Row Extension Placement
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2. Run the generated length restoration, stable split
and strict comparator at the rounded dimensions. On the promised input
the additive extension pays for the child only once. The stopped
extension controls the entire suffix and charges it accordingly. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5400
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension
open Model NandCompiler QueryPhysical RowRecursionLedger
open AppendInsert (parameter parameter_gt Source)
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (linearPrice totalPrice clean_flag eight_errors packed_norm)

abbrev Post := Library → (M r d h w : ℕ) → 1 ≤ r+d → 1 ≤ r+(d+h) → 1 ≤ d →
  ℝ → ℝ → List ℕ → List ℕ → Prop

def plain : Post := fun lib M r d h w hu hs _ g ε _ l => Extend (Under lib) M r d h w hu hs g ε l

def Plan (out : Post) (A B C : ℝ) (c : ℕ) : Prop :=
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE lF : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    0 ≤ η → Encoder lib M (2*Δ+h) v (by omega) E η lE →
    Fourier lib (2*Δ*v) w g (δ/80) lF →
    Extend lib M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF) ∧
    (η ≤ δ → out lib M r (2*Δ) h w (by omega) (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L)) l₁
      (chain l₁ l₂ l₃ l₄ lE lF))

open RowRecursionPrice

def BothUsing (out : Post) (A B C : ℝ) (c : ℕ) : Prop :=
    ∀ {lib : Library} {T : Change → List ℕ} {lE lF : List ℕ}
      {L M u s w : ℕ} {g E η : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    BilledSupply lib L M u s w G (tolerance A L) T →
    0 ≤ η → (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E η lE) →
    Fourier lib (boundary L M u w) w g (tolerance A L/80) lF →
    Extend lib M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (linearCost L M u s w G E g C c) (η + Real.exp (-A*L)) (fullScript L M u s w T lE lF) ∧
    (η ≤ tolerance A L → out lib M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (by have := (cut_ok h).2.1; omega)
      (cost L M u s w G E g C c) (Real.exp (-A*L)) (T ⟨M,u,w,false⟩) (fullScript L M u s w T lE lF))

abbrev Both := BothUsing plain

theorem dispatch {out : Post} {A B C : ℝ} {c : ℕ} (hT : Plan out A B C c) :
    BothUsing out A B C c := by sorry

theorem physical_uniform (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A → Both A B C c := by sorry

end FourierSchur.RowExtension

end
end
