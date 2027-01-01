import Reference.Uniformity.RankTM
import Reference.Interactions.LayoutReady
import Reference.SchurTransform.LabelConversion
import Reference.ExteriorPowers.MomentEstimates
import Reference.Interactions.PriceChecked
import Reference.Interactions.ApproximateDesigns
import Reference.SchurTransform.TrimmingCircuit
import Reference.Interactions.NextTracePlan
import Reference.QueryCircuits.QueryKeyCost
import Reference.Uniformity.Program
import Reference.Gaussian.Sign
set_option Elab.async true

-- Small Uniform Chronology Assembly TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Binary TM printing of the complete clean three-part construction -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

open SmallRows (diagramRoom diagramPrice)
variable {r w : ℕ} {O : ℕ → ℕ} {U : ℕ → Step}

variable {W L A B C D : ℕ → ℕ} {R : ℕ → ℕ → Step} {Y₁ Y₂ : ℕ → ℕ → ℕ}
theorem table_index {M : ℕ → ℕ} (hm : Fast M)
    (hy : TableBits (fun q : ℕ => Y₁ q.unpair.1)) :
    Fast (fun q : ℕ => Y₁ q.unpair.1 (min q.unpair.2 (M q.unpair.1-1))) := by sorry

theorem updateGate_print (hw : Fast W) (hl : Fast L) (ha : Fast A) (hb : Fast B)
    (hc : Fast C) (hd : Fast D)
    (h : ∀ q, UpdateArea (W q) (L q) (A q) (B q) (C q) (D q))
    (hx : ∀ q, Accepts (A q) (C q) (Y₁ q))
    (hr : ∀ q, Live (C q+renderSpan (L q)) (D q) (R q))
    (ho : ∀ q, Accepts (C q+renderSpan (L q)+D q) (B q) (Y₂ q))
    (hx' : TableBits (fun q : ℕ => Y₁ q.unpair.1))
    (hr' : TableRows (fun q : ℕ => R q.unpair.1))
    (ho' : TableBits (fun q : ℕ => Y₂ q.unpair.1)) :
    Uniform parameters W (fun q => updateGate (h q) (hx q) (hr q) (ho q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Write Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The actual searches and updates fit the original map gate and ancilla budgets -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

open SmallRows (diagramRoom diagramPrice)
variable {r w : ℕ} {O : ℕ → ℕ} {U : ℕ → Step}

open SmallGrowth (fetchPrice locatePrice mapRoom forwardCost inverseCost forwardSpace inverseSpace
  viaSpace viaCost tableSpace tableCost)
open SmallLayer (after)

theorem searchSize_lt (m a b s : ℕ) :
    searchSize m a b < 16*(m*((2+(a*2+2))+s+b*3)+2) := by sorry

theorem forwardSize_lt (k : ℕ) : forwardSize k < 16*fetchPrice k := by sorry

theorem reverseSize_lt (k : ℕ) : reverseSize k < 16*locatePrice k := by sorry

theorem forward_fee (k : ℕ) :
    updatePrice k (after k) (inputCount k) (forwardSize k) ≤ forwardCost k := by sorry

theorem reverse_fee (k : ℕ) :
    updatePrice k (inputCount k) (middleSize k) (reverseSize k) ≤ inverseCost k := by sorry

theorem forward_room_lt (k : ℕ) :
    updateRoom k (inputCount k) (forwardSize k) < forwardSpace k := by sorry

theorem reverse_room_lt (k : ℕ) :
    updateRoom k (middleSize k) (reverseSize k) < inverseSpace k := by sorry

theorem path_le_label (k : ℕ) : pathSpan k ≤ labelBits k := by sorry

theorem next_positive (hk : 0 < k) : 0 < after k := by sorry

theorem forward_area (hk : 0 < k) (h : mapRoom k ≤ N) :
    UpdateArea N k (inputCount k) (after k) (inputCount k) (forwardSize k) := by sorry

theorem reverse_area (hk : 0 < k) (h : mapRoom k ≤ N) :
    UpdateArea N k (after k) (inputCount k) (middleSize k) (reverseSize k) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Path Update
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform small growth in both directions with no map-generation hypotheses -/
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

open BitCircuit (width code Encoding)
open LabelConversion (Packed digits)
open SmallValid (bits Path Label label)
open SmallCornersBits (cap Item book up)
open SmallGrowth (Slot CellPos pre post attach extend cell)
open NandCompiler (join)
variable {a b z : ℕ} {X Y : ℕ → ℕ} {v : ℕ → Bool}

open SmallRows (diagramRoom diagramPrice)
variable {r w : ℕ} {O : ℕ → ℕ} {U : ℕ → Step}

open SmallGrowth (mapRoom)
open SmallLayer (after)
def extendGate (hk : 0 < k) (h : mapRoom k ≤ N) :=
  updateGate (forward_area hk h) (seq_safe _) (forward_safe k) (forward_before k)
def recoverGate (hk : 0 < k) (h : mapRoom k ≤ N) :=
  updateGate (reverse_area hk h) (takeMiddle_safe k) (reverse_safe k) (reverse_before k)

theorem extendGate_write (hk : 0 < k) (h : mapRoom k ≤ N) : ForwardWrite h (extendGate hk h) := by sorry

theorem recoverGate_write (hk : 0 < k) (h : mapRoom k ≤ N) : ReverseWrite h (recoverGate hk h) := by sorry

variable {W L : ℕ → ℕ}

theorem extendGate_print (hw : Fast W) (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, mapRoom (L q) ≤ W q) :
    Uniform parameters W (fun q => extendGate (hk q) (h q)) := by sorry

theorem recoverGate_print (hw : Fast W) (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, mapRoom (L q) ≤ W q) :
    Uniform parameters W (fun q => recoverGate (hk q) (h q)) := by sorry

def actualMap (hk : 0 < k) (h : mapRoom k ≤ N) := replacePath h (extendGate hk h) (recoverGate hk h)

theorem actualMap_pass (hk : 0 < k) (h : mapRoom k ≤ N)
    (hi : inputCount k ≤ N) (ho : after k ≤ N) :
    MapPass k hi ho (actualMap hk h) := by sorry

theorem actualMap_print (hw : Fast W) (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, mapRoom (L q) ≤ W q) :
    Uniform parameters W (fun q => actualMap (hk q) (h q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Adder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A full adder on three wires using nine NAND instructions -/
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

def sumBody (n a b c i : ℕ) : Step :=
  if i = 0 then nand a b else
  if i = 1 then nand a n else
  if i = 2 then nand b n else
  if i = 3 then nand (n+1) (n+2) else
  if i = 4 then nand (n+3) c else
  if i = 5 then nand (n+3) (n+4) else
  if i = 6 then nand c (n+4) else
  if i = 7 then nand (n+5) (n+6) else
  nand n (n+4)

theorem sumBody_safe (ha : a < n) (hb : b < n) (hc : c < n) :
    Live n 9 (sumBody n a b c) := by sorry

theorem sumBody_run (h : Runs n 9 (sumBody n a b c) v) :
    v (n+7) = (v a ^^ (v b ^^ v c)) ∧
    v (n+8) = Bool.atLeastTwo (v a) (v b) (v c) := by sorry

theorem sumBody_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => sumBody (l q) (e q) (f q) (g q) (i q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Plus
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The ripple-carry adder computes modular addition in every width -/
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

variable {x y : BitVec w}
def Stores (v : ℕ → Bool) (X : ℕ → ℕ) (x : BitVec w) :=
  ∀ j < w, v (X j) = x.getLsbD j

theorem stores_code : Stores v X x ↔ Reads v X (code x) := by sorry

theorem stores_nat : Stores v X x ↔ Encodes v w X x.toNat := by sorry

def sumFee (w : ℕ) := 1+9*w
def sumRows (n : ℕ) (X Y : ℕ → ℕ) :=
  concatAt 1 (fun _ => fixedStep false)
    (tile 9 (fun i => sumBody (n+1+9*i) (X i) (Y i) (n+9*i)))
def sumWord (n i : ℕ) := n+1+9*i+7

theorem sum_safe (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (sumFee w) (sumRows n X Y) := by sorry

theorem sum_before (n w : ℕ) : Accepts (n+sumFee w) w (sumWord n) := by sorry

theorem sum_run (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (sumFee w) (sumRows n X Y) v) :
    Stores v (sumWord n) (x+y) := by sorry

theorem sumFee_fast (he : Fast e) :
    Fast (fun q => sumFee (e q)) := by sorry

theorem sumWord_fast (hl : Fast l) : TableBits (fun q => sumWord (l q)) := by sorry

theorem sumRows_fast (hl : Fast l) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => sumRows (l q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Uniform unsigned and signed extension, extraction and shifts without additional gates -/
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

variable {x y : BitVec w}
def zeroHigh (z w : ℕ) (X : ℕ → ℕ) (j : ℕ) := if j < w then X j else z
def signHigh (w : ℕ) (X : ℕ → ℕ) (j : ℕ) := if j < w then X j else X (w-1)
def shifted (z a : ℕ) (X : ℕ → ℕ) := joinAt a (fun _ => z) X
def powerWord (z a j : ℕ) := if j = a then z+1 else z

theorem const_stores (hz : FixedPair v z) (a w : ℕ) :
    Stores v (fixedWord z a) (BitVec.ofNat w a) := by sorry

theorem zero_stores (hz : FixedPair v z) (w : ℕ) : Stores v (fun _ => z) (0 : BitVec w) := by sorry

theorem power_safe (hz : z+2 ≤ n) (a d : ℕ) : Accepts n d (powerWord z a) := by sorry

theorem power_stores (hz : FixedPair v z) (a w : ℕ) :
    Stores v (powerWord z a) (BitVec.ofNat w (2^a)) := by sorry

theorem zeroHigh_safe (hz : z < n) (hx : Accepts n w X) (d : ℕ) :
    Accepts n d (zeroHigh z w X) := by sorry

theorem zeroHigh_stores (hz : FixedPair v z) (hx : Stores v X x) (d : ℕ) :
    Stores v (zeroHigh z w X) (x.setWidth d) := by sorry

theorem signHigh_safe (hw : 0 < w) (hx : Accepts n w X) (d : ℕ) :
    Accepts n d (signHigh w X) := by sorry

theorem signHigh_stores (hw : 0 < w) (hx : Stores v X x) (d : ℕ) :
    Stores v (signHigh w X) (x.signExtend d) := by sorry

theorem shifted_safe (hz : z < n) (hx : Accepts n w X) (a : ℕ) :
    Accepts n w (shifted z a X) := by sorry

theorem shifted_stores (hz : FixedPair v z) (hx : Stores v X x) (a : ℕ) :
    Stores v (shifted z a X) (x <<< a) := by sorry

theorem beyond_safe (hx : Accepts n w X) (h : a+d ≤ w) : Accepts n d (beyond a X) := by sorry

theorem beyond_stores (hx : Stores v X x) (h : a+d ≤ w) :
    Stores v (beyond a X) (x.extractLsb' a d) := by sorry

theorem move_stores (h : Runs n (4*w) (moveRows n c X Y) v) (hx : Stores v X x) (hy : Stores v Y y) :
    Stores v (moved n) (if v c then x else y) := by sorry

theorem zeroHigh_fast (hl : Fast l) (he : Fast e) (hs : TableBits S) :
    TableBits (fun q => zeroHigh (l q) (e q) (S q)) := by sorry

theorem signHigh_fast (he : Fast e) (hs : TableBits S) :
    TableBits (fun q => signHigh (e q) (S q)) := by sorry

theorem shifted_fast (hl : Fast l) (he : Fast e) (hs : TableBits S) :
    TableBits (fun q => shifted (l q) (e q) (S q)) := by sorry

theorem powerWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => powerWord (l q) (e q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The middle phase test on three registers. A pair of ripple sums and
unsigned comparisons feed a single four-NAND selector. The side bit is
known to the printer, so it selects the data wire for the last selector. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open A2TM EffectiveLibraryBits SmallUniform

def stepCount (w : ℕ) := sumFee w + (1+7*w)
def stepOut (n w : ℕ) := n+sumFee w+7*w

def wideRows (n z w : ℕ) (L H : ℕ → ℕ) :=
  concatAt (sumFee w) (sumRows n L (powerWord z 0))
    (compareRows (n+sumFee w) (sumWord n) H)

def midRows (n z w : ℕ) (X L H : ℕ → ℕ) :=
  concatAt (sumFee w) (sumRows n L H)
    (compareRows (n+sumFee w) X (beyond 1 (zeroHigh z w (sumWord n))))

def flagCount (w : ℕ) := stepCount w + (stepCount w + 4)
def flagOut (n w : ℕ) := n+stepCount w+stepCount w+3
def flagRows (n z w : ℕ) (a : Bool) (X L H : ℕ → ℕ) :=
  concatAt (stepCount w) (wideRows n z w L H)
    (concatAt (stepCount w) (midRows (n+stepCount w) z w X L H)
      (selectBody (n+stepCount w+stepCount w) z
        (if a then stepOut n w else z) (stepOut (n+stepCount w) w)))

section
variable {n z w : ℕ} {X L H : ℕ → ℕ} {v : ℕ → Bool} {x l h : BitVec w} {a : Bool}

theorem wide_safe (hz : z+2 ≤ n) (hl : Accepts n w L) (hh : Accepts n w H) :
    Live n (stepCount w) (wideRows n z w L H) := by sorry

theorem mid_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hl : Accepts n w L)
    (hh : Accepts n w H) : Live n (stepCount w) (midRows n z w X L H) := by sorry

theorem step_before (n w : ℕ) : stepOut n w < n+stepCount w := by sorry

theorem flag_before (n w : ℕ) : flagOut n w < n+flagCount w := by sorry

theorem flag_exact (w : ℕ) : flagCount w = 32*w+8 := by sorry

theorem flag_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hl : Accepts n w L)
    (hh : Accepts n w H) (a : Bool) :
    Live n (flagCount w) (flagRows n z w a X L H) := by sorry

theorem wide_run (hz : FixedPair v z) (hl : Stores v L l) (hh : Stores v H h)
    (hr : Runs n (stepCount w) (wideRows n z w L H) v) :
    v (stepOut n w) = (l+1).ult h := by sorry

theorem half_run (hz : FixedPair v z) (hx : Stores v X x) :
    Stores v (beyond 1 (zeroHigh z w X)) (x >>> 1) := by sorry

theorem mid_run (hz : FixedPair v z) (hx : Stores v X x) (hl : Stores v L l)
    (hh : Stores v H h) (hr : Runs n (stepCount w) (midRows n z w X L H) v) :
    v (stepOut n w) = x.ult ((l+h) >>> 1) := by sorry

theorem flag_run (hz : FixedPair v z) (hx : Stores v X x) (hl : Stores v L l)
    (hh : Stores v H h) (hr : Runs n (flagCount w) (flagRows n z w a X L H) v) :
    v (flagOut n w) = InteractionLayerWire.flagAt a w (x,l,h) := by sorry

end

section
variable {n z w : ℕ → ℕ} {X L H : ℕ → ℕ → ℕ} {a : ℕ → Bool}

theorem stepCount_fast (hw : Fast w) : Fast (fun q => stepCount (w q)) := by sorry

theorem stepOut_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => stepOut (n q) (w q)) := by sorry

theorem wideRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w)
    (hl : TableBits L) (hh : TableBits H) :
    TableRows (fun q => wideRows (n q) (z q) (w q) (L q) (H q)) := by sorry

theorem midRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hx : TableBits X)
    (hl : TableBits L) (hh : TableBits H) :
    TableRows (fun q => midRows (n q) (z q) (w q) (X q) (L q) (H q)) := by sorry

theorem flagCount_fast (hw : Fast w) : Fast (fun q => flagCount (w q)) := by sorry

theorem flagOut_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => flagOut (n q) (w q)) := by sorry

theorem flagRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (ha : Fast a)
    (hx : TableBits X) (hl : TableBits L) (hh : TableBits H) :
    TableRows (fun q => flagRows (n q) (z q) (w q) (a q) (X q) (L q) (H q)) := by sorry

end
end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Edges
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The forward and backward scans share every adjacent comparison.
At the beginning of each traversal the cut wire is the existing true
constant. Both polarities of the site flag are then available to the
two side counters. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits
open EffectiveLibraryBinary (nat_sub)
open QueryScan (here perm)

def edgeCount (m a : ℕ) := (1+7*a+1)*m
def edgeBase (n a i : ℕ) := n + (1+7*a+1)*i
def edgeCut (n z a i : ℕ) := if i=0 then z+1 else edgeBase n a i + 7*a
def backCut (n z m a i : ℕ) := if i=0 then z+1 else edgeCut n z a (m-i)
def flipSide (n a i : ℕ) := edgeBase n a i + (1+7*a)
def edgeRows (n a : ℕ) (K : DataBank) (X : ℕ → ℕ) :=
  tile (1+7*a+1) (fun i =>
    concatAt (1+7*a) (compareRows (edgeBase n a i) (K (i-1)) (K i))
      (fun _ => nand (X i) (X i)))

section
variable {n m z a : ℕ} {v : ℕ → Bool} {K : DataBank} {X : ℕ → ℕ}

theorem edge_safe (hk : Available n m a K) (hx : ∀ i < m, X i < n) :
    Live n (edgeCount m a) (edgeRows n a K X) := by sorry

theorem edge_before (hz : z+2 ≤ n) (m a : ℕ) :
    (∀ i < m, edgeCut n z a i < n+edgeCount m a) ∧
    (∀ i < m, backCut n z m a i < n+edgeCount m a) ∧
    (∀ i < m, flipSide n a i < n+edgeCount m a) := by sorry

theorem edge_run (q : QueryScan.Input m a) (hz : FixedPair v z)
    (hk : ∀ i : Fin m, Encodes v a (K i.val) (here q i).val)
    (hx : ∀ i : Fin m, v (X i.val) = (q (perm q i)).2)
    (h : Runs n (edgeCount m a) (edgeRows n a K X) v) :
    v (edgeCut n z a 0) = true ∧ v (backCut n z m a 0) = true ∧
    (∀ i j : Fin m, i.val+1 = j.val →
      v (edgeCut n z a j.val) = decide (here q i < here q j)) ∧
    (∀ i j : Fin m, i.val+1 = j.val →
      v (backCut n z m a j.val) = decide (here q j.rev < here q i.rev)) ∧
    (∀ i : Fin m, v (flipSide n a i.val) = !(q (perm q i)).2) := by sorry

end

section
variable {n z m a i : ℕ → ℕ} {K : ℕ → DataBank} {X : ℕ → ℕ → ℕ}

theorem edgeCount_fast (hm : Fast m) (ha : Fast a) :
    Fast (fun q => edgeCount (m q) (a q)) := by sorry

theorem edgeBase_fast (hn : Fast n) (ha : Fast a) (hi : Fast i) :
    Fast (fun q => edgeBase (n q) (a q) (i q)) := by sorry

theorem edgeCut_fast (hn : Fast n) (hz : Fast z) (ha : Fast a) :
    TableBits (fun q => edgeCut (n q) (z q) (a q)) := by sorry

theorem backCut_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (ha : Fast a) :
    TableBits (fun q => backCut (n q) (z q) (m q) (a q)) := by sorry

theorem flipSide_fast (hn : Fast n) (ha : Fast a) :
    TableBits (fun q => flipSide (n q) (a q)) := by sorry

theorem edgeRows_fast (hn : Fast n) (ha : Fast a) (hk : BinaryBank K) (hx : TableBits X) :
    TableRows (fun q => edgeRows (n q) (a q) (K q) (X q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Mark
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The final per-site marking circuit reuses the comparison made by
the maximum to select the anchor. Equality with the side bit is parity
with a true carry-in. The pair and side wires pass through unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits
open QueryScan (bits pair pos len before freq anchor marks)
open BitCircuit (code)

def markCount (w : ℕ) := countPair w + (4*w+9)

def markRows (n z w X : ℕ) (L R F G : ℕ → ℕ) :=
  concatAt (countPair w) (pairRows n w false F G)
    (concatAt (4*w) (moveRows (n+countPair w) X R L)
      (sumBody (n+countPair w+4*w) X (n+7*w) (z+1)))

def markWord (n w X : ℕ) (P : ℕ → ℕ) :=
  joinAt w P (joinAt 1 (fun _ => X) (joinAt w (moved (n+countPair w))
    (joinAt w (pairResult n w) (fun _ => n+countPair w+4*w+7))))

theorem mark_count (w : ℕ) : markCount w = 15*w + 10 := by sorry

theorem mark_bound (w : ℕ) : markCount w ≤ 100*(w+1) := by sorry

section
variable {n z w X m a : ℕ} {v : ℕ → Bool} {P L R F G : ℕ → ℕ}

theorem mark_safe (hz : z+2 ≤ n) (hx : X < n) (hl : Accepts n w L)
    (hr : Accepts n w R) (hf : Accepts n w F) (hg : Accepts n w G) :
    Live n (markCount w) (markRows n z w X L R F G) := by sorry

theorem mark_before (hx : X < n) (hp : Accepts n w P) :
    Accepts (n+markCount w) (w+(1+(w+(w+1)))) (markWord n w X P) := by sorry

theorem mark_index {i : ℕ} (hi : i ≤ 2*m) (hp : Encodes v (bits m) P i) :
    Reads v P (code (Capacity.idx m i)) := by sorry

theorem mark_run (q : QueryScan.Input m a) (i : Fin m) (hz : FixedPair v z)
    (hx : v X = (q i).2) (hp : Encodes v (bits m) P (pair q i).val)
    (hl : Encodes v (bits m) L (before q i false)) (hr : Encodes v (bits m) R (before q i true))
    (hf : Encodes v (bits m) F (freq q i false)) (hg : Encodes v (bits m) G (freq q i true))
    (h : Runs n (markCount (bits m)) (markRows n z (bits m) X L R F G) v) :
    Reads v (markWord n (bits m) X P) (code (marks q i)) := by sorry

end

section
variable {n z w X : ℕ → ℕ} {P L R F G : ℕ → ℕ → ℕ}

theorem markCount_fast (hw : Fast w) : Fast (fun q => markCount (w q)) := by sorry

set_option maxHeartbeats 1200000 in
theorem markWord_fast (hn : Fast n) (hw : Fast w) (hx : Fast X) (hp : TableBits P) :
    TableBits (fun q => markWord (n q) (w q) (X q) (P q)) := by sorry

theorem markRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hx : Fast X)
    (hl : TableBits L) (hr : TableBits R) (hf : TableBits F) (hg : TableBits G) :
    TableRows (fun q => markRows (n q) (z q) (w q) (X q) (L q) (R q) (F q) (G q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Stage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One flat bisection stage for Lemma 6.1. The midpoint is obtained by
rewiring a ripple sum, and a single unsigned comparison controls both
endpoint transfers. The target letter remains on its original wires. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits EffectiveLibraryTime

def stageCount (w : ℕ) := sumFee w + ((1+7*w) + (4*w + 4*w))
def cmpStart (n w : ℕ) := n + sumFee w
def lowerStart (n w : ℕ) := cmpStart n w + (1+7*w)
def upperStart (n w : ℕ) := lowerStart n w + 4*w
def midWord (n z w : ℕ) := beyond 1 (zeroHigh z w (sumWord n))
def stageRows (n z w : ℕ) (X L U : ℕ → ℕ) :=
  let m := midWord n z w
  let c := cmpStart n w + 7*w
  concatAt (sumFee w) (sumRows n L U)
    (concatAt (1+7*w) (compareRows (cmpStart n w) X m)
      (concatAt (4*w) (moveRows (lowerStart n w) c L m)
        (moveRows (upperStart n w) c m U)))

theorem stage_count (w : ℕ) : stageCount w = 24*w+2 := by sorry

theorem stage_bound (w : ℕ) : stageCount w ≤ QueryKey.stageFee w := by sorry

theorem stage_lower_before (n w : ℕ) :
    Accepts (n+stageCount w) w (moved (lowerStart n w)) := by sorry

theorem stage_upper_before (n w : ℕ) :
    Accepts (n+stageCount w) w (moved (upperStart n w)) := by sorry

section
variable {n z w : ℕ} {X L U : ℕ → ℕ} {v : ℕ → Bool} {x l u : BitVec w}

theorem mid_stores (hz : FixedPair v z) (hs : Stores v (sumWord n) x) :
    Stores v (midWord n z w) (x >>> 1) := by sorry

theorem stage_safe (hz : z < n) (hx : Accepts n w X) (hl : Accepts n w L)
    (hu : Accepts n w U) : Live n (stageCount w) (stageRows n z w X L U) := by sorry

theorem stage_run (hz : FixedPair v z) (hx : Stores v X x) (hl : Stores v L l)
    (hu : Stores v U u) (h : Runs n (stageCount w) (stageRows n z w X L U) v) :
    Stores v (moved (lowerStart n w)) (QueryKey.step w (x,l,u)).2.1 ∧
    Stores v (moved (upperStart n w)) (QueryKey.step w (x,l,u)).2.2 := by sorry

end

section
variable {n z w : ℕ → ℕ} {X L U : ℕ → ℕ → ℕ}

theorem stageCount_fast (hw : Fast w) : Fast (fun q => stageCount (w q)) := by sorry

theorem lowerStart_fast (hn : Fast n) (hw : Fast w) :
    Fast (fun q => lowerStart (n q) (w q)) := by sorry

theorem upperStart_fast (hn : Fast n) (hw : Fast w) :
    Fast (fun q => upperStart (n q) (w q)) := by sorry

theorem stageRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w)
    (hx : TableBits X) (hl : TableBits L) (hu : TableBits U) :
    TableRows (fun q => stageRows (n q) (z q) (w q) (X q) (L q) (U q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Multiply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Schoolbook modular multiplication with the shared prefix sum addresses -/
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

variable {x y : BitVec w}
def mulStep (w : ℕ) := 4*w+sumFee w
def mulFee (w : ℕ) := mulStep w*(w+1)
def mulBase (n w i : ℕ) := n+mulStep w*i
def mulPart (n w i : ℕ) := sumWord (mulBase n w i+4*w)
def mulWord (n w : ℕ) := mulPart n w w
def mulPrior (n z w i : ℕ) := if i = 0 then (fun _ => z) else mulPart n w (i-1)
def mulLayer (n z w : ℕ) (X Y : ℕ → ℕ) (i : ℕ) :=
  concatAt (4*w)
    (moveRows (mulBase n w i) (zeroHigh z w Y i) (shifted z i X) (fun _ => z))
    (sumRows (mulBase n w i+4*w) (mulPrior n z w i) (moved (mulBase n w i)))
def mulRows (n z w : ℕ) (X Y : ℕ → ℕ) := tile (mulStep w) (mulLayer n z w X Y)

theorem mulBase_next (n w i : ℕ) :
    mulBase n w (i+1) = mulBase n w i+4*w+sumFee w := by sorry

theorem mulPart_before (n w i : ℕ) : Accepts (mulBase n w (i+1)) w (mulPart n w i) := by sorry

theorem mul_before (n w : ℕ) : Accepts (n+mulFee w) w (mulWord n w) := by sorry

theorem mulPrior_before (hz : z < n) (w i : ℕ) : Accepts (mulBase n w i) w (mulPrior n z w i) := by sorry

theorem mul_safe (hz : z < n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (mulFee w) (mulRows n z w X Y) := by sorry

theorem mulPart_run (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (mulFee w) (mulRows n z w X Y) v) (i : ℕ) (hi : i ≤ w) :
    Stores v (mulPart n w i) (x.mulRec y i) := by sorry

theorem mul_run (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (mulFee w) (mulRows n z w X Y) v) :
    Stores v (mulWord n w) (x*y) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Window
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform computation of the dynamic bisection window of Lemma 6.1.
The input and the two constant wires are read-only. The stage index is
obtained by binary division of the requested row number. No historical
list of endpoints or table of letters is supplied to the printer. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits EffectiveLibraryTime
open EffectiveLibraryBinary (nat_sub)
open QueryKey (bits registers)

def windowCount (d k : ℕ) := stageCount (bits d) * k
def windowBase (n d k : ℕ) := n + windowCount d k
def lowerWord (n z d k : ℕ) :=
  if k = 0 then fixedWord z 0 else moved (lowerStart (windowBase n d (k-1)) (bits d))
def upperWord (n z d k : ℕ) :=
  if k = 0 then fixedWord z d else moved (upperStart (windowBase n d (k-1)) (bits d))
def windowRows (n z d : ℕ) (X : ℕ → ℕ) :=
  tile (stageCount (bits d)) (fun j =>
    stageRows (windowBase n d j) z (bits d) X (lowerWord n z d j) (upperWord n z d j))

theorem window_count (d k : ℕ) : windowCount d k = (24*bits d+2)*k := by sorry

theorem window_bound (d k : ℕ) : windowCount d k ≤ QueryKey.tableFee d k := by sorry

section
variable {n z d k : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool}

theorem lower_before (hz : z+2 ≤ n) (d k : ℕ) :
    Accepts (n+windowCount d k) (bits d) (lowerWord n z d k) := by sorry

theorem upper_before (hz : z+2 ≤ n) (d k : ℕ) :
    Accepts (n+windowCount d k) (bits d) (upperWord n z d k) := by sorry

theorem window_safe (hz : z+2 ≤ n) (hx : Accepts n (bits d) X) (k : ℕ) :
    Live n (windowCount d k) (windowRows n z d X) := by sorry

theorem run_next (w k : ℕ) (s : QueryKey.Reg w) :
    QueryKey.run w (k+1) s = QueryKey.step w (QueryKey.run w k s) := by sorry

theorem registers_next (k : ℕ) (j : Fin d) :
    registers (k+1) j = QueryKey.step (bits d) (registers k j) := by sorry

theorem window_run_prefix {j : Fin d} (hz : FixedPair v z)
    (hx : Stores v X (BitVec.ofNat (bits d) j.val))
    (h : Runs n (windowCount d k) (windowRows n z d X) v) (i : ℕ) (hi : i ≤ k) :
    Stores v (lowerWord n z d i) (registers i j).2.1 ∧
    Stores v (upperWord n z d i) (registers i j).2.2 := by sorry

theorem window_run {j : Fin d} (hz : FixedPair v z)
    (hx : Stores v X (BitVec.ofNat (bits d) j.val))
    (h : Runs n (windowCount d k) (windowRows n z d X) v) :
    Stores v (lowerWord n z d k) (registers k j).2.1 ∧
    Stores v (upperWord n z d k) (registers k j).2.2 := by sorry

end

section
variable {n z d k : ℕ → ℕ} {X : ℕ → ℕ → ℕ}

theorem clog_fast : Fast (Nat.clog 2) := by sorry

theorem bits_fast (hd : Fast d) : Fast (fun q => bits (d q)) := by sorry

theorem windowCount_fast (hd : Fast d) (hk : Fast k) :
    Fast (fun q => windowCount (d q) (k q)) := by sorry

theorem windowBase_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => windowBase (n q) (d q) (k q)) := by sorry

theorem lowerWord_fast (hn : Fast n) (hz : Fast z) (hd : Fast d) (hk : Fast k) :
    TableBits (fun q => lowerWord (n q) (z q) (d q) (k q)) := by sorry

theorem upperWord_fast (hn : Fast n) (hz : Fast z) (hd : Fast d) (hk : Fast k) :
    TableBits (fun q => upperWord (n q) (z q) (d q) (k q)) := by sorry

theorem windowRows_fast (hn : Fast n) (hz : Fast z) (hd : Fast d) (hx : TableBits X) :
    TableRows (fun q => windowRows (n q) (z q) (d q) (X q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Multiply TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Random address generation for the modular multiplier -/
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

theorem mulStep_fast (he : Fast e) : Fast (fun q => mulStep (e q)) := by sorry

theorem mulFee_fast (he : Fast e) : Fast (fun q => mulFee (e q)) := by sorry

theorem mulBase_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => mulBase (l q) (e q) (i q)) := by sorry

theorem mulPart_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => mulPart (l q) (e q) (i q)) := by sorry

theorem mulWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => mulWord (l q) (e q)) := by sorry

theorem mulPrior_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => mulPrior (l q) (f q) (e q) (i q)) := by sorry

theorem mulLayer_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) (hi : Fast i) :
    TableRows (fun q => mulLayer (l q) (f q) (e q) (S q) (T q) (i q)) := by sorry

theorem mulRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => mulRows (l q) (f q) (e q) (S q) (T q)) := by sorry

theorem mulFee_bound (w : ℕ) : mulFee w ≤ 16*(w+1)^3 := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Full
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Concatenating bisection and the phase test. The alphabet word is
read from an arbitrary field in a larger register. Both constant bits
are manufactured at the head of the NAND list. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open A2TM EffectiveLibraryBits SmallUniform
open QueryKey (bits registers)
open InteractionLayerWindow

def fullCount (d k : ℕ) := windowCount d k + flagCount (bits d)
def fullOut (n d k : ℕ) := flagOut (n+windowCount d k) (bits d)
def fullRows (n z d k : ℕ) (a : Bool) (X : ℕ → ℕ) :=
  concatAt (windowCount d k) (windowRows n z d X)
    (flagRows (n+windowCount d k) z (bits d) a X (lowerWord n z d k) (upperWord n z d k))

def letter (n d : ℕ) (X : ℕ → ℕ) := zeroHigh n (Nat.clog 2 d) X
def count (d k : ℕ) := 2 + fullCount d k
def output (n d k : ℕ) := fullOut (n+2) d k
def rows (n d k : ℕ) (a : Bool) (X : ℕ → ℕ) :=
  concatAt 2 firstPair (fullRows (n+2) n d k a (letter n d X))

section
variable {n z d k : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool} {a : Bool} {j : Fin d}

theorem full_before (n d k : ℕ) : fullOut n d k < n+fullCount d k := by sorry

theorem full_safe (hz : z+2 ≤ n) (hx : Accepts n (bits d) X) (k : ℕ) (a : Bool) :
    Live n (fullCount d k) (fullRows n z d k a X) := by sorry

theorem full_run (hz : FixedPair v z) (hx : Stores v X (BitVec.ofNat (bits d) j.val))
    (hr : Runs n (fullCount d k) (fullRows n z d k a X) v) :
    v (fullOut n d k) = InteractionLayerWire.flagAt a (bits d) (registers k j) := by sorry

theorem letter_safe (hu : Accepts n (Nat.clog 2 d) X) :
    Accepts (n+2) (bits d) (letter n d X) := by sorry

theorem letter_stores (hz : FixedPair v n) (hx : Encodes v (Nat.clog 2 d) X j.val) :
    Stores v (letter n d X) (BitVec.ofNat (bits d) j.val) := by sorry

theorem before (n d k : ℕ) : output n d k < n+count d k := by sorry

theorem safe (hu : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Bool) :
    Live n (count d k) (rows n d k a X) := by sorry

theorem result (hx : Encodes v (Nat.clog 2 d) X j.val)
    (hr : Runs n (count d k) (rows n d k a X) v) :
    v (output n d k) = InteractionLayerWire.flagAt a (bits d) (registers k j) := by sorry

theorem count_exact (d k : ℕ) :
    count d k = (24*bits d+2)*k + 32*bits d + 10 := by sorry

theorem count_rate (hk : k ≤ Nat.clog 2 d) :
    count d k ≤ InteractionLayerWire.phaseRate d := by sorry

end

section
variable {n z d k : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {a : ℕ → Bool}

theorem fullCount_fast (hd : Fast d) (hk : Fast k) :
    Fast (fun q => fullCount (d q) (k q)) := by sorry

theorem fullOut_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => fullOut (n q) (d q) (k q)) := by sorry

theorem fullRows_fast (hn : Fast n) (hz : Fast z) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hx : TableBits X) :
    TableRows (fun q => fullRows (n q) (z q) (d q) (k q) (a q) (X q)) := by sorry

theorem letter_fast (hn : Fast n) (hd : Fast d) (hx : TableBits X) :
    TableBits (fun q => letter (n q) (d q) (X q)) := by sorry

theorem count_fast (hd : Fast d) (hk : Fast k) : Fast (fun q => count (d q) (k q)) := by sorry

theorem output_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => output (n q) (d q) (k q)) := by sorry

theorem rows_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast a) (hx : TableBits X) :
    TableRows (fun q => rows (n q) (d q) (k q) (a q) (X q)) := by sorry

end
end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Mux
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common inverted control saves one NAND per key bit after the first.
In particular the identifier can be wider than the two endpoints, without
needing any relation between the alphabet and site counts. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits Model

def muxBit (n c d x y i : ℕ) : Step :=
  if i = 0 then nand c x else if i = 1 then nand d y else nand n (n+1)

def muxRows (n c : ℕ) (X Y : ℕ → ℕ) :=
  concatAt 1 (fun _ => nand c c)
    (tile 3 (fun j => muxBit (n+1+3*j) c n (X j) (Y j)))
def muxWord (n j : ℕ) := n+1+3*j+2

section
variable {n c d x y w : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}

theorem muxBit_safe (hc : c < n) (hd : d < n) (hx : x < n) (hy : y < n) :
    Live n 3 (muxBit n c d x y) := by sorry

theorem muxBit_run (hd : v d = !(v c && v c)) (h : Runs n 3 (muxBit n c d x y) v) :
    v (n+2) = if v c then v x else v y := by sorry

theorem mux_safe (hc : c < n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (1+3*w) (muxRows n c X Y) := by sorry

theorem mux_before (n w : ℕ) : Accepts (n+(1+3*w)) w (muxWord n) := by sorry

theorem mux_run {a b : Bits w} (hx : Reads v X a) (hy : Reads v Y b)
    (h : Runs n (1+3*w) (muxRows n c X Y) v) :
    Reads v (muxWord n) (if v c then a else b) := by sorry

end

section
variable {n c d x y i : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ}

theorem muxBit_fast (hn : Fast n) (hc : Fast c) (hd : Fast d) (hx : Fast x) (hy : Fast y)
    (hi : Fast i) : Fast (fun q => muxBit (n q) (c q) (d q) (x q) (y q) (i q)) := by sorry

theorem muxWord_fast (hn : Fast n) : TableBits (fun q => muxWord (n q)) := by sorry

theorem muxRows_fast (hn : Fast n) (hc : Fast c) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => muxRows (n q) (c q) (X q) (Y q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Restore
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Invert the key permutation by sorting each complete mark on the
original site number. Only the low payload field is exposed as output. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits
open BitCircuit (code width)
open QueryScan (Mark)
open SmallValid (bits)
variable {n m : ℕ} {J Y : DataBank} {v : ℕ → Bool}

def markWidth (m : ℕ) :=
  QueryScan.bits m + (1+(QueryScan.bits m+(QueryScan.bits m+1)))

theorem mark_width (m : ℕ) : width (Mark m) = markWidth m := by sorry

def restoreRows (n m : ℕ) (J Y : DataBank) :=
  stableRows n m (bits (m+1)) (markWidth m) J Y
def restoreBank (n m : ℕ) (J Y : DataBank) :=
  stableBank n m (bits (m+1)) (markWidth m) J Y
def restoreCount (m : ℕ) := stableCost m (bits (m+1)) (markWidth m)

theorem restore_safe (hj : Available n m (bits (m+1)) J)
    (hy : Available n m (markWidth m) Y) :
    Live n (restoreCount m) (restoreRows n m J Y) := by sorry

theorem restore_before (hj : Available n m (bits (m+1)) J)
    (hy : Available n m (markWidth m) Y) :
    Available (n+restoreCount m) m (markWidth m) (restoreBank n m J Y) := by sorry

theorem mark_bit (z : Mark m) (i : Fin (width (Mark m))) :
    (RectMark.addr z).val.testBit i.val = code z i := by sorry

theorem mark_reads {z : Mark m} {X : ℕ → ℕ} :
    Reads v X (code z) ↔ Encodes v (markWidth m) X (RectMark.addr z).val := by sorry

def originalRecords (σ : Equiv.Perm (Fin m)) (z : Fin m → Mark m) :
    RoutingRecord.Data (bits (m+1)) (markWidth m) m :=
  fun i => (⟨(σ i).val, (σ i).isLt.trans_le
    ((Nat.le_succ m).trans (Nat.le_pow_clog (by decide) (m+1)))⟩, RectMark.addr (z (σ i)))

theorem original_sorted (σ : Equiv.Perm (Fin m)) (z : Fin m → Mark m) :
    SortedBy (originalRecords σ z) σ.symm := by sorry

theorem restore_run (σ : Equiv.Perm (Fin m)) (z : Fin m → Mark m)
    (hj : ∀ i : Fin m, Encodes v (bits (m+1)) (J i.val) (σ i).val)
    (hy : ∀ i : Fin m, Reads v (Y i.val) (code (z (σ i))))
    (hr : Runs n (restoreCount m) (restoreRows n m J Y) v) (i : Fin m) :
    Reads v (restoreBank n m J Y i.val) (code (z i)) := by sorry

theorem restore_bound (hm : 1 < m) :
    restoreCount m ≤ 2 + m * (2 * (1+11*(packedSize (bits (m+1)) (markWidth m) m+1))*bits m^2) := by sorry

section
variable {n m : ℕ → ℕ} {J Y : ℕ → DataBank}

theorem markWidth_fast (hm : Fast m) : Fast (fun q => markWidth (m q)) := by sorry

theorem restoreCount_fast (hm : Fast m) : Fast (fun q => restoreCount (m q)) := by sorry

theorem restoreRows_fast (hn : Fast n) (hm : Fast m) (hj : BinaryBank J) (hy : BinaryBank Y) :
    TableRows (fun q => restoreRows (n q) (m q) (J q) (Y q)) := by sorry

theorem restoreBank_fast (hn : Fast n) (hm : Fast m) (hj : BinaryBank J) (hy : BinaryBank Y) :
    BinaryBank (fun q => restoreBank (n q) (m q) (J q) (Y q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Static
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A binary representation of the static site fields of a layer.
Division is clamped at the binary input length, including for out-of-range
requests made by the total machine. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (bits_small)
open SmallCycleControl (bits)

def packSites (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m+1, f => f 0 + 2^w * packSites w m (fun i => f (i+1))

def atSite (w P i : ℕ) := P / 2^(w*i) % 2^w

theorem at_packed {w m : ℕ} {f : ℕ → ℕ} (h : ∀ i < m, f i < 2^w)
    (i : ℕ) (hi : i < m) : atSite w (packSites w m f) i = f i := by sorry

theorem pack_bound {w m : ℕ} {f : ℕ → ℕ} (h : ∀ i < m, f i < 2^w) :
    packSites w m f < 2^(w*m) := by sorry

def siteID (m P : ℕ) := atSite (bits m) P
def siteBool (P i : ℕ) := decide (atSite 1 P i = 1)

section
variable {S : Type} [Fintype S] [DecidableEq S] {m d : ℕ}

def siteList (e : Fin m ≃ S) (r : QueryKey.Layer S d) (i : ℕ) :=
  if h : i < m then (QueryKey.index e (QueryKey.arms r (e ⟨i,h⟩))).val else 0

def boolList (e : Fin m ≃ S) (F : S → Bool) (i : ℕ) :=
  if h : i < m then (F (e ⟨i,h⟩)).toNat else 0

def siteCode (e : Fin m ≃ S) (r : QueryKey.Layer S d) :=
  packSites (bits m) m (siteList e r)

def boolCode (e : Fin m ≃ S) (F : S → Bool) :=
  packSites 1 m (boolList e F)

theorem siteList_lt (e : Fin m ≃ S) (r : QueryKey.Layer S d) :
    ∀ i < m, siteList e r i < 2^bits m := by sorry

omit [Fintype S] [DecidableEq S] in
theorem boolList_lt (e : Fin m ≃ S) (F : S → Bool) :
    ∀ i < m, boolList e F i < 2^1 := by sorry

theorem siteID_eq (e : Fin m ≃ S) (r : QueryKey.Layer S d) (i : Fin m) :
    siteID m (siteCode e r) i.val = (QueryKey.index e (QueryKey.arms r (e i))).val := by sorry

omit [Fintype S] [DecidableEq S] in
theorem siteBool_eq (e : Fin m ≃ S) (F : S → Bool) (i : Fin m) :
    siteBool (boolCode e F) i.val = F (e i) := by sorry

end

theorem div_clamp (x j : ℕ) : x / 2^j = x / 2^(min j (bits x)) := by sorry

section
variable {m w P i : ℕ → ℕ}

theorem atSite_fast (hw : Small w) (hp : Fast P) (hi : Fast i) :
    Fast (fun q => atSite (w q) (P q) (i q)) := by sorry

theorem siteID_fast (hm : Fast m) (hp : Fast P) :
    TableBits (fun q => siteID (m q) (P q)) := by sorry

theorem siteBool_fast (hp : Fast P) (hi : Fast i) :
    Fast (fun q => siteBool (P q) (i q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Minus
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Signed differences by bitwise negation and two ripple additions -/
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

variable {x y : BitVec w}
def invertRows (X : ℕ → ℕ) (i : ℕ) := nand (X i) (X i)
def diffFee (w : ℕ) := w+(sumFee w+sumFee w)
def diffWord (n w : ℕ) := sumWord (n+w+sumFee w)
def diffRows (n z w : ℕ) (X Y : ℕ → ℕ) :=
  concatAt w (invertRows Y)
    (concatAt (sumFee w) (sumRows (n+w) (fun i => n+i) (fixedWord z 1))
      (sumRows (n+w+sumFee w) X (sumWord (n+w))))

theorem invert_safe (hy : Accepts n w Y) : Live n w (invertRows Y) := by sorry

theorem invert_run (hy : Stores v Y y) (h : Runs n w (invertRows Y) v) :
    Stores v (fun i => n+i) (~~~y) := by sorry

theorem diff_before (n w : ℕ) : Accepts (n+diffFee w) w (diffWord n w) := by sorry

theorem diff_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (diffFee w) (diffRows n z w X Y) := by sorry

theorem diff_run (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (diffFee w) (diffRows n z w X Y) v) :
    Stores v (diffWord n w) (x-y) := by sorry

theorem diffFee_fast (he : Fast e) : Fast (fun q => diffFee (e q)) := by sorry

theorem diffWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => diffWord (l q) (e q)) := by sorry

theorem diffRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => diffRows (l q) (f q) (e q) (S q) (T q)) := by sorry

theorem diffFee_bound (w : ℕ) : diffFee w ≤ SmallProbability.minusPrice w := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A clean XOR oracle for the intermediate control, including the
reverse gate list. Neither the data register nor its neighbouring fields
are assumed blank. The caller supplies one addressed input letter. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open QueryKey (bits registers)
open NandCompiler (ket join zeros bits_ext join_right join_left)
open RowRecursionPrint (latched xor_run)
open DiscreteGaussianPrint (emit emit_bounds emit_uniform)

def memory (d k : ℕ) := count d k+1
abbrev scratch (d k : ℕ) := 1+memory d k
abbrev room (n d k : ℕ) := n+scratch d k
def answer {d : ℕ} (k : ℕ) (a : Bool) (j : Fin d) :=
  InteractionLayerWire.flagAt a (bits d) (registers k j)

section
variable {n d : ℕ} {X : ℕ → ℕ} {j : Fin d} {x : Bits n}

def Holds (hx : Accepts n (Nat.clog 2 d) X) (x : Bits n) (j : Fin d) :=
  ∀ i (hi : i < Nat.clog 2 d), x ⟨X i,hx i hi⟩ = j.val.testBit i

def circuit (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Bool) :
    Circuit (room n d k) :=
  emit (Nat.lt_succ_self _) (safe hx k a) (before _ _ _)

theorem circuit_length (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Bool) :
    2*count d k+1 ≤ (circuit hx k a).length ∧
      (circuit hx k a).length ≤ 12*count d k+1 := by sorry

theorem circuit_xor {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a b : Bool) :
    run (circuit hx k a) (ket (latched x b (memory d k))) =
      ket (latched x (b ^^ answer k a j) (memory d k)) := by sorry

theorem circuit_unxor {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a b : Bool) :
    run (dagger (circuit hx k a)) (ket (latched x (b ^^ answer k a j) (memory d k))) =
      ket (latched x b (memory d k)) := by sorry

theorem latched_clean (x : Bits n) (w : ℕ) :
    latched x false w = join x (zeros (1+w)) := by sorry

theorem circuit_run {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j) (k : ℕ) (a : Bool) :
    run (circuit hx k a) (ket (join x (zeros (scratch d k)))) =
      ket (latched x (answer k a j) (memory d k)) := by sorry

theorem circuit_erase {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j) (k : ℕ) (a : Bool) :
    run (dagger (circuit hx k a)) (ket (latched x (answer k a j) (memory d k))) =
      ket (join x (zeros (scratch d k))) := by sorry

end

section
variable {n d k : ℕ → ℕ} {a : ℕ → Bool} {X : ℕ → ℕ → ℕ}

theorem memory_fast (hd : Fast d) (hk : Fast k) :
    Fast (fun q => memory (d q) (k q)) := by sorry

theorem scratch_fast (hd : Fast d) (hk : Fast k) :
    Fast (fun q => scratch (d q) (k q)) := by sorry

theorem room_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => room (n q) (d q) (k q)) := by sorry

theorem circuit_print (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast a)
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q)) :
    Uniform parameters (fun q => room (n q) (d q) (k q))
      (fun q => circuit (hx q) (k q) (a q)) := by sorry

theorem erase_print (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast a)
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q)) :
    Uniform parameters (fun q => room (n q) (d q) (k q))
      (fun q => dagger (circuit (hx q) (k q) (a q))) := by sorry

end

theorem single_in (d : ℕ) : Accepts (Nat.clog 2 d) (Nat.clog 2 d) id := by sorry

theorem single_holds {d : ℕ} (j : Fin d) : Holds (single_in d) (BitCircuit.code j) j := by sorry

def single (d k : ℕ) (a : Bool) := circuit (single_in d) k a

theorem single_run {d : ℕ} (j : Fin d) (k : ℕ) (a : Bool) :
    run (single d k a) (ket (join (BitCircuit.code j) (zeros (scratch d k)))) =
      ket (latched (BitCircuit.code j) (answer k a j) (memory d k)) := by sorry

theorem single_erase {d : ℕ} (j : Fin d) (k : ℕ) (a : Bool) :
    run (dagger (single d k a)) (ket (latched (BitCircuit.code j) (answer k a j) (memory d k))) =
      ket (join (BitCircuit.code j) (zeros (scratch d k))) := by sorry

def request (d k : ℕ) (a : Bool) := Nat.pair (Nat.pair d k) a.toNat
def requestWidth (q : ℕ) :=
  room (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.1.unpair.1 q.unpair.1.unpair.2
def program (q : ℕ) : Circuit (requestWidth q) :=
  single q.unpair.1.unpair.1 q.unpair.1.unpair.2 (decide (0 < q.unpair.2))

theorem request_ok (d k : ℕ) (a : Bool) :
    (⟨requestWidth (request d k a),program (request d k a)⟩ : Σ n, Circuit n) =
      ⟨room (Nat.clog 2 d) d k,single d k a⟩ := by sorry

theorem program_print : Uniform parameters requestWidth program := by sorry

theorem program_erase_print :
    Uniform parameters requestWidth (fun q => dagger (program q)) := by sorry

end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An active request carries the static arm index and two dynamic
endpoints. An idle request carries its own site index. Every key retains
the static side bit, including when the alphabet cell is a singleton. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits BitCircuit
open QueryKey (bits keyBits)
open InteractionLayerFlag (stepCount stepOut wideRows wide_safe wide_run wideRows_fast
  step_before stepCount_fast stepOut_fast)

def rawWord (z m d a : ℕ) (u : Bool) (L U : ℕ → ℕ) :=
  joinAt (1 + Nat.clog 2 (m+1))
    (joinAt 1 (fun _ => bitAddr z u) (fixedWord z a)) (joinAt (bits d) L U)

def choiceCount (m d : ℕ) := stepCount (bits d) + (1+3*keyBits m d)
def choiceKey (n d : ℕ) := muxWord (n+stepCount (bits d))
def choiceWord (n z m d : ℕ) (b : Bool) :=
  joinAt (keyBits m d) (choiceKey n d) (fun _ => bitAddr z b)
def choiceRows (n z m d i a : ℕ) (u : Bool) (L U : ℕ → ℕ) :=
  concatAt (stepCount (bits d)) (wideRows n z (bits d) L U)
    (muxRows (n+stepCount (bits d)) (if u then stepOut n (bits d) else z)
      (rawWord z m d a true L U)
      (rawWord z m d i false (fun _ => z) (fun _ => z)))

theorem choice_count (m d : ℕ) :
    choiceCount m d = 16*bits d + 3*keyBits m d + 3 := by sorry

theorem choice_bound (m d : ℕ) : 2 + choiceCount m d ≤ QueryKey.choiceFee m d := by sorry

section
variable {n z m d : ℕ} {L U : ℕ → ℕ} {v : ℕ → Bool} {l h x : BitVec (bits d)}

theorem raw_safe (hz : z+2 ≤ n) (hl : Accepts n (bits d) L) (hh : Accepts n (bits d) U)
    (m a : ℕ) (u : Bool) : Accepts n (keyBits m d) (rawWord z m d a u L U) := by sorry

theorem raw_run (hz : FixedPair v z) (hl : Stores v L l) (hh : Stores v U h)
    (a : Fin (m+1)) (u : Bool) :
    Reads v (rawWord z m d a.val u L U) (code ((u,a),l,h)) := by sorry

theorem choice_before (hz : z+2 ≤ n) (m d : ℕ) (b : Bool) :
    Accepts (n+choiceCount m d) (keyBits m d+1) (choiceWord n z m d b) := by sorry

theorem choice_safe (hz : z+2 ≤ n) (hl : Accepts n (bits d) L) (hh : Accepts n (bits d) U)
    (m i a : ℕ) (u : Bool) : Live n (choiceCount m d) (choiceRows n z m d i a u L U) := by sorry

theorem addr_reads {A : Type} [Encoding A] {a : A} (h : Reads v L (code a)) :
    Reads v L (code (RectMark.addr a)) := by sorry

theorem choice_run (hz : FixedPair v z) (hl : Stores v L l) (hh : Stores v U h)
    (x : BitVec (bits d)) (i : Fin m) (a : Fin (m+1)) (u b : Bool)
    (hr : Runs n (choiceCount m d) (choiceRows n z m d i.val a.val u L U) v) :
    Reads v (choiceWord n z m d b)
      (code (RectMark.addr (QueryKey.selectKey (d:=d) i a u b (x,l,h)).1,
        (QueryKey.selectKey (d:=d) i a u b (x,l,h)).2)) := by sorry

end

section
variable {n z m d i a : ℕ → ℕ} {L U : ℕ → ℕ → ℕ} {u b : ℕ → Bool}

theorem keyBits_fast (hm : Fast m) (hd : Fast d) :
    Fast (fun q => keyBits (m q) (d q)) := by sorry

theorem rawWord_fast (hz : Fast z) (hm : Fast m) (hd : Fast d) (ha : Fast a)
    (hu : Fast u) (hl : TableBits L) (hh : TableBits U) :
    TableBits (fun q => rawWord (z q) (m q) (d q) (a q) (u q) (L q) (U q)) := by sorry

theorem choiceCount_fast (hm : Fast m) (hd : Fast d) :
    Fast (fun q => choiceCount (m q) (d q)) := by sorry

theorem choiceWord_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hb : Fast b) :
    TableBits (fun q => choiceWord (n q) (z q) (m q) (d q) (b q)) := by sorry

theorem choiceRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hi : Fast i) (ha : Fast a) (hu : Fast u) (hl : TableBits L) (hh : TableBits U) :
    TableRows (fun q => choiceRows (n q) (z q) (m q) (d q) (i q) (a q) (u q) (L q) (U q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Bin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At a dyadic scale u, a representative must have row ≥ its site
number and length in (u/2, u]. Read the two fields from the mark and
perform the three unsigned comparisons with fixed-address constants.
The two selectors discard either reason for rejection. -/
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits
open QueryScan (bits Mark)
open BitCircuit (code)

def lenField (w : ℕ) (A : ℕ → ℕ) := beyond w (beyond 1 (beyond w A))
def qualifying (i u : ℕ) {m : ℕ} (a : Mark m) :=
  !decide (a.1.val < i) && Primitives.inBin u a.2.2.2.1.val
def testCount (w : ℕ) := (1+7*w) + ((1+7*w) + ((1+7*w) + (4+4)))
def afterTests (n w : ℕ) := n+(1+7*w)+(1+7*w)+(1+7*w)
def testAddr (n w : ℕ) := afterTests n w+4+3

def testRows (n z w i u : ℕ) (A : ℕ → ℕ) :=
  let l := lenField w A
  let c := 1+7*w
  let t := afterTests n w
  concatAt c (compareRows n A (fixedWord z i))
    (concatAt c (compareRows (n+c) (fixedWord z (u/2)) l)
      (concatAt c (compareRows (n+c+c) (fixedWord z u) l)
        (concatAt 4 (selectBody t z (n+c+7*w) (n+c+c+7*w))
          (selectBody (t+4) z (t+3) (n+7*w)))))

section
variable {n z m i u : ℕ} {v : ℕ → Bool} {A : ℕ → ℕ}

theorem test_safe (hz : z+2 ≤ n) (ha : Accepts n (markWidth m) A) (i u : ℕ) :
    Live n (testCount (bits m)) (testRows n z (bits m) i u A) := by sorry

theorem test_before (n w : ℕ) : testAddr n w < n+testCount w := by sorry

theorem test_run (hz : FixedPair v z) (a : Mark m) (hi : i < m) (hu : u ≤ 2*m)
    (ha : Reads v A (code a))
    (hr : Runs n (testCount (bits m)) (testRows n z (bits m) i u A) v) :
    v (testAddr n (bits m)) = qualifying i u a := by sorry

end

section
variable {n z w i u : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

theorem lenField_fast (hw : Fast w) (ha : TableBits A) :
    TableBits (fun q => lenField (w q) (A q)) := by sorry

theorem testCount_fast (hw : Fast w) : Fast (fun q => testCount (w q)) := by sorry

theorem testAddr_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => testAddr (n q) (w q)) := by sorry

theorem testRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hi : Fast i) (hu : Fast u)
    (ha : TableBits A) :
    TableRows (fun q => testRows (n q) (z q) (w q) (i q) (u q) (A q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Packet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical positions of the demultiplexed marks. A flat output has a
final sentinel. The packet writes only the genuine positions and leaves
the sentinel and every other wire at its entry value. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform Model
open BitCircuit (code)
open NandCompiler (Frame)
variable {n m t : ℕ}

def marksSpan (m : ℕ) := markWidth m*m
def marksIndex (i : Fin m) (j : Fin (markWidth m)) : Fin (marksSpan m+1) :=
  ⟨rowAddress (markWidth m) i.val j.val, Nat.lt_succ_of_lt (rowAddress_lt i.isLt j.isLt)⟩

def marksPackedBit (q : Fin m → QueryScan.Mark m) (r : ℕ) :=
  if h : r < m*markWidth m then
    SchurCode.pack (m:=markWidth m) (fun i => code (q i)) ⟨r,h⟩
  else false

def marksPacket (s : Bits (flatWidth n (marksSpan m) t)) (q : Fin m → QueryScan.Mark m) :
    Bits (flatWidth n (marksSpan m) t) :=
  fun i => if n+1 ≤ i.val ∧ i.val < n+1+marksSpan m then
    marksPackedBit q (i.val-(n+1)) else s i

theorem marksPackedBit_read (q : Fin m → QueryScan.Mark m) (i : Fin m) (j : Fin (markWidth m)) :
    marksPackedBit q (rowAddress (markWidth m) i.val j.val) = code (q i) j := by sorry

theorem marksIndex_cover (r : Fin (marksSpan m)) :
    ∃ i j, marksIndex i j = r.castSucc := by sorry

theorem marksPacket_read (s : Bits (flatWidth n (marksSpan m) t)) (q : Fin m → QueryScan.Mark m)
    (i : Fin m) (j : Fin (markWidth m)) :
    marksPacket s q (flatOut n (marksSpan m) t (marksIndex i j)) = code (q i) j := by sorry

/-- A physical row is read in the logical order of the capacity-packing
interface. No permutation is computed from the letters or the layer. -/
def marksAccessor (n m t : ℕ) :
    NandCompiler.Wires (BitCircuit.width (Fin m → QueryScan.Mark m)) (flatWidth n (marksSpan m) t) :=
  fun j =>
    let p := (BitCircuit.loc (Fin m) (markWidth m)).symm j
    flatOut n (marksSpan m) t (marksIndex p.1 p.2)

theorem marksAccessor_at (n t : ℕ) (i : Fin m) (j : Fin (markWidth m)) :
    marksAccessor n m t (BitCircuit.loc (Fin m) (markWidth m) (i,j)) =
      flatOut n (marksSpan m) t (marksIndex i j) := by sorry

theorem marksAccessor_injective (n m t : ℕ) : Function.Injective (marksAccessor n m t) := by sorry

theorem marksPacket_frame (s : Bits (flatWidth n (marksSpan m) t))
    (q : Fin m → QueryScan.Mark m) :
    Frame (marksAccessor n m t) s (marksPacket s q) := by sorry

theorem marksPacket_decodes (s : Bits (flatWidth n (marksSpan m) t))
    (q : Fin m → QueryScan.Mark m) :
    marksPacket s q ∘ marksAccessor n m t = code q := by sorry

theorem marksPacket_pack (s : Bits (flatWidth n (marksSpan m) t))
    (q : Fin m → QueryScan.Mark m) (i : Fin (m*markWidth m)) :
    marksPacket s q ⟨n+1+i.val,by
      have h : i.val < marksSpan m := i.isLt.trans_eq (Nat.mul_comm _ _)
      unfold flatWidth scratchSize
      omega⟩ = SchurCode.pack (m:=markWidth m) (fun i => code (q i)) i := by sorry

theorem marksPacket_last (s : Bits (flatWidth n (marksSpan m) t)) (q : Fin m → QueryScan.Mark m) :
    marksPacket s q (flatOut n (marksSpan m) t (Fin.last _)) =
      s (flatOut n (marksSpan m) t (Fin.last _)) := by sorry

theorem marksPacket_unique {s y : Bits (flatWidth n (marksSpan m) t)}
    (q : Fin m → QueryScan.Mark m)
    (hf : Frame (flatOut n (marksSpan m) t) s y)
    (hl : y (flatOut n (marksSpan m) t (Fin.last _)) = s (flatOut n (marksSpan m) t (Fin.last _)))
    (ho : ∀ i j, y (flatOut n (marksSpan m) t (marksIndex i j)) = code (q i) j) :
    y = marksPacket s q := by sorry

end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Return
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compute each mark on the sorted stream, then recover the original
site order. The permutation is obtained from the recorded indices, and
the printer never needs the permutation or any dynamic letter as advice. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits
open BitCircuit (code)
open QueryScan (bits perm pair before freq marks)

def markBatchCount (m : ℕ) := markCount (bits m)*m
def markBatchBase (n m i : ℕ) := n+markCount (bits m)*i
def markBatchRows (n z m : ℕ) (X : ℕ → ℕ) (L R F G : DataBank) :=
  tile (markCount (bits m)) (fun i =>
    markRows (markBatchBase n m i) z (bits m) (X i) (L i) (R i) (F i) (G i))
def markBatchBank (n m : ℕ) (X : ℕ → ℕ) (P : DataBank) (i : ℕ) :=
  markWord (markBatchBase n m i) (bits m) (X i) (P i)

def returnCount (m : ℕ) := markBatchCount m + restoreCount m
def returnRows (n z m : ℕ) (J : DataBank) (X : ℕ → ℕ) (P L R F G : DataBank) :=
  concatAt (markBatchCount m) (markBatchRows n z m X L R F G)
    (restoreRows (n+markBatchCount m) m J (markBatchBank n m X P))
def returnBank (n _z m : ℕ) (J : DataBank) (X : ℕ → ℕ) (P _L _R _F _G : DataBank) :=
  restoreBank (n+markBatchCount m) m J (markBatchBank n m X P)

section
variable {n z m a : ℕ} {J P L R F G : DataBank} {X : ℕ → ℕ} {v : ℕ → Bool}

theorem mark_batch_safe (hz : z+2 ≤ n) (hx : ∀ i < m, X i < n)
    (hl : Available n m (bits m) L) (hr : Available n m (bits m) R)
    (hf : Available n m (bits m) F) (hg : Available n m (bits m) G) :
    Live n (markBatchCount m) (markBatchRows n z m X L R F G) := by sorry

theorem mark_batch_before (hx : ∀ i < m, X i < n) (hp : Available n m (bits m) P) :
    Available (n+markBatchCount m) m (markWidth m) (markBatchBank n m X P) := by sorry

theorem return_safe (hz : z+2 ≤ n) (hj : Available n m (SmallValid.bits (m+1)) J)
    (hx : ∀ i < m, X i < n) (hp : Available n m (bits m) P)
    (hl : Available n m (bits m) L) (hr : Available n m (bits m) R)
    (hf : Available n m (bits m) F) (hg : Available n m (bits m) G) :
    Live n (returnCount m) (returnRows n z m J X P L R F G) := by sorry

theorem return_before (_hz : z+2 ≤ n) (hj : Available n m (SmallValid.bits (m+1)) J)
    (hx : ∀ i < m, X i < n) (hp : Available n m (bits m) P)
    (_hl : Available n m (bits m) L) (_hr : Available n m (bits m) R)
    (_hf : Available n m (bits m) F) (_hg : Available n m (bits m) G) :
    Available (n+returnCount m) m (markWidth m) (returnBank n z m J X P L R F G) := by sorry

theorem return_run (q : QueryScan.Input m a) (hz : FixedPair v z)
    (hj : ∀ i : Fin m, Encodes v (SmallValid.bits (m+1)) (J i.val) (perm q i).val)
    (hx : ∀ i : Fin m, v (X i.val) = (q (perm q i)).2)
    (hp : ∀ i : Fin m, Encodes v (bits m) (P i.val) (pair q (perm q i)).val)
    (hl : ∀ i : Fin m, Encodes v (bits m) (L i.val) (before q (perm q i) false))
    (hr : ∀ i : Fin m, Encodes v (bits m) (R i.val) (before q (perm q i) true))
    (hf : ∀ i : Fin m, Encodes v (bits m) (F i.val) (freq q (perm q i) false))
    (hg : ∀ i : Fin m, Encodes v (bits m) (G i.val) (freq q (perm q i) true))
    (h : Runs n (returnCount m) (returnRows n z m J X P L R F G) v) (i : Fin m) :
    Reads v (returnBank n z m J X P L R F G i.val) (code (marks q i)) := by sorry

theorem return_count (m : ℕ) :
    returnCount m = (15*bits m+10)*m + (2+sortSteps m
      (packedSize (SmallValid.bits (m+1)) (markWidth m) m+1)) := by sorry

theorem return_bound (m : ℕ) : returnCount m ≤ 2+m*(127*(bits m+1)^3) := by sorry

end

section
variable {n z m : ℕ → ℕ} {J P L R F G : ℕ → DataBank} {X : ℕ → ℕ → ℕ}

theorem markSpan_fast (hm : Fast m) : Fast (fun q => bits (m q)) := by sorry

theorem markBatchCount_fast (hm : Fast m) : Fast (fun q => markBatchCount (m q)) := by sorry

theorem markBatchBase_fast {i : ℕ → ℕ} (hn : Fast n) (hm : Fast m) (hi : Fast i) :
    Fast (fun q => markBatchBase (n q) (m q) (i q)) := by sorry

theorem markBatchRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hx : TableBits X)
    (hl : BinaryBank L) (hr : BinaryBank R) (hf : BinaryBank F) (hg : BinaryBank G) :
    TableRows (fun q => markBatchRows (n q) (z q) (m q) (X q) (L q) (R q) (F q) (G q)) := by sorry

theorem markBatchBank_fast (hn : Fast n) (hm : Fast m) (hx : TableBits X) (hp : BinaryBank P) :
    BinaryBank (fun q => markBatchBank (n q) (m q) (X q) (P q)) := by sorry

theorem returnCount_fast (hm : Fast m) : Fast (fun q => returnCount (m q)) := by sorry

theorem returnRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m)
    (hj : BinaryBank J) (hx : TableBits X) (hp : BinaryBank P) (hl : BinaryBank L)
    (hr : BinaryBank R) (hf : BinaryBank F) (hg : BinaryBank G) :
    TableRows (fun q =>
      returnRows (n q) (z q) (m q) (J q) (X q) (P q) (L q) (R q) (F q) (G q)) := by sorry

theorem returnBank_fast (hn : Fast n) (_hz : Fast z) (hm : Fast m)
    (hj : BinaryBank J) (hx : TableBits X) (hp : BinaryBank P) (_hl : BinaryBank L)
    (_hr : BinaryBank R) (_hf : BinaryBank F) (_hg : BinaryBank G) :
    BinaryBank (fun q =>
      returnBank (n q) (z q) (m q) (J q) (X q) (P q) (L q) (R q) (F q) (G q)) := by sorry

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Signed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A signed comparator for fixed-width words -/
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

variable {x y : BitVec w}
def sltFee (w : ℕ) := 1+7*w+9
def sltAddr (n w : ℕ) := n+(1+7*w)+7
def sltRows (n w : ℕ) (X Y : ℕ → ℕ) :=
  concatAt (1+7*w) (compareRows n X Y)
    (sumBody (n+(1+7*w)) (X (w-1)) (Y (w-1)) (n+7*w))
theorem slt_before (n w : ℕ) : sltAddr n w < n+sltFee w := by sorry

theorem slt_safe (hw : 0 < w) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (sltFee w) (sltRows n w X Y) := by sorry

theorem slt_run (hw : 0 < w) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (sltFee w) (sltRows n w X Y) v) :
    v (sltAddr n w) = decide (x.toInt < y.toInt) := by sorry

theorem sltFee_fast (he : Fast e) : Fast (fun q => sltFee (e q)) := by sorry

theorem sltAddr_fast (hl : Fast l) (he : Fast e) : Fast (fun q => sltAddr (l q) (e q)) := by sorry

theorem sltRows_fast (hl : Fast l) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => sltRows (l q) (e q) (S q) (T q)) := by sorry

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One actual interpolation phase bracketed by a clean comparator
and its adjoint. The output wire is at address n, independently of
alphabet size and bisection depth. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.InteractionLayerFlag
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
open NandCompiler (ket join zeros right left join_right join_left)
open RowRecursionPrint (latched)
open QuerySegments (sample)
open Transport (cis)

def wire (n d k : ℕ) : Fin (room n d k) := right n (scratch d k) (left 1 (memory d k) 0)

section
variable {n d : ℕ} {X : ℕ → ℕ} {j : Fin d} {x : Bits n}

def phase (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Bool) (p : Fin 3) (neg : Bool) :
    Circuit (room n d k) :=
  circuit hx k a ++ [sampleGate (wire n d k) p neg] ++ dagger (circuit hx k a)

theorem phase_length (hx : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Bool) (p : Fin 3)
    (neg : Bool) :
    4*count d k+3 ≤ (phase hx k a p neg).length ∧
      (phase hx k a p neg).length ≤ 24*count d k+3 := by sorry

theorem phase_cost (hx : Accepts n (Nat.clog 2 d) X) {k : ℕ} (hk : k ≤ Nat.clog 2 d)
    (a : Bool) (p : Fin 3) (neg : Bool) :
    (phase hx k a p neg).length + scratch d k ≤ 384*InteractionLayerWire.phaseRate d+3 := by sorry

theorem wire_value (x : Bits n) (b : Bool) (d k : ℕ) :
    latched x b (memory d k) (wire n d k) = b := by sorry

theorem phase_run {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a : Bool) (p : Fin 3) (neg : Bool) :
    run (phase hx k a p neg) (ket (join x (zeros (scratch d k)))) =
      (if answer k a j then cis (if neg then -sample p else sample p) else 1) •
        ket (join x (zeros (scratch d k))) := by sorry

end

theorem phase_print {n d k : ℕ → ℕ} {a neg : ℕ → Bool} {X : ℕ → ℕ → ℕ} {p : ℕ → Fin 3}
    (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast a)
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q))
    (hp : Fast (fun q => (p q).val)) (hneg : Fast neg) :
    Uniform parameters (fun q => room (n q) (d q) (k q))
      (fun q => phase (hx q) (k q) (a q) (p q) (neg q)) := by sorry

end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Keys
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All site requests are encoded from the actual input letters of a
capacity layer. The identifier, live bit and side are static functions
of the site. Each letter is read at its original unpadded width. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits BitCircuit
open QueryKey (bits keyBits)
open InteractionLayerFlag (letter letter_stores letter_fast)
open QueryCapacityPack (Seq)

def entryCount (m d k : ℕ) := windowCount d k + choiceCount m d
def entryWord (n z m d k : ℕ) (b : Bool) :=
  choiceWord (n+windowCount d k) z m d b
def entryRows (n z m d k i a : ℕ) (u : Bool) (X : ℕ → ℕ) :=
  concatAt (windowCount d k) (windowRows n z d (letter z d X))
    (choiceRows (n+windowCount d k) z m d i a u (lowerWord n z d k) (upperWord n z d k))

def encodeCount (m d k : ℕ) := 2 + entryCount m d k * m
def entryBase (n m d k i : ℕ) := n+2 + entryCount m d k * i
def encodeRows (n m d k : ℕ) (A : ℕ → ℕ) (U : ℕ → Bool) (X : DataBank) :=
  concatAt 2 firstPair (tile (entryCount m d k) (fun i =>
    entryRows (entryBase n m d k i) n m d k i (A i) (U i) (X i)))
def encodeBank (n m d k : ℕ) (B : ℕ → Bool) (i : ℕ) :=
  entryWord (entryBase n m d k i) n m d k (B i)

section
variable {n z m d k : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}

theorem entry_before (hz : z+2 ≤ n) (m d k : ℕ) (b : Bool) :
    Accepts (n+entryCount m d k) (keyBits m d+1) (entryWord n z m d k b) := by sorry

theorem entry_safe (hz : z+2 ≤ n) (hx : Accepts n (Nat.clog 2 d) X) (m k i a : ℕ) (u : Bool) :
    Live n (entryCount m d k) (entryRows n z m d k i a u X) := by sorry

theorem entry_run (hz : FixedPair v z) {j : Fin d} (hx : Reads v X (code j))
    (i : Fin m) (a : Fin (m+1)) (u b : Bool)
    (hr : Runs n (entryCount m d k) (entryRows n z m d k i.val a.val u X) v) :
    let key := QueryKey.selectKey (d:=d) i a u b (QueryKey.registers k j)
    Reads v (entryWord n z m d k b) (code (RectMark.addr key.1,key.2)) := by sorry

theorem encode_count (m d k : ℕ) :
    encodeCount m d k = 2 + ((24*bits d+2)*k + (16*bits d + 3*keyBits m d + 3))*m := by sorry

theorem encode_bound (hm : 0 < m) (d k : ℕ) :
    encodeCount m d k ≤ m * QueryKey.rate m d k := by sorry

theorem encode_near_linear (hm : 0 < m) (hk : k ≤ Nat.clog 2 d) :
    encodeCount m d k ≤ m * (100*QueryKey.size m d^3) := by sorry

end

section
variable {n m d k : ℕ} {X : DataBank} {A : ℕ → ℕ} {U B : ℕ → Bool} {v : ℕ → Bool}

theorem encode_safe (hx : Available n m (Nat.clog 2 d) X)
    (k : ℕ) (A : ℕ → ℕ) (U : ℕ → Bool) :
    Live n (encodeCount m d k) (encodeRows n m d k A U X) := by sorry

theorem encode_before (n m d k : ℕ) (B : ℕ → Bool) :
    Available (n+encodeCount m d k) m (keyBits m d+1) (encodeBank n m d k B) := by sorry

variable {S : Type} [Fintype S] [DecidableEq S]

theorem encode_run (e : Fin m ≃ S) (row : QueryKey.Layer S d) (x : Seq m d)
    (ha : ∀ i : Fin m, A i.val = (QueryKey.index e (QueryKey.arms row (e i))).val)
    (hu : ∀ i : Fin m, U i.val = QueryKey.live row (e i))
    (hb : ∀ i : Fin m, B i.val = QueryKey.side row (e i))
    (hx : ∀ i : Fin m, Reads v (X i.val) (code (x i)))
    (hr : Runs n (encodeCount m d k) (encodeRows n m d k A U X) v) (i : Fin m) :
    Reads v (encodeBank n m d k B i.val) (code (QueryKey.encode e row k x i)) := by sorry

end

section
variable {n m z d k i a : ℕ → ℕ} {u b : ℕ → Bool} {X : ℕ → ℕ → ℕ}
variable {A : ℕ → ℕ → ℕ} {U B : ℕ → ℕ → Bool} {Y : ℕ → DataBank}

def TableFlags (U : ℕ → ℕ → Bool) := ∀ {i : ℕ → ℕ}, Fast i → Fast (fun q => U q (i q))

theorem entryCount_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => entryCount (m q) (d q) (k q)) := by sorry

theorem entryWord_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hk : Fast k) (hb : Fast b) :
    TableBits (fun q => entryWord (n q) (z q) (m q) (d q) (k q) (b q)) := by sorry

theorem entryRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hk : Fast k) (hi : Fast i) (ha : Fast a) (hu : Fast u) (hx : TableBits X) :
    TableRows (fun q => entryRows (n q) (z q) (m q) (d q) (k q) (i q) (a q) (u q) (X q)) := by sorry

theorem encodeCount_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => encodeCount (m q) (d q) (k q)) := by sorry

theorem entryBase_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) (hi : Fast i) :
    Fast (fun q => entryBase (n q) (m q) (d q) (k q) (i q)) := by sorry

theorem encodeRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : TableBits A) (hu : TableFlags U) (hx : BinaryBank Y) :
    TableRows (fun q => encodeRows (n q) (m q) (d q) (k q) (A q) (U q) (Y q)) := by sorry

theorem encodeBank_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (hb : TableFlags B) :
    BinaryBank (fun q => encodeBank (n q) (m q) (d q) (k q) (B q)) := by sorry

end
end FourierSchur.InteractionLayerWindow
end

/-! A reversible batch key encoder. The request contains the dimensions,
depth and packed site fields. The quantum input uses one contiguous
binary letter per site, and the output uses one key and side bit per site.
A final dummy output is attached to a false wire and never changes. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits Model Model.Generation
open BitCircuit (code width)
open SmallEraseTM (parameters)
open QueryKey (keyBits)
open QueryCapacityPack (Seq)
open NandCompiler (Frame ZeroOn ket)

def inputSize (m d : ℕ) := m * Nat.clog 2 d
def spanSize (m d : ℕ) := (keyBits m d+1)*m
def keySpace (m d k : ℕ) := flatWidth (inputSize m d) (spanSize m d) (encodeCount m d k)
def keyWires (d : ℕ) := wordAt 0 (Nat.clog 2 d)
def keyRows (m d k a u : ℕ) :=
  encodeRows (inputSize m d) m d k (siteID m a) (siteBool u) (keyWires d)
def keyOutputs (m d k b : ℕ) :=
  outputPort m (keyBits m d+1) (inputSize m d)
    (encodeBank (inputSize m d) m d k (siteBool b))

theorem keyWires_before (m d : ℕ) :
    Available (inputSize m d) m (Nat.clog 2 d) (keyWires d) := by sorry

theorem keyRows_safe (m d k a u : ℕ) :
    Live (inputSize m d) (encodeCount m d k) (keyRows m d k a u) := by sorry

theorem keyOutputs_safe (m d k b : ℕ) :
    Results (inputSize m d) (spanSize m d) (encodeCount m d k) (keyOutputs m d k b) := by sorry

def keyCircuit (m d k a u b : ℕ) : Circuit (keySpace m d k) :=
  emitFlat (keyRows_safe m d k a u) (keyOutputs_safe m d k b)

theorem keyCircuit_length (m d k a u b : ℕ) :
    spanSize m d+1 ≤ (keyCircuit m d k a u b).length ∧
    (keyCircuit m d k a u b).length ≤ 12*encodeCount m d k+(spanSize m d+1) := by sorry

theorem keyCircuit_bound {m d k : ℕ} (hm : 0 < m) (hk : k ≤ Nat.clog 2 d) (a u b : ℕ) :
    (keyCircuit m d k a u b).length ≤ m * (1205*QueryKey.size m d^3) := by sorry

def keySource (m d k : ℕ) (s : Bits (keySpace m d k)) (i : ℕ) :=
  if h : i < inputSize m d then
    s ((straightBank (inputSize m d) (spanSize m d) (encodeCount m d k)).input ⟨i,h⟩) else false
def keyTemp (m d k : ℕ) := flatTemp (inputSize m d) (spanSize m d) (encodeCount m d k)
def keyTarget (m d k : ℕ) := flatOut (inputSize m d) (spanSize m d) (encodeCount m d k)

section
variable {m d k : ℕ}

def keyIndex (i : Fin m) (j : Fin (width (RoutingRecord.Word (keyBits m d) × Bool))) :
    Fin (spanSize m d+1) :=
  ⟨rowAddress (keyBits m d+1) i.val j.val, Nat.lt_succ_of_lt
    (rowAddress_lt i.isLt (j.isLt.trans_eq (congrArg (fun x : ℕ => x + 1) (SortedJoin.width_word (keyBits m d)))))⟩

def KeyInput (x : Seq m d) (s : Bits (keySpace m d k)) :=
  (∀ i : Fin m, Reads (keySource m d k s) (keyWires d i.val) (code (x i))) ∧
    ZeroOn (keyTemp m d k) s

def KeyOutput (q : QueryScan.Input m (keyBits m d)) (s y : Bits (keySpace m d k)) :=
  Frame (keyTarget m d k) s y ∧
  y (keyTarget m d k (Fin.last _)) = s (keyTarget m d k (Fin.last _)) ∧
  ∀ i j, let w := keyTarget m d k (keyIndex (d:=d) i j)
         y w = (s w ^^ code (q i) j)

variable {S : Type} [Fintype S] [DecidableEq S]

def layerCircuit (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :=
  keyCircuit m d k (siteCode e r) (boolCode e (QueryKey.live r)) (boolCode e (QueryKey.side r))

theorem layer_run (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d)
    (s : Bits (keySpace m d k)) (hs : KeyInput (k:=k) x s) :
    ∃ y, KeyOutput (k:=k) (QueryKey.encode e r k x) s y ∧
      run (layerCircuit e r k) (ket s) = ket y ∧
      run (dagger (layerCircuit e r k)) (ket y) = ket s := by sorry

end

section
variable {m d k a u b : ℕ → ℕ}

theorem inputSize_fast (hm : Fast m) (hd : Fast d) :
    Fast (fun q => inputSize (m q) (d q)) := by sorry

theorem spanSize_fast (hm : Fast m) (hd : Fast d) :
    Fast (fun q => spanSize (m q) (d q)) := by sorry

theorem keyRows_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (ha : Fast a) (hu : Fast u) :
    TableRows (fun q => keyRows (m q) (d q) (k q) (a q) (u q)) := by sorry

theorem keyOutputs_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (hb : Fast b) :
    TableBits (fun q => keyOutputs (m q) (d q) (k q) (b q)) := by sorry

theorem keyCircuit_print (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    Uniform parameters (fun q => keySpace (m q) (d q) (k q))
      (fun q => keyCircuit (m q) (d q) (k q) (a q) (u q) (b q)) := by sorry

end

def requestSpace (q : ℕ) := keySpace q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
def requestCircuit (q : ℕ) :=
  keyCircuit q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

theorem request_print : Uniform parameters requestSpace requestCircuit ∧
    Uniform parameters requestSpace (fun q => dagger (requestCircuit q)) := by sorry

section
open NandCompiler (join join_left join_right left right zeros)
variable {m d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def requestCode (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :=
  Nat.pair m (Nat.pair d (Nat.pair k (Nat.pair (siteCode e r)
    (Nat.pair (boolCode e (QueryKey.live r)) (boolCode e (QueryKey.side r))))))

theorem request_eq (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :
    (⟨requestSpace (requestCode e r k), requestCircuit (requestCode e r k)⟩ : Σ n, Circuit n) =
      ⟨keySpace m d k, layerCircuit e r k⟩ := by sorry

def keyBlank (x : Seq m d) (k : ℕ) : Bits (keySpace m d k) :=
  join (code (LabelConversion.Packed.mk x))
    (zeros (1+scratchSize (spanSize m d) (encodeCount m d k)))

theorem blank_zero (x : Seq m d) (i : Fin (keySpace m d k)) (hi : inputSize m d ≤ i.val) :
    keyBlank x k i = false := by sorry

theorem blank_input (x : Seq m d) (k : ℕ) : KeyInput (k:=k) x (keyBlank x k) := by sorry

theorem blank_run (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    ∃ y, run (layerCircuit e r k) (ket (keyBlank x k)) = ket y ∧
      run (dagger (layerCircuit e r k)) (ket y) = ket (keyBlank x k) ∧
      Frame (keyTarget m d k) (keyBlank x k) y ∧
      y (keyTarget m d k (Fin.last _)) = false ∧
      ∀ i j, y (keyTarget m d k (keyIndex (d:=d) i j)) = code (QueryKey.encode e r k x i) j := by sorry

end

end FourierSchur.InteractionLayerWindow
end

end

-- Interaction Layer Window Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical stable sorter is fed one key and one side bit per
site. Its permutation is exactly QueryScan.perm, even on duplicate keys.
The side, original index and key occupy successive little-endian fields. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.InteractionLayerWindow
open SmallUniform A2TM EffectiveLibraryBits Model Model.Generation
open BitCircuit (code width)
open SmallEraseTM (parameters)
open NandCompiler (ket)
open QueryScan (Input perm)
variable {n m w : ℕ} {v : ℕ → Bool} {X : DataBank}

def stream (q : Input m w) : RoutingRecord.Data w 1 m :=
  fun i => ((q i).1, ⟨(q i).2.toNat, by cases (q i).2 <;> decide⟩)

theorem stream_sorted (q : Input m w) : SortedBy (stream q) (perm q) := by sorry

def sideFields (w : ℕ) (X : DataBank) : DataBank := fun i => beyond w (X i)

theorem stream_ready (hx : Available n m (w+1) X) : ReadyRows n w 1 m X (sideFields w X) := by sorry

theorem stream_read (q : Input m w) (hx : ∀ i, Reads v (X i.val) (code (q i))) :
    RecordInputs v (stream q) X (sideFields w X) := by sorry

def scanRows (n m w : ℕ) (X : DataBank) := stableRows n m w 1 X (sideFields w X)
def scanBank (n m w : ℕ) (X : DataBank) := stableBank n m w 1 X (sideFields w X)
def scanWidth (m w : ℕ) := packedSize w 1 m+1
def scanCount (m w : ℕ) := stableCost m w 1

theorem scan_safe (hx : Available n m (w+1) X) :
    Live n (scanCount m w) (scanRows n m w X) := by sorry

theorem scan_before (hx : Available n m (w+1) X) :
    Available (n+scanCount m w) m (scanWidth m w) (scanBank n m w X) := by sorry

theorem scan_run (q : Input m w) (hx : ∀ i, Reads v (X i.val) (code (q i)))
    (hr : Runs n (scanCount m w) (scanRows n m w X) v) :
    StableValues v (stream q) (perm q) (scanBank n m w X) := by sorry

theorem scan_fields (q : Input m w) (hx : ∀ i, Reads v (X i.val) (code (q i)))
    (hr : Runs n (scanCount m w) (scanRows n m w X) v) (i : Fin m) :
    v (scanBank n m w X i.val 0) = (q (perm q i)).2 ∧
    Encodes v (SmallValid.bits (m+1)) (placeBank 1 (scanBank n m w X) i.val) (perm q i).val ∧
    Encodes v w (keyBank 1 m (scanBank n m w X) i.val) (QueryScan.here q i).val := by sorry

theorem scan_cell (q : Input m w) (hx : ∀ i, Reads v (X i.val) (code (q i)))
    (hr : Runs n (scanCount m w) (scanRows n m w X) v) (i : Fin m) :
    Encodes v (scanWidth m w) (scanBank n m w X i.val)
      (packedCell (RoutingRecord.tag (stream q) (perm q i).val)) := by sorry

theorem scan_bound (hm : 1 < m) (w : ℕ) :
    scanCount m w ≤ 2 + m * (2*(1+11*scanWidth m w)*SmallValid.bits m^2) := by sorry

section
variable {n m w : ℕ → ℕ} {X : ℕ → DataBank}

theorem sideFields_fast (hw : Fast w) (hx : BinaryBank X) :
    BinaryBank (fun q => sideFields (w q) (X q)) := by sorry

theorem scanRows_fast (hn : Fast n) (hm : Fast m) (hw : Fast w) (hx : BinaryBank X) :
    TableRows (fun q => scanRows (n q) (m q) (w q) (X q)) := by sorry

theorem scanBank_fast (hn : Fast n) (hm : Fast m) (hw : Fast w) (hx : BinaryBank X) :
    BinaryBank (fun q => scanBank (n q) (m q) (w q) (X q)) := by sorry

theorem scanWidth_fast (hm : Fast m) (hw : Fast w) :
    Fast (fun q => scanWidth (m q) (w q)) := by sorry

theorem scanCount_fast (hm : Fast m) (hw : Fast w) :
    Fast (fun q => scanCount (m q) (w q)) := by sorry

theorem sort_print (hm : Fast m) (hw : Fast w) :
    Uniform parameters (fun q => sortWidth (m q) (w q) 1)
      (fun q => sortPhysical (m q) (w q) 1) ∧
    Uniform parameters (fun q => sortWidth (m q) (w q) 1)
      (fun q => dagger (sortPhysical (m q) (w q) 1)) := by sorry

end

theorem sorted_stream (q : Input m w) (s : Bits (sortWidth m w 1))
    (hs : SortedInputs (stream q) s) :
    ∃ y, SortedOutput (stream q) s y (perm q) ∧
      run (sortPhysical m w 1) (ket s) = ket y ∧
      run (dagger (sortPhysical m w 1)) (ket y) = ket s := by sorry

end FourierSchur.InteractionLayerWindow

end
end
