import FourierSchur.Uniformity.RankTM
import FourierSchur.Interactions.LayoutReady
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Interactions.PriceChecked
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.Uniformity.Program
import FourierSchur.Gaussian.Sign
set_option Elab.async true

-- Small Uniform Chronology Assembly TM
section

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
    Fast (fun q : ℕ => Y₁ q.unpair.1 (min q.unpair.2 (M q.unpair.1-1))) :=
  hy (min_binary TMPair.unpair.snd (nat_sub.comp ((hm.comp TMPair.unpair.fst).pair (fast_const 1))))

theorem updateGate_print (hw : Fast W) (hl : Fast L) (ha : Fast A) (hb : Fast B)
    (hc : Fast C) (hd : Fast D)
    (h : ∀ q, UpdateArea (W q) (L q) (A q) (B q) (C q) (D q))
    (hx : ∀ q, Accepts (A q) (C q) (Y₁ q))
    (hr : ∀ q, Live (C q+renderSpan (L q)) (D q) (R q))
    (ho : ∀ q, Accepts (C q+renderSpan (L q)+D q) (B q) (Y₂ q))
    (hx' : TableBits (fun q : ℕ => Y₁ q.unpair.1))
    (hr' : TableRows (fun q : ℕ => R q.unpair.1))
    (ho' : TableBits (fun q : ℕ => Y₂ q.unpair.1)) :
    Uniform parameters W (fun q => updateGate (h q) (hx q) (hr q) (ho q)) := by
  have hf := nplus ha hb
  have hj := nplus hf hc
  have hk := renderSpan_fast.comp hl
  have hh := nplus hj hk
  have hs := window_print (R:=fun _ => noSteps) (O:=Y₁)
    hw (fast_const 0) ha hf hc hj (fast_const 0) (fast_const _) (table_index (Y₁:=Y₁) hc hx')
    (fun q => (h q).copy) (fun q => idle_live _) hx
  have hu := diagramGate_print hw hf hj hh hl (fun q => (h q).diag)
  have hv := window_print (R:=R) (O:=Y₂) hw hf (nplus hc hk) ha hb hh hd
    (hr' TMPair.unpair.snd) (table_index (Y₁:=Y₂) hb ho') (fun q => (h q).answer) hr ho
  exact TMAdjoint.uniform_append
    (TMAdjoint.uniform_append hs (TMAdjoint.uniform_append (TMAdjoint.uniform_append hu hv) hu)) hs

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Write Price
section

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
    searchSize m a b < 16*(m*((2+(a*2+2))+s+b*3)+2) := by
  unfold searchSize selectCost scanCost missSize exactCost
  ring_nf
  omega

theorem forwardSize_lt (k : ℕ) : forwardSize k < 16*fetchPrice k :=
  searchSize_lt _ _ _ 0
theorem reverseSize_lt (k : ℕ) : reverseSize k < 16*locatePrice k :=
  searchSize_lt _ _ _ 2

theorem forward_fee (k : ℕ) :
    updatePrice k (after k) (inputCount k) (forwardSize k) ≤ forwardCost k := by
  have ht := forwardSize_lt k
  unfold updatePrice forwardCost viaCost tableCost
  change (labelBits k+slotSize k)+(diagramPrice k+(12*forwardSize k+after k)+diagramPrice k)+
    (labelBits k+slotSize k) ≤
    2*(labelBits k+(2*((2*labelBits k+(2*pathSpan k+diagramPrice k))+slotSize k)+
      (192*fetchPrice k+cellSize k)))+
      (192*(SmallGrowth.attachPrice k+SmallGrowth.attachPrice k)+after k)
  omega

theorem reverse_fee (k : ℕ) :
    updatePrice k (inputCount k) (middleSize k) (reverseSize k) ≤ inverseCost k := by
  have ht := reverseSize_lt k
  unfold updatePrice inverseCost viaCost tableCost
  change middleSize k+(diagramPrice k+(12*reverseSize k+(labelBits k+slotSize k))+diagramPrice k)+
    middleSize k ≤
    2*(192*(SmallGrowth.cutPrice k+SmallGrowth.cutPrice k)+middleSize k)+
      (labelBits k+(2*((2*labelBits k+(2*pathSpan k+diagramPrice k))+cellSize k)+
        (192*locatePrice k+slotSize k)))
  omega

theorem forward_room_lt (k : ℕ) :
    updateRoom k (inputCount k) (forwardSize k) < forwardSpace k := by
  have ht := forwardSize_lt k
  unfold updateRoom forwardSpace viaSpace tableSpace
  change labelBits k+slotSize k+(0+(renderSpan k+(diagramRoom k+forwardSize k))) <
    middleSize k+(max 0 (dataWidth k+slotSize k+
      (max (labelBits k+(pathSpan k+diagramRoom k)) 0+16*fetchPrice k))+
      16*(SmallGrowth.attachPrice k+SmallGrowth.attachPrice k))
  rw [width_render]
  omega

theorem reverse_room_lt (k : ℕ) :
    updateRoom k (middleSize k) (reverseSize k) < inverseSpace k := by
  have ht := reverseSize_lt k
  unfold updateRoom inverseSpace viaSpace tableSpace
  change middleSize k+(0+(renderSpan k+(diagramRoom k+reverseSize k))) <
    middleSize k+(16*(SmallGrowth.cutPrice k+SmallGrowth.cutPrice k)+
      max 0 (dataWidth k+cellSize k+(max (labelBits k+(pathSpan k+diagramRoom k)) 0+16*locatePrice k)))
  rw [width_render]
  omega

theorem path_le_label (k : ℕ) : pathSpan k ≤ labelBits k :=
  show pathSpan k ≤ pathSpan k+pathSpan k from Nat.le_add_right _ _

theorem next_positive (hk : 0 < k) : 0 < after k := by
  apply lt_of_lt_of_le _ (path_le_label (k+1))
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_left (digits_pos hk) _)

theorem forward_area (hk : 0 < k) (h : mapRoom k ≤ N) :
    UpdateArea N k (inputCount k) (after k) (inputCount k) (forwardSize k) := by
  refine ⟨hk,next_positive hk,inputCount_pos hk,(path_le_label k).trans (Nat.le_add_right _ _),?_⟩
  exact lt_of_lt_of_le (Nat.add_lt_add_left ((forward_room_lt k).trans_le (le_max_left _ _)) _) h

theorem reverse_area (hk : 0 < k) (h : mapRoom k ≤ N) :
    UpdateArea N k (after k) (inputCount k) (middleSize k) (reverseSize k) := by
  have hp : 0 < middleSize k := (digits_pos hk).trans_le
    ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  refine ⟨hk,inputCount_pos hk,hp,(path_le_label k).trans (Nat.le_add_right _ _),?_⟩
  rw [Nat.add_comm (after k)]
  exact lt_of_lt_of_le (Nat.add_lt_add_left ((reverse_room_lt k).trans_le (le_max_right _ _)) _) h

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Path Update
section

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

theorem extendGate_write (hk : 0 < k) (h : mapRoom k ≤ N) : ForwardWrite h (extendGate hk h) := by
  refine ⟨(updateGate_fee _ _ _ _).trans (forward_fee k),fun s => ?_⟩
  exact updateGate_action (label s.1) (code (assigned s)) (forward_area hk h) (seq_safe _)
    (forward_safe k) (forward_before k) (fun _ => forward_copy s) (fun _ => forward_stage hk s) _ _

theorem recoverGate_write (hk : 0 < k) (h : mapRoom k ≤ N) : ReverseWrite h (recoverGate hk h) := by
  refine ⟨(updateGate_fee _ _ _ _).trans (reverse_fee k),fun s => ?_⟩
  exact updateGate_action (label s.1) (code (newPosition s)) (reverse_area hk h) (takeMiddle_safe k)
    (reverse_safe k) (reverse_before k) (fun _ => reverse_copy s) (fun _ => reverse_stage hk s) _ _

variable {W L : ℕ → ℕ}

theorem extendGate_print (hw : Fast W) (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, mapRoom (L q) ≤ W q) :
    Uniform parameters W (fun q => extendGate (hk q) (h q)) := by
  have hi := hl.comp TMPair.unpair.fst
  exact updateGate_print (Y₁:=fun _ => id) (R:=fun q => forwardSteps (L q)) (Y₂:=fun q => forwardBits (L q))
    hw hl (input_width_fast.comp hl) (after_fast.comp hl) (input_width_fast.comp hl)
    (forwardSize_fast.comp hl)
    (fun q => forward_area (hk q) (h q)) (fun q => seq_safe (inputCount (L q)))
    (fun q => forward_safe (L q)) (fun q => forward_before (L q)) identity_addr
    (forwardSteps_fast hi) (forwardBits_fast hi)

theorem recoverGate_print (hw : Fast W) (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, mapRoom (L q) ≤ W q) :
    Uniform parameters W (fun q => recoverGate (hk q) (h q)) := by
  have hi := hl.comp TMPair.unpair.fst
  exact updateGate_print (Y₁:=fun q => takeMiddle (L q)) (R:=fun q => reverseSteps (L q))
    (Y₂:=fun q => reverseBits (L q))
    hw hl (after_fast.comp hl) (input_width_fast.comp hl) (middleSize_fast.comp hl)
    (reverseSize_fast.comp hl)
    (fun q => reverse_area (hk q) (h q)) (fun q => takeMiddle_safe (L q))
    (fun q => reverse_safe (L q)) (fun q => reverse_before (L q))
    (takeMiddle_fast hi) (reverseSteps_fast hi) (reverseBits_fast hi)

def actualMap (hk : 0 < k) (h : mapRoom k ≤ N) := replacePath h (extendGate hk h) (recoverGate hk h)

theorem actualMap_pass (hk : 0 < k) (h : mapRoom k ≤ N)
    (hi : inputCount k ≤ N) (ho : after k ≤ N) :
    MapPass k hi ho (actualMap hk h) :=
  replacement_pass hk (extendGate_write hk h) (recoverGate_write hk h) hi ho

theorem actualMap_print (hw : Fast W) (hl : Fast L) (hk : ∀ q, 0 < L q)
    (h : ∀ q, mapRoom (L q) ≤ W q) :
    Uniform parameters W (fun q => actualMap (hk q) (h q)) :=
  uniform_replacement hw hl h hk (extendGate_print hw hl hk h) (recoverGate_print hw hl hk h)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Adder
section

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
    Live n 9 (sumBody n a b c) := by
  intro i hi
  interval_cases i <;> norm_num [permitted,sumBody,nand] <;> omega

theorem sumBody_run (h : Runs n 9 (sumBody n a b c) v) :
    v (n+7) = (v a ^^ (v b ^^ v c)) ∧
    v (n+8) = Bool.atLeastTwo (v a) (v b) (v c) := by
  have h₀ : v n = !(v a && v b) := h 0 (by decide)
  have h₁ : v (n+1) = !(v a && v n) := h 1 (by decide)
  have h₂ : v (n+2) = !(v b && v n) := h 2 (by decide)
  have h₃ : v (n+3) = !(v (n+1) && v (n+2)) := h 3 (by decide)
  have h₄ : v (n+4) = !(v (n+3) && v c) := h 4 (by decide)
  have h₅ : v (n+5) = !(v (n+3) && v (n+4)) := h 5 (by decide)
  have h₆ : v (n+6) = !(v c && v (n+4)) := h 6 (by decide)
  have h₇ : v (n+7) = !(v (n+5) && v (n+6)) := h 7 (by decide)
  have h₈ : v (n+8) = !(v n && v (n+4)) := h 8 (by decide)
  rw [h₈,h₇,h₆,h₅,h₄,h₃,h₂,h₁,h₀]
  cases v a <;> cases v b <;> cases v c <;> exact ⟨rfl,rfl⟩

theorem sumBody_fast (hl : Fast l) (he : Fast e) (hf : Fast f) (hg : Fast g) (hi : Fast i) :
    Fast (fun q => sumBody (l q) (e q) (f q) (g q) (i q)) :=
  fast_if_eq (z:=0) hi (fast_nand he hf)
    (fast_if_eq (z:=1) hi (fast_nand he hl)
    (fast_if_eq (z:=2) hi (fast_nand hf hl)
    (fast_if_eq (z:=3) hi (fast_nand (nplus hl (fast_const 1)) (nplus hl (fast_const 2)))
    (fast_if_eq (z:=4) hi (fast_nand (nplus hl (fast_const 3)) hg)
    (fast_if_eq (z:=5) hi (fast_nand (nplus hl (fast_const 3)) (nplus hl (fast_const 4)))
    (fast_if_eq (z:=6) hi (fast_nand hg (nplus hl (fast_const 4)))
    (fast_if_eq (z:=7) hi (fast_nand (nplus hl (fast_const 5)) (nplus hl (fast_const 6)))
      (fast_nand hl (nplus hl (fast_const 4))))))))))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Plus
section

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

theorem stores_code : Stores v X x ↔ Reads v X (code x) :=
  ⟨fun h i => h i.val i.isLt,fun h j hj => h ⟨j,hj⟩⟩

theorem stores_nat : Stores v X x ↔ Encodes v w X x.toNat := by
  rfl

def sumFee (w : ℕ) := 1+9*w
def sumRows (n : ℕ) (X Y : ℕ → ℕ) :=
  concatAt 1 (fun _ => fixedStep false)
    (tile 9 (fun i => sumBody (n+1+9*i) (X i) (Y i) (n+9*i)))
def sumWord (n i : ℕ) := n+1+9*i+7

theorem sum_safe (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (sumFee w) (sumRows n X Y) := by
  apply concat_safe (by intro i _;simp [fixedStep,permitted])
  apply tile_safe
  intro i hi
  exact sumBody_safe ((hx i hi).trans_le (by omega)) ((hy i hi).trans_le (by omega)) (by omega)
theorem sum_before (n w : ℕ) : Accepts (n+sumFee w) w (sumWord n) := by
  intro i hi
  unfold sumWord sumFee
  omega

theorem sum_run (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (sumFee w) (sumRows n X Y) v) :
    Stores v (sumWord n) (x+y) := by
  obtain ⟨hf,hg⟩ := concat_run h
  have hc (j : ℕ) (hj : j ≤ w) : v (n+9*j) = BitVec.carry j x y false := by
    induction j with
    | zero => rw [BitVec.carry_zero]; exact hf 0 (by decide)
    | succ j ih =>
      have ht := (sumBody_run (tile_run hg j hj)).2
      rw [show n+9*(j+1) = n+1+9*j+8 by omega,ht,hx j hj,hy j hj,ih (by omega),BitVec.carry_succ]
  intro i hi
  rw [sumWord,(sumBody_run (tile_run hg i hi)).1,hx i hi,hy i hi,hc i hi.le,BitVec.getLsbD_add hi]

theorem sumFee_fast (he : Fast e) :
    Fast (fun q => sumFee (e q)) := nplus (fast_const 1) (nprod (fast_const 9) he)
theorem sumWord_fast (hl : Fast l) : TableBits (fun q => sumWord (l q)) :=
  fun {_} hi => nplus (nplus (nplus hl (fast_const 1)) (nprod (fast_const 9) hi)) (fast_const 7)
theorem sumRows_fast (hl : Fast l) (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => sumRows (l q) (S q) (T q)) := by
  intro i hi
  apply concat_fast (fast_const 1) (fun {_} _ => fast_const _) _ hi
  intro j hj
  apply tile_fast (fast_const 9) hj
  intro a b ha hb
  have hx := nprod (fast_const 9) ha
  exact sumBody_fast (nplus (nplus hl (fast_const 1)) hx) (hs ha) (ht ha) (nplus hl hx) hb

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Word
section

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
    Stores v (fixedWord z a) (BitVec.ofNat w a) := by
  intro i hi
  rw [BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and]
  exact fixedWord_run hz a w i hi

theorem zero_stores (hz : FixedPair v z) (w : ℕ) : Stores v (fun _ => z) (0 : BitVec w) :=
  fun _ _ => by simpa using hz.1

theorem power_safe (hz : z+2 ≤ n) (a d : ℕ) : Accepts n d (powerWord z a) := by
  intro j hj
  unfold powerWord
  split <;> omega

theorem power_stores (hz : FixedPair v z) (a w : ℕ) :
    Stores v (powerWord z a) (BitVec.ofNat w (2^a)) := by
  intro i hi
  rw [BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and,Nat.testBit_two_pow]
  unfold powerWord
  split
  · subst i
    simp only [hz.2,decide_true]
  · rename_i h
    simp only [hz.1,decide_eq_false h,decide_eq_false (Ne.symm h)]

theorem zeroHigh_safe (hz : z < n) (hx : Accepts n w X) (d : ℕ) :
    Accepts n d (zeroHigh z w X) := by
  intro j hj
  rw [zeroHigh]
  split
  · exact hx j ‹_›
  · exact hz

theorem zeroHigh_stores (hz : FixedPair v z) (hx : Stores v X x) (d : ℕ) :
    Stores v (zeroHigh z w X) (x.setWidth d) := by
  intro j hj
  rw [zeroHigh,BitVec.getLsbD_setWidth,decide_eq_true hj,Bool.true_and]
  split
  · exact hx j ‹_›
  · rw [hz.1,BitVec.getLsbD_of_ge _ _ (by omega)]

theorem signHigh_safe (hw : 0 < w) (hx : Accepts n w X) (d : ℕ) :
    Accepts n d (signHigh w X) := by
  intro j hj
  rw [signHigh]
  split <;> apply hx <;> omega

theorem signHigh_stores (hw : 0 < w) (hx : Stores v X x) (d : ℕ) :
    Stores v (signHigh w X) (x.signExtend d) := by
  intro j hj
  rw [signHigh,BitVec.getLsbD_signExtend,decide_eq_true hj,Bool.true_and,BitVec.msb_eq_getLsbD_last]
  split <;> apply hx <;> omega

theorem shifted_safe (hz : z < n) (hx : Accepts n w X) (a : ℕ) :
    Accepts n w (shifted z a X) := by
  intro j hj
  rw [shifted,joinAt]
  split
  · exact hz
  · exact hx _ (by omega)

theorem shifted_stores (hz : FixedPair v z) (hx : Stores v X x) (a : ℕ) :
    Stores v (shifted z a X) (x <<< a) := by
  intro j hj
  rw [shifted,joinAt,BitVec.getLsbD_shiftLeft,decide_eq_true hj,Bool.true_and]
  split
  · rw [hz.1,decide_eq_true ‹_›,Bool.not_true,Bool.false_and]
  · rw [decide_eq_false ‹_›,Bool.not_false,Bool.true_and]
    exact hx _ (by omega)

theorem beyond_safe (hx : Accepts n w X) (h : a+d ≤ w) : Accepts n d (beyond a X) :=
  fun i hi => hx (a+i) (by omega)
theorem beyond_stores (hx : Stores v X x) (h : a+d ≤ w) :
    Stores v (beyond a X) (x.extractLsb' a d) := by
  intro i hi
  rw [beyond,BitVec.getLsbD_extractLsb',decide_eq_true hi,Bool.true_and]
  exact hx _ (by omega)

theorem move_stores (h : Runs n (4*w) (moveRows n c X Y) v) (hx : Stores v X x) (hy : Stores v Y y) :
    Stores v (moved n) (if v c then x else y) := by
  intro j hj
  rw [move_action h j hj,hx _ hj,hy _ hj]
  split <;> rfl

theorem zeroHigh_fast (hl : Fast l) (he : Fast e) (hs : TableBits S) :
    TableBits (fun q => zeroHigh (l q) (e q) (S q)) := by
  intro i hi
  exact A2TM.choose (p:=fun q => i q < e q) (nat_lt.comp (hi.pair he)) (hs hi) hl

theorem signHigh_fast (he : Fast e) (hs : TableBits S) :
    TableBits (fun q => signHigh (e q) (S q)) := by
  intro i hi
  exact A2TM.choose (p:=fun q => i q < e q) (nat_lt.comp (hi.pair he))
    (hs hi) (hs (nat_sub.comp (he.pair (fast_const 1))))

theorem shifted_fast (hl : Fast l) (he : Fast e) (hs : TableBits S) :
    TableBits (fun q => shifted (l q) (e q) (S q)) :=
  fun {_} hi => joinAt_fast he (fun {_} _ => hl) hs hi

theorem powerWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => powerWord (l q) (e q)) := by
  intro i hi
  exact A2TM.choose (p:=fun q => i q = e q) (nat_eq.comp (hi.pair he))
    (nplus hl (fast_const 1)) hl

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag
section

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
    Live n (stepCount w) (wideRows n z w L H) :=
  concat_safe (sum_safe hl (power_safe hz _ _))
    (compare_safe (sum_before _ _) (hh.weaken (Nat.le_add_right _ _)))

theorem mid_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hl : Accepts n w L)
    (hh : Accepts n w H) : Live n (stepCount w) (midRows n z w X L H) :=
  concat_safe (sum_safe hl hh) (compare_safe (hx.weaken (Nat.le_add_right _ _))
    (beyond_safe (zeroHigh_safe (by omega) (sum_before _ _) (1+w)) le_rfl))

theorem step_before (n w : ℕ) : stepOut n w < n+stepCount w := by
  unfold stepOut stepCount
  omega

theorem flag_before (n w : ℕ) : flagOut n w < n+flagCount w := by
  unfold flagOut flagCount
  omega

theorem flag_exact (w : ℕ) : flagCount w = 32*w+8 := by
  unfold flagCount stepCount sumFee
  omega

theorem flag_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hl : Accepts n w L)
    (hh : Accepts n w H) (a : Bool) :
    Live n (flagCount w) (flagRows n z w a X L H) := by
  have hu := Nat.le_add_right n (stepCount w)
  refine concat_safe (wide_safe hz hl hh) (concat_safe
    (mid_safe (hz.trans hu) (hx.weaken hu) (hl.weaken hu) (hh.weaken hu))
    (select_safe (by omega) ?_ (step_before _ _)))
  have hb := step_before n w
  split <;> omega

theorem wide_run (hz : FixedPair v z) (hl : Stores v L l) (hh : Stores v H h)
    (hr : Runs n (stepCount w) (wideRows n z w L H) v) :
    v (stepOut n w) = (l+1).ult h := by
  obtain ⟨hs,hc⟩ := concat_run hr
  have hi : Stores v (powerWord z 0) (1 : BitVec w) := power_stores hz 0 w
  rw [BitVec.ult_eq_decide]
  exact compare_result hc (stores_nat.mp (sum_run hl hi hs)) (stores_nat.mp hh)
    (l+1).isLt h.isLt

theorem half_run (hz : FixedPair v z) (hx : Stores v X x) :
    Stores v (beyond 1 (zeroHigh z w X)) (x >>> 1) := by
  intro i hi
  rw [beyond,zeroHigh,BitVec.getLsbD_ushiftRight]
  split
  · exact hx _ ‹_›
  · rw [hz.1,BitVec.getLsbD_of_ge _ _ (by omega)]

theorem mid_run (hz : FixedPair v z) (hx : Stores v X x) (hl : Stores v L l)
    (hh : Stores v H h) (hr : Runs n (stepCount w) (midRows n z w X L H) v) :
    v (stepOut n w) = x.ult ((l+h) >>> 1) := by
  obtain ⟨hs,hc⟩ := concat_run hr
  rw [BitVec.ult_eq_decide]
  exact compare_result hc (stores_nat.mp hx) (stores_nat.mp (half_run hz (sum_run hl hh hs)))
    x.isLt ((l+h) >>> 1).isLt

theorem flag_run (hz : FixedPair v z) (hx : Stores v X x) (hl : Stores v L l)
    (hh : Stores v H h) (hr : Runs n (flagCount w) (flagRows n z w a X L H) v) :
    v (flagOut n w) = InteractionLayerWire.flagAt a w (x,l,h) := by
  obtain ⟨hw,hr'⟩ := concat_run hr
  obtain ⟨hm,hs⟩ := concat_run hr'
  rw [flagOut,select_result hs,mid_run hz hx hl hh hm,hz.1,apply_ite v,wide_run hz hl hh hw,
    hz.1,InteractionLayerWire.flagAt]
  cases a <;> cases x.ult ((l+h) >>> 1) <;> simp

end

section
variable {n z w : ℕ → ℕ} {X L H : ℕ → ℕ → ℕ} {a : ℕ → Bool}

theorem stepCount_fast (hw : Fast w) : Fast (fun q => stepCount (w q)) :=
  nplus (sumFee_fast hw) (nplus (fast_const 1) (nprod (fast_const 7) hw))

theorem stepOut_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => stepOut (n q) (w q)) :=
  nplus (nplus hn (sumFee_fast hw)) (nprod (fast_const 7) hw)

theorem wideRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w)
    (hl : TableBits L) (hh : TableBits H) :
    TableRows (fun q => wideRows (n q) (z q) (w q) (L q) (H q)) :=
  fun {_} hi => concat_fast (sumFee_fast hw)
    (sumRows_fast hn hl (powerWord_fast hz (fast_const 0)))
    (compare_fast (nplus hn (sumFee_fast hw)) (sumWord_fast hn) hh) hi

theorem midRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hx : TableBits X)
    (hl : TableBits L) (hh : TableBits H) :
    TableRows (fun q => midRows (n q) (z q) (w q) (X q) (L q) (H q)) :=
  fun {_} hi => concat_fast (sumFee_fast hw) (sumRows_fast hn hl hh)
    (compare_fast (nplus hn (sumFee_fast hw)) hx
      (beyond_fast (fast_const 1) (zeroHigh_fast hz hw (sumWord_fast hn)))) hi

theorem flagCount_fast (hw : Fast w) : Fast (fun q => flagCount (w q)) :=
  nplus (stepCount_fast hw) (nplus (stepCount_fast hw) (fast_const 4))

theorem flagOut_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => flagOut (n q) (w q)) :=
  nplus (nplus (nplus hn (stepCount_fast hw)) (stepCount_fast hw)) (fast_const 3)

theorem flagRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (ha : Fast a)
    (hx : TableBits X) (hl : TableBits L) (hh : TableBits H) :
    TableRows (fun q => flagRows (n q) (z q) (w q) (a q) (X q) (L q) (H q)) := by
  have ht := stepCount_fast hw
  have hu := nplus hn ht
  intro i hi
  apply concat_fast ht (wideRows_fast hn hz hw hl hh) _ hi
  intro j hj
  exact concat_fast ht (midRows_fast hu hz hw hx hl hh)
    (fun {_} hk => select_fast (nplus hu ht) hz (ha.branch (stepOut_fast hn hw) hz)
      (stepOut_fast hu hw) hk) hj

end
end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Edges
section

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
    Live n (edgeCount m a) (edgeRows n a K X) := by
  apply tile_safe
  intro i hi
  have hb : n ≤ edgeBase n a i := Nat.le_add_right _ _
  apply concat_safe (compare_safe ((hk (i-1) (by omega)).weaken hb) ((hk i hi).weaken hb))
  intro j hj
  have h := hx i hi
  simp only [permitted,nand]
  omega

theorem edge_before (hz : z+2 ≤ n) (m a : ℕ) :
    (∀ i < m, edgeCut n z a i < n+edgeCount m a) ∧
    (∀ i < m, backCut n z m a i < n+edgeCount m a) ∧
    (∀ i < m, flipSide n a i < n+edgeCount m a) := by
  have hf (i : ℕ) (hi : i < m) : flipSide n a i < n+edgeCount m a := by
    have he := Nat.mul_le_mul_left (1+7*a+1) hi
    rw [Nat.mul_succ] at he
    unfold flipSide edgeBase edgeCount
    omega
  have hc (i : ℕ) (hi : i < m) : edgeCut n z a i < n+edgeCount m a := by
    have he := hf i hi
    unfold flipSide at he
    unfold edgeCut
    split <;> omega
  refine ⟨hc,?_,hf⟩
  intro i hi
  unfold backCut
  split
  · omega
  · exact hc _ (by omega)

theorem edge_run (q : QueryScan.Input m a) (hz : FixedPair v z)
    (hk : ∀ i : Fin m, Encodes v a (K i.val) (here q i).val)
    (hx : ∀ i : Fin m, v (X i.val) = (q (perm q i)).2)
    (h : Runs n (edgeCount m a) (edgeRows n a K X) v) :
    v (edgeCut n z a 0) = true ∧ v (backCut n z m a 0) = true ∧
    (∀ i j : Fin m, i.val+1 = j.val →
      v (edgeCut n z a j.val) = decide (here q i < here q j)) ∧
    (∀ i j : Fin m, i.val+1 = j.val →
      v (backCut n z m a j.val) = decide (here q j.rev < here q i.rev)) ∧
    (∀ i : Fin m, v (flipSide n a i.val) = !(q (perm q i)).2) := by
  have hc (i j : Fin m) (hij : i.val+1 = j.val) :
      v (edgeCut n z a j.val) = decide (here q i < here q j) := by
    have hr := (concat_run (tile_run h j.val j.isLt)).1
    rw [show j.val-1 = i.val by omega] at hr
    rw [edgeCut, if_neg (show j.val ≠ 0 by omega)]
    exact compare_result hr (hk i) (hk j) (here q i).isLt (here q j).isLt
  refine ⟨hz.2,hz.2,hc,?_,?_⟩
  · intro i j hij
    rw [backCut, if_neg (show j.val ≠ 0 by omega),
      show m-j.val = i.rev.val by rw [Fin.val_rev]; omega]
    exact hc j.rev i.rev (by rw [Fin.val_rev,Fin.val_rev]; omega)
  · intro i
    have ht : v (flipSide n a i.val) = !(v (X i.val) && v (X i.val)) :=
      (concat_run (tile_run h i.val i.isLt)).2 0 (by decide)
    rw [ht,hx i,Bool.and_self]

end

section
variable {n z m a i : ℕ → ℕ} {K : ℕ → DataBank} {X : ℕ → ℕ → ℕ}

theorem edgeCount_fast (hm : Fast m) (ha : Fast a) :
    Fast (fun q => edgeCount (m q) (a q)) :=
  nprod (nplus (nplus (fast_const 1) (nprod (fast_const 7) ha)) (fast_const 1)) hm

theorem edgeBase_fast (hn : Fast n) (ha : Fast a) (hi : Fast i) :
    Fast (fun q => edgeBase (n q) (a q) (i q)) :=
  nplus hn (edgeCount_fast hi ha)

theorem edgeCut_fast (hn : Fast n) (hz : Fast z) (ha : Fast a) :
    TableBits (fun q => edgeCut (n q) (z q) (a q)) :=
  fun {_} hi => fast_if_eq (z:=0) hi (nplus hz (fast_const 1))
    (nplus (edgeBase_fast hn ha hi) (nprod (fast_const 7) ha))

theorem backCut_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (ha : Fast a) :
    TableBits (fun q => backCut (n q) (z q) (m q) (a q)) :=
  fun {_} hi => fast_if_eq (z:=0) hi (nplus hz (fast_const 1))
    (edgeCut_fast hn hz ha (nat_sub.comp (hm.pair hi)))

theorem flipSide_fast (hn : Fast n) (ha : Fast a) :
    TableBits (fun q => flipSide (n q) (a q)) :=
  fun {_} hi => nplus (edgeBase_fast hn ha hi) (nplus (fast_const 1) (nprod (fast_const 7) ha))

theorem edgeRows_fast (hn : Fast n) (ha : Fast a) (hk : BinaryBank K) (hx : TableBits X) :
    TableRows (fun q => edgeRows (n q) (a q) (K q) (X q)) := by
  have he := nplus (fast_const 1) (nprod (fast_const 7) ha)
  intro t ht
  apply tile_fast (nplus he (fast_const 1)) ht
  intro i j hi hj
  exact concat_fast (g:=fun q _ => nand (X q (i q)) (X q (i q))) he
    (compare_fast (edgeBase_fast hn ha hi) (hk (nat_sub.comp (hi.pair (fast_const 1)))) (hk hi))
    (fun {_} _ => fast_nand (hx hi) (hx hi)) hj

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Mark
section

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

theorem mark_count (w : ℕ) : markCount w = 15*w + 10 := by
  unfold markCount countPair
  omega

theorem mark_bound (w : ℕ) : markCount w ≤ 100*(w+1) := by
  rw [mark_count]
  omega

section
variable {n z w X m a : ℕ} {v : ℕ → Bool} {P L R F G : ℕ → ℕ}

theorem mark_safe (hz : z+2 ≤ n) (hx : X < n) (hl : Accepts n w L)
    (hr : Accepts n w R) (hf : Accepts n w F) (hg : Accepts n w G) :
    Live n (markCount w) (markRows n z w X L R F G) := by
  have hb := Nat.le_add_right n (countPair w)
  exact concat_safe (pair_safe hf hg false) (concat_safe
    (move_safe (hr.weaken hb) (hl.weaken hb) (hx.trans_le hb))
    (sumBody_safe (by omega) (by unfold countPair; omega) (by omega)))

theorem mark_before (hx : X < n) (hp : Accepts n w P) :
    Accepts (n+markCount w) (w+(1+(w+(w+1)))) (markWord n w X P) := by
  have h₁ : Accepts (n+markCount w) 1 (fun _ => X) :=
    fun _ _ => hx.trans_le (Nat.le_add_right _ _)
  have h₂ : Accepts (n+markCount w) 1 (fun _ => n+countPair w+4*w+7) := by
    intro i hi
    change n+countPair w+4*w+7 < n+markCount w
    unfold markCount
    omega
  exact join_safe (hp.weaken (Nat.le_add_right _ _)) (join_safe h₁
    (join_safe ((moved_before (n+countPair w) w).weaken (by unfold markCount; omega))
      (join_safe ((pair_before n w).weaken (by unfold markCount; omega)) h₂)))

theorem mark_index {i : ℕ} (hi : i ≤ 2*m) (hp : Encodes v (bits m) P i) :
    Reads v P (code (Capacity.idx m i)) := by
  apply (reads_word (fin_numbered _)).mpr
  rw [Capacity.idx_val _ hi]
  exact hp

theorem mark_run (q : QueryScan.Input m a) (i : Fin m) (hz : FixedPair v z)
    (hx : v X = (q i).2) (hp : Encodes v (bits m) P (pair q i).val)
    (hl : Encodes v (bits m) L (before q i false)) (hr : Encodes v (bits m) R (before q i true))
    (hf : Encodes v (bits m) F (freq q i false)) (hg : Encodes v (bits m) G (freq q i true))
    (h : Runs n (markCount (bits m)) (markRows n z (bits m) X L R F G) v) :
    Reads v (markWord n (bits m) X P) (code (marks q i)) := by
  obtain ⟨hm, ht⟩ := concat_run h
  obtain ⟨hv, ha⟩ := concat_run ht
  have hfreq (b : Bool) := QueryScan.freq_le q i b
  have hsize (b : Bool) : freq q i b < 2^bits m :=
    (show freq q i b < 2*m+1 by have := hfreq b; omega).trans_le
      (Nat.le_pow_clog (by decide) _)
  have hc := compare_result (concat_run hm).1 hf hg (hsize false) (hsize true)
  have hlen : Encodes v (bits m) (pairResult n (bits m)) (len q i) :=
    pair_action hm hf hg (hsize false) (hsize true)
  have hpos : Encodes v (bits m) (moved (n+countPair (bits m))) (pos q i) := by
    have hv' := move_result hv hr hl
    rw [hx] at hv'
    change Encodes v _ _ (before q i (q i).2)
    cases he : (q i).2 <;> rw [he] at hv' <;> exact hv'
  have ha' : Reads v (fun _ => n+countPair (bits m)+4*bits m+7) (code (anchor q i)) := by
    intro j
    change v (n+countPair (bits m)+4*bits m+7) = anchor q i
    rw [(sumBody_run ha).1,hx,hc,hz.2,anchor]
    cases (q i).2 <;> cases decide (freq q i false < freq q i true) <;> rfl
  have hside : Reads v (fun _ => X) (code (q i).2) := fun _ => hx
  have hpos' : pos q i ≤ 2*m := by
    change before q i (q i).2 ≤ 2*m
    have hd := QueryScan.through_le q i (q i).2
    rw [QueryScan.add] at hd
    omega
  have hlen' : len q i ≤ 2*m := by
    exact (max_le (hfreq false) (hfreq true)).trans (by omega)
  exact (mark_index (m:=m) (by omega) hp).paired (hside.paired
    ((mark_index hpos' hpos).paired ((mark_index hlen' hlen).paired ha')))

end

section
variable {n z w X : ℕ → ℕ} {P L R F G : ℕ → ℕ → ℕ}

theorem markCount_fast (hw : Fast w) : Fast (fun q => markCount (w q)) :=
  nplus (countPair_fast hw) (nplus (nprod (fast_const 4) hw) (fast_const 9))

set_option maxHeartbeats 1200000 in
theorem markWord_fast (hn : Fast n) (hw : Fast w) (hx : Fast X) (hp : TableBits P) :
    TableBits (fun q => markWord (n q) (w q) (X q) (P q)) := by
  have hb := nplus hn (countPair_fast hw)
  let side : ℕ → ℕ → ℕ := fun q _ => X q
  let anc : ℕ → ℕ → ℕ := fun q _ => n q+countPair (w q)+4*w q+7
  let mx : ℕ → ℕ → ℕ := fun q => pairResult (n q) (w q)
  let pre : ℕ → ℕ → ℕ := fun q => moved (n q+countPair (w q))
  let last : ℕ → ℕ → ℕ := fun q => joinAt (w q) (mx q) (anc q)
  let mid : ℕ → ℕ → ℕ := fun q => joinAt (w q) (pre q) (last q)
  let tail : ℕ → ℕ → ℕ := fun q => joinAt 1 (side q) (mid q)
  intro i hi
  refine joinAt_fast (A:=P) (B:=tail) hw hp ?_ hi
  intro j hj
  refine joinAt_fast (A:=side) (B:=mid) (fast_const 1) (fun {_} _ => hx) ?_ hj
  intro k hk
  refine joinAt_fast (A:=pre) (B:=last) hw (fun {_} hi => moved_fast hb hi) ?_ hk
  intro u hu
  exact joinAt_fast (A:=mx) (B:=anc) hw (pairResult_fast hn hw)
    (fun {_} _ => nplus (nplus hb (nprod (fast_const 4) hw)) (fast_const 7)) hu

theorem markRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hx : Fast X)
    (hl : TableBits L) (hr : TableBits R) (hf : TableBits F) (hg : TableBits G) :
    TableRows (fun q => markRows (n q) (z q) (w q) (X q) (L q) (R q) (F q) (G q)) := by
  have hb := nplus hn (countPair_fast hw)
  have hm := nprod (fast_const 4) hw
  intro i hi
  apply concat_fast (countPair_fast hw) (pairRows_fast hn hw (fast_const false) hf hg) _ hi
  intro j hj
  exact concat_fast hm (move_fast hb hx hr hl)
    (sumBody_fast (nplus hb hm) hx (nplus hn (nprod (fast_const 7) hw))
      (nplus hz (fast_const 1))) hj

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Stage
section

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

theorem stage_count (w : ℕ) : stageCount w = 24*w+2 := by
  unfold stageCount sumFee
  omega

theorem stage_bound (w : ℕ) : stageCount w ≤ QueryKey.stageFee w := by
  rw [stage_count, QueryKey.stageFee]
  ring_nf
  omega

theorem stage_lower_before (n w : ℕ) :
    Accepts (n+stageCount w) w (moved (lowerStart n w)) := by
  exact (moved_before _ _).weaken (by unfold lowerStart cmpStart stageCount; omega)

theorem stage_upper_before (n w : ℕ) :
    Accepts (n+stageCount w) w (moved (upperStart n w)) := by
  exact (moved_before _ _).weaken (by unfold upperStart lowerStart cmpStart stageCount; omega)

section
variable {n z w : ℕ} {X L U : ℕ → ℕ} {v : ℕ → Bool} {x l u : BitVec w}

theorem mid_stores (hz : FixedPair v z) (hs : Stores v (sumWord n) x) :
    Stores v (midWord n z w) (x >>> 1) := by
  intro i hi
  rw [midWord, beyond, zeroHigh, BitVec.getLsbD_ushiftRight]
  split
  · exact hs _ ‹_›
  · rw [hz.1, BitVec.getLsbD_of_ge _ _ (by omega)]

theorem stage_safe (hz : z < n) (hx : Accepts n w X) (hl : Accepts n w L)
    (hu : Accepts n w U) : Live n (stageCount w) (stageRows n z w X L U) := by
  have ha : n ≤ cmpStart n w := Nat.le_add_right _ _
  have hb : cmpStart n w ≤ lowerStart n w := Nat.le_add_right _ _
  have hc : lowerStart n w ≤ upperStart n w := Nat.le_add_right _ _
  have hm : Accepts (cmpStart n w) w (midWord n z w) :=
    beyond_safe (zeroHigh_safe (hz.trans_le ha) (sum_before n w) (1+w)) le_rfl
  have ht : cmpStart n w + 7*w < lowerStart n w := by unfold lowerStart; omega
  exact concat_safe (sum_safe hl hu)
    (concat_safe (compare_safe (hx.weaken ha) hm)
      (concat_safe (move_safe (hl.weaken (ha.trans hb)) (hm.weaken hb) ht)
        (move_safe (hm.weaken (hb.trans hc)) (hu.weaken (ha.trans (hb.trans hc))) (ht.trans_le hc))))

theorem stage_run (hz : FixedPair v z) (hx : Stores v X x) (hl : Stores v L l)
    (hu : Stores v U u) (h : Runs n (stageCount w) (stageRows n z w X L U) v) :
    Stores v (moved (lowerStart n w)) (QueryKey.step w (x,l,u)).2.1 ∧
    Stores v (moved (upperStart n w)) (QueryKey.step w (x,l,u)).2.2 := by
  obtain ⟨hs, h₁⟩ := concat_run h
  obtain ⟨ht, h₂⟩ := concat_run h₁
  obtain ⟨ha, hb⟩ := concat_run h₂
  have hm := mid_stores hz (sum_run hl hu hs)
  have he : v (cmpStart n w + 7*w) = x.ult ((l+u) >>> 1) := by
    rw [BitVec.ult_eq_decide]
    exact compare_result ht (stores_nat.mp hx) (stores_nat.mp hm) x.isLt (((l+u) >>> 1) : BitVec w).isLt
  have hL := move_stores ha hl hm
  have hU := move_stores hb hm hu
  rw [he] at hL hU
  dsimp only [QueryKey.step]
  split
  · rename_i htest
    rw [if_pos htest] at hL hU
    exact ⟨hL, hU⟩
  · rename_i htest
    rw [if_neg htest] at hL hU
    exact ⟨hL, hU⟩

end

section
variable {n z w : ℕ → ℕ} {X L U : ℕ → ℕ → ℕ}

theorem stageCount_fast (hw : Fast w) : Fast (fun q => stageCount (w q)) := by
  simp only [stage_count]
  exact nplus (nprod (fast_const 24) hw) (fast_const 2)

theorem lowerStart_fast (hn : Fast n) (hw : Fast w) :
    Fast (fun q => lowerStart (n q) (w q)) :=
  nplus (nplus hn (sumFee_fast hw)) (nplus (fast_const 1) (nprod (fast_const 7) hw))

theorem upperStart_fast (hn : Fast n) (hw : Fast w) :
    Fast (fun q => upperStart (n q) (w q)) :=
  nplus (lowerStart_fast hn hw) (nprod (fast_const 4) hw)

theorem stageRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w)
    (hx : TableBits X) (hl : TableBits L) (hu : TableBits U) :
    TableRows (fun q => stageRows (n q) (z q) (w q) (X q) (L q) (U q)) := by
  have hm : TableBits (fun q => midWord (n q) (z q) (w q)) :=
    beyond_fast (fast_const 1) (zeroHigh_fast hz hw (sumWord_fast hn))
  have ht := nplus hn (sumFee_fast hw)
  have hc := nplus ht (nprod (fast_const 7) hw)
  intro i hi
  apply concat_fast (sumFee_fast hw) (sumRows_fast hn hl hu) _ hi
  intro j hj
  apply concat_fast (nplus (fast_const 1) (nprod (fast_const 7) hw)) (compare_fast ht hx hm) _ hj
  intro k hk
  exact concat_fast (nprod (fast_const 4) hw) (move_fast (lowerStart_fast hn hw) hc hl hm)
    (move_fast (upperStart_fast hn hw) hc hm hu) hk

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Multiply
section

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
    mulBase n w (i+1) = mulBase n w i+4*w+sumFee w := by
  simp only [mulBase,mulStep,Nat.mul_succ,Nat.add_assoc]

theorem mulPart_before (n w i : ℕ) : Accepts (mulBase n w (i+1)) w (mulPart n w i) := by
  rw [mulBase_next]
  exact sum_before _ _
theorem mul_before (n w : ℕ) : Accepts (n+mulFee w) w (mulWord n w) := mulPart_before _ _ _

theorem mulPrior_before (hz : z < n) (w i : ℕ) : Accepts (mulBase n w i) w (mulPrior n z w i) := by
  cases i with
  | zero =>
    rw [mulPrior,if_pos rfl]
    exact fun _ _ => hz.trans_le (Nat.le_add_right _ _)
  | succ i =>
    rw [mulPrior,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    exact mulPart_before _ _ _

theorem mul_safe (hz : z < n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (mulFee w) (mulRows n z w X Y) := by
  apply tile_safe
  intro i hi
  have he : n ≤ mulBase n w i := Nat.le_add_right _ _
  apply concat_safe
  · exact move_safe ((shifted_safe hz hx i).weaken he) (fun _ _ => hz.trans_le he)
      ((zeroHigh_safe hz hy _ i hi).trans_le he)
  · exact sum_safe ((mulPrior_before hz w i).weaken (Nat.le_add_right _ _)) (moved_before _ _)

theorem mulPart_run (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (mulFee w) (mulRows n z w X Y) v) (i : ℕ) (hi : i ≤ w) :
    Stores v (mulPart n w i) (x.mulRec y i) := by
  induction i with
  | zero =>
    obtain ⟨hf,hg⟩ := concat_run (tile_run h 0 (Nat.zero_lt_succ w))
    have hm := move_stores hf (shifted_stores hz hx 0) (zero_stores hz w)
    have he := zeroHigh_stores hz hy (w+1) 0 (Nat.zero_lt_succ w)
    rw [he,BitVec.getLsbD_setWidth,decide_eq_true (Nat.zero_lt_succ w),Bool.true_and,
      BitVec.shiftLeft_zero,← BitVec.mulRec_zero_eq] at hm
    rw [mulPrior,if_pos rfl] at hg
    simpa only [zero_add,mulPart,mulBase] using sum_run (zero_stores hz w) hm hg
  | succ i ih =>
    obtain ⟨hf,hg⟩ := concat_run (tile_run h (i+1) (Nat.succ_le_succ hi))
    have hm := move_stores hf (shifted_stores hz hx (i+1)) (zero_stores hz w)
    have he := zeroHigh_stores hz hy (w+1) (i+1) (Nat.succ_le_succ hi)
    rw [he,BitVec.getLsbD_setWidth,decide_eq_true (show i+1 < w+1 by omega),Bool.true_and] at hm
    rw [mulPrior,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one] at hg
    rw [BitVec.mulRec_succ_eq]
    exact sum_run (ih (by omega)) hm hg

theorem mul_run (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (mulFee w) (mulRows n z w X Y) v) :
    Stores v (mulWord n w) (x*y) := by
  rw [BitVec.mul_eq_mulRec]
  exact mulPart_run hz hx hy h w le_rfl

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Window
section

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

theorem window_count (d k : ℕ) : windowCount d k = (24*bits d+2)*k := by
  rw [windowCount, stage_count]

theorem window_bound (d k : ℕ) : windowCount d k ≤ QueryKey.tableFee d k := by
  rw [windowCount, Nat.mul_comm, QueryKey.tableFee]
  exact (Nat.mul_le_mul_left k (stage_bound _)).trans (Nat.le_add_left _ _)

section
variable {n z d k : ℕ} {X : ℕ → ℕ} {v : ℕ → Bool}

theorem lower_before (hz : z+2 ≤ n) (d k : ℕ) :
    Accepts (n+windowCount d k) (bits d) (lowerWord n z d k) := by
  cases k with
  | zero =>
    rw [lowerWord, if_pos rfl]
    exact (fixedWord_safe z 0 _).weaken (hz.trans (Nat.le_add_right _ _))
  | succ i =>
    rw [lowerWord, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one,
      windowCount, Nat.mul_succ, ← Nat.add_assoc]
    exact stage_lower_before _ _

theorem upper_before (hz : z+2 ≤ n) (d k : ℕ) :
    Accepts (n+windowCount d k) (bits d) (upperWord n z d k) := by
  cases k with
  | zero =>
    rw [upperWord, if_pos rfl]
    exact (fixedWord_safe z d _).weaken (hz.trans (Nat.le_add_right _ _))
  | succ i =>
    rw [upperWord, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one,
      windowCount, Nat.mul_succ, ← Nat.add_assoc]
    exact stage_upper_before _ _

theorem window_safe (hz : z+2 ≤ n) (hx : Accepts n (bits d) X) (k : ℕ) :
    Live n (windowCount d k) (windowRows n z d X) := by
  apply tile_safe
  intro i hi
  have hb : n ≤ windowBase n d i := Nat.le_add_right _ _
  exact stage_safe ((show z < n by omega).trans_le hb) (hx.weaken hb)
    (lower_before hz d i) (upper_before hz d i)

theorem run_next (w k : ℕ) (s : QueryKey.Reg w) :
    QueryKey.run w (k+1) s = QueryKey.step w (QueryKey.run w k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ i ih => exact ih (QueryKey.step w s)

theorem registers_next (k : ℕ) (j : Fin d) :
    registers (k+1) j = QueryKey.step (bits d) (registers k j) := by
  have he (i : ℕ) :
      QueryKey.run (bits d) i (QueryKey.reg (bits d) j.val 0 d) = registers i j :=
    QueryKey.run_eq i (Nat.zero_le _) j.isLt le_rfl
  rw [← he (k+1), ← he k, run_next]

theorem window_run_prefix {j : Fin d} (hz : FixedPair v z)
    (hx : Stores v X (BitVec.ofNat (bits d) j.val))
    (h : Runs n (windowCount d k) (windowRows n z d X) v) (i : ℕ) (hi : i ≤ k) :
    Stores v (lowerWord n z d i) (registers i j).2.1 ∧
    Stores v (upperWord n z d i) (registers i j).2.2 := by
  induction i with
  | zero =>
    rw [lowerWord, upperWord, if_pos rfl, if_pos rfl]
    exact ⟨const_stores hz 0 (bits d), const_stores hz d (bits d)⟩
  | succ i ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    rw [registers_next, lowerWord, upperWord, if_neg (Nat.succ_ne_zero _),
      if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]
    exact stage_run hz hx hl hu (tile_run h i hi)

theorem window_run {j : Fin d} (hz : FixedPair v z)
    (hx : Stores v X (BitVec.ofNat (bits d) j.val))
    (h : Runs n (windowCount d k) (windowRows n z d X) v) :
    Stores v (lowerWord n z d k) (registers k j).2.1 ∧
    Stores v (upperWord n z d k) (registers k j).2.2 :=
  window_run_prefix (j:=j) hz hx h k le_rfl

end

section
variable {n z d k : ℕ → ℕ} {X : ℕ → ℕ → ℕ}

theorem clog_fast : Fast (Nat.clog 2) := by
  have hs := SmallEraseTM.bits_small.binary.comp
    (nat_sub.comp ((fast_id (α:=ℕ)).pair (fast_const 1)))
  have he : (fun x : ℕ => SmallCycleControl.bits (x-1)) = Nat.clog 2 := by
    funext x
    change Nat.clog 2 (x-1+1) = _
    cases x <;> simp
  rw [← he]
  exact hs

theorem bits_fast (hd : Fast d) : Fast (fun q => bits (d q)) :=
  nplus (clog_fast.comp hd) (fast_const 2)

theorem windowCount_fast (hd : Fast d) (hk : Fast k) :
    Fast (fun q => windowCount (d q) (k q)) :=
  nprod (stageCount_fast (bits_fast hd)) hk

theorem windowBase_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => windowBase (n q) (d q) (k q)) :=
  nplus hn (windowCount_fast hd hk)

theorem lowerWord_fast (hn : Fast n) (hz : Fast z) (hd : Fast d) (hk : Fast k) :
    TableBits (fun q => lowerWord (n q) (z q) (d q) (k q)) := by
  intro i hi
  simp only [lowerWord, ite_apply]
  have hb := windowBase_fast hn hd (nat_sub.comp (hk.pair (fast_const 1)))
  exact fast_if_eq (z:=0) hk (fixedWord_fast hz (fast_const 0) hi)
    (moved_fast (lowerStart_fast hb (bits_fast hd)) hi)

theorem upperWord_fast (hn : Fast n) (hz : Fast z) (hd : Fast d) (hk : Fast k) :
    TableBits (fun q => upperWord (n q) (z q) (d q) (k q)) := by
  intro i hi
  simp only [upperWord, ite_apply]
  have hb := windowBase_fast hn hd (nat_sub.comp (hk.pair (fast_const 1)))
  exact fast_if_eq (z:=0) hk (fixedWord_fast hz hd hi)
    (moved_fast (upperStart_fast hb (bits_fast hd)) hi)

theorem windowRows_fast (hn : Fast n) (hz : Fast z) (hd : Fast d) (hx : TableBits X) :
    TableRows (fun q => windowRows (n q) (z q) (d q) (X q)) := by
  intro i hi
  apply tile_fast (stageCount_fast (bits_fast hd)) hi
  intro j r hj hr
  exact stageRows_fast (windowBase_fast hn hd hj) hz (bits_fast hd) hx
    (lowerWord_fast hn hz hd hj) (upperWord_fast hn hz hd hj) hr

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Multiply TM
section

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

theorem mulStep_fast (he : Fast e) : Fast (fun q => mulStep (e q)) :=
  nplus (nprod (fast_const 4) he) (sumFee_fast he)
theorem mulFee_fast (he : Fast e) : Fast (fun q => mulFee (e q)) :=
  nprod (mulStep_fast he) (nplus he (fast_const 1))
theorem mulBase_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    Fast (fun q => mulBase (l q) (e q) (i q)) :=
  nplus hl (nprod (mulStep_fast he) hi)
theorem mulPart_fast (hl : Fast l) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => mulPart (l q) (e q) (i q)) :=
  fun {_} hj => sumWord_fast (nplus (mulBase_fast hl he hi) (nprod (fast_const 4) he)) hj
theorem mulWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => mulWord (l q) (e q)) := fun {_} hj => mulPart_fast hl he he hj
theorem mulPrior_fast (hl : Fast l) (hf : Fast f) (he : Fast e) (hi : Fast i) :
    TableBits (fun q => mulPrior (l q) (f q) (e q) (i q)) := by
  intro j hj
  simp only [mulPrior,ite_apply]
  exact fast_if_eq (z:=0) hi hf (mulPart_fast hl he (nat_sub.comp (hi.pair (fast_const 1))) hj)

theorem mulLayer_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) (hi : Fast i) :
    TableRows (fun q => mulLayer (l q) (f q) (e q) (S q) (T q) (i q)) := by
  intro j hj
  have hb := mulBase_fast hl he hi
  have hw := nprod (fast_const 4) he
  exact concat_fast hw
    (move_fast hb (zeroHigh_fast hf he ht hi) (shifted_fast hf hi hs) (fun {_} _ => hf))
    (sumRows_fast (nplus hb hw) (mulPrior_fast hl hf he hi) (moved_fast hb)) hj

theorem mulRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => mulRows (l q) (f q) (e q) (S q) (T q)) := by
  intro j hj
  apply tile_fast (mulStep_fast he) hj
  intro a b ha hb
  exact mulLayer_fast hl hf he hs ht ha hb

theorem mulFee_bound (w : ℕ) : mulFee w ≤ 16*(w+1)^3 := by
  unfold mulFee mulStep sumFee
  ring_nf
  omega

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Full
section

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

theorem full_before (n d k : ℕ) : fullOut n d k < n+fullCount d k := by
  rw [fullCount,← Nat.add_assoc]
  exact flag_before _ _

theorem full_safe (hz : z+2 ≤ n) (hx : Accepts n (bits d) X) (k : ℕ) (a : Bool) :
    Live n (fullCount d k) (fullRows n z d k a X) := by
  have he := Nat.le_add_right n (windowCount d k)
  exact concat_safe (window_safe hz hx k)
    (flag_safe (hz.trans he) (hx.weaken he) (lower_before hz d k) (upper_before hz d k) a)

theorem full_run (hz : FixedPair v z) (hx : Stores v X (BitVec.ofNat (bits d) j.val))
    (hr : Runs n (fullCount d k) (fullRows n z d k a X) v) :
    v (fullOut n d k) = InteractionLayerWire.flagAt a (bits d) (registers k j) := by
  obtain ⟨hw,hf⟩ := concat_run hr
  obtain ⟨hl,hh⟩ := InteractionLayerWindow.window_run (j:=j) hz hx hw
  exact flag_run hz hx hl hh hf

theorem letter_safe (hu : Accepts n (Nat.clog 2 d) X) :
    Accepts (n+2) (bits d) (letter n d X) :=
  zeroHigh_safe (by omega) (hu.weaken (Nat.le_add_right _ _)) _

theorem letter_stores (hz : FixedPair v n) (hx : Encodes v (Nat.clog 2 d) X j.val) :
    Stores v (letter n d X) (BitVec.ofNat (bits d) j.val) := by
  have hs : Stores v X (RoutingCircuit.toBits j) := by
    rw [stores_nat,RoutingCircuit.toBits_val]
    exact hx
  have e : (RoutingCircuit.toBits j).setWidth (bits d) = BitVec.ofNat (bits d) j.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by unfold bits; omega),RoutingCircuit.toBits_val,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := QueryKey.capacity d; omega)]
  rw [← e]
  exact zeroHigh_stores hz hs _

theorem before (n d k : ℕ) : output n d k < n+count d k := by
  rw [count,← Nat.add_assoc]
  exact full_before _ _ _

theorem safe (hu : Accepts n (Nat.clog 2 d) X) (k : ℕ) (a : Bool) :
    Live n (count d k) (rows n d k a X) :=
  concat_safe (firstPair_safe n) (full_safe le_rfl (letter_safe hu) k a)

theorem result (hx : Encodes v (Nat.clog 2 d) X j.val)
    (hr : Runs n (count d k) (rows n d k a X) v) :
    v (output n d k) = InteractionLayerWire.flagAt a (bits d) (registers k j) := by
  obtain ⟨hp,hf⟩ := concat_run hr
  have hz := firstPair_run hp
  exact full_run hz (letter_stores hz hx) hf

theorem count_exact (d k : ℕ) :
    count d k = (24*bits d+2)*k + 32*bits d + 10 := by
  rw [count,fullCount,window_count,flag_exact]
  omega

theorem count_rate (hk : k ≤ Nat.clog 2 d) :
    count d k ≤ InteractionLayerWire.phaseRate d := by
  have h : k ≤ bits d := by unfold bits; omega
  have he := Nat.mul_le_mul_left (24*bits d+2) h
  rw [count_exact,InteractionLayerWire.phaseRate]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right he _) _) ?_
  ring_nf
  omega

end

section
variable {n z d k : ℕ → ℕ} {X : ℕ → ℕ → ℕ} {a : ℕ → Bool}

theorem fullCount_fast (hd : Fast d) (hk : Fast k) :
    Fast (fun q => fullCount (d q) (k q)) :=
  nplus (windowCount_fast hd hk) (flagCount_fast (bits_fast hd))

theorem fullOut_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => fullOut (n q) (d q) (k q)) :=
  flagOut_fast (nplus hn (windowCount_fast hd hk)) (bits_fast hd)

theorem fullRows_fast (hn : Fast n) (hz : Fast z) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hx : TableBits X) :
    TableRows (fun q => fullRows (n q) (z q) (d q) (k q) (a q) (X q)) := by
  have ht := windowCount_fast hd hk
  intro i hi
  exact concat_fast ht (windowRows_fast hn hz hd hx)
    (flagRows_fast (nplus hn ht) hz (bits_fast hd) ha hx
      (lowerWord_fast hn hz hd hk) (upperWord_fast hn hz hd hk)) hi

theorem letter_fast (hn : Fast n) (hd : Fast d) (hx : TableBits X) :
    TableBits (fun q => letter (n q) (d q) (X q)) :=
  zeroHigh_fast hn (clog_fast.comp hd) hx

theorem count_fast (hd : Fast d) (hk : Fast k) : Fast (fun q => count (d q) (k q)) :=
  nplus (fast_const 2) (fullCount_fast hd hk)

theorem output_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => output (n q) (d q) (k q)) :=
  fullOut_fast (nplus hn (fast_const 2)) hd hk

theorem rows_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast a) (hx : TableBits X) :
    TableRows (fun q => rows (n q) (d q) (k q) (a q) (X q)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (fullRows_fast (nplus hn (fast_const 2)) hn hd hk ha (letter_fast hn hd hx)) hi

end
end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Mux
section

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
    Live n 3 (muxBit n c d x y) := by
  intro i hi
  interval_cases i <;> norm_num [permitted, muxBit, nand] <;> omega

theorem muxBit_run (hd : v d = !(v c && v c)) (h : Runs n 3 (muxBit n c d x y) v) :
    v (n+2) = if v c then v x else v y := by
  have ha : v n = !(v c && v x) := h 0 (by decide)
  have hb : v (n+1) = !(v d && v y) := h 1 (by decide)
  have hf : v (n+2) = !(v n && v (n+1)) := h 2 (by decide)
  rw [hf, ha, hb, hd]
  cases v c <;> cases v x <;> cases v y <;> rfl

theorem mux_safe (hc : c < n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (1+3*w) (muxRows n c X Y) := by
  apply concat_safe (by intro i hi; simp only [permitted, nand]; omega)
  apply tile_safe
  intro i hi
  exact muxBit_safe (by omega) (by omega) ((hx i hi).trans_le (by omega))
    ((hy i hi).trans_le (by omega))

theorem mux_before (n w : ℕ) : Accepts (n+(1+3*w)) w (muxWord n) := by
  intro i hi
  unfold muxWord
  omega

theorem mux_run {a b : Bits w} (hx : Reads v X a) (hy : Reads v Y b)
    (h : Runs n (1+3*w) (muxRows n c X Y) v) :
    Reads v (muxWord n) (if v c then a else b) := by
  obtain ⟨hn,ht⟩ := concat_run h
  have he : v n = !(v c && v c) := hn 0 (by decide)
  intro i
  rw [muxWord, muxBit_run he (tile_run ht i.val i.isLt), hx i, hy i]
  split <;> rfl

end

section
variable {n c d x y i : ℕ → ℕ} {X Y : ℕ → ℕ → ℕ}

theorem muxBit_fast (hn : Fast n) (hc : Fast c) (hd : Fast d) (hx : Fast x) (hy : Fast y)
    (hi : Fast i) : Fast (fun q => muxBit (n q) (c q) (d q) (x q) (y q) (i q)) :=
  fast_if_eq (z:=0) hi (fast_nand hc hx) (fast_if_eq (z:=1) hi
    (fast_nand hd hy) (fast_nand hn (nplus hn (fast_const 1))))

theorem muxWord_fast (hn : Fast n) : TableBits (fun q => muxWord (n q)) :=
  fun {_} hi => nplus (nplus (nplus hn (fast_const 1)) (nprod (fast_const 3) hi)) (fast_const 2)

theorem muxRows_fast (hn : Fast n) (hc : Fast c) (hx : TableBits X) (hy : TableBits Y) :
    TableRows (fun q => muxRows (n q) (c q) (X q) (Y q)) := by
  intro i hi
  apply concat_fast (f:=fun q _ => nand (c q) (c q)) (fast_const 1) (fun {_} _ => fast_nand hc hc) _ hi
  intro j hj
  apply tile_fast (fast_const 3) hj
  intro a b ha hb
  exact muxBit_fast (nplus (nplus hn (fast_const 1)) (nprod (fast_const 3) ha))
    hc hn (hx ha) (hy ha) hb

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Restore
section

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

theorem mark_width (m : ℕ) : width (Mark m) = markWidth m := rfl

def restoreRows (n m : ℕ) (J Y : DataBank) :=
  stableRows n m (bits (m+1)) (markWidth m) J Y
def restoreBank (n m : ℕ) (J Y : DataBank) :=
  stableBank n m (bits (m+1)) (markWidth m) J Y
def restoreCount (m : ℕ) := stableCost m (bits (m+1)) (markWidth m)

theorem restore_safe (hj : Available n m (bits (m+1)) J)
    (hy : Available n m (markWidth m) Y) :
    Live n (restoreCount m) (restoreRows n m J Y) :=
  stable_safe ⟨hj,hy⟩

theorem restore_before (hj : Available n m (bits (m+1)) J)
    (hy : Available n m (markWidth m) Y) :
    Available (n+restoreCount m) m (markWidth m) (restoreBank n m J Y) := by
  intro i hi j h
  exact stable_before (X:=J) (Y:=Y) (m:=m) (a:=bits (m+1)) (b:=markWidth m)
    (n:=n) ⟨hj,hy⟩ i hi j (by unfold packedSize; omega)

theorem mark_bit (z : Mark m) (i : Fin (width (Mark m))) :
    (RectMark.addr z).val.testBit i.val = code z i := by
  have he : code (RectMark.addr z) (Fin.cast (SortedJoin.width_word (width (Mark m))).symm i) =
      code z i := congrFun ((RectMark.digits (width (Mark m))).apply_symm_apply (code z)) i
  rw [SortedJoin.code_word] at he
  exact he

theorem mark_reads {z : Mark m} {X : ℕ → ℕ} :
    Reads v X (code z) ↔ Encodes v (markWidth m) X (RectMark.addr z).val := by
  constructor
  · intro h i hi
    exact (h ⟨i,hi⟩).trans (mark_bit z ⟨i,hi⟩).symm
  · intro h i
    exact (h _ i.isLt).trans (mark_bit z i)

def originalRecords (σ : Equiv.Perm (Fin m)) (z : Fin m → Mark m) :
    RoutingRecord.Data (bits (m+1)) (markWidth m) m :=
  fun i => (⟨(σ i).val, (σ i).isLt.trans_le
    ((Nat.le_succ m).trans (Nat.le_pow_clog (by decide) (m+1)))⟩, RectMark.addr (z (σ i)))

theorem original_sorted (σ : Equiv.Perm (Fin m)) (z : Fin m → Mark m) :
    SortedBy (originalRecords σ z) σ.symm := by
  obtain ⟨τ,hs,ho,_⟩ := SortedJoin.stable_all (originalRecords σ z)
  have he : τ = Tuple.sort σ := by
    apply Tuple.eq_sort_iff.mpr
    refine ⟨fun i j h => ho i j h, ?_⟩
    intro i j h hh
    exact (h.ne (τ.injective (σ.injective hh))).elim
  have hf : σ.symm = Tuple.sort σ := by
    apply Tuple.eq_sort_iff.mpr
    constructor
    · intro i j h
      change σ (σ.symm i) ≤ σ (σ.symm j)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · intro i j h hh
      exact (h.ne (σ.symm.injective (σ.injective hh))).elim
  rw [hf, ← he]
  exact hs

theorem restore_run (σ : Equiv.Perm (Fin m)) (z : Fin m → Mark m)
    (hj : ∀ i : Fin m, Encodes v (bits (m+1)) (J i.val) (σ i).val)
    (hy : ∀ i : Fin m, Reads v (Y i.val) (code (z (σ i))))
    (hr : Runs n (restoreCount m) (restoreRows n m J Y) v) (i : Fin m) :
    Reads v (restoreBank n m J Y i.val) (code (z i)) := by
  have hp : RecordInputs v (originalRecords σ z) J Y :=
    fun a => ⟨hj a, mark_reads.mp (hy a)⟩
  have ht := (stable_action hp hr σ.symm (original_sorted σ z) i).1
  have hu : Reads v (restoreBank n m J Y i.val) (code (z (σ (σ.symm i)))) :=
    mark_reads.mpr ht
  rwa [Equiv.apply_symm_apply] at hu

theorem restore_bound (hm : 1 < m) :
    restoreCount m ≤ 2 + m * (2 * (1+11*(packedSize (bits (m+1)) (markWidth m) m+1))*bits m^2) :=
  Nat.add_le_add_left (sort_limit hm _) 2

section
variable {n m : ℕ → ℕ} {J Y : ℕ → DataBank}

theorem markWidth_fast (hm : Fast m) : Fast (fun q => markWidth (m q)) := by
  have ht : Fast (fun q => QueryScan.bits (m q)) :=
    clog_fast.comp (nplus (nprod (fast_const 2) hm) (fast_const 1))
  exact nplus ht (nplus (fast_const 1) (nplus ht (nplus ht (fast_const 1))))

theorem restoreCount_fast (hm : Fast m) : Fast (fun q => restoreCount (m q)) :=
  stableCost_fast hm (clog_fast.comp (nplus hm (fast_const 1))) (markWidth_fast hm)

theorem restoreRows_fast (hn : Fast n) (hm : Fast m) (hj : BinaryBank J) (hy : BinaryBank Y) :
    TableRows (fun q => restoreRows (n q) (m q) (J q) (Y q)) :=
  stableRows_fast hn hm (clog_fast.comp (nplus hm (fast_const 1))) (markWidth_fast hm) hj hy

theorem restoreBank_fast (hn : Fast n) (hm : Fast m) (hj : BinaryBank J) (hy : BinaryBank Y) :
    BinaryBank (fun q => restoreBank (n q) (m q) (J q) (Y q)) :=
  stableBank_fast hn hm (clog_fast.comp (nplus hm (fast_const 1))) (markWidth_fast hm) hj hy

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Static
section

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
    (i : ℕ) (hi : i < m) : atSite w (packSites w m f) i = f i := by
  induction m generalizing f i with
  | zero => omega
  | succ m ih =>
    have h₀ := h 0 (by omega)
    cases i with
    | zero =>
      rw [atSite, packSites, Nat.mul_zero, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀]
    | succ i =>
      rw [atSite, packSites, Nat.mul_succ, add_comm (w*i), pow_add,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt h₀, Nat.zero_add]
      exact ih (f:=fun i => f (i+1)) (fun i hi => h (i+1) (by omega)) i (by omega)

theorem pack_bound {w m : ℕ} {f : ℕ → ℕ} (h : ∀ i < m, f i < 2^w) :
    packSites w m f < 2^(w*m) := by
  induction m generalizing f with
  | zero => simp [packSites]
  | succ m ih =>
    have h₀ := h 0 (by omega)
    have h' := ih (f:=fun j => f (j+1)) (fun i hi => h _ (by omega))
    rw [packSites, Nat.mul_succ, add_comm (w*m), pow_add]
    have ht := Nat.mul_le_mul_left (2^w) h'
    rw [Nat.mul_succ] at ht
    omega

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
    ∀ i < m, siteList e r i < 2^bits m := by
  intro i hi
  rw [siteList, dif_pos hi]
  exact (Fin.isLt _).trans_le (Nat.le_pow_clog (by decide) (m+1))

omit [Fintype S] [DecidableEq S] in
theorem boolList_lt (e : Fin m ≃ S) (F : S → Bool) :
    ∀ i < m, boolList e F i < 2^1 := by
  intro i hi
  rw [boolList, dif_pos hi]
  cases F (e ⟨i,hi⟩) <;> decide

theorem siteID_eq (e : Fin m ≃ S) (r : QueryKey.Layer S d) (i : Fin m) :
    siteID m (siteCode e r) i.val = (QueryKey.index e (QueryKey.arms r (e i))).val := by
  rw [siteID, siteCode, at_packed (siteList_lt e r) i.val i.isLt, siteList, dif_pos i.isLt]

omit [Fintype S] [DecidableEq S] in
theorem siteBool_eq (e : Fin m ≃ S) (F : S → Bool) (i : Fin m) :
    siteBool (boolCode e F) i.val = F (e i) := by
  rw [siteBool, boolCode, at_packed (boolList_lt e F) i.val i.isLt, boolList, dif_pos i.isLt]
  change decide ((F (e i)).toNat = 1) = _
  cases F (e i) <;> rfl

end

theorem div_clamp (x j : ℕ) : x / 2^j = x / 2^(min j (bits x)) := by
  rcases le_total j (bits x) with h | h
  · rw [min_eq_left h]
  · have ht : x < 2^bits x := Nat.le_pow_clog (by decide) (x+1)
    have hu := ht.trans_le (Nat.pow_le_pow_right (by decide) h)
    rw [min_eq_right h, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt ht]

section
variable {m w P i : ℕ → ℕ}

theorem atSite_fast (hw : Small w) (hp : Fast P) (hi : Fast i) :
    Fast (fun q => atSite (w q) (P q) (i q)) := by
  have hc := small_of_cap (min_binary (nprod hw.binary hi) (bits_small.binary.comp hp))
    (bits_small.comp hp) (fun q => min_le_right _ _)
  have he := TMDiv.nat_mod.comp
    ((TMDiv.nat_div.comp (hp.pair (A2TMSqrt.power hc))).pair (A2TMSqrt.power hw))
  have h : (fun q => atSite (w q) (P q) (i q)) =
      (fun q => P q / 2^(min (w q*i q) (bits (P q))) % 2^(w q)) := by
    funext q
    rw [atSite, div_clamp (P q) (w q*i q)]
  rw [h]
  exact he

theorem siteID_fast (hm : Fast m) (hp : Fast P) :
    TableBits (fun q => siteID (m q) (P q)) :=
  fun {_} hi => atSite_fast (bits_small.comp hm) hp hi

theorem siteBool_fast (hp : Fast P) (hi : Fast i) :
    Fast (fun q => siteBool (P q) (i q)) :=
  EffectiveLibraryBinary.nat_eq.comp ((atSite_fast (Small.const 1) hp hi).pair (fast_const 1))

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Minus
section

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

theorem invert_safe (hy : Accepts n w Y) : Live n w (invertRows Y) :=
  fun i hi _ => ⟨(hy i hi).trans_le (Nat.le_add_right _ _),(hy i hi).trans_le (Nat.le_add_right _ _)⟩
theorem invert_run (hy : Stores v Y y) (h : Runs n w (invertRows Y) v) :
    Stores v (fun i => n+i) (~~~y) := by
  intro j hj
  have he : v (n+j) = !(v (Y j) && v (Y j)) := h j hj
  rw [he,hy _ hj,BitVec.getLsbD_not,decide_eq_true hj,Bool.true_and,Bool.and_self]

theorem diff_before (n w : ℕ) : Accepts (n+diffFee w) w (diffWord n w) := by
  rw [diffFee,← Nat.add_assoc,← Nat.add_assoc]
  exact sum_before _ _
theorem diff_safe (hz : z+2 ≤ n) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (diffFee w) (diffRows n z w X Y) :=
  concat_safe (invert_safe hy) (concat_safe
    (sum_safe (seq_at n w) ((fixedWord_safe z 1 w).weaken (hz.trans (Nat.le_add_right _ _))))
    (sum_safe (hx.weaken ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (sum_before _ _)))
theorem diff_run (hz : FixedPair v z) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (diffFee w) (diffRows n z w X Y) v) :
    Stores v (diffWord n w) (x-y) := by
  obtain ⟨hf,hg⟩ := concat_run h
  obtain ⟨hu,ht⟩ := concat_run hg
  rw [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add]
  exact sum_run hx (sum_run (invert_run hy hf) (const_stores hz 1 w) hu) ht

theorem diffFee_fast (he : Fast e) : Fast (fun q => diffFee (e q)) :=
  nplus he (nplus (sumFee_fast he) (sumFee_fast he))
theorem diffWord_fast (hl : Fast l) (he : Fast e) :
    TableBits (fun q => diffWord (l q) (e q)) :=
  fun {_} hi => sumWord_fast (nplus (nplus hl he) (sumFee_fast he)) hi
theorem diffRows_fast (hl : Fast l) (hf : Fast f) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => diffRows (l q) (f q) (e q) (S q) (T q)) := by
  intro j hj
  have hb := nplus hl he
  apply concat_fast (f:=fun q => invertRows (T q)) he (fun {_} hi => fast_nand (ht hi) (ht hi)) _ hj
  intro r hr
  exact concat_fast (sumFee_fast he)
    (sumRows_fast (S:=fun q i => l q+i) hb (fun {_} hi => nplus hl hi) (fixedWord_fast hf (fast_const 1)))
    (sumRows_fast (nplus hb (sumFee_fast he)) hs (sumWord_fast hb)) hr

theorem diffFee_bound (w : ℕ) : diffFee w ≤ SmallProbability.minusPrice w := by
  unfold diffFee sumFee SmallProbability.minusPrice
  ring_nf
  omega

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Emit
section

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
      (circuit hx k a).length ≤ 12*count d k+1 :=
  emit_bounds (Nat.lt_succ_self _) (safe hx k a) (before _ _ _)

theorem circuit_xor {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a b : Bool) :
    run (circuit hx k a) (ket (latched x b (memory d k))) =
      ket (latched x (b ^^ answer k a j) (memory d k)) := by
  apply xor_run
  intro v hv hr
  apply result (j:=j) _ hr
  intro i hi
  exact (hv ⟨_,hx i hi⟩).trans (h i hi)

theorem circuit_unxor {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a b : Bool) :
    run (dagger (circuit hx k a)) (ket (latched x (b ^^ answer k a j) (memory d k))) =
      ket (latched x b (memory d k)) := by
  rw [← circuit_xor h,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem latched_clean (x : Bits n) (w : ℕ) :
    latched x false w = join x (zeros (1+w)) := by
  unfold latched
  refine congrArg (join x) ?_
  apply bits_ext
  · intro i
    rw [join_left]
    rfl
  · intro i
    rw [join_right]
    rfl

theorem circuit_run {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j) (k : ℕ) (a : Bool) :
    run (circuit hx k a) (ket (join x (zeros (scratch d k)))) =
      ket (latched x (answer k a j) (memory d k)) := by
  simpa only [scratch,latched_clean,Bool.false_xor] using circuit_xor h k a false

theorem circuit_erase {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j) (k : ℕ) (a : Bool) :
    run (dagger (circuit hx k a)) (ket (latched x (answer k a j) (memory d k))) =
      ket (join x (zeros (scratch d k))) := by
  simpa only [scratch,latched_clean,Bool.false_xor] using circuit_unxor h k a false

end

section
variable {n d k : ℕ → ℕ} {a : ℕ → Bool} {X : ℕ → ℕ → ℕ}

theorem memory_fast (hd : Fast d) (hk : Fast k) :
    Fast (fun q => memory (d q) (k q)) :=
  nplus (count_fast hd hk) (fast_const 1)

theorem scratch_fast (hd : Fast d) (hk : Fast k) :
    Fast (fun q => scratch (d q) (k q)) :=
  nplus (fast_const 1) (memory_fast hd hk)

theorem room_fast (hn : Fast n) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => room (n q) (d q) (k q)) :=
  nplus hn (scratch_fast hd hk)

theorem circuit_print (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast a)
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q)) :
    Uniform parameters (fun q => room (n q) (d q) (k q))
      (fun q => circuit (hx q) (k q) (a q)) :=
  emit_uniform (R:=fun q => rows (n q) (d q) (k q) (a q) (X q))
    hn (memory_fast hd hk) (count_fast hd hk)
    (rows_fast (hn.comp TMPair.unpair.fst) (hd.comp TMPair.unpair.fst)
      (hk.comp TMPair.unpair.fst) (ha.comp TMPair.unpair.fst) hX)
    (output_fast hn hd hk) (fun _ => Nat.lt_succ_self _)
    (fun q => safe (hx q) _ _) (fun _ => before _ _ _)

theorem erase_print (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast a)
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q)) :
    Uniform parameters (fun q => room (n q) (d q) (k q))
      (fun q => dagger (circuit (hx q) (k q) (a q))) :=
  TMAdjoint.uniform_dagger (circuit_print hn hd hk ha hX hx)
end

theorem single_in (d : ℕ) : Accepts (Nat.clog 2 d) (Nat.clog 2 d) id := fun _ h => h

theorem single_holds {d : ℕ} (j : Fin d) : Holds (single_in d) (BitCircuit.code j) j :=
  fun i hi => LabelRankBits.code_fin j ⟨i,hi⟩

def single (d k : ℕ) (a : Bool) := circuit (single_in d) k a

theorem single_run {d : ℕ} (j : Fin d) (k : ℕ) (a : Bool) :
    run (single d k a) (ket (join (BitCircuit.code j) (zeros (scratch d k)))) =
      ket (latched (BitCircuit.code j) (answer k a j) (memory d k)) :=
  circuit_run (single_holds j) k a

theorem single_erase {d : ℕ} (j : Fin d) (k : ℕ) (a : Bool) :
    run (dagger (single d k a)) (ket (latched (BitCircuit.code j) (answer k a j) (memory d k))) =
      ket (join (BitCircuit.code j) (zeros (scratch d k))) :=
  circuit_erase (single_holds j) k a

def request (d k : ℕ) (a : Bool) := Nat.pair (Nat.pair d k) a.toNat
def requestWidth (q : ℕ) :=
  room (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.1.unpair.1 q.unpair.1.unpair.2
def program (q : ℕ) : Circuit (requestWidth q) :=
  single q.unpair.1.unpair.1 q.unpair.1.unpair.2 (decide (0 < q.unpair.2))

theorem request_ok (d k : ℕ) (a : Bool) :
    (⟨requestWidth (request d k a),program (request d k a)⟩ : Σ n, Circuit n) =
      ⟨room (Nat.clog 2 d) d k,single d k a⟩ := by
  let f (u v : ℕ) (b : Bool) : Σ n, Circuit n := ⟨room (Nat.clog 2 u) u v,single u v b⟩
  have e (q : ℕ) : (⟨requestWidth q,program q⟩ : Σ n, Circuit n) =
      f q.unpair.1.unpair.1 q.unpair.1.unpair.2 (decide (0 < q.unpair.2)) := rfl
  rw [e,request,Nat.unpair_pair,Nat.unpair_pair]
  cases a <;> rfl

theorem program_print : Uniform parameters requestWidth program := by
  have h := TMPair.unpair.comp TMPair.unpair.fst
  exact circuit_print (X:=fun _ => id) (InteractionLayerWindow.clog_fast.comp h.fst) h.fst h.snd
    (EffectiveLibraryBinary.nat_lt.comp ((fast_const 0).pair TMPair.unpair.snd))
    (fun {_} hi => hi) (fun _ => single_in _)

theorem program_erase_print :
    Uniform parameters requestWidth (fun q => dagger (program q)) :=
  TMAdjoint.uniform_dagger program_print

end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Choice
section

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
    choiceCount m d = 16*bits d + 3*keyBits m d + 3 := by
  unfold choiceCount stepCount sumFee
  omega

theorem choice_bound (m d : ℕ) : 2 + choiceCount m d ≤ QueryKey.choiceFee m d := by
  rw [choice_count, QueryKey.choiceFee]
  ring_nf
  omega

section
variable {n z m d : ℕ} {L U : ℕ → ℕ} {v : ℕ → Bool} {l h x : BitVec (bits d)}

theorem raw_safe (hz : z+2 ≤ n) (hl : Accepts n (bits d) L) (hh : Accepts n (bits d) U)
    (m a : ℕ) (u : Bool) : Accepts n (keyBits m d) (rawWord z m d a u L U) := by
  have hu : Accepts n 1 (fun _ => bitAddr z u) := by
    intro i hi
    unfold bitAddr
    split <;> dsimp only <;> omega
  exact join_safe (join_safe hu ((fixedWord_safe z a _).weaken hz)) (join_safe hl hh)

theorem raw_run (hz : FixedPair v z) (hl : Stores v L l) (hh : Stores v U h)
    (a : Fin (m+1)) (u : Bool) :
    Reads v (rawWord z m d a.val u L U) (code ((u,a),l,h)) := by
  have hu : Reads v (fun _ => bitAddr z u) (code u) := fun _ => bitAddr_run hz u
  have ha : Reads v (fixedWord z a.val) (code a) :=
    (reads_word (fin_numbered a)).mpr (fixedWord_run hz _ _)
  exact (hu.paired ha).paired ((stores_code.mp hl).paired (stores_code.mp hh))

theorem choice_before (hz : z+2 ≤ n) (m d : ℕ) (b : Bool) :
    Accepts (n+choiceCount m d) (keyBits m d+1) (choiceWord n z m d b) := by
  rw [choiceCount, ← Nat.add_assoc]
  apply join_safe (mux_before _ _)
  intro i hi
  unfold bitAddr
  split <;> dsimp only <;> omega

theorem choice_safe (hz : z+2 ≤ n) (hl : Accepts n (bits d) L) (hh : Accepts n (bits d) U)
    (m i a : ℕ) (u : Bool) : Live n (choiceCount m d) (choiceRows n z m d i a u L U) := by
  have hb := Nat.le_add_right n (stepCount (bits d))
  have he : Accepts n (bits d) (fun _ => z) := fun _ _ => (show z < n by omega)
  apply concat_safe (wide_safe hz hl hh)
  refine mux_safe ?_ ((raw_safe hz hl hh m a true).weaken hb)
    ((raw_safe hz he he m i false).weaken hb)
  split
  · exact step_before _ _
  · omega

theorem addr_reads {A : Type} [Encoding A] {a : A} (h : Reads v L (code a)) :
    Reads v L (code (RectMark.addr a)) := by
  intro i
  have he := congrFun ((RectMark.digits (width A)).apply_symm_apply (code a))
    (Fin.cast (SortedJoin.width_word (width A)) i)
  exact (h _).trans he.symm

theorem choice_run (hz : FixedPair v z) (hl : Stores v L l) (hh : Stores v U h)
    (x : BitVec (bits d)) (i : Fin m) (a : Fin (m+1)) (u b : Bool)
    (hr : Runs n (choiceCount m d) (choiceRows n z m d i.val a.val u L U) v) :
    Reads v (choiceWord n z m d b)
      (code (RectMark.addr (QueryKey.selectKey (d:=d) i a u b (x,l,h)).1,
        (QueryKey.selectKey (d:=d) i a u b (x,l,h)).2)) := by
  obtain ⟨hw,hm⟩ := concat_run hr
  have ha := raw_run hz hl hh a true
  have hi := raw_run (d:=d) hz (zero_stores hz _) (zero_stores hz _) i.castSucc false
  have ht := mux_run ha hi hm
  have hc : v (if u then stepOut n (bits d) else z) = (u && (l+1).ult h) := by
    cases u
    · exact hz.1
    · exact wide_run hz hl hh hw
  rw [hc] at ht
  have hx : Reads v (choiceKey n d)
      (code (QueryKey.selectKey (d:=d) i a u b (x,l,h)).1) := by
    simp only [QueryKey.selectKey, apply_ite BitCircuit.code]
    exact ht
  have hb : Reads v (fun _ => bitAddr z b) (code b) := fun _ => bitAddr_run hz b
  have hp := (addr_reads hx).paired hb
  rw [SortedJoin.width_word] at hp
  exact hp

end

section
variable {n z m d i a : ℕ → ℕ} {L U : ℕ → ℕ → ℕ} {u b : ℕ → Bool}

theorem keyBits_fast (hm : Fast m) (hd : Fast d) :
    Fast (fun q => keyBits (m q) (d q)) :=
  nplus (nplus (fast_const 1) (clog_fast.comp (nplus hm (fast_const 1))))
    (nplus (bits_fast hd) (bits_fast hd))

theorem rawWord_fast (hz : Fast z) (hm : Fast m) (hd : Fast d) (ha : Fast a)
    (hu : Fast u) (hl : TableBits L) (hh : TableBits U) :
    TableBits (fun q => rawWord (z q) (m q) (d q) (a q) (u q) (L q) (U q)) :=
  joinAt_fast (nplus (fast_const 1) (clog_fast.comp (nplus hm (fast_const 1))))
    (joinAt_fast (fast_const 1) (fun {_} _ => bitAddr_fast hz hu) (fixedWord_fast hz ha))
    (joinAt_fast (bits_fast hd) hl hh)

theorem choiceCount_fast (hm : Fast m) (hd : Fast d) :
    Fast (fun q => choiceCount (m q) (d q)) :=
  nplus (stepCount_fast (bits_fast hd))
    (nplus (fast_const 1) (nprod (fast_const 3) (keyBits_fast hm hd)))

theorem choiceWord_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hb : Fast b) :
    TableBits (fun q => choiceWord (n q) (z q) (m q) (d q) (b q)) :=
  joinAt_fast (keyBits_fast hm hd) (muxWord_fast (nplus hn (stepCount_fast (bits_fast hd))))
    (fun {_} _ => bitAddr_fast hz hb)

theorem choiceRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hi : Fast i) (ha : Fast a) (hu : Fast u) (hl : TableBits L) (hh : TableBits U) :
    TableRows (fun q => choiceRows (n q) (z q) (m q) (d q) (i q) (a q) (u q) (L q) (U q)) := by
  have hw := bits_fast hd
  have hc := stepCount_fast hw
  have he : TableBits (fun q => fun _ => z q) := fun {_} _ => hz
  intro j hj
  exact concat_fast hc (wideRows_fast hn hz hw hl hh)
    (muxRows_fast (nplus hn hc) (hu.branch (stepOut_fast hn hw) hz)
      (rawWord_fast hz hm hd ha (fast_const true) hl hh)
      (rawWord_fast hz hm hd hi (fast_const false) he he)) hj

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Bin
section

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
    Live n (testCount (bits m)) (testRows n z (bits m) i u A) := by
  unfold markWidth at ha
  have hl := (split_safe (split_safe (split_safe (split_safe ha).2).2).2).1
  have h₁ : n ≤ n+(1+7*bits m) := Nat.le_add_right _ _
  have h₂ : n ≤ n+(1+7*bits m)+(1+7*bits m) := by omega
  refine concat_safe (compare_safe (split_safe ha).1 ((fixedWord_safe z i _).weaken hz))
    (concat_safe (compare_safe ((fixedWord_safe z (u/2) _).weaken (hz.trans h₁)) (hl.weaken h₁))
      (concat_safe (compare_safe ((fixedWord_safe z u _).weaken (hz.trans h₂)) (hl.weaken h₂))
        (concat_safe ?_ ?_)))
  · apply select_safe <;> omega
  · apply select_safe <;> first | omega | (unfold afterTests; omega)

theorem test_before (n w : ℕ) : testAddr n w < n+testCount w := by
  unfold testAddr afterTests testCount
  omega

theorem test_run (hz : FixedPair v z) (a : Mark m) (hi : i < m) (hu : u ≤ 2*m)
    (ha : Reads v A (code a))
    (hr : Runs n (testCount (bits m)) (testRows n z (bits m) i u A) v) :
    v (testAddr n (bits m)) = qualifying i u a := by
  obtain ⟨h₁,h⟩ := concat_run hr
  obtain ⟨h₂,h⟩ := concat_run h
  obtain ⟨h₃,h⟩ := concat_run h
  obtain ⟨h₄,h₅⟩ := concat_run h
  have hpa : Reads v A (code (a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2)) := ha
  have hrw : Encodes v (bits m) A a.1.val := (reads_word (fin_numbered _)).mp hpa.parts.1
  have hlen : Encodes v (bits m) (lenField (bits m) A) a.2.2.2.1.val :=
    (reads_word (fin_numbered _)).mp hpa.parts.2.parts.2.parts.2.parts.1
  have hh : 2*m+1 ≤ 2^bits m := Nat.le_pow_clog (by decide) _
  have hh₁ := compare_result h₁ hrw (fixedWord_run hz i _) (a.1.isLt.trans_le hh) (by omega)
  have hh₂ := compare_result h₂ (fixedWord_run hz (u/2) _) hlen (by omega) (a.2.2.2.1.isLt.trans_le hh)
  have hh₃ := compare_result h₃ (fixedWord_run hz u _) hlen (by omega) (a.2.2.2.1.isLt.trans_le hh)
  unfold afterTests at h₅
  rw [testAddr,afterTests,select_result h₅,select_result h₄,hh₁,hh₂,hh₃,hz.1,qualifying,Primitives.inBin]
  by_cases h : a.1.val < i
  · simp [h]
  by_cases h' : u < a.2.2.2.1.val
  · simp [h,h',not_le_of_gt h']
  have he : u/2 < a.2.2.2.1.val ↔ u < 2*a.2.2.2.1.val := by omega
  simp [h,h',le_of_not_gt h',he]

end

section
variable {n z w i u : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

theorem lenField_fast (hw : Fast w) (ha : TableBits A) :
    TableBits (fun q => lenField (w q) (A q)) :=
  beyond_fast hw (beyond_fast (fast_const 1) (beyond_fast hw ha))

theorem testCount_fast (hw : Fast w) : Fast (fun q => testCount (w q)) := by
  have hc := nplus (fast_const 1) (nprod (fast_const 7) hw)
  exact nplus hc (nplus hc (nplus hc (fast_const 8)))

theorem testAddr_fast (hn : Fast n) (hw : Fast w) : Fast (fun q => testAddr (n q) (w q)) := by
  have hc := nplus (fast_const 1) (nprod (fast_const 7) hw)
  exact nplus (nplus (nplus (nplus (nplus hn hc) hc) hc) (fast_const 4)) (fast_const 3)

theorem testRows_fast (hn : Fast n) (hz : Fast z) (hw : Fast w) (hi : Fast i) (hu : Fast u)
    (ha : TableBits A) :
    TableRows (fun q => testRows (n q) (z q) (w q) (i q) (u q) (A q)) := by
  have hs := nprod (fast_const 7) hw
  have hc := nplus (fast_const 1) hs
  have hp := nplus hn hc
  have hq := nplus hp hc
  have ht := nplus hq hc
  have hl : TableBits (fun q => lenField (w q) (A q)) := lenField_fast hw ha
  intro j hj
  apply concat_fast hc (compare_fast hn ha (fixedWord_fast hz hi)) _ hj
  intro l hll
  apply concat_fast hc (compare_fast hp (fixedWord_fast hz
    (TMDiv.nat_div.comp (hu.pair (fast_const 2)))) hl) _ hll
  intro p hpp
  apply concat_fast hc (compare_fast hq (fixedWord_fast hz hu) hl) _ hpp
  intro t htt
  exact concat_fast (fast_const 4)
    (fun {_} hr => select_fast ht hz (nplus hp hs) (nplus hq hs) hr)
    (fun {_} hr => select_fast (nplus ht (fast_const 4)) hz (nplus ht (fast_const 3)) (nplus hn hs) hr)
    htt

end
end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Packet
section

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
    marksPackedBit q (rowAddress (markWidth m) i.val j.val) = code (q i) j := by
  have h : rowAddress (markWidth m) i.val j.val < m*markWidth m :=
    (rowAddress_lt i.isLt j.isLt).trans_eq (Nat.mul_comm _ _)
  have he : (⟨rowAddress (markWidth m) i.val j.val,h⟩ : Fin (m*markWidth m)) =
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    exact Nat.add_comm _ _
  rw [marksPackedBit,dif_pos h,he]
  exact SchurCode.pack_bit (m:=markWidth m) (fun i => code (q i)) i j

theorem marksIndex_cover (r : Fin (marksSpan m)) :
    ∃ i j, marksIndex i j = r.castSucc := by
  let p : Fin (m*markWidth m) := ⟨r.val,r.isLt.trans_eq (Nat.mul_comm _ _)⟩
  obtain ⟨⟨i,j⟩,he⟩ := (finProdFinEquiv : Fin m × Fin (markWidth m) ≃ Fin (m*markWidth m)).surjective p
  refine ⟨i,j,Fin.ext ?_⟩
  change markWidth m*i.val+j.val = r.val
  rw [Nat.add_comm]
  exact congrArg Fin.val he

theorem marksPacket_read (s : Bits (flatWidth n (marksSpan m) t)) (q : Fin m → QueryScan.Mark m)
    (i : Fin m) (j : Fin (markWidth m)) :
    marksPacket s q (flatOut n (marksSpan m) t (marksIndex i j)) = code (q i) j := by
  have h : (marksIndex i j).val < marksSpan m := rowAddress_lt i.isLt j.isLt
  rw [marksPacket,if_pos (by unfold flatOut; dsimp; omega)]
  change marksPackedBit q (n+1+(marksIndex i j).val-(n+1)) = _
  rw [Nat.add_sub_cancel_left]
  exact marksPackedBit_read q i j

/-- A physical row is read in the logical order of the capacity-packing
interface. No permutation is computed from the letters or the layer. -/
def marksAccessor (n m t : ℕ) :
    NandCompiler.Wires (BitCircuit.width (Fin m → QueryScan.Mark m)) (flatWidth n (marksSpan m) t) :=
  fun j =>
    let p := (BitCircuit.loc (Fin m) (markWidth m)).symm j
    flatOut n (marksSpan m) t (marksIndex p.1 p.2)

theorem marksAccessor_at (n t : ℕ) (i : Fin m) (j : Fin (markWidth m)) :
    marksAccessor n m t (BitCircuit.loc (Fin m) (markWidth m) (i,j)) =
      flatOut n (marksSpan m) t (marksIndex i j) := by
  unfold marksAccessor
  rw [Equiv.symm_apply_apply]

theorem marksAccessor_injective (n m t : ℕ) : Function.Injective (marksAccessor n m t) := by
  intro u v
  obtain ⟨⟨i,b⟩,rfl⟩ := (BitCircuit.loc (Fin m) (markWidth m)).surjective u
  obtain ⟨⟨j,c⟩,rfl⟩ := (BitCircuit.loc (Fin m) (markWidth m)).surjective v
  rw [marksAccessor_at,marksAccessor_at]
  intro h
  have he := congrArg Fin.val h
  change n+1+(markWidth m*i.val+b.val) = n+1+(markWidth m*j.val+c.val) at he
  have hp : finProdFinEquiv (i,b) = finProdFinEquiv (j,c) := by
    apply Fin.ext
    change b.val+markWidth m*i.val = c.val+markWidth m*j.val
    omega
  exact congrArg _ (finProdFinEquiv.injective hp)

theorem marksPacket_frame (s : Bits (flatWidth n (marksSpan m) t))
    (q : Fin m → QueryScan.Mark m) :
    Frame (marksAccessor n m t) s (marksPacket s q) := by
  intro i hi
  unfold marksPacket
  apply if_neg
  intro h
  let r : Fin (marksSpan m) := ⟨i.val-(n+1),by omega⟩
  obtain ⟨a,b,he⟩ := marksIndex_cover r
  apply hi (BitCircuit.loc (Fin m) (markWidth m) (a,b))
  rw [marksAccessor_at,he]
  exact Fin.ext (Nat.add_sub_of_le h.1)

theorem marksPacket_decodes (s : Bits (flatWidth n (marksSpan m) t))
    (q : Fin m → QueryScan.Mark m) :
    marksPacket s q ∘ marksAccessor n m t = code q := by
  funext j
  obtain ⟨⟨i,b⟩,rfl⟩ := (BitCircuit.loc (Fin m) (markWidth m)).surjective j
  exact (congrArg (marksPacket s q) (marksAccessor_at n t i b)).trans
    ((marksPacket_read s q i b).trans (BitCircuit.code_loc q i b).symm)

theorem marksPacket_pack (s : Bits (flatWidth n (marksSpan m) t))
    (q : Fin m → QueryScan.Mark m) (i : Fin (m*markWidth m)) :
    marksPacket s q ⟨n+1+i.val,by
      have h : i.val < marksSpan m := i.isLt.trans_eq (Nat.mul_comm _ _)
      unfold flatWidth scratchSize
      omega⟩ = SchurCode.pack (m:=markWidth m) (fun i => code (q i)) i := by
  have h : i.val < marksSpan m := i.isLt.trans_eq (Nat.mul_comm _ _)
  rw [marksPacket,if_pos (by dsimp; omega)]
  change marksPackedBit q (n+1+i.val-(n+1)) = _
  rw [Nat.add_sub_cancel_left, marksPackedBit,dif_pos i.isLt]

theorem marksPacket_last (s : Bits (flatWidth n (marksSpan m) t)) (q : Fin m → QueryScan.Mark m) :
    marksPacket s q (flatOut n (marksSpan m) t (Fin.last _)) =
      s (flatOut n (marksSpan m) t (Fin.last _)) := by
  rw [marksPacket,if_neg (by unfold flatOut; dsimp; omega)]

theorem marksPacket_unique {s y : Bits (flatWidth n (marksSpan m) t)}
    (q : Fin m → QueryScan.Mark m)
    (hf : Frame (flatOut n (marksSpan m) t) s y)
    (hl : y (flatOut n (marksSpan m) t (Fin.last _)) = s (flatOut n (marksSpan m) t (Fin.last _)))
    (ho : ∀ i j, y (flatOut n (marksSpan m) t (marksIndex i j)) = code (q i) j) :
    y = marksPacket s q := by
  funext i
  by_cases hi : ∃ j, flatOut n (marksSpan m) t j = i
  · obtain ⟨j,rfl⟩ := hi
    cases j using Fin.lastCases with
    | last => exact hl.trans (marksPacket_last s q).symm
    | cast j =>
      obtain ⟨a,b,he⟩ := marksIndex_cover j
      rw [← he,ho,marksPacket_read]
  · have hn : ¬ (n+1 ≤ i.val ∧ i.val < n+1+marksSpan m) := by
      intro h
      apply hi
      refine ⟨⟨i.val-(n+1),by omega⟩,Fin.ext ?_⟩
      exact Nat.add_sub_of_le h.1
    rw [marksPacket,if_neg hn]
    exact hf i (fun j he => hi ⟨j,he⟩)

end FourierSchur.InteractionLayerWindow

end
end

-- Interaction Layer Window Return
section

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
    Live n (markBatchCount m) (markBatchRows n z m X L R F G) := by
  apply tile_safe
  intro i hi
  have hb : n ≤ markBatchBase n m i := Nat.le_add_right _ _
  exact mark_safe (hz.trans hb) ((hx i hi).trans_le hb) ((hl i hi).weaken hb)
    ((hr i hi).weaken hb) ((hf i hi).weaken hb) ((hg i hi).weaken hb)

theorem mark_batch_before (hx : ∀ i < m, X i < n) (hp : Available n m (bits m) P) :
    Available (n+markBatchCount m) m (markWidth m) (markBatchBank n m X P) := by
  intro i hi
  have hb : n ≤ markBatchBase n m i := Nat.le_add_right _ _
  have he := Nat.mul_le_mul_left (markCount (bits m)) hi
  rw [Nat.mul_succ] at he
  exact (mark_before ((hx i hi).trans_le hb) ((hp i hi).weaken hb)).weaken
    (by unfold markBatchBase markBatchCount; omega)

theorem return_safe (hz : z+2 ≤ n) (hj : Available n m (SmallValid.bits (m+1)) J)
    (hx : ∀ i < m, X i < n) (hp : Available n m (bits m) P)
    (hl : Available n m (bits m) L) (hr : Available n m (bits m) R)
    (hf : Available n m (bits m) F) (hg : Available n m (bits m) G) :
    Live n (returnCount m) (returnRows n z m J X P L R F G) :=
  concat_safe (mark_batch_safe hz hx hl hr hf hg)
    (restore_safe (fun i hi => (hj i hi).weaken (Nat.le_add_right _ _)) (mark_batch_before hx hp))

theorem return_before (_hz : z+2 ≤ n) (hj : Available n m (SmallValid.bits (m+1)) J)
    (hx : ∀ i < m, X i < n) (hp : Available n m (bits m) P)
    (_hl : Available n m (bits m) L) (_hr : Available n m (bits m) R)
    (_hf : Available n m (bits m) F) (_hg : Available n m (bits m) G) :
    Available (n+returnCount m) m (markWidth m) (returnBank n z m J X P L R F G) := by
  rw [returnCount, ← Nat.add_assoc]
  exact restore_before (fun i hi => (hj i hi).weaken (Nat.le_add_right _ _)) (mark_batch_before hx hp)

theorem return_run (q : QueryScan.Input m a) (hz : FixedPair v z)
    (hj : ∀ i : Fin m, Encodes v (SmallValid.bits (m+1)) (J i.val) (perm q i).val)
    (hx : ∀ i : Fin m, v (X i.val) = (q (perm q i)).2)
    (hp : ∀ i : Fin m, Encodes v (bits m) (P i.val) (pair q (perm q i)).val)
    (hl : ∀ i : Fin m, Encodes v (bits m) (L i.val) (before q (perm q i) false))
    (hr : ∀ i : Fin m, Encodes v (bits m) (R i.val) (before q (perm q i) true))
    (hf : ∀ i : Fin m, Encodes v (bits m) (F i.val) (freq q (perm q i) false))
    (hg : ∀ i : Fin m, Encodes v (bits m) (G i.val) (freq q (perm q i) true))
    (h : Runs n (returnCount m) (returnRows n z m J X P L R F G) v) (i : Fin m) :
    Reads v (returnBank n z m J X P L R F G i.val) (code (marks q i)) := by
  obtain ⟨hb,hs⟩ := concat_run h
  have hy (j : Fin m) : Reads v (markBatchBank n m X P j.val) (code (marks q (perm q j))) :=
    mark_run q (perm q j) hz (hx j) (hp j) (hl j) (hr j) (hf j) (hg j)
      (tile_run hb j.val j.isLt)
  exact restore_run (perm q) (marks q) hj hy hs i

theorem return_count (m : ℕ) :
    returnCount m = (15*bits m+10)*m + (2+sortSteps m
      (packedSize (SmallValid.bits (m+1)) (markWidth m) m+1)) := by
  rw [returnCount,markBatchCount,mark_count,restoreCount,stableCost]

theorem return_bound (m : ℕ) : returnCount m ≤ 2+m*(127*(bits m+1)^3) := by
  let w := packedSize (SmallValid.bits (m+1)) (markWidth m) m+1
  have hs : sortSteps m w ≤ m*(2*(1+11*w)*SmallValid.bits m^2) := by
    by_cases hm : 1 < m
    · exact sort_limit hm w
    · have h : SmallValid.bits m = 0 := Nat.clog_of_right_le_one (le_of_not_gt hm) 2
      rw [sort_count, h]
      simp
  have hb : SmallValid.bits (m+1) ≤ bits m :=
    Nat.clog_mono_right _ (by omega : m+1 ≤ 2*m+1)
  have hi : SmallValid.bits m ≤ bits m+1 :=
    (Nat.clog_mono_right _ (Nat.le_succ m)).trans (hb.trans (Nat.le_succ _))
  have hw : 2*(1+11*w) ≤ 112*(bits m+1) := by
    unfold w packedSize markWidth
    omega
  have ht : 2*(1+11*w)*SmallValid.bits m^2 ≤ 112*(bits m+1)^3 :=
    (Nat.mul_le_mul hw (Nat.pow_le_pow_left hi 2)).trans_eq (by ring)
  have hc : 15*bits m+10 ≤ 15*(bits m+1)^3 := by
    have hh : bits m+1 ≤ (bits m+1)^3 := Nat.le_self_pow (by decide) _
    omega
  rw [return_count]
  exact (Nat.add_le_add (Nat.mul_le_mul_right m hc)
    (Nat.add_le_add_left (hs.trans (Nat.mul_le_mul_left m ht)) 2)).trans_eq (by ring)

end

section
variable {n z m : ℕ → ℕ} {J P L R F G : ℕ → DataBank} {X : ℕ → ℕ → ℕ}

theorem markSpan_fast (hm : Fast m) : Fast (fun q => bits (m q)) :=
  clog_fast.comp (nplus (nprod (fast_const 2) hm) (fast_const 1))

theorem markBatchCount_fast (hm : Fast m) : Fast (fun q => markBatchCount (m q)) :=
  nprod (markCount_fast (markSpan_fast hm)) hm

theorem markBatchBase_fast {i : ℕ → ℕ} (hn : Fast n) (hm : Fast m) (hi : Fast i) :
    Fast (fun q => markBatchBase (n q) (m q) (i q)) :=
  nplus hn (nprod (markCount_fast (markSpan_fast hm)) hi)

theorem markBatchRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hx : TableBits X)
    (hl : BinaryBank L) (hr : BinaryBank R) (hf : BinaryBank F) (hg : BinaryBank G) :
    TableRows (fun q => markBatchRows (n q) (z q) (m q) (X q) (L q) (R q) (F q) (G q)) := by
  intro j hj
  apply tile_fast (markCount_fast (markSpan_fast hm)) hj
  intro i t hi ht
  exact markRows_fast (markBatchBase_fast hn hm hi) hz (markSpan_fast hm) (hx hi)
    (hl hi) (hr hi) (hf hi) (hg hi) ht

theorem markBatchBank_fast (hn : Fast n) (hm : Fast m) (hx : TableBits X) (hp : BinaryBank P) :
    BinaryBank (fun q => markBatchBank (n q) (m q) (X q) (P q)) :=
  fun {_} hi => markWord_fast (markBatchBase_fast hn hm hi) (markSpan_fast hm) (hx hi) (hp hi)

theorem returnCount_fast (hm : Fast m) : Fast (fun q => returnCount (m q)) :=
  nplus (markBatchCount_fast hm) (restoreCount_fast hm)

theorem returnRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m)
    (hj : BinaryBank J) (hx : TableBits X) (hp : BinaryBank P) (hl : BinaryBank L)
    (hr : BinaryBank R) (hf : BinaryBank F) (hg : BinaryBank G) :
    TableRows (fun q =>
      returnRows (n q) (z q) (m q) (J q) (X q) (P q) (L q) (R q) (F q) (G q)) :=
  fun {_} hi => concat_fast (markBatchCount_fast hm) (markBatchRows_fast hn hz hm hx hl hr hf hg)
    (restoreRows_fast (nplus hn (markBatchCount_fast hm)) hm hj (markBatchBank_fast hn hm hx hp)) hi

theorem returnBank_fast (hn : Fast n) (_hz : Fast z) (hm : Fast m)
    (hj : BinaryBank J) (hx : TableBits X) (hp : BinaryBank P) (_hl : BinaryBank L)
    (_hr : BinaryBank R) (_hf : BinaryBank F) (_hg : BinaryBank G) :
    BinaryBank (fun q =>
      returnBank (n q) (z q) (m q) (J q) (X q) (P q) (L q) (R q) (F q) (G q)) :=
  restoreBank_fast (nplus hn (markBatchCount_fast hm)) hm hj (markBatchBank_fast hn hm hx hp)

end
end FourierSchur.InteractionLayerWindow

end
end

-- Small Uniform Chronology Signed
section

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
theorem slt_before (n w : ℕ) : sltAddr n w < n+sltFee w := by
  unfold sltAddr sltFee
  omega
theorem slt_safe (hw : 0 < w) (hx : Accepts n w X) (hy : Accepts n w Y) :
    Live n (sltFee w) (sltRows n w X Y) :=
  concat_safe (compare_safe hx hy) (sumBody_safe
    ((hx _ (Nat.sub_lt hw (by decide))).trans_le (Nat.le_add_right _ _))
    ((hy _ (Nat.sub_lt hw (by decide))).trans_le (Nat.le_add_right _ _)) (by omega))

theorem slt_run (hw : 0 < w) (hx : Stores v X x) (hy : Stores v Y y)
    (h : Runs n (sltFee w) (sltRows n w X Y) v) :
    v (sltAddr n w) = decide (x.toInt < y.toInt) := by
  obtain ⟨hf,hg⟩ := concat_run h
  have ht := compare_result hf (stores_nat.mp hx) (stores_nat.mp hy) x.isLt y.isLt
  have hi : w-1 < w := by omega
  rw [sltAddr,(sumBody_run hg).1,ht,hx _ hi,hy _ hi,← BitVec.slt_eq_decide,BitVec.slt_eq_ult,
    BitVec.ult_eq_decide,← BitVec.msb_eq_getLsbD_last,← BitVec.msb_eq_getLsbD_last]
  cases x.msb <;> cases y.msb <;> cases decide (x.toNat<y.toNat) <;> rfl

theorem sltFee_fast (he : Fast e) : Fast (fun q => sltFee (e q)) :=
  nplus (nplus (fast_const 1) (nprod (fast_const 7) he)) (fast_const 9)
theorem sltAddr_fast (hl : Fast l) (he : Fast e) : Fast (fun q => sltAddr (l q) (e q)) :=
  nplus (nplus hl (nplus (fast_const 1) (nprod (fast_const 7) he))) (fast_const 7)
theorem sltRows_fast (hl : Fast l) (he : Fast e)
    (hs : TableBits S) (ht : TableBits T) :
    TableRows (fun q => sltRows (l q) (e q) (S q) (T q)) := by
  intro j hj
  have hu := nat_sub.comp (he.pair (fast_const 1))
  have hw := nprod (fast_const 7) he
  have hg := nplus (fast_const 1) hw
  exact concat_fast hg (compare_fast hl hs ht)
    (fun {_} hi => sumBody_fast (nplus hl hg) (hs hu) (ht hu) (nplus hl hw) hi) hj

end FourierSchur.SmallUniform

end
end

-- Interaction Layer Flag Phase
section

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
      (phase hx k a p neg).length ≤ 24*count d k+3 := by
  obtain ⟨hl,hu⟩ := circuit_length hx k a
  rw [phase,List.length_append,List.length_append,dagger_cost,List.length_singleton]
  omega

theorem phase_cost (hx : Accepts n (Nat.clog 2 d) X) {k : ℕ} (hk : k ≤ Nat.clog 2 d)
    (a : Bool) (p : Fin 3) (neg : Bool) :
    (phase hx k a p neg).length + scratch d k ≤ 384*InteractionLayerWire.phaseRate d+3 := by
  have h := (phase_length hx k a p neg).2
  have hc := count_rate hk
  have hg : 0 < InteractionLayerWire.phaseRate d := by unfold InteractionLayerWire.phaseRate; positivity
  unfold scratch memory
  omega

theorem wire_value (x : Bits n) (b : Bool) (d k : ℕ) :
    latched x b (memory d k) (wire n d k) = b := by
  rw [wire,latched,join_right,join_left]

theorem phase_run {hx : Accepts n (Nat.clog 2 d) X} (h : Holds hx x j)
    (k : ℕ) (a : Bool) (p : Fin 3) (neg : Bool) :
    run (phase hx k a p neg) (ket (join x (zeros (scratch d k)))) =
      (if answer k a j then cis (if neg then -sample p else sample p) else 1) •
        ket (join x (zeros (scratch d k))) := by
  have hs (y : Bits (room n d k)) :
      run [sampleGate (wire n d k) p neg] (ket y) =
        (if y (wire n d k) then cis (if neg then -sample p else sample p) else 1) • ket y :=
    sample_on _ _ _ _
  rw [phase,run_append,run_append,circuit_run h,hs,wire_value,map_smul,circuit_erase h]

end

theorem phase_print {n d k : ℕ → ℕ} {a neg : ℕ → Bool} {X : ℕ → ℕ → ℕ} {p : ℕ → Fin 3}
    (hn : Fast n) (hd : Fast d) (hk : Fast k) (ha : Fast a)
    (hX : TableBits (fun z : ℕ => X z.unpair.1))
    (hx : ∀ q, Accepts (n q) (Nat.clog 2 (d q)) (X q))
    (hp : Fast (fun q => (p q).val)) (hneg : Fast neg) :
    Uniform parameters (fun q => room (n q) (d q) (k q))
      (fun q => phase (hx q) (k q) (a q) (p q) (neg q)) := by
  have h := circuit_print hn hd hk ha hX hx
  have g := sample_uniform_var (i:=fun q => wire (n q) (d q) (k q))
    (room_fast hn hd hk) hn hp hneg
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append h g) (TMAdjoint.uniform_dagger h)

end FourierSchur.InteractionLayerFlag

end
end

-- Interaction Layer Window Keys
section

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
    Accepts (n+entryCount m d k) (keyBits m d+1) (entryWord n z m d k b) := by
  rw [entryCount, ← Nat.add_assoc]
  exact choice_before (hz.trans (Nat.le_add_right _ _)) _ _ _

theorem entry_safe (hz : z+2 ≤ n) (hx : Accepts n (Nat.clog 2 d) X) (m k i a : ℕ) (u : Bool) :
    Live n (entryCount m d k) (entryRows n z m d k i a u X) :=
  concat_safe (window_safe hz (zeroHigh_safe (by omega) hx _) k)
    (choice_safe (hz.trans (Nat.le_add_right _ _)) (lower_before hz d k)
      (upper_before hz d k) m i a u)

theorem entry_run (hz : FixedPair v z) {j : Fin d} (hx : Reads v X (code j))
    (i : Fin m) (a : Fin (m+1)) (u b : Bool)
    (hr : Runs n (entryCount m d k) (entryRows n z m d k i.val a.val u X) v) :
    let key := QueryKey.selectKey (d:=d) i a u b (QueryKey.registers k j)
    Reads v (entryWord n z m d k b) (code (RectMark.addr key.1,key.2)) := by
  obtain ⟨hw,hc⟩ := concat_run hr
  have ht := letter_stores (j:=j) hz ((reads_word (fin_numbered j)).mp hx)
  obtain ⟨hl,hh⟩ := window_run (j:=j) hz ht hw
  exact choice_run hz hl hh (QueryKey.registers k j).1 i a u b hc

theorem encode_count (m d k : ℕ) :
    encodeCount m d k = 2 + ((24*bits d+2)*k + (16*bits d + 3*keyBits m d + 3))*m := by
  rw [encodeCount, entryCount, window_count, choice_count]

theorem encode_bound (hm : 0 < m) (d k : ℕ) :
    encodeCount m d k ≤ m * QueryKey.rate m d k := by
  have he : 2+entryCount m d k ≤ QueryKey.rate m d k := by
    unfold entryCount QueryKey.rate
    have := choice_bound m d
    have := window_bound d k
    omega
  have hf := Nat.mul_le_mul_left m he
  rw [Nat.mul_add, Nat.mul_comm m (entryCount m d k)] at hf
  unfold encodeCount
  omega

theorem encode_near_linear (hm : 0 < m) (hk : k ≤ Nat.clog 2 d) :
    encodeCount m d k ≤ m * (100*QueryKey.size m d^3) :=
  (encode_bound hm d k).trans (Nat.mul_le_mul_left m (QueryKey.rate_le m d k hk))

end

section
variable {n m d k : ℕ} {X : DataBank} {A : ℕ → ℕ} {U B : ℕ → Bool} {v : ℕ → Bool}

theorem encode_safe (hx : Available n m (Nat.clog 2 d) X)
    (k : ℕ) (A : ℕ → ℕ) (U : ℕ → Bool) :
    Live n (encodeCount m d k) (encodeRows n m d k A U X) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  exact entry_safe (Nat.le_add_right _ _) ((hx i hi).weaken (by omega)) _ _ _ _ _

theorem encode_before (n m d k : ℕ) (B : ℕ → Bool) :
    Available (n+encodeCount m d k) m (keyBits m d+1) (encodeBank n m d k B) := by
  intro i hi
  have h : n+2 ≤ entryBase n m d k i := Nat.le_add_right _ _
  have h' := Nat.mul_le_mul_left (entryCount m d k) hi
  rw [Nat.mul_succ] at h'
  exact (entry_before h m d k (B i)).weaken (by unfold entryBase encodeCount; omega)

variable {S : Type} [Fintype S] [DecidableEq S]

theorem encode_run (e : Fin m ≃ S) (row : QueryKey.Layer S d) (x : Seq m d)
    (ha : ∀ i : Fin m, A i.val = (QueryKey.index e (QueryKey.arms row (e i))).val)
    (hu : ∀ i : Fin m, U i.val = QueryKey.live row (e i))
    (hb : ∀ i : Fin m, B i.val = QueryKey.side row (e i))
    (hx : ∀ i : Fin m, Reads v (X i.val) (code (x i)))
    (hr : Runs n (encodeCount m d k) (encodeRows n m d k A U X) v) (i : Fin m) :
    Reads v (encodeBank n m d k B i.val) (code (QueryKey.encode e row k x i)) := by
  obtain ⟨hz,ht⟩ := concat_run hr
  have hi := tile_run ht i.val i.isLt
  rw [ha i, hu i] at hi
  rw [encodeBank, hb i]
  exact entry_run (firstPair_run hz) (hx i) i (QueryKey.index e (QueryKey.arms row (e i)))
    (QueryKey.live row (e i)) (QueryKey.side row (e i)) hi

end

section
variable {n m z d k i a : ℕ → ℕ} {u b : ℕ → Bool} {X : ℕ → ℕ → ℕ}
variable {A : ℕ → ℕ → ℕ} {U B : ℕ → ℕ → Bool} {Y : ℕ → DataBank}

def TableFlags (U : ℕ → ℕ → Bool) := ∀ {i : ℕ → ℕ}, Fast i → Fast (fun q => U q (i q))

theorem entryCount_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => entryCount (m q) (d q) (k q)) :=
  nplus (windowCount_fast hd hk) (choiceCount_fast hm hd)

theorem entryWord_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hk : Fast k) (hb : Fast b) :
    TableBits (fun q => entryWord (n q) (z q) (m q) (d q) (k q) (b q)) :=
  choiceWord_fast (nplus hn (windowCount_fast hd hk)) hz hm hd hb

theorem entryRows_fast (hn : Fast n) (hz : Fast z) (hm : Fast m) (hd : Fast d)
    (hk : Fast k) (hi : Fast i) (ha : Fast a) (hu : Fast u) (hx : TableBits X) :
    TableRows (fun q => entryRows (n q) (z q) (m q) (d q) (k q) (i q) (a q) (u q) (X q)) :=
  fun {_} hj => concat_fast (windowCount_fast hd hk) (windowRows_fast hn hz hd (letter_fast hz hd hx))
    (choiceRows_fast (nplus hn (windowCount_fast hd hk)) hz hm hd hi ha hu
      (lowerWord_fast hn hz hd hk) (upperWord_fast hn hz hd hk)) hj

theorem encodeCount_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) :
    Fast (fun q => encodeCount (m q) (d q) (k q)) :=
  nplus (fast_const 2) (nprod (entryCount_fast hm hd hk) hm)

theorem entryBase_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k) (hi : Fast i) :
    Fast (fun q => entryBase (n q) (m q) (d q) (k q) (i q)) :=
  nplus (nplus hn (fast_const 2)) (nprod (entryCount_fast hm hd hk) hi)

theorem encodeRows_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : TableBits A) (hu : TableFlags U) (hx : BinaryBank Y) :
    TableRows (fun q => encodeRows (n q) (m q) (d q) (k q) (A q) (U q) (Y q)) := by
  intro t ht
  apply concat_fast (fast_const 2) firstPair_fast _ ht
  intro j hj
  apply tile_fast (entryCount_fast hm hd hk) hj
  intro r s hr hs
  exact entryRows_fast (entryBase_fast hn hm hd hk hr) hn hm hd hk hr (ha hr) (hu hr) (hx hr) hs

theorem encodeBank_fast (hn : Fast n) (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (hb : TableFlags B) :
    BinaryBank (fun q => encodeBank (n q) (m q) (d q) (k q) (B q)) :=
  fun {_} hi => entryWord_fast (entryBase_fast hn hm hd hk hi) hn hm hd hk (hb hi)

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
    Available (inputSize m d) m (Nat.clog 2 d) (keyWires d) := by
  simpa only [Nat.zero_add] using! wordAt_before 0 m (Nat.clog 2 d)

theorem keyRows_safe (m d k a u : ℕ) :
    Live (inputSize m d) (encodeCount m d k) (keyRows m d k a u) :=
  encode_safe (keyWires_before m d) _ _ _

theorem keyOutputs_safe (m d k b : ℕ) :
    Results (inputSize m d) (spanSize m d) (encodeCount m d k) (keyOutputs m d k b) :=
  outputPort_safe (encode_before _ _ _ _ _) (by unfold encodeCount; omega)

def keyCircuit (m d k a u b : ℕ) : Circuit (keySpace m d k) :=
  emitFlat (keyRows_safe m d k a u) (keyOutputs_safe m d k b)

theorem keyCircuit_length (m d k a u b : ℕ) :
    spanSize m d+1 ≤ (keyCircuit m d k a u b).length ∧
    (keyCircuit m d k a u b).length ≤ 12*encodeCount m d k+(spanSize m d+1) :=
  flat_cost _ _

theorem keyCircuit_bound {m d k : ℕ} (hm : 0 < m) (hk : k ≤ Nat.clog 2 d) (a u b : ℕ) :
    (keyCircuit m d k a u b).length ≤ m * (1205*QueryKey.size m d^3) := by
  have hs : QueryKey.size m d ≤ QueryKey.size m d^3 := Nat.le_self_pow (by decide) _
  have hp : 1 ≤ QueryKey.size m d^3 := (show 1 ≤ QueryKey.size m d by unfold QueryKey.size; omega).trans hs
  have hw : keyBits m d+1 ≤ 4*QueryKey.size m d^3 := by
    have := QueryKey.keyBits_le m d
    omega
  have hm' : 1 ≤ QueryKey.size m d^3 * m := Nat.mul_pos hp hm
  refine (keyCircuit_length m d k a u b).2.trans ?_
  exact (Nat.add_le_add (Nat.mul_le_mul_left 12 (encode_near_linear hm hk))
    (Nat.add_le_add (Nat.mul_le_mul_right m hw) hm')).trans_eq (by ring)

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
      run (dagger (layerCircuit e r k)) (ket y) = ket s := by
  let a := siteCode e r
  let u := boolCode e (QueryKey.live r)
  let b := boolCode e (QueryKey.side r)
  obtain ⟨v,hv,hr⟩ := execute (keyRows_safe m d k a u) (keySource m d k s)
  have hx (i : Fin m) : Reads v (keyWires d i.val) (code (x i)) := by
    intro j
    rw [hv _ (keyWires_before m d _ i.isLt _ j.isLt)]
    exact hs.1 i j
  have ho := encode_run (n:=inputSize m d) (k:=k) (X:=keyWires d)
    (A:=siteID m a) (U:=siteBool u) (B:=siteBool b) e r x (siteID_eq e r)
    (siteBool_eq e (QueryKey.live r)) (siteBool_eq e (QueryKey.side r)) hx hr
  obtain ⟨y,hy,ht,hf⟩ := flat_run (keyRows_safe m d k a u) (keyOutputs_safe m d k b) s v
    (fun i => by rw [hv _ i.isLt, keySource, dif_pos i.isLt]) hs.2 hr
  have hrun : run (layerCircuit e r k) (ket s) = ket y := hy
  refine ⟨y,⟨hf,?_,?_⟩,hrun,reverse_exact hrun⟩
  · have hz : v (inputSize m d) = false := (firstPair_run (concat_run hr).1).1
    have he := ht (Fin.last _)
    have hl : keyOutputs m d k b (Fin.last (spanSize m d)).val = inputSize m d :=
      if_neg (Nat.lt_irrefl _)
    rw [hl,hz,Bool.xor_false] at he
    exact he
  · intro i j w
    have he := ht (keyIndex (d:=d) i j)
    have hj : j.val < keyBits m d+1 := by
      simpa only [BitCircuit.width_product, SortedJoin.width_word] using! j.isLt
    rw [keyOutputs, keyIndex] at he
    dsimp only at he
    rw [outputPort_result i.isLt hj, ho i j] at he
    exact he

end

section
variable {m d k a u b : ℕ → ℕ}

theorem inputSize_fast (hm : Fast m) (hd : Fast d) :
    Fast (fun q => inputSize (m q) (d q)) :=
  nprod hm (clog_fast.comp hd)

theorem spanSize_fast (hm : Fast m) (hd : Fast d) :
    Fast (fun q => spanSize (m q) (d q)) :=
  nprod (nplus (keyBits_fast hm hd) (fast_const 1)) hm

theorem keyRows_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (ha : Fast a) (hu : Fast u) :
    TableRows (fun q => keyRows (m q) (d q) (k q) (a q) (u q)) :=
  encodeRows_fast (inputSize_fast hm hd) hm hd hk (siteID_fast hm ha)
    (fun {_} hi => siteBool_fast hu hi) (wordAt_fast (fast_const 0) (clog_fast.comp hd))

theorem keyOutputs_fast (hm : Fast m) (hd : Fast d) (hk : Fast k) (hb : Fast b) :
    TableBits (fun q => keyOutputs (m q) (d q) (k q) (b q)) :=
  outputPort_fast hm (nplus (keyBits_fast hm hd) (fast_const 1)) (inputSize_fast hm hd)
    (encodeBank_fast (inputSize_fast hm hd) hm hd hk (fun {_} hi => siteBool_fast hb hi))

theorem keyCircuit_print (hm : Fast m) (hd : Fast d) (hk : Fast k)
    (ha : Fast a) (hu : Fast u) (hb : Fast b) :
    Uniform parameters (fun q => keySpace (m q) (d q) (k q))
      (fun q => keyCircuit (m q) (d q) (k q) (a q) (u q) (b q)) := by
  have h₁ := hm.comp TMPair.unpair.fst
  have h₂ := hd.comp TMPair.unpair.fst
  have h₃ := hk.comp TMPair.unpair.fst
  have hs := spanSize_fast hm hd
  exact flat_print (R:=fun q => keyRows (m q) (d q) (k q) (a q) (u q))
    (O:=fun q => keyOutputs (m q) (d q) (k q) (b q))
    (inputSize_fast hm hd) hs (encodeCount_fast hm hd hk)
    (keyRows_fast h₁ h₂ h₃ (ha.comp TMPair.unpair.fst) (hu.comp TMPair.unpair.fst) TMPair.unpair.snd)
    (keyOutputs_fast h₁ h₂ h₃ (hb.comp TMPair.unpair.fst)
      (min_binary TMPair.unpair.snd (hs.comp TMPair.unpair.fst)))
    (fun q => keyRows_safe _ _ _ _ _) (fun q => keyOutputs_safe _ _ _ _)

end

def requestSpace (q : ℕ) := keySpace q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
def requestCircuit (q : ℕ) :=
  keyCircuit q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

theorem request_print : Uniform parameters requestSpace requestCircuit ∧
    Uniform parameters requestSpace (fun q => dagger (requestCircuit q)) := by
  have h₁ := TMPair.unpair.snd
  have h₂ := TMPair.unpair.snd.comp h₁
  have h₃ := TMPair.unpair.snd.comp h₂
  have h₄ := TMPair.unpair.snd.comp h₃
  have he := keyCircuit_print TMPair.unpair.fst (TMPair.unpair.fst.comp h₁)
    (TMPair.unpair.fst.comp h₂) (TMPair.unpair.fst.comp h₃) (TMPair.unpair.fst.comp h₄)
    (TMPair.unpair.snd.comp h₄)
  exact ⟨he, TMAdjoint.uniform_dagger he⟩

section
open NandCompiler (join join_left join_right left right zeros)
variable {m d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def requestCode (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :=
  Nat.pair m (Nat.pair d (Nat.pair k (Nat.pair (siteCode e r)
    (Nat.pair (boolCode e (QueryKey.live r)) (boolCode e (QueryKey.side r))))))

theorem request_eq (e : Fin m ≃ S) (r : QueryKey.Layer S d) (k : ℕ) :
    (⟨requestSpace (requestCode e r k), requestCircuit (requestCode e r k)⟩ : Σ n, Circuit n) =
      ⟨keySpace m d k, layerCircuit e r k⟩ := by
  let f (m d k a u b : ℕ) : Σ n, Circuit n := ⟨keySpace m d k,keyCircuit m d k a u b⟩
  have he (q : ℕ) : (⟨requestSpace q, requestCircuit q⟩ : Σ n, Circuit n) =
      f q.unpair.1 q.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.1
        q.unpair.2.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
        q.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 := rfl
  rw [he, requestCode]
  simp only [Nat.unpair_pair]
  rfl

def keyBlank (x : Seq m d) (k : ℕ) : Bits (keySpace m d k) :=
  join (code (LabelConversion.Packed.mk x))
    (zeros (1+scratchSize (spanSize m d) (encodeCount m d k)))

theorem blank_zero (x : Seq m d) (i : Fin (keySpace m d k)) (hi : inputSize m d ≤ i.val) :
    keyBlank x k i = false := by
  let j : Fin (1+scratchSize (spanSize m d) (encodeCount m d k)) :=
    ⟨i.val-inputSize m d, by have := i.isLt; unfold keySpace flatWidth at this; omega⟩
  have he : i = right (inputSize m d) _ j := by
    apply Fin.ext
    change i.val = inputSize m d + (i.val - inputSize m d)
    omega
  rw [he]
  exact join_right _ _ _

theorem blank_input (x : Seq m d) (k : ℕ) : KeyInput (k:=k) x (keyBlank x k) := by
  constructor
  · intro i j
    have hi := keyWires_before m d _ i.isLt _ j.isLt
    rw [keySource, dif_pos hi]
    have he : (straightBank (inputSize m d) (spanSize m d) (encodeCount m d k)).input
        ⟨keyWires d i.val j.val,hi⟩ =
        left (inputSize m d) (1+scratchSize (spanSize m d) (encodeCount m d k))
          (finProdFinEquiv (i,j)) := by
      apply Fin.ext
      change 0 + Nat.clog 2 d * i.val + j.val = j.val + Nat.clog 2 d * i.val
      omega
    rw [he]
    exact (join_left (n:=inputSize m d) (code (LabelConversion.Packed.mk x))
      (zeros (1+scratchSize (spanSize m d) (encodeCount m d k))) (finProdFinEquiv (i,j))).trans
        (SchurCode.pack_bit (fun i => code (x i)) i j)
  · intro i
    exact blank_zero x _ (by unfold keyTemp flatTemp; dsimp; omega)

theorem blank_run (e : Fin m ≃ S) (r : QueryKey.Layer S d) (x : Seq m d) (k : ℕ) :
    ∃ y, run (layerCircuit e r k) (ket (keyBlank x k)) = ket y ∧
      run (dagger (layerCircuit e r k)) (ket y) = ket (keyBlank x k) ∧
      Frame (keyTarget m d k) (keyBlank x k) y ∧
      y (keyTarget m d k (Fin.last _)) = false ∧
      ∀ i j, y (keyTarget m d k (keyIndex (d:=d) i j)) = code (QueryKey.encode e r k x i) j := by
  obtain ⟨y,⟨hf,hl,ho⟩,hy,he⟩ := layer_run e r x _ (blank_input x k)
  have hz (i : Fin (spanSize m d+1)) : keyBlank x k (keyTarget m d k i) = false :=
    blank_zero x _ (by unfold keyTarget flatOut; dsimp; omega)
  refine ⟨y,hy,he,hf,hl.trans (hz _),?_⟩
  intro i j
  simpa only [hz,Bool.false_xor] using ho i j

end

end FourierSchur.InteractionLayerWindow
end

end

-- Interaction Layer Window Sort
section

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

theorem stream_sorted (q : Input m w) : SortedBy (stream q) (perm q) := by
  obtain ⟨σ,hs,ho,hf⟩ := SortedJoin.stable_all (stream q)
  have he : σ = perm q :=
    Tuple.eq_sort_iff.mpr ⟨fun i j h => ho i j h,
      fun i j h he => (hf i j h.le he).lt_of_ne (σ.injective.ne h.ne)⟩
  rw [← he]
  exact hs

def sideFields (w : ℕ) (X : DataBank) : DataBank := fun i => beyond w (X i)

theorem stream_ready (hx : Available n m (w+1) X) : ReadyRows n w 1 m X (sideFields w X) :=
  ⟨fun i hi => (split_safe (hx i hi)).1, fun i hi => (split_safe (hx i hi)).2⟩

theorem stream_read (q : Input m w) (hx : ∀ i, Reads v (X i.val) (code (q i))) :
    RecordInputs v (stream q) X (sideFields w X) := by
  intro i
  have hr : Reads v (X i.val) (code ((q i).1,(q i).2)) := hx i
  obtain ⟨ha,hb⟩ := hr.parts
  have hk := (reads_word (fin_numbered (q i).1)).mp ha
  have hs := (reads_word (bool_numbered (q i).2)).mp hb
  rw [SortedJoin.width_word] at hk hs
  exact ⟨hk,hs⟩

def scanRows (n m w : ℕ) (X : DataBank) := stableRows n m w 1 X (sideFields w X)
def scanBank (n m w : ℕ) (X : DataBank) := stableBank n m w 1 X (sideFields w X)
def scanWidth (m w : ℕ) := packedSize w 1 m+1
def scanCount (m w : ℕ) := stableCost m w 1

theorem scan_safe (hx : Available n m (w+1) X) :
    Live n (scanCount m w) (scanRows n m w X) :=
  stable_safe (stream_ready hx)

theorem scan_before (hx : Available n m (w+1) X) :
    Available (n+scanCount m w) m (scanWidth m w) (scanBank n m w X) :=
  stable_before (stream_ready hx)

theorem scan_run (q : Input m w) (hx : ∀ i, Reads v (X i.val) (code (q i)))
    (hr : Runs n (scanCount m w) (scanRows n m w X) v) :
    StableValues v (stream q) (perm q) (scanBank n m w X) :=
  stable_action (stream_read q hx) hr (perm q) (stream_sorted q)

theorem scan_fields (q : Input m w) (hx : ∀ i, Reads v (X i.val) (code (q i)))
    (hr : Runs n (scanCount m w) (scanRows n m w X) v) (i : Fin m) :
    v (scanBank n m w X i.val 0) = (q (perm q i)).2 ∧
    Encodes v (SmallValid.bits (m+1)) (placeBank 1 (scanBank n m w X) i.val) (perm q i).val ∧
    Encodes v w (keyBank 1 m (scanBank n m w X) i.val) (QueryScan.here q i).val := by
  obtain ⟨hs,hi,hk⟩ := scan_run q hx hr i
  refine ⟨(hs 0 (by decide)).trans ?_, hi, hk⟩
  change (q (perm q i)).2.toNat.testBit 0 = _
  cases (q (perm q i)).2 <;> rfl

theorem scan_cell (q : Input m w) (hx : ∀ i, Reads v (X i.val) (code (q i)))
    (hr : Runs n (scanCount m w) (scanRows n m w X) v) (i : Fin m) :
    Encodes v (scanWidth m w) (scanBank n m w X i.val)
      (packedCell (RoutingRecord.tag (stream q) (perm q i).val)) := by
  obtain ⟨hz,he⟩ := concat_run hr
  have ht := sort_action (tagWires_read (stream_read q hx) (firstPair_run hz)) he
  rw [CapacityPayload.map_run _ _ tagged_order] at ht
  have hc := (ht i.val (i.isLt.trans_le (Primitives.width_clog m))).2
  have hp : (StableRouting.network m).run (RoutingRecord.padded (stream q)) i.val =
      ↑(RoutingRecord.tag (stream q) (perm q i).val) := stream_sorted q i
  dsimp only at hc
  rw [hp] at hc
  exact hc

theorem scan_bound (hm : 1 < m) (w : ℕ) :
    scanCount m w ≤ 2 + m * (2*(1+11*scanWidth m w)*SmallValid.bits m^2) :=
  Nat.add_le_add_left (sort_limit hm _) 2

section
variable {n m w : ℕ → ℕ} {X : ℕ → DataBank}

theorem sideFields_fast (hw : Fast w) (hx : BinaryBank X) :
    BinaryBank (fun q => sideFields (w q) (X q)) :=
  fun {_} hi => beyond_fast hw (hx hi)

theorem scanRows_fast (hn : Fast n) (hm : Fast m) (hw : Fast w) (hx : BinaryBank X) :
    TableRows (fun q => scanRows (n q) (m q) (w q) (X q)) :=
  stableRows_fast hn hm hw (fast_const 1) hx (sideFields_fast hw hx)

theorem scanBank_fast (hn : Fast n) (hm : Fast m) (hw : Fast w) (hx : BinaryBank X) :
    BinaryBank (fun q => scanBank (n q) (m q) (w q) (X q)) :=
  stableBank_fast hn hm hw (fast_const 1) hx (sideFields_fast hw hx)

theorem scanWidth_fast (hm : Fast m) (hw : Fast w) :
    Fast (fun q => scanWidth (m q) (w q)) :=
  nplus (packedSize_fast hw (fast_const 1) hm) (fast_const 1)

theorem scanCount_fast (hm : Fast m) (hw : Fast w) :
    Fast (fun q => scanCount (m q) (w q)) :=
  stableCost_fast hm hw (fast_const 1)

theorem sort_print (hm : Fast m) (hw : Fast w) :
    Uniform parameters (fun q => sortWidth (m q) (w q) 1)
      (fun q => sortPhysical (m q) (w q) 1) ∧
    Uniform parameters (fun q => sortWidth (m q) (w q) 1)
      (fun q => dagger (sortPhysical (m q) (w q) 1)) := by
  have he := sortPhysical_uniform hm hw (fast_const 1)
  exact ⟨he,TMAdjoint.uniform_dagger he⟩

end

theorem sorted_stream (q : Input m w) (s : Bits (sortWidth m w 1))
    (hs : SortedInputs (stream q) s) :
    ∃ y, SortedOutput (stream q) s y (perm q) ∧
      run (sortPhysical m w 1) (ket s) = ket y ∧
      run (dagger (sortPhysical m w 1)) (ket y) = ket s :=
  sort_run s hs (perm q) (stream_sorted q)

end FourierSchur.InteractionLayerWindow

end
end
