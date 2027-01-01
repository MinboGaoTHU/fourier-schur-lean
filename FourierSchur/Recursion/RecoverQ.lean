import FourierSchur.Recursion.BasicPath
import FourierSchur.Uniformity.RankTM

-- Recursive Compiler Recover Q
section

/-! Address the second tableau of the full rectangular label.
It contains P in its active prefix and the complement thereafter. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open RecursiveTransform.Front (target stack_join packed)
open BitCircuit (code)
open LabelConversion (Packed)

def skip (n d : ℕ) := W n + bits n + n*stride n d
def fromLabel (n d z j b : ℕ) := skip n d + route n z j b
def roomAt (n d : ℕ) := dest n d+Grid.gateCost n

theorem skip_eq (n d : ℕ) : skip n d+W n = dest n d := by
  change W n+bits n+n*stride n d+W n = W n+(bits n+(n*stride n d+W n))
  omega

theorem label_tracks (i : Item n d v) (hx : AtBits y 0 (launch i)) :
    AtBits y 0 i.copyQ ∧ AtBits y (skip n d)
      ((FourierCode.code n).output ⟨i.last,i.L.R,standardize i.top,i.L.S⟩) := by
  obtain ⟨a,b⟩ := at_join.mp hx
  simp only [Item.first,RectRegisters.fj,target,stack_join] at b
  erw [packed (pad i.last (SchurBasis.μ i.top).val)] at b
  rw [Nat.zero_add] at b
  exact ⟨a,(at_join.mp (at_join.mp b).2).2⟩

theorem shifted (i : Item n d v) (hx : AtBits y 0 (launch i)) (z : Fin 4) (j : Fin n) :
    Encodes y (bits n) (fromLabel n d z.val j.val) (field (complete i) j z).val := by
  let q : GateBounds.Pairs n := ⟨i.last,i.L.R,standardize i.top,i.L.S⟩
  have a : AtBits (fun b => y (skip n d+b)) 0 ((FourierCode.code n).output q) := by
    intro l
    rw [Nat.zero_add]
    exact (label_tracks i hx).2 l
  exact track q a z j

theorem shifted_safe (n d : ℕ) (hz : k<4) :
    Available (dest n d) n (bits n) (fromLabel n d k) := by
  intro i hi j hj
  rw [← skip_eq]
  exact Nat.add_lt_add_left (route_safe n hz i hi j hj) _

theorem skip_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => skip (f q) (g q)) :=
  nplus (nplus (recordSize_fast.comp hf) (bits_fast hf)) (nprod hf (stride_fast hf hg))

theorem fromLabel_fast (hf : Fast f) (hg : Fast g) (z : ℕ) :
    BinaryBank (fun q => fromLabel (f q) (g q) z) :=
  fun {_} hi {_} hj => nplus (skip_fast hf hg) (route_fast hf z hi hj)

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Recover Path
section

/-! The inverse may read Q directly at the start. Its comparison
bits are relocated into scratch following the entire live packet. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

def shift (n d : ℕ) := BinaryMap.wire (W n) (dest n d) id
def backwards (n d j : ℕ) := BinaryMap.wireStep (W n) (dest n d) id (Grid.circuit n d j)
def valid (n d j : ℕ) := shift n d (Grid.liveAt n j)
def zero (n d : ℕ) : DataBank := fun _ => fixedWord (dest n d) 0

theorem front_ready (n d : ℕ) : Accepts (dest n d) (W n) id :=
  fun _ hi => hi.trans_le (Nat.le_add_right _ _)

theorem backwards_safe (n d : ℕ) :
    Live (dest n d) (Grid.gateCost n) (backwards n d) := by
  intro j hj hh
  obtain ⟨a,b⟩ := Grid.circuit_safe n d j hj hh
  exact ⟨BinaryMap.wire_safe (front_ready n d) j _ a,BinaryMap.wire_safe (front_ready n d) j _ b⟩

theorem valid_safe (n d : ℕ) : Accepts (roomAt n d) n (valid n d) :=
  fun _ hj => BinaryMap.wire_safe (front_ready n d) _ _
    ((Grid.live_ready hj).trans_le (room n).2.1)

theorem zero_safe (n d : ℕ) : Available (roomAt n d) n (bits n) (zero n d) := by
  have t : 2 ≤ Grid.gateCost n := by unfold Grid.gateCost Grid.fee;omega
  exact fun _ _ => (fixedWord_safe _ _ _).weaken (Nat.add_le_add_left t _)

theorem check (i : Item n d v) (hx : AtBits y 0 (launch i))
    (hr : Runs (dest n d) (Grid.gateCost n) (backwards n d) y) :
    FixedPair y (dest n d) ∧ ∀ j : Fin n, y (valid n d j.val) = decide (j.val < i.l.val) := by
  have a : AtBits (y ∘ shift n d) 0 i.copyQ := by
    intro j
    have t := (label_tracks i hx).1 j
    rw [Nat.zero_add] at t
    rw [Function.comp_apply,Nat.zero_add,shift,BinaryMap.wire,if_pos j.isLt]
    exact t
  have b (j : ℕ) : shift n d (W n+j) = dest n d+j := by
    rw [shift,BinaryMap.wire,if_neg (by omega),Nat.add_sub_cancel_left]
  have c : Runs (W n) (Grid.gateCost n) (Grid.circuit n d) (y ∘ shift n d) := by
    intro j hj
    rw [Function.comp_apply,b]
    exact hr j hj
  have l := (concat_run c).1
  have z := firstPair_run (concat_run l).1
  refine ⟨⟨?_,?_⟩,fun j => Grid.live_run i a z (concat_run (concat_run l).2).1 j⟩
  · have t := z.1
    rw [Function.comp_apply,shift,BinaryMap.wire,if_neg (lt_irrefl _),Nat.sub_self,Nat.add_zero] at t
    exact t
  · simpa only [Function.comp_apply,b] using z.2

theorem roomAt_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => roomAt (f q) (g q)) :=
  nplus (dest_fast hf hg) (Grid.gateCost_fast hf)

theorem shift_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => shift (f q) (g q)) :=
  fun {_} hi => BinaryMap.wire_fast (S:=fun _ => id)
    (recordSize_fast.comp hf) (dest_fast hf hg) (fun {_} h => h) hi

theorem backwards_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => backwards (f q) (g q)) := by
  intro j hj
  have t := Grid.circuit_fast hf hg hj
  exact t.fst.pair (t.snd.fst.pair ((shift_fast hf hg t.snd.snd.fst).pair (shift_fast hf hg t.snd.snd.snd)))

theorem valid_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => valid (f q) (g q)) :=
  fun {_} hj => shift_fast hf hg (Grid.bit_fast hf hj)
theorem zero_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => zero (f q) (g q)) :=
  fun {_} _ {_} hj => fixedWord_fast (dest_fast hf hg) (fast_const 0) hj

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Recover Stage
section

/-! Erase every complementary cell, including both coordinates for
all inactive slots. The Q tracks need no recomputation. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

def mid (n d : ℕ) := roomAt n d+cost n
def undo (n d : ℕ) := concatAt (Grid.gateCost n) (backwards n d)
  (concatAt (cost n)
    (choose (roomAt n d) n (valid n d) (fromLabel n d 2) (zero n d))
    (choose (mid n d) n (valid n d) (fromLabel n d 3) (zero n d)))
def restore (n d : ℕ) := taps n (Grid.header n)
  (picked (roomAt n d) n) (picked (mid n d) n) (route n 2) (route n 3)

theorem undo_safe (n d : ℕ) : Live (dest n d) (fee n) (undo n d) := by
  have t : dest n d ≤ roomAt n d := Nat.le_add_right _ _
  have u : roomAt n d ≤ mid n d := Nat.le_add_right _ _
  exact concat_safe (backwards_safe n d) (concat_safe
    (choose_safe (valid_safe n d) (lift_bank (shifted_safe n d (by decide : 2<4)) t) (zero_safe n d))
    (choose_safe ((valid_safe n d).weaken u)
      (lift_bank (shifted_safe n d (by decide : 3<4)) (t.trans u)) (lift_bank (zero_safe n d) u)))

theorem restore_safe (n d : ℕ) : Accepts (dest n d+fee n) (W n) (restore n d) := by
  have h : dest n d+fee n=mid n d+cost n := by unfold mid roomAt fee;omega
  have g : W n≤mid n d+cost n := by rw [← h];exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  rw [h]
  exact taps_safe ((Grid.header_ready n).weaken g)
    (lift_bank (picked_ready (roomAt n d) n) (Nat.le_add_right _ _)) (picked_ready _ _)
    (lift_bank (route_safe n (by decide : 2<4)) g) (lift_bank (route_safe n (by decide : 3<4)) g)

theorem original (i : Item n d v) (j : Fin n) :
    (if j.val < i.l.val then (field (complete i) j 2).val else 0) = (field (initial i) j 0).val ∧
    (if j.val < i.l.val then (field (complete i) j 3).val else 0) = (field (initial i) j 1).val := by
  by_cases h : j.val < i.l.val
  · simp only [if_pos h,(RectCreate.p_fields i j h).1,(RectCreate.p_fields i j h).2,and_self]
  · simp only [if_neg h,RectCreate.p_blank i j (Nat.le_of_not_lt h),Fin.val_zero,and_self]

theorem recovered (i : Item n d v) (hx : AtBits y 0 (launch i))
    (hr : Runs (dest n d) (fee n) (undo n d) y) (j : Fin n) :
    Encodes y (bits n) (picked (roomAt n d) n j.val) (field (initial i) j 0).val ∧
    Encodes y (bits n) (picked (mid n d) n j.val) (field (initial i) j 1).val := by
  obtain ⟨a,b⟩ := concat_run hr
  obtain ⟨s,t⟩ := concat_run b
  obtain ⟨z,q⟩ := check i hx a
  have f := picked_run s j (shifted i hx 2 j) (fixedWord_run z 0 _)
  have g := picked_run t j (shifted i hx 3 j) (fixedWord_run z 0 _)
  simp only [q j,decide_eq_true_eq,(original i j).1,(original i j).2] at f g
  exact ⟨f,g⟩

def inverse (n d : ℕ) : WireRule (dest n d) (W n) (fee n) :=
  ⟨undo n d,restore n d,undo_safe n d,restore_safe n d⟩

theorem inverse_run (i : Item n d v) : (inverse n d).Maps (launch i) i.input := by
  intro y hx hr
  have b := recovered i hx hr
  have a := (label_tracks i hx).1
  refine taps_read ⟨i.l,i.r,i.P,i.Q⟩ (Grid.header_run i a) (fun j => (b j).1)
    (fun j => (b j).2) ?_ ?_
  · intro j
    erw [← (RectCreate.q_fields i j).2.2.1]
    exact Grid.field_run i a j 2
  · intro j
    erw [← (RectCreate.q_fields i j).2.2.2]
    exact Grid.field_run i a j 3

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Inverse Emit
section

/-! Binary random access to the reverse map on the full live layout. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Top
open RectRegisters (W Item pad)
open Tableaux
open HighestWeight (highest)
open RectLayout (loc loc_bijective)
open RectCreate (initial complete field)
open SmallUniform
open RowRecursionPrint (bits)
variable {n d v m k p : ℕ} {s : Shape k} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}

theorem mid_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => mid (f q) (g q)) :=
  nplus (roomAt_fast hf hg) (cost_fast hf)

theorem undo_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => undo (f q) (g q)) := by
  intro j hj
  exact concat_fast (Grid.gateCost_fast hf) (backwards_fast hf hg)
    (fun {_} hi => concat_fast (cost_fast hf)
      (choose_fast (roomAt_fast hf hg) hf (valid_fast hf hg) (fromLabel_fast hf hg 2) (zero_fast hf hg))
      (choose_fast (mid_fast hf hg) hf (valid_fast hf hg) (fromLabel_fast hf hg 3) (zero_fast hf hg)) hi) hj

theorem restore_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => restore (f q) (g q)) :=
  fun {_} hj => taps_fast hf (header_fast hf) (picked_fast (roomAt_fast hf hg) hf)
    (picked_fast (mid_fast hf hg) hf) (route_fast hf 2) (route_fast hf 3) hj

theorem inverse_print (hf : Fast f) (hg : Fast g) :
    WireRule.Printed (fun q => inverse (f q) (g q)) :=
  ⟨fun {_} hj => undo_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst) hj,
    fun {_} hj => restore_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst) hj⟩

end FourierSchur.RecursiveCompiler.Top

end
end
