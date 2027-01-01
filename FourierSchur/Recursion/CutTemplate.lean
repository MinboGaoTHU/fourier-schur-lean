import FourierSchur.Recursion.CutRotate

-- Recursive Compiler Cut Template
section

/-! Parallel selection of arbitrary-width fields from named source banks. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {c : ℕ → ℕ}

abbrev fee (n w : ℕ) := 4*w*n
def atCell (p w j : ℕ) := p+4*w*j
def mux (p w : ℕ) (c : ℕ → ℕ) (x z : DataBank) :=
  tile (4*w) (fun j => moveRows (atCell p w j) (c j) (x j) (z j))
def chosen (p w j : ℕ) := moved (atCell p w j)

theorem mux_safe (hc : Accepts p n c) (ha : Available p n w X) (hb : Available p n w Y) :
    Live p (fee n w) (mux p w c X Y) := by
  apply tile_safe
  intro j hj
  exact move_safe ((ha j hj).weaken (Nat.le_add_right _ _))
    ((hb j hj).weaken (Nat.le_add_right _ _)) ((hc j hj).trans_le (Nat.le_add_right _ _))

theorem mux_ready (p n w : ℕ) : Available (p+fee n w) n w (chosen p w) := by
  intro j hj
  refine (moved_before _ _).weaken ?_
  change p+4*w*j+4*w ≤ p+4*w*n
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _

theorem mux_value (h : Runs p (fee n w) (mux p w c X Y) y) (j : Fin n)
    (ha : Encodes y w (X j.val) a) (hb : Encodes y w (Y j.val) b) :
    Encodes y w (chosen p w j.val) (if y (c j.val) then a else b) :=
  move_result (tile_run h _ j.isLt) ha hb

theorem mux_fast (hl : Fast l) (hf : Fast f) (hc : TableBits R)
    (ha : BinaryBank S) (hb : BinaryBank T) :
    TableRows (fun q => mux (l q) (f q) (R q) (S q) (T q)) := by
  intro i hi
  apply tile_fast (f:=fun q j => moveRows (atCell (l q) (f q) j) (R q j) (S q j) (T q j))
    (nprod (fast_const 4) hf) hi
  intro j k hj hk
  exact move_fast (nplus hl (nprod (nprod (fast_const 4) hf) hj)) (hc hj) (ha hj) (hb hj) hk

theorem chosen_fast (hl : Fast l) (hf : Fast f) :
    BinaryBank (fun q => chosen (l q) (f q)) :=
  fun {_} hj {_} hk => moved_fast (nplus hl (nprod (nprod (fast_const 4) hf) hj)) hk

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Plan
section

/-! A generic digit expander for either the leading word or its
complement. The polarity of the reflected mask is reversed. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {c : ℕ → ℕ} {rev inv : Bool}

theorem picked (e : Runs p (fee n w) (mux p w c X Y) y) (j : Fin n) (k : ℕ) (hk : k<w) :
    y (chosen p w j.val k) =
      if y (c j.val) then y (X j.val k) else y (Y j.val k) :=
  move_action (tile_run e j.val j.isLt) k hk

def expandBank (n d a w : ℕ) (X : DataBank) (j : ℕ) :=
  zeroHigh (zero n d) w (X j)
def blanks (n d a : ℕ) (inv : Bool) (j : ℕ) :=
  fixedWord (zero n d) (if inv then 0 else a+j)
def test (n d : ℕ) (rev : Bool) (j : ℕ) := mask n d (lane rev n j)
def extend (p n d a w : ℕ) (rev inv : Bool) (X : DataBank) :=
  let A := expandBank n d a w X
  let B := blanks n d a inv
  mux p (bits (a+n)) (test n d rev) (if rev then B else A) (if rev then A else B)

theorem extend_safe (h : stop n d ≤ p) (hx : Available p n w X) (a : ℕ) (rev inv : Bool) :
    Live p (fee n (bits (a+n))) (extend p n d a w rev inv X) := by
  have z := (zero_ready n d).trans h
  have u : Available p n (bits (a+n)) (expandBank n d a w X) :=
    fun i hi => zeroHigh_safe (by omega) (hx i hi) _
  have b : Available p n (bits (a+n)) (blanks n d a inv) :=
    fun _ _ => (fixedWord_safe _ _ _).weaken z
  have g : Accepts p n (test n d rev) :=
    fun _ hj => (mask_ready n d _ (lane_ok rev hj)).trans_le h
  cases rev
  · exact mux_safe g u b
  · exact mux_safe g b u

def length (i : Item n d v) (rev : Bool) := if rev then i.n else i.l.val
theorem bound (i : Item n d v) (rev : Bool) : length i rev ≤ n := by
  have := i.size
  unfold length
  split <;> omega

theorem extend_cell {i : Item n d v} (g : View y i)
    (e : Runs p (fee n (bits (a+n))) (extend p n d a w rev inv X) y)
    (j : Fin n) (l : ℕ) (hl : l<bits (a+n)) :
    y (chosen p (bits (a+n)) j.val l) =
      if j.val < length i rev then y (expandBank n d a w X j.val l)
      else y (blanks n d a inv j.val l) := by
  unfold extend at e
  rw [picked e j l hl]
  cases rev
  · simp only [test,lane,Bool.false_eq_true,if_false,g.active,decide_eq_true_eq,length]
  · have t := active_tail i g j
    simp only [test,t,decide_eq_true_eq,length,if_true]
    split_ifs <;> first | rfl | omega

theorem extend_run {i : Item n d v} (g : View y i) (m : Word (length i rev) a)
    (hx : ∀ j : Fin n, ∀ hj : j.val < length i rev,
      (m ⟨j.val,hj⟩).val < 2^w ∧ Encodes y w (X j.val) (m ⟨j.val,hj⟩).val)
    (e : Runs p (fee n (bits (a+n))) (extend p n d a w rev false X) y) :
    storesLetters y (chosen p (bits (a+n))) (CosetPad.pad (bound i rev) m) := by
  intro j l hl
  rw [extend_cell g e j l hl]
  split
  · rename_i hj
    rw [CosetPad.pad_lt _ _ _ hj]
    exact zeroHigh_nat (hx j hj).1 g.fixed (hx j hj).2 _ l hl
  · rename_i hj
    rw [CosetPad.pad_ge _ _ _ (not_lt.mp hj)]
    exact fixedWord_run g.fixed _ _ l hl

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Choice
section

/-! One schedule supplies the first word, the other rows and their
column keys. Only the two fixed mode bits choose any part of the schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {inv rev : Bool}

abbrev startY (n d : ℕ) := start n d + fee n (bits d)
abbrev startM (n d : ℕ) := startY n d + fee n (bits (d+n))
abbrev finish (n d v : ℕ) := startM n d + fee n (bits (v+n))
def fill (n d : ℕ) (rev inv : Bool) : DataBank :=
  if rev && inv then shifted n d true else fun _ => fixedWord (zero n d) 0
def selectX (n d : ℕ) (rev inv : Bool) :=
  mux (start n d) (bits d) (mask n d) (headAt n d) (fill n d rev inv)
def fromY (n d : ℕ) (rev : Bool) :=
  if rev then shifted n d false else tailAt n d
def selectY (n d : ℕ) (rev inv : Bool) :=
  extend (startY n d) n d d (bits d) rev inv (fromY n d rev)
def selectM (n d v : ℕ) (rev : Bool) :=
  extend (startM n d) n d v (B n) rev false (column n d rev)
def xs (n d : ℕ) := chosen (start n d) (bits d)
def ys (n d : ℕ) := chosen (startY n d) (bits (d+n))
def ms (n d : ℕ) (v : ℕ) := chosen (startM n d) (bits (v+n))

theorem first_safe (n d : ℕ) (rev inv : Bool) :
    Live (start n d) (fee n (bits d)) (selectX n d rev inv) := by
  have h : stop n d ≤ start n d := Nat.le_add_right _ _
  apply mux_safe ((mask_ready n d).weaken h) (lift_bank (head_ready n d)
    ((Nat.le_add_right _ _).trans h))
  unfold fill
  split
  · exact shifted_ready n d true
  · exact fun _ _ => (fixedWord_safe _ _ _).weaken ((zero_ready n d).trans h)

theorem second_safe (n d : ℕ) (rev inv : Bool) :
    Live (startY n d) (fee n (bits (d+n))) (selectY n d rev inv) := by
  have h := Nat.le_add_right (start n d) (fee n (bits d))
  apply extend_safe ((Nat.le_add_right _ _).trans h)
  unfold fromY
  split
  · exact lift_bank (shifted_ready n d false) h
  · exact lift_bank (tail_ready n d)
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h))

theorem third_safe (n d v : ℕ) (rev : Bool) :
    Live (startM n d) (fee n (bits (v+n))) (selectM n d v rev) := by
  have h : stop n d ≤ startM n d := (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact extend_safe h (lift_bank (column_ready n d rev) h) v rev false

theorem arrays (n d v : ℕ) :
    Available (finish n d v) n (bits d) (xs n d) ∧
    Available (finish n d v) n (bits (d+n)) (ys n d) ∧
    Available (finish n d v) n (bits (v+n)) (ms n d v) :=
  ⟨lift_bank (mux_ready (start n d) n (bits d))
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    lift_bank (mux_ready (startY n d) n (bits (d+n))) (Nat.le_add_right _ _),
    mux_ready (startM n d) n (bits (v+n))⟩

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Output
section

/-! Concrete row list with all intermediate availability inequalities. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {inv rev : Bool}

abbrev count (n d v : ℕ) := Grid.gateCost n + (bill n d + (fee n (bits d) +
    (fee n (bits (d+n))+fee n (bits (v+n)))))
def program (n d v : ℕ) (rev inv : Bool) :=
  concatAt (Grid.gateCost n) (grid n d)
    (concatAt (bill n d) (jobs n d inv)
      (concatAt (fee n (bits d)) (selectX n d rev inv)
        (concatAt (fee n (bits (d+n))) (selectY n d rev inv) (selectM n d v rev))))

theorem total (n d v : ℕ) : size n d + count n d v = finish n d v := by
  simp only [finish,startM,startY,start,stop,count,Nat.add_assoc]

theorem live (n d v : ℕ) (rev inv : Bool) :
    Live (size n d) (count n d v) (program n d v rev inv) :=
  concat_safe (grid_safe n d) (concat_safe (jobs_safe n d inv)
    (concat_safe (first_safe n d rev inv) (concat_safe (second_safe n d rev inv)
      (third_safe n d v rev))))

structure State (y : ℕ → Bool) (i : Item n d v) (rev inv : Bool) : Prop extends View y i where
  shift : Runs (stop n d) (bill n d) (jobs n d inv) y
  first : Runs (start n d) (fee n (bits d)) (selectX n d rev inv) y
  second : Runs (startY n d) (fee n (bits (d+n))) (selectY n d rev inv) y
  third : Runs (startM n d) (fee n (bits (v+n))) (selectM n d v rev) y

theorem read (h : n=v*d) (hd : d≤n) (hv : v≤n) {i : Item n d v} (hx : AtBits y 0 i.copyQ)
    (e : Runs (size n d) (count n d v) (program n d v rev inv) y) :
    State y i rev inv := by
  obtain ⟨a,b⟩ := concat_run e
  obtain ⟨c,f⟩ := concat_run b
  obtain ⟨r,u⟩ := concat_run f
  obtain ⟨s,t⟩ := concat_run u
  exact ⟨view h hd hv i hx a,c,r,s,t⟩

theorem static_ready (n d v : ℕ) : size n d ≤ finish n d v ∧ zero n d+2 ≤ finish n d v := by
  have h : stop n d ≤ finish n d v :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  exact ⟨(Nat.le_add_right _ _).trans h,(zero_ready n d).trans h⟩

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Split
section

/-! Pointwise contents of the retained word and the rotated suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

theorem retained (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d)
    (a : State y i rev inv) (e : (rev && inv) = false)
    (hx : ∀ j : Fin n, ∀ hj : j.val < i.l.val,
      Encodes y (bits d) (headAt n d j.val) (x ⟨j.val,hj⟩).val) :
    storesLetters y (xs n d) (zeroWord hd i.l x) := by
  intro j l hl
  rw [xs,picked a.first j l hl,a.active,zeroWord]
  simp only [decide_eq_true_eq]
  split_ifs
  · exact hx j (by assumption) l hl
  · simp only [fill,e,Bool.false_eq_true,if_false]
    exact fixedWord_run a.fixed 0 _ l hl

def fullWord (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :=
  zeroWord hd i.last (Fin.append x z)

def single (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :=
  frame i (fullWord hd i x z) (fullWord hd i x z)

theorem split_run (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d)
    (hx : AtBits y 0 (single hd i x z)) (a : State y i true false) :
    storesLetters y (xs n d) (zeroWord hd i.l x) ∧
    storesLetters y (ys n d) (CosetPad.pad (bound i true) z) := by
  constructor
  · apply retained hd i x a (by decide)
    intro j hj
    have u := (read_data (x:=fullWord hd i x z) (w₀:=fullWord hd i x z) (i₀:=i) hx).2.1 j
    rw [fullWord,joined,dif_pos hj] at u
    exact u
  · refine extend_run (rev:=true) (w:=bits d) (X:=fromY n d true) a.toView z ?_ a.second
    intro j hj
    refine ⟨(LabelRank.letter (z ⟨j.val,hj⟩)).isLt,?_⟩
    have u := sorted (x:=fullWord hd i x z) (w₀:=fullWord hd i x z) hx a.toView a.shift j
    simp only [flipped,Bool.false_eq_true,if_false,fullWord,rotated hd i x z j hj] at u
    exact u

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Merge
section

/-! Recover the concatenated word from low digits, including both empty endpoint cases. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.CutWords
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (W)
open BitCircuit (code)
open SmallValid (bits)
open MainShort (B)
open RectRegisters (Item)
open SchurFront (zeroWord)
open InteractionLayerNext.Order (wordSize pairSize)
open Alternating (data)
open Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

def back (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :=
  restored i (zeroWord hd i.l x) (bound i true) z

theorem merge_run (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d)
    (hx : AtBits y 0 (back hd i x z)) (a : State y i true true) :
    storesLetters y (xs n d) (fullWord hd i x z) := by
  unfold back at hx
  obtain ⟨_,u,w⟩ := recover_data hx
  have hw : WordBank y (readAt n d true) (fun j : Fin n => small (bound i true) z j.rev) := by
    intro j
    rw [readAt,lane_rev]
    exact w j.rev
  intro j l hl
  simp only [fullWord,joined,xs,picked a.first j l hl,a.active,decide_eq_true_eq]
  by_cases hj : j.val < i.l.val
  · rw [if_pos hj,dif_pos hj]
    have t := u j
    rw [zeroWord,dif_pos hj] at t
    exact t l hl
  · rw [if_neg hj,dif_neg hj]
    have t := sort_run (Nat.le_of_lt_succ i.l.isLt) a.active hw a.shift j.rev
    specialize t l hl
    simp only [Function.comp_apply,length,if_true] at t
    rw [returned i z j (not_lt.mp hj)] at t
    simp only [fill,Bool.and_self,if_true,shifted,lane_rev]
    exact t

end FourierSchur.RecursiveCompiler.CutWords

end
end
