import Reference.Recursion.CutRotate

-- Recursive Compiler Cut Template
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live p (fee n w) (mux p w c X Y) := by sorry

theorem mux_ready (p n w : ℕ) : Available (p+fee n w) n w (chosen p w) := by sorry

theorem mux_value (h : Runs p (fee n w) (mux p w c X Y) y) (j : Fin n)
    (ha : Encodes y w (X j.val) a) (hb : Encodes y w (Y j.val) b) :
    Encodes y w (chosen p w j.val) (if y (c j.val) then a else b) := by sorry

theorem mux_fast (hl : Fast l) (hf : Fast f) (hc : TableBits R)
    (ha : BinaryBank S) (hb : BinaryBank T) :
    TableRows (fun q => mux (l q) (f q) (R q) (S q) (T q)) := by sorry

theorem chosen_fast (hl : Fast l) (hf : Fast f) :
    BinaryBank (fun q => chosen (l q) (f q)) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      if y (c j.val) then y (X j.val k) else y (Y j.val k) := by sorry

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
    Live p (fee n (bits (a+n))) (extend p n d a w rev inv X) := by sorry

def length (i : Item n d v) (rev : Bool) := if rev then i.n else i.l.val
theorem bound (i : Item n d v) (rev : Bool) : length i rev ≤ n := by sorry

theorem extend_cell {i : Item n d v} (g : View y i)
    (e : Runs p (fee n (bits (a+n))) (extend p n d a w rev inv X) y)
    (j : Fin n) (l : ℕ) (hl : l<bits (a+n)) :
    y (chosen p (bits (a+n)) j.val l) =
      if j.val < length i rev then y (expandBank n d a w X j.val l)
      else y (blanks n d a inv j.val l) := by sorry

theorem extend_run {i : Item n d v} (g : View y i) (m : Word (length i rev) a)
    (hx : ∀ j : Fin n, ∀ hj : j.val < length i rev,
      (m ⟨j.val,hj⟩).val < 2^w ∧ Encodes y w (X j.val) (m ⟨j.val,hj⟩).val)
    (e : Runs p (fee n (bits (a+n))) (extend p n d a w rev false X) y) :
    storesLetters y (chosen p (bits (a+n))) (CosetPad.pad (bound i rev) m) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Choice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Live (start n d) (fee n (bits d)) (selectX n d rev inv) := by sorry

theorem second_safe (n d : ℕ) (rev inv : Bool) :
    Live (startY n d) (fee n (bits (d+n))) (selectY n d rev inv) := by sorry

theorem third_safe (n d v : ℕ) (rev : Bool) :
    Live (startM n d) (fee n (bits (v+n))) (selectM n d v rev) := by sorry

theorem arrays (n d v : ℕ) :
    Available (finish n d v) n (bits d) (xs n d) ∧
    Available (finish n d v) n (bits (d+n)) (ys n d) ∧
    Available (finish n d v) n (bits (v+n)) (ms n d v) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem total (n d v : ℕ) : size n d + count n d v = finish n d v := by sorry

theorem live (n d v : ℕ) (rev inv : Bool) :
    Live (size n d) (count n d v) (program n d v rev inv) := by sorry

structure State (y : ℕ → Bool) (i : Item n d v) (rev inv : Bool) : Prop extends View y i where
  shift : Runs (stop n d) (bill n d) (jobs n d inv) y
  first : Runs (start n d) (fee n (bits d)) (selectX n d rev inv) y
  second : Runs (startY n d) (fee n (bits (d+n))) (selectY n d rev inv) y
  third : Runs (startM n d) (fee n (bits (v+n))) (selectM n d v rev) y

theorem read (h : n=v*d) (hd : d≤n) (hv : v≤n) {i : Item n d v} (hx : AtBits y 0 i.copyQ)
    (e : Runs (size n d) (count n d v) (program n d v rev inv) y) :
    State y i rev inv := by sorry

theorem static_ready (n d v : ℕ) : size n d ≤ finish n d v ∧ zero n d+2 ≤ finish n d v := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    storesLetters y (xs n d) (zeroWord hd i.l x) := by sorry

def fullWord (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :=
  zeroWord hd i.last (Fin.append x z)

def single (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d) :=
  frame i (fullWord hd i x z) (fullWord hd i x z)

theorem split_run (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (z : Word i.n d)
    (hx : AtBits y 0 (single hd i x z)) (a : State y i true false) :
    storesLetters y (xs n d) (zeroWord hd i.l x) ∧
    storesLetters y (ys n d) (CosetPad.pad (bound i true) z) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Merge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    storesLetters y (xs n d) (fullWord hd i x z) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end
