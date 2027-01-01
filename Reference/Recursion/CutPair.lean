import Reference.Recursion.CutTemplate

-- Recursive Compiler Cut Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Repacking two words of the same variable length and recovering their zero tails. -/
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

def twins (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d) :=
  frame i (zeroWord hd i.l x) (zeroWord hd i.l z)
def undo (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d) :=
  restored i (zeroWord hd i.l x) (bound i false) z

theorem keep (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d) (a : State y i false inv)
    (hx : storesLetters y (headAt n d) (zeroWord hd i.l x)) :
    storesLetters y (xs n d) (zeroWord hd i.l x) := by sorry

theorem twins_run (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d)
    (hx : AtBits y 0 (twins hd i x z)) (a : State y i false false) :
    storesLetters y (xs n d) (zeroWord hd i.l x) ∧
    storesLetters y (ys n d) (CosetPad.pad (bound i false) z) := by sorry

theorem undo_run (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d)
    (hx : AtBits y 0 (undo hd i x z)) (a : State y i false true) :
    storesLetters y (xs n d) (zeroWord hd i.l x) ∧
    storesLetters y (ys n d) (zeroWord hd i.l z) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Check
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both column arrays come from the tableau in the input register. -/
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

theorem col_fits (hv : v ≤ n) (c : Fin v) : c.val < 2^B n := by sorry

theorem cols_right (hv : v≤n) (i : Item n d v) (a : State y i true false) :
    storesLetters y (ms n d v) (CosetPad.pad (bound i true) i.us) := by sorry

theorem cols_left (hv : v≤n) (i : Item n d v) (a : State y i false false) :
    storesLetters y (ms n d v) (CosetPad.pad (bound i false) i.ms) := by sorry

def out (n d v : ℕ) := joinAt (W n) id
  (joinAt (digitLength n d) (interleave (bits d) (xs n d))
    (joinAt (digitLength n (d+n)) (interleave (bits (d+n)) (ys n d))
      (interleave (bits (v+n)) (ms n d v))))

def firstOut (n d : ℕ) := joinAt (W n) id
  (joinAt (B n) (fixedWord (zero n d) n) (interleave (bits d) (xs n d)))
def twinOut (n d : ℕ) := joinAt (W n) id
  (joinAt (wordSize n d)
    (joinAt (B n) (Grid.header n) (interleave (bits d) (xs n d)))
    (joinAt (B n) (Grid.header n) (interleave (bits d) (ys n d))))

theorem front_read (hd : 2≤d) (hv : v≤n) (i : Item n d v) (x : Word i.l.val d)
    (z : Word i.n d) (hx : AtBits y 0 (single hd i x z)) (a : State y i true false) :
    Reads y (out n d v) (before hd i x z) := by sorry

theorem pair_read (hd : 2≤d) (hv : v≤n) (i : Item n d v) (x z : Word i.l.val d)
    (hx : AtBits y 0 (twins hd i x z)) (a : State y i false false) :
    Reads y (out n d v) (after hd i x z) := by sorry

theorem whole_read (hd : 2≤d) (i : Item n d v) (x : Word i.l.val d)
    (z : Word i.n d) (hx : AtBits y 0 (back hd i x z)) (a : State y i true true) :
    Reads y (firstOut n d) (whole hd i x z) := by sorry

theorem double_read (hd : 2≤d) (i : Item n d v) (x z : Word i.l.val d)
    (hx : AtBits y 0 (undo hd i x z)) (a : State y i false true) :
    Reads y (twinOut n d) (double hd i x z) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Total Boolean maps with certified input and output ranges. -/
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

abbrev wide (n d v : ℕ) := W n + (digitLength n d + Complement.inputSize n d v)
abbrev short (n d : ℕ) := W n + wordSize n d
abbrev two (n d : ℕ) := W n + pairSize n d

theorem q_ready (n d v : ℕ) : Accepts (finish n d v) (W n) id := by sorry

theorem size_pos (hn : 2≤n) (d : ℕ) : 0 < size n d := by sorry

def expand (hn : 2≤n) (d v : ℕ) (rev : Bool) : BinaryMap (size n d) (wide n d v) :=
  ⟨count n d v,program n d v rev false,out n d v,(Complement.packet_pos hn).trans_le (Nat.le_add_right _ _),live n d v rev false,by
    rw [total]
    obtain ⟨s,t,u⟩ := arrays n d v
    exact join_safe (q_ready n d v) (join_safe (interleave_safe s)
      (join_safe (interleave_safe t) (interleave_safe u)))⟩

def shrink (hn : 2≤n) (d v : ℕ) : BinaryMap (size n d) (short n d) :=
  ⟨count n d v,program n d v true true,firstOut n d,(Complement.packet_pos hn).trans_le (Nat.le_add_right _ _),live n d v true true,by
    rw [total]
    exact join_safe (q_ready n d v) (join_safe
      ((fixedWord_safe (zero n d) n (B n)).weaken (static_ready n d v).2)
      (interleave_safe (arrays n d v).1))⟩

def compress (hn : 2≤n) (d v : ℕ) : BinaryMap (size n d) (two n d) :=
  ⟨count n d v,program n d v false true,twinOut n d,(Complement.packet_pos hn).trans_le (Nat.le_add_right _ _),live n d v false true,by
    rw [total]
    obtain ⟨s,t,_⟩ := arrays n d v
    have g := (Grid.header_ready n).weaken
      ((Nat.le_add_right _ _).trans (static_ready n d v).1)
    have u : Available (finish n d v) n (bits d) (ys n d) := fun j hj l hl =>
      t j hj l (hl.trans_le (Nat.clog_mono_right _ (Nat.le_add_right d n)))
    exact join_safe (q_ready n d v) (join_safe (join_safe g (interleave_safe s))
      (join_safe g (interleave_safe u)))⟩

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge every row, including the masked arrays even on inverse calls. -/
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

open Grid (scale)

theorem fee_cost (ha : a≤n+n) : fee n (bits a) ≤ 4*scale n := by sorry

theorem count_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) : count n d v ≤ 1272*scale n := by sorry

theorem widths (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    size n d ≤ 7*scale n ∧ wide n d v ≤ 8*scale n ∧ short n d ≤ 7*scale n ∧
    two n d ≤ 9*scale n := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary random access to the remapped query and sorting stages. -/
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

theorem size_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => size (f q) (g q)) := by sorry

theorem remap_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => remap (f q) (g q)) := by sorry

theorem mask_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => mask (f q) (g q)) := by sorry

theorem column_fast (hf : Fast f) (hg : Fast g) (rev : Bool) :
    BinaryBank (fun q => column (f q) (g q) rev) := by sorry

theorem zero_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => zero (f q) (g q)) := by sorry

theorem grid_fast (hf : Fast f) (hg : Fast g) : TableRows (fun q => grid (f q) (g q)) := by sorry

theorem stop_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => stop (f q) (g q)) := by sorry

theorem lane_fast (hf : Fast f) (rev : Bool) : TableBits (fun q => lane rev (f q)) := by sorry

theorem head_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => headAt (f q) (g q)) := by sorry

theorem tail_fast (hf : Fast f) (hg : Fast g) : BinaryBank (fun q => tailAt (f q) (g q)) := by sorry

theorem read_fast (hf : Fast f) (hg : Fast g) (inv : Bool) :
    BinaryBank (fun q => readAt (f q) (g q) inv) := by sorry

theorem pattern_fast (hf : Fast f) (hg : Fast g) :
    BinaryBank (fun q => pattern (mask (f q) (g q))) := by sorry

theorem bill_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => bill (f q) (g q)) := by sorry

theorem start_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => start (f q) (g q)) := by sorry

theorem jobs_fast (hf : Fast f) (hg : Fast g) (inv : Bool) :
    TableRows (fun q => jobs (f q) (g q) inv) := by sorry

theorem shifted_fast (hf : Fast f) (hg : Fast g) (inv : Bool) :
    BinaryBank (fun q => shifted (f q) (g q) inv) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end

-- Recursive Compiler Cut Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation of the live/dead selectors and their exact concatenation. -/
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
open _root_.FourierSchur.RecursiveCompiler.Complement (tagged held whole double before after)
variable {n d v k q t i z a b p w : ℕ} {y : ℕ → Bool}
variable {X Y M : DataBank} {f g u l e : ℕ → ℕ}
open EffectiveLibraryBits EffectiveLibraryTime SmallEraseTM A2TM Computability
variable {h : ℕ → ℕ} {S T : ℕ → DataBank} {R : ℕ → ℕ → ℕ}
variable {i₀ : Item n d v} {rev inv : Bool}

theorem fee_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => fee (f q) (g q)) := by sorry

theorem startY_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => startY (f q) (g q)) := by sorry

theorem startM_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => startM (f q) (g q)) := by sorry

theorem extend_fast {p₀ : ℕ → ℕ} (hp : Fast p₀) (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Fast l)
    (rev inv : Bool) (hs : BinaryBank S) :
    TableRows (fun q => extend (p₀ q) (f q) (g q) (u q) (l q) rev inv (S q)) := by sorry

theorem selectX_fast (hf : Fast f) (hg : Fast g) (rev inv : Bool) :
    TableRows (fun q => selectX (f q) (g q) rev inv) := by sorry

theorem selectY_fast (hf : Fast f) (hg : Fast g) (rev inv : Bool) :
    TableRows (fun q => selectY (f q) (g q) rev inv) := by sorry

theorem selectM_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) (rev : Bool) :
    TableRows (fun q => selectM (f q) (g q) (u q) rev) := by sorry

theorem count_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun q => count (f q) (g q) (u q)) := by sorry

theorem program_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) (rev inv : Bool) :
    TableRows (fun q => program (f q) (g q) (u q) rev inv) := by sorry

end FourierSchur.RecursiveCompiler.CutWords

end
end
