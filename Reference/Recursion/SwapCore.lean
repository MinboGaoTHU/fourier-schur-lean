import Reference.Recursion.SwapQ

-- Recursive Compiler Swap Core
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Keep all three spectator blocks contiguous. Only the last
Fourier record is replaced. The arithmetic offset is explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join)
open InteractionLayerNext.Order (wordSize)
open RecursiveTransform.Front (span)

abbrev tall (n d : ℕ) := n*Top.stride n d
abbrev size (n d : ℕ) := wordSize n d + span n d
abbrev full (n d : ℕ) := W n+size n d
def atPacket (p n d : ℕ) := p+wordSize n d+bits n+tall n d

def body (n d : ℕ) (u : Bits (wordSize n d)) (l : Bits (bits n))
    (r : Bits (tall n d)) (q : Bits (W n)) : Bits (size n d) :=
  join u (join l (join r q))

def keep (p n d : ℕ) (A : ℕ → ℕ) :=
  joinAt (wordSize n d) (fun j => p+j)
    (joinAt (bits n) (fun j => p+wordSize n d+j)
      (joinAt (tall n d) (fun j => p+wordSize n d+bits n+j) A))

theorem fits (p n d : ℕ) : atPacket p n d+W n = p+size n d := by sorry

theorem keep_safe {A : ℕ → ℕ} (hp : p+size n d ≤ m) (ha : Accepts m (W n) A) :
    Accepts m (size n d) (keep p n d A) := by sorry

variable {x : Bits (wordSize n d)} {l : Bits (bits n)} {r : Bits (tall n d)} {q s : Bits (W n)}

theorem body_read (hx : AtBits y p (body n d x l r q)) :
    AtBits y (atPacket p n d) q := by sorry

theorem kept {A : ℕ → ℕ} (hx : AtBits y p (body n d x l r q)) (ha : Reads y A s) :
    Reads y (keep p n d A) (body n d x l r s) := by sorry

theorem width_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => wordSize (f q) (g q)) := by sorry

theorem tall_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => tall (f q) (g q)) := by sorry

theorem size_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => size (f q) (g q)) := by sorry

theorem full_fast (hf : Fast f) (hg : Fast g) : Fast (fun q => full (f q) (g q)) := by sorry

theorem atPacket_fast (hu : Fast u) (hf : Fast f) (hg : Fast g) :
    Fast (fun q => atPacket (u q) (f q) (g q)) := by sorry

theorem keep_fast {A : ℕ → ℕ → ℕ} (hu : Fast u) (hf : Fast f) (hg : Fast g) (ha : TableBits A) :
    TableBits (fun q => keep (u q) (f q) (g q) (A q)) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Body
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical packet at a nonzero offset, with arbitrary contents
in each of the carried registers. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join ket)
open InteractionLayerNext.Order (wordSize)
variable {X : Bits (wordSize n d)} {L : Bits (bits n)} {R : Bits (tall n d)}

def fromC (x : Key n d v) (X : Bits (wordSize n d)) (L : Bits (bits n)) (R : Bits (tall n d)) :=
  join x.1.copyQ (body n d X L R (canonical x))
def toQ (x : Key n d v) (X : Bits (wordSize n d)) (L : Bits (bits n)) (R : Bits (tall n d)) :=
  body n d X L R (original x)

def port (p n d j : ℕ) := atPacket p n d+j
def takeQ (n d j : ℕ) := port 0 n d (qTaps n j)
def readT (n d z j l : ℕ) := port (W n) n d (route n z j l)

theorem port_ready (p n d : ℕ) : Accepts (p+size n d) (W n) (port p n d) := by sorry

theorem port_zero (n d : ℕ) : Accepts (size n d) (W n) (port 0 n d) := by sorry

theorem takeQ_ready (n d : ℕ) : Accepts (size n d) (W n) (takeQ n d) := by sorry

theorem readT_ready (n d : ℕ) (hz : k<4) :
    Available (full n d) n (bits n) (readT n d k) := by sorry

theorem takeQ_run (x : Key n d v) (hx : AtBits y 0 (toQ x X L R)) :
    Reads y (takeQ n d) x.1.copyQ := by sorry

theorem parts (x : Key n d v) (hx : AtBits y 0 (fromC x X L R)) :
    AtBits y 0 x.1.copyQ ∧ AtBits y (W n) (body n d X L R (canonical x)) := by sorry

theorem track (x : Key n d v) (hx : AtBits y 0 (fromC x X L R)) (z : Fin 4) (j : Fin n) :
    Encodes y (bits n) (readT n d z.val j.val) (field (withC x) j z).val := by sorry

theorem port_fast (hu : Fast u) (hf : Fast f) (hg : Fast g) :
    TableBits (fun q => port (u q) (f q) (g q)) := by sorry

theorem takeQ_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => takeQ (f q) (g q)) := by sorry

theorem readT_fast (hf : Fast f) (hg : Fast g) (z : ℕ) :
    BinaryBank (fun q => readT (f q) (g q) z) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Load
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The inverse computes exactly the missing canonical packet from
the observed pair. The Q fanout shares the input of that computation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join ket)
open InteractionLayerNext.Order (wordSize)
variable {X : Bits (wordSize n d)} {L : Bits (bits n)} {R : Bits (tall n d)}

def undoRows (hn : 1≤n) (d : ℕ) := (rebuild hn d).pushRows (size n d) (port 0 n d)
def undoWires (hn : 1≤n) (d : ℕ) := joinAt (W n) (takeQ n d)
  (keep 0 n d ((rebuild hn d).pushOut (size n d) (port 0 n d)))

theorem undo_ready (hn : 1≤n) (d : ℕ) :
    Accepts (size n d+Top.fee n) (full n d) (undoWires hn d) := by sorry

def undo (hn : 1≤n) (d : ℕ) : BinaryMap (size n d) (full n d) :=
  ⟨Top.fee n,undoRows hn d,undoWires hn d,(Frames.pos hn).trans_le (Nat.le_add_right _ _),
    (rebuild hn d).push_safe (port_zero n d),undo_ready hn d⟩

theorem undo_run (hn : 1≤n) (h : n=d*v) (hd : d≤n) (hv : v≤n) (x : Key n d v) :
    ComputesBits (undo hn d) (toQ x X L R) (fromC x X L R) := by sorry

theorem undoRows_fast (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    TableRows (fun q => undoRows (hn q) (g q)) := by sorry

theorem undoWires_fast (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    TableBits (fun q => undoWires (hn q) (g q)) := by sorry

theorem undo_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    BinaryPrinted (fun q => undo (hn q) (g q)) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end

-- Recursive Compiler Swap Send
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Forward Boolean map. Every output bit is a wire of the input.
The zero NAND cost here does not omit the later reversible copying
and the removal of the source by the inverse map. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7150
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Exchange
open Model SmallUniform
open RectRegisters (W Item)
open RectReplace (Key withC withQ agree)
open RectCreate (field)
open FourierSchur.RecursiveCompiler.Top (taps route qTaps)
open RowRecursionPrint (bits)
variable {n d v m p a b c k : ℕ} {y : ℕ → Bool}
open Model EffectiveLibraryBits EffectiveLibraryTime A2TM
open RowRecursionPrint (bits_fast)
variable {f g u : ℕ → ℕ}
open NandCompiler (join ket)
open InteractionLayerNext.Order (wordSize)
variable {X : Bits (wordSize n d)} {L : Bits (bits n)} {R : Bits (tall n d)}

def splice (n d : ℕ) := taps n (Grid.header n) (readT n d 0) (readT n d 1)
  (route n 2) (route n 3)
def out (n d : ℕ) := keep (W n) n d (splice n d)

theorem out_safe (n d : ℕ) : Accepts (full n d) (size n d) (out n d) := by sorry

theorem positive (hn : 1≤n) (d : ℕ) : 0<size n d := by sorry

def send (hn : 1≤n) (d : ℕ) : BinaryMap (full n d) (size n d) :=
  ⟨0,fun _ => fixedStep false,out n d,positive hn d,fun _ h => by omega,out_safe n d⟩

theorem send_run (hn : 1≤n) (x : Key n d v) :
    ComputesBits (send hn d) (fromC x X L R) (toQ x X L R) := by sorry

theorem out_fast (hf : Fast f) (hg : Fast g) : TableBits (fun q => out (f q) (g q)) := by sorry

theorem send_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 1≤f q) :
    BinaryPrinted (fun q => send (hn q) (g q)) := by sorry

end FourierSchur.RecursiveCompiler.Exchange

end
end
