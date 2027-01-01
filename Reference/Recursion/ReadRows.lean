import Reference.Recursion.GridProgram
import Reference.Hecke.PhaseCorrection
import Reference.Recursion.MaskPrint

-- Recursive Compiler Read Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read and write all four tracks of a Fourier packet using only
consecutive binary addresses. Slots past the end of the path matter. -/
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
open RectWire (pkt)
variable {a b c e : DataBank} {r : ℕ → ℕ}

def block (a b c e : DataBank) (j : ℕ) :=
  if j%4=0 then a (j/4) else if j%4=1 then b (j/4)
  else if j%4=2 then c (j/4) else e (j/4)

def taps (n : ℕ) (r : ℕ → ℕ) (a b c e : DataBank) :=
  interleave (bits n) (mixBanks 1 (fun _ => r) (block a b c e))

theorem taps_safe (hr : Accepts p (bits n) r)
    (ha : Available p n (bits n) a) (hb : Available p n (bits n) b)
    (hc : Available p n (bits n) c) (he : Available p n (bits n) e) :
    Accepts p (W n) (taps n r a b c e) := by sorry

theorem taps_read (q : GateBounds.Pairs n) (hr : Encodes y (bits n) r q.1.val)
    (ha : ∀ j : Fin n, Encodes y (bits n) (a j.val) (field (pkt q) j 0).val)
    (hb : ∀ j : Fin n, Encodes y (bits n) (b j.val) (field (pkt q) j 1).val)
    (hc : ∀ j : Fin n, Encodes y (bits n) (c j.val) (field (pkt q) j 2).val)
    (he : ∀ j : Fin n, Encodes y (bits n) (e j.val) (field (pkt q) j 3).val) :
    Reads y (taps n r a b c e) ((FourierCode.code n).output q) := by sorry

def route (n z : ℕ) : DataBank := fun j => portField n j z
theorem route_safe (n : ℕ) (hz : k<4) : Available (W n) n (bits n) (route n k) := by sorry

theorem source (q : GateBounds.Pairs n) (hx : AtBits y 0 ((FourierCode.code n).output q))
    (j : Fin (n*4+1)) :
    Encodes y (bits n) (wordAt 0 (bits n) j.val) ((pkt q).data j).val := by sorry

theorem track (q : GateBounds.Pairs n) (hx : AtBits y 0 ((FourierCode.code n).output q))
    (z : Fin 4) (j : Fin n) :
    Encodes y (bits n) (route n z.val j.val) (field (pkt q) j z).val := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Read Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same four-track wiring applies to encoding, to the erasing
circuit, and to substituting the canonical tableau. -/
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
variable {A B C D : ℕ → DataBank} {R : ℕ → ℕ → ℕ}

theorem block_fast (ha : BinaryBank A) (hb : BinaryBank B)
    (hc : BinaryBank C) (he : BinaryBank D) :
    BinaryBank (fun q => block (A q) (B q) (C q) (D q)) := by sorry

theorem taps_fast (hf : Fast f) (hr : TableBits R)
    (ha : BinaryBank A) (hb : BinaryBank B)
    (hc : BinaryBank C) (he : BinaryBank D) :
    TableBits (fun q => taps (f q) (R q) (A q) (B q) (C q) (D q)) := by sorry

theorem route_fast (hf : Fast f) (z : ℕ) : BinaryBank (fun q => route (f q) z) := by sorry

theorem header_fast (hf : Fast f) : TableBits (fun q => Grid.header (f q)) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Highest Shape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The standardization of the highest filling is exactly row-major
enumeration. In particular its two coordinate tracks can be printed
with division and remainder, without an oracle for a tableau. -/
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
def positions (hd : height s≤d) (hv : width s≤v) :=
  loc hd hv ∘ (standardize (highest s hd)).val.symm

theorem first_letter (hd : height s≤d) (hv : width s≤v) (j : Fin k) :
    (positions hd hv j).1 = letters (highest s hd) j := by sorry

theorem increasing (hd : height s≤d) (hv : width s≤v) :
    StrictMono (toLex ∘ positions hd hv) := by sorry

theorem major (h : k=d*v) (hd : height s≤d) (hv : width s≤v) :
    positions hd hv = ⇑(Grid.cell h) := by sorry

theorem quotient (h : k=d*v) (hd : height s≤d) (hv : width s≤v) (j : Fin k) :
    ((SchurBasis.μ (highest s hd)).val j).val = j.val/v := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end

-- Recursive Compiler Highest Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All constant registers of the first rectangular branch are
ordinary integer functions of the four binary indices. -/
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

theorem weight (h : n=d*v) (i : Item n d v) (j : Fin n) :
    ((pad i.last (SchurBasis.μ i.top).val) j).val = j.val/v := by sorry

theorem pair (h : n=d*v) (i : Item n d v) (j : Fin n) :
    (field (complete i) j 0).val = j.val/v ∧
    (field (complete i) j 1).val = j.val%v := by sorry

theorem tail (i : Item n d v) (j : Fin n) :
    (field (complete i) j 2).val =
      (if j.val < i.l.val then (field (initial i) j 0).val else (RectWire.order i j).2.val) ∧
    (field (complete i) j 3).val =
      (if j.val < i.l.val then (field (initial i) j 1).val else (RectWire.order i j).1.val) := by sorry

end FourierSchur.RecursiveCompiler.Top

end
end
