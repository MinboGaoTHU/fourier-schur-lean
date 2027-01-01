import Reference.Recursion.HodgeMaps

-- Recursive Compiler Mate Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! List every cell in the order given by the two fillings.
The order is the unique stable partition of the rectangular grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}

def cell (s : Filling n d v) (i : Fin s.len) := (s.cols i,s.rows i)
def marked (s : Filling n d v) (x : Fin v × Fin d) := decide (∃ j,cell s j = x)
def cells (s r : Filling n d v) := Fin.append (cell s) (cell r)

structure Partition (s r : Filling n d v) : Prop where
  size : s.len+r.len = n
  full : fills s.cols r.cols s.rows r.rows

theorem Partition.flip (p : Partition s r) : Partition r s := by sorry

theorem restrict (s : Filling n d v) :
    StrictMono (toLex ∘ cell s) := by sorry

theorem combine (s r : Filling n d v) :
    cells s r = fun i => (Fin.append s.cols r.cols i,Fin.append s.rows r.rows i) := by sorry

theorem covered (p : Partition s r) : Function.Bijective (cells s r) := by sorry

theorem absent (p : Partition s r) (i : Fin s.len) : marked r (cell s i) = false := by sorry

theorem present (r : Filling n d v) (i : Fin r.len) : marked r (cell r i) = true := by sorry

def line (p : Partition s r) := cells s r ∘ finCongr p.size.symm
def enumeration (p : Partition s r) := Equiv.ofBijective (line p)
  ((covered p).comp (Equiv.bijective _))
def order (h : n=v*d) (p : Partition s r) : Perm n :=
  (enumeration p).trans (Grid.cell h).symm

theorem list_spec (p : Partition s r) :
    StrictMono (RectWire.ranked (marked r) ∘ line p) := by sorry

theorem locate (h : n=v*d) (p : Partition s r) (j : Fin n) :
    Grid.cell h (order h p j) = line p j := by sorry

theorem head_cell (p : Partition s r) (j : Fin n) (hj : j.val < s.len) :
    line p j = cell s ⟨j.val,hj⟩ := by sorry

theorem dividing (p : Partition s r) (j : Fin n) :
    marked r (line p j) = decide (s.len ≤ j.val) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Sign
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signs of two concrete grid permutations give the kernel.
Both permutations list the prefix first, without reversing either list. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open HodgeData (Config Index Ordered)
open RectSpec (kernel sign)

def front (c : Config n d v) (x : Ordered c.m d) : Filling n d v :=
  ⟨c.k,c.hk,c.m,x.val,c.hm,x.property⟩
def back (c : Config n d v) (z : Ordered c.u d) : Filling n d v :=
  ⟨c.n,c.hn,c.u,z.val,c.hu,z.property⟩

theorem standard (c : Config n d v) :
    Partition (front c ⟨c.a,c.ha⟩) (back c ⟨c.b,c.hb⟩) := by sorry

theorem chosen (c : Config n d v) (z : Ordered c.u d) :
    Partition (front c (c.mate z)) (back c z) := by sorry

theorem relative (h : n=v*d) (c : Config n d v) (z : Ordered c.u d) :
    sign (order h (standard c)) * sign (order h (chosen c z)) =
      kernel c.m c.u c.a c.b (c.mate z).val z.val := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Cells
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In the padded alphabet an unused cell has both coordinates
outside the rectangle. Thus no invalid slot can give a positive hit. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

abbrev keyWidth (n d v : ℕ) := span (d+n) (v+n)
abbrev inputSize (n d v : ℕ) := post n (d+n) (v+n)
def input (s : Filling n d v) : Bits (inputSize n d v) := pair (Alternating.column s) (values s)
def wide (n : ℕ) (x : Fin v × Fin d) : Fin (v+n) × Fin (d+n) :=
  (Fin.castLE (Nat.le_add_right _ _) x.1,Fin.castLE (Nat.le_add_right _ _) x.2)
def address (x : Fin v × Fin d) : RoutingRecord.Word (span d v) :=
  ⟨field (bits d) x.1 x.2,
    field_bound (LabelRank.letter x.1).isLt (LabelRank.letter x.2).isLt⟩

theorem distinct : Function.Injective (address (v:=v) (d:=d)) := by sorry

def updates (s : Filling n d v) : RoutingRecord.Data (keyWidth n d v) 0 n :=
  fun j => (cellKey (Alternating.column s) (values s) j,0)

def request (h : n=v*d) (j : Fin n) := address (wide n (Grid.cell h j))

theorem member (s : Filling n d v) (x : Fin v × Fin d) :
    (∃ j, (updates s j).1 = address (wide n x)) ↔ ∃ i, cell s i = x := by sorry

theorem answer (h : n=v*d) (s : Filling n d v) (j : Fin n) :
    (PulseRoute.lookup (updates s) (request h) j).1 = marked s (Grid.cell h j) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The address of every query is a quotient and a remainder. All
payloads are the same row and column codes already used by the input. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

def memory (n d v : ℕ) := Alternating.label n (d+n) (v+n)
def probe (n d v j : ℕ) := joinAt (bits (d+n))
  (fixedWord (inputSize n d v) (j%d)) (fixedWord (inputSize n d v) (j/d))
abbrev beginAt (n d v : ℕ) := inputSize n d v+2
abbrev fee (n d v : ℕ) := GroupQuery.fee n n (keyWidth n d v) 0
abbrev cursor (n d v : ℕ) := beginAt n d v + fee n d v
def ask (n d v : ℕ) := GroupQuery.records (beginAt n d v) n n (keyWidth n d v) 0
  (memory n d v) Grid.blank (probe n d v)
def bit (n d v : ℕ) := GroupQuery.hit (beginAt n d v) n n (keyWidth n d v) 0

theorem banks (n d v : ℕ) :
    GroupQuery.Valid (beginAt n d v) (keyWidth n d v) 0 n n
      (memory n d v) Grid.blank (probe n d v) := by sorry

theorem ask_safe (n d v : ℕ) : Live (beginAt n d v) (fee n d v) (ask n d v) := by sorry

theorem available (n d v : ℕ) : Accepts (cursor n d v) n (bit n d v) := by sorry

theorem probes (h : n=v*d) (hz : FixedPair y (inputSize n d v)) :
    WordBank y (probe n d v) (request h) := by sorry

theorem reads (h : n=v*d) (hx : AtBits y 0 (input r)) (hz : FixedPair y (inputSize n d v)) :
    GroupQuery.Read y (updates r) (request h) (memory n d v) Grid.blank (probe n d v) := by sorry

theorem lookup (h : n=v*d) (hx : AtBits y 0 (input r)) (hz : FixedPair y (inputSize n d v))
    (e : Runs (beginAt n d v) (fee n d v) (ask n d v) y) (j : Fin n) :
    y (bit n d v j.val) = marked r (Grid.cell h j) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Sorting on the single hit bit yields the complement first. Stability
gives the exact permutation, including its order within both blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

def flags (n d v i : ℕ) : ℕ → ℕ := fun _ => bit n d v i
def records (h : n=v*d) (r : Filling n d v) : RoutingRecord.Data 1 (keyWidth n d v) n :=
  fun j => (Grid.digit (marked r (Grid.cell h j)),request h j)
def sort (n d v : ℕ) :=
  stableRows (cursor n d v) n 1 (keyWidth n d v) (flags n d v) (probe n d v)
def bank (n d v : ℕ) :=
  stableBank (cursor n d v) n 1 (keyWidth n d v) (flags n d v) (probe n d v)
abbrev price (n d v : ℕ) := stableCost n 1 (keyWidth n d v)
abbrev finish (n d v : ℕ) := cursor n d v + price n d v
def indices (n d v : ℕ) := placeBank (keyWidth n d v) (bank n d v)
def skip (n d v j : ℕ) := keyBank (keyWidth n d v) n (bank n d v) j 0

theorem ready (n d v : ℕ) :
    ReadyRows (cursor n d v) 1 (keyWidth n d v) n (flags n d v) (probe n d v) := by sorry

theorem sort_safe (n d v : ℕ) : Live (cursor n d v) (price n d v) (sort n d v) := by sorry

theorem ranges (n d v : ℕ) :
    Available (finish n d v) n (keyWidth n d v) (bank n d v) ∧
    Available (finish n d v) n (B n) (indices n d v) ∧
    Accepts (finish n d v) n (skip n d v) := by sorry

theorem order_eq (h : n=v*d) (p : Partition s r) (σ : Perm n)
    (ho : ∀ j l, j ≤ l → (records h r (σ j)).1 ≤ (records h r (σ l)).1)
    (ht : ∀ j l, j ≤ l → (records h r (σ j)).1 = (records h r (σ l)).1 → σ j ≤ σ l) :
    σ = order h p := by sorry

theorem read (h : n=v*d) (p : Partition s r)
    (hx : AtBits y 0 (input r)) (hz : FixedPair y (inputSize n d v))
    (e : Runs (beginAt n d v) (fee n d v) (ask n d v) y)
    (f : Runs (cursor n d v) (price n d v) (sort n d v) y) :
    StableValues y (records h r) (order h p) (bank n d v) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Query
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The common query and stable-sort circuit, with the three output
fields needed for the complement and its relative phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)

abbrev work (n d v : ℕ) := 2 + fee n d v + price n d v
def scan (n d v : ℕ) :=
  concatAt (2 + fee n d v) (concatAt 2 firstPair (ask n d v)) (sort n d v)

theorem last (n d v : ℕ) : inputSize n d v + work n d v = finish n d v := by sorry

theorem scan_safe (n d v : ℕ) : Live (inputSize n d v) (work n d v) (scan n d v) := by sorry

structure Seen (y : ℕ → Bool) (h : n=v*d) (p : Partition s r) : Prop where
  zero : FixedPair y (inputSize n d v)
  sorted : StableValues y (records h r) (order h p) (bank n d v)

theorem scanned (h : n=v*d) (p : Partition s r) (hx : AtBits y 0 (input r))
    (e : Runs (inputSize n d v) (work n d v) (scan n d v) y) : Seen y h p := by sorry

variable {h : n=v*d} {p : Partition s r}
theorem Seen.at_index (g : Seen y h p) (j : Fin n) :
    Encodes y (B n) (indices n d v j.val) (order h p j).val := by sorry

theorem Seen.at_bit (g : Seen y h p) (j : Fin n) :
    y (skip n d v j.val) = decide (s.len ≤ j.val) := by sorry

theorem Seen.at_cell (g : Seen y h p) (j : Fin n) :
    Encodes y (keyWidth n d v) (bank n d v j.val) (address (wide n (line p j))).val := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Discard the occupied suffix by replacing it with the distinct
padding addresses, so the same circuit can be run again in reverse. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Complement
open Model NandCompiler Tableaux SmallUniform
open Direct.Explicit (Box Link normalized)
open InteractionLayerNext (PortAction Printed chain chain_action chain_printed)
open SchurSlice (Sorted W)
open BitCircuit (code)
open LabelConversion (Packed)
open RectSpec (Stab)
open HodgePrepare (delta)
variable {n d v k q : ℕ}
open SmallValid (bits)
open MainShort (B)
open RectHodge (fills)
open Alternating (Filling column values data pair)
open CosetPad (pad)
variable {a b z t : ℕ} {y : ℕ → Bool} {X M A : DataBank}
variable {s r : Filling n d v}
open OriginalAlphabet
open Alternating (cellKey span post label row col)
abbrev stride (n d v : ℕ) := 4*keyWidth n d v
abbrev fillCost (n d v : ℕ) := stride n d v*n
def start (n d v j : ℕ) := finish n d v + stride n d v*j
def filler (n d v j : ℕ) := joinAt (bits (d+n))
  (fixedWord (inputSize n d v) (d+j)) (fixedWord (inputSize n d v) (v+j))
def plug (n d v : ℕ) := tile (stride n d v) (fun j =>
  moveRows (start n d v j) (skip n d v j) (filler n d v j) (bank n d v j))
def result (n d v j : ℕ) := moved (start n d v j)

theorem plug_safe (n d v : ℕ) :
    Live (finish n d v) (fillCost n d v) (plug n d v) := by sorry

theorem ready_result (n d v : ℕ) :
    Available (finish n d v+fillCost n d v) n (keyWidth n d v) (result n d v) := by sorry

theorem plugged {h : n=v*d} {p : Partition s r}
    (g : Seen y h p) (e : Runs (finish n d v) (fillCost n d v) (plug n d v) y) :
    WordBank y (result n d v) (cellKey (Alternating.column s) (values s)) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end
