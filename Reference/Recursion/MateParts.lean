import Reference.Recursion.MateOrder

-- Recursive Compiler Mate Parts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single generated Boolean function for both sides of the bijection. -/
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

abbrev count (n d v : ℕ) := work n d v + fillCost n d v
def core (n d v : ℕ) := concatAt (work n d v) (scan n d v) (plug n d v)
def columns (n d v : ℕ) := placeBank (bits (d+n)) (result n d v)
def wires (n d v : ℕ) := joinAt (digitLength n (d+n))
  (interleave (bits (d+n)) (result n d v)) (interleave (bits (v+n)) (columns n d v))

theorem space_pos (hn : 2≤n) (d v : ℕ) : 0 < inputSize n d v := by sorry

theorem core_safe (n d v : ℕ) : Live (inputSize n d v) (count n d v) (core n d v) := by sorry

theorem wires_ready (n d v : ℕ) :
    Accepts (inputSize n d v + count n d v) (inputSize n d v) (wires n d v) := by sorry

def exchange (hn : 2≤n) (d v : ℕ) : BinaryMap (inputSize n d v) (inputSize n d v) :=
  ⟨count n d v,core n d v,wires n d v,space_pos hn d v,core_safe n d v,wires_ready n d v⟩

theorem exchange_run (hn : 2≤n) (h : n=v*d) (p : Partition s r) :
    ComputesBits (exchange hn d v) (input r) (input s) := by sorry

def switch (hn : 2≤n) (d v : ℕ) : Box :=
  ⟨bridgeRoom (exchange hn d v) (exchange hn d v),codec (exchange hn d v) (exchange hn d v)⟩

theorem fits (hn : 2≤n) (d v : ℕ) : inputSize n d v ≤ (switch hn d v).1 := by sorry

theorem switch_run (hn : 2≤n) (h : n=v*d) (p : Partition s r) :
    run (switch hn d v).2 (ReachPad (fits hn d v) (ket (input r))) =
      ReachPad (fits hn d v) (ket (input s)) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Taps
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Convert the original-position field of a stable sort into the
same Fourier packet used in the sign computation. -/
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

theorem packet_pos (hn : 2≤n) : 0 < W n := by sorry

def permutation (hn : 2≤n) (d v : ℕ) : BinaryMap (inputSize n d v) (W n) where
  count := work n d v + 2
  rows := concatAt (work n d v) (scan n d v) firstPair
  out := Alternating.send n (finish n d v) (indices n d v)
  pos := packet_pos hn
  safe := concat_safe (scan_safe n d v) (firstPair_safe _)
  ready := by
    rw [← Nat.add_assoc,last]
    exact Alternating.send_safe (ranges n d v).2.1

theorem permutation_run (hn : 2≤n) (h : n=v*d) (p : Partition s r) :
    ComputesBits (permutation hn d v) (input r) (Alternating.packet n (order h p)) := by sorry

open RectRegisters (Item)
open RectMiddle (cfg)

def standardTags (n d : ℕ) :=
  placeBank (Grid.span n) (Grid.output n d false)

theorem standard_safe (n d : ℕ) :
    Available (W n+Grid.gateCost n) n (B n) (standardTags n d) := by sorry

theorem standard_at (i : Item n d v) :
    line (standard (cfg i)) = RectWire.order i := by sorry

theorem tags (h : n=v*d) (hd : d≤n) (hv : v≤n) (i : Item n d v)
    (hx : AtBits y 0 i.copyQ) (e : Runs (W n) (Grid.gateCost n) (Grid.circuit n d) y)
    (j : Fin n) :
    Encodes y (B n) (standardTags n d j.val) (order h (standard (cfg i)) j).val := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary random access to the canonical sign packet and the
dictionary used to look up arbitrary occupied cells. -/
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
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}

def canonical (hn : 2≤n) (d : ℕ) : BinaryMap (W n) (W n) where
  count := Grid.gateCost n + 2
  rows := concatAt (Grid.gateCost n) (Grid.circuit n d) firstPair
  out := Alternating.send n (W n+Grid.gateCost n) (standardTags n d)
  pos := packet_pos hn
  safe := concat_safe (Grid.circuit_safe n d) (firstPair_safe _)
  ready := by
    rw [← Nat.add_assoc]
    exact Alternating.send_safe (standard_safe n d)

theorem canonical_run (hn : 2≤n) (h : n=v*d) (hd : d≤n) (hv : v≤n)
    (i : RectRegisters.Item n d v) : ComputesBits (canonical hn d) i.copyQ
      (Alternating.packet n (order h (standard (RectMiddle.cfg i)))) := by sorry

theorem canonical_print (hf : Fast f) (hg : Fast g) (hn : ∀ i, 2≤f i) :
    BinaryPrinted (fun j => canonical (hn j) (g j)) := by sorry

theorem width_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => keyWidth (f j) (g j) (u j)) := by sorry

theorem size_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => inputSize (f j) (g j) (u j)) := by sorry

theorem probe_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => probe (f j) (g j) (u j)) := by sorry

theorem fee_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => fee (f j) (g j) (u j)) := by sorry

theorem begin_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => beginAt (f j) (g j) (u j)) := by sorry

theorem cursor_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => cursor (f j) (g j) (u j)) := by sorry

theorem price_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => price (f j) (g j) (u j)) := by sorry

theorem finish_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => finish (f j) (g j) (u j)) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform generation of the common scan, its retained sorting indices
and the selector for padding the complement. -/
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
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}

theorem work_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => work (f j) (g j) (u j)) := by sorry

theorem flags_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => flags (f j) (g j) (u j)) := by sorry

theorem scan_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableRows (fun j => scan (f j) (g j) (u j)) := by sorry

theorem bank_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => bank (f j) (g j) (u j)) := by sorry

theorem skip_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableBits (fun j => skip (f j) (g j) (u j)) := by sorry

theorem stride_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    Fast (fun j => stride (f j) (g j) (u j)) := by sorry

theorem filler_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => filler (f j) (g j) (u j)) := by sorry

theorem plug_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    TableRows (fun j => plug (f j) (g j) (u j)) := by sorry

theorem result_fast (hf : Fast f) (hg : Fast g) (hu : Fast u) :
    BinaryBank (fun j => result (f j) (g j) (u j)) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same binary parameters print all the forward and reverse gates. -/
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
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability SmallEraseTM
variable {f g u : ℕ → ℕ}

theorem exchange_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    BinaryPrinted (fun j => exchange (hn j) (g j) (u j)) := by sorry

theorem permutation_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    BinaryPrinted (fun j => permutation (hn j) (g j) (u j)) := by sorry

theorem switch_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun j => switch (hn j) (g j) (u j)) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Explicit charge for dictionary, sort, fillers, and both copies
of the computation in the clean implementation. -/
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
open Grid (scale)

theorem size_bound (hd : d≤n) (hv : v≤n) : inputSize n d v ≤ 2*scale n := by sorry

theorem width_bound (hd : d≤n) (hv : v≤n) : keyWidth n d v ≤ 2*(B n+1) := by sorry

theorem work_bound (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    work n d v ≤ 1102*scale n := by sorry

theorem count_bound (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    count n d v ≤ 1110*scale n := by sorry

theorem switch_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    (switch hn d v).1 + (switch hn d v).2.length ≤ 29000*scale n := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end
