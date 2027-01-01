import Reference.Recursion.MateParts
import Reference.Uniformity.GridOffset

-- Recursive Compiler Mate Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Apply a clean sign kick to a permutation computed on demand.
The data register remains unchanged and the computed packet is uncomputed. -/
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
open RectSpec (sign)
variable {w : ℕ} {l : ℕ → ℕ} {F : ∀ j, BinaryMap (l j) (W (f j))}

def parity (P : BinaryMap w (W n)) := (MainShort.phaseMap n none).comp P
def phase (P : BinaryMap w (W n)) : Box := ⟨kickRoom (parity P),kick (parity P)⟩
theorem phase_fits (P : BinaryMap w (W n)) : w≤(phase P).1 := by sorry

theorem phase_print (hf : Fast f) (hl : Fast l) (hp : BinaryPrinted F) :
    Printed (fun j => phase (F j)) := by sorry

theorem phase_run {P : BinaryMap w (W n)} {x : Bits w} {σ : Perm n}
    (hp : ComputesBits P x (Alternating.packet n σ)) :
    run (phase P).2 (ReachPad (phase_fits P) (ket x)) =
      ReachPad (phase_fits P) (sign σ • ket x) := by sorry

theorem phase_price (hn : 2≤n) (P : BinaryMap w (W n)) :
    (phase P).1+(phase P).2.length ≤ w+25*P.count+25005*Grid.scale n := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Kick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The reference phase is applied to the preserved Q label and the
remaining phase to the packed filling. The latter is immediately
followed by the reversible switch. -/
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
open RectRegisters (Item)
open RectMiddle (cfg)
open HodgeData (Config Ordered)
open InteractionLayerNext (chain_length chain_width)

def suffix (hn : 2≤n) (d v : ℕ) := chain (phase (permutation hn d v)) (switch hn d v)
def onQ (hn : 2≤n) (d b : ℕ) :=
  (canonical hn d).comp (BinaryMap.fst (packet_pos hn) b)
def reference (hn : 2≤n) (d b : ℕ) := phase (onQ hn d b)

theorem reference_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun i => reference (hn i) (g i) (u i)) := by sorry

theorem suffix_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hn : ∀ i, 2≤f i) :
    Printed (fun i => suffix (hn i) (g i) (u i)) := by sorry

theorem reference_run (hn : 2≤n) (h : n=v*d) (hd : d≤n) (hv : v≤n)
    (i : Item n d v) (x : Bits b) :
    run (reference hn d b).2 (ReachPad (phase_fits (onQ hn d b)) (ket (join i.copyQ x))) =
      ReachPad (phase_fits (onQ hn d b)) (RectSpec.sign (order h (standard (cfg i))) •
        ket (join i.copyQ x)) := by sorry

theorem suffix_run (hn : 2≤n) (h : n=v*d) :
    PortAction (suffix hn d v).2
      (fun j : HodgeData.Index n d v => ket (input (back j.1 j.2)))
      (fun j => RectSpec.sign (order h (chosen j.1 j.2)) •
        ket (input (front j.1 (j.1.mate j.2)))) 0 := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Ordinary gates and peak width of the two phase computations,
including the generated permutation and its uncomputation. -/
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
open Grid (scale)
open InteractionLayerNext (chain_width chain_length)

theorem reference_cost (hn : 2≤n) (d b : ℕ) :
    (reference hn d b).1+(reference hn d b).2.length ≤ W n+b+54100*scale n := by sorry

theorem suffix_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) :
    (suffix hn d v).1+(suffix hn d v).2.length ≤ 82000*scale n := by sorry

theorem weighted {I : Type} {m l N : ℕ} {c : Circuit N} {x : I → Space m} {z : I → Space l}
    {δ : ℝ} (h : PortAction c x z δ) (f : I → ℂ) :
    PortAction c (fun j => f j • x j) (fun j => f j • z j) δ := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The redundant zero suffix of a Schur word is precisely the clean
extension of the packed integer word. No gates are needed to add it. -/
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
open Alternating (device rawKet spread entry)
open RectShift (front_ket)
open HodgeData (Config Ordered)

theorem extension (n d v : ℕ) :
    PortAction ([] : Circuit (digitLength n (d+n)+SchurCode.wires n (v+n)))
      (fun s : Filling n d v => ket (input s)) rawKet 0 := by sorry

theorem unpack (hn : 2≤n) (d v : ℕ) (hq : 0<q) :
    PortAction (Alternating.device hn d v q).2 (fun s : Filling n d v => ket (input s))
      spread (1/(q:ℝ)) := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end

-- Recursive Compiler Mate Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On every ordered input, compress the alternating state,
compute its sign and complement, and expand on the other side.
The canonical sign is supplied by a phase on the preserved label. -/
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
open HodgeData (Index Config Ordered)
open Alternating (spread)
open InteractionLayerNext.Rows (directed)

def incoming (i : Index n d v) := spread (back i.1 i.2)
def outgoing (i : Index n d v) := spread (front i.1 (i.1.mate i.2))
def block (hn : 2≤n) (d v q : ℕ) :=
  chain (directed (Alternating.device hn d v q) true)
    (chain (suffix hn d v) (Alternating.device hn d v q))

def referenceSign (h : n=v*d) (c : Config n d v) := RectSpec.sign (order h (standard c))
def variableSign (h : n=v*d) (i : Index n d v) := RectSpec.sign (order h (chosen i.1 i.2))
def error (q : ℕ) : ℝ := 1/(q:ℝ)+1/(q:ℝ)

theorem block_run (hn : 2≤n) (h : n=v*d) (hq : 0<q) :
    PortAction (block hn d v q).2
      (fun i : Index n d v => referenceSign h i.1 • incoming i)
      (fun i => HodgeData.phase i • outgoing i) (error q) := by sorry

variable {l : ℕ → ℕ}
theorem block_print (hf : Fast f) (hg : Fast g) (hu : Fast u) (hl : Fast l)
    (hn : ∀ i, 2≤f i) :
    Printed (fun i => block (hn i) (g i) (u i) (l i)) := by sorry

theorem block_cost (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (block hn d v q).2.length ≤
      4*Alternating.price n (v+n) q + 93000*Grid.scale n := by sorry

end FourierSchur.RecursiveCompiler.Complement

end
end
