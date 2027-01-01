import Reference.Recursion.LatchRest

-- Recursive Compiler Latch Upper
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The middle transform, including the reversible parsers, has linear width up to logarithms. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open Grid (scale)
open InteractionLayerNext (chain_width)
open Direct.Explicit (Box)
open SchurSlice (W)
open MainShort (B)
open InteractionLayerNext.Order (wordSize)
variable {q : ℕ}

theorem held_width (p : ℕ) (c : Box) : (leave p c).1 = p+c.1 := by sorry

theorem reverse_width (c : Box) : (InteractionLayerNext.Rows.directed c true).1 = c.1 := by sorry

theorem middle_width (hn : 2≤n) (hd : d≤n) (hv : v≤n) (q : ℕ) :
    (CutWords.middle hn d v q).1 ≤ 2*Alternating.price n (v+n) q + 88000*scale n := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Width of the three Fourier calls on the same register bank. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open Grid (scale)
open InteractionLayerNext (chain_width)
open Direct.Explicit (Box)
open SchurSlice (W)
open MainShort (B)
open InteractionLayerNext.Order (wordSize)
variable {q : ℕ}
open Direct.Explicit
variable {N : ℕ}

theorem first_width (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (N : ℕ) :
    (Lane.ready hn hd N).1 ≤ 163000000*cosetFrontScale n (d+n) (Lane.denominator N)
      + 3*scale n + (Binary.callAt N n).1 := by sorry

theorem bundle_width (n d : ℕ) (p : Lane.Pieces) (S : Box) :
    (Lane.bundle n d p S).1 ≤
      p.init.1 + p.middle.1 + p.swap.1 + W n + wordSize n d + S.1 := by sorry

theorem raw_width (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n) (N : ℕ) :
    (Lane.rectangle hn hd v N).1 ≤ 2*Alternating.price n (v+n) (Lane.denominator (N+1)) +
      135000*scale n + 163000000*cosetFrontScale n (d+n) (Lane.denominator N) +
      (Binary.callAt N n).1 := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch First
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial workspace and the actual Fourier charge at the packed address. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open Grid (scale)
open InteractionLayerNext (chain_width)
open Direct.Explicit (Box)
open SchurSlice (W)
open MainShort (B)
open InteractionLayerNext.Order (wordSize)
variable {q : ℕ}
open Direct.Explicit
variable {N : ℕ}

theorem rectangle_width (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ) ≤ Real.exp N) :
    (Lane.rectangle hn hd v N).1 ≤ Lane.coefficient*n*(N+2)^5 + (Binary.callAt N n).1 := by sorry

theorem rectangle_amount (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ) ≤ Real.exp N) :
    amount (Lane.rectangle hn hd v N) ≤
      7*(Lane.coefficient*n*(N+2)^5) + 3*amount (Binary.callAt N n) := by sorry

open InteractionLayerNext.Rows (pack)
open RowRecursionPrice (Input width delta)
variable {L s : ℕ}

theorem packed_amount (x : Input L M r s w) (h : (M:ℝ) ≤ Real.exp N) :
    let z := pack N L M r s w
    amount (Lane.dispatch z) ≤
      7*(Lane.coefficient*M*(N+2)^5) + 3*amount (Binary.actual z) := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Column
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Billed decomposition of the very same three Fourier lists, including the adjoint occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}

theorem inverse {a : Cell} (p : Paid lib a.2 J K H) :
    Paid lib (directed a true).2 J K H := by sorry

theorem bundle_paid (n d : ℕ) (p : Lane.Pieces) (S : Box)
    (u : Paid lib S.2 J K H) :
    Paid lib (Lane.bundle n d p S).2 (Lane.fixed p + 3*J) (3*K) H := by sorry

theorem ready_paid (hn : 2≤n) (hd : 2≤d) (h : (n:ℝ) ≤ Real.exp N) (hs : d≤n)
    (u : Paid lib (Binary.callAt N n).2 J K H) :
    Paid lib (Lane.ready hn hd N).2 (163000000*(4*6^4*n*(N+1)^5)+J) K H := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end

-- Recursive Compiler Latch Vector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Substitution at the exact width and precision of the row request. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Strict.UniformStop
open Model Model.Generation SmallUniform
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open Control (flat)
open ShuffleLift (slot slot_ket slot_block)
open RowRecursionBoundary (branches)
open InteractionLayerNext (PortAction Printed chain chain_printed)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (arm grow double Rest)
open SmallEraseTM (parameters)
open EffectiveLibraryBits hiding pack
open EffectiveLibraryTime A2TM Computability
open RowExtensionPrinter
open RowCut (Words)
open AppendInsert (Source)
variable {n m p K M r d w h v : ℕ} {F : Circuit n} {t ε δ : ℝ}
variable {f g u l : ℕ → ℕ}

open QueryPhysical
open RowExtension (Paid)
open Ledger (serial spectator line four)
open InteractionLayerNext.Rows (directed pack execute)
open RowRecursionPrice (Input delta width retained tolerance)
open Direct.Explicit
open PulseSlot.Variable.Physical.Digit.Unified
variable {lib : Library} {H : ℝ} {J j k b s L N : ℕ} {T E : ℕ → Cell}

theorem rectangle_paid (hn : 2≤n) (hd : 2≤d) (hs : d≤n) (hv : v≤n)
    (h : (n:ℝ)≤Real.exp N) (u : Paid lib (Binary.callAt N n).2 J K H) :
    Paid lib (Lane.rectangle hn hd v N).2 (Lane.coefficient*n*(N+2)^5+3*J) (3*K) H := by sorry

theorem at_address (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N)
    (u : Paid lib (Binary.actual (pack N L M r s w)).2 J K H) :
    Paid lib (Lane.dispatch (pack N L M r s w)).2
      (Lane.coefficient*M*(N+2)^5+3*J) (3*K) H := by sorry

theorem work_paid (x : Input L M r s w) (h : (M:ℝ)≤Real.exp N)
    (e : Paid lib (E (pack N L M r s w)).2 J K H)
    (u : Paid lib (Binary.actual (pack N L M r s w)).2 j k H) :
    Paid lib (Insertion.work E Lane.dispatch (pack N L M r s w)).2
      (AppendRoute.fee M+J+(Lane.coefficient*M*(N+2)^5+3*j)) (3*k+K) H := by sorry

end FourierSchur.RecursiveCompiler.Strict.UniformStop

end
end
