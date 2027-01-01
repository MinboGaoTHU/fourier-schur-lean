import Reference.Recursion.RelayGlobal

-- Recursive Compiler Relay Small
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The final inverse extension has four ordered digital calls. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)

open PermutationCalls (Budget tailKeys)

theorem end_budget (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    Budget T (endGate T (job L M r w A i)) (tailKeys L M r w A [] [])
      (material L M r A e + external L M r w) := by sorry

theorem pay_four (h : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (codes L M r w A))
    {S : ℕ} (g : Budget T v (tailKeys L M r w A [] []) S) :
    v.1 ≤ S ∧ Paid lib v.2 (S+4*J) (4*J) H := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Store
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform bound for every pair of forward and reverse slots. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)

def initial (L M r A : ℕ) := 10^10*M*(initialWidth L M r A+1)^3

def spaceFee (L M r A e : ℕ) :=
  (explicitJ L M r A+1)*(PermutationCalls.slotWidth L M r A e + fee L M r A)

theorem storage (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A) (i : ℕ) :
    PermutationCalls.Line.room ticks (localWord T) (job L M r w A i) ≤ spaceFee L M r A e := by sorry

theorem start_pay (x : Input L M r w) (i A : ℕ) :
    let u := sampler (job L M r w A i)
    u.2.length + 6*u.1 ≤ initial L M r A := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary capacities use linear data storage and polynomial scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open Direct.Explicit
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)

theorem digit_sum (n : ℕ) : SmallDigits.size n ≤ n*(bits n+1) := by sorry

theorem frame_cost (hn : 2≤n) (D : ℕ) :
    capacityWidth n D ≤ 500*n*(bits n+1) + allot n D := by sorry

theorem binary_frame (hn : 2≤n) (N : ℕ) :
    (Binary.callAt N n).1 ≤ 500*n*(bits n+1)+allot n (Binary.precision N n) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Free
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The polynomial bound is independent of capacities and the caller. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open Direct.Explicit
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)

def scratch (N : ℕ) := SmallCost.poly (11+6*N)

theorem scratch_power : ∃ c d : ℕ, ∀ N : ℕ, 1 ≤ N → scratch N ≤ c*N^d := by sorry

def memoryFee (M N : ℕ) := 5000000000000*(M*N + scratch N)

theorem memory_fit (hn : 2≤n) (h : n ≤ M) (hm : bits M+1 ≤ N) :
    (Binary.callAt N n).1 ≤ memoryFee M N := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Head
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The terminal control only pays for the two scratch regions. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop.Trigger
open Model Model.Generation SmallUniform SmallEraseTM
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open NandCompiler (ket join zeros)
open InteractionLayerNext (Printed chain chain_printed)
open Toffoli (flipAt perm cx)
variable {N n m p D a b j k i : ℕ} {f g h u : ℕ → ℕ} {x y z : Fin N}
variable {C F : ℕ → Cell} {v : Cell} {δ ε : ℝ}
open QueryPhysical (Library)
open RowExtension (Paid)
open Strict.UniformStop (echo echo_run echo_print guarded_paid)
open DigitalPulse.Edge.Echo (pad_zero)
open PulseSlot.Variable.Physical.Digit.Unified.Switch (Rest)
variable {lib : Library} {H : ℝ} {J K : ℕ}
open CutWidthProjection (Inputs)
open InitLaunch (Domain)
open RowHalvingPrint (state pairBits)
open Strict.UniformStop (column_zero)
open RowHalving (amplitude liftLabel)
variable {M r d w t L A B : ℕ} {θ : ℝ}
open InteractionLayerNext.Rows (directed)
open InteractionLayerNext (chain_length chain_width)
open TransformReduction (Machine)
open MainPhysical (Ordered)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base)
open PermutationCalls (axis)
open PermutationNetwork (job runAt)
open RowRecursionPrice (tolerance)
open InitCapacity (factor)
variable {T V : Machine} {e : ℕ} {X : ℝ}
open PermutationCalls (ticks ticks_job ticks_small)
open PermutationCalls.Line (build)
open InteractionLayerNext (Printed)
variable {Z : Machine} {q : ℕ}
open Permutation (block block_print)
open RowHalvingScale (calls)
open PermutationPreparation (alphabet dimension)
open Direct (inverseEnd)
open RowExtension (Covers)
open RowEncoding (Lock)
open PermutationCalls (regular codes transcript)
open Ledger (serial)
open Direct.Explicit.Lane (coefficient)
open Permutation (total material external scale area constant)
open Direct.Explicit
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)

def tiles (M N : ℕ) := coefficient*M*(N+2)^5

theorem bank_space (hd : 2≤d) (hw : 1≤w) (h : d*w ≤ M) (hm : (M:ℝ) ≤ Real.exp N)
    (hb : bits M+1 ≤ N) :
    (bank N d w).1 ≤ tiles M N + memoryFee M N := by sorry

theorem rooms (x : Input L M r w) (hm : (M:ℝ)≤Real.exp (L^2:ℕ))
    (hb : bits M+1 ≤ L^2) (A i : ℕ) :
    let z := job L M r w A i
    (block 3 z).1 + (block 2 z).1 ≤ 2*(tiles M (L^2) + memoryFee M (L^2)) := by sorry

theorem delta_terminal (T : Machine) (z : ℕ) :
    (endGate T z).2.length = (inverseEnd T idle idle z).2.length +
      (block 3 z).2.length + (block 2 z).2.length := by sorry

theorem locked_gap {a b : Cell} {l : List ℕ} {s m : ℕ}
    (u : Budget T a l (m+s)) (v : PermutationCalls.Has T b l)
    (h : a.2.length = b.2.length + m) : a.1 ≤ s := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
