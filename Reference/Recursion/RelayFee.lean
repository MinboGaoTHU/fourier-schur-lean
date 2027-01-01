import Reference.Recursion.RelaySmall
import Reference.Recursion.RelayGlobal

-- Recursive Compiler Relay Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Remove the length of both subroutines from the wire estimate without removing their scratch. -/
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

def lastSpace (L M r A e : ℕ) := material L M r A e + 12*memoryFee M (L^2)

theorem end_space (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    (endGate T (job L M r w A i)).1 ≤ lastSpace L M r A e := by sorry

theorem end_paid (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := endGate T (job L M r w A i)
    let b := M*(L^2)^e
    Paid lib u.2 (material L M r A e + total L M r w + 4*b) (4*b)
      (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pay the history writes, both copies of each controlled block and the exact ordered calls. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)

def registerFee (L M r A e : ℕ) :=
  initial L M r A + spaceFee L M r A e + lastSpace L M r A e

def invoice (D L M r w A e : ℕ) :=
  let b := M*(L^2)^e
  initial L M r A + 8 + (explicitJ L M r A * cycleFee D b (fee L M r A) +
    (2*(material L M r A e + total L M r w + 4*b)+14*(D+1)+2))

theorem wiring (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let z := job L M r w A i
    let D := rack T (endGate T) z
    D ≤ registerFee L M r A e ∧
    Paid lib (circuit T z).2 (invoice D L M r w A e)
      (2*Permutation.area L M r A e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Absorb the recorded initialization, wire and memory charges into one polynomial. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)

def allowance (c : ℕ) := 10^10+4012+Permutation.constant+12*(5000000000000*(1+c))

theorem base_scale (hm : 1 ≤ M) (hn : 1 ≤ N) (hc : scratch N ≤ c*N^d) (e : ℕ) :
    memoryFee M N ≤ 5000000000000*(1+c)*scale M N (e+d) := by sorry

theorem input_scale (hi : initialWidth L M r A + 1 ≤ L^2)
    (hj : 2*explicitJ L M r A+4 ≤ L^2) (e d : ℕ) :
    let S := scale M (L^2) (e+d)
    initial L M r A ≤ 10^10*S ∧ spaceFee L M r A e ≤ 4012*S ∧
    fee L M r A ≤ 4000*S ∧ M*(L^2)^e ≤ S := by sorry

theorem reg_scale (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L))
    (hX : 0≤X) (hb : 16*(factor A X+1) ≤ (L:ℝ))
    (hc : scratch (L^2) ≤ c*(L^2)^d) (e : ℕ) :
    let S := scale M (L^2) (e+d)
    registerFee L M r A e ≤ allowance c*S ∧
    material L M r A e ≤ Permutation.constant*S ∧ Permutation.area L M r A e ≤ S := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Align
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial ordinary gate bound with the Fourier lengths appearing only twice. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)

def coefficientAll (c : ℕ) :=
  (10^10+8200+2*Permutation.constant+56*allowance c)

theorem wrap_sum {G P F U R Q S : ℕ} (hn : 1≤N) (hs : 1≤S) (hj : J≤N)
    (hg : G≤10^10*S) (hp : P ≤ Permutation.constant*S) (hf : F≤4000*S)
    (hu : U≤S) (hr : R≤allowance c*S) :
    G+8 + (J*cycleFee R U F + (2*(P+Q+4*U)+14*(R+1)+2)) ≤
      coefficientAll c*(S*N)+2*Q := by sorry

theorem invoice_bound (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L))
    (hX : 0≤X) (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hc : scratch (L^2) ≤ c*(L^2)^d)
    (hD : D ≤ registerFee L M r A e) :
    invoice D L M r w A e ≤ coefficientAll c*(M*(L^2)^(e+d+9))+2*total L M r w := by sorry

theorem charge (ht : Printed T) (ho : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (i : ℕ)
    (hc : scratch (L^2) ≤ c*(L^2)^d) :
    Strict.UniformStop.bothWays lib (circuit T (job L M r w A i))
      (coefficientAll c*(M*L^(2*(e+d+9)))+2*total L M r w)
      (2*(M*L^(2*(e+d+8)))) (((M:ℝ)/r)*(L:ℝ)^(2*e)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read the flag at its actual offset after padding the reversible outputs. -/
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
open RowRecursionPrint (bits)
open SmallCycleControl (registers)
open PermutationCalls (Budget tailKeys)
open Permutation (idle)
open Permutation (bank bank_eq block_at)
open RowRecursionPrice (delta boundary width)
open RowHalvingScale (rect)
open QueryPhysical
open QueryPhysical (Billed)
variable {c : ℕ}
open Permutation (power times)
open VariableBack (bit)
open Tableaux (Word)
open InitLayout (Index)
open BitCircuit (code)
open RowHalvingPrint (packed)
open NandCompiler (left right join_left join_right)

def lane (p : ℕ) (w : Bits n) (D i : ℕ) : Bool :=
  Reach.zeroFill (room D i) w (sense D i p)

theorem read_at (h : p ≤ D) (u : Bits p) (v : Bits n) (b : Bool) (i : ℕ) :
    lane p (join u (join (bit b) v)) D i = b := by sorry

theorem read_collision (hd : 2≤d) (z : Index n) (x : Word z.1.val d) (h : pairBits n d≤D) :
    lane (pairBits n d) (tag hd z x) D 0 = true ↔ ¬Function.Injective x := by sorry

theorem read_bad (hj : 2≤j) (h : j≤d) (x : HalfRoute.Layout M d)
    (hp : pairBits M j≤D) (i : ℕ) :
    lane (pairBits M j) (recordBits (HalfRoute.mark hj h x)) D (i+1) = HalfRoute.bad j x := by sorry

theorem stage_hit {s : ℕ} (u : Bits n) (h : n≤D) (hx : lane p u D s = true)
    (hc : bypass D (s+1) v) :
    let R := room D s
    let W := max R v.1
    let w := Reach.zeroFill R u
    ∃ w' : Bits R, run (write D s p).2 (ket w) = ket w' ∧
      w' (slot D s) = true ∧ (∀ j : Fin R, j.val < index D → w' j = w j) ∧
      run (widen (le_max_right R v.1) v.2) (ket (Reach.zeroFill W w')) =
        ket (Reach.zeroFill W w') := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
