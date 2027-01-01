import Reference.Recursion.RelayIn

-- Recursive Compiler Relay Global
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the entire circuit and its adjoint, including the two rectangle encoders. The initialization writes the first history bit before any halving. -/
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

def endGate (T : Machine) := inverseEnd T (block 3) (block 2)

theorem end_print (ht : Printed T) : Printed (endGate T) := by sorry

def first (T Z : Machine) (q : ℕ) :=
  chain (sampler q)
    (write (rack T Z q) 0 (pairBits (PermutationPreparation.capacity q) (dimension q)))

def assemble (T Z : Machine) (q : ℕ) :=
  let D := rack T Z q
  chain (first T Z q) (chain (rounds T Z q) (wrap D (Z q)))

def circuit (T : Machine) := assemble T (endGate T)

theorem first_print (ht : Printed T) (hz : Printed Z) : Printed (first T Z) := by sorry

theorem circuit_print (ht : Printed T) : Printed (circuit T) := by sorry

theorem first_at (T Z : Machine) (L M r w A i : ℕ) :
    let q := job L M r w A i
    first T Z q = chain (sampler q) (write (rack T Z q) 0 (pairBits M (alphabet L M r A))) := by sorry

theorem first_action (h : Input L M r w) (A i : ℕ) (T Z : Machine) :
    PermutationCalls.Prepared (first T Z (job L M r w A i)) h A (tolerance A L) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Widen
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Per-occurrence costs for the two guarded calls and the reversible cutoff checks on the complete register bank. -/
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

def fee (L M r A : ℕ) := 4000*M*(initialWidth L M r A+1)

theorem call_paid (h : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (codes L M r w A))
    (hi : i < 2*explicitJ L M r A) :
    Paid lib (runAt T (job L M r w A i)).2 J J H := by sorry

theorem row_paid (h : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (codes L M r w A))
    (hx : Input L M r w) (Z : Machine) (u : ℕ) (hi : i < explicitJ L M r A) :
    let q := job L M r w A u
    Paid lib (row T Z (Nat.pair q i)).2 (cycleFee (rack T Z q) J (fee L M r A)) (4*J) H := by sorry

theorem rounds_paid (h : Covers (Lock T) lib (fun _ => J) (fun _ => J) H (codes L M r w A))
    (hx : Input L M r w) (Z : Machine) (u : ℕ) :
    let q := job L M r w A u
    let n := explicitJ L M r A
    Paid lib (rounds T Z q).2 (n*cycleFee (rack T Z q) J (fee L M r A)) (n*(4*J)) H := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Last
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complete forward and inverse error for the circuit containing the literal flag-controlled loop. The last inverse extension is guarded as well. -/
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

theorem accumulated (h : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L))
    (hX : 0≤X) (hb : 16*(factor A X+1) ≤ (L:ℝ)) :
    tolerance A L + (loss L M r A + 2*(6*tolerance A L+(tolerance A L+tolerance A L)))
      ≤ Real.exp (-(A:ℝ)*L) := by sorry

theorem circuit_action (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0≤X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r w A)
    (hp : 0 < (A:ℝ)) (hL : 840+5*X+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ) (y : Domain M r w) :
    Maps (circuit T (job L M r w A i)) (InitWires.src y.val)
      (permuted (RowHalvingScale.data h).2.2.1 y) (Real.exp (-(A:ℝ)*L)) := by sorry

theorem exact_output {a : ℝ} (ht : Printed T) (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (h : Input L M r w) (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0≤X)
    (hb : 16*(factor ⌈a⌉₊ X+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r w ⌈a⌉₊)
    (hp : 0<a) (hL : 840+5*X+((⌈a⌉₊:ℕ):ℝ)+1 ≤ (L:ℝ)) (i : ℕ) :
    Permutation.exact_output h (circuit T (job L M r w ⌈a⌉₊ i)) a := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay High
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every later controlled operation and flag update fixes a branch whose first failure has already been stored. -/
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

theorem cycle_bypass {a b : Cell} (ha : a.1≤D) (hc : (check M j).1≤D)
    (hb : b.1≤D) (h : k ≤ i+1) :
    bypass D k (cycle D M j i a b) := by sorry

theorem turn_bypass (T Z : Machine) (u : ℕ) (hi : i < explicitJ L M r A)
    (hk : k ≤ i+1) :
    let D := rack T Z (job L M r w A u)
    bypass D k (turn D T L M r w A i) := by sorry

theorem row_bypass (T Z : Machine) (hi : i < explicitJ L M r A)
    (hk : k ≤ i+1) (u : ℕ) :
    let q := job L M r w A u
    let D := rack T Z q
    let N := PermutationCalls.Line.room ticks (row T Z) q
    ∀ b : Bits N, stopped D k b →
      run (PermutationCalls.Line.row ticks (row T Z) q i) (ket b) = ket b := by sorry

def tailLoop (T Z : Machine) (q s : ℕ) : Cell :=
  ⟨PermutationCalls.Line.room ticks (row T Z) q,
    ((List.range (ticks q)).drop s).flatMap (PermutationCalls.Line.row ticks (row T Z) q)⟩

theorem discard (F : ℕ → Circuit N) (b : Bits N) (s J : ℕ)
    (h : ∀ i, s ≤ i → i < J → run (F i) (ket b) = ket b) :
    run (((List.range J).drop s).flatMap F) (ket b) = ket b := by sorry

theorem tail_bypass (T Z : Machine) (L M r w A u s : ℕ) :
    let q := job L M r w A u
    let D := rack T Z q
    bypass D (s+1) (tailLoop T Z q s) := by sorry

theorem suffix_bypass (T Z : Machine) (L M r w A u s : ℕ) :
    let q := job L M r w A u
    let D := rack T Z q
    bypass D (s+1) (chain (tailLoop T Z q s) (wrap D (Z q))) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Low
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A hit leaves the running bit set, the history trace intact and no unassigned history wire charged. This applies also to the very first collision flag. -/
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

theorem prefix_hit (w : Bits (room D i)) (hz : w (slot D i) = false)
    (hy : w (stop D i) = false) (hx : w (sense D i p) = true) :
    ∃ w' : Bits (room D i), run (write D i p).2 (ket w) = ket w' ∧
      stopped D (i+1) w' ∧ w' (slot D i) = true ∧
      ∀ j : Fin (room D i), j.val < index D → w' j = w j := by sorry

theorem stopped_pad (w : Bits n) (hw : stopped D i w) (ha : n≤N) (hb : index D < n) :
    stopped D i (Reach.zeroFill N w) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
