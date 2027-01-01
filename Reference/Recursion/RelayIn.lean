import Reference.Recursion.RelayArm
import Reference.Recursion.TapePrice

-- Recursive Compiler Relay In
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One high call, a test, a permanent record and one inverse low call. Each conditional circuit reads the common stop wire. -/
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

theorem wrap_inverse (D : ℕ) (hd : 2≤d) (hr : r≤d) (ht : 0<θ)
    (hv : MainPhysical.PhysicalAction v M d w θ ε) (y : Domain M r w) :
    Maps (wrap D (directed v true)) (state hd hr θ y) (state hd hr 1 y) (2*ε) := by sorry

theorem wrap_test (D : ℕ) (hm : 2≤M) (hj : 2≤j)
    {ψ : Space n} {φ : Space m} (hv : Maps (check M j) ψ φ ε) :
    Maps (wrap D (check M j)) ψ φ ε := by sorry

def cycle (D M j i : ℕ) (a b : Cell) :=
  chain (wrap D a) (chain (wrap D (check M j))
    (chain (write D (i+1) (pairBits M j)) (wrap D b)))

theorem cycle_maps {a b : Cell} (D i : ℕ) (hm : 2≤M) (hj : 2≤j)
    (hr : r≤j) (ht : 0<θ) (y : Domain M r w)
    (ha : MainPhysical.PhysicalAction a M (2*j) w θ δ)
    (hb : MainPhysical.PhysicalAction b M j w θ δ)
    (hc : Maps (check M j) (state (by omega : 2≤2*j) (by omega : r≤2*j) θ y)
      (state hj hr θ y) ε)
    (hd : pairBits M j ≤ D) (he : δ≤ε) :
    Maps (cycle D M j i (directed a false) (directed b true))
      (state (by omega : 2≤2*j) (by omega : r≤2*j) 1 y) (state hj hr 1 y) (5*ε) := by sorry

def turn (D : ℕ) (T : Machine) (L M r w A i : ℕ) :=
  cycle D M (axis L M r A i) i (runAt T (job L M r w A (2*i)))
    (runAt T (job L M r w A (2*i+1)))

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Out
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two physical calls use the same parameter. On the common success image the only new error is the cost of the two vacuum work registers. -/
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

def raw (T : Machine) (L M r w A i : ℕ) :=
  chain (runAt T (job L M r w A (2*i)))
    (chain (check M (axis L M r A i)) (runAt T (job L M r w A (2*i+1))))

theorem pair_fits (hm : 2≤M) (hj : 2≤j) : pairBits M j ≤ (check M j).1 := by sorry

theorem turn_action (hT : Ordered V T t K e) (hn : K ≤ L^2) (h : Input L M r w)
    (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r w A)
    (hi : i < explicitJ L M r A) (hf : (raw T L M r w A i).1 ≤ D) :
    let j := axis L M r A i
    ∃ hj : 2 ≤ j, ∃ hr : r ≤ j, ∀ y : Domain M r w,
      Maps (turn D T L M r w A i) (state (by omega : 2 ≤ 2*j) (by omega) 1 y)
        (state hj hr 1 y) (5*tolerance A L) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The widths are computed from binary printers before the shared stop wire is placed. All rounds, including the last one, address the same stop wire. -/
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

def localWord (T : Machine) (z : ℕ) :=
  let q := z.unpair.1
  raw T (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.1
    (Nat.clog 2 q.unpair.1.unpair.2) z.unpair.2

def rack (T Z : Machine) (q : ℕ) :=
  max (sampler q).1 (max (PermutationCalls.Line.room ticks (localWord T) q) (Z q).1)

def row (T Z : Machine) (z : ℕ) :=
  let q := z.unpair.1
  turn (rack T Z q) T (Nat.clog 2 q.unpair.1.unpair.1) q.unpair.2.unpair.1
    q.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2.unpair.1
    (Nat.clog 2 q.unpair.1.unpair.2) z.unpair.2

def rounds (T Z : Machine) := build ticks (row T Z)

theorem local_job (T : Machine) (L M r w A j i : ℕ) :
    localWord T (Nat.pair (job L M r w A j) i) = raw T L M r w A i := by sorry

theorem row_job (T Z : Machine) (L M r w A j i : ℕ) :
    row T Z (Nat.pair (job L M r w A j) i) =
      turn (rack T Z (job L M r w A j)) T L M r w A i := by sorry

theorem local_print (ht : Printed T) : Printed (localWord T) := by sorry

theorem rack_fast (ht : Printed T) (hz : Printed Z) : Fast (rack T Z) := by sorry

theorem rack_fit (T Z : Machine) (j : ℕ) (hi : i < explicitJ L M r A) :
    (raw T L M r w A i).1 ≤ rack T Z (job L M r w A j) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two directions of the entire loop are printed at the same binary input. Every round has at least the eight gates of its flag update. -/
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

theorem row_print (ht : Printed T) (hz : Printed Z) : Printed (row T Z) := by sorry

theorem cycle_length (D M j i : ℕ) (a b : Cell) :
    8 ≤ (cycle D M j i a b).2.length := by sorry

theorem rounds_print (ht : Printed T) (hz : Printed Z) : Printed (rounds T Z) := by sorry

def loss (L M r A : ℕ) : ℝ := (explicitJ L M r A:ℝ)*(5*tolerance A L)

theorem rounds_action (hT : Ordered V T t K e) (hn : K ≤ L^2) (h : Input L M r w)
    (ha : ((r*w:ℕ):ℝ) ≤ Real.exp (X*L)) (hX : 0 ≤ X)
    (hb : 16*(factor A X+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r w A)
    (Z : Machine) (j : ℕ) :
    let J := explicitJ L M r A
    let hr : r ≤ base L r := Nat.le_add_right _ _
    let hd : 2 ≤ base L r := (RowHalvingScale.data h).2.2.1.trans hr
    ∀ y : Domain M r w, Maps (rounds T Z (job L M r w A j))
      (state (hd.trans (RowHalving.base_le _ J)) (hr.trans (RowHalving.base_le _ J)) 1 y)
      (state hd hr 1 y) (loss L M r A) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end

-- Recursive Compiler Relay Paid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge every occurrence in the common register layout, including all copies in the reversed loop. -/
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

open Ledger (serial)
open PermutationCalls.Line (select at_index fits)

theorem line_paid {k : ℕ → ℕ} (h : ∀ i < k q,
    Paid lib (C (Nat.pair q i)).2 J K H) :
    Paid lib (build k C q).2 (k q * J) (k q * K) H := by sorry

def cycleFee (D J s : ℕ) := 4*J+2*s+42*(D+1)+14

theorem cycle_paid {a b : Cell} (ha : a.1≤D) (hb : b.1≤D) (hc : (check M j).1≤D)
    (pa : Paid lib a.2 J K H) (pb : Paid lib b.2 J K H)
    (hs : (check M j).2.length ≤ n) (i : ℕ) :
    Paid lib (cycle D M j i a b).2 (cycleFee D J n) (4*K) H := by sorry

end FourierSchur.RecursiveCompiler.StopLoop.Trigger

end
end
