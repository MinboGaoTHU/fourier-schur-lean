import Reference.RowOperations.AppendLowerRows
import Reference.Permutations.PreparationError
import Reference.Recursion.PermutationCallsBill

-- Recursive Compiler Wheel Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Select one library for each address of the fixed printed device. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

theorem table_of (h : hardware V t K) : ∃ u, access V u t K := by sorry

theorem ready (h : access V table t K) (hn : K ≤ N) (hr : 1 ≤ r)
    {a : RowHalvingScale.Call} (hc : RowHalvingScale.Valid M r N a) :
    PermutationNetwork.Ready V (joinBank table N) t N M a := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Ready
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All halving and terminal tickets use one installed library at the same precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

theorem equipped (h : access V table t K) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    PermutationCalls.regular V (joinBank table (L^2)) t L M r v A := by sorry

theorem clock (hB : 0 ≤ B) (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    ((A:ℝ)+1)*L ≤ ((L^2:ℕ):ℝ) := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identify both capacities at the terminal cut, including the clamp of the supplied child. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

open RowRecursionPrice (width boundary)
open RowHalvingScale (rect)
def bank (N d w : ℕ) : Cell :=
  rectangle (le_max_left 2 (d*w)) (le_max_left 2 d) w N

theorem bank_eq (hd : 2≤d) (hw : 1≤v) (N : ℕ) :
    bank N d v = rectangle (hd.trans (Nat.le_mul_of_pos_right d hw)) hd v N := by sorry

theorem bank_run (hd : 2≤d) (hw : 1≤v) (h : ((A:ℝ)+1)*L ≤ N) :
    Direct.Enc (bank N d v) (d*v) d v (by omega) (tolerance A L) := by sorry

theorem full_cap (x : Input L M r v) :
    PermutationCalls.highRows L r = 3*delta L r ∧
    RowRecursionChild.cap M (3*delta L r) (width M r v) = rect L M r v := by sorry

theorem both_children (x : Input L M r v) (h : ((A:ℝ)+1)*L ≤ N) :
    let w := width M r v
    PermutationCalls.Children (bank N (3*delta L r) w) (bank N (2*delta L r) w)
      x (tolerance A L) (tolerance A L) := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Middle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two terminal machines read the same binary request as the halving loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

def block (b z : ℕ) :=
  let L := Nat.clog 2 z.unpair.1.unpair.1
  let M := z.unpair.2.unpair.1
  let r := z.unpair.2.unpair.2.unpair.1
  let v := z.unpair.2.unpair.2.unpair.2.unpair.1
  bank (L^2) (b*delta L r) (RowRecursionPrice.width M r v)

theorem block_at (b L M r v A i : ℕ) :
    block b (job L M r v A i) = bank (L^2) (b*delta L r) (RowRecursionPrice.width M r v) := by sorry

theorem block_print (b : ℕ) : Printed (block b) := by sorry

theorem children (x : Input L M r v) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (i : ℕ) :
    let z := job L M r v A i
    PermutationCalls.Children (block 3 z) (block 2 z) x (tolerance A L) (tolerance A L) := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Addresses
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single binary enumeration of initialization, the halving loop, and the two terminal rectangles. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.Permutation
open Model QueryPhysical SmallUniform
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
open Direct.Explicit
open Direct.Explicit.Lane (rectangle)
variable {L M r v t K e A i N n d j : ℕ} {V T U E F : Machine} {lib : Library} {B : ℝ}
variable {table : ℕ → ℕ → ℕ → Library}

def device (T : Machine) := PermutationCalls.machine PermutationPreparation.machine T (block 3) (block 2)

theorem device_print (ht : Printed T) : Printed (device T) := by sorry

theorem device_maps (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    (hp : 0 < (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ) :
    let u := device T (job L M r v A i)
    ∀ y : InitLaunch.Domain M r v,
      let a := InitWires.src y.val
      let b := permuted (RowHalvingScale.data x).2.2.1 y
      let err := Real.exp (-(A:ℝ)*L)
      Maps u a b err ∧ Maps (Insertion.undo u) b a err := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end
