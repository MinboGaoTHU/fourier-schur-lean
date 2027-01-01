import Reference.Recursion.WheelTable

-- Recursive Compiler Wheel Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The billed transformations are the same ordered gate lists invoked by the loop. -/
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

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)

theorem paid_call (hT : Ordered V T t K e) (hn : K ≤ N)
    (h : Input L M r v) {a : Call} (ha : a ∈ calls L M r v i)
    (hv : Valid M r N a) (hi : Ready V lib t N M a) :
    Paid lib (T (PermutationNetwork.key N (PermutationNetwork.recover L r v a))).2 (M*N^e) (M*N^e)
      (((M:ℝ)/r)*(N:ℝ)^e) := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Release every labeled occurrence with its own capacity and the common peak bound. -/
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

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)

theorem coverage (hT : Ordered V T t K e) (hn : K ≤ L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A) :
    Covers (Lock T) lib (fun _ => M*(L^2)^e) (fun _ => M*(L^2)^e)
      (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) (PermutationCalls.codes L M r v A) := by sorry

theorem label_count (L M r v A : ℕ) :
    (PermutationCalls.codes L M r v A).length = 2*explicitJ L M r A+4 := by sorry

theorem flatten {F : Cell} {b : ℕ} {H : ℝ}
    (f : Covers (Lock T) lib (fun _ => N) (fun _ => N) H (PermutationCalls.codes L M r v A))
    (h : PermutationCalls.Budget T F (PermutationCalls.codes L M r v A) b) :
    let j := (2*explicitJ L M r A+4)*N
    Paid lib F.2 (b+j) j H := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Ports
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both terminal rectangles contribute three calls at their own capacities, with no expansion in the remaining fee. -/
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

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)
open RowHalvingScale (rect)
open RowRecursionPrice (boundary width)
open Strict.UniformStop (rectangle_amount)

def expense (N n : ℕ) := amount (Binary.callAt N n)

theorem bank_bill (hd : 2≤d) (hw : 1≤v) (h : d*v ≤ M) (hm : (M:ℝ)≤Real.exp N) :
    amount (bank N d v) ≤ 7*(Lane.coefficient*M*(N+2)^5) + 3*expense N (d*v) := by sorry

def external (L M r v : ℕ) :=
  3*expense (L^2) (rect L M r v)+3*expense (L^2) (boundary L M r v)

theorem terminal_bill (x : Input L M r v) (hm : (M:ℝ)≤Real.exp (L^2:ℕ)) (A i : ℕ) :
    let z := job L M r v A i
    amount (block 3 z)+amount (block 2 z) ≤
      14*(Lane.coefficient*M*(L^2+2)^5)+external L M r v := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual composed list dispatches the transformation labels in order and bills all remaining gates. -/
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

open RowExtension (Paid Covers)
open RowHalvingPrint (Token decode callCode)
open RowHalvingScale (Call Valid)
open PermutationNetwork (Ready key recover)
open RowEncoding (Lock label)
def material (L M r A e : ℕ) :=
  M*(L^2)^8 + 14*(Lane.coefficient*M*(L^2+2)^5)+PermutationCalls.overhead L M r A e

def area (L M r A e : ℕ) := (2*explicitJ L M r A+4)*(M*(L^2)^e)

theorem ordered_bill (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device T (job L M r v A i)
    PermutationCalls.Budget T u (PermutationCalls.codes L M r v A)
      (material L M r A e + external L M r v) := by sorry

theorem device_bill (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device T (job L M r v A i)
    let b := area L M r A e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (material L M r A e + external L M r v + b) b (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Terminal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The initial alphabet also bounds every length register at the terminal inverse extension. -/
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

open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance)

theorem audit (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) :
    initialWidth L M r A+1≤L^2 ∧ bits M+1≤L^2 ∧ 2*explicitJ L M r A+4≤L^2 := by sorry

theorem gap_fee (hm : 1≤M) (hr : r≤M) : PermutationCalls.gap M r ≤ 171*allowance M := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial overhead for the entire loop at a common clock. -/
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

def scale (M N e : ℕ) := M*N^(e+8)

theorem power (hn : 1≤N) {a : ℕ} (h : a≤e+8) : M*N^a ≤ scale M N e := by sorry

theorem slot (hi : initialWidth L M r A + 1 ≤ L^2) (hn : 1≤L^2) (e : ℕ) :
    PermutationCalls.slotWidth L M r A e ≤ 12*(M*(L^2)^(e+1)) := by sorry

theorem times (hn : 1≤N) (h : j≤N) {a k : ℕ} (ha : a+1≤e+8) :
    j*(k*(M*N^a)) ≤ k*scale M N e := by sorry

theorem loop_fee (hi : initialWidth L M r A+1≤L^2)
    (hj : 2*explicitJ L M r A+4≤L^2) (e : ℕ) :
    PermutationCalls.charge L M r A ≤ 48*scale M (L^2) e ∧
    PermutationCalls.width L M r A e ≤ 12*scale M (L^2) e ∧
    area L M r A e ≤ scale M (L^2) e := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Fee
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Normalize the occurrence and wire expenses to a single polynomial. -/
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

open RowRecursionPrint.Stage (allowance)

def constant := 45000400+14*(Lane.coefficient*3^5)

theorem rectangle_scale (hn : 1≤N) (M e : ℕ) :
    Lane.coefficient*M*(N+2)^5 ≤ (Lane.coefficient*3^5)*scale M N e := by sorry

theorem budget (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (e : ℕ) :
    material L M r A e + area L M r A e ≤ constant * scale M (L^2) e ∧
    area L M r A e ≤ scale M (L^2) e := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end
