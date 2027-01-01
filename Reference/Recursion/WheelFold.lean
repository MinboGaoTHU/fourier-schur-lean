import Reference.Recursion.WheelPrinter

-- Recursive Compiler Wheel Fold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Subtract the common transformations on two executions. Scratch space of a Fourier supplier is never charged as gates. -/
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
open InteractionLayerNext (chain_length)
def idle : Machine := fun _ => Ledger.empty

theorem delta_middle (E F : Machine) (z : ℕ) :
    (Direct.middle E F z).2.length =
      (Direct.middle idle idle z).2.length + (E z).2.length + (F z).2.length := by sorry

theorem delta_device (T E F : Machine) (z : ℕ) :
    (PermutationCalls.machine PermutationPreparation.machine T E F z).2.length =
      (PermutationCalls.machine PermutationPreparation.machine T idle idle z).2.length +
      (E z).2.length + (F z).2.length := by sorry

theorem actual_goods {X Y : Cell} {l : List ℕ} {b a : ℕ}
    (u : PermutationCalls.Has T X l) (v : PermutationCalls.Budget T Y l b)
    (h : X.2.length ≤ Y.2.length+a) :
    ∃ g ≤ b+a, Billed (Extended (Lock T)) X.2 g l := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count the lengths of the six actual Fourier lists and no other subroutine charges. -/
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
open RowHalvingScale (rect fourier)
open RowRecursionPrice (boundary width)

def lengths (L : ℕ) (p : ℕ × ℕ) := (Binary.callAt (L^2) p.1).2.length
def total (L M r v : ℕ) := ((fourier L M r v).map (lengths L)).sum

theorem six_gates (L M r v : ℕ) :
    total L M r v = 3*(Binary.callAt (L^2) (rect L M r v)).2.length+
      3*(Binary.callAt (L^2) (boundary L M r v)).2.length := by sorry

theorem named_bill (hd : 2≤d) (hw : 1≤v) (h : d*v ≤ M) (hm : (M:ℝ)≤Real.exp N) :
    (bank N d v).2.length ≤ Lane.coefficient*M*(N+2)^5 + 3*(Binary.callAt N (d*v)).2.length := by sorry

theorem clipping (x : Input L M r v) (hm : (M:ℝ)≤Real.exp (L^2:ℕ)) (A i : ℕ) :
    let z := job L M r v A i
    (block 3 z).2.length+(block 2 z).2.length ≤
      2*(Lane.coefficient*M*(L^2+2)^5)+total L M r v := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Extend
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Cancel the identical sequence of transformation calls in the two cost proofs. -/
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
theorem removed (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let z := job L M r v A i
    let u := PermutationCalls.machine PermutationPreparation.machine T idle idle z
    PermutationCalls.Budget T u (PermutationCalls.codes L M r v A)
      (M*(L^2)^8 + PermutationCalls.overhead L M r A e) := by sorry

theorem net (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (hs : PermutationCalls.regular V lib t L M r v A)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let z := job L M r v A i
    ∃ g ≤ material L M r A e + total L M r v,
      Billed (Extended (Lock T)) (device T z).2 g (PermutationCalls.codes L M r v A) := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Advance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Only the six Fourier list lengths are left to a recursive caller. -/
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

theorem extend_price {b c a : ℕ} {H : ℝ} {X : Cell}
    (h : Paid lib X.2 b c H) (q : b≤a) (s : c≤a) :
    Strict.UniformStop.bothWays lib X a a H := by sorry

theorem price {b c a j : ℕ} {H : ℝ} {X : Cell}
    (h : Paid lib X.2 b c H) (q : b≤a) (s : c≤j) :
    Strict.UniformStop.bothWays lib X a j H := by sorry

theorem tariff (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    (hp : 0 < (A:ℝ)) (i : ℕ) :
    let u := device T (job L M r v A i)
    let b := constant * scale M (L^2) e
    Strict.UniformStop.bothWays (joinBank table (L^2)) u
      (b + total L M r v) (scale M (L^2) e) (((M:ℝ)/r)*((L^2:ℕ):ℝ)^e) := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Regroup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A coherent ordered-register realization of the prescribed permutation isometry. -/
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

open RowHalvingScale (rect)
def exact_output (x : Input L M r v) (p : Cell) (a : ℝ) : Prop :=
  ∀ y : InitLaunch.Domain M r v,
    let src := InitWires.src y.val
    let dst := permuted (RowHalvingScale.data x).2.2.1 y
    let err := Real.exp (-a*L)
    Maps p src dst err ∧ Maps (Insertion.undo p) dst src err

def calls_at (L M r v A : ℕ) : Prop :=
  let l := RowHalvingScale.fourier L M r v
  l.length = 6 ∧ L^5 * (l.map Prod.fst).sum ≤ 90*M ∧
  ∀ a ∈ l, 1≤a.1 ∧ a.1≤M ∧ a.2=v ∧
    let f := Binary.callAt (L^2) a.1
    ∃ h : RectRegisters.W a.1 ≤ f.1,
      Restricted.Action (F:=f) v h (tolerance A L/8)

theorem six (x : Input L M r v) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) : calls_at L M r v A := by sorry

theorem exposure (ht : Printed T) (ho : Ordered V T t K e) (hn : K≤L^2)
    (x : Input L M r v) (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hB : 0 ≤ B)
    (hb : 16*(factor A B+1) ≤ (L:ℝ)) (h : access V table t K)
    {a : ℝ} (hp : 0 < a) (hc : a ≤ (A:ℝ)) (hL : 840+5*B+((A:ℝ)+1) ≤ (L:ℝ)) (i : ℕ) :
    exact_output x (device T (job L M r v A i)) a := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! At clock L² the total squared dimension and the ordinary gates grow as M times a fixed polynomial in L. -/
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

open RowHalvingScale (rect)
def start (K A : ℕ) (B : ℝ) := max K
  (max ⌈16*(factor A B+1)⌉₊ ⌈840+5*B+((A:ℝ)+1)⌉₊)

theorem stages {a : ℝ} (hL : start K ⌈a⌉₊ B ≤ L) :
    K ≤ L^2 ∧ 16*(factor ⌈a⌉₊ B+1) ≤ (L:ℝ) ∧
    840+5*B+((⌈a⌉₊:ℕ):ℝ)+1 ≤ (L:ℝ) := by sorry

def run_at (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t e : ℕ)
    (x : Input L M r v) (a : ℝ) : Prop :=
  let A := ⌈a⌉₊
  let J := explicitJ L M r A
  let q := InitSchedule.precision A L
  let lib := joinBank table (L^2)
  (∀ j < J, ¬ InitSchedule.fits M q (InitSchedule.size (base L r) j)) ∧
  InitSchedule.fits M q (InitSchedule.size (base L r) J) ∧
  (calls L M r v J).length = 2*J+4 ∧ 2*J+4≤L^2 ∧
  PermutationCalls.regular V lib t L M r v A ∧ calls_at L M r v A ∧
  ∀ i : ℕ,
    let u := device T (job L M r v A i)
    let b := M*L^(2*(e+8))
    exact_output x u a ∧
    Strict.UniformStop.bothWays lib u (constant*b + total L M r v) b
      (((M:ℝ)/r)*(L:ℝ)^(2*e))

theorem finish (ht : Printed T) (ho : Ordered V T t K e) (h : access V table t K)
    {a : ℝ} (hp : 0<a) (hB : 0≤B) (x : Input L M r v)
    (ha : ((r*v:ℕ):ℝ) ≤ Real.exp (B*L)) (hL : start K ⌈a⌉₊ B ≤ L) :
    run_at V T table t e x a := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end

-- Recursive Compiler Wheel Height
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 5.3 with no device, initializer, halving, or child-encoder assumptions. -/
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

theorem lemma_5_3 :
    0 < constant ∧
    ∃ (V T : Machine) (table : ℕ → ℕ → ℕ → Library) (t K e : ℕ),
      Printed V ∧ Printed T ∧ access V table t K ∧
      MainPhysical.Digital.row_program V T t K e ∧
      Printed (block 3) ∧ Printed (block 2) ∧ Printed (device T) ∧
      ∀ a B : ℝ, 0<a → 0≤B → ∀ {L M r v : ℕ}, ∀ x : Input L M r v,
        ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) → start K ⌈a⌉₊ B ≤ L →
        run_at V T table t e x a := by sorry

end FourierSchur.RecursiveCompiler.Permutation

end
end
