import Reference.Recursion.WheelFold
import Reference.Uniformity.PositiveVariableMiddleDecode
import Reference.Permutations.StableOrder
import Reference.Synthesis.UniformSynthesis
import Reference.Permutations.PreparationError

-- Recursive Compiler Brake Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Stable sorting of the padded word for the first failure flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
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
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}

def sorted (hn : 2≤n) (hd : 2≤d) : BinaryMap (digitLength n d) (digitLength n d) where
  count := stableCost n (bits d) 0
  rows := stableRows (digitLength n d) n (bits d) 0 (cosetLetters d) (cosetLetters d)
  out := interleave (bits d) (cosetSorted (digitLength n d) n d)
  pos := cosetDigit_pos hn hd
  safe := stable_safe (letterRank_init (cosetLetters_safe le_rfl))
  ready := interleave_safe (cosetSorted_safe le_rfl)

theorem sorted_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    ComputesBits (sorted hn hd) (line x) (line (Coset.sort x).val) := by sorry

theorem sorted_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => sorted (hn q) (hd q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Index
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A linear-size disjunction. The two constant wires are generated internally. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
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
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}

def someBit (w : ℕ) : BinaryMap w 1 :=
  ⟨2+(1+7*w),concatAt 2 firstPair (compareRows (w+2) (fixedWord w 0) id),
    (fun _ => w+2+7*w),by decide,concat_safe (firstPair_safe _)
      (compare_safe (fixedWord_safe _ _ _) ((seq_safe _).weaken (Nat.le_add_right ..))),
    fun _ _ => by dsimp;omega⟩

theorem someBit_print (hf : Fast f) :
    WordPrinted (fun q => someBit (f q)) := by sorry

theorem someBit_run (b : Fin n → Bool) :
    ComputesBits (someBit (n*1)) (pack (fun i => VariableBack.bit (b i)))
      (VariableBack.bit (decide (∃ i, b i = true))) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compare two chosen positions in the sorted word. A single NAND complements the strict comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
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
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}
open VariableBack (bit)

def complement : BinaryMap 1 1 :=
  ⟨1,fun _ => nand 0 0,fun _ => 1,by decide,
    fun i _ _ => ⟨by change 0<1+i;omega,by change 0<1+i;omega⟩,fun _ _ => Nat.lt_succ_self 1⟩

theorem complement_run (b : Bool) : ComputesBits complement (bit b) (bit (!b)) := by sorry

theorem complement_print : WordPrinted (fun _ : ℕ => complement) := by sorry

def increasing (d : ℕ) (a b : Fin n) : BinaryMap (digitLength n d) 1 :=
  let w := bits d
  let z := digitLength n d
  ⟨1+7*w,compareRows z (cosetLetters d a.val) (cosetLetters d b.val),fun _ => z+7*w,
    by decide,compare_safe (bareWords_ready n d a a.isLt) (bareWords_ready n d b b.isLt),
    fun _ _ => by dsimp [z,w];omega⟩

theorem increasing_run (x : Word n d) (a b : Fin n) :
    ComputesBits (increasing d a b) (line x) (bit (decide ((x a).val < (x b).val))) := by sorry

theorem increasing_print {a b : ∀ q, Fin (f q)} (hf : Fast f) (hg : Fast g)
    (ha : Fast (fun q => (a q).val)) (hb : Fast (fun q => (b q).val)) :
    WordPrinted (fun q => increasing (g q) (a q) (b q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Adj
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All adjacent comparisons are made in parallel with a fixed number of rows per comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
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
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}
open VariableBack (bit)

def off (hn : 2≤n) (d j : ℕ) :=
  complement.comp (increasing d (bound hn j) (bound hn (j+1)))

def fails (hn : 2≤n) (x : Word n d) (j : Fin (n-1)) :=
  !(decide ((x (bound hn j)).val < (x (bound hn (j.val+1))).val))

def neighbors (hn : 2≤n) (d : ℕ) : BinaryMap (digitLength n d) ((n-1)*1) :=
  BinaryMap.tab (off hn d) (1+7*bits d+1) (fun _ => le_rfl) (by omega)

theorem neighbors_run (hn : 2≤n) (x : Word n d) :
    ComputesBits (neighbors hn d) (line x) (pack (fun i => bit (fails hn x i))) := by sorry

theorem neighbors_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    WordPrinted (fun q => neighbors (hn q) (g q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Detect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The check of all adjacent pairs is equivalent to injectivity, including nonsurjective words. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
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
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}
open VariableBack (bit)

theorem adj_sufficient (hn : 2≤n) (x : Word n d)
    (h : ¬ ∃ i, fails hn x i = true) : StrictMono x := by sorry

theorem repeats (hn : 2≤n) (x : Word n d) :
    (∃ i, fails hn (Coset.sort x).val i = true) ↔ ¬ Function.Injective x := by sorry

def detect (hn : 2≤n) (hd : 2≤d) : BinaryMap (digitLength n d) 1 :=
  (someBit ((n-1)*1)).comp ((neighbors hn d).comp (sorted hn hd))

theorem detect_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    ComputesBits (detect hn hd) (line x) (bit (decide (¬ Function.Injective x))) := by sorry

theorem detect_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => detect (hn q) (hd q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Line 4. Read the length and the second physical word. Distinct fresh letters replace only the unused slots. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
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
open PermutationPreparation
open SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open BitCircuit (code)
open Tableaux (Word)
open SmallValid (bits)
open NandCompiler (join)
open SchurCode (pack)
open VariableBack (bound bound_eq bound_fast smallPos)
open PermutationPreparation.Order (line)
variable {w : ℕ} {f g h : ℕ → ℕ}
open VariableBack (bit)
open InitLayout (Index)
open RowHalvingPrint (pairBits pairBits_fast)
open PermutationPreparation.Order (joint padded cap side_pos send undo)
open NandCompiler (ket zeros)
open Model.Generation
variable {m b : ℕ}

def collision (x : Word n d) : Bool := decide (¬ Function.Injective x)

def initialTest (hn : 2≤n) (hd : 2≤d) : BinaryMap (pairBits n d) 1 :=
  let R := BinaryMap.snd (pvSourceSpan n d) (side_pos hn d)
  let X := BinaryMap.snd (Order.head n) (pvSpectator_pos hn d)
  (detect hn (pvFits hd n)).comp (X.comp ((pvInsert hn hd).comp R))

theorem initialTest_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (initialTest hn hd) (joint hd z x) (bit (collision x)) := by sorry

theorem initialTest_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => initialTest (hn q) (hd q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end
