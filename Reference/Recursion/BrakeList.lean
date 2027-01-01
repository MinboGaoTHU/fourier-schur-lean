import Reference.Recursion.BrakeValue
import Reference.RowOperations.RowsRealize
import Reference.Recursion.LatchRest
import Reference.RowOperations.RowRecursionPrintJoin
import Reference.Hecke.PhaseCorrection

-- Recursive Compiler Brake List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The cutoff wire uses zero-based symbols. A letter exceeds the paper alphabet j precisely when its stored number is at least j. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model QueryPhysical
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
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

def above (d j : ℕ) : BinaryMap (bits d) 1 :=
  let w := bits d
  ⟨2+(1+7*w),concatAt 2 firstPair (compareRows (w+2) (fixedWord w (j-1)) id),
    (fun _ => w+2+7*w),by decide,concat_safe (firstPair_safe _)
      (compare_safe (fixedWord_safe _ _ _) ((seq_safe _).weaken (Nat.le_add_right ..))),
    fun _ _ => by dsimp;omega⟩

theorem above_run (hj : 2≤j) (h : j≤d) (x : Fin d) :
    ComputesBits (above d j) (code x) (bit (HalfRoute.high j x)) := by sorry

theorem above_print (hf : Fast f) (hg : Fast g) :
    WordPrinted (fun q => above (f q) (g q)) := by sorry

def atSlot (hn : 2≤n) (hd : 2≤d) (j i : ℕ) :=
  (above d j).comp (BinaryMap.entry (smallPos hd) (bound hn i))

theorem slot_run (hn : 2≤n) (hd : 2≤d) (hj : 2≤j) (h : j≤d) (x : Word n d) (i : Fin n) :
    ComputesBits (atSlot hn hd j i) (line x) (bit (HalfRoute.high j (x i))) := by sorry

def testWord (hn : 2≤n) (hd : 2≤d) (j : ℕ) : BinaryMap (digitLength n d) 1 :=
  (someBit (n*1)).comp (BinaryMap.tab (atSlot hn hd j) (0+(2+(1+7*bits d)))
    (fun _ => le_rfl) (by omega))

theorem testWord_run (hn : 2≤n) (hd : 2≤d) (hj : 2≤j) (h : j≤d) (x : Word n d) :
    ComputesBits (testWord hn hd j) (line x) (bit (HalfRoute.scan (fun i => HalfRoute.high j (x i)))) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake High
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both letter scans operate on the physical pair layout. The two length headers are kept in place. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model QueryPhysical
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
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

theorem testWord_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => testWord (hn q) (hd q) (h q)) := by sorry

def either (p q : BinaryMap n 1) := (route (by decide : 0<1)).comp (p.pair (p.pair q))

theorem either_run {p q : BinaryMap n 1} {a b : Bool} {x : Bits n}
    (hp : ComputesBits p x (bit a)) (hq : ComputesBits q x (bit b)) :
    ComputesBits (either p q) x (bit (a || b)) := by sorry

theorem either_print {p q : ∀ i, BinaryMap (f i) 1} (hp : WordPrinted p) (hq : WordPrinted q) :
    WordPrinted (fun i => either (p i) (q i)) := by sorry

def testSide (hn : 2≤n) (hd : 2≤d) (j : ℕ) :=
  (testWord hn hd j).comp (BinaryMap.snd (Order.head n) (cosetDigit_pos hn hd))

def testPair (hn : 2≤n) (hd : 2≤d) (j : ℕ) : BinaryMap (pairBits n d) 1 :=
  let a := testSide hn hd j
  either (a.comp (BinaryMap.fst (side_pos hn d) (pvSourceSpan n d)))
    (a.comp (BinaryMap.snd (pvSourceSpan n d) (side_pos hn d)))

theorem testSide_run (hn : 2≤n) (hd : 2≤d) (hj : 2≤j) (h : j≤d) (x : HalfRoute.Side n d) :
    ComputesBits (testSide hn hd j) (code (RowHalvingPrint.packedSide x))
      (bit (HalfRoute.scan (fun i => HalfRoute.high j (x.2 i)))) := by sorry

theorem testPair_run (hn : 2≤n) (hd : 2≤d) (hj : 2≤j) (h : j≤d) (x : HalfRoute.Layout n d) :
    ComputesBits (testPair hn hd j) (code (RowHalvingPrint.packed x)) (bit (HalfRoute.bad j x)) := by sorry

theorem testPair_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => testPair (hn q) (hd q) (h q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Low
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rewire both words in either direction when both alphabets contain all of their letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model QueryPhysical
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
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
open RowHalvingPrint (packed read_pair pairTaps pair_safe pairTaps_fast)
open HalfRoute (bad Layout narrow)

def resize (hn : 2≤n) (d j : ℕ) : BinaryMap (pairBits n d) (pairBits n j) :=
  ⟨2,firstPair,pairTaps n d j,pair_pos hn j,firstPair_safe _,pair_safe n d j⟩

theorem resize_print (hf : Fast f) (hg : Fast g) (hh : Fast h) (hn : ∀ q, 2≤f q) :
    WordPrinted (fun q => resize (hn q) (g q) (h q)) := by sorry

theorem narrow_run (hn : 2≤n) (hj : 2≤j) (x : Layout n d) (he : bad j x = false) :
    ComputesBits (resize hn d j) (code (packed x)) (code (packed (HalfRoute.narrow hj x))) := by sorry

theorem widen_run (hn : 2≤n) (h : j≤d) (y : Layout n j) :
    ComputesBits (resize hn j d) (code (packed y)) (code (packed (HalfRoute.widen h y))) := by sorry

def identityWire (hn : 0<n) : BinaryMap n n := BinaryMap.wiring hn id (fun _ h => h)

theorem identityWire_run (hn : 0<n) (x : Bits n) : ComputesBits (identityWire hn) x x := by sorry

theorem identityWire_print (hf : Fast f) (hn : ∀ q, 0<f q) :
    WordPrinted (fun q => identityWire (hn q)) := by sorry

def mux (c : BinaryMap n 1) (p q : BinaryMap n m) :=
  (route p.pos).comp (c.pair (p.pair q))

theorem mux_print {c : ∀ i, BinaryMap (f i) 1} {p q : ∀ i, BinaryMap (f i) (g i)}
    (hc : WordPrinted c) (hp : WordPrinted p) (hq : WordPrinted q) :
    WordPrinted (fun i => mux (c i) (p i) (q i)) := by sorry

theorem mux_yes {c : BinaryMap n 1} {p : BinaryMap n m} {x : Bits n} {y : Bits m}
    (hc : ComputesBits c x (bit true)) (hp : ComputesBits p x y) (q : BinaryMap n m) :
    ComputesBits (mux c p q) x y := by sorry

theorem mux_no {c : BinaryMap n 1} {q : BinaryMap n m} {x : Bits n} {y : Bits m}
    (hc : ComputesBits c x (bit false)) (p : BinaryMap n m) (hq : ComputesBits q x y) :
    ComputesBits (mux c p q) x y := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Half
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An exact implementation of the tagged halving operation. Failure keeps both full-width words and both headers. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model QueryPhysical
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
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
open RowHalvingPrint (packed read_pair pairTaps pair_safe pairTaps_fast)
open HalfRoute (bad Layout narrow)

open RowExtensionPrinter (join_zero)
open Strict.UniformStop (fin_blank data_blank)

abbrev span (n d j : ℕ) := pairBits n j + (1+pairBits n d)

def recordBits (z : HalfRoute.Result n j d) : Bits (span n d j) :=
  join (code (packed z.1)) (join (bit z.2.1) (code (packed z.2.2)))

theorem emptyBits (n : ℕ) (hd : 2≤d) : code (packed (HalfRoute.empty n hd)) = zeros _ := by sorry

def halve (hn : 2≤n) (hd : 2≤d) (j : ℕ) : BinaryMap (pairBits n d) (span n d j) :=
  let c := testPair hn hd j
  let p := mux c (zeroMap (pairBits n d) (pair_pos hn j)) (resize hn d j)
  let q := mux c (identityWire (pair_pos hn d)) (zeroMap (pairBits n d) (pair_pos hn d))
  p.pair (c.pair q)

theorem halve_run (hn : 2≤n) (hj : 2≤j) (h : j≤d) (x : Layout n d) :
    ComputesBits (halve hn (hj.trans h) j) (code (packed x))
      (recordBits (HalfRoute.mark hj h x)) := by sorry

def restore (hn : 2≤n) (d j : ℕ) : BinaryMap (span n d j) (pairBits n d) :=
  let x := BinaryMap.fst (pair_pos hn j) (1+pairBits n d)
  let y := BinaryMap.snd (pairBits n j) (Nat.add_pos_left (by decide : 0<1) (pairBits n d))
  let c := (BinaryMap.fst (by decide : 0<1) (pairBits n d)).comp y
  let q := (BinaryMap.snd 1 (pair_pos hn d)).comp y
  mux c q ((resize hn j d).comp x)

theorem restore_run (hn : 2≤n) (h : j≤d) (z : HalfRoute.Result n j d) :
    ComputesBits (restore hn d j) (recordBits z) (code (packed (HalfRoute.recover h z))) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A physical reversible gate list with the tagged output and binary gate descriptions in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RecursiveCompiler.StopLoop
open Model QueryPhysical
open SmallUniform hiding frameSize
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open InteractionLayerNext (Printed Installed chain)
open RowHalvingPrint (explicitJ initialWidth)
open RowHalvingScale (Input base calls)
open PermutationNetwork (job)
open TransformReduction (Machine)
open MainPhysical (Ordered hardware access joinBank)
open InitCapacity (factor)
open RowRecursionPrice (delta tolerance)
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
open RowHalvingPrint (packed read_pair pairTaps pair_safe pairTaps_fast)
open HalfRoute (bad Layout narrow)

theorem halve_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => halve (hn q) (hd q) (h q)) := by sorry

theorem restore_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ q, 2≤f q) : WordPrinted (fun q => restore (hn q) (g q) (h q)) := by sorry

def cut (hn : 2≤n) (hd : 2≤d) (j : ℕ) : Σ k, Circuit k :=
  ⟨_,codec (halve hn hd j) (restore hn d j)⟩

theorem cut_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) : Printed (fun q => cut (hn q) (hd q) (h q)) := by sorry

theorem cut_in (hn : 2≤n) (hd : 2≤d) (j : ℕ) : pairBits n d ≤ (cut hn hd j).1 := by sorry

theorem cut_out (hn : 2≤n) (hd : 2≤d) (j : ℕ) : span n d j ≤ (cut hn hd j).1 := by sorry

theorem cut_run (hn : 2≤n) (hj : 2≤j) (h : j≤d) (x : Layout n d) :
    run (cut hn (hj.trans h) j).2 (ReachPad (cut_in hn (hj.trans h) j) (ket (code (packed x)))) =
      ReachPad (cut_out hn (hj.trans h) j) (ket (recordBits (HalfRoute.mark hj h x))) ∧
    run (dagger (cut hn (hj.trans h) j).2)
      (ReachPad (cut_out hn (hj.trans h) j) (ket (recordBits (HalfRoute.mark hj h x)))) =
      ReachPad (cut_in hn (hj.trans h) j) (ket (code (packed x))) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end
