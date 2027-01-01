import Reference.Recursion.BrakeRank
import Reference.Permutations.PreparationError

-- Recursive Compiler Brake Compute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A well-formed Boolean circuit has a determinate output even on the branch where no decoding promise holds. -/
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

theorem agree (F : BinaryMap n m) (x : Bits n) {u v : ℕ → Bool}
    (hu : AtBits u 0 x) (hv : AtBits v 0 x) (pu : Runs n F.count F.rows u)
    (pv : Runs n F.count F.rows v) (k : ℕ) (h : k<n+F.count) : u k = v k := by sorry

theorem output (F : BinaryMap n m) (x : Bits n) : ∃ y, ComputesBits F x y := by sorry

def route (hw : 0<w) : BinaryMap (1+(w+w)) w :=
  ⟨4*w,moveRows (1+(w+w)) 0 (fun i => 1+i) (fun i => 1+w+i),moved (1+(w+w)),hw,
    move_safe ((seq_at 1 w).weaken (by omega)) ((seq_at (1+w) w).weaken (by omega)) (by omega),
    moved_before _ _⟩

theorem route_run (hw : 0<w) (c : Bool) (x y : Bits w) :
    ComputesBits (route hw) (join (bit c) (join x y)) (if c then x else y) := by sorry

theorem route_print (hf : Fast f) (hw : ∀ q, 0<f q) :
    WordPrinted (fun q => route (hw q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Flip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sampled word is kept on both branches. Only a collision leaves a copy of the input permutation. -/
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

def zeroMap (n : ℕ) (hw : 0<w) : BinaryMap n w :=
  ⟨2,firstPair,fun _ => n,hw,firstPair_safe _,fun _ _ => Nat.lt_add_of_pos_right (by decide)⟩

theorem zeroMap_run (x : Bits n) (hw : 0<w) : ComputesBits (zeroMap n hw) x (zeros w) := by sorry

theorem zeroMap_print (hf : Fast f) (hg : Fast g) (hw : ∀ q, 0<g q) :
    WordPrinted (fun q => zeroMap (f q) (hw q)) := by sorry

abbrev marked (n d : ℕ) := pairBits n d + (1+frameSize n)
abbrev pair_pos (hn : 2≤n) (d : ℕ) : 0<pairBits n d := Nat.add_pos_left (side_pos hn d) _
abbrev extra_pos (n : ℕ) : 0<1+frameSize n := Nat.add_pos_left (Nat.succ_pos _) _

def tag (hd : 2≤d) (z : Index n) (x : Word z.1.val d) : Bits (marked n d) :=
  join (joint hd z x) (join (bit (collision x)) (if collision x then PermutationPreparation.label z else zeros _))

def encode (hn : 2≤n) (hd : 2≤d) : BinaryMap (PermutationPreparation.short n d) (marked n d) :=
  let P := Order.send hn hd
  let C := (initialTest hn hd).comp P
  let G := BinaryMap.fst (PermutationPreparation.frame_pos hn) (PermutationPreparation.dataSize n d)
  let Z := zeroMap (PermutationPreparation.short n d) (PermutationPreparation.frame_pos hn)
  P.pair (C.pair ((route (PermutationPreparation.frame_pos hn)).comp (C.pair (G.pair Z))))

theorem encode_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (encode hn hd) (PermutationPreparation.entry hd z x) (tag hd z x) := by sorry

theorem send_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => Order.send (hn q) (hd q)) := by sorry

theorem encode_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => encode (hn q) (hd q)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The decoder restores the old label using either the retained permutation or the unique matching of the two injective words. -/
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

def decode (hn : 2≤n) (hd : 2≤d) : BinaryMap (marked n d) (PermutationPreparation.short n d) :=
  let P := BinaryMap.fst (pair_pos hn d) (1+frameSize n)
  let R := BinaryMap.snd (pairBits n d) (extra_pos n)
  let F := (BinaryMap.fst (by decide : 0<1) (frameSize n)).comp R
  let G := (BinaryMap.snd 1 (PermutationPreparation.frame_pos hn)).comp R
  let A := (BinaryMap.fst (PermutationPreparation.frame_pos hn) (PermutationPreparation.dataSize n d)).comp ((Order.undo hn hd).comp P)
  let X := (BinaryMap.snd (Order.head n) (PermutationPreparation.data_pos hn hd)).comp
    ((BinaryMap.snd (pvSourceSpan n d) (side_pos hn d)).comp P)
  ((route (PermutationPreparation.frame_pos hn)).comp (F.pair (G.pair A))).pair X

theorem decode_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    ComputesBits (decode hn hd) (tag hd z x) (PermutationPreparation.entry hd z x) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Prove
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single reversible pairing circuit, with binary forward and adjoint printers for every size. -/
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

theorem decode_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => decode (hn q) (hd q)) := by sorry

def launch (hn : 2≤n) (hd : 2≤d) : Σ k, Circuit k := ⟨_,codec (encode hn hd) (decode hn hd)⟩

theorem launch_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Printed (fun q => launch (hn q) (hd q)) := by sorry

theorem launch_in (hn : 2≤n) (hd : 2≤d) : PermutationPreparation.short n d ≤ (launch hn hd).1 := by sorry

theorem launch_out (hn : 2≤n) (hd : 2≤d) : marked n d ≤ (launch hn hd).1 := by sorry

theorem launch_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    run (launch hn hd).2 (ReachPad (launch_in hn hd) (ket (PermutationPreparation.entry hd z x))) =
      ReachPad (launch_out hn hd) (ket (tag hd z x)) ∧
    run (dagger (launch hn hd).2) (ReachPad (launch_out hn hd) (ket (tag hd z x))) =
      ReachPad (launch_in hn hd) (ket (PermutationPreparation.entry hd z x)) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Check
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! On the successful subspace the flag and retained permutation are clean. On the other subspace the original label is preserved. -/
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

theorem launch_pair (hn : 2≤n) (hd : 2≤d) : pairBits n d ≤ (launch hn hd).1 := by sorry

theorem cleared (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d)
    (hi : Function.Injective x) :
    run (launch hn hd).2 (ReachPad (launch_in hn hd) (ket (PermutationPreparation.entry hd z x))) =
      ReachPad (launch_pair hn hd)
        (ket (RowHalvingPrint.enc n hd ⟨z.1,InitSlots.move z.2 x,x⟩)) := by sorry

theorem retained (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d)
    (hi : ¬ Function.Injective x) :
    run (launch hn hd).2 (ReachPad (launch_in hn hd) (ket (PermutationPreparation.entry hd z x))) =
      ReachPad (launch_out hn hd) (ket (join (joint hd z x) (join (bit true) (PermutationPreparation.label z)))) := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge all stable sorts, fallbacks, tests and copies of the retained permutation, including the duplicate test in the forward map. -/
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

theorem detect_fee (hn : 2≤n) (hd : 2≤d) :
    (initialTest hn hd).count =
      (0+((0+Order.cuts n (d+n)))+0) +
      ((Order.keyFee n (d+n)+(1+7*bits (d+n)+1)*(n-1))+(2+(1+7*((n-1)*1)))) := by sorry

theorem detect_budget (hn : 2≤n) (hd : 2≤d) (hb : d+n≤2^b) :
    (initialTest hn hd).count ≤ 110*volume n b := by sorry

theorem maps_fee (hn : 2≤n) (hd : 2≤d) :
    (encode hn hd).count + (decode hn hd).count =
      3*(Order.send hn hd).count + (Order.undo hn hd).count + 2*(initialTest hn hd).count +
       8*frameSize n+2 := by sorry

theorem launch_budget (hn : 2≤n) (hd : 2≤d) (hb : d+n≤2^b) :
    (launch hn hd).2.length + 6*(launch hn hd).1 ≤ 40000*volume n b := by sorry

end FourierSchur.RecursiveCompiler.StopLoop

end
end
