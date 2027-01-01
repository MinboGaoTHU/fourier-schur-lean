import FourierSchur.Recursion.BrakeRank
import FourierSchur.Permutations.PreparationError

-- Recursive Compiler Brake Compute
section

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
    (pv : Runs n F.count F.rows v) (k : ℕ) (h : k<n+F.count) : u k = v k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hb : k<n
    · exact (reads_seq hu ⟨k,hb⟩).trans (reads_seq hv ⟨k,hb⟩).symm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hb)
    have hi : i < F.count := by omega
    rw [pu i hi,pv i hi,valueAt,valueAt]
    split
    · rfl
    · rename_i he
      obtain ⟨ha,hb⟩ := F.safe i hi (Bool.eq_false_iff.mpr he)
      rw [ih _ ha (ha.trans h),ih _ hb (hb.trans h)]

theorem output (F : BinaryMap n m) (x : Bits n) : ∃ y, ComputesBits F x y := by
  by_cases h : ∃ v, AtBits v 0 x ∧ Runs n F.count F.rows v
  · obtain ⟨v,hv,pv⟩ := h
    exact ⟨fun i => v (F.out i),fun _ hu pu i => agree F x hu hv pu pv _ (F.ready _ i.isLt)⟩
  · exact ⟨fun _ => false,fun v hv pv => (h ⟨v,hv,pv⟩).elim⟩

def route (hw : 0<w) : BinaryMap (1+(w+w)) w :=
  ⟨4*w,moveRows (1+(w+w)) 0 (fun i => 1+i) (fun i => 1+w+i),moved (1+(w+w)),hw,
    move_safe ((seq_at 1 w).weaken (by omega)) ((seq_at (1+w) w).weaken (by omega)) (by omega),
    moved_before _ _⟩

theorem route_run (hw : 0<w) (c : Bool) (x y : Bits w) :
    ComputesBits (route hw) (join (bit c) (join x y)) (if c then x else y) := by
  intro v hx hr
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  have he : v 0=c := ha 0
  obtain ⟨hu,hv⟩ := at_join.mp hb
  have hh := move_reads (c:=0) (reads_at hu) (reads_at hv) hr
  rw [he] at hh
  exact hh

theorem route_print (hf : Fast f) (hw : ∀ q, 0<f q) :
    WordPrinted (fun q => route (hw q)) := by
  have hh := hf.comp TMPair.unpair.fst
  have hr := nplus (fast_const 1) (nplus hh hh)
  refine ⟨nplus (fast_const 1) (nplus hf hf),hf,nprod (fast_const 4) hf,?_,moved_fast hr⟩
  intro i hi
  exact move_fast (a:=fun _ j => 1+j) (b:=fun q : ℕ => fun j => 1+f q.unpair.1+j) hr (fast_const 0)
    (fun {_} hj => nplus (fast_const 1) hj)
    (fun {_} hj => nplus (nplus (fast_const 1) hh) hj) hi

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Flip
section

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

theorem zeroMap_run (x : Bits n) (hw : 0<w) : ComputesBits (zeroMap n hw) x (zeros w) :=
  fun _ _ hr _ => (firstPair_run hr).1

theorem zeroMap_print (hf : Fast f) (hg : Fast g) (hw : ∀ q, 0<g q) :
    WordPrinted (fun q => zeroMap (f q) (hw q)) :=
  ⟨hf,hg,fast_const 2,firstPair_fast,fun {_} _ => hf.comp TMPair.unpair.fst⟩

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
    ComputesBits (encode hn hd) (PermutationPreparation.entry hd z x) (tag hd z x) := by
  have hp := (Order.finish_run hn hd z x).comp (Order.raise_run hn hd z x)
  have hc := (initialTest_run hn hd z x).comp hp
  have hg := ComputesBits.fst (PermutationPreparation.frame_pos hn) (PermutationPreparation.label z) (PermutationPreparation.letters hd z.1 x)
  have hz := zeroMap_run (PermutationPreparation.entry hd z x) (PermutationPreparation.frame_pos hn)
  exact hp.pair (hc.pair ((route_run (PermutationPreparation.frame_pos hn) (collision x) _ _).comp
    (hc.pair (hg.pair hz))))

theorem send_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => Order.send (hn q) (hd q)) :=
  ⟨PermutationPreparation.short_fast hf hg,pairBits_fast hf hg,(Order.finish_print hf hg hn hd).comp
    (Order.raise_print hf hg hn hd) (PermutationPreparation.short_fast hf hg) (pvFrameSpan_fast hf hg)⟩

theorem encode_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => encode (hn q) (hd q)) := by
  have hp := send_print hf hg hn hd
  have hc := (initialTest_print hf hg hn hd).comp hp
  have hz := PermutationPreparation.frameSize_fast hf
  have he := fun q => PermutationPreparation.frame_pos (hn q)
  have ha := WordPrinted.fst hz (PermutationPreparation.dataSize_fast hf hg) he
  have hb := zeroMap_print (PermutationPreparation.short_fast hf hg) hz he
  exact hp.pair (hc.pair ((route_print hz he).comp (hc.pair (ha.pair hb))))

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Route
section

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
    ComputesBits (decode hn hd) (tag hd z x) (PermutationPreparation.entry hd z x) := by
  let g := if collision x then PermutationPreparation.label z else zeros (frameSize n)
  let u := join (bit (collision x)) g
  have hp := ComputesBits.fst (pair_pos hn d) (joint hd z x) u
  have hr := ComputesBits.snd (extra_pos n) (joint hd z x) u
  have hf := (ComputesBits.fst (by decide : 0<1) (bit (collision x)) g).comp hr
  have hg := (ComputesBits.snd (PermutationPreparation.frame_pos hn) (bit (collision x)) g).comp hr
  have hx := (ComputesBits.snd (PermutationPreparation.data_pos hn hd) (code z.1) (PermutationPreparation.letters hd z.1 x)).comp
    ((ComputesBits.snd (side_pos hn d) (pvWord hd z.1 (Coset.move z.2 x)) (pvWord hd z.1 x)).comp hp)
  by_cases hi : Function.Injective x
  · have hu := (Order.lower_run hn hd z x).comp (Order.recover_run hn hd z x hi)
    have ha := (ComputesBits.fst (PermutationPreparation.frame_pos hn) (PermutationPreparation.label z) (PermutationPreparation.letters hd z.1 x)).comp (hu.comp hp)
    have he := route_run (PermutationPreparation.frame_pos hn) (collision x) g (PermutationPreparation.label z)
    rw [if_neg (by simp [collision,hi])] at he
    exact (he.comp (hf.pair (hg.pair ha))).pair hx
  · obtain ⟨y,hy⟩ := output ((BinaryMap.fst (PermutationPreparation.frame_pos hn) (PermutationPreparation.dataSize n d)).comp
      ((Order.undo hn hd).comp (BinaryMap.fst (pair_pos hn d) (1+frameSize n)))) (tag hd z x)
    have he := route_run (PermutationPreparation.frame_pos hn) (collision x) g y
    have e : (if collision x then g else y) = PermutationPreparation.label z := by simp [g,collision,hi]
    rw [e] at he
    exact (he.comp (hf.pair (hg.pair hy))).pair hx

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Prove
section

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
    WordPrinted (fun q => decode (hn q) (hd q)) := by
  have hp := PermutationPreparation.short_fast hf hg
  have hw := pairBits_fast hf hg
  have hu := pvFrameSpan_fast hf hg
  have hz := PermutationPreparation.frameSize_fast hf
  have he := fun q => PermutationPreparation.frame_pos (hn q)
  have hs := pvSourceSpan_fast hf hg
  have hy := PermutationPreparation.dataSize_fast hf hg
  have hb : WordPrinted (fun q => Order.undo (hn q) (hd q)) :=
    ⟨hw,hp,(Order.lower_print hf hg hn hd).comp (Order.recover_print hf hg hn hd) hw hu⟩
  have P := WordPrinted.fst hw (nplus (fast_const 1) hz) (fun q => pair_pos (hn q) _)
  have R := WordPrinted.snd hw (nplus (fast_const 1) hz) (fun q => extra_pos _)
  have F := (WordPrinted.fst (fast_const 1) hz (fun _ => by decide)).comp R
  have G := (WordPrinted.snd (fast_const 1) hz he).comp R
  have A := (WordPrinted.fst hz hy he).comp (hb.comp P)
  have X := (WordPrinted.snd (digit_function_fast.comp hf) hy
    (fun q => PermutationPreparation.data_pos (hn q) (hd q))).comp
    ((WordPrinted.snd hs hs (fun q => side_pos (hn q) _)).comp P)
  exact ((route_print hz he).comp (F.pair (G.pair A))).pair X

def launch (hn : 2≤n) (hd : 2≤d) : Σ k, Circuit k := ⟨_,codec (encode hn hd) (decode hn hd)⟩

theorem launch_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    Printed (fun q => launch (hn q) (hd q)) := by
  have hp := encode_print hf hg hn hd
  have hq := decode_print hf hg hn hd
  have hc := codec_print hp.input hp.output hp.printed hq.printed
  exact ⟨bridgeRoom_fast hp.input hp.output hp.printed hq.printed,hc,TMAdjoint.uniform_dagger hc⟩

theorem launch_in (hn : 2≤n) (hd : 2≤d) : PermutationPreparation.short n d ≤ (launch hn hd).1 :=
  (Nat.le_add_right ..).trans (bridgeSpan (encode hn hd) (decode hn hd))
theorem launch_out (hn : 2≤n) (hd : 2≤d) : marked n d ≤ (launch hn hd).1 :=
  (Nat.le_add_left ..).trans (bridgeSpan (encode hn hd) (decode hn hd))

theorem launch_run (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d) :
    run (launch hn hd).2 (ReachPad (launch_in hn hd) (ket (PermutationPreparation.entry hd z x))) =
      ReachPad (launch_out hn hd) (ket (tag hd z x)) ∧
    run (dagger (launch hn hd).2) (ReachPad (launch_out hn hd) (ket (tag hd z x))) =
      ReachPad (launch_in hn hd) (ket (PermutationPreparation.entry hd z x)) :=
  ⟨codec_run (encode_run hn hd z x) (decode_run hn hd z x),
    codec_reverse (encode_run hn hd z x) (decode_run hn hd z x)⟩

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Check
section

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

theorem launch_pair (hn : 2≤n) (hd : 2≤d) : pairBits n d ≤ (launch hn hd).1 :=
  (Nat.le_add_right ..).trans (launch_out hn hd)

theorem cleared (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d)
    (hi : Function.Injective x) :
    run (launch hn hd).2 (ReachPad (launch_in hn hd) (ket (PermutationPreparation.entry hd z x))) =
      ReachPad (launch_pair hn hd)
        (ket (RowHalvingPrint.enc n hd ⟨z.1,InitSlots.move z.2 x,x⟩)) := by
  have he : join (bit false) (zeros (frameSize n)) = zeros (1+frameSize n) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j;exact NandCompiler.join_left (bit false) (zeros (frameSize n)) j
    · intro j;exact NandCompiler.join_right (bit false) (zeros (frameSize n)) j
  rw [(launch_run hn hd z x).1,tag,Order.joint_eq]
  have hc : collision x = false := by simp [collision,hi]
  rw [hc,if_neg (by decide : ¬ false = true),he,← NandCompiler.clean_ket,
    ← ReachPad_add,ReachPad_comp]

theorem retained (hn : 2≤n) (hd : 2≤d) (z : Index n) (x : Word z.1.val d)
    (hi : ¬ Function.Injective x) :
    run (launch hn hd).2 (ReachPad (launch_in hn hd) (ket (PermutationPreparation.entry hd z x))) =
      ReachPad (launch_out hn hd) (ket (join (joint hd z x) (join (bit true) (PermutationPreparation.label z)))) := by
  rw [(launch_run hn hd z x).1,tag]
  simp [collision,hi]

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Cost
section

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
      ((Order.keyFee n (d+n)+(1+7*bits (d+n)+1)*(n-1))+(2+(1+7*((n-1)*1)))) := by
  rfl

theorem detect_budget (hn : 2≤n) (hd : 2≤d) (hb : d+n≤2^b) :
    (initialTest hn hd).count ≤ 110*volume n b := by
  obtain ⟨ht,_,hu,_⟩ := sizes hn hd hb
  have hc : Order.cuts n (d+n) ≤ 11*volume n b := cut_bound ht hu
  have hk : Order.keyFee n (d+n) ≤ 75*volume n b :=
    PermutationPreparation.sort_bound hn ht hu (Nat.zero_le _)
  have hv := volume_large n b
  have hs : (1+7*bits (d+n)+1)*(n-1) ≤ 7*volume n b :=
    (Nat.mul_le_mul_left _ (Nat.sub_le n 1)).trans (repeat_bound _ (by omega))
  rw [detect_fee]
  omega

theorem maps_fee (hn : 2≤n) (hd : 2≤d) :
    (encode hn hd).count + (decode hn hd).count =
      3*(Order.send hn hd).count + (Order.undo hn hd).count + 2*(initialTest hn hd).count +
       8*frameSize n+2 := by
  let a := (Order.send hn hd).count
  let u := (Order.undo hn hd).count
  let c := a + (initialTest hn hd).count
  change a+(c+((c+(0+2))+4*frameSize n)) +
    (((0+0+((0+0)+((0+u)+0)))+4*frameSize n)+((0+0)+0)) = _
  unfold c a u
  omega

theorem launch_budget (hn : 2≤n) (hd : 2≤d) (hb : d+n≤2^b) :
    (launch hn hd).2.length + 6*(launch hn hd).1 ≤ 40000*volume n b := by
  have ha := Order.map_budget hn hd hb
  have hc := detect_budget hn hd hb
  obtain ⟨ht,hw,_⟩ := sizes hn hd hb
  have hf := frame_bound hn ht
  have hx := data_bound n hw
  have hy : Order.head n ≤ volume n b :=
    (ht.trans (Nat.le_succ b)).trans ((Nat.le_self_pow (by decide : 3≠0) _).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0<n)))
  have hp : PermutationPreparation.short n d ≤ 6*volume n b := by unfold PermutationPreparation.short;omega
  have hz : marked n d ≤ 10*volume n b := by
    change Order.head n + PermutationPreparation.dataSize n d + (Order.head n + PermutationPreparation.dataSize n d) + (1+frameSize n) ≤ _
    have hv := volume_large n b
    omega
  have hv := volume_large n b
  have he := maps_fee hn hd
  exact (Nat.add_le_add_right (codec_fee (encode hn hd) (decode hn hd))
    (6*bridgeRoom (encode hn hd) (decode hn hd))).trans (by unfold bridgeRoom;omega)

end FourierSchur.RecursiveCompiler.StopLoop

end
end
