import FourierSchur.Recursion.BrakeValue
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.Recursion.LatchRest
import FourierSchur.RowOperations.RowRecursionPrintJoin
import FourierSchur.Hecke.PhaseCorrection

-- Recursive Compiler Brake List
section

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
    ComputesBits (above d j) (code x) (bit (HalfRoute.high j x)) := by
  intro v hv hu _
  obtain ⟨hz,hc⟩ := concat_run hu
  have hi : j-1 < d := by omega
  have ha := compare_result hc (fixedWord_run (firstPair_run hz) (j-1) _)
    ((reads_word (fin_numbered x)).mp (reads_seq hv))
    (hi.trans_le (Nat.le_pow_clog (by decide : 1<2) _))
    (x.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) _))
  simp only [show j-1 < x.val ↔ j ≤ x.val by omega] at ha
  exact ha

theorem above_print (hf : Fast f) (hg : Fast g) :
    WordPrinted (fun q => above (f q) (g q)) := by
  have hw := index_fast.comp hf
  have hu := TMPair.unpair.fst
  have ha := hw.comp hu
  have hb := nplus ha (fast_const 2)
  have hs : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨hw,fast_const 1,nplus (fast_const 2) (nplus (fast_const 1)
    (nprod (fast_const 7) hw)),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (fun {_} ht => compare_fast hb
        (fixedWord_fast ha (nat_sub.comp ((hg.comp hu).pair (fast_const 1)))) hs ht) hi
  · intro i _
    exact nplus hb (nprod (fast_const 7) ha)

def atSlot (hn : 2≤n) (hd : 2≤d) (j i : ℕ) :=
  (above d j).comp (BinaryMap.entry (smallPos hd) (bound hn i))

theorem slot_run (hn : 2≤n) (hd : 2≤d) (hj : 2≤j) (h : j≤d) (x : Word n d) (i : Fin n) :
    ComputesBits (atSlot hn hd j i) (line x) (bit (HalfRoute.high j (x i))) := by
  rw [atSlot,bound_eq]
  exact (above_run hj h (x i)).comp (ComputesBits.entry (smallPos hd) i (fun k => code (x k)))

def testWord (hn : 2≤n) (hd : 2≤d) (j : ℕ) : BinaryMap (digitLength n d) 1 :=
  (someBit (n*1)).comp (BinaryMap.tab (atSlot hn hd j) (0+(2+(1+7*bits d)))
    (fun _ => le_rfl) (by omega))

theorem testWord_run (hn : 2≤n) (hd : 2≤d) (hj : 2≤j) (h : j≤d) (x : Word n d) :
    ComputesBits (testWord hn hd j) (line x) (bit (HalfRoute.scan (fun i => HalfRoute.high j (x i)))) := by
  let b := fun i => HalfRoute.high j (x i)
  have he : decide (∃ i, b i = true) = HalfRoute.scan b := by
    apply Bool.eq_iff_iff.mpr
    simp only [← Bool.not_eq_false,HalfRoute.scan_false]
    simp
  have hp := someBit_run b
  rw [he] at hp
  exact hp.comp (ComputesBits.tab _ _ (slot_run hn hd hj h x))

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake High
section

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
    WordPrinted (fun q => testWord (hn q) (hd q) (h q)) := by
  have ha := TMPair.unpair.fst
  have hi := TMPair.unpair.snd
  have hk := nplus (fast_const 0) (nplus (fast_const 2)
    (nplus (fast_const 1) (nprod (fast_const 7) (index_fast.comp hg))))
  have hl := digitLength_fast hf hg
  have he := WordPrinted.entry (i:=fun q => bound (hn q.unpair.1) q.unpair.2) (hf.comp ha)
    ((index_fast.comp hg).comp ha) (fun q => smallPos (hd q.unpair.1))
    (bound_fast (hf.comp ha) hi (fun q => hn _))
  refine (someBit_print (nprod hf (fast_const 1))).comp ?_
  exact ⟨hl,nprod hf (fast_const 1),BinaryPrinted.tab
    (D:=fun q => atSlot (hn q) (hd q) (h q)) hl (fast_const 1) hk hf (fun _ _ => le_rfl)
    (fun q => by have := hn q;omega) ((above_print (hg.comp ha) (hh.comp ha)).comp he).printed⟩

def either (p q : BinaryMap n 1) := (route (by decide : 0<1)).comp (p.pair (p.pair q))

theorem either_run {p q : BinaryMap n 1} {a b : Bool} {x : Bits n}
    (hp : ComputesBits p x (bit a)) (hq : ComputesBits q x (bit b)) :
    ComputesBits (either p q) x (bit (a || b)) := by
  have h := (route_run (by decide : 0<1) a (bit a) (bit b)).comp (hp.pair (hp.pair hq))
  cases a <;> exact h

theorem either_print {p q : ∀ i, BinaryMap (f i) 1} (hp : WordPrinted p) (hq : WordPrinted q) :
    WordPrinted (fun i => either (p i) (q i)) :=
  (route_print (fast_const 1) (fun _ => by decide)).comp (hp.pair (hp.pair hq))

def testSide (hn : 2≤n) (hd : 2≤d) (j : ℕ) :=
  (testWord hn hd j).comp (BinaryMap.snd (Order.head n) (cosetDigit_pos hn hd))

def testPair (hn : 2≤n) (hd : 2≤d) (j : ℕ) : BinaryMap (pairBits n d) 1 :=
  let a := testSide hn hd j
  either (a.comp (BinaryMap.fst (side_pos hn d) (pvSourceSpan n d)))
    (a.comp (BinaryMap.snd (pvSourceSpan n d) (side_pos hn d)))

theorem testSide_run (hn : 2≤n) (hd : 2≤d) (hj : 2≤j) (h : j≤d) (x : HalfRoute.Side n d) :
    ComputesBits (testSide hn hd j) (code (RowHalvingPrint.packedSide x))
      (bit (HalfRoute.scan (fun i => HalfRoute.high j (x.2 i)))) := by
  rw [RowHalvingPrint.packedSide,pair_join]
  exact (testWord_run hn hd hj h x.2).comp (ComputesBits.snd (cosetDigit_pos hn hd) _ _)

theorem testPair_run (hn : 2≤n) (hd : 2≤d) (hj : 2≤j) (h : j≤d) (x : HalfRoute.Layout n d) :
    ComputesBits (testPair hn hd j) (code (RowHalvingPrint.packed x)) (bit (HalfRoute.bad j x)) := by
  rw [RowHalvingPrint.packed,pair_join]
  exact either_run ((testSide_run hn hd hj h x.1).comp (ComputesBits.fst (side_pos hn d) _ _))
    ((testSide_run hn hd hj h x.2).comp (ComputesBits.snd (side_pos hn d) _ _))

theorem testPair_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => testPair (hn q) (hd q) (h q)) := by
  have hs := pvSourceSpan_fast hf hg
  have hu := fun q => side_pos (hn q) (g q)
  have ht := (testWord_print hf hg hh hn hd).comp (WordPrinted.snd (digit_function_fast.comp hf)
      (digitLength_fast hf hg) (fun q => cosetDigit_pos (hn q) (hd q)))
  exact either_print (ht.comp (WordPrinted.fst hs hs hu)) (ht.comp (WordPrinted.snd hs hs hu))

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Low
section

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
    WordPrinted (fun q => resize (hn q) (g q) (h q)) :=
  ⟨pairBits_fast hf hg,pairBits_fast hf hh,fast_const 2,firstPair_fast,
   pairTaps_fast (hf.comp TMPair.unpair.fst) (hg.comp TMPair.unpair.fst)
     (hh.comp TMPair.unpair.fst)⟩

theorem narrow_run (hn : 2≤n) (hj : 2≤j) (x : Layout n d) (he : bad j x = false) :
    ComputesBits (resize hn d j) (code (packed x)) (code (packed (HalfRoute.narrow hj x))) := by
  obtain ⟨ha,hb⟩ := (HalfRoute.bad_false x).mp he
  exact read_pair (x:=x) (y:=HalfRoute.narrow hj x) rfl
    (fun i => by simp [HalfRoute.narrow,HalfRoute.clip,ha i]) rfl
    (fun i => by simp [HalfRoute.narrow,HalfRoute.clip,hb i])

theorem widen_run (hn : 2≤n) (h : j≤d) (y : Layout n j) :
    ComputesBits (resize hn j d) (code (packed y)) (code (packed (HalfRoute.widen h y))) :=
  read_pair (x:=y) (y:=HalfRoute.widen h y) rfl (fun _ => rfl) rfl (fun _ => rfl)

def identityWire (hn : 0<n) : BinaryMap n n := BinaryMap.wiring hn id (fun _ h => h)

theorem identityWire_run (hn : 0<n) (x : Bits n) : ComputesBits (identityWire hn) x x :=
  fun _ hx _ => reads_seq hx

theorem identityWire_print (hf : Fast f) (hn : ∀ q, 0<f q) :
    WordPrinted (fun q => identityWire (hn q)) :=
  ⟨hf,hf,fast_const 0,firstPair_fast,fun {_} hi => hi⟩

def mux (c : BinaryMap n 1) (p q : BinaryMap n m) :=
  (route p.pos).comp (c.pair (p.pair q))

theorem mux_print {c : ∀ i, BinaryMap (f i) 1} {p q : ∀ i, BinaryMap (f i) (g i)}
    (hc : WordPrinted c) (hp : WordPrinted p) (hq : WordPrinted q) :
    WordPrinted (fun i => mux (c i) (p i) (q i)) :=
  (route_print hp.output (fun i => (p i).pos)).comp (hc.pair (hp.pair hq))

theorem mux_yes {c : BinaryMap n 1} {p : BinaryMap n m} {x : Bits n} {y : Bits m}
    (hc : ComputesBits c x (bit true)) (hp : ComputesBits p x y) (q : BinaryMap n m) :
    ComputesBits (mux c p q) x y := by
  obtain ⟨z,hz⟩ := output q x
  exact (route_run p.pos true y z).comp (hc.pair (hp.pair hz))

theorem mux_no {c : BinaryMap n 1} {q : BinaryMap n m} {x : Bits n} {y : Bits m}
    (hc : ComputesBits c x (bit false)) (p : BinaryMap n m) (hq : ComputesBits q x y) :
    ComputesBits (mux c p q) x y := by
  obtain ⟨z,hz⟩ := output p x
  exact (route_run p.pos false z y).comp (hc.pair (hz.pair hq))

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Half
section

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

theorem emptyBits (n : ℕ) (hd : 2≤d) : code (packed (HalfRoute.empty n hd)) = zeros _ := by
  let a : HalfRoute.Side n d := (0,fun _ => ⟨0,by omega⟩)
  have ha : code (RowHalvingPrint.packedSide a) = zeros _ := by
    unfold RowHalvingPrint.packedSide
    rw [pair_join,fin_blank _ (by rfl),data_blank _ (fun _ => by rfl),join_zero];rfl
  change code (RowHalvingPrint.packedSide a,RowHalvingPrint.packedSide a) = _
  rw [pair_join,ha,join_zero];rfl

def halve (hn : 2≤n) (hd : 2≤d) (j : ℕ) : BinaryMap (pairBits n d) (span n d j) :=
  let c := testPair hn hd j
  let p := mux c (zeroMap (pairBits n d) (pair_pos hn j)) (resize hn d j)
  let q := mux c (identityWire (pair_pos hn d)) (zeroMap (pairBits n d) (pair_pos hn d))
  p.pair (c.pair q)

theorem halve_run (hn : 2≤n) (hj : 2≤j) (h : j≤d) (x : Layout n d) :
    ComputesBits (halve hn (hj.trans h) j) (code (packed x))
      (recordBits (HalfRoute.mark hj h x)) := by
  have ht := testPair_run hn (hj.trans h) hj h x
  cases he : bad j x with
  | false =>
    rw [he] at ht
    simp only [HalfRoute.mark,he,Bool.false_eq_true,if_false,recordBits,emptyBits]
    exact (mux_no ht _ (narrow_run hn hj x he)).pair
      (ht.pair (mux_no ht _ (zeroMap_run _ (pair_pos hn d))))
  | true =>
    rw [he] at ht
    simp only [HalfRoute.mark,he,if_true,recordBits,emptyBits]
    exact (mux_yes ht (zeroMap_run _ (pair_pos hn j)) _).pair
      (ht.pair (mux_yes ht (identityWire_run (pair_pos hn d) _) _))

def restore (hn : 2≤n) (d j : ℕ) : BinaryMap (span n d j) (pairBits n d) :=
  let x := BinaryMap.fst (pair_pos hn j) (1+pairBits n d)
  let y := BinaryMap.snd (pairBits n j) (Nat.add_pos_left (by decide : 0<1) (pairBits n d))
  let c := (BinaryMap.fst (by decide : 0<1) (pairBits n d)).comp y
  let q := (BinaryMap.snd 1 (pair_pos hn d)).comp y
  mux c q ((resize hn j d).comp x)

theorem restore_run (hn : 2≤n) (h : j≤d) (z : HalfRoute.Result n j d) :
    ComputesBits (restore hn d j) (recordBits z) (code (packed (HalfRoute.recover h z))) := by
  rcases z with ⟨u,c,v⟩
  have hp := ComputesBits.fst (pair_pos hn j) (code (packed u)) (join (bit c) (code (packed v)))
  have hy := ComputesBits.snd (Nat.add_pos_left (by decide : 0<1) (pairBits n d))
    (code (packed u)) (join (bit c) (code (packed v)))
  have hc := (ComputesBits.fst (by decide : 0<1) (bit c) (code (packed v))).comp hy
  have hq := (ComputesBits.snd (pair_pos hn d) (bit c) (code (packed v))).comp hy
  cases c
  · exact mux_no hc _ ((widen_run hn h u).comp hp)
  · exact mux_yes hc hq _

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Print
section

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
    WordPrinted (fun q => halve (hn q) (hd q) (h q)) := by
  have hc := testPair_print hf hg hh hn hd
  have ha := pairBits_fast hf hg
  have hb := pairBits_fast hf hh
  have hw := fun q => pair_pos (hn q) (g q)
  have hz := zeroMap_print ha hb (fun q => pair_pos (hn q) (h q))
  exact (mux_print hc hz (resize_print hf hg hh hn)).pair
    (hc.pair (mux_print hc (identityWire_print ha hw) (zeroMap_print ha ha hw)))

theorem restore_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ q, 2≤f q) : WordPrinted (fun q => restore (hn q) (g q) (h q)) := by
  have ha := pairBits_fast hf hg
  have hb := pairBits_fast hf hh
  have hw := nplus (fast_const 1) ha
  have hx := WordPrinted.fst hb hw (fun q => pair_pos (hn q) (h q))
  have hy := WordPrinted.snd hb hw (fun q => Nat.add_pos_left (by decide : 0<1) _)
  have hc := (WordPrinted.fst (fast_const 1) ha (fun _ => by decide)).comp hy
  have hq := (WordPrinted.snd (fast_const 1) ha (fun q => pair_pos (hn q) (g q))).comp hy
  exact mux_print hc hq ((resize_print hf hh hg hn).comp hx)

def cut (hn : 2≤n) (hd : 2≤d) (j : ℕ) : Σ k, Circuit k :=
  ⟨_,codec (halve hn hd j) (restore hn d j)⟩

theorem cut_print (hf : Fast f) (hg : Fast g) (hh : Fast h)
    (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) : Printed (fun q => cut (hn q) (hd q) (h q)) := by
  have hp := halve_print hf hg hh hn hd
  have hq := restore_print hf hg hh hn
  have hc := codec_print hp.input hp.output hp.printed hq.printed
  exact ⟨bridgeRoom_fast hp.input hp.output hp.printed hq.printed,hc,TMAdjoint.uniform_dagger hc⟩

theorem cut_in (hn : 2≤n) (hd : 2≤d) (j : ℕ) : pairBits n d ≤ (cut hn hd j).1 :=
  (Nat.le_add_right ..).trans (bridgeSpan (halve hn hd j) (restore hn d j))
theorem cut_out (hn : 2≤n) (hd : 2≤d) (j : ℕ) : span n d j ≤ (cut hn hd j).1 :=
  (Nat.le_add_left ..).trans (bridgeSpan (halve hn hd j) (restore hn d j))

theorem cut_run (hn : 2≤n) (hj : 2≤j) (h : j≤d) (x : Layout n d) :
    run (cut hn (hj.trans h) j).2 (ReachPad (cut_in hn (hj.trans h) j) (ket (code (packed x)))) =
      ReachPad (cut_out hn (hj.trans h) j) (ket (recordBits (HalfRoute.mark hj h x))) ∧
    run (dagger (cut hn (hj.trans h) j).2)
      (ReachPad (cut_out hn (hj.trans h) j) (ket (recordBits (HalfRoute.mark hj h x)))) =
      ReachPad (cut_in hn (hj.trans h) j) (ket (code (packed x))) := by
  have ha := halve_run hn hj h x
  have hb := restore_run hn h (HalfRoute.mark hj h x)
  rw [HalfRoute.recover_mark] at hb
  exact ⟨codec_run ha hb,codec_reverse ha hb⟩

end FourierSchur.RecursiveCompiler.StopLoop

end
end
