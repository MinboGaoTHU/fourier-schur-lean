import FourierSchur.Recursion.WheelFold
import FourierSchur.Uniformity.PositiveVariableMiddleDecode
import FourierSchur.Permutations.StableOrder
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.Permutations.PreparationError

-- Recursive Compiler Brake Rank
section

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
    ComputesBits (sorted hn hd) (line x) (line (Coset.sort x).val) :=
  fun _ hx hr => digitLetters_write (cosetSorted_run (x:=x) (z:=digitLength n d) hx hr).1

theorem sorted_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => sorted (hn q) (hd q)) := by
  have hs := digitLength_fast hf hg
  have ha := hf.comp TMPair.unpair.fst
  have hb := hg.comp TMPair.unpair.fst
  have hw := index_fast.comp hb
  have ht : BinaryBank (fun q : ℕ => cosetLetters (g q.unpair.1)) := cosetLetters_fast hb
  have hu := digitLength_fast ha hb
  exact ⟨hs,hs,stableCost_fast hf (index_fast.comp hg) (fast_const 0),
    stableRows_fast hu ha hw (fast_const 0) ht ht,
    interleave_fast hw (cosetSorted_fast hu ha hb)⟩

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Index
section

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
    WordPrinted (fun q => someBit (f q)) := by
  have ha := hf.comp TMPair.unpair.fst
  have hb := nplus ha (fast_const 2)
  have hs : TableBits (fun _ : ℕ => id) := fun {_} hi => hi
  refine ⟨hf,fast_const 1,nplus (fast_const 2) (nplus (fast_const 1)
    (nprod (fast_const 7) hf)),?_,?_⟩
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (fun {_} hj => compare_fast hb (fixedWord_fast ha (fast_const 0)) hs hj) hi
  · intro i _
    exact nplus hb (nprod (fast_const 7) ha)

theorem someBit_run (b : Fin n → Bool) :
    ComputesBits (someBit (n*1)) (pack (fun i => VariableBack.bit (b i)))
      (VariableBack.bit (decide (∃ i, b i = true))) := by
  let u := pack (fun i => VariableBack.bit (b i))
  obtain ⟨z,hz⟩ := SmallBatch.all_bits (n*1) u
  let x := z.toFin
  have he : code (BitVec.ofFin x) = u := hz
  have iff0 : x.val = 0 ↔ ¬ ∃ i, b i = true := by
    constructor
    · rintro hz ⟨i,hi⟩
      have h := congrFun he (finProdFinEquiv (i,(0 : Fin 1)))
      unfold u at h
      rw [SchurCode.pack_bit] at h
      change x.val.testBit (finProdFinEquiv (i,(0 : Fin 1))).val = b i at h
      simp [hz,hi] at h
    · intro hz
      have hh : code (BitVec.ofFin x) = code (0 : BitVec (n*1)) := by
        rw [he]
        funext j
        have hf : b (finProdFinEquiv.symm j).1 = false := Bool.eq_false_iff.mpr (fun h => hz ⟨(finProdFinEquiv.symm j).1,h⟩)
        change b (finProdFinEquiv.symm j).1 = (0 : BitVec (n*1)).getLsbD j
        rw [hf]; simp
      have ha : BitVec.ofFin x = 0 := BitCircuit.Encoding.inj hh
      exact congrArg BitVec.toNat ha
  intro v hv hr _
  obtain ⟨hz,hc⟩ := concat_run hr
  have hu : AtBits v 0 (code (BitVec.ofFin x)) := he.symm ▸ (show AtBits v 0 u from hv)
  have hv' : Encodes v (n*1) id x.val :=
    fun i hi => reads_seq hu ⟨i,hi⟩
  have ha := compare_result hc (fixedWord_run (firstPair_run hz) 0 _) hv'
    (Nat.two_pow_pos _) x.isLt
  exact ha.trans (by unfold VariableBack.bit; simp only [Nat.pos_iff_ne_zero,Ne,iff0,not_not])

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Stable
section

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

theorem complement_run (b : Bool) : ComputesBits complement (bit b) (bit (!b)) := by
  intro v hv hr _
  have h : v 0 = b := hv 0
  change v 1 = !b
  simpa only [complement,nand,valueAt,Bool.false_eq_true,ite_false,h,Bool.and_self] using
    hr 0 (by decide)

theorem complement_print : WordPrinted (fun _ : ℕ => complement) :=
  ⟨fast_const 1,fast_const 1,fast_const 1,fun {_} _ => fast_nand (fast_const 0) (fast_const 0),
    fun {_} _ => fast_const 1⟩

def increasing (d : ℕ) (a b : Fin n) : BinaryMap (digitLength n d) 1 :=
  let w := bits d
  let z := digitLength n d
  ⟨1+7*w,compareRows z (cosetLetters d a.val) (cosetLetters d b.val),fun _ => z+7*w,
    by decide,compare_safe (bareWords_ready n d a a.isLt) (bareWords_ready n d b b.isLt),
    fun _ _ => by dsimp [z,w];omega⟩

theorem increasing_run (x : Word n d) (a b : Fin n) :
    ComputesBits (increasing d a b) (line x) (bit (decide ((x a).val < (x b).val))) := by
  intro v hv hr _
  have hx := digitLetters_read (y:=x) hv
  have hw := Nat.le_pow_clog (by decide : 1<2) d
  exact compare_result hr (hx a) (hx b) ((x a).isLt.trans_le hw) ((x b).isLt.trans_le hw)

theorem increasing_print {a b : ∀ q, Fin (f q)} (hf : Fast f) (hg : Fast g)
    (ha : Fast (fun q => (a q).val)) (hb : Fast (fun q => (b q).val)) :
    WordPrinted (fun q => increasing (g q) (a q) (b q)) := by
  have hs := digitLength_fast hf hg
  have hw := nprod (fast_const 7) (index_fast.comp hg)
  have u := TMPair.unpair.fst
  refine ⟨hs,fast_const 1,nplus (fast_const 1) hw,?_,?_⟩
  · intro i hi
    exact compare_fast (hs.comp u) (cosetLetters_fast (hg.comp u) (ha.comp u))
      (cosetLetters_fast (hg.comp u) (hb.comp u)) hi
  · intro i _
    exact (nplus hs hw).comp u

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Adj
section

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
    ComputesBits (neighbors hn d) (line x) (pack (fun i => bit (fails hn x i))) :=
  ComputesBits.tab _ _ fun i => (complement_run _).comp (increasing_run x _ _)

theorem neighbors_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    WordPrinted (fun q => neighbors (hn q) (g q)) := by
  have ha := TMPair.unpair.fst
  have hi := TMPair.unpair.snd
  have hk := nplus (nplus (fast_const 1) (nprod (fast_const 7) (index_fast.comp hg))) (fast_const 1)
  have ht := nat_sub.comp (hf.pair (fast_const 1))
  have hl := digitLength_fast hf hg
  refine ⟨hl,nprod ht (fast_const 1),BinaryPrinted.tab
    (D:=fun q => off (hn q) (g q)) hl (fast_const 1) hk ht (fun _ _ => le_rfl)
    (fun q => by have := hn q;omega) ?_⟩
  exact (complement_print.comp (increasing_print
    (a:=fun q => bound (hn q.unpair.1) q.unpair.2)
    (b:=fun q => bound (hn q.unpair.1) (q.unpair.2+1))
    (hf.comp ha) (hg.comp ha) (bound_fast (hf.comp ha) hi _)
    (bound_fast (hf.comp ha) (nplus hi (fast_const 1)) _))).printed

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Detect
section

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
    (h : ¬ ∃ i, fails hn x i = true) : StrictMono x := by
  cases n with
  | zero => omega
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    let j : Fin (m+1-1) := ⟨i.val,by omega⟩
    have ha : bound hn j = i.castSucc := Fin.ext (min_eq_left (by dsimp [j];omega))
    have hb : bound hn (j.val+1) = i.succ := Fin.ext (min_eq_left (by dsimp [j];omega))
    have hit : fails hn x j ≠ true := fun he => h ⟨j,he⟩
    unfold fails at hit
    rw [ha,hb] at hit
    simpa using hit

theorem repeats (hn : 2≤n) (x : Word n d) :
    (∃ i, fails hn (Coset.sort x).val i = true) ↔ ¬ Function.Injective x := by
  constructor
  · rintro ⟨i,hi⟩ hx
    have hm : StrictMono (Coset.sort x).val :=
      (Tuple.monotone_sort _).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
    have ha : bound hn i.val < bound hn (i.val+1) := by
      change min i.val (n-1) < min (i.val+1) (n-1)
      omega
    have ht := Fin.lt_def.mp (hm ha)
    simp [fails,ht] at hi
  · intro h
    by_contra hn'
    have hi := (adj_sufficient hn (Coset.sort x).val hn').injective
    apply h
    intro a b he
    have hp : (Tuple.sort x).symm a = (Tuple.sort x).symm b := by
      apply hi
      simp [Coset.sort,he]
    exact (Tuple.sort x).symm.injective hp

def detect (hn : 2≤n) (hd : 2≤d) : BinaryMap (digitLength n d) 1 :=
  (someBit ((n-1)*1)).comp ((neighbors hn d).comp (sorted hn hd))

theorem detect_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) :
    ComputesBits (detect hn hd) (line x) (bit (decide (¬ Function.Injective x))) := by
  have hs := someBit_run (fails hn (Coset.sort x).val)
  simp only [repeats] at hs
  exact hs.comp ((neighbors_run hn _).comp (sorted_run hn hd x))

theorem detect_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => detect (hn q) (hd q)) :=
  (someBit_print (nprod (nat_sub.comp (hf.pair (fast_const 1))) (fast_const 1))).comp
    ((neighbors_print hf hg hn).comp (sorted_print hf hg hn hd))

end FourierSchur.RecursiveCompiler.StopLoop

end
end

-- Recursive Compiler Brake Map
section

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
    ComputesBits (initialTest hn hd) (joint hd z x) (bit (collision x)) := by
  have hr := ComputesBits.snd (side_pos hn d) (pvWord hd z.1 (Coset.move z.2 x)) (pvWord hd z.1 x)
  have ht := (ComputesBits.snd (pvSpectator_pos hn d) (code z.1) (line (padded z x))).comp
    ((pvInsert_run hn hd z.1 x).comp hr)
  have he := detect_run hn (pvFits hd n) (padded z x)
  simp only [padded,InitPacking.collision] at he
  exact he.comp ht

theorem initialTest_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) (hd : ∀ q, 2≤g q) :
    WordPrinted (fun q => initialTest (hn q) (hd q)) := by
  have hw := pairBits_fast hf hg
  have hs := pvSourceSpan_fast hf hg
  have hu := nplus hg hf
  have hp := fun j => pvFits (hd j) (f j)
  have hr := BinaryPrinted.snd hs (fun j => side_pos (hn j) (g j))
  have ha := (pvRewrite_print hf hg hu hn hp true).comp hr hw hs
  have hh := BinaryPrinted.snd (digit_function_fast.comp hf)
    (fun j => pvSpectator_pos (hn j) (g j))
  have hb := hh.comp ha hw (pvSourceSpan_fast hf hu)
  exact ⟨hw,fast_const 1,(detect_print hf hu hn hp).printed.comp hb hw (digitLength_fast hf hu)⟩

end FourierSchur.RecursiveCompiler.StopLoop

end
end
