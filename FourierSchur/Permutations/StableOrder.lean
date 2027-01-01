import FourierSchur.Uniformity.BranchBchRate
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.QueryCircuits.QueryCapacityPackBase
set_option Elab.async true

-- Permutation Preparation Init Order
section

/-! Rank both words with stable sorting networks. A rank register has
one packed unsigned position for each of the M slots. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model SmallUniform SmallEraseTM EffectiveLibraryBits
open NandCompiler (join)
open BitCircuit (code)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurSlice (W)
open scoped Classical
variable {n d t : ℕ} {f g : ℕ → ℕ}

abbrev line (x : Word n d) : Bits (digitLength n d) := code (digitInput x)
abbrev listWidth (n : ℕ) := digitLength n (n+1)
abbrev positions (p : Perm n) := imageBits (bits (n+1)) p

theorem list_pos (hn : 2≤n) : 0<listWidth n := cosetDigit_pos hn (by omega)
theorem width_pos (hn : 2≤n) : 0<W n :=
  Nat.mul_pos (Nat.succ_pos _) (pvHead_pos hn)

def readPerm (hn : 2≤n) : BinaryMap (W n) (listWidth n) :=
  ⟨2,firstPair,readImages n n,list_pos hn,firstPair_safe _,readImages_safe le_rfl⟩
def emitPerm (hn : 2≤n) : BinaryMap (listWidth n) (W n) :=
  ⟨2,firstPair,emitImages n n,width_pos hn,firstPair_safe _,emitImages_safe _ _⟩

abbrev full (p : Perm n) := (FourierCode.code n).input ⟨Fin.last n,p⟩

theorem readPerm_run (hn : 2≤n) (p : Perm n) :
    ComputesBits (readPerm hn) (full p) (positions p) := readImages_run le_rfl p
theorem emitPerm_run (hn : 2≤n) (p : Perm n) :
    ComputesBits (emitPerm hn) (positions p) (full p) := emitImages_run le_rfl p

theorem readPerm_print (hf : Fast f) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => readPerm (hn q)) :=
  ⟨fast_const 2, firstPair_fast,
    readImages_fast (hf.comp TMPair.unpair.fst) (hf.comp TMPair.unpair.fst)⟩
theorem emitPerm_print (hf : Fast f) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => emitPerm (hn q)) :=
  ⟨fast_const 2, firstPair_fast,
    emitImages_fast (hf.comp TMPair.unpair.fst) (hf.comp TMPair.unpair.fst)⟩

abbrev keyFee (n d : ℕ) := stableCost n (bits d) 0

def rank (hn : 2≤n) (d : ℕ) : BinaryMap (digitLength n d) (listWidth n) where
  count := keyFee n d
  rows := stableRows (digitLength n d) n (bits d) 0 (cosetLetters d) (cosetLetters d)
  out := interleave (bits (n+1))
    (placeBank 0 (rankSortBank (digitLength n d) n (bits d) (cosetLetters d)))
  pos := list_pos hn
  safe := stable_safe (letterRank_init (bareWords_ready n d))
  ready := interleave_safe (stable_ranges (stable_before (letterRank_init (bareWords_ready n d)))).2.1

theorem rank_run (hn : 2≤n) (x : Word n d) :
    ComputesBits (rank hn d) (line x) (positions (Tuple.sort x)) := by
  intro v hx hr
  exact imageBuild (cosetSorted_run (x:=x) (z:=digitLength n d) hx hr).2

theorem rank_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => rank (hn q) (g q)) := by
  have ha := hf.comp TMPair.unpair.fst
  have hb := hg.comp TMPair.unpair.fst
  have hL := digitLength_fast ha hb
  have hh : BinaryBank (fun q : ℕ => cosetLetters (g q.unpair.1)) := cosetLetters_fast hb
  exact ⟨stableCost_fast hf (index_fast.comp hg) (fast_const 0),
    stableRows_fast hL ha (index_fast.comp hb) (fast_const 0) hh hh,
    interleave_fast (digit_function_fast.comp ha)
      (placeBank_fast (fast_const 0)
        (stableBank_fast hL ha (index_fast.comp hb) (fast_const 0) hh hh))⟩

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Scatter
section

/-! Scatter a packed word by an actual permutation of the padded slots.
With position payloads this also implements composition with an inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model SmallUniform SmallEraseTM EffectiveLibraryBits
open NandCompiler (join)
open Tableaux (Word Perm)
open SmallValid (bits)
open scoped Classical
variable {n d : ℕ} {f g : ℕ → ℕ}

abbrev space (n d : ℕ) := digitLength n d + listWidth n
abbrev payloadFee (n d : ℕ) := stableCost n (bits (n+1)) (bits d)
def destBank (n d : ℕ) := wordAt (digitLength n d) (bits (n+1))

theorem available (n d : ℕ) :
    ReadyRows (space n d) (bits (n+1)) (bits d) n (destBank n d) (cosetLetters d) :=
  ⟨wordAt_before _ _ _, lift_bank (bareWords_ready n d) (Nat.le_add_right ..)⟩

def scatter (hn : 2≤n) (hd : 2≤d) : BinaryMap (space n d) (digitLength n d) where
  count := payloadFee n d
  rows := stableRows (space n d) n (bits (n+1)) (bits d) (destBank n d) (cosetLetters d)
  out := interleave (bits d) (stableBank (space n d) n (bits (n+1)) (bits d)
    (destBank n d) (cosetLetters d))
  pos := cosetDigit_pos hn hd
  safe := stable_safe (available n d)
  ready := interleave_safe (stable_ranges (stable_before (available n d))).1

theorem scatter_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) (p : Perm n) :
    ComputesBits (scatter hn hd) (join (line x) (positions p)) (line (Coset.move p x)) := by
  intro v hx hr
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  have hu : WordBank v (cosetLetters d) (fun i => LabelRank.letter (x i)) :=
    digitLetters_read ha
  have hv : ∀ i : Fin n, Encodes v (bits (n+1)) (destBank n d i.val) (p i).val :=
    imageRead (g:=p) hb
  have he := (cosetRestore_result (z:=space n d) (σ:=p) hv hu hr).1
  exact digitLetters_write (y:=Coset.move p x) (fun i => he i)

theorem act_run (hn : 2≤n) (p r : Perm n) :
    ComputesBits (scatter hn (by omega : 2≤n+1)) (join (positions p) (positions r))
      (positions (p*r⁻¹)) := by
  intro v hx hr
  obtain ⟨ha,hb⟩ := at_join.mp hx
  rw [Nat.zero_add] at hb
  have hu : WordBank v (cosetLetters (n+1)) (fun i => LabelRank.letter (p i).castSucc) :=
    imageRead (g:=p) ha
  have hv : ∀ i : Fin n, Encodes v (bits (n+1)) (destBank n (n+1) i.val) (r i).val :=
    imageRead (g:=r) hb
  have he := (cosetRestore_result (z:=space n (n+1)) (σ:=r) hv hu hr).1
  exact imageBuild (g:=p*r⁻¹) (fun i => he i)

theorem listWidth_fast (hf : Fast f) : Fast (fun j => listWidth (f j)) :=
  imageSize_fast.comp hf

theorem scatter_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => scatter (hn j) (hd j)) := by
  have ha := hf.comp TMPair.unpair.fst
  have hb := hg.comp TMPair.unpair.fst
  have hL := digitLength_fast ha hb
  have hs := nplus hL (listWidth_fast ha)
  have hu := digit_function_fast.comp ha
  have hv := index_fast.comp hb
  have hx : BinaryBank (fun q : ℕ => destBank (f q.unpair.1) (g q.unpair.1)) := wordAt_fast hL hu
  have hy : BinaryBank (fun q : ℕ => cosetLetters (g q.unpair.1)) := cosetLetters_fast hb
  exact ⟨stableCost_fast hf (digit_function_fast.comp hf) (index_fast.comp hg),
    stableRows_fast hs ha hu hv hx hy, interleave_fast hv (stableBank_fast hs ha hu hv hx hy)⟩

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Reconstruct
section

/-! Computing the moved word and recovering the image list on the injective
subspace. No condition is imposed on the collision branch of the unitary. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PermutationPreparation.Order
open Model SmallUniform SmallEraseTM EffectiveLibraryBits
open NandCompiler (join)
open Tableaux (Word Perm)
open SmallValid (bits)
open SchurSlice (W)
open scoped Classical
variable {n d : ℕ} {f g : ℕ → ℕ}

abbrev bundle (n d : ℕ) := digitLength n d + W n
abbrev both (n d : ℕ) := digitLength n d + digitLength n d
abbrev old (x : Word n d) (p : Perm n) := join (line x) (full p)
abbrev new (x : Word n d) (p : Perm n) := join (line (Coset.move p x)) (line x)

def forward (hn : 2≤n) (hd : 2≤d) : BinaryMap (bundle n d) (both n d) :=
  let X := BinaryMap.fst (cosetDigit_pos hn hd) (W n)
  let P := (readPerm hn).comp (BinaryMap.snd (digitLength n d) (width_pos hn))
  ((scatter hn hd).comp (X.pair P)).pair X

theorem forward_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) (p : Perm n) :
    ComputesBits (forward hn hd) (old x p) (new x p) := by
  have hx := ComputesBits.fst (cosetDigit_pos hn hd) (line x) (full p)
  have hp := (readPerm_run hn p).comp (ComputesBits.snd (width_pos hn) (line x) (full p))
  exact ((scatter_run hn hd x p).comp (hx.pair hp)).pair hx

theorem recover_perm (x : Word n d) (p : Perm n) (hx : Function.Injective x) :
    Tuple.sort (Coset.move p x) * (Tuple.sort x)⁻¹ = p := by
  have he := congrArg Subtype.val (Coset.sort_move p x)
  apply Equiv.ext
  intro i
  have hz := congrFun he ((Tuple.sort x).symm i)
  change x (p.symm (Tuple.sort (Coset.move p x) ((Tuple.sort x).symm i))) =
    x (Tuple.sort x ((Tuple.sort x).symm i)) at hz
  rw [Equiv.apply_symm_apply] at hz
  exact (p.symm_apply_eq.mp (hx hz))

def backward (hn : 2≤n) (hd : 2≤d) : BinaryMap (both n d) (bundle n d) :=
  let X := BinaryMap.snd (digitLength n d) (cosetDigit_pos hn hd)
  let Y := BinaryMap.fst (cosetDigit_pos hn hd) (digitLength n d)
  let K := ((rank hn d).comp Y).pair ((rank hn d).comp X)
  X.pair ((emitPerm hn).comp ((scatter hn (by omega : 2≤n+1)).comp K))

theorem backward_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) (p : Perm n) (hi : Function.Injective x) :
    ComputesBits (backward hn hd) (new x p) (old x p) := by
  have hx := ComputesBits.snd (cosetDigit_pos hn hd) (line (Coset.move p x)) (line x)
  have hy := ComputesBits.fst (cosetDigit_pos hn hd) (line (Coset.move p x)) (line x)
  have he := act_run hn (Tuple.sort (Coset.move p x)) (Tuple.sort x)
  rw [recover_perm x p hi] at he
  exact hx.pair ((emitPerm_run hn p).comp (he.comp
    (((rank_run hn _).comp hy).pair ((rank_run hn _).comp hx))))

theorem bundle_fast (hf : Fast f) (hg : Fast g) : Fast (fun j => bundle (f j) (g j)) :=
  nplus (digitLength_fast hf hg) (recordSize_fast.comp hf)

theorem both_fast (hf : Fast f) (hg : Fast g) : Fast (fun j => both (f j) (g j)) :=
  nplus (digitLength_fast hf hg) (digitLength_fast hf hg)

theorem forward_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => forward (hn j) (hd j)) := by
  have hw := recordSize_fast.comp hf
  have hu := digitLength_fast hf hg
  have hs := bundle_fast hf hg
  have hx := BinaryPrinted.fst (fun j => cosetDigit_pos (hn j) (hd j)) (fun j => W (f j))
  have hp := (readPerm_print hf hn).comp
    (BinaryPrinted.snd hu (fun j => width_pos (hn j))) hs hw
  exact ((scatter_print hf hg hn hd).comp (hx.pair hp hs hu) hs (nplus hu (listWidth_fast hf))).pair
    hx hs hu

theorem backward_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => backward (hn j) (hd j)) := by
  have hu := digitLength_fast hf hg
  have hs := both_fast hf hg
  have hl := listWidth_fast hf
  have hx := BinaryPrinted.snd hu (fun j => cosetDigit_pos (hn j) (hd j))
  have hy := BinaryPrinted.fst (fun j => cosetDigit_pos (hn j) (hd j))
    (fun j => digitLength (f j) (g j))
  have hr := rank_print hf hg hn
  have hk := (hr.comp hy hs hu).pair (hr.comp hx hs hu) hs hl
  have he := scatter_print hf (nplus hf (fast_const 1)) hn (fun j => Nat.le_succ_of_le (hn j))
  exact hx.pair ((emitPerm_print hf hn).comp (he.comp hk hs (nplus hl hl)) hs hl) hs hu

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Tape
section

/-! Algorithm 5.3 needs exactly M live cells of arbitrary digit width w.
The power-of-two array used for Fisher-Yates is too large here. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open NandCompiler (ket join zeros left right join_left join_right)
open scoped Classical
open LabelConversion (Packed)
open BitCircuit (code Encoding)
open ShuffleLift (slot slot_ket)
open Control (place place_length)
open Coset (amp)
variable {n d m N w k q : ℕ} {f g h l : ℕ → ℕ}

abbrev arrayWidth (n w N : ℕ) := n*w+n*w+N

def cell (hn : 0<n) (i : ℕ) : Fin (n) :=
  ⟨min i (n-1),lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)⟩

theorem cell_eq (hn : 0<n) (i : Fin (n)) : cell hn i.val = i :=
  Fin.ext (min_eq_left (by omega))

def single (hn : 0<n) (hw : w+w≤N) (U : Circuit N) (i : ℕ) : Circuit (arrayWidth n w N) :=
  place (cosetPairLayout (cell hn i) hw) U
def tape (hn : 0<n) (hw : w+w≤N) (U : Circuit N) (k : ℕ) : Circuit (arrayWidth n w N) :=
  rowRange (single hn hw U) k

theorem tape_next (hn : 0<n) (hw : w+w≤N) (U : Circuit N) (i : Fin (n)) :
    tape hn hw U (i.val+1) = tape hn hw U i.val ++ place (cosetPairLayout i hw) U := by
  simp [tape,rowRange,List.range_succ,single,cell_eq]

theorem tape_length (hn : 0<n) (hw : w+w≤N) (U : Circuit N) (k : ℕ) :
    (tape hn hw U k).length = k*U.length := by
  unfold tape rowRange
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,ih,
      single,place_length,Nat.succ_mul]

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Choices
section

/-! Algorithm 5.3 needs exactly M live cells of arbitrary digit width w.
The power-of-two array used for Fisher-Yates is too large here. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open NandCompiler (ket join zeros left right join_left join_right)
open scoped Classical
open LabelConversion (Packed)
open BitCircuit (code Encoding)
open ShuffleLift (slot slot_ket)
open Control (place place_length)
open Coset (amp)
variable {n d m N w k q : ℕ} {f g h l : ℕ → ℕ}

abbrev Cells (n w : ℕ) := Fin n → RoutingRecord.Word w
def initVector (a : Cells n w) : Bits (n*w) :=
  code (Packed.mk (fun i => BitVec.ofFin (a i)))

abbrev initPrefix (x : Cells n w) (k : ℕ) :=
  { y : Cells n w // ∀ j, y j ≤ x j ∧ (k ≤ j.val → y j = 0) }

def initVacant (x : Cells n w) (k : ℕ) : initPrefix x k :=
  ⟨fun _ => 0, fun _ => ⟨Fin.zero_le _,fun _ => rfl⟩⟩

def initAdjoin (x : Cells n w) (i : Fin n) :
    initPrefix x i.val × cosetChoice (x i) ≃ initPrefix x (i.val+1) where
  toFun p := ⟨Function.update p.1.val i p.2.val, by
    intro j
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      exact ⟨p.2.property,fun h => by omega⟩
    rw [Function.update_of_ne h]
    exact ⟨(p.1.property j).1, fun h => (p.1.property j).2 (by omega)⟩⟩
  invFun y := (⟨Function.update y.val i 0, by
    intro j
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      exact ⟨Fin.zero_le _,fun _ => rfl⟩
    rw [Function.update_of_ne h]
    have hne : j.val≠i.val := fun he => h (Fin.ext he)
    exact ⟨(y.property j).1,fun h' => (y.property j).2 (by omega)⟩⟩,⟨y.val i,(y.property i).1⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change Function.update (Function.update p.1.val i p.2.val) i 0 = p.1.val
      rw [Function.update_idem]
      funext j
      by_cases h : j=i
      · subst j
        rw [Function.update_self,(p.1.property i).2 le_rfl]
      exact Function.update_of_ne h ..
    · exact Subtype.ext (Function.update_self ..)
  right_inv y := by
    apply Subtype.ext
    change Function.update (Function.update y.val i 0) i (y.val i) = y.val
    rw [Function.update_idem,Function.update_eq_self]

theorem initVector_zero (n w : ℕ) :
    initVector (fun _ : Fin n => (0 : RoutingRecord.Word w)) = zeros (n*w) := by
  funext i
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin (n) × Fin w ≃ Fin _).surjective i
  exact (SchurCode.pack_bit (fun _ => cosetBit (0:RoutingRecord.Word w)) i j).trans
    (congrFun (cosetBit_zero w) j)

def initWitness (x : Cells n w) (i : Fin n) (y : initPrefix x i.val) :=
  cosetPairRest i (fun j => cosetBit (x j)) (fun j => cosetBit (y.val j))

theorem initWitness_inj (x : Cells n w) (i : Fin n) :
    Function.Injective (initWitness x i) := by
  intro y z h
  apply Subtype.ext
  funext k
  by_cases he : k=i
  · subst k
    rw [(y.property i).2 le_rfl,(z.property i).2 le_rfl]
  have hb : cosetBit (y.val k) = cosetBit (z.val k) := by
    funext j
    have hj := congrFun h (right (n*w) (n*w) (finProdFinEquiv (k,j)))
    unfold initWitness cosetPairRest at hj
    rw [join_right,join_right,SchurCode.pack_bit,SchurCode.pack_bit,if_neg he,if_neg he] at hj
    exact hj
  exact congrArg BitVec.toFin (Encoding.inj hb)

def initDistanceWord (x y : Cells n w) := join (initVector x) (initVector y)
def initPartial (N : ℕ) (x : Cells n w) (k : ℕ) :=
  amp (initPrefix x k) • ∑ y : initPrefix x k,
    basisPad (arrayWidth n w N) (initDistanceWord x y.val)

theorem initWitness_source (hw : w+w≤N) (x : Cells n w) (i : Fin n)
    (y : initPrefix x i.val) :
    slot (cosetPairLayout i hw) (initWitness x i y) (cosetWordSource N (x i)) =
      basisPad (arrayWidth n w N) (initDistanceWord x y.val) := by
  have hh := cosetPair_slot i hw (fun j => cosetBit (x j)) (fun j => cosetBit (y.val j))
  rw [(y.property i).2 le_rfl,cosetBit_zero,cosetAppendZero] at hh
  exact hh

theorem initWitness_target (hw : w+w≤N) (x : Cells n w) (i : Fin n)
    (y : initPrefix x i.val) (a : cosetChoice (x i)) :
    slot (cosetPairLayout i hw) (initWitness x i y)
      (basisPad N (join (cosetBit (x i)) (cosetBit a.val))) =
    basisPad (arrayWidth n w N) (initDistanceWord x (initAdjoin x i (y,a)).val) := by
  let z := Function.update y.val i a.val
  have hh := cosetPair_slot i hw (fun j => cosetBit (x j)) (fun j => cosetBit (z j))
  have he : cosetPairRest i (fun j => cosetBit (x j)) (fun j => cosetBit (z j)) =
      initWitness x i y := by
    unfold cosetPairRest initWitness
    have ht : (fun j => if j=i then zeros w else cosetBit (z j)) =
        (fun j => if j=i then zeros w else cosetBit (y.val j)) := by
      funext j
      by_cases h : j=i
      · simp only [if_pos h]
      · rw [if_neg h,if_neg h]
        exact congrArg cosetBit (Function.update_of_ne h ..)
    rw [ht]
    rfl
  rw [he,show z i = a.val from Function.update_self ..] at hh
  exact hh

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Partial
section

/-! Algorithm 5.3 needs exactly M live cells of arbitrary digit width w.
The power-of-two array used for Fisher-Yates is too large here. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open NandCompiler (ket join zeros left right join_left join_right)
open scoped Classical
open LabelConversion (Packed)
open BitCircuit (code Encoding)
open ShuffleLift (slot slot_ket)
open Control (place place_length)
open Coset (amp)
variable {n d m N w k q : ℕ} {f g h l : ℕ → ℕ}

theorem initPartial_zero (N : ℕ) (x : Cells n w) :
    initPartial N x 0 = basisPad (arrayWidth n w N) (initVector x) := by
  let : Unique (initPrefix x 0) := ⟨⟨initVacant x 0⟩,fun y =>
    Subtype.ext (funext (fun i => (y.property i).2 (Nat.zero_le _)))⟩
  rw [initPartial,Fintype.sum_unique]
  have h : amp (initPrefix x 0) = 1 := by simp [amp]
  rw [h,one_smul]
  change basisPad _ (join (initVector x) (initVector (fun _ : Fin n => (0 : RoutingRecord.Word w)))) = _
  rw [initVector_zero,cosetAppendZero]

theorem initPartial_source (hw : w+w≤N) (x : Cells n w) (i : Fin n) :
    initPartial N x i.val =
      ∑ y : initPrefix x i.val, (amp (initPrefix x i.val)) •
        slot (cosetPairLayout i hw) (initWitness x i y) (cosetWordSource N (x i)) := by
  rw [initPartial,Finset.smul_sum]
  exact Finset.sum_congr rfl fun y _ => congrArg (_ • ·) (initWitness_source hw x i y).symm

theorem initPartial_target (hw : w+w≤N) (x : Cells n w) (i : Fin n) :
    initPartial N x (i.val+1) =
      ∑ y : initPrefix x i.val, (amp (initPrefix x i.val)) •
        slot (cosetPairLayout i hw) (initWitness x i y) (cosetWordTarget N (x i)) := by
  rw [initPartial,← cosetAmp_eq (initAdjoin x i),Coset.amp_prod,← Equiv.sum_comp (initAdjoin x i),
    Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_smul,cosetWordTarget,map_smul,map_sum]
  simp only [initWitness_target]

theorem initPartial_step (hw : w+w≤N) {U : Circuit N} (hu : CosetDigitAction w q U)
    (x : Cells n w) (i : Fin n) :
    ‖run (place (cosetPairLayout i hw) U) (initPartial N x i.val) -
      initPartial N x (i.val+1)‖ ≤ 1/(q:ℝ) := by
  let : Nonempty (initPrefix x i.val) := ⟨initVacant x i.val⟩
  have ht := CosetPhysical.controlled (cosetPairLayout i hw) (initWitness x i)
    (initWitness_inj x i) U (fun _ => cosetWordSource N (x i))
    (fun _ => cosetWordTarget N (x i)) (1/(q:ℝ)) (by positivity)
    (fun _ => hu (x i)) (fun _ => amp (initPrefix x i.val))
  rw [cosetAmp_norm,mul_one] at ht
  rw [initPartial_source hw x i,initPartial_target hw x i]
  exact ht

theorem tape_run (hn : 0<n) (hw : w+w≤N) {U : Circuit N} (hu : CosetDigitAction w q U)
    (x : Cells n w) (hk : k ≤ n) :
    ‖run (tape hn hw U k) (basisPad (arrayWidth n w N) (initVector x)) -
      initPartial N x k‖ ≤ (k:ℝ) * (1/(q:ℝ)) := by
  induction k with
  | zero =>
    rw [initPartial_zero]
    change ‖basisPad _ (initVector x) - basisPad _ (initVector x)‖ ≤ _
    simp
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have ht := initPartial_step hw hu x i
    rw [tape_next hn hw U i,run_append,Nat.cast_succ,add_mul,one_mul]
    have htri (x y z : Space (arrayWidth n w N)) :
        ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by simpa only [dist_eq_norm] using dist_triangle x y z
    refine (htri _ (run (place (cosetPairLayout i hw) U) (initPartial N x k)) _).trans
      (add_le_add ?_ ht)
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact ih (Nat.le_of_succ_le hk)

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Tape TM
section

/-! Algorithm 5.3 needs exactly M live cells of arbitrary digit width w.
The power-of-two array used for Fisher-Yates is too large here. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model Model.Generation EffectiveLibraryBits A2TM SmallUniform SmallEraseTM
open EffectiveLibraryBinary (nat_sub)
open NandCompiler (ket join zeros left right join_left join_right)
open scoped Classical
open LabelConversion (Packed)
open BitCircuit (code Encoding)
open ShuffleLift (slot slot_ket)
open Control (place place_length)
open Coset (amp)
variable {n d m N w k q : ℕ} {f g h l : ℕ → ℕ}

theorem arrayWidth_fast (hf : Fast f) (hk : Fast l) (hh : Fast h) :
    Fast (fun q => arrayWidth (l q) (f q) (h q)) :=
  nplus (nplus (nprod hk hf) (nprod hk hf)) hh

theorem single_print (hn : ∀ q, 0<l q) {U : ∀ q, Circuit (h q)}
    (hf : Fast f) (hk : Fast l) (hh : Fast h) (hi : Fast g)
    (hw : ∀ q, f q + f q ≤ h q) (hu : Uniform parameters h U) :
    Uniform parameters (fun q => arrayWidth (l q) (f q) (h q))
      (fun q => single (hn q) (hw q) (U q) (g q)) := by
  have hb := binary_k U
  have hl := (TMPlaceCore.fast_unsigned.comp (arrayWidth_fast hf hk hh)).apply (u:=Prod.fst) hb
  have ht := min_binary hi (nat_sub.comp (hk.pair (fast_const 1)))
  have hp := (hf.pair ((nprod hf ht).pair (nprod hk hf))).apply (u:=Prod.fst) hb
  exact uniform_place (u:=fun q => arrayWidth (l q) (f q) (h q))
    (a:=fun q => l q*f q + l q*f q) hu
    (fun q => cosetPairLayout (cell (hn q) (g q)) (hw q))
    (fun q => (f q,f q*(cell (hn q) (g q)).val,l q*f q))
    cosetParallelAddress cosetParallelAddress_fast (fun _ _ => rfl) hl hp

theorem tape_print (hn : ∀ q, 0<l q) {U : ∀ q, Circuit (h q)}
    (hf : Fast f) (hk : Fast l) (hh : Fast h) (hw : ∀ q, f q + f q ≤ h q)
    (hl : ∀ q, 0<(U q).length)
    (hu : Uniform parameters (fun q : ℕ => h q.unpair.1) (fun q => U q.unpair.1)) :
    Uniform parameters (fun q => arrayWidth (l q) (f q) (h q))
      (fun q => tape (hn q) (hw q) (U q) (l q)) := by
  let D := fun q => single (hn q) (hw q) (U q)
  have hm (q : ℕ) : l q ≤ (rows D (fun q => l q) q).length := by
    change l q ≤ (tape (hn q) (hw q) (U q) (l q)).length
    rw [tape_length]
    exact Nat.le_mul_of_pos_right _ (hl q)
  have hb := TMPair.unpair.fst
  exact uniform_range D (arrayWidth_fast hf hk hh) hk hm
    (single_print (fun q => hn q.unpair.1) (hf.comp hb) (hk.comp hb) (hh.comp hb) TMPair.unpair.snd
      (fun q => hw q.unpair.1) hu)

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Digits
section

/-! Identification of every measured-length sector with the desired word tensor.
The products are taken over positions, without enumerating the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.PermutationPreparation
open Model Model.Generation EffectiveLibraryBits SmallUniform SmallEraseTM
open NandCompiler (ket join)
open scoped Classical
open LabelConversion (Packed)
open BitCircuit (code)
open Tableaux (Word)
open InitUniform (w boundDigit value Choices words)
open SchurFront (zeroWord)
variable {M d N q : ℕ} {m g h : ℕ → ℕ}

def fullPrefix (d : ℕ) (k : Fin (M+1)) :
    Choices k d ≃ initPrefix (boundDigit d k) M where
  toFun y := ⟨fun i => (y i).val,fun i => ⟨Finset.mem_Iic.mp (y i).property,fun h => by omega⟩⟩
  invFun y i := ⟨y.val i,Finset.mem_Iic.mpr (y.property i).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def letters (hd : 2≤d) (k : Fin (M+1)) (x : Word k.val d) :=
  code (Packed.mk (zeroWord hd k x))

theorem letters_eq (hd : 2≤d) (k : Fin (M+1)) (x : Word k.val d) :
    initVector (value k x) = letters hd k x := by
  funext p
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin M × Fin (w d) ≃ Fin _).surjective p
  have hv : (value k x i).val = (zeroWord hd k x i).val := by
    by_cases hi : i.val < k.val
    · rw [InitUniform.value_val k x i hi,zeroWord,dif_pos hi]
    · simp [value,zeroWord,hi]
  refine (SchurCode.pack_bit (fun i => cosetBit (value k x i)) i j).trans ?_
  refine Eq.trans ?_ (SchurCode.pack_bit (fun i => code (zeroWord hd k x i)) i j).symm
  rw [fin_numbered (zeroWord hd k x i) j]
  change (value k x i).val.testBit j.val = (zeroWord hd k x i).val.testBit j.val
  rw [hv]

def bounds (d : ℕ) (k : Fin (M+1)) := initVector (boundDigit d k)

theorem partial_words (hd : 2≤d) (k : Fin (M+1)) (N : ℕ) :
    initPartial N (boundDigit d k) M =
      ∑ x : Word k.val d, InitFlag.amplitude k.val d •
        basisPad (arrayWidth M (w d) N) (join (bounds d k) (letters hd k x)) := by
  let E := (words hd k).trans (fullPrefix d k)
  have ha : Coset.amp (initPrefix (boundDigit d k) M) = InitFlag.amplitude k.val d := by
    rw [← cosetAmp_eq E]
    simp [Coset.amp,InitFlag.amplitude,Tableaux.Word]
  rw [initPartial,ha,← Equiv.sum_comp E,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change InitFlag.amplitude k.val d •
    basisPad _ (join (bounds d k) (initVector (value k x))) = _
  rw [letters_eq hd]
  rfl

abbrev digitRoom (M d q : ℕ) := arrayWidth M (w d) (fisherDigitWidth (w d) q)
def digits (hm : 0<M) (d q : ℕ) : Circuit (digitRoom M d q) :=
  tape hm (fisherDigitFit (w d) q) (fisherDigit (w d) q) M

theorem digits_run (hm : 0<M) (hd : 2≤d) (hq : 0<q) (k : Fin (M+1)) :
    ‖run (digits hm d q) (basisPad (digitRoom M d q) (bounds d k)) -
      ∑ x : Word k.val d, InitFlag.amplitude k.val d •
        basisPad (digitRoom M d q) (join (bounds d k) (letters hd k x))‖ ≤
      (M:ℝ)*(1/(q:ℝ)) := by
  have hw : 0<w d := Nat.clog_pos (by decide) hd
  have hu : CosetDigitAction (w d) q (fisherDigit (w d) q) := fisherDigit_run hw hq
  rw [← partial_words hd k (fisherDigitWidth (w d) q)]
  exact tape_run hm (fisherDigitFit (w d) q) hu _ le_rfl

theorem digitRoom_fast (hm : Fast m) (hd : Fast g) (hq : Fast h) :
    Fast (fun j => digitRoom (m j) (g j) (h j)) :=
  arrayWidth_fast (index_fast.comp hd) hm (fisherDigitWidth_fast (index_fast.comp hd) hq)

theorem digits_print (hm : Fast m) (hd : Fast g) (hq : Fast h)
    (hn : ∀ j, 0<m j) (hp : ∀ j, 2≤g j) :
    Uniform parameters (fun j => digitRoom (m j) (g j) (h j))
      (fun j => digits (hn j) (g j) (h j)) := by
  have hw : ∀ j, 0<w (g j) := fun j => Nat.clog_pos (by decide) (hp j)
  have hf : Fast (fun j => w (g j)) := index_fast.comp hd
  have hu := TMPair.unpair.fst
  exact tape_print (U:=fun j => fisherDigit (w (g j)) (h j)) hn hf hm
    (fisherDigitWidth_fast hf hq) (fun _ => fisherDigitFit _ _)
    (fun j => cosetDigit_nonempty (hw j) _)
    (fisherDigit_print (hf.comp hu) (hq.comp hu) (fun j => hw j.unpair.1))

end FourierSchur.PermutationPreparation

end
end
