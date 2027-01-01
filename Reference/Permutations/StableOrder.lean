import Reference.Uniformity.BranchBchRate
import Reference.ExteriorPowers.WireOperations
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.QueryCircuits.QueryCapacityPackBase
set_option Elab.async true

-- Permutation Preparation Init Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem list_pos (hn : 2≤n) : 0<listWidth n := by sorry

theorem width_pos (hn : 2≤n) : 0<W n := by sorry

def readPerm (hn : 2≤n) : BinaryMap (W n) (listWidth n) :=
  ⟨2,firstPair,readImages n n,list_pos hn,firstPair_safe _,readImages_safe le_rfl⟩
def emitPerm (hn : 2≤n) : BinaryMap (listWidth n) (W n) :=
  ⟨2,firstPair,emitImages n n,width_pos hn,firstPair_safe _,emitImages_safe _ _⟩

abbrev full (p : Perm n) := (FourierCode.code n).input ⟨Fin.last n,p⟩

theorem readPerm_run (hn : 2≤n) (p : Perm n) :
    ComputesBits (readPerm hn) (full p) (positions p) := by sorry

theorem emitPerm_run (hn : 2≤n) (p : Perm n) :
    ComputesBits (emitPerm hn) (positions p) (full p) := by sorry

theorem readPerm_print (hf : Fast f) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => readPerm (hn q)) := by sorry

theorem emitPerm_print (hf : Fast f) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => emitPerm (hn q)) := by sorry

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
    ComputesBits (rank hn d) (line x) (positions (Tuple.sort x)) := by sorry

theorem rank_print (hf : Fast f) (hg : Fast g) (hn : ∀ q, 2≤f q) :
    BinaryPrinted (fun q => rank (hn q) (g q)) := by sorry

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ReadyRows (space n d) (bits (n+1)) (bits d) n (destBank n d) (cosetLetters d) := by sorry

def scatter (hn : 2≤n) (hd : 2≤d) : BinaryMap (space n d) (digitLength n d) where
  count := payloadFee n d
  rows := stableRows (space n d) n (bits (n+1)) (bits d) (destBank n d) (cosetLetters d)
  out := interleave (bits d) (stableBank (space n d) n (bits (n+1)) (bits d)
    (destBank n d) (cosetLetters d))
  pos := cosetDigit_pos hn hd
  safe := stable_safe (available n d)
  ready := interleave_safe (stable_ranges (stable_before (available n d))).1

theorem scatter_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) (p : Perm n) :
    ComputesBits (scatter hn hd) (join (line x) (positions p)) (line (Coset.move p x)) := by sorry

theorem act_run (hn : 2≤n) (p r : Perm n) :
    ComputesBits (scatter hn (by omega : 2≤n+1)) (join (positions p) (positions r))
      (positions (p*r⁻¹)) := by sorry

theorem listWidth_fast (hf : Fast f) : Fast (fun j => listWidth (f j)) := by sorry

theorem scatter_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => scatter (hn j) (hd j)) := by sorry

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Reconstruct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ComputesBits (forward hn hd) (old x p) (new x p) := by sorry

theorem recover_perm (x : Word n d) (p : Perm n) (hx : Function.Injective x) :
    Tuple.sort (Coset.move p x) * (Tuple.sort x)⁻¹ = p := by sorry

def backward (hn : 2≤n) (hd : 2≤d) : BinaryMap (both n d) (bundle n d) :=
  let X := BinaryMap.snd (digitLength n d) (cosetDigit_pos hn hd)
  let Y := BinaryMap.fst (cosetDigit_pos hn hd) (digitLength n d)
  let K := ((rank hn d).comp Y).pair ((rank hn d).comp X)
  X.pair ((emitPerm hn).comp ((scatter hn (by omega : 2≤n+1)).comp K))

theorem backward_run (hn : 2≤n) (hd : 2≤d) (x : Word n d) (p : Perm n) (hi : Function.Injective x) :
    ComputesBits (backward hn hd) (new x p) (old x p) := by sorry

theorem bundle_fast (hf : Fast f) (hg : Fast g) : Fast (fun j => bundle (f j) (g j)) := by sorry

theorem both_fast (hf : Fast f) (hg : Fast g) : Fast (fun j => both (f j) (g j)) := by sorry

theorem forward_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => forward (hn j) (hd j)) := by sorry

theorem backward_print (hf : Fast f) (hg : Fast g) (hn : ∀ j, 2≤f j) (hd : ∀ j, 2≤g j) :
    BinaryPrinted (fun j => backward (hn j) (hd j)) := by sorry

end FourierSchur.PermutationPreparation.Order

end
end

-- Permutation Preparation Init Tape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cell_eq (hn : 0<n) (i : Fin (n)) : cell hn i.val = i := by sorry

def single (hn : 0<n) (hw : w+w≤N) (U : Circuit N) (i : ℕ) : Circuit (arrayWidth n w N) :=
  place (cosetPairLayout (cell hn i) hw) U
def tape (hn : 0<n) (hw : w+w≤N) (U : Circuit N) (k : ℕ) : Circuit (arrayWidth n w N) :=
  rowRange (single hn hw U) k

theorem tape_next (hn : 0<n) (hw : w+w≤N) (U : Circuit N) (i : Fin (n)) :
    tape hn hw U (i.val+1) = tape hn hw U i.val ++ place (cosetPairLayout i hw) U := by sorry

theorem tape_length (hn : 0<n) (hw : w+w≤N) (U : Circuit N) (k : ℕ) :
    (tape hn hw U k).length = k*U.length := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Choices
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    initVector (fun _ : Fin n => (0 : RoutingRecord.Word w)) = zeros (n*w) := by sorry

def initWitness (x : Cells n w) (i : Fin n) (y : initPrefix x i.val) :=
  cosetPairRest i (fun j => cosetBit (x j)) (fun j => cosetBit (y.val j))

theorem initWitness_inj (x : Cells n w) (i : Fin n) :
    Function.Injective (initWitness x i) := by sorry

def initDistanceWord (x y : Cells n w) := join (initVector x) (initVector y)
def initPartial (N : ℕ) (x : Cells n w) (k : ℕ) :=
  amp (initPrefix x k) • ∑ y : initPrefix x k,
    basisPad (arrayWidth n w N) (initDistanceWord x y.val)

theorem initWitness_source (hw : w+w≤N) (x : Cells n w) (i : Fin n)
    (y : initPrefix x i.val) :
    slot (cosetPairLayout i hw) (initWitness x i y) (cosetWordSource N (x i)) =
      basisPad (arrayWidth n w N) (initDistanceWord x y.val) := by sorry

theorem initWitness_target (hw : w+w≤N) (x : Cells n w) (i : Fin n)
    (y : initPrefix x i.val) (a : cosetChoice (x i)) :
    slot (cosetPairLayout i hw) (initWitness x i y)
      (basisPad N (join (cosetBit (x i)) (cosetBit a.val))) =
    basisPad (arrayWidth n w N) (initDistanceWord x (initAdjoin x i (y,a)).val) := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Partial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    initPartial N x 0 = basisPad (arrayWidth n w N) (initVector x) := by sorry

theorem initPartial_source (hw : w+w≤N) (x : Cells n w) (i : Fin n) :
    initPartial N x i.val =
      ∑ y : initPrefix x i.val, (amp (initPrefix x i.val)) •
        slot (cosetPairLayout i hw) (initWitness x i y) (cosetWordSource N (x i)) := by sorry

theorem initPartial_target (hw : w+w≤N) (x : Cells n w) (i : Fin n) :
    initPartial N x (i.val+1) =
      ∑ y : initPrefix x i.val, (amp (initPrefix x i.val)) •
        slot (cosetPairLayout i hw) (initWitness x i y) (cosetWordTarget N (x i)) := by sorry

theorem initPartial_step (hw : w+w≤N) {U : Circuit N} (hu : CosetDigitAction w q U)
    (x : Cells n w) (i : Fin n) :
    ‖run (place (cosetPairLayout i hw) U) (initPartial N x i.val) -
      initPartial N x (i.val+1)‖ ≤ 1/(q:ℝ) := by sorry

theorem tape_run (hn : 0<n) (hw : w+w≤N) {U : Circuit N} (hu : CosetDigitAction w q U)
    (x : Cells n w) (hk : k ≤ n) :
    ‖run (tape hn hw U k) (basisPad (arrayWidth n w N) (initVector x)) -
      initPartial N x k‖ ≤ (k:ℝ) * (1/(q:ℝ)) := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Tape TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun q => arrayWidth (l q) (f q) (h q)) := by sorry

theorem single_print (hn : ∀ q, 0<l q) {U : ∀ q, Circuit (h q)}
    (hf : Fast f) (hk : Fast l) (hh : Fast h) (hi : Fast g)
    (hw : ∀ q, f q + f q ≤ h q) (hu : Uniform parameters h U) :
    Uniform parameters (fun q => arrayWidth (l q) (f q) (h q))
      (fun q => single (hn q) (hw q) (U q) (g q)) := by sorry

theorem tape_print (hn : ∀ q, 0<l q) {U : ∀ q, Circuit (h q)}
    (hf : Fast f) (hk : Fast l) (hh : Fast h) (hw : ∀ q, f q + f q ≤ h q)
    (hl : ∀ q, 0<(U q).length)
    (hu : Uniform parameters (fun q : ℕ => h q.unpair.1) (fun q => U q.unpair.1)) :
    Uniform parameters (fun q => arrayWidth (l q) (f q) (h q))
      (fun q => tape (hn q) (hw q) (U q) (l q)) := by sorry

end FourierSchur.PermutationPreparation

end
end

-- Permutation Preparation Init Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    initVector (value k x) = letters hd k x := by sorry

def bounds (d : ℕ) (k : Fin (M+1)) := initVector (boundDigit d k)

theorem partial_words (hd : 2≤d) (k : Fin (M+1)) (N : ℕ) :
    initPartial N (boundDigit d k) M =
      ∑ x : Word k.val d, InitFlag.amplitude k.val d •
        basisPad (arrayWidth M (w d) N) (join (bounds d k) (letters hd k x)) := by sorry

abbrev digitRoom (M d q : ℕ) := arrayWidth M (w d) (fisherDigitWidth (w d) q)
def digits (hm : 0<M) (d q : ℕ) : Circuit (digitRoom M d q) :=
  tape hm (fisherDigitFit (w d) q) (fisherDigit (w d) q) M

theorem digits_run (hm : 0<M) (hd : 2≤d) (hq : 0<q) (k : Fin (M+1)) :
    ‖run (digits hm d q) (basisPad (digitRoom M d q) (bounds d k)) -
      ∑ x : Word k.val d, InitFlag.amplitude k.val d •
        basisPad (digitRoom M d q) (join (bounds d k) (letters hd k x))‖ ≤
      (M:ℝ)*(1/(q:ℝ)) := by sorry

theorem digitRoom_fast (hm : Fast m) (hd : Fast g) (hq : Fast h) :
    Fast (fun j => digitRoom (m j) (g j) (h j)) := by sorry

theorem digits_print (hm : Fast m) (hd : Fast g) (hq : Fast h)
    (hn : ∀ j, 0<m j) (hp : ∀ j, 2≤g j) :
    Uniform parameters (fun j => digitRoom (m j) (g j) (h j))
      (fun j => digits (hn j) (g j) (h j)) := by sorry

end FourierSchur.PermutationPreparation

end
end
