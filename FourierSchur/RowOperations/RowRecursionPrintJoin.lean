import FourierSchur.CircuitPrimitives.PermutationNetworkPair
import FourierSchur.Interactions.NextTracePlan
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.Interactions.SharePulse
import FourierSchur.RowOperations.RowRecursionSplitLength
import FourierSchur.Interactions.LinkPlan
import FourierSchur.Uniformity.RankTM
import FourierSchur.Uniformity.Program
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Interactions.NextBandFinish
import FourierSchur.Recursion.RecursionNodeBatch
import FourierSchur.AlphabetCircuits.GridRequestTM

-- Row Recursion Print Join
section

/-! Stable sorting with explicit tags from the original sparse word.
The second sort inverts the stable permutation by its recorded positions. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open SmallUniform AppendRoute
variable {M n a b : ℕ} {X Y : DataBank} {v : ℕ → Bool}

abbrev digitWidth (M : ℕ) := bits (2*M)
def bank (v : ℕ → Bool) (X : DataBank) (x : Reg M) :=
  ∀ i : Fin M, Encodes v (digitWidth M) (X i.val) (x i).val

def cells (x y : Reg M) : RoutingRecord.Data (digitWidth M) (digitWidth M) M :=
  fun i => (⟨(x i).val,(x i).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩,
    ⟨(y i).val,(y i).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩)

def restore (σ : Equiv.Perm (Fin M)) (y : Reg M) :
    RoutingRecord.Data (bits M) (digitWidth M) M :=
  fun i => (⟨(σ i).val,(σ i).isLt.trans_le ((Nat.le_succ _).trans
    (Nat.le_pow_clog (by decide) _))⟩,
    ⟨(y i).val,(y i).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩)

theorem permute {x y : Reg M} (hx : bank v X x) (hy : bank v Y y)
    (h : Runs n (stableCost M (digitWidth M) (digitWidth M))
      (stableRows n M (digitWidth M) (digitWidth M) X Y) v) :
    let Z := stableBank n M (digitWidth M) (digitWidth M) X Y
    bank v Z (y ∘ Tuple.sort x) ∧
      ∀ i : Fin M, Encodes v (bits M) (placeBank (digitWidth M) Z i.val) ((Tuple.sort x) i).val := by
  have hr : RecordInputs v (cells x y) X Y := fun i => ⟨hx i,hy i⟩
  obtain ⟨σ,_,he,ho,hf⟩ := stable_output hr h
  have hs : σ = Tuple.sort x := by
    refine Tuple.eq_sort_iff.mpr ⟨fun {i j} hij => ho i j hij,?_⟩
    intro i j hij hxy
    exact lt_of_le_of_ne (hf i j hij.le (Fin.ext (congrArg (Fin.val (n:=2*M+1)) hxy)))
      (σ.injective.ne hij.ne)
  subst σ
  exact ⟨fun i => (he i).1,fun i => (he i).2.1⟩

theorem recover_order {y : Reg M} (σ : Equiv.Perm (Fin M))
    (hx : ∀ i : Fin M, Encodes v (bits M) (X i.val) (σ i).val) (hy : bank v Y y)
    (h : Runs n (stableCost M (bits M) (digitWidth M))
      (stableRows n M (bits M) (digitWidth M) X Y) v) :
    bank v (stableBank n M (bits M) (digitWidth M) X Y) (y ∘ σ.symm) := by
  have hr : RecordInputs v (restore σ y) X Y := fun i => ⟨hx i,hy i⟩
  obtain ⟨τ,_,he,ho,_⟩ := stable_output hr h
  have hm : Monotone (τ.trans σ) := fun i j hij => ho i j hij
  intro i
  have ht : τ i = σ.symm i := σ.eq_symm_apply.mpr (perm_ident _ hm i)
  rw [Function.comp_apply,← ht]
  exact (he i).1

theorem bank_extend (h : Available n M b Y) (hn : n ≤ a) : Available a M b Y :=
  fun i hi => (h i hi).weaken hn

theorem values_before (h : ReadyRows n a b M X Y) :
    Available (n+stableCost M a b) M b (stableBank n M a b X Y) := by
  intro i hi j hj
  exact stable_before h i hi j (by unfold packedSize; omega)

theorem positions_before (h : ReadyRows n a b M X Y) :
    Available (n+stableCost M a b) M (bits M) (placeBank b (stableBank n M a b X Y)) := by
  intro i hi j hj
  exact stable_before h i hi (b+j) (by unfold packedSize; change j < SmallValid.bits (M+1) at hj; omega)

end FourierSchur.RowRecursionPrint.Split

/-! A bank of independent strict comparisons and conditional digit moves.
The original digit positions stay readable throughout the chronological scan. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open Model SmallUniform AppendRoute EffectiveLibraryBits A2TM
variable {M n w : ℕ} {A B X Y : DataBank} {v : ℕ → Bool}
variable {a b x y : Reg M}

def chooseDigit (n w : ℕ) (a b x y : ℕ → ℕ) :=
  concatAt (1+7*w) (compareRows n a b) (moveRows (n+(1+7*w)) (n+7*w) x y)
def mux (n w : ℕ) (A B X Y : DataBank) :=
  tile (countPair w) fun i => chooseDigit (n+countPair w*i) w (A i) (B i) (X i) (Y i)
def picked (n w : ℕ) : DataBank :=
  fun i => pairResult (n+countPair w*i) w
def muxCost (M : ℕ) := countPair (digitWidth M)*M
def fixed (n d : ℕ) : DataBank := fun _ => fixedWord n d

theorem fixed_safe (n d M : ℕ) :
    Available (n+2) M (digitWidth M) (fixed n d) :=
  fun _ _ => fixedWord_safe n d _

theorem fixed_bank (hz : FixedPair v n) (d : Digit M) :
    bank v (fixed n d.val) (fun _ => d) :=
  fun _ => fixedWord_run hz _ _

theorem mux_safe (ha : Available n M w A) (hb : Available n M w B)
    (hx : Available n M w X) (hy : Available n M w Y) :
    Live n (countPair w*M) (mux n w A B X Y) := by
  apply tile_safe
  intro i hi
  have h := Nat.le_add_right n (countPair w*i)
  have e := h.trans (Nat.le_add_right _ (1+7*w))
  exact concat_safe (compare_safe ((ha i hi).weaken h) ((hb i hi).weaken h))
    (move_safe ((hx i hi).weaken e) ((hy i hi).weaken e) (by omega))

theorem picked_before (n M : ℕ) :
    Available (n+muxCost M) M (digitWidth M) (picked n (digitWidth M)) := by
  intro i hi
  apply (pair_before _ _).weaken
  unfold muxCost
  rw [Nat.add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

theorem fits (x : Digit M) : x.val < 2^digitWidth M :=
  x.isLt.trans_le (Nat.le_pow_clog (by decide) _)

theorem mux_run (ha : bank v A a) (hb : bank v B b)
    (hx : bank v X x) (hy : bank v Y y)
    (hr : Runs n (muxCost M) (mux n (digitWidth M) A B X Y) v) :
    bank v (picked n (digitWidth M)) (fun i => if a i < b i then x i else y i) := by
  intro i
  obtain ⟨hc,hm⟩ := concat_run (tile_run hr i.val i.isLt)
  have he := compare_result hc (ha i) (hb i) (fits _) (fits _)
  have hu := move_result hm (hx i) (hy i)
  simp only [he,decide_eq_true_eq] at hu
  change Encodes _ _ _ (if a i < b i then (x i).val else (y i).val) at hu
  dsimp only
  by_cases h : a i < b i
  · rw [if_pos h] at hu ⊢
    exact hu
  · rw [if_neg h] at hu ⊢
    exact hu

section
variable {m l e : ℕ → ℕ} {U V W Z : ℕ → DataBank}
theorem digitWidth_fast (hm : Fast m) : Fast (fun q => digitWidth (m q)) :=
  bits_fast (nprod (fast_const 2) hm)

theorem muxCost_fast (hm : Fast m) : Fast (fun q => muxCost (m q)) :=
  nprod (countPair_fast (digitWidth_fast hm)) hm

theorem fixed_fast (hl : Fast l) (he : Fast e) : BinaryBank (fun q => fixed (l q) (e q)) :=
  fun {_} _ => fixedWord_fast hl he

theorem picked_fast (hl : Fast l) (he : Fast e) :
    BinaryBank (fun q => picked (l q) (e q)) :=
  fun {_} hi => pairResult_fast (nplus hl (nprod (countPair_fast he) hi)) he

theorem mux_fast (hl : Fast l) (he : Fast e) (hu : BinaryBank U) (hv : BinaryBank V)
    (hw : BinaryBank W) (hz : BinaryBank Z) :
    TableRows (fun q => mux (l q) (e q) (U q) (V q) (W q) (Z q)) := by
  intro i hi
  apply tile_fast (countPair_fast he) hi
  intro j k hj hk
  have hb := nplus hl (nprod (countPair_fast he) hj)
  have hh := nprod (fast_const 7) he
  have hf := nplus (fast_const 1) hh
  exact concat_fast hf (fun {_} ht => compare_fast hb (hu hj) (hv hj) ht)
    (fun {_} ht => move_fast (nplus hb hf) (nplus hb hh) (hw hj) (hz hj) ht) hk
end

end FourierSchur.RowRecursionPrint.Split

/-! Stable split of a padded path. Small digits are compacted in their
original order. The complementary mask remains in its original positions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open Model SmallUniform AppendRoute
open BitCircuit (code)
open LabelConversion (Packed)
open NandCompiler (ket join)
variable {M n : ℕ} {v : ℕ → Bool} {X : DataBank}

def span (M : ℕ) := M*digitWidth M
def word (x : Reg M) : Bits (span M) := code (⟨x⟩ : Packed M (Digit M))
def wires (M : ℕ) := wordAt 0 (digitWidth M)
def wordCost (M : ℕ) := stableCost M (digitWidth M) (digitWidth M)
def posCost (M : ℕ) := stableCost M (bits M) (digitWidth M)
def fee (M : ℕ) := 2+(muxCost M+(muxCost M+(wordCost M+posCost M)))
def latch (M : ℕ) := span M+2
def headBase (M : ℕ) := latch M+muxCost M
def sortBase (M : ℕ) := headBase M+muxCost M
def low (M : ℕ) := picked (latch M) (digitWidth M)
def high (M : ℕ) := picked (headBase M) (digitWidth M)
def compacted (M : ℕ) :=
  stableBank (sortBase M) M (digitWidth M) (digitWidth M) (low M) (high M)
def ops (M d : ℕ) :=
  concatAt 2 firstPair (concatAt (muxCost M)
    (mux (latch M) (digitWidth M) (fixed (span M) d) (wires M)
      (wires M) (fixed (span M) 0))
    (concatAt (muxCost M)
      (mux (headBase M) (digitWidth M) (fixed (span M) d) (wires M)
        (fixed (span M) 0) (wires M))
      (concatAt (wordCost M)
        (stableRows (sortBase M) M (digitWidth M) (digitWidth M) (low M) (high M))
        (fun _ => fixedStep false))))

theorem pad (n t : ℕ) : Live n t (fun _ => fixedStep false) := by
  intro i _
  simp [fixedStep,permitted]

theorem wires_safe (M : ℕ) : Available (span M) M (digitWidth M) (wires M) := by
  simpa only [Nat.zero_add,span,wires] using wordAt_before 0 M (digitWidth M)

theorem ready (M : ℕ) :
    ReadyRows (sortBase M) (digitWidth M) (digitWidth M) M (low M) (high M) :=
  ⟨bank_extend (picked_before _ M) (Nat.le_add_right _ _), picked_before _ M⟩

theorem ops_safe (M d : ℕ) : Live (span M) (fee M) (ops M d) := by
  have hx := bank_extend (wires_safe M) (Nat.le_add_right _ 2)
  have h₁ := fixed_safe (span M) d M
  have h₀ := fixed_safe (span M) 0 M
  have he := Nat.le_add_right (span M+2) (muxCost M)
  exact concat_safe (firstPair_safe _)
    (concat_safe (mux_safe h₁ hx hx h₀)
      (concat_safe (mux_safe (bank_extend h₁ he) (bank_extend hx he)
        (bank_extend h₀ he) (bank_extend hx he))
        (concat_safe (stable_safe (ready M)) (pad _ _))))

theorem taps_safe (M : ℕ) :
    Accepts (span M+fee M) (span M+span M)
      (joinAt (span M) (interleave (digitWidth M) (low M))
        (interleave (digitWidth M) (compacted M))) := by
  have hb : sortBase M+wordCost M ≤ span M+fee M := by
    unfold sortBase headBase latch fee
    omega
  exact join_safe
    ((interleave_safe (ready M).1).weaken ((Nat.le_add_right _ _).trans hb))
    ((interleave_safe (values_before (ready M))).weaken hb)

def forward (M d : ℕ) : WireRule (span M) (span M+span M) (fee M) where
  rows := ops M d
  taps := joinAt (span M) (interleave (digitWidth M) (low M))
    (interleave (digitWidth M) (compacted M))
  live := ops_safe M d
  before := taps_safe M

theorem read_word (x : Reg M) (h : AtBits v n (word x)) :
    bank v (wordAt n (digitWidth M)) x := by
  intro i j hj
  let p : Fin (digitWidth M) := ⟨j,hj⟩
  have e := h (finProdFinEquiv (i,p))
  change v (n+(j+digitWidth M*i.val)) = _ at e
  rw [wordAt,show n+digitWidth M*i.val+j=n+(j+digitWidth M*i.val) by omega,e]
  exact (SchurCode.pack_bit (fun k => code (x k)) i p).trans (fin_numbered (x i) p)

theorem write_word {x : Reg M} (hx : bank v X x) :
    Reads v (interleave (digitWidth M) X) (word x) :=
  reads_packed (x:=⟨x⟩) (fun i => (reads_word (fin_numbered (x i))).mpr (hx i))

theorem forward_run (u : Digit M) (x : Reg M) :
    (forward M u.val).Maps (word x) (join (word (bottom u x)) (word (recover u x))) := by
  intro v hv hr
  have hx := read_word x hv
  obtain ⟨ha,hr⟩ := concat_run hr
  obtain ⟨hb,hr⟩ := concat_run hr
  obtain ⟨hc,hr⟩ := concat_run hr
  obtain ⟨he,_⟩ := concat_run hr
  have h₀ := fixed_bank (firstPair_run ha) (0 : Digit M)
  have h₁ := fixed_bank (firstPair_run ha) u
  have hL : bank v (low M) (bottom u x) := mux_run h₁ hx hx h₀ hb
  have hH : bank v (high M) (middle u x) := mux_run h₁ hx h₀ hx hc
  have hR : bank v (compacted M) (recover u x) := (permute hL hH he).1
  exact (write_word hL).joined (write_word hR)

end FourierSchur.RowRecursionPrint.Split

/-! Reverse the compaction on valid sparse masks. Sorting first on the
mask and then on its position tags gives exactly the inverse stable order. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open Model SmallUniform AppendRoute
open NandCompiler (ket join)
open RowRecursionSplit (marks compact whole aligned)
variable {M k r d m : ℕ}

def length (M : ℕ) := span M+span M
def tail (M : ℕ) := wordAt (span M) (digitWidth M)
def beginAt (M : ℕ) := length M+2
def nextAt (M : ℕ) := beginAt M+wordCost M
def pickAt (M : ℕ) := nextAt M+posCost M
def positions (M : ℕ) := placeBank (digitWidth M)
  (stableBank (beginAt M) M (digitWidth M) (digitWidth M) (wires M) (wires M))
def restored (M : ℕ) :=
  stableBank (nextAt M) M (bits M) (digitWidth M) (positions M) (tail M)
def combined (M : ℕ) := picked (pickAt M) (digitWidth M)
def rejoin (M : ℕ) :=
  concatAt 2 firstPair
    (concatAt (wordCost M)
      (stableRows (beginAt M) M (digitWidth M) (digitWidth M) (wires M) (wires M))
      (concatAt (posCost M)
        (stableRows (nextAt M) M (bits M) (digitWidth M) (positions M) (tail M))
        (concatAt (muxCost M)
          (mux (pickAt M) (digitWidth M) (fixed (length M) 0) (wires M)
            (wires M) (restored M)) (fun _ => fixedStep false))))

theorem reverse_fee (M : ℕ) :
    fee M = 2+(wordCost M+(posCost M+(muxCost M+muxCost M))) := by
  unfold fee
  omega

theorem initial_ready (M : ℕ) :
    ReadyRows (beginAt M) (digitWidth M) (digitWidth M) M (wires M) (wires M) := by
  have h := bank_extend (wires_safe M) (show span M ≤ beginAt M by unfold beginAt length; omega)
  exact ⟨h,h⟩

theorem second_ready (M : ℕ) :
    ReadyRows (nextAt M) (bits M) (digitWidth M) M (positions M) (tail M) :=
  ⟨positions_before (initial_ready M),bank_extend (wordAt_before (span M) M (digitWidth M))
    (show span M+span M ≤ nextAt M by unfold nextAt beginAt length; omega)⟩

theorem rejoin_safe (M : ℕ) : Live (length M) (fee M) (rejoin M) := by
  rw [reverse_fee]
  have h := bank_extend (wires_safe M)
    (show span M ≤ pickAt M by unfold pickAt nextAt beginAt length; omega)
  have h₀ := bank_extend (fixed_safe (length M) 0 M)
    (show length M+2 ≤ pickAt M by unfold pickAt nextAt beginAt; omega)
  exact concat_safe (firstPair_safe _)
    (concat_safe (stable_safe (initial_ready M))
      (concat_safe (stable_safe (second_ready M))
        (concat_safe (mux_safe h₀ h h (values_before (second_ready M))) (pad _ _))))

def backward (M : ℕ) : WireRule (length M) (span M) (fee M) where
  rows := rejoin M
  taps := interleave (digitWidth M) (combined M)
  live := rejoin_safe M
  before := (interleave_safe (picked_before (pickAt M) M)).weaken
    (by unfold pickAt nextAt beginAt fee; omega)

theorem backward_run (x y : Reg M) :
    (backward M).Maps (join (word x) (word y)) (word (put y x)) := by
  intro v hv hr
  change Runs (length M) (fee M) (rejoin M) v at hr
  rw [reverse_fee] at hr
  obtain ⟨hx,hy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hy
  have hl : bank v (wires M) x := read_word x hx
  have hh : bank v (tail M) y := read_word y hy
  obtain ⟨ha,hr⟩ := concat_run hr
  obtain ⟨hb,hr⟩ := concat_run hr
  obtain ⟨hc,hr⟩ := concat_run hr
  obtain ⟨he,_⟩ := concat_run hr
  have hp := (permute hl hl hb).2
  have hu : bank v (restored M) (y ∘ (Tuple.sort x).symm) :=
    recover_order (Tuple.sort x) hp hh hc
  have hf : bank v (combined M) (put y x) :=
    mux_run (fixed_bank (firstPair_run ha) (0 : Digit M)) hl hl hu he
  exact write_word hf

def room (M : ℕ) := span M+length M+fee M+1

theorem pos (hm : 1 ≤ M) : 0 < span M :=
  Nat.mul_pos hm (Nat.clog_pos (by decide) (by omega))
theorem pos₂ (hm : 1 ≤ M) : 0 < length M := (pos hm).trans_le (Nat.le_add_right _ _)
theorem left (M : ℕ) : span M ≤ room M := by unfold room; omega
theorem right (M : ℕ) : length M ≤ room M := by unfold room; omega

def gates (hm : 1 ≤ M) (d : ℕ) : Circuit (room M) :=
  wireBridge (forward M d) (backward M) (pos hm) (pos₂ hm) (Nat.lt_succ_self _)

theorem silent (hm : 1 ≤ M) (d : ℕ) : quiet (gates hm d) :=
  quiet_wireBridge (forward M d) (backward M) (pos hm) (pos₂ hm) (Nat.lt_succ_self _)

theorem cost (hm : 1 ≤ M) (d : ℕ) :
    1 ≤ (gates hm d).length ∧ (gates hm d).length ≤ 24*fee M+span M+2*length M :=
  wireBridge_fee (forward M d) (backward M) (pos hm) (pos₂ hm) (Nat.lt_succ_self _)

theorem aligned_run (hm : 1 ≤ M) {u : Digit M} {x y z : Reg M} (h : Aligned u y x z) :
    run (gates hm u.val) (ReachPad (left M) (ket (word z))) =
      ReachPad (right M) (ket (join (word x) (word y))) := by
  apply wireBridge_run (r:=forward M u.val) (s:=backward M) (pos hm) (pos₂ hm)
    (Nat.lt_succ_self _) (left M) (right M)
  · simpa only [h.bottom_eq,h.recover_eq] using forward_run u z
  · rw [← h.put_eq]
    exact backward_run x y

theorem split_word (hm : 1 ≤ M) (hk : k ≤ M) (hd : r+d ≤ 2*M)
    (a : AlphabetMask.Mask k r m) (x : Tableaux.Word m d) :
    let i := ReachPad (left M) (ket (word (whole M a x)))
    let o := ReachPad (right M) (ket (join (word (marks M d a)) (word (compact M x))))
    run (gates hm d) i = o ∧ run (dagger (gates hm d)) o = i := by
  intro i o
  have he : run (gates hm d) i = o := by
    have h := aligned_run hm (aligned a x hk hd)
    rw [digit_val (by omega)] at h
    exact h
  exact ⟨he,by rw [run_dagger,← he,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.RowRecursionPrint.Split

end
end
end
end
end

-- Row Recursion Print Mux
section

/-! The two physical length fields can be resized independently of the
letter wires. The original ordering of every payload bit is preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (ket join)
variable {p s w e n a : ℕ}

def span (p s w : ℕ) := p+(w+s+(w+s))
def header (w u : ℕ) (x : Bits s) := join (fun i : Fin w => u.testBit i.val) x
def pair (w : ℕ) (t : Bits p) (u j : ℕ) (x y : Bits s) : Bits (span p s w) :=
  join t (join (header w u x) (header w j y))

def field (n a w e : ℕ) :=
  joinAt e (zeroHigh n w (fun j => a+j)) (fun j => a+w+j)

theorem field_safe (h : a+w+s ≤ n) (e : ℕ) : Accepts (n+2) (e+s) (field n a w e) :=
  join_safe (zeroHigh_safe (by omega) ((seq_at a w).weaken (by omega)) e)
    ((seq_at (a+w) s).weaken (by omega))

theorem field_run {v : ℕ → Bool} {x : Bits s} {u : ℕ}
    (hu : u < 2^w) (hz : FixedPair v n) (hx : AtBits v a (header w u x)) (e : ℕ) :
    Reads v (field n a w e) (header e u x) := by
  obtain ⟨hh,hx⟩ := at_join.mp hx
  have ht : Encodes v w (fun j => a+j) u := fun j hj => hh ⟨j,hj⟩
  have he := zeroHigh_nat hu hz ht e
  exact Reads.joined (x:=fun i : Fin e => u.testBit i.val)
    (fun i => he i.val i.isLt) (reads_at hx)

def directed (p s w e : ℕ) : WireRule (span p s w) (span p s e) 2 where
  rows := firstPair
  taps := joinAt p id (joinAt (e+s)
    (field (span p s w) p w e) (field (span p s w) (p+(w+s)) w e))
  live := firstPair_safe _
  before := join_safe ((seq_safe p).weaken (by unfold span; omega))
    (join_safe (field_safe (by unfold span; omega) _) (field_safe (by unfold span; omega) _))

theorem map_pair (e : ℕ) (t : Bits p) (x y : Bits s) {u j : ℕ}
    (hu : u < 2^w) (hj : j < 2^w) :
    (directed p s w e).Maps (pair w t u j x y) (pair e t u j x y) := by
  intro v hv hr
  obtain ⟨ht,hxy⟩ := at_join.mp hv
  rw [Nat.zero_add] at hxy
  obtain ⟨hx,hy⟩ := at_join.mp hxy
  have hz := firstPair_run hr
  exact (reads_seq ht).joined ((field_run hu hz hx e).joined (field_run hj hz hy e))

def bank (p s w e : ℕ) := span p s w + span p s e + 2 + 1
def circuit (hp : 0<p) (s w e : ℕ) : Circuit (bank p s w e) :=
  wireBridge (directed p s w e) (directed p s e w)
    (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _)) (Nat.lt_succ_self _)

theorem silent (hp : 0<p) (s w e : ℕ) : quiet (circuit hp s w e) :=
  quiet_wireBridge (directed p s w e) (directed p s e w)
    (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _)) (Nat.lt_succ_self _)

theorem cost (hp : 0<p) (s w e : ℕ) :
    (circuit hp s w e).length ≤ 48+span p s w+2*span p s e :=
  (wireBridge_fee (directed p s w e) (directed p s e w)
    (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _)) (Nat.lt_succ_self _)).2

theorem left (p s w e : ℕ) : span p s w ≤ bank p s w e := by unfold bank; omega
theorem right (p s w e : ℕ) : span p s e ≤ bank p s w e := by unfold bank; omega

theorem action (hp : 0<p) (t : Bits p) (x y : Bits s) {u j : ℕ}
    (hu : u < 2^w) (hj : j < 2^w) (hu' : u < 2^e) (hj' : j < 2^e) :
    run (circuit hp s w e) (ReachPad (left p s w e) (ket (pair w t u j x y))) =
      ReachPad (right p s w e) (ket (pair e t u j x y)) :=
  wireBridge_run (hp.trans_le (Nat.le_add_right _ _)) (hp.trans_le (Nat.le_add_right _ _))
    (Nat.lt_succ_self _) (left p s w e) (right p s w e)
    (map_pair e t x y hu hj) (map_pair w t x y hu' hj')

section
variable {l d b f g : ℕ → ℕ}
theorem span_fast (hl : Fast l) (hd : Fast d) (hb : Fast b) :
    Fast (fun q => span (l q) (d q) (b q)) :=
  nplus hl (nplus (nplus hb hd) (nplus hb hd))
theorem bank_fast (hl : Fast l) (hd : Fast d) (hb : Fast b) (hf : Fast f) :
    Fast (fun q => bank (l q) (d q) (b q) (f q)) :=
  nplus (nplus (nplus (span_fast hl hd hb) (span_fast hl hd hf)) (fast_const 2)) (fast_const 1)

theorem field_fast (hl : Fast l) (hg : Fast g) (hb : Fast b) (hf : Fast f) :
    TableBits (fun q => field (l q) (g q) (b q) (f q)) :=
  joinAt_fast hf (zeroHigh_fast hl hb (S:=fun q j => g q+j) (fun {_} hj => nplus hg hj))
    (B:=fun q j => g q+b q+j) (fun {_} hj => nplus (nplus hg hb) hj)

theorem directed_print (hl : Fast l) (hd : Fast d) (hb : Fast b) (hf : Fast f) :
    WireRule.Printed (fun q => directed (l q) (d q) (b q) (f q)) := by
  have hp := hl.comp TMPair.unpair.fst
  have hw := hb.comp TMPair.unpair.fst
  have he := hf.comp TMPair.unpair.fst
  have hs := hd.comp TMPair.unpair.fst
  have hn := span_fast hp hs hw
  exact ⟨firstPair_fast,joinAt_fast hp (A:=fun _ => id) (fun {_} hj => hj)
    (joinAt_fast (nplus he hs) (field_fast hn hp hw he)
      (field_fast hn (nplus hp (nplus hw hs)) hw he))⟩

theorem print (hl : Fast l) (hd : Fast d) (hb : Fast b) (hf : Fast f) (hp : ∀ q, 0<l q) :
    Uniform parameters (fun q => bank (l q) (d q) (b q) (f q))
      (fun q => circuit (hp q) (d q) (b q) (f q)) :=
  wireBridge_print (span_fast hl hd hb) (span_fast hl hd hf) (fast_const 2)
    (bank_fast hl hd hb hf) (directed_print hl hd hb hf) (directed_print hl hd hf hb)
    (fun q => (hp q).trans_le (Nat.le_add_right _ _))
    (fun q => (hp q).trans_le (Nat.le_add_right _ _)) (fun _ => Nat.lt_succ_self _)
end

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Row Recursion Print Product
section

/-! Parallel execution in two adjacent work banks with exact binary printing. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5300
noncomputable section
namespace FourierSchur.RowRecursionPrint
open Model Model.Generation Control ShuffleLift EffectiveLibraryBits A2TM
open SmallUniform SmallEraseTM
open SchurControl (carry)
open NandCompiler (ket join)
open TMPlaceCore (fast_unsigned)
variable {n m N : ℕ}

def padBits (_h : n ≤ N) (x : Bits n) : Bits N :=
  fun i => if hi : i.val < n then x ⟨i.val,hi⟩ else false

theorem pad_eq (h : n ≤ N) (x : Bits n) : ket (padBits h x) = ReachPad h (ket x) :=
  (ReachPad_ket h x).symm

def together (c : Circuit n) (d : Circuit m) : Circuit (n+m) :=
  place (flat n m) c ++ carry n d

theorem together_length (c : Circuit n) (d : Circuit m) :
    (together c d).length = c.length+d.length := by
  rw [together,List.length_append,place_length,SchurControl.length]

theorem together_quiet {c : Circuit n} {d : Circuit m} (hc : quiet c) (hd : quiet d) :
    quiet (together c d) := quiet_cat (quiet_place _ hc) (quiet_carry _ hd)

theorem together_run {c : Circuit n} {d : Circuit m} {x x' : Bits n} {y y' : Bits m}
    (hc : run c (ket x) = ket x') (hd : run d (ket y) = ket y') :
    run (together c d) (ket (join x y)) = ket (join x' y') := by
  have front (u : Bits n) (v : Bits m) :
      slot (flat n m) v (ket u) = ket (join u v) := slot_ket _ _ _
  have back (u : Bits n) (v : Bits m) :
      slot (GridFlagAux.turn (flat n m)) u (ket v) = ket (join u v) :=
    RectShift.front_ket u v
  rw [together,run_append,← front,slot_run,hc,front,← back,carry,slot_run,hd,back]

theorem together_print {u v : ℕ → ℕ} {C : ∀ q, Circuit (u q)} {D : ∀ q, Circuit (v q)}
    (hu : Fast u) (hv : Fast v) (hc : Uniform parameters u C) (hd : Uniform parameters v D) :
    Uniform parameters (fun q => u q+v q) (fun q => together (C q) (D q)) := by
  have hx := (nplus hu hv).apply (u:=Prod.fst) (binary_k C)
  have hy := fast_unsigned.apply (u:=fun q : ℕ × ℕ => u q.1+v q.1) hx
  have hf := uniform_place (u:=fun q => u q+v q) (a:=v) hc
    (fun q => flat (u q) (v q)) (fun q => u q+v q)
    (fun _ j => j) (fast_id (α:=ℕ × ℕ)).snd (fun _ _ => rfl) hy hx
  exact TMAdjoint.uniform_append hf (carry_uniform hd hu)

end FourierSchur.RowRecursionPrint

end
end

-- Row Recursion Print Scan
section

/-! Cost of the two-width scan for rebuilding the input clock. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace FourierSchur.RowRecursionPrint
open SmallUniform

theorem scan_cost_le {M : ℕ} (hm : 1 ≤ M) :
    2+(block (bits (2*M))+sumFee (bits M))*M ≤ 20*(M*(bits M+1)) := by
  have he : bits (2*M) ≤ bits M+1 := AppendRoute.size_le M
  unfold block sumFee
  nlinarith only [hm,Nat.mul_le_mul_left M he]

end FourierSchur.RowRecursionPrint

end

-- Row Recursion Print Sort
section

/-! Bound a padded stable sort on one or two clock fields. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Stage
open SmallUniform

def allowance (M : ℕ) := M*(bits M+1)^3

theorem stable_bound {M a b : ℕ} (hm : 1 ≤ M)
    (ha : a ≤ bits M+1) (hb : b ≤ bits M+1) :
    stableCost M a b ≤ 100*allowance M := by
  let L := bits M+1
  have hl : SmallValid.bits M ≤ L :=
    (Nat.clog_mono_right 2 (Nat.le_succ M)).trans (Nat.le_succ _)
  have hw : StableRouting.count M ≤ 2*M := by
    by_cases h : 1 < M
    · exact (Primitives.width_clog_lt M h).le
    have e : M=1 := by omega
    subst M
    rw [StableRouting.count,Nat.clog_one_right]
    decide
  have hg : 1+11*(packedSize a b M+1) ≤ 45*L := by
    change 1+11*(b+(bits M+a)+1) ≤ 45*(bits M+1)
    omega
  have hh : 1 ≤ M*L^3 := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  rw [stableCost,sort_count]
  change _ ≤ 100*(M*L^3)
  nlinarith only [hh,Nat.mul_le_mul (Nat.mul_le_mul hg hw) (Nat.mul_le_mul hl hl)]

end FourierSchur.RowRecursionPrint.Stage

end
end

-- Small Uniform Chronology Quiet Diagram
section

/-! # Routing the diagram build, query loop and reversible path update -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

variable {c w L : ℕ}

theorem quiet_query (h : QueryArea N a b c k w m) (Q : ℕ → ℕ) : quiet (chunkQuery h Q) := by
  have hh : quiet (firstGates h Q) := quiet_rows _ (fun _ => quiet_plan _)
  exact quiet_cat (quiet_cat hh (quiet_plan _)) hh

theorem quiet_field (h : FieldArea N a b c k) (f : Option Bool) : quiet (fieldGate h f) :=
  quiet_cat (quiet_cat (quiet_plan _) (quiet_query _ _)) (quiet_plan _)

theorem quiet_packetCell (h : PacketArea N a b c k) (j : Fin 4) : quiet (packetCell h j) :=
  quiet_ite (quiet_field _ _) (quiet_ite (quiet_field _ _) (quiet_ite (quiet_field _ _) (quiet_plan _)))

theorem quiet_packetGate (h : PacketArea N a b c k) : quiet (packetGate h) := by
  apply quiet_range
  intro i
  unfold packetChunk
  split
  · exact quiet_packetCell _ _
  · exact quiet_nil

theorem quiet_profile (h : ProfileArea N a b c k) : quiet (profileGate h) :=
  quiet_cat (quiet_cat (quiet_packetGate _) (quiet_plan _)) (quiet_packetGate _)

theorem quiet_group (h : GroupArea N a b c k) : quiet (groupGate h) :=
  quiet_range (fun _ => quiet_query _ _) _

theorem quiet_length (h : LengthArea N a b c k) : quiet (lengthGate h) :=
  quiet_cat (quiet_cat (quiet_group _) (quiet_plan _)) (quiet_group _)

theorem quiet_height (h : HeightArea N a b c k) : quiet (heightGate h) :=
  quiet_cat (quiet_cat (quiet_plan _) (quiet_length _)) (quiet_plan _)

theorem quiet_diagram (h : DiagramArea N a b c k) : quiet (diagramGate h) :=
  quiet_cat (quiet_cat (quiet_height _) (quiet_profile _)) (quiet_height _)

theorem quiet_actualMap (hk : 0<k) (h : SmallGrowth.mapRoom k≤N) : quiet (actualMap hk h) := by
  apply quiet_bridge
  · exact quiet_cat (quiet_cat (quiet_plan _)
      (quiet_cat (quiet_cat (quiet_diagram _) (quiet_plan _)) (quiet_diagram _))) (quiet_plan _)
  · exact quiet_cat (quiet_cat (quiet_plan _)
      (quiet_cat (quiet_cat (quiet_diagram _) (quiet_plan _)) (quiet_diagram _))) (quiet_plan _)

theorem quiet_spinning (h : p+2≤u) {C : Circuit (n+1+u)} (hc : quiet C) :
    quiet (spinning h C) := quiet_cat (quiet_cat hc
      (quiet_cat (quiet_range (fun _ => quiet_turn _ _ _ _) _) (quiet_turn _ _ _ _))) (quiet_dagger hc)

theorem quiet_cellSpin (k p : ℕ) : quiet (cellSpin k p) :=
  quiet_widen _ (quiet_cat (quiet_sign _ _ _) (quiet_spinning _ (quiet_plan _)))

theorem quiet_actualCell (k p : ℕ) : quiet (actualCell k p) := by
  have hc : quiet (cellBridge k p) := quiet_bridge _ (quiet_plan _) (quiet_plan _)
  exact quiet_cat (quiet_cat hc (quiet_cellSpin _ _)) (quiet_dagger hc)

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Clock TM
section

/-! Binary generation of the actual clock reconstruction and its adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Scan
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_sub)
variable {m n a k : ℕ → ℕ}

theorem width_fast (hm : Fast m) : Fast (fun q => width (m q)) :=
  bits_fast (nprod (fast_const 2) hm)
theorem fee_fast (hm : Fast m) : Fast (fun q => fee (m q)) :=
  nplus (block_fast (width_fast hm)) (sumFee_fast (bits_fast hm))
theorem size_fast (hm : Fast m) : Fast (fun q => size (m q)) :=
  nplus (fast_const 2) (nprod (fee_fast hm) hm)
theorem base_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) :
    Fast (fun q => base (n q) (m q) (k q)) :=
  nplus (nplus hn (fast_const 2)) (nprod (fee_fast hm) hk)

theorem prior_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) (hk : Fast k) :
    TableBits (fun q => prior (n q) (m q) (a q) (k q)) := by
  intro j hj
  exact fast_if_eq (z:=0) hk (nplus ha hj)
    (sumWord_fast (nplus (base_fast hn hm (nat_sub.comp (hk.pair (fast_const 1))))
      (block_fast (width_fast hm))) hj)

theorem bit_fast (hn : Fast n) (hm : Fast m) (hk : Fast k) :
    TableBits (fun q => bit (n q) (m q) (k q)) :=
  fun {_} hj => fast_if_eq (z:=0) hj
    (nplus (base_fast hn hm hk) (nprod (fast_const 7) (width_fast hm))) hn

theorem piece_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) (hk : Fast k) :
    TableRows (fun q => piece (n q) (m q) (a q) (k q)) := by
  have hb := base_fast hn hm hk
  have hw := block_fast (width_fast hm)
  intro j hj
  exact concat_fast hw (fun {_} hi => compare_fast hb (fixedWord_fast hn (fast_const 0))
    (wordAt_fast (fast_const 0) (width_fast hm) hk) hi)
    (sumRows_fast (nplus hb hw) (prior_fast hn hm ha hk) (bit_fast hn hm hk)) hj

theorem program_fast (hn : Fast n) (hm : Fast m) (ha : Fast a) :
    TableRows (fun q => program (n q) (m q) (a q)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply tile_fast (fee_fast hm) hj
  intro k l hk hl
  exact piece_fast hn hm ha hk hl

theorem offset_fast (hm : Fast m) : Fast (fun q => offset (m q)) :=
  nplus (nprod hm (width_fast hm)) (nprod hm (width_fast hm))
theorem span_fast (hm : Fast m) (hn : Fast n) : Fast (fun q => span (m q) (n q)) :=
  nplus (nprod hm (width_fast hm)) (nplus (nprod hm (width_fast hm)) (nplus (bits_fast hm) hn))
theorem full_fast (hm : Fast m) (hn : Fast n) : Fast (fun q => full (m q) (n q)) :=
  nplus (bits_fast hm) (span_fast hm hn)
theorem space_fast (hm : Fast m) (hn : Fast n) : Fast (fun q => space (m q) (n q)) :=
  nplus (nplus (nplus (span_fast hm hn) (full_fast hm hn)) (size_fast hm)) (fast_const 1)

theorem forward_print (hm : Fast m) (hn : Fast n) :
    WireRule.Printed (fun q => forward (m q) (n q)) := by
  have hu := hm.comp TMPair.unpair.fst
  have hv := (span_fast hm hn).comp TMPair.unpair.fst
  exact ⟨program_fast hv hu (offset_fast hu), joinAt_fast (bits_fast hu)
    (prior_fast hv hu (offset_fast hu) hu) (B:=fun _ => id) (fun {_} hi => hi)⟩

theorem backward_print (hm : Fast m) (n : ℕ → ℕ) :
    WireRule.Printed (fun q => backward (m q) (n q)) :=
  ⟨fun {_} _ => fast_const _,fun {_} hi => nplus (bits_fast (hm.comp TMPair.unpair.fst)) hi⟩

theorem gates_print (hm : Fast m) (hn : Fast n) (h : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => space (m q) (n q)) (fun q => gates (h q) (n q)) :=
  wireBridge_print (span_fast hm hn) (full_fast hm hn) (size_fast hm) (space_fast hm hn)
    (forward_print hm hn) (backward_print hm n)
    (fun q => positive (h q) _) (fun q => positive_full (h q) _) (fun _ => Nat.lt_succ_self _)

def capacity (q : ℕ) := q.unpair.1+1
def total (q : ℕ) := space (capacity q) q.unpair.2
def machine (q : ℕ) : Circuit (total q) := gates (Nat.succ_pos q.unpair.1) q.unpair.2
theorem print_all : Uniform parameters total machine :=
  gates_print (nplus TMPair.unpair.fst (fast_const 1)) TMPair.unpair.snd (fun _ => Nat.succ_pos _)
theorem print_uncompute : Uniform parameters total (fun q => dagger (machine q)) :=
  TMAdjoint.uniform_dagger print_all

end FourierSchur.RowRecursionPrint.Scan

end
end

-- Row Recursion Print Split TM
section

/-! Binary generation of the complete stable compaction bridge, its inverse,
and its zero-controlled version with the stopped branch untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowRecursionPrint.Split
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (ket join)
open RowRecursionSplit (marks compact whole)
variable {m d : ℕ → ℕ}

theorem span_fast (hm : Fast m) : Fast (fun q => span (m q)) :=
  nprod hm (digitWidth_fast hm)
theorem length_fast (hm : Fast m) : Fast (fun q => length (m q)) :=
  nplus (span_fast hm) (span_fast hm)
theorem wordCost_fast (hm : Fast m) : Fast (fun q => wordCost (m q)) :=
  stableCost_fast hm (digitWidth_fast hm) (digitWidth_fast hm)
theorem posCost_fast (hm : Fast m) : Fast (fun q => posCost (m q)) :=
  stableCost_fast hm (bits_fast hm) (digitWidth_fast hm)
theorem fee_fast (hm : Fast m) : Fast (fun q => fee (m q)) :=
  nplus (fast_const 2) (nplus (muxCost_fast hm) (nplus (muxCost_fast hm)
    (nplus (wordCost_fast hm) (posCost_fast hm))))
theorem room_fast (hm : Fast m) : Fast (fun q => room (m q)) :=
  nplus (nplus (nplus (span_fast hm) (length_fast hm)) (fee_fast hm)) (fast_const 1)
theorem wires_fast (hm : Fast m) : BinaryBank (fun q => wires (m q)) :=
  wordAt_fast (fast_const 0) (digitWidth_fast hm)
theorem tail_fast (hm : Fast m) : BinaryBank (fun q => tail (m q)) :=
  wordAt_fast (span_fast hm) (digitWidth_fast hm)

theorem forward_print (hm : Fast m) (hd : Fast d) :
    WireRule.Printed (fun q => forward (m q) (d q)) := by
  have h := hm.comp TMPair.unpair.fst
  have b := hd.comp TMPair.unpair.fst
  have h₀ := span_fast h
  have hw := digitWidth_fast h
  have ha := nplus h₀ (fast_const 2)
  have hf := muxCost_fast h
  have hb := nplus ha hf
  have hc := nplus hb hf
  have hl : BinaryBank (fun q : ℕ => low (m q.unpair.1)) := picked_fast ha hw
  have hh : BinaryBank (fun q : ℕ => high (m q.unpair.1)) := picked_fast hb hw
  have hz : BinaryBank (fun q : ℕ => fixed (span (m q.unpair.1)) 0) :=
    fixed_fast h₀ (fast_const 0)
  have ht : BinaryBank (fun q : ℕ => fixed (span (m q.unpair.1)) (d q.unpair.1)) := fixed_fast h₀ b
  constructor
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (fun {_} hj => concat_fast hf (mux_fast ha hw ht (wires_fast h) (wires_fast h) hz)
        (fun {_} hk => concat_fast hf (mux_fast hb hw ht (wires_fast h) hz (wires_fast h))
          (fun {_} hu => concat_fast (wordCost_fast h)
            (stableRows_fast hc h hw hw hl hh) (fun {_} _ => fast_const _) hu) hk) hj) hi
  · exact joinAt_fast h₀ (interleave_fast hw hl)
      (interleave_fast hw (stableBank_fast hc h hw hw hl hh))

theorem backward_print (hm : Fast m) :
    WireRule.Printed (fun q => backward (m q)) := by
  have h := hm.comp TMPair.unpair.fst
  have hw := digitWidth_fast h
  have h₀ := length_fast h
  have ha := nplus h₀ (fast_const 2)
  have hb := nplus ha (wordCost_fast h)
  have hc := nplus hb (posCost_fast h)
  have hx : BinaryBank (fun q : ℕ => wires (m q.unpair.1)) := wires_fast h
  have hp : BinaryBank (fun q : ℕ => positions (m q.unpair.1)) :=
    placeBank_fast hw (stableBank_fast ha h hw hw hx hx)
  have hh : BinaryBank (fun q : ℕ => restored (m q.unpair.1)) :=
    stableBank_fast hb h (bits_fast h) hw hp (tail_fast h)
  constructor
  · intro i hi
    exact concat_fast (fast_const 2) firstPair_fast
      (fun {_} hj => concat_fast (wordCost_fast h) (stableRows_fast ha h hw hw hx hx)
        (fun {_} hk => concat_fast (posCost_fast h)
          (stableRows_fast hb h (bits_fast h) hw hp (tail_fast h))
          (fun {_} hu => concat_fast (muxCost_fast h)
            (mux_fast hc hw (fixed_fast h₀ (fast_const 0)) hx hx hh)
            (fun {_} _ => fast_const _) hu) hk) hj) hi
  · exact interleave_fast hw (picked_fast hc hw)

theorem gates_print (hm : Fast m) (hd : Fast d) (h : ∀ q, 1 ≤ m q) :
    Uniform parameters (fun q => room (m q)) (fun q => gates (h q) (d q)) :=
  wireBridge_print (span_fast hm) (length_fast hm) (fee_fast hm) (room_fast hm)
    (forward_print hm hd) (backward_print hm)
    (fun q => pos (h q)) (fun q => pos₂ (h q)) (fun _ => Nat.lt_succ_self _)

def capacity (q : ℕ) := q.unpair.1+1
def total (q : ℕ) := room (capacity q)
def machine (q : ℕ) : Circuit (total q) := gates (Nat.succ_pos q.unpair.1) q.unpair.2
theorem print_all : Uniform parameters total machine :=
  gates_print (nplus TMPair.unpair.fst (fast_const 1)) TMPair.unpair.snd (fun _ => Nat.succ_pos _)
theorem print_inverse : Uniform parameters total (fun q => dagger (machine q)) :=
  TMAdjoint.uniform_dagger print_all

theorem print_controlled :
    Uniform parameters (fun q => total q+3) (fun q => parkCircuit (machine q)) :=
  parkCircuit_print print_all
theorem print_controlled_inverse :
    Uniform parameters (fun q => total q+3) (fun q => dagger (parkCircuit (machine q))) :=
  TMAdjoint.uniform_dagger print_controlled

theorem controlled_run {M k r d m : ℕ} (hm : 1 ≤ M) (hk : k ≤ M) (hd : r+d ≤ 2*M)
    (a : AlphabetMask.Mask k r m) (x : Tableaux.Word m d) (z : Space (room M)) :
    let u := skipSlot _ false (ReachPad (left M) (ket (word (whole M a x)))) + skipSlot _ true z
    let t := skipSlot _ false (ReachPad (right M)
      (ket (join (word (marks M d a)) (word (compact M x))))) + skipSlot _ true z
    let c := parkCircuit (gates hm d)
    run c u = t ∧ run (dagger c) t = u ∧
      c.length ≤ 29*(24*fee M+span M+2*length M) := by
  intro u t c
  have he : run c u = t := by
    unfold u t c
    rw [map_add,parkCircuit_run (silent hm d),parkCircuit_run (silent hm d)]
    simp only [Bool.false_eq_true,if_false,if_true,(split_word hm hk hd a x).1]
  exact ⟨he, by rw [run_dagger,← he,LinearIsometryEquiv.symm_apply_apply],
    (parkCircuit_fee _).2.trans (Nat.mul_le_mul_left 29 (cost hm d).2)⟩

end FourierSchur.RowRecursionPrint.Split

end
end

-- Row Recursion Print Split
section

/-! A concrete quiet operation immediately after the length test.
On the active branch the two clock fields are narrowed to the boundary
capacity. All original letter and mask wires remain unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Heads
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursion Control ShuffleLift
open BitCircuit (code)
open NandCompiler (ket join)
variable {M r d v : ℕ}

abbrev letter (M d : ℕ) := CosetCode.n M d

theorem header_eq (hd : 1 ≤ d) (x : SchurFront.VarWord M d) :
    RectOne.variableWord hd x.1 x.2 =
      header (bits M) x.1.val (blockOf hd x).2.val := by
  have he : code x.1 = fun j : Fin (bits M) => x.1.val.testBit j.val :=
    funext (fin_numbered x.1)
  rw [← block_code hd x]
  exact (HodgeLift.code_prod x.1 (blockOf hd x).2).trans
    (congrArg (fun y => join y (blockOf hd x).2.val) he)

def changed (hd : 1 ≤ d) (N : ℕ) (i : Upper M r d) :
    Bits (span (tag M) (letter M d) (bits N)) :=
  pair (bits N) (code (clocks i)) (lengthField i).val (lengthField i).val
    (blockOf hd (contents i).1).2.val (blockOf hd (contents i).2).2.val

theorem original (hd : 1 ≤ d) (i : Upper M r d) :
    rawBits hd i = changed hd M i := by
  unfold rawBits wires
  rw [header_eq hd (contents i).1,header_eq hd (contents i).2]
  rfl

theorem tag_pos (hm : 1 ≤ M) : 0 < tag M := by
  have h : 0 < bits M := Nat.clog_pos (by decide) (by omega)
  unfold tag TagReg
  simp only [BitCircuit.width_product]
  exact h.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

abbrev extra (M d v : ℕ) := bank (tag M) (letter M d) (bits M) (bits (d*v))
abbrev total (M d v : ℕ) := max (room M d) (extra M d v)

def child (hm : 1 ≤ M) (d v : ℕ) : Circuit (total M d v) :=
  widen (le_max_right _ _) (circuit (tag_pos hm) (letter M d) (bits M) (bits (d*v)))

theorem child_quiet (hm : 1 ≤ M) (d v : ℕ) : quiet (child hm d v) :=
  quiet_widen (le_max_right _ _) (silent (tag_pos hm) _ _ _)

def physical (hm : 1 ≤ M) (d v : ℕ) :=
  guardedTest (d*v) (M:=M) (d:=d) (le_max_left (room M d) (extra M d v)) (child hm d v)

theorem physical_fee (hm : 1 ≤ M) (d v : ℕ) :
    (physical hm d v).length ≤ price M (letter M d) +
      (2+29*(48+region M d+2*span (tag M) (letter M d) (bits (d*v)))) := by
  apply (guardedTest_cost _ _ _).trans
  rw [child,widen_length]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cost _ _ _ _)) _) _

theorem old (M d v : ℕ) : region M d ≤ total M d v :=
  (raw_le M d).trans (le_max_left _ _)
theorem new (M d v : ℕ) : span (tag M) (letter M d) (bits (d*v)) ≤ total M d v :=
  (right _ _ (bits M) _).trans (le_max_right _ _)

theorem widen_action {p s w e N : ℕ} (hp : 0<p) (hb : bank p s w e ≤ N)
    (t : Bits p) (x y : Bits s) {u : ℕ} (hu : u < 2^w) (hv : u < 2^e) :
    run (widen hb (circuit hp s w e))
        (ReachPad ((left p s w e).trans hb) (ket (pair w t u u x y))) =
      ReachPad ((right p s w e).trans hb) (ket (pair e t u u x y)) := by
  rw [← ReachPad_comp (left p s w e) hb,widen_run,action hp t x y hu hu hv hv,ReachPad_comp]

theorem active (hm : 1 ≤ M) (hd : 1 ≤ d) (i : Upper M r d) (h : (lengthField i).val ≤ d*v) :
    run (child hm d v) (ReachPad (old M d v) (ket (rawBits hd i))) =
      ReachPad (new M d v) (ket (changed hd (d*v) i)) := by
  have h₀ : (lengthField i).val < 2^bits M :=
    (lengthField i).isLt.trans_le (Nat.le_pow_clog (by decide) _)
  have h₁ : (lengthField i).val < 2^bits (d*v) :=
    (Nat.lt_succ_of_le h).trans_le (Nat.le_pow_clog (by decide) _)
  rw [original]
  exact widen_action (tag_pos hm) (le_max_right (room M d) (extra M d v))
    (code (clocks i)) (blockOf hd (contents i).1).2.val (blockOf hd (contents i).2).2.val h₀ h₁

theorem physical_run (hm : 1 ≤ M) (hd : 1 ≤ d) (v : ℕ) (i : Upper M r d) :
    let s := overflow (d*v) (lengthField i) (lengthField i)
    let a := ReachPad (old M d v) (ket (rawBits hd i))
    let b := ReachPad (new M d v) (ket (changed hd (d*v) i))
    let x := ReachPad ((old M d v).trans (Nat.le_add_right _ 3)) (ket (rawBits hd i))
    let y := slot (flat (total M d v+2) 1) (fun _ => s)
       (ReachPad (Nat.le_add_right _ 2) (if s then a else b))
    run (physical hm d v) x = y ∧ run (dagger (physical hm d v)) y = x := by
  intro s a b x y
  have he : run (physical hm d v) x = y := by
    unfold physical x y a b s
    rw [guardedTest_run hd (d*v) _ (child_quiet hm d v)]
    split
    · rfl
    · rename_i hs
      have ht := (pass_spec _ _ _).mp (Bool.eq_false_iff.mpr hs)
      rw [active hm hd i ht.1]
  exact ⟨he,by rw [run_dagger,← he,LinearIsometryEquiv.symm_apply_apply]⟩

section
variable {l b z : ℕ → ℕ}
theorem letter_fast (hl : Fast l) (hb : Fast b) :
    Fast (fun q => letter (l q) (b q)) := by
  simp only [letter,ShuffleCost.word_width]
  exact nprod hl (digit_fast hb)
theorem total_fast (hl : Fast l) (hb : Fast b) (hz : Fast z) :
    Fast (fun q => total (l q) (b q) (z q)) :=
  max_fast (room_fast hl hb)
    (bank_fast (tag_fast hl) (letter_fast hl hb) (bits_fast hl) (bits_fast (nprod hb hz)))

theorem physical_print (hl : Fast l) (hb : Fast b) (hz : Fast z) (h : ∀ q, 1 ≤ l q) :
    Uniform parameters (fun q => total (l q) (b q) (z q)+3)
      (fun q => physical (h q) (b q) (z q)) := by
  have hN := total_fast hl hb hz
  have hp := print (tag_fast hl) (letter_fast hl hb) (bits_fast hl) (bits_fast (nprod hb hz))
    (fun q => tag_pos (h q))
  exact guardedTest_print hl hb (nprod hb hz) hN (fun _ => le_max_left _ _)
    (widen_uniform hp hN (fun _ => le_max_right _ _))
end

def lines (q : ℕ) := total (q.unpair.1+1) q.unpair.2.unpair.1 q.unpair.2.unpair.2+3
def runTable (q : ℕ) : Circuit (lines q) :=
  physical (Nat.succ_pos q.unpair.1) q.unpair.2.unpair.1 q.unpair.2.unpair.2
theorem print_all : Uniform parameters lines runTable :=
  physical_print (nplus TMPair.unpair.fst (fast_const 1))
    (TMPair.unpair.comp TMPair.unpair.snd).fst (TMPair.unpair.comp TMPair.unpair.snd).snd
    (fun _ => Nat.succ_pos _)
theorem print_inverse : Uniform parameters lines (fun q => dagger (runTable q)) :=
  TMAdjoint.uniform_dagger print_all

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Small Uniform Chronology Quiet QFT
section

/-! # Every gate of the generated symmetric Fourier transform admits the exact control compiler -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open NandCompiler (ket join zeros left right join_left join_right bits_ext separate left_inj right_inj)
open Control (flat pack pack_left pack_right nest split_nest place placeGate place_length
  bitLayout bitLayout_index promote pairGate pairGate_run)
open ShuffleLift (slot slot_run slot_ket slot_block)
variable {a b p : ℕ} {c d : Circuit n} {i j : Fin n}

open SmallCycleControl (bits registers wires)
open SmallLayer (before after)
open BinaryQFT (pair localGate switchWires)
open SchurControl (carry)
variable {r : ℕ} {g : Gate n}

variable {w L : ℕ}

theorem quiet_use {U : Circuit (n+m+(b+w))} {C : Circuit (b+m+t)}
    (ht : t≤w) (hu : quiet U) (hc : quiet C) : quiet (useTable n m b ht U C) :=
  quiet_cat (quiet_cat hu (quiet_place _ (quiet_widen _ hc))) (quiet_dagger hu)

theorem quiet_treePart (h : 0 < LabelConversion.digits N) (L j : ℕ) :
    quiet (treePart h L j) := quiet_widen _ (quiet_spinning _ (quiet_plan _))

theorem quiet_actualAddress (hk : 0<k) (hn : SmallGrowth.room k L≤N) :
    quiet (actualAddress hk hn) :=
  quiet_widen _ (quiet_use _ (quiet_diagram _)
    (quiet_use _ (quiet_range (fun _ => quiet_plan _) _)
      (quiet_range (quiet_treePart _ L) _)))

theorem quiet_cycleTag (k p d : ℕ) : quiet (cycleTag k p d) :=
  quiet_widen _ (quiet_place _ (quiet_cmp _ _))

theorem quiet_cycle (hk : 0<k) (p : ℕ) : quiet (cycleList k p (allCores hk p (actualCell k p))) :=
  quiet_rows _ (fun j => quiet_cat (quiet_cat (quiet_cycleTag k p (k-j))
    (quiet_place _ (quiet_actualCell k p))) (quiet_dagger (quiet_cycleTag _ _ _)))

theorem quiet_sweep (hk : 0<k) (hy : wires k ≤ N) (hc : cycleWidth k p ≤ N)
    {B : Circuit N} (hb : quiet B) :
    quiet (sweep hy hc B (allCores hk p (actualCell k p))) :=
  quiet_cat (quiet_cat hb (quiet_widen hc (quiet_cycle hk p))) (quiet_widen hy (quiet_erase k))

theorem quiet_stage (hk : 0<k) (L p : ℕ) :
    quiet (actualStage k L p (directParts hk (growth_fits k L p) p)) := by
  have hu := growth_fits k L p
  have hg := quiet_carry (registers k) (quiet_cat (quiet_actualAddress hk hu)
    (quiet_actualMap hk (replacement_fits hu)))
  exact quiet_boost (quiet_sweep hk (output_space k L p).le (wiring_bound k L p) hg)
    (quiet_dest (output_space k L p)) (quiet_source (input_space k L p)) _

theorem quiet_qftCell (q j : ℕ) : quiet (cell (built directComponents) q j) :=
  quiet_cat (quiet_widen _ (quiet_carry _ (quiet_stage (level_pos q j) _ _)))
    (quiet_widen _ (quiet_carry _ (quiet_drop _)))

theorem quiet_generated (q : ℕ) : quiet (generatedQFT q) :=
  quiet_rows _ (quiet_qftCell q)

theorem quiet_packetQFT (hk : 2≤k) (h : k≤n) (q : ℕ) : quiet (packetQFT hk h q) :=
  quiet_packet hk h q (quiet_generated q)

def controlledPacket (hk : 2≤k) (h : k≤n) (q : ℕ) := parkCircuit (packetQFT hk h q)

theorem controlledPacket_run (hk : 2≤k) (h : k≤n) (q : ℕ) (s : Bool)
    (x : Space (frameWidth n q)) :
    run (controlledPacket hk h q) (skipSlot _ s x) = skipSlot _ s
      (if s then x else run (packetQFT hk h q) x) :=
  parkCircuit_run (quiet_packetQFT hk h q) s x

theorem controlledPacket_print {l e f : ℕ → ℕ} (hl : Fast l) (he : Fast e) (hf : Fast f)
    (hk : ∀ q, 2≤e q) (h : ∀ q, e q≤l q) :
    Uniform parameters (fun q => frameWidth (l q) (f q)+3)
      (fun q => controlledPacket (hk q) (h q) (f q)) :=
  parkCircuit_print (packetQFT_print hl he hf hk h)

end FourierSchur.SmallUniform

end
end

-- Row Recursion Print Stage
section

/-! Clock restoration and the two stable path splits in one printed circuit.
The three work banks are independent. All ancillas return to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowRecursionPrint.Stage
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (join ket zeros)
open AppendInsert (Source restrict)
open AlphabetMask (Mask Word)
open RowRecursionSplit (marks whole compact)
open BitCircuit (code)
open scoped Classical
variable {M k m r d h w : ℕ}

def room (M : ℕ) := Scan.space M 0+(Split.room M+Split.room M)
def gates (hm : 1 ≤ M) (d : ℕ) : Circuit (room M) :=
  together (Scan.gates hm 0) (together (Split.gates hm d) (Split.gates hm d))

theorem silent (hm : 1 ≤ M) (d : ℕ) : quiet (gates hm d) :=
  together_quiet (Scan.silent _ _) (together_quiet (Split.silent _ _) (Split.silent _ _))

def cost (M : ℕ) := 24*Scan.size M+Scan.span M 0+2*Scan.full M 0+
  2*(24*Split.fee M+Split.span M+2*Split.length M)

theorem length_le (hm : 1 ≤ M) (d : ℕ) : (gates hm d).length ≤ cost M := by
  have e := together_length (Scan.gates hm 0) (together (Split.gates hm d) (Split.gates hm d))
  have e' := together_length (Split.gates hm d) (Split.gates hm d)
  have hu := Nat.add_le_add (Scan.cost hm 0).2 (e'.le.trans
    (Nat.add_le_add (Split.cost hm d).2 (Split.cost hm d).2))
  rw [cost,two_mul (24*Split.fee M+Split.span M+2*Split.length M)]
  exact e.le.trans hu

def joined (M : ℕ) (a : Mask k r m) (x : Word m d) :=
  padBits (Split.left M) (Split.word (whole M a x))
def apart (M : ℕ) (a : Mask k r m) (x : Word m d) :=
  padBits (Split.right M) (join (Split.word (marks M d a)) (Split.word (compact M x)))

theorem channel (hm : 1 ≤ M) (hk : k ≤ M) (hd : r+d ≤ 2*M) (a : Mask k r m) (x : Word m d) :
    run (Split.gates hm d) (ket (joined M a x)) = ket (apart M a x) := by
  exact (congrArg (run (Split.gates hm d)) (pad_eq (Split.left M) (Split.word (whole M a x)))).trans
    ((Split.split_word hm hk hd a x).1.trans
      (pad_eq (Split.right M) (join (Split.word (marks M d a)) (Split.word (compact M x)))).symm)

structure Path (M r d h w : ℕ) where
  src : Source M r d h w
  len : ℕ
  a : Mask (restrict r d h src).1.val r len
  b : Mask (restrict r d h src).1.val r len
  x : Word len d
  y : Word len d

def initial (z : Path M r d h w) : Bits (room M) :=
  join (padBits (Scan.left M 0) (Scan.lower z.src (zeros 0)))
    (join (joined M z.a z.x) (joined M z.b z.y))

def final (z : Path M r d h w) : Bits (room M) :=
  join (padBits (Scan.right M 0) (join (code z.src.1) (Scan.lower z.src (zeros 0))))
    (join (apart M z.a z.x) (apart M z.b z.y))

theorem action (hm : 1 ≤ M) (hd : r+d ≤ 2*M) (z : Path M r d h w) :
    run (gates hm d) (ket (initial z)) = ket (final z) := by
  have hk : (restrict r d h z.src).1.val ≤ M := Nat.le_of_lt_succ (restrict r d h z.src).1.isLt
  apply together_run
  · exact (congrArg (run (Scan.gates hm 0))
      (pad_eq (Scan.left M 0) (Scan.lower z.src (zeros 0)))).trans
      ((Scan.restore hm z.src (zeros 0)).1.trans
        (pad_eq (Scan.right M 0) (join (code z.src.1) (Scan.lower z.src (zeros 0)))).symm)
  · exact together_run (channel hm hk hd z.a z.x) (channel hm hk hd z.b z.y)

theorem control (hm : 1 ≤ M) (hd : r+d ≤ 2*M)
    {I : Type} [Fintype I] (z : I → Path M r d h w) (b : I → ℂ) (v : Space (room M)) :
    let c := parkCircuit (gates hm d)
    let x := skipSlot _ false (∑ i, b i • ket (initial (z i))) + skipSlot _ true v
    let y := skipSlot _ false (∑ i, b i • ket (final (z i))) + skipSlot _ true v
    run c x = y ∧ run (dagger c) y = x ∧ c.length ≤ 29*cost M := by
  intro c x y
  have he : run c x = y := by
    unfold c x y
    rw [map_add,parkCircuit_run (silent hm d),parkCircuit_run (silent hm d)]
    simp only [Bool.false_eq_true,if_false,if_true,map_sum,map_smul,action hm hd]
  exact ⟨he,by rw [run_dagger,← he,LinearIsometryEquiv.symm_apply_apply],
    (parkCircuit_fee _).2.trans (Nat.mul_le_mul_left 29 (length_le _ _))⟩

theorem gates_print {l e : ℕ → ℕ} (hl : Fast l) (he : Fast e) (hm : ∀ q, 1 ≤ l q) :
    Uniform parameters (fun q => room (l q)) (fun q => gates (hm q) (e q)) := by
  have h := Split.gates_print hl he hm
  have hw := Split.room_fast hl
  exact together_print (Scan.space_fast hl (fast_const 0)) (nplus hw hw)
    (Scan.gates_print hl (fast_const 0) hm) (together_print hw hw h h)

def total (q : ℕ) := room (q.unpair.1+1)
def machine (q : ℕ) : Circuit (total q) := gates (Nat.succ_pos q.unpair.1) q.unpair.2
theorem print_all : Uniform parameters total machine :=
  gates_print (nplus TMPair.unpair.fst (fast_const 1)) TMPair.unpair.snd (fun _ => Nat.succ_pos _)
theorem print_inverse : Uniform parameters total (fun q => dagger (machine q)) :=
  TMAdjoint.uniform_dagger print_all
theorem print_controlled :
    Uniform parameters (fun q => total q+3) (fun q => parkCircuit (machine q)) :=
  parkCircuit_print print_all
theorem print_controlled_inverse :
    Uniform parameters (fun q => total q+3) (fun q => dagger (parkCircuit (machine q))) :=
  TMAdjoint.uniform_dagger print_controlled

end FourierSchur.RowRecursionPrint.Stage

end
end

-- Row Recursion Print Coherent
section

/-! Physical test followed by a concrete controlled header conversion with
the exact cutoff of Algorithm 5.2. This bound compares the entire output,
including stopped columns, with the projected state on resized wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionPrint.Heads
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursion Control ShuffleLift
open NandCompiler (ket join)
open RowRecursionBoundary (packed)
open AppendInsert (Source parameter upperEncoder preGood)
open RowCut (Words)
open CutWidth (cutoff)
open CutLaw (act)
variable {M r d h w v Δ : ℕ} {L C A : ℝ}

def output (hd : 1 ≤ d) (t : ℝ) (v : ℕ) (ψ : Words (Source M r d h w)) :=
  liftWords (changed hd (M:=M) (r:=r) (d*v))
    (act (upperEncoder M r d t) (preGood M w r d h v t ψ))

theorem active_output (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    run (child hm d v) (ReachPad (old M d v) (packed hd t v ψ)) =
      ReachPad (new M d v) (output hd t v ψ) := by
  simp only [packed,output,liftWords,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : act (upperEncoder M r d t) (preGood M w r d h v t ψ) i = 0
  · rw [he,zero_smul,zero_smul]
  · rw [active hm hd i (good_pass ψ i he)]

theorem padded_output (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) :
    ReachPad (Nat.le_add_right (total M d v) 3)
      (run (child hm d v) (ReachPad (old M d v) (packed hd t v ψ))) =
    ReachPad ((new M d v).trans (Nat.le_add_right _ 3)) (output hd t v ψ) :=
  (congrArg (ReachPad (Nat.le_add_right (total M d v) 3)) (active_output hm hd t v ψ)).trans
    (ReachPad_comp (new M d v) (Nat.le_add_right _ 3) (output hd t v ψ))

theorem exact_error (hm : 1 ≤ M) (hd : 1 ≤ d) (t : ℝ) (v : ℕ)
    (ψ : Words (Source M r d h w)) (B : ℝ) (he : ‖tested hd t v ψ - ideal hd t v ψ‖ ≤ B) :
    let x := ReachPad ((old M d v).trans (Nat.le_add_right _ 3)) (input hd t ψ)
    let y := ReachPad ((new M d v).trans (Nat.le_add_right _ 3)) (output hd t v ψ)
    let c := physical hm d v
    ‖run c x - y‖ ≤ B ∧ ‖run (dagger c) y - x‖ ≤ B := by
  intro x y c
  let hn := le_max_left (room M d) (extra M d v)
  let H := hn.trans (Nat.le_add_right _ 3)
  let g := guard (strict hn) (child hm d v)
  have ex : run c x = run g (ReachPad H (ReachPad (flag_le M d) (tested hd t v ψ))) := by
    unfold c physical guardedTest x
    rw [run_append,← ReachPad_comp (raw_le M d) H,widen_run,run_test]
  have ey : y = run g (ReachPad H (ReachPad (flag_le M d) (ideal hd t v ψ))) := by
    rw [ReachPad_comp]
    exact (padded_output hm hd t v ψ).symm.trans
      (ideal_action hd (strict hn) (child_quiet hm d v) t v ψ).symm
  have e : ‖run c x - y‖ ≤ B := by
    rw [ex,ey,← map_sub,LinearIsometryEquiv.norm_map,← map_sub,LinearIsometry.norm_map,
      ← map_sub,LinearIsometry.norm_map]
    exact he
  refine ⟨e,?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact e

theorem physical_error (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (C*L))
    (hA : 840 + 5*C + A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (ψ : Words (Source M r (2*Δ) h w)) :
    let hd : 1 ≤ 2*Δ := by omega
    let hm : 1 ≤ M := by omega
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let x := ReachPad ((old M (2*Δ) v).trans (Nat.le_add_right _ 3)) (input hd t ψ)
    let y := ReachPad ((new M (2*Δ) v).trans (Nat.le_add_right _ 3)) (output hd t v ψ)
    let c := physical hm (2*Δ) v
    ‖run c x - y‖ ≤ Real.exp (-A*L) * ‖ψ‖ ∧
      ‖run (dagger c) y - x‖ ≤ Real.exp (-A*L) * ‖ψ‖ := by
  exact exact_error (by omega : 1 ≤ M) (by omega : 1 ≤ 2*Δ)
    (parameter L Δ) (cutoff M (r+2*Δ) w) ψ (Real.exp (-A*L) * ‖ψ‖)
    (tested_error hL hC hA hΔ hu hs ψ)

theorem physical_bound (hm : 1 ≤ M) (hd : d ≤ 2*M) (hn : d*v ≤ M) :
    let K := 8000*(M*(bits M+1))
    total M d v + 3 ≤ K ∧ (physical hm d v).length ≤ K ∧
      (dagger (physical hm d v)).length ≤ K := by
  let B := M*(bits M+1)
  have h₁ : 1 ≤ B := Nat.mul_pos hm (Nat.succ_pos _)
  have h₂ : bits M+1 ≤ B := Nat.le_mul_of_pos_left _ hm
  have h₃ : bits (d*v) ≤ bits M := Nat.clog_mono_right 2 (Nat.succ_le_succ hn)
  have h₄ : M*bits (2*M) ≤ B := Nat.mul_le_mul_left M (AppendRoute.size_le M)
  have h₅ : letter M d ≤ B := by
    rw [letter,ShuffleCost.word_width]
    exact (Nat.mul_le_mul_left M (Nat.clog_mono_right 2 (by omega : d ≤ 2*M+1))).trans h₄
  have h₆ : tag M ≤ 6*B := by
    simp only [tag,TagReg,AppendInsert.Bus,AppendRoute.Reg,BitCircuit.width_product,
      BitCircuit.width_function,Fintype.card_fin]
    change (bits M+(M*bits (2*M)+M*bits (2*M)))+
      (bits M+(M*bits (2*M)+M*bits (2*M))) ≤ 6*B
    omega
  have hx : region M d ≤ 10*B := by
    change tag M+(bits M+letter M d+(bits M+letter M d)) ≤ _
    omega
  have hy : span (tag M) (letter M d) (bits (d*v)) ≤ 10*B := by
    unfold span
    omega
  have hp : price M (letter M d) ≤ 5000*B := by
    change _ ≤ 5000*(M*(bits M+1))
    rw [← Nat.mul_assoc]
    exact price_bound hm hd
  have hu : total M d v ≤ 5010*B := by
    apply max_le
    · have hw := (full_price M d (d*v)).1
      exact hw.trans (by change region M d + price M (letter M d) ≤ _; omega)
    · change region M d+span (tag M) (letter M d) (bits (d*v))+2+1 ≤ _
      omega
  have hc := physical_fee hm d v
  intro K
  rw [dagger_cost]
  change _ ≤ 8000*B ∧ _ ≤ 8000*B ∧ _ ≤ 8000*B
  omega

def entry (M r d w : ℕ) : Σ n, Circuit n :=
  ⟨total (M+1) d (cutoff (M+1) (r+d) w)+3,
    physical (Nat.succ_pos M) d (cutoff (M+1) (r+d) w)⟩

def selected (q : ℕ) : Σ n, Circuit n :=
  entry q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1 q.unpair.2.unpair.2

theorem select_correct (hm : 1 ≤ M) (r d w : ℕ) :
    selected (request (M-1) r d w) =
      ⟨total M d (cutoff M (r+d) w)+3,physical hm d (cutoff M (r+d) w)⟩ := by
  rw [selected,request,Nat.unpair_pair,Nat.unpair_pair,Nat.unpair_pair]
  cases M with
  | zero => omega
  | succ _ => rfl

theorem print_selected :
    Uniform parameters (fun q => (selected q).1) (fun q => (selected q).2) := by
  have x := TMPair.unpair.comp TMPair.unpair.fst
  have y := TMPair.unpair.comp TMPair.unpair.snd
  have m := nplus x.fst (fast_const 1)
  have p := nplus x.snd y.fst
  have z := min_fast.comp (y.snd.pair (TMDiv.nat_div.comp
    ((EffectiveLibraryBinary.nat_sub.comp
      ((nplus (nprod (fast_const 2) m) p).pair (fast_const 1))).pair p)))
  exact physical_print m y.fst z (fun _ => Nat.succ_pos _)

theorem print_selected_inverse :
    Uniform parameters (fun q => (selected q).1) (fun q => dagger (selected q).2) :=
  TMAdjoint.uniform_dagger print_selected

end FourierSchur.RowRecursionPrint.Heads

end
end

-- Small Uniform Chronology Skip Tag
section

/-! # A clean mismatch flag read directly from the capacity record -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

def skipFee (w : ℕ) := 2+missSize w*1
def skipRows (w k : ℕ) := concatAt 2 firstPair
  (missRows (w+2) w w (fun _ => id) (fixedWord w k))
def skipOutput (w : ℕ) := missFlag (w+2) w
def skipWidth (V w : ℕ) := V+3+skipFee w+1

theorem skipRows_safe (w k : ℕ) : Live w (skipFee w) (skipRows w k) :=
  concat_safe (firstPair_safe w) (miss_safe le_rfl
    (fun _ _ => (seq_safe w).weaken (Nat.le_add_right _ _)) (fixedWord_safe w k w))
theorem skipOutput_before (w : ℕ) : Accepts (w+skipFee w) 1 (skipOutput w) := by
  rw [skipFee,← Nat.add_assoc]
  exact miss_before _ _ _
theorem skipRows_run {j : ℕ} (hj : j<2^w) (hk : k<2^w) (hx : Encodes v w id j)
    (hr : Runs w (skipFee w) (skipRows w k) v) : v (skipOutput w 0) = !decide (j=k) := by
  obtain ⟨hf,hg⟩ := concat_run hr
  have hz := firstPair_run hf
  exact miss_action hz hg (by decide : 0<1) hx (fixedWord_run hz k w) hj hk

theorem skipWin (h : w≤V) : Windows (skipWidth V w) 0 w V 1 (V+3) (skipFee w) := by
  unfold skipWidth
  exact ⟨by decide,.inl (by omega),by omega,by omega,Nat.lt_succ_self _,by omega⟩
def skipTag (h : w≤V) (k : ℕ) :=
  windowEmit (skipWin h) (skipRows_safe w k) (skipOutput_before w)

theorem skipTag_fee (h : w≤V) (k : ℕ) :
    1 ≤ (skipTag h k).length ∧ (skipTag h k).length ≤ 12*skipFee w+1 :=
  window_cost (skipWin h) (skipRows_safe w k) (skipOutput_before w)

theorem skipFee_fast (hl : Fast l) : Fast (fun q => skipFee (l q)) :=
  nplus (fast_const 2) (nprod (missSize_fast hl) (fast_const 1))
theorem skipWidth_fast (hl : Fast l) (he : Fast e) :
    Fast (fun q => skipWidth (l q) (e q)) :=
  nplus (nplus (nplus hl (fast_const 3)) (skipFee_fast he)) (fast_const 1)
theorem skipRows_fast (hl : Fast l) (he : Fast e) :
    TableRows (fun q => skipRows (l q) (e q)) :=
  fun {_} hi => concat_fast (fast_const 2) firstPair_fast
    (missRows_fast (nplus hl (fast_const 2)) hl hl (B:=fun _ _ => id)
      (fun {_} _ {_} hj => hj) (fixedWord_fast hl he)) hi

theorem skipTag_print (hl : Fast l) (he : Fast e) (hf : Fast f) (h : ∀ q, e q ≤ l q) :
    Uniform parameters (fun q => skipWidth (l q) (e q)) (fun q => skipTag (h q) (f q)) := by
  have hb := he.comp TMPair.unpair.fst
  have hr := hf.comp TMPair.unpair.fst
  exact window_print (R:=fun q => skipRows (e q) (f q)) (O:=fun q => skipOutput (e q))
    (skipWidth_fast hl he) (fast_const 0) he hl (fast_const 1) (nplus hl (fast_const 3))
    (skipFee_fast he) (skipRows_fast hb hr TMPair.unpair.snd)
    (missFlag_fast (nplus hb (fast_const 2)) hb
      (min_binary TMPair.unpair.snd (fast_const (1-1:ℕ))))
    (fun q => skipWin (h q)) (fun q => skipRows_safe _ _) (fun q => skipOutput_before _)

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Cell
section

/-! A reversible word recoder for Algorithm 5.2. A comparison selects one
of two modular translations. The active clock suppresses every tail digit. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model SmallUniform EffectiveLibraryBits A2TM
open RowRecursionPrint.Split (chooseDigit)
variable {n w z x y k i a b p q : ℕ} {X K A B P Q : ℕ → ℕ} {v : ℕ → Bool}

theorem choose_safe (ha : Accepts n w A) (hb : Accepts n w B)
    (hp : Accepts n w P) (hq : Accepts n w Q) :
    Live n (countPair w) (chooseDigit n w A B P Q) :=
  concat_safe (compare_safe ha hb) (move_safe (hp.weaken (Nat.le_add_right _ _))
    (hq.weaken (Nat.le_add_right _ _)) (by omega))

theorem choose_run (ha : Encodes v w A a) (hb : Encodes v w B b)
    (hp : Encodes v w P p) (hq : Encodes v w Q q) (la : a < 2^w) (lb : b < 2^w)
    (hr : Runs n (countPair w) (chooseDigit n w A B P Q) v) :
    Encodes v w (pairResult n w) (if a < b then p else q) := by
  obtain ⟨hc,hm⟩ := concat_run hr
  have h := move_result hm hp hq
  simp only [compare_result hc ha hb la lb,decide_eq_true_eq] at h
  exact h

def fee (w : ℕ) := countPair w + (sumFee w + countPair w)
def addAt (n w : ℕ) := n + countPair w
def keepAt (n w : ℕ) := addAt n w + sumFee w
def cell (n z w i p q : ℕ) (K A B X : ℕ → ℕ) :=
  concatAt (countPair w) (chooseDigit n w A B (fixedWord z p) (fixedWord z q))
    (concatAt (sumFee w) (sumRows (addAt n w) X (pairResult n w))
      (chooseDigit (keepAt n w) w (fixedWord z i) K (sumWord (addAt n w)) (fixedWord z 0)))
def digit (n w : ℕ) := pairResult (keepAt n w) w

theorem cell_safe (hz : z+2 ≤ n) (hk : Accepts n w K) (ha : Accepts n w A)
    (hb : Accepts n w B) (hx : Accepts n w X) (i p q : ℕ) :
    Live n (fee w) (cell n z w i p q K A B X) := by
  have hf (a : ℕ) := (fixedWord_safe z a w).weaken hz
  have ht : n ≤ keepAt n w := by unfold keepAt addAt; omega
  exact concat_safe (choose_safe ha hb (hf p) (hf q))
    (concat_safe (sum_safe (hx.weaken (Nat.le_add_right _ _)) (pair_before n w))
      (choose_safe ((hf i).weaken ht) (hk.weaken ht) (sum_before (addAt n w) w) ((hf 0).weaken ht)))

theorem digit_before (n w : ℕ) : Accepts (n+fee w) w (digit n w) :=
  (pair_before (keepAt n w) w).weaken (by unfold keepAt addAt fee; omega)

theorem stores_of_nat (hx : Encodes v w X x) : Stores v X (BitVec.ofNat w x) := by
  rw [stores_nat,BitVec.toNat_ofNat]
  intro j hj
  rw [hx j hj,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]

theorem cell_run (hz : FixedPair v z) (hk : Encodes v w K k)
    (ha : Encodes v w A a) (hb : Encodes v w B b) (hx : Encodes v w X x)
    (la : a < 2^w) (lb : b < 2^w) (li : i < 2^w) (lk : k < 2^w) (ly : y < 2^w)
    (he : i < k → BitVec.ofNat w x + BitVec.ofNat w (if a < b then p else q) = BitVec.ofNat w y)
    (ht : k ≤ i → y = 0) (hr : Runs n (fee w) (cell n z w i p q K A B X) v) :
    Encodes v w (digit n w) y := by
  obtain ⟨hc,hs⟩ := concat_run hr
  obtain ⟨hs,hm⟩ := concat_run hs
  have ht' := choose_run ha hb (fixedWord_run hz p w) (fixedWord_run hz q w) la lb hc
  have hv := sum_run (stores_of_nat hx) (stores_of_nat ht') hs
  have hg := choose_run (fixedWord_run hz i w) hk (stores_nat.mp hv)
    (fixedWord_run hz 0 w) li lk hm
  by_cases h : i < k
  · rw [if_pos h,he h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ly] at hg
    exact hg
  · rw [if_neg h,← ht (by omega)] at hg
    exact hg

def shift (w a b : ℕ) := a + 2^w - b
theorem shifted {a b : ℕ} (hl : b ≤ 2^w) (h : x+a = y+b) :
    BitVec.ofNat w x + BitVec.ofNat w (shift w a b) = BitVec.ofNat w y := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    show x+shift w a b = y+2^w by unfold shift; omega,Nat.add_mod_right]

end FourierSchur.RowExtensionPrinter

end
end

-- Row Extension Printer Count
section

/-! Count the live compact letters on the same physical wires. The extra
clock and the unused scan row start at zero and remain clean. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model SmallUniform RowRecursionPrint
open RowRecursionSplit (small residualLength)
open BitCircuit (code)
open NandCompiler (ket join zeros)
open AppendRoute (Reg Digit)
open scoped Classical
variable {M d r n m : ℕ}

theorem recount (z : RowRecursionSplit.Input M r d) (hd : d ≤ 2*M) :
    Scan.tallied (small z) M = (residualLength z).val := by
  rw [Scan.tallied_all]
  simp only [RowRecursionSplit.small_pos z hd]
  rw [Fin.card_filter_val_lt,min_eq_right (Nat.le_of_lt_succ (residualLength z).isLt)]

theorem empty_word (M : ℕ) : Split.word (fun _ : Fin M => (0 : Digit M)) =
    zeros (Split.span M) := by
  funext i
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv : Fin M × Fin (Split.digitWidth M) ≃
    Fin (Split.span M)).surjective i
  exact (SchurCode.pack_bit (fun _ => code (0 : Digit M)) j k).trans
    ((fin_numbered (0 : Digit M) k).trans (by simp [zeros]))

theorem empty_clock (M : ℕ) : code (0 : Fin (M+1)) = zeros (bits M) := by
  funext i
  exact (fin_numbered _ i).trans (by simp [zeros])

theorem join_zero (n m : ℕ) : join (zeros n) (zeros m) = zeros (n+m) := by
  apply NandCompiler.bits_ext
  · intro i
    rw [NandCompiler.join_left]
    rfl
  · intro i
    rw [NandCompiler.join_right]
    rfl

theorem recounted (hm : 1 ≤ M) (hd : d ≤ 2*M) (z : RowRecursionSplit.Input M r d) :
    run (Scan.gates hm 0) (basisPad (Scan.space M 0) (Split.word (small z))) =
      basisPad (Scan.space M 0) (join (code (residualLength z)) (Split.word (small z))) := by
  let a := small z
  let b := fun _ : Fin M => (0 : Digit M)
  let k := residualLength z
  let u : Fin (M+1) := 0
  have hl : u.val+Scan.tallied a M = k.val :=
    (Nat.zero_add _).trans (recount z hd)
  have hx : run (Scan.gates hm 0) (basisPad (Scan.space M 0) (Scan.input a b u (zeros 0))) =
      basisPad (Scan.space M 0) (join (code k) (Scan.input a b u (zeros 0))) :=
    (congrArg (run (Scan.gates hm 0)) (basisPad_eq (Scan.left M 0)
      (Scan.input a b u (zeros 0)))).trans
      ((Scan.gate_run hm a b u k (zeros 0) hl).trans
        (basisPad_eq (Scan.right M 0) (join (code k) (Scan.input a b u (zeros 0)))).symm)
  have hp : Scan.input a b u (zeros 0) =
      join (Split.word a) (join (zeros (Split.span M)) (join (zeros (bits M)) (zeros 0))) :=
    congrArg (join (Split.word a)) (congrArg₂ join (empty_word M)
      (congrArg (fun t => join t (zeros 0)) (empty_clock M)))
  rw [join_zero,join_zero] at hp
  have hy := congrArg (basisPad (Scan.space M 0)) hp
  have hg := hy.trans (basisPad_trailing (Split.word a) (Split.span M+(bits M+0)) _)
  have ht := congrArg (fun t => basisPad (Scan.space M 0) (join (code k) t)) hp
  exact (congrArg (run (Scan.gates hm 0)) hg.symm).trans
    (hx.trans (ht.trans ((basisPad_assoc (code k) (Split.word a)
      (zeros (Split.span M+(bits M+0))) _).symm.trans (basisPad_trailing _ _ _))))

end FourierSchur.RowExtensionPrinter

end
end

-- Row Extension Printer Layout
section

/-! Static routing between the three parallel work banks and the compact
two-clock port. Copying the upper clock is reversed by the same layout.
All padding is explicitly restored from the zero line. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Layout
open Model SmallUniform RowRecursionPrint
open NandCompiler (ket join)
variable {i a b u m w n P Q : ℕ} {v : ℕ → Bool} {X : ℕ → ℕ}

theorem read_pad {x : Bits n} (h : n ≤ P) (e : AtBits v i (padBits h x)) :
    AtBits v i x := by
  intro j
  have ht := e (Fin.castLE h j)
  rw [padBits,dif_pos (show (Fin.castLE h j).val < n from j.isLt)] at ht
  exact ht

theorem out_pad {x : Bits n} (h : n ≤ P) (hz : FixedPair v a) (e : Reads v X x) :
    Reads v (zeroHigh a n X) (padBits h x) := by
  intro j
  rw [zeroHigh,padBits]
  by_cases hj : j.val < n
  · rw [if_pos hj,dif_pos hj]
    exact e ⟨j,hj⟩
  · rw [if_neg hj,dif_neg hj,hz.1]

def compact (u w m n : ℕ) := (u+w+(m+m))+(n+n)
def work (P Q : ℕ) := P+(Q+Q)
def select (a : ℕ) := fun i => a+i
def put (u w m n P Q : ℕ) :=
  joinAt (u+w+(m+m)) (joinAt (u+w) id
    (joinAt m (select (P+w)) (select (P+Q+w))))
    (joinAt n (select (P+(w+m))) (select (P+Q+(w+m))))
def putRule (ha : u+w ≤ P) (hb : w+m+n ≤ Q) :
    WireRule (work P Q) (compact u w m n) 2 where
  rows := firstPair
  taps := put u w m n P Q
  live := firstPair_safe _
  before := by
    unfold put select work
    exact join_safe (join_safe ((seq_safe _).weaken (by omega))
      (join_safe ((seq_at _ _).weaken (by omega)) ((seq_at _ _).weaken (by omega))))
      (join_safe ((seq_at _ _).weaken (by omega)) ((seq_at _ _).weaken (by omega)))

def extract (u w m n j : ℕ) :=
  joinAt (w+m) (joinAt w (select u) (select (u+w+m*j)))
    (select (u+w+(m+m)+n*j))
def take (u w m n P Q : ℕ) :=
  let z := compact u w m n
  joinAt P (zeroHigh z (u+w) id)
    (joinAt Q (zeroHigh z (w+m+n) (extract u w m n 0))
      (zeroHigh z (w+m+n) (extract u w m n 1)))

theorem extract_safe (u w m n : ℕ) (hj : i ≤ 1) :
    Accepts (compact u w m n+2) (w+m+n) (extract u w m n i) := by
  have hx := Nat.mul_le_mul_left m hj
  have hy := Nat.mul_le_mul_left n hj
  unfold extract select compact
  exact join_safe (join_safe ((seq_at _ _).weaken (by omega))
    ((seq_at _ _).weaken (by omega))) ((seq_at _ _).weaken (by omega))

def takeRule (u w m n P Q : ℕ) : WireRule (compact u w m n) (work P Q) 2 where
  rows := firstPair
  taps := take u w m n P Q
  live := firstPair_safe _
  before := join_safe (zeroHigh_safe (by omega)
    ((seq_safe _).weaken (by unfold compact; omega)) _)
    (join_safe (zeroHigh_safe (by omega) (extract_safe _ _ _ _ (by decide)) _)
      (zeroHigh_safe (by omega) (extract_safe _ _ _ _ (by decide)) _))

def banks (ha : u+w ≤ P) (hb : w+m+n ≤ Q) (l : Bits u) (k : Bits w)
    (x y : Bits m) (s t : Bits n) : Bits (work P Q) :=
  join (padBits ha (join l k))
    (join (padBits hb (join (join k x) s)) (padBits hb (join (join k y) t)))
def ports (l : Bits u) (k : Bits w) (x y : Bits m) (s t : Bits n) :
    Bits (compact u w m n) := join (join (join l k) (join x y)) (join s t)

theorem put_run (ha : u+w ≤ P) (hb : w+m+n ≤ Q) (l : Bits u) (k : Bits w)
    (x y : Bits m) (s t : Bits n) :
    (putRule ha hb).Maps (banks ha hb l k x y s t) (ports l k x y s t) := by
  intro v hv _
  obtain ⟨hl,hh⟩ := at_join.mp hv
  rw [Nat.zero_add] at hh
  obtain ⟨hx,hy⟩ := at_join.mp hh
  obtain ⟨h₁,hs⟩ := at_join.mp (read_pad hb hx)
  obtain ⟨h₂,ht⟩ := at_join.mp (read_pad hb hy)
  exact ((reads_seq (read_pad ha hl)).joined
    ((reads_at (at_join.mp h₁).2).joined (reads_at (at_join.mp h₂).2))).joined
    ((reads_at hs).joined (reads_at ht))

theorem take_run (ha : u+w ≤ P) (hb : w+m+n ≤ Q) (l : Bits u) (k : Bits w)
    (x y : Bits m) (s t : Bits n) :
    (takeRule u w m n P Q).Maps (ports l k x y s t) (banks ha hb l k x y s t) := by
  intro v hv hr
  have hz := firstPair_run hr
  obtain ⟨hl,hp⟩ := at_join.mp hv
  obtain ⟨hk,hx⟩ := at_join.mp hl
  obtain ⟨hx,hy⟩ := at_join.mp hx
  obtain ⟨hs,ht⟩ := at_join.mp hp
  have hK := (at_join.mp hk).2
  simp only [Nat.zero_add] at hK hx hy hs ht
  have e₁ : Reads v (extract u w m n 0) (join (join k x) s) := by
    simp only [extract,Nat.mul_zero,Nat.add_zero]
    exact ((reads_at hK).joined (reads_at hx)).joined (reads_at hs)
  have e₂ : Reads v (extract u w m n 1) (join (join k y) t) := by
    simp only [extract,Nat.mul_one]
    exact ((reads_at hK).joined (reads_at hy)).joined (reads_at ht)
  exact (out_pad ha hz (reads_seq hk)).joined ((out_pad hb hz e₁).joined (out_pad hb hz e₂))

end FourierSchur.RowExtensionPrinter.Layout

end
end

-- Row Recursion Ledger Stage
section

/-! Physical connection of the binary clock and split printer to the
row-extension prefix. The same output is passed to the strict test of
the two residual lengths, without reading the retained masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5500
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger.Stage
open Model NandCompiler BitCircuit
open RowRecursionPrint
open AppendInsert (Source)
open RowCut (Words)
open RowRecursion (rawBits input tested entry)
open RowRecursionLength (unclocked)
open RowHalvingScale (Shift)
open QueryPhysical (Library)
variable {M r d h w : ℕ} {t G δ : ℝ} {lib : Library} {l : List ℕ}

def route (i : Basis M r d h w) : RowRecursionPrint.Stage.Path M r d h w :=
  ⟨i.1,i.2.1.1.val,i.2.1.2.1,i.2.1.2.2,i.2.2.1,i.2.2.2⟩

theorem padded_code {A : Type} [BitCircuit.Encoding A] {n : ℕ}
    (h : width A ≤ n) (x : A) :
    code (⟨x⟩ : Padded h) = padBits h (code x) := rfl

theorem segment_code (i : Basis M r d h w) :
    code (segment (index i)) = Scan.lower i.1 (zeros 0) := by
  have e : code (0 : BitVec 0) = zeros 0 := funext fun j => Fin.elim0 j
  simp only [segment,HodgeLift.code_prod,e]
  rfl

theorem scan_in (M : ℕ) : width (Low M) ≤ Scan.space M 0 := Scan.left M 0
theorem scan_out (M : ℕ) : width (Fin (M+1) × Low M) ≤ Scan.space M 0 := Scan.right M 0
theorem split_in (M : ℕ) : width (Block M) ≤ Split.room M := Split.left M
theorem split_out (M : ℕ) : width (Block M × Block M) ≤ Split.room M := Split.right M

theorem front_code (i : Basis M r d h w) :
    code (front (M:=M) (scan_in M) (split_in M) (index i)) =
      RowRecursionPrint.Stage.initial (route i) := by
  simp only [front,HodgeLift.code_prod,padded_code,segment_code]
  rfl

theorem back_code (i : Basis M r d h w) :
    code (back (M:=M) (scan_out M) (split_out M) (index i)) =
      RowRecursionPrint.Stage.final (route i) := by
  simp only [back,HodgeLift.code_prod,padded_code,segment_code]
  rfl

def amount (M r d : ℕ) :=
  preCost M r d (Scan.space M 0) (Split.room M) + RowRecursionPrint.Stage.cost M +
    postCost M d (Scan.space M 0) (Split.room M)

theorem block (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (h w : ℕ) :
    Reach (fun i : Basis M r d h w => ket (code (old hd (index i))))
      (fun i => ket (rawBits (d:=d) (by omega) (index i))) (amount M r d) := by
  have hm : 1 ≤ M := by omega
  have a := (pre hd hn (scan_in M) (split_in M)).reindex (index (h:=h) (w:=w))
  have b := (post hd hn (scan_out M) (split_out M)).reindex (index (h:=h) (w:=w))
  simp only [front_code] at a
  simp only [back_code] at b
  have c : Reach (fun i : Basis M r d h w => ket (RowRecursionPrint.Stage.initial (route i)))
      (fun i => ket (RowRecursionPrint.Stage.final (route i))) (RowRecursionPrint.Stage.cost M) := by
    refine ⟨RowRecursionPrint.Stage.room M,le_rfl,le_rfl,Nat.le_add_right _ _,Nat.le_add_right _ _,
      RowRecursionPrint.Stage.gates hm d,RowRecursionPrint.Stage.length_le hm d,fun i => ?_⟩
    rw [ReachPad_self,ReachPad_self]
    exact RowRecursionPrint.Stage.action hm hn (route i)
  exact (a.trans c).trans b

theorem split (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w : ℕ) :
    Reach (unclocked (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (input (by omega) t) (amount M r d) :=
  lift hd ht (block hd hn h w)

def testAmount (M r d : ℕ) := amount M r d+RowRecursion.price M (CosetCode.n M d)

theorem test (hd : 2 ≤ d) (hn : r+d ≤ 2*M) (ht : 0 < t) (h w v : ℕ) :
    Reach (unclocked (M:=M) (r:=r) (d:=d) (h:=h) (w:=w) (by omega) t)
      (tested (by omega) t v) (testAmount M r d) :=
  (split hd hn ht h w).trans (RowRecursionPrint.generated_test (by omega) M r h w v t)

theorem charged (hu : 1 ≤ r+d) (hd : 2 ≤ d) (hs : r+d ≤ 2*M) (ht : 0 < t) (h v : ℕ)
    (hδ : 0 ≤ δ) (hc : Shift lib M (r+d) w hu t G δ l) :
    Step lib (fun ψ : Words (Source M r d h w) => ‖ψ‖) (entry hu) (tested (by omega) t v)
      (G + testAmount M r d) δ l := by
  have a := (shift_first hu hd hs h hδ hc).trans
    (Step.local_gates lib (RowRecursion.Step.of_reach (weight:=fun ψ => ‖ψ‖)
      (test hd hs ht h w v)))
  rw [add_zero,List.append_nil] at a
  exact a

end FourierSchur.RowRecursionLedger.Stage

end
end

-- Row Recursion Print Stage Cost
section

/-! The three printed work banks, even with zero-control, fit the
stable-routing allowance of the ordinary split. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.RowRecursionPrint.Stage
open SmallUniform

theorem stage_bounds {M : ℕ} (hm : 1 ≤ M) :
    cost M + 6*room M ≤ 100000*allowance M ∧ 29*cost M ≤ 2*AppendRoute.fee M := by
  have ha : Split.digitWidth M ≤ bits M+1 := AppendRoute.size_le M
  have h₁ : Split.wordCost M ≤ 100*allowance M := stable_bound hm ha ha
  have h₂ : Split.posCost M ≤ 100*allowance M := stable_bound hm (Nat.le_succ _) ha
  have hb : bits M+1 ≤ (bits M+1)^3 := Nat.le_self_pow (by decide) _
  have h₃ : M*(bits M+1) ≤ allowance M := Nat.mul_le_mul_left _ hb
  have h₄ : bits M+1 ≤ allowance M := hb.trans (Nat.le_mul_of_pos_left _ hm)
  have h₅ : M ≤ allowance M := Nat.le_mul_of_pos_right _ (by positivity)
  have h₆ : M*Split.digitWidth M ≤ allowance M := (Nat.mul_le_mul_left M ha).trans h₃
  have h₇ : Split.muxCost M ≤ 12*allowance M := by
    unfold Split.muxCost countPair
    nlinarith only [h₅,h₆]
  have h₈ : Scan.size M ≤ 20*allowance M := by
    exact (scan_cost_le hm).trans (Nat.mul_le_mul_left _ h₃)
  have hr : room M ≤ cost M := by
    unfold room cost Scan.space Split.room
    have hk : 2 ≤ Scan.size M := Nat.le_add_right _ _
    have hs : 2 ≤ Split.fee M := Nat.le_add_right _ _
    omega
  have hc : cost M ≤ 12000*allowance M := by
    unfold cost Scan.full Scan.span Split.fee Split.length Split.span
    unfold Scan.width Split.digitWidth
    unfold Split.digitWidth at h₆
    omega
  refine ⟨by omega,?_⟩
  change 29*cost M ≤ 2*(15000000*M*(bits M+1)^3)
  rw [Nat.mul_assoc 15000000]
  change 29*cost M ≤ 2*(15000000*allowance M)
  omega

theorem total_bound {M : ℕ} (hm : 1 ≤ M) :
    cost M + 6*room M ≤ 100000*allowance M := (stage_bounds hm).1

theorem cost_bound {M : ℕ} (hm : 1 ≤ M) :
    29*cost M ≤ 2*AppendRoute.fee M := (stage_bounds hm).2

end FourierSchur.RowRecursionPrint.Stage

end
end

-- Row Extension Printer Guard
section

/-! The strict length test and a real controlled conversion for arbitrary
ordered payloads. No input promises are needed on the stopped branch. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Guard
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
open NandCompiler (ket join)
open RowRecursion (overflow pass_spec)
open DiscreteGaussianPrint (emit emit_bounds)
open Control (flat)
open ShuffleLift (slot)
variable {p s M v N : ℕ}

abbrev size (M p s : ℕ) := Heads.span p s (bits M)
abbrev work (M p s : ℕ) := size M p s + (1+memory M)
def table (M p s v : ℕ) :=
  RowRecursionPrint.rows (size M p s) (bits M) p (p+(bits M+s)) (min v M)
theorem safe (M p s v : ℕ) : Live (size M p s) (RowRecursionPrint.count (bits M)) (table M p s v) := by
  apply rows_live <;> unfold size Heads.span <;> omega

def test (M p s v : ℕ) : Circuit (work M p s) :=
  emit (Nat.lt_succ_self _) (safe M p s v) (output_lt _ _)
theorem test_fee (M p s v : ℕ) : (test M p s v).length ≤ 12*RowRecursionPrint.count (bits M)+1 :=
  (emit_bounds (Nat.lt_succ_self _) (safe M p s v) (output_lt _ _)).2

def raw (t : Bits p) (i j : Fin (M+1)) (x y : Bits s) :=
  Heads.pair (bits M) t i.val j.val x y

theorem test_run (v : ℕ) (t : Bits p) (i j : Fin (M+1)) (x y : Bits s) :
    let z := raw t i j x y
    run (test M p s v) (ket (latched z false (memory M))) =
      ket (latched z (overflow v i j) (memory M)) := by
  intro z
  rw [← Bool.false_xor (overflow v i j)]
  refine xor_run (Nat.lt_succ_self _) (safe M p s v) (output_lt _ _) z false (overflow v i j) ?_
  intro u hu hr
  have ha : AtBits u 0 z := fun a => by rw [Nat.zero_add]; exact hu a
  have hb := (at_join.mp ha).2
  rw [Nat.zero_add] at hb
  obtain ⟨hx,hy⟩ := at_join.mp hb
  have ex : Encodes u (bits M) (fun b => p+b) i.val :=
    fun b h => (at_join.mp hx).1 ⟨b,h⟩
  have ey : Encodes u (bits M) (fun b => p+(bits M+s)+b) j.val :=
    fun b h => (at_join.mp hy).1 ⟨b,h⟩
  have hM : M < 2^bits M := Nat.le_pow_clog (by decide) _
  have hm : ∀ k : Fin (M+1), min v M < k.val ↔ v < k.val := fun k => by omega
  exact (rows_result hr ex ey (by omega) (by omega) (by omega)).trans
    (by simp only [overflow,hm])

theorem strict (h : work M p s ≤ N) : size M p s < N :=
  lt_of_lt_of_le (show size M p s < work M p s by unfold work; omega) h

def prepare (v : ℕ) (h : work M p s ≤ N) :=
  widen (h.trans (Nat.le_add_right _ 3)) (test M p s v) ++ route (strict h)

theorem prepare_run (v : ℕ) (h : work M p s ≤ N)
    (t : Bits p) (i j : Fin (M+1)) (x y : Bits s) :
    run (prepare v h) (ReachPad ((strict h).le.trans (Nat.le_add_right _ 3))
      (ket (raw t i j x y))) =
      skipSlot N (overflow v i j) (ReachPad (strict h).le (ket (raw t i j x y))) := by
  have h₁ := h.trans (Nat.le_add_right _ 3)
  rw [prepare,run_append,← ReachPad_comp (Nat.le_add_right (size M p s) (1+memory M)) h₁,
    widen_run,latched_zero,test_run,← latched_pad,ReachPad_comp,route_run]

abbrev extra (M p s v : ℕ) := Heads.bank p s (bits M) (bits v)
abbrev room (M p s v : ℕ) := max (work M p s) (extra M p s v)
theorem old (M p s v : ℕ) : size M p s ≤ room M p s v :=
  (strict (le_max_left (work M p s) (extra M p s v))).le
theorem new (M p s v : ℕ) : size v p s ≤ room M p s v :=
  (Heads.right _ _ (bits M) _).trans (le_max_right _ _)
def child (hp : 0<p) (M s v : ℕ) : Circuit (room M p s v) :=
  widen (le_max_right _ _) (Heads.circuit hp s (bits M) (bits v))
def gates (hp : 0<p) (M s v : ℕ) : Circuit (room M p s v+3) :=
  prepare v (le_max_left (work M p s) (extra M p s v)) ++
    parkCircuit (child hp M s v) ++ finish (room M p s v)
theorem silent (hp : 0<p) (M s v : ℕ) : quiet (child hp M s v) :=
  quiet_widen _ (Heads.silent hp s (bits M) (bits v))

theorem active (hp : 0<p) (v : ℕ) (t : Bits p) (i j : Fin (M+1)) (x y : Bits s)
    (hi : i.val ≤ v) (hj : j.val ≤ v) :
    run (child hp M s v) (ReachPad (old M p s v) (ket (raw t i j x y))) =
      ReachPad (new M p s v) (ket (Heads.pair (bits v) t i.val j.val x y)) := by
  have ha := Heads.left p s (bits M) (bits v)
  have hb := le_max_right (work M p s) (extra M p s v)
  have hm : M < 2^bits M := Nat.le_pow_clog (by decide) _
  have hv : v < 2^bits v := Nat.le_pow_clog (by decide) _
  rw [raw,child,← ReachPad_comp ha hb,widen_run,
    Heads.action hp t x y (by omega) (by omega) (by omega) (by omega),ReachPad_comp]

theorem action (hp : 0<p) (v : ℕ) (t : Bits p) (i j : Fin (M+1)) (x y : Bits s) :
    let b := overflow v i j
    let z := ReachPad (old M p s v) (ket (raw t i j x y))
    let z' := ReachPad (new M p s v) (ket (Heads.pair (bits v) t i.val j.val x y))
    let a := ReachPad ((old M p s v).trans (Nat.le_add_right _ 3)) (ket (raw t i j x y))
    let a' := slot (flat (room M p s v+2) 1) (fun _ => b)
      (ReachPad (Nat.le_add_right _ 2) (if b then z else z'))
    run (gates hp M s v) a = a' ∧ run (dagger (gates hp M s v)) a' = a := by
  intro b z z' a a'
  have e : run (gates hp M s v) a = a' := by
    unfold gates a a' z b z'
    rw [run_append,run_append,prepare_run,parkCircuit_run (silent hp M s v),finish_run]
    split
    · rfl
    · rename_i h
      obtain ⟨hi,hj⟩ := (pass_spec _ _ _).mp (Bool.eq_false_iff.mpr h)
      rw [active hp v t i j x y hi hj]
  exact ⟨e,by rw [run_dagger,← e,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.RowExtensionPrinter.Guard

end
end

-- Small Uniform Chronology Skip Load
section

/-! # The mismatch bit coherently tags the entire padded register -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

open NandCompiler (left right join_left join_right)

theorem observe_fill (h : n≤N) (x : Bits n) (j : ℕ) :
    observe (Reach.zeroFill N x) j = observe x j := by
  by_cases hj : j<N
  · rw [observe,dif_pos hj]
    rfl
  · rw [observe,dif_neg hj,observe,dif_neg (by omega)]

theorem observe_blank (x : Bits n) {j : ℕ} (h : n ≤ j) : observe x j = false :=
  dif_neg (Nat.not_lt.mpr h)

theorem observe_skip (x : Bits V) (s : Bool) (j : ℕ) :
    observe (join x (skipper s)) j = if j=V then s else observe x j := by
  by_cases hj : j<V
  · rw [if_neg (ne_of_lt hj),observe,dif_pos (by omega),observe,dif_pos hj]
    exact join_left _ _ ⟨j,hj⟩
  rw [observe_blank x (le_of_not_gt hj)]
  by_cases hz : j<V+3
  · let i : Fin 3 := ⟨j-V,by omega⟩
    have he : V+i.val = j := Nat.add_sub_of_le (le_of_not_gt hj)
    have ht : (⟨j,hz⟩ : Fin (V+3)) = right V 3 i := Fin.ext he.symm
    have hf : i=0 ↔ j=V := by
      rw [Fin.ext_iff]
      change j-V=0 ↔ _
      omega
    rw [observe,dif_pos hz,ht,join_right]
    simp only [skipper,hf]
  · rw [observe_blank _ (le_of_not_gt hz),if_neg (by omega)]

theorem skipRoom (V w : ℕ) : V+3≤skipWidth V w := by unfold skipWidth; omega

def armed (w : ℕ) (h : n≤V) (s : Bool) (x : Space n) : Space (skipWidth V w) :=
  ReachPad (skipRoom V w) (skipSlot V s (ReachPad h x))

theorem skipTag_run {j : ℕ} (ha : w≤V) (hn : n≤V)
    (hj : j<2^w) (hk : k<2^w) (x : Bits n) (hx : Encodes (observe x) w id j)
    (hb : n ≤ skipWidth V w) :
    run (skipTag ha k) (ReachPad hb (ket x)) = armed w hn (!decide (j=k)) (ket x) := by
  let X := Reach.zeroFill (skipWidth V w) x
  have hz : Blank (observe X) (V+3) (skipFee w) := by
    intro i hi
    unfold X
    rw [observe_fill hb]
    exact observe_blank _ (by omega)
  obtain ⟨v,y,hd,hr,hu,he,hc⟩ :=
    window_run (skipWin ha) (skipRows_safe w k) (skipOutput_before w) X hz
  have hv : Encodes v w id j := by
    intro i hi
    rw [id,hd _ hi,Nat.zero_add]
    exact (observe_fill hb x i).trans (hx _ hi)
  have hp : observe y V = !decide (j=k) := by
    have hx' : observe X V = false := (observe_fill hb _ _).trans (observe_blank x hn)
    simpa only [Nat.add_zero,hx',Bool.false_xor,skipRows_run hj hk hv hr] using he 0 (by decide)
  rw [ReachPad_ket]
  refine hu.trans ?_
  rw [armed,ReachPad_ket,skipSlot_ket,ReachPad_ket]
  apply congrArg ket
  change y = Reach.zeroFill _ (join (Reach.zeroFill V x) (skipper (!decide (j=k))))
  funext i
  rw [← observe_at y,← observe_at (Reach.zeroFill _ _),observe_fill (skipRoom V w),observe_skip,
    observe_fill hn]
  split
  · rename_i hi
    rw [hi,hp]
  · exact (hc i.val (by omega)).trans (observe_fill hb _ _)

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer Bank
section

/-! The header and digit bank have an explicit row-major layout. Every tap
and every NAND row is a function of integer sizes and the row index. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model SmallUniform RowRecursionPrint
open RowRecursionPrint.Split (digitWidth)
open LabelConversion (Packed)
open BitCircuit (code)
open NandCompiler (join)
variable {M n m w t p q z : ℕ} {f : Bool} {v : ℕ → Bool}

abbrev dim (n : ℕ) := Nat.clog 2 n
def span (M n : ℕ) := bits M + M*dim n
def packet (k : Fin (M+1)) (x : Fin M → Fin n) : Bits (span M n) :=
  join (code k) (code (⟨x⟩ : Packed M (Fin n)))
def clock (z M : ℕ) := zeroHigh z (bits M) id
def readAt (z M n i : ℕ) := zeroHigh z (dim n) (wordAt (bits M) (dim n) i)
def start (z M i : ℕ) := z+2+fee (digitWidth M)*i
def amount (M : ℕ) := 2+fee (digitWidth M)*M
def keys (z M : ℕ) : DataBank := fun i => digit (start z M i) (digitWidth M)
def part (z M n : ℕ) (f : Bool) (t p q i : ℕ) :=
  let X := readAt z M n i
  let Y := fixedWord z t
  cell (start z M i) z (digitWidth M) i p q (clock z M)
    (if f then Y else X) (if f then X else Y) X
def rows (z M n : ℕ) (f : Bool) (t p q : ℕ) :=
  concatAt 2 firstPair (tile (fee (digitWidth M)) (part z M n f t p q))

theorem rows_safe (M n : ℕ) (f : Bool) (t p q : ℕ) :
    Live (span M n) (amount M) (rows (span M n) M n f t p q) := by
  apply concat_safe (firstPair_safe _)
  apply tile_safe
  intro i hi
  let z := span M n
  have h : z+2 ≤ start z M i := Nat.le_add_right _ _
  have hx : Accepts (start z M i) (digitWidth M) (readAt z M n i) :=
    zeroHigh_safe (by omega) (((wordAt_before (bits M) M (dim n)) i hi).weaken
      (show z ≤ _ by omega)) _
  have hy := (fixedWord_safe z t (digitWidth M)).weaken h
  have hk : Accepts (start z M i) (digitWidth M) (clock z M) :=
    zeroHigh_safe (by omega) ((seq_safe _).weaken ((Nat.le_add_right _ _).trans
      (show z ≤ start z M i by omega))) _
  cases f
  · exact cell_safe h hk hx hy hx i p q
  · exact cell_safe h hk hy hx hx i p q

theorem out_safe (z M : ℕ) (h : m ≤ 2*M+1) :
    Available (z+amount M) M (dim m) (keys z M) := by
  intro i hi j hj
  have he : dim m ≤ digitWidth M := Nat.clog_mono_right 2 h
  refine (digit_before (start z M i) (digitWidth M) _ (hj.trans_le he)).trans_le ?_
  unfold start amount
  rw [Nat.add_assoc (z+2),← Nat.mul_succ,← Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _

def rule (M n m : ℕ) (hm : m ≤ 2*M+1) (f : Bool) (t p q : ℕ) :
    WireRule (span M n) (span M m) (amount M) where
  rows := rows (span M n) M n f t p q
  taps := joinAt (bits M) id (interleave (dim m) (keys (span M n) M))
  live := rows_safe _ _ _ _ _ _
  before := join_safe ((seq_safe _).weaken (by unfold span; omega))
    (interleave_safe (out_safe _ M hm))

def branch (f : Bool) (x t : ℕ) : Prop := if f then t < x else x < t
open scoped Classical

variable {X K : ℕ → ℕ} {x y i k : ℕ}
theorem apply_cell (hx : Encodes v w X x) (ht : t < 2^w) (lx : x < 2^w)
    (hk : Encodes v w K k) (lk : k < 2^w) (hz : FixedPair v z)
    (li : i < 2^w) (ly : y < 2^w)
    (he : i < k → BitVec.ofNat w x +
      BitVec.ofNat w (if branch f x t then p else q) = BitVec.ofNat w y)
    (hs : k ≤ i → y = 0)
    (hr : Runs n (fee w) (cell n z w i p q K
      (if f then fixedWord z t else X) (if f then X else fixedWord z t) X) v) :
    Encodes v w (digit n w) y := by
  cases f
  · exact cell_run hz hk hx (fixedWord_run hz t w) hx lx ht li lk ly
      (by simpa [branch] using he) hs hr
  · exact cell_run hz hk (fixedWord_run hz t w) hx hx ht lx li lk ly
      (by simpa [branch] using he) hs hr

theorem rule_run {k : Fin (M+1)} {x : Fin M → Fin n} {y : Fin M → Fin m}
    (hn : n ≤ 2*M+1) (hm : m ≤ 2*M+1) (ht : t ≤ 2*M)
    (he : ∀ i : Fin M, i.val < k.val → BitVec.ofNat (digitWidth M) (x i).val +
      BitVec.ofNat (digitWidth M) (if branch f (x i).val t then p else q) =
        BitVec.ofNat (digitWidth M) (y i).val)
    (hs : ∀ i : Fin M, k.val ≤ i.val → (y i).val = 0) :
    (rule M n m hm f t p q).Maps (packet k x) (packet k y) := by
  intro v hv hr
  obtain ⟨hk,hx⟩ := at_join.mp hv
  rw [Nat.zero_add] at hx
  obtain ⟨hz,hr⟩ := concat_run hr
  let z := span M n
  have hh := reads_seq hk
  have E := (reads_word (fin_numbered k)).mp hh
  have hK := zeroHigh_nat (show k.val < 2^bits M from k.isLt.trans_le
    (Nat.le_pow_clog (by decide) _)) (firstPair_run hz) E (digitWidth M)
  apply hh.joined
  apply reads_packed (x:=(⟨y⟩ : Packed M (Fin m)))
  intro i
  have e : Encodes v (dim n) (wordAt (bits M) (dim n) i.val) (x i).val :=
    (reads_word (fin_numbered (x i))).mp (reads_packed_at (x:=(⟨x⟩ : Packed M (Fin n))) hx i)
  have hX := zeroHigh_nat ((x i).isLt.trans_le (Nat.le_pow_clog (by decide) _))
    (firstPair_run hz) e (digitWidth M)
  have hw : 2*M < 2^digitWidth M := Nat.le_pow_clog (by decide) _
  have hy := apply_cell (f:=f) (p:=p) (q:=q) (n:=start z M i.val)
    hX (ht.trans_lt hw) ((x i).isLt.trans_le (hn.trans hw)) hK
    (by omega) (firstPair_run hz) (show i.val < _ by omega)
    ((y i).isLt.trans_le (hm.trans hw)) (he i) (hs i) (tile_run hr i.val i.isLt)
  exact (reads_word (fin_numbered (y i))).mpr
    (fun j hj => hy j (hj.trans_le (Nat.clog_mono_right 2 hm)))

end FourierSchur.RowExtensionPrinter

end
end

-- Row Extension Printer Layout TM
section

/-! The reordering and its adjoint are printed by a single binary machine. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Layout
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open NandCompiler (ket)
variable {u w m n P Q : ℕ} {U W M N A B : ℕ → ℕ}

def room (u w m n P Q : ℕ) := work P Q + compact u w m n + 2 + 1
theorem before (u w m n P Q : ℕ) : work P Q ≤ room u w m n P Q := by unfold room; omega
theorem after (u w m n P Q : ℕ) : compact u w m n ≤ room u w m n P Q := by unfold room; omega
theorem positive (ha : u+w ≤ P) (hw : 0<w) (Q : ℕ) : 0 < work P Q := by unfold work; omega
theorem nonempty (hw : 0<w) (u m n : ℕ) : 0 < compact u w m n := by unfold compact; omega

def circuit (hw : 0<w) (ha : u+w ≤ P) (hb : w+m+n ≤ Q) : Circuit (room u w m n P Q) :=
  wireBridge (putRule ha hb) (takeRule u w m n P Q) (positive ha hw Q) (nonempty hw _ _ _)
    (Nat.lt_succ_self _)
theorem silent (hw : 0<w) (ha : u+w ≤ P) (hb : w+m+n ≤ Q) : quiet (circuit hw ha hb) :=
  quiet_wireBridge (putRule ha hb) (takeRule u w m n P Q) (positive ha hw Q)
    (nonempty hw _ _ _) (Nat.lt_succ_self _)
theorem price (hw : 0<w) (ha : u+w ≤ P) (hb : w+m+n ≤ Q) :
    (circuit hw ha hb).length ≤ 48+work P Q+2*compact u w m n :=
  (wireBridge_fee (putRule ha hb) (takeRule u w m n P Q) (positive ha hw Q)
    (nonempty hw _ _ _) (Nat.lt_succ_self _)).2
theorem run_layout (hw : 0<w) (ha : u+w ≤ P) (hb : w+m+n ≤ Q)
    (l : Bits u) (k : Bits w) (x y : Bits m) (s t : Bits n) :
    run (circuit hw ha hb)
      (ReachPad (before u w m n P Q) (ket (banks ha hb l k x y s t))) =
      ReachPad (after u w m n P Q) (ket (ports l k x y s t)) :=
  wireBridge_run (positive ha hw Q) (nonempty hw u m n) (Nat.lt_succ_self _)
    (before u w m n P Q) (after u w m n P Q) (put_run ha hb l k x y s t)
    (take_run ha hb l k x y s t)

theorem compact_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N) :
    Fast (fun q => compact (U q) (W q) (M q) (N q)) :=
  nplus (nplus (nplus hu hw) (nplus hm hm)) (nplus hn hn)
theorem work_fast (ha : Fast A) (hb : Fast B) : Fast (fun q => work (A q) (B q)) :=
  nplus ha (nplus hb hb)
theorem room_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N)
    (ha : Fast A) (hb : Fast B) :
    Fast (fun q => room (U q) (W q) (M q) (N q) (A q) (B q)) :=
  nplus (nplus (nplus (work_fast ha hb) (compact_fast hu hw hm hn)) (fast_const 2)) (fast_const 1)
theorem select_fast (ha : Fast A) : TableBits (fun q => select (A q)) :=
  fun {_} hj => nplus ha hj
theorem put_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N)
    (ha : Fast A) (hb : Fast B) :
    TableBits (fun q => put (U q) (W q) (M q) (N q) (A q) (B q)) :=
  joinAt_fast (nplus (nplus hu hw) (nplus hm hm))
    (joinAt_fast (nplus hu hw) (A:=fun _ => id) (fun {_} hi => hi)
      (joinAt_fast hm (select_fast (nplus ha hw)) (select_fast (nplus (nplus ha hb) hw))))
    (joinAt_fast hn (select_fast (nplus ha (nplus hw hm)))
      (select_fast (nplus (nplus ha hb) (nplus hw hm))))
theorem extract_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N) (i : ℕ) :
    TableBits (fun q => extract (U q) (W q) (M q) (N q) i) :=
  joinAt_fast (nplus hw hm)
    (joinAt_fast hw (select_fast hu) (select_fast (nplus (nplus hu hw) (nprod hm (fast_const i)))))
    (select_fast (nplus (nplus (nplus hu hw) (nplus hm hm)) (nprod hn (fast_const i))))
theorem take_fast (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N)
    (ha : Fast A) (hb : Fast B) :
    TableBits (fun q => take (U q) (W q) (M q) (N q) (A q) (B q)) := by
  have hz := compact_fast hu hw hm hn
  have hx := nplus (nplus hw hm) hn
  intro i hi
  exact joinAt_fast ha (zeroHigh_fast hz (nplus hu hw) (S:=fun _ => id) (fun {_} hi => hi))
    (joinAt_fast hb (zeroHigh_fast hz hx (extract_fast hu hw hm hn 0))
      (zeroHigh_fast hz hx (extract_fast hu hw hm hn 1))) hi

theorem print (hu : Fast U) (hw : Fast W) (hm : Fast M) (hn : Fast N) (ha : Fast A) (hb : Fast B)
    (h : ∀ q, 0<W q) (j : ∀ q, U q+W q ≤ A q) (l : ∀ q, W q+M q+N q ≤ B q) :
    Uniform parameters (fun q => room (U q) (W q) (M q) (N q) (A q) (B q))
      (fun q => circuit (h q) (j q) (l q)) := by
  have f := TMPair.unpair.fst
  apply wireBridge_print (work_fast ha hb) (compact_fast hu hw hm hn) (fast_const 2)
    (room_fast hu hw hm hn ha hb)
    (r:=fun q => putRule (j q) (l q)) (s:=fun q => takeRule _ _ _ _ _ _)
  · exact ⟨firstPair_fast,put_fast (hu.comp f) (hw.comp f) (hm.comp f) (hn.comp f)
      (ha.comp f) (hb.comp f)⟩
  · exact ⟨firstPair_fast,take_fast (hu.comp f) (hw.comp f) (hm.comp f) (hn.comp f)
      (ha.comp f) (hb.comp f)⟩

end FourierSchur.RowExtensionPrinter.Layout

end
end

-- Row Extension Printer Load
section

/-! Load an unpadded lower pair and the two upper packets. Their first
header supplies the clock used by the lower scan. The reverse taps discard
only the common clock and zero padding. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Load
open Model SmallUniform RowRecursionPrint
open NandCompiler (join)
open Layout (read_pad out_pad select)
variable {u w n P Q : ℕ}

def compact (u w n : ℕ) := u+((w+n)+(w+n))
def push (u w n P Q : ℕ) :=
  let z := compact u w n
  joinAt P (zeroHigh z (u+w) (joinAt u id (select u)))
    (joinAt Q (zeroHigh z (w+n) (select u)) (zeroHigh z (w+n) (select (u+(w+n)))))
def pull (u w n P Q : ℕ) :=
  joinAt u id (joinAt (w+n) (select P) (select (P+Q)))

def pushRule (u w n P Q : ℕ) : WireRule (compact u w n) (Layout.work P Q) 2 where
  rows := firstPair
  taps := push u w n P Q
  live := firstPair_safe _
  before := by
    unfold push compact select Layout.work
    exact join_safe (zeroHigh_safe (by omega) (join_safe
      ((seq_safe _).weaken (by omega)) ((seq_at _ _).weaken (by omega))) _)
      (join_safe (zeroHigh_safe (by omega) ((seq_at _ _).weaken (by omega)) _)
        (zeroHigh_safe (by omega) ((seq_at _ _).weaken (by omega)) _))

def pullRule (ha : u+w ≤ P) (hb : w+n ≤ Q) :
    WireRule (Layout.work P Q) (compact u w n) 2 where
  rows := firstPair
  taps := pull u w n P Q
  live := firstPair_safe _
  before := by
    unfold pull compact select Layout.work
    exact join_safe ((seq_safe _).weaken (by omega)) (join_safe
      ((seq_at _ _).weaken (by omega)) ((seq_at _ _).weaken (by omega)))

def flat (l : Bits u) (k : Bits w) (x y : Bits n) : Bits (compact u w n) :=
  join l (join (join k x) (join k y))

def banks (ha : u+w ≤ P) (hb : w+n ≤ Q) (l : Bits u) (k : Bits w) (x y : Bits n) :
    Bits (Layout.work P Q) :=
  join (padBits ha (join l k)) (join (padBits hb (join k x)) (padBits hb (join k y)))

theorem push_run (ha : u+w ≤ P) (hb : w+n ≤ Q) (l : Bits u) (k : Bits w) (x y : Bits n) :
    (pushRule u w n P Q).Maps (flat l k x y) (banks ha hb l k x y) := by
  intro v hv hr
  have hz := firstPair_run hr
  obtain ⟨hl,hp⟩ := at_join.mp hv
  rw [Nat.zero_add] at hp
  obtain ⟨hx,hy⟩ := at_join.mp hp
  exact (out_pad ha hz ((reads_seq hl).joined (reads_at (at_join.mp hx).1))).joined
    ((out_pad hb hz (reads_at hx)).joined (out_pad hb hz (reads_at hy)))

theorem pull_run (ha : u+w ≤ P) (hb : w+n ≤ Q) (l : Bits u) (k : Bits w) (x y : Bits n) :
    (pullRule ha hb).Maps (banks ha hb l k x y) (flat l k x y) := by
  intro v hv _
  obtain ⟨hl,hp⟩ := at_join.mp hv
  rw [Nat.zero_add] at hp
  obtain ⟨hx,hy⟩ := at_join.mp hp
  exact (reads_seq (at_join.mp (read_pad ha hl)).1).joined
    ((reads_at (read_pad hb hx)).joined (reads_at (read_pad hb hy)))

end FourierSchur.RowExtensionPrinter.Load

end
end

-- Row Extension Printer Ports
section

/-! Adapters to the original typed API. The maps below reindex the
abstract function encoding into the explicit row-major layout. The
physical printer uses only the latter on its external wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Ports
open Model BitCircuit RoutingCircuit LabelConversion
open NandCompiler (ket)
open RowRecursionLedger.Stage (old)
open RowRecursionSplit (pairTarget)
open RowRecursion (Upper rawBits)
open AppendRoute (Digit)
open RowRecursionPrint (bits)
open RowRecursionPrint.Stage (allowance)
variable {M r d : ℕ}

def front (hd : 2 ≤ d) (i : Upper M r d) :=
  let a := old hd i
  ((Packed.mk a.1.1, Packed.mk a.1.2),
    (a.2.1.1,Packed.mk a.2.1.2),(a.2.2.1,Packed.mk a.2.2.2))

def back (hd : 2 ≤ d) (i : Upper M r d) :=
  let a := pairTarget hd i
  (((((a.1.1.1,Packed.mk a.1.1.2.1),Packed.mk a.1.1.2.2),a.1.2.1),
    (Packed.mk a.1.2.2.1,Packed.mk a.1.2.2.2)),
    (a.2.1.1,Packed.mk a.2.1.2),(a.2.2.1,Packed.mk a.2.2.2))

theorem compress (hd : 2 ≤ d) :
    From (old (M:=M) (r:=r) hd) (front hd) 0 := by
  have h := From.self (old (M:=M) (r:=r) hd)
  have f := pack_cost_zero M (Digit M)
  have g := pack_cost_zero M (Fin (r+d))
  exact ((h.fst.fst.map f).pair (h.fst.snd.map f)).pair
    ((h.snd.fst.fst.pair (h.snd.fst.snd.map g)).pair
      (h.snd.snd.fst.pair (h.snd.snd.snd.map g)))

theorem expand (hd : 2 ≤ d) :
    From (front (M:=M) (r:=r) hd) (old hd) 0 := by
  have h := From.self (front (M:=M) (r:=r) hd)
  have f := unpack_cost_zero M (Digit M)
  have g := unpack_cost_zero M (Fin (r+d))
  exact ((h.fst.fst.map f).pair (h.fst.snd.map f)).pair
    ((h.snd.fst.fst.pair (h.snd.fst.snd.map g)).pair
      (h.snd.snd.fst.pair (h.snd.snd.snd.map g)))

theorem collect (hd : 2 ≤ d) :
    From (pairTarget (M:=M) (r:=r) hd) (back hd) 0 := by
  have h := From.self (pairTarget (M:=M) (r:=r) hd)
  have f := pack_cost_zero M (Digit M)
  have g := pack_cost_zero M (Fin d)
  have a := ((h.fst.fst.fst.pair (h.fst.fst.snd.fst.map f)).pair
    (h.fst.fst.snd.snd.map f)).pair h.fst.snd.fst
  have b := (h.fst.snd.snd.fst.map f).pair (h.fst.snd.snd.snd.map f)
  exact (a.pair b).pair ((h.snd.fst.fst.pair (h.snd.fst.snd.map g)).pair
    (h.snd.snd.fst.pair (h.snd.snd.snd.map g)))

theorem release (hd : 2 ≤ d) :
    From (back (M:=M) (r:=r) hd) (pairTarget hd) 0 := by
  have h := From.self (back (M:=M) (r:=r) hd)
  have f := unpack_cost_zero M (Digit M)
  have g := unpack_cost_zero M (Fin d)
  have a := h.fst.fst.fst.fst.fst.pair
    ((h.fst.fst.fst.fst.snd.map f).pair (h.fst.fst.fst.snd.map f))
  have b := h.fst.fst.snd.pair ((h.fst.snd.fst.map f).pair (h.fst.snd.snd.map f))
  exact (a.pair b).pair ((h.snd.fst.fst.pair (h.snd.fst.snd.map g)).pair
    (h.snd.snd.fst.pair (h.snd.snd.snd.map g)))

theorem estimates (hm : 1 ≤ M) (hn : r+d ≤ 2*M) :
    bits M ≤ allowance M ∧ M*AppendRoute.size M ≤ allowance M ∧
      M*Nat.clog 2 (r+d) ≤ allowance M ∧ M*Nat.clog 2 d ≤ allowance M := by
  have he : M*(bits M+1) ≤ allowance M :=
    Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)
  have f : M*AppendRoute.size M ≤ allowance M :=
    (Nat.mul_le_mul_left M (AppendRoute.size_le M)).trans he
  have g : bits M+1 ≤ allowance M := (Nat.le_mul_of_pos_left _ hm).trans he
  exact ⟨Nat.le_of_succ_le g,f,(Nat.mul_le_mul_left M
    (Nat.clog_mono_right 2 (hn.trans (Nat.le_succ _)))).trans f,
    (Nat.mul_le_mul_left M (Nat.clog_mono_right 2 (show d ≤ 2*M+1 by omega))).trans f⟩

theorem enter (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun i : Upper M r d => ket (code (old hd i)))
      (fun i => ket (code (front hd i))) (60*allowance M) := by
  apply (Reach.of_from (compress hd) (expand hd)).mono
  obtain ⟨ha,hb,hc,_⟩ := estimates hm hn
  simp only [AppendInsert.Bus,AppendRoute.Reg,width_product,width_function,packed_width,
    Fintype.card_fin]
  change 192*(0+0)+3*((M*AppendRoute.size M+M*AppendRoute.size M+
    (bits M+M*Nat.clog 2 (r+d)+(bits M+M*Nat.clog 2 (r+d))))+
    (M*AppendRoute.size M+M*AppendRoute.size M+
    (bits M+M*Nat.clog 2 (r+d)+(bits M+M*Nat.clog 2 (r+d))))) ≤ _
  omega

theorem exit (hm : 1 ≤ M) (hd : 2 ≤ d) (hn : r+d ≤ 2*M) :
    Reach (fun i : Upper M r d => ket (code (back hd i)))
      (fun i => ket (rawBits (d:=d) (by omega) i)) (60*allowance M) := by
  have e := Reach.of_from (release (M:=M) (r:=r) hd) (collect hd)
  simp only [RowRecursionSplit.pair_target_code] at e
  apply e.mono
  obtain ⟨ha,hb,_,hc⟩ := estimates hm hn
  simp only [RowRecursion.TagReg,AppendInsert.Bus,AppendRoute.Reg,width_product,width_function,
    packed_width,Fintype.card_fin]
  change 192*(0+0)+3*((bits M+M*AppendRoute.size M+M*AppendRoute.size M+bits M+
    (M*AppendRoute.size M+M*AppendRoute.size M)+
    (bits M+M*Nat.clog 2 d+(bits M+M*Nat.clog 2 d)))+
    (bits M+(M*AppendRoute.size M+M*AppendRoute.size M)+
    (bits M+(M*AppendRoute.size M+M*AppendRoute.size M))+
    (bits M+M*Nat.clog 2 d+(bits M+M*Nat.clog 2 d)))) ≤ _
  omega

end FourierSchur.RowExtensionPrinter.Ports

end
end

-- Row Recursion Ledger Stage Joined
section

/-! Integrate the explicit clock restoration, stable compaction and
overflow circuits in the extension. No increase in the ordinary charge
or tensor-call transcript is needed for the generated prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5400
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursionLedger.Stage
open Model NandCompiler AppendInsert QueryPhysical
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (entry ideal splitPrice tested_error linearPrice totalPrice clean_flag
  eight_errors packed_norm)
variable {M r d Δ h w : ℕ} {A B L G δ : ℝ} {lib : Library} {l : List ℕ}

theorem within (hm : 1 ≤ M) (hn : r+d ≤ 2*M) : testAmount M r d ≤ splitPrice M :=
  Nat.add_le_add (fits (n:=RowRecursionPrint.Scan.space M 0) (m:=RowRecursionPrint.Split.room M)
    (B:=RowRecursionPrint.Stage.cost M) hm hn (RowRecursionPrint.Stage.total_bound hm))
    (RowRecursion.price_bound (d:=d) hm (by omega))

theorem ready (hL : 1 ≤ L) (hC : (M:ℝ) ≤ Real.exp (B*L))
    (hA : 840+5*B+A ≤ L) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ r+2*Δ)
    (hs : r+(2*Δ+h) ≤ 2*M) (hδ : 0 ≤ δ)
    (hc : Shift lib M (r+2*Δ) w (by omega) (parameter L Δ) G δ l) :
    Step lib (fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖) (entry (by omega))
      (ideal (by omega) (parameter L Δ) (cutoff M (r+2*Δ) w))
      ((RowRecursionLength.cost M:ℝ)+G+splitPrice M) (δ + Real.exp (-A*L)) l := by
  have a := charged (M:=M) (r:=r) (d:=2*Δ) (by omega : 1 ≤ r+2*Δ) (by omega : 2 ≤ 2*Δ) (by omega)
    (zero_lt_one.trans (parameter_gt hL hΔ)) h (cutoff M (r+2*Δ) w) hδ hc
  have b := a.trans (Step.local_gates lib (RowRecursion.Step.of_norm (tested_error hL hC hA hΔ hu hs)))
  rw [List.append_nil,add_zero] at b
  obtain ⟨N,hx,hy,c,j,hj,hb,he⟩ := b
  have hprice : (testAmount M r (2*Δ):ℝ) ≤ splitPrice M :=
    Nat.cast_le.mpr (within (by omega) (by omega))
  exact ⟨N,hx,hy,c,j,hj.trans (add_le_add (le_add_of_nonneg_left
    (Nat.cast_nonneg (RowRecursionLength.cost M))) hprice),hb,he⟩

theorem assemble (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A →
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE lF : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    0 ≤ η → Encoder lib M (2*Δ+h) v (by omega) E η lE →
    Fourier lib (2*Δ*v) w g (δ/80) lF →
    Extend lib M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF) ∧
    (η ≤ δ → Extend (Under lib) M r (2*Δ) h w (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF)) := by
  obtain ⟨C,c,decode⟩ := projected_uniform B hB
  refine ⟨C,c,?_⟩
  intro A ha lib l₁ l₂ l₃ l₄ lE lF M r Δ h w L g G₁ G₂ G₃ G₄ E η hL hb hA hΔ hu hs t v δ hv hvw hn c₁ c₂ c₃ c₄ hη child hf
  have hl : 1 ≤ L := by linarith
  have hd : 2 ≤ 2*Δ := by omega
  have hr : r+2*Δ ≤ 2*M := by omega
  have ht : 1 < t := parameter_gt hl hΔ
  have ht' := zero_lt_one.trans ht
  have hδ : 0 ≤ δ := (Real.exp_pos _).le
  have he : ((2*Δ*v:ℕ):ℝ) ≤ Real.exp (B*L) := (Nat.cast_le.mpr hn).trans hb
  let wt := fun ψ : Words (Source M r (2*Δ) h w) => ‖ψ‖
  have f := ready hl hb hA hΔ hu hs hδ c₁
  have dm := decode (A:=A+1) (by linarith) hd hv hvw hl (by linarith) he hδ c₂ hf (r:=r) (h:=h) (W:=w)
  have ds : Step lib wt (packed (M:=M) (h:=h) (w:=w) (r:=r) (by omega : 1 ≤ 2*Δ) t v) (decoded t v)
      (G₂ + (RowRecursionBoundary.price M (2*Δ*v) (2*Δ) + (3*g+C*(2*Δ*v:ℕ)*L^c))) (δ+δ) (l₂.reverse ++ (triple lF).reverse) := by
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := dm.circuit
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => ?_⟩
    have eq := e (fun _ : Unit => ψ) (fun _ => 1)
    simp only [Fintype.sum_unique,one_smul] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (packed_norm hd hr ht' v ψ) (add_nonneg hδ hδ))
  have ins := Step.local_gates lib (RowRecursion.Step.of_reach (weight:=wt)
    (RowRecursionInsert.insert hd hs hn ht w))
  have enc := child_step hl hb hA hΔ hu hs w (add_nonneg hη hδ) child c₃
  have last := tail_step (by omega) hs ht' c₄
  have tail := ((ds.trans ins).trans enc).trans last
  constructor
  · have q := f.trans ((Step.local_gates lib (clean_flag (by omega) t v)).trans tail)
    simp only [chain,List.nil_append,List.append_nil,List.append_assoc] at q ⊢
    apply extension_of_step hd hs
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hδ]
  · intro hε
    have q := f.plain.trans (guard_suffix (by omega) tail).step
    simp only [chain,List.append_nil,List.append_assoc] at q ⊢
    apply extension_of_step hd hs
    obtain ⟨N,hx,hy,u,k,hc,hb',e⟩ := q
    refine ⟨N,hx,hy,u,k,hc,hb',fun ψ => (e ψ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hy := eight_errors (A:=A) hL
    dsimp only [δ] at *
    linarith only [hy,hε]

end FourierSchur.RowRecursionLedger.Stage

end
end

-- Row Extension Printer Guard TM
section

/-! Gate prices and uniform generation of the exact test, control,
resizing, and both placements of the control flag. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Guard
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open RowRecursionPrint
variable {M P S V : ℕ → ℕ}

theorem price {p : ℕ} (hp : 0<p) (m s v : ℕ) :
    (gates hp m s v).length ≤ 12*RowRecursionPrint.count (bits m)+3+
      29*(48+size m p s+2*size v p s) := by
  have he := (parkCircuit_fee (child hp m s v)).2
  have hc : (child hp m s v).length ≤ 48+size m p s+2*size v p s := by
    rw [child,widen_length]
    exact Heads.cost hp _ _ _
  have hf : (finish (room m p s v)).length ≤ 1 := BinaryQFT.switch_cost _ _
  have ht := test_fee m p s v
  simp only [gates,prepare,List.length_append,route_length,widen_length]
  omega

theorem size_fast (hm : Fast M) (hp : Fast P) (hs : Fast S) :
    Fast (fun q => size (M q) (P q) (S q)) := Heads.span_fast hp hs (bits_fast hm)
theorem work_fast (hm : Fast M) (hp : Fast P) (hs : Fast S) :
    Fast (fun q => work (M q) (P q) (S q)) :=
  nplus (size_fast hm hp hs) (nplus (fast_const 1) (memory_fast hm))
theorem room_fast (hm : Fast M) (hp : Fast P) (hs : Fast S) (hv : Fast V) :
    Fast (fun q => room (M q) (P q) (S q) (V q)) :=
  max_fast (work_fast hm hp hs) (Heads.bank_fast hp hs (bits_fast hm) (bits_fast hv))

theorem table_fast (hm : Fast M) (hp : Fast P) (hs : Fast S) (hv : Fast V) :
    TableRows (fun q => table (M q) (P q) (S q) (V q)) :=
  RowRecursionPrint.rows_fast (size_fast hm hp hs) (bits_fast hm) hp
    (nplus hp (nplus (bits_fast hm) hs)) (min_fast.comp (hv.pair hm))

theorem test_print (hm : Fast M) (hp : Fast P) (hs : Fast S) (hv : Fast V) :
    Uniform parameters (fun q => work (M q) (P q) (S q))
      (fun q => test (M q) (P q) (S q) (V q)) :=
  DiscreteGaussianPrint.emit_uniform (R:=fun q => table (M q) (P q) (S q) (V q))
    (size_fast hm hp hs) (memory_fast hm) (RowRecursionPrint.count_fast (bits_fast hm))
    (table_fast (hm.comp TMPair.unpair.fst) (hp.comp TMPair.unpair.fst)
      (hs.comp TMPair.unpair.fst) (hv.comp TMPair.unpair.fst))
    (output_fast (size_fast hm hp hs) (bits_fast hm))
    (fun _ => Nat.lt_succ_self _) (fun _ => safe _ _ _ _) (fun _ => output_lt _ _)

theorem gates_print (hm : Fast M) (hp : Fast P) (hs : Fast S) (hv : Fast V)
    (h : ∀ q, 0<P q) :
    Uniform parameters (fun q => room (M q) (P q) (S q) (V q)+3)
      (fun q => gates (h q) (M q) (S q) (V q)) := by
  have hw := room_fast hm hp hs hv
  have hc := Heads.print hp hs (bits_fast hm) (bits_fast hv) h
  have h₁ (q : ℕ) : work (M q) (P q) (S q) ≤ room (M q) (P q) (S q) (V q) := le_max_left _ _
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (widen_uniform (test_print hm hp hs hv) (nplus hw (fast_const 3))
      (fun q => (h₁ q).trans (Nat.le_add_right _ 3)))
    (route_print (size_fast hm hp hs) hw (fun q => strict (h₁ q))))
    (parkCircuit_print (widen_uniform hc hw (fun _ => le_max_right _ _))))
    (finish_print hw)

end FourierSchur.RowExtensionPrinter.Guard

end
end

-- Small Uniform Chronology Skip Sector
section

/-! # Input and output sector tags, including capacities zero and one -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open BitCircuit (code)
variable {w d z a b c : ℕ} {v : ℕ → Bool} {X Y : ℕ → ℕ}
variable {l e f g i : ℕ → ℕ} {S T : ℕ → ℕ → ℕ}

open NandCompiler (ket join zeros)
open SmallCycleControl (bits registers off Digit)
open Tableaux (FourierLabel Perm)
variable {K M : ℕ → ℕ} {down : Bool}

open SmallValid (Path Label label)
open FourierCode (fields)
open SchurSlice (W)
variable {D : ℕ → ℕ → ℕ → ℕ}

open SmallConvert (coef rowCost)
variable {q : ℕ} {δ : ℝ}

open SmallCapacity (Inputs src dst slice)
open GateBounds (Images Pairs load qft)
variable {w V D : ℕ}

theorem tagSpan (n : ℕ) : bits n ≤ W n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem record_tag (h : k≤n) (p : Fin k → Fin 4 → Fin k) :
    Encodes (observe (records h p)) (bits n) id k := by
  intro j hj
  let i : Fin (n*4+1) := 0
  let b : Fin (bits n) := ⟨j,hj⟩
  have he : id j = (finProdFinEquiv (i,b)).val := by
    change j = j + bits n * 0
    simp
  rw [he]
  exact (observe_at (records h p) _).trans (record_bit h p i b)

theorem room_data (h : n≤V) (w : ℕ) : n≤skipWidth V w :=
  h.trans ((Nat.le_add_right _ 3).trans (skipRoom V w))

def taggedAt (ha : w≤V) (hn : n≤V) (j k : ℕ) (x : Space n) :=
  run (skipTag ha k) (ReachPad (room_data hn w) x) = armed w hn (!decide (j=k)) x

theorem tagged_records (hn : W n ≤ V) (h : k≤n) (hk : m≤n) (p : Fin m → Fin 4 → Fin m) :
    taggedAt ((tagSpan n).trans hn) hn m k (ket (records hk p)) :=
  skipTag_run _ _ (hk.trans_lt (coset_head_fit n)) (h.trans_lt (coset_head_fit n))
    _ (record_tag hk p) _

theorem tagged_sum {α : Type} [Fintype α] {ha : w≤V} {hn : n≤V} {j : ℕ} {x : α → Space n}
    (h : ∀ i, taggedAt ha hn j k (x i)) (a : α → ℂ) :
    taggedAt ha hn j k (∑ i, a i • x i) := by
  unfold taggedAt armed
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun u => a i • u) (h i))

theorem tagged_inSum (hn : W n≤V) (h : k≤n) (hk : m≤n) (x : Perm m → ℂ) :
    taggedAt ((tagSpan n).trans hn) hn m k (inSum hk x) :=
  tagged_sum (x:=fun g => ket (records hk (imageCols g)))
    (fun _ => tagged_records hn h hk _) x

theorem tagged_outSum (hn : W n≤V) (h : k≤n) (hk : m≤n) (x : Perm m → ℂ) :
    taggedAt ((tagSpan n).trans hn) hn m k (outSum hk x) :=
  tagged_sum (x:=fun L => ket (records hk (FourierCode.coords L)))
    (fun _ => tagged_records hn h hk _) (SmallFourier.transform x)

def routedTag (ha : w≤V) (k : ℕ) (U : Circuit V) :=
  skipTag ha k ++ widen (skipRoom V w) (parkCircuit U) ++ dagger (skipTag ha k)

theorem routedTag_fee (ha : w≤V) (k : ℕ) (U : Circuit V) :
    1 ≤ (routedTag ha k U).length ∧
    (routedTag ha k U).length ≤ 2*(12*skipFee w+1)+29*U.length := by
  rw [routedTag,List.length_append,List.length_append,widen_length,dagger_cost]
  have ht := skipTag_fee ha k
  have hu := parkCircuit_fee U
  omega

theorem routedTag_print {C : ∀ q, Circuit (l q)} (hl : Fast l) (he : Fast e) (hf : Fast f)
    (h : ∀ q, e q ≤ l q) (hu : Uniform parameters l C) :
    Uniform parameters (fun q => skipWidth (l q) (e q)) (fun q => routedTag (h q) (f q) (C q)) := by
  have ht := skipTag_print hl he hf h
  have hw := widen_uniform (parkCircuit_print hu) (skipWidth_fast hl he) (fun q => skipRoom _ _)
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append ht hw) (TMAdjoint.uniform_dagger ht)

end FourierSchur.SmallUniform

end
end

-- Row Extension Printer TM
section

/-! Binary addressing of every row, flag, and output cell. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter
open Model SmallUniform RowRecursionPrint EffectiveLibraryBits A2TM
open RowRecursionPrint.Split (digitWidth digitWidth_fast chooseDigit)
open EffectiveLibraryBinary (nat_sub)
variable {N M Z W T D R I P Q : ℕ → ℕ} {K X A B U V : ℕ → ℕ → ℕ}

theorem fee_fast (hw : Fast W) : Fast (fun u => fee (W u)) :=
  nplus (countPair_fast hw) (nplus (sumFee_fast hw) (countPair_fast hw))

theorem span_fast (hm : Fast M) (hn : Fast N) : Fast (fun u => span (M u) (N u)) :=
  nplus (bits_fast hm) (nprod hm (digit_fast hn))

theorem amount_fast (hm : Fast M) : Fast (fun u => amount (M u)) :=
  nplus (fast_const 2) (nprod (fee_fast (digitWidth_fast hm)) hm)

theorem shift_fast (hm : Fast M) (hp : Fast P) (hq : Fast Q) :
    Fast (fun u => shift (digitWidth (M u)) (P u) (Q u)) :=
  nat_sub.comp ((nplus hp (next_power_fast.comp
    (nplus (nprod (fast_const 2) hm) (fast_const 1)))).pair hq)

theorem choose_fast (hn : Fast N) (hw : Fast W) (ha : TableBits A)
    (hb : TableBits B) (hu : TableBits U) (hv : TableBits V) :
    TableRows (fun u => chooseDigit (N u) (W u) (A u) (B u) (U u) (V u)) := by
  intro i hi
  have h := nprod (fast_const 7) hw
  have g := nplus (fast_const 1) h
  exact concat_fast g (fun {_} hj => compare_fast hn ha hb hj)
    (fun {_} hj => move_fast (nplus hn g) (nplus hn h) hu hv hj) hi

theorem cell_fast (hn : Fast N) (hz : Fast Z) (hw : Fast W) (hi : Fast I)
    (hp : Fast P) (hq : Fast Q) (hk : TableBits K) (ha : TableBits A)
    (hb : TableBits B) (hx : TableBits X) :
    TableRows (fun u => cell (N u) (Z u) (W u) (I u) (P u) (Q u)
      (K u) (A u) (B u) (X u)) := by
  have h := nplus hn (countPair_fast hw)
  have g := nplus h (sumFee_fast hw)
  intro j hj
  exact concat_fast (countPair_fast hw)
    (choose_fast hn hw ha hb (fixedWord_fast hz hp) (fixedWord_fast hz hq))
    (fun {_} ht => concat_fast (sumFee_fast hw) (sumRows_fast h hx (pairResult_fast hn hw))
      (choose_fast g hw (fixedWord_fast hz hi) hk (sumWord_fast h)
        (fixedWord_fast hz (fast_const 0))) ht) hj

theorem start_fast (hz : Fast Z) (hm : Fast M) (hi : Fast I) :
    Fast (fun u => start (Z u) (M u) (I u)) :=
  nplus (nplus hz (fast_const 2)) (nprod (fee_fast (digitWidth_fast hm)) hi)

theorem keys_fast (hz : Fast Z) (hm : Fast M) :
    BinaryBank (fun u => keys (Z u) (M u)) := by
  intro i hi
  have hw := digitWidth_fast hm
  intro j hj
  exact pairResult_fast (nplus (nplus (start_fast hz hm hi) (countPair_fast hw)) (sumFee_fast hw)) hw hj

theorem rows_fast (hz : Fast Z) (hm : Fast M) (hn : Fast N) (f : Bool) (ht : Fast T)
    (hp : Fast P) (hq : Fast Q) :
    TableRows (fun u => rows (Z u) (M u) (N u) f (T u) (P u) (Q u)) := by
  intro i hi
  apply concat_fast (fast_const 2) firstPair_fast _ hi
  intro j hj
  apply tile_fast (fee_fast (digitWidth_fast hm)) hj
  intro a b ha hb
  have hx : TableBits (fun u => readAt (Z u) (M u) (N u) (a u)) := zeroHigh_fast hz (digit_fast hn) (wordAt_fast (bits_fast hm) (digit_fast hn) ha)
  have hk : TableBits (fun u => clock (Z u) (M u)) := zeroHigh_fast hz (bits_fast hm) (S:=fun _ => id) (fun {_} h => h)
  have hy : TableBits (fun u => fixedWord (Z u) (T u)) := fixedWord_fast hz ht
  cases f
  · exact cell_fast (start_fast hz hm ha) hz (digitWidth_fast hm) ha hp hq hk hx hy hx hb
  · exact cell_fast (start_fast hz hm ha) hz (digitWidth_fast hm) ha hp hq hk hy hx hx hb

theorem rule_print (hm : Fast M) (hn : Fast N) (hd : Fast D) (f : Bool) (ht : Fast T)
    (hp : Fast P) (hq : Fast Q) (h : ∀ u, D u ≤ 2*M u+1) :
    WireRule.Printed (fun u => rule (M u) (N u) (D u) (h u) f (T u) (P u) (Q u)) := by
  have s := (span_fast hm hn).comp TMPair.unpair.fst
  have m := hm.comp TMPair.unpair.fst
  exact ⟨rows_fast s m (hn.comp TMPair.unpair.fst) f (ht.comp TMPair.unpair.fst)
    (hp.comp TMPair.unpair.fst) (hq.comp TMPair.unpair.fst),
    joinAt_fast (bits_fast m) (A:=fun _ => id) (fun {_} hi => hi)
      (interleave_fast (digit_fast (hd.comp TMPair.unpair.fst)) (keys_fast s m))⟩

end FourierSchur.RowExtensionPrinter

end
end

-- Row Extension Printer Load TM
section

/-! Indexed binary printing of the loader with a linear gate bound. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.RowExtensionPrinter.Load
open Model Model.Generation SmallUniform SmallEraseTM EffectiveLibraryBits A2TM
open Layout (select)
open NandCompiler (ket)
variable {u w n P Q : ℕ} {U W N A B : ℕ → ℕ}

theorem positive (ha : u+w ≤ P) (hw : 0<w) (Q : ℕ) : 0 < Layout.work P Q := by unfold Layout.work; omega
theorem work_fast (ha : Fast A) (hb : Fast B) : Fast (fun q => Layout.work (A q) (B q)) :=
  nplus ha (nplus hb hb)
theorem select_fast (ha : Fast A) : TableBits (fun q => select (A q)) :=
  fun {_} hj => nplus ha hj

def room (u w n P Q : ℕ) := compact u w n + Layout.work P Q + 2 + 1
theorem before (u w n P Q : ℕ) : compact u w n ≤ room u w n P Q := by unfold room; omega
theorem after (u w n P Q : ℕ) : Layout.work P Q ≤ room u w n P Q := by unfold room; omega
theorem nonempty (hw : 0<w) (u n : ℕ) : 0 < compact u w n := by unfold compact; omega

def circuit (hw : 0<w) (ha : u+w ≤ P) (hb : w+n ≤ Q) : Circuit (room u w n P Q) :=
  wireBridge (pushRule u w n P Q) (pullRule ha hb) (nonempty hw _ _) (positive ha hw Q)
    (Nat.lt_succ_self _)
theorem silent (hw : 0<w) (ha : u+w ≤ P) (hb : w+n ≤ Q) : quiet (circuit hw ha hb) :=
  quiet_wireBridge (pushRule u w n P Q) (pullRule ha hb) (nonempty hw _ _) (positive ha hw Q)
    (Nat.lt_succ_self _)
theorem price (hw : 0<w) (ha : u+w ≤ P) (hb : w+n ≤ Q) :
    (circuit hw ha hb).length ≤ 48+compact u w n+2*Layout.work P Q :=
  (wireBridge_fee (pushRule u w n P Q) (pullRule ha hb) (nonempty hw _ _) (positive ha hw Q)
    (Nat.lt_succ_self _)).2
theorem run_load (hw : 0<w) (ha : u+w ≤ P) (hb : w+n ≤ Q)
    (l : Bits u) (k : Bits w) (x y : Bits n) :
    run (circuit hw ha hb)
      (ReachPad (before u w n P Q) (ket (flat l k x y))) =
      ReachPad (after u w n P Q) (ket (banks ha hb l k x y)) :=
  wireBridge_run (nonempty hw u n) (positive ha hw Q) (Nat.lt_succ_self _)
    (before u w n P Q) (after u w n P Q) (push_run ha hb l k x y)
    (pull_run ha hb l k x y)

theorem compact_fast (hu : Fast U) (hw : Fast W) (hn : Fast N) :
    Fast (fun q => compact (U q) (W q) (N q)) :=
  nplus hu (nplus (nplus hw hn) (nplus hw hn))
theorem room_fast (hu : Fast U) (hw : Fast W) (hn : Fast N) (ha : Fast A) (hb : Fast B) :
    Fast (fun q => room (U q) (W q) (N q) (A q) (B q)) :=
  nplus (nplus (nplus (compact_fast hu hw hn) (work_fast ha hb)) (fast_const 2)) (fast_const 1)

theorem push_fast (hu : Fast U) (hw : Fast W) (hn : Fast N) (ha : Fast A) (hb : Fast B) :
    TableBits (fun q => push (U q) (W q) (N q) (A q) (B q)) := by
  have hz := compact_fast hu hw hn
  have hx := nplus hw hn
  intro i hi
  exact joinAt_fast ha (zeroHigh_fast hz (nplus hu hw)
    (joinAt_fast hu (A:=fun _ => id) (fun {_} hj => hj) (select_fast hu)))
    (joinAt_fast hb (zeroHigh_fast hz hx (select_fast hu))
      (zeroHigh_fast hz hx (select_fast (nplus hu hx)))) hi

theorem pull_fast (hu : Fast U) (hw : Fast W) (hn : Fast N) (ha : Fast A) (hb : Fast B) :
    TableBits (fun q => pull (U q) (W q) (N q) (A q) (B q)) :=
  joinAt_fast hu (A:=fun _ => id) (fun {_} hi => hi)
    (joinAt_fast (nplus hw hn) (select_fast ha) (select_fast (nplus ha hb)))

theorem print (hu : Fast U) (hw : Fast W) (hn : Fast N) (ha : Fast A) (hb : Fast B)
    (h : ∀ q, 0<W q) (j : ∀ q, U q+W q ≤ A q) (l : ∀ q, W q+N q ≤ B q) :
    Uniform parameters (fun q => room (U q) (W q) (N q) (A q) (B q))
      (fun q => circuit (h q) (j q) (l q)) := by
  have f := TMPair.unpair.fst
  apply wireBridge_print (compact_fast hu hw hn) (work_fast ha hb) (fast_const 2)
    (room_fast hu hw hn ha hb)
    (r:=fun q => pushRule _ _ _ _ _) (s:=fun q => pullRule (j q) (l q))
  · exact ⟨firstPair_fast,push_fast (hu.comp f) (hw.comp f) (hn.comp f)
      (ha.comp f) (hb.comp f)⟩
  · exact ⟨firstPair_fast,pull_fast (hu.comp f) (hw.comp f) (hn.comp f)
      (ha.comp f) (hb.comp f)⟩

end FourierSchur.RowExtensionPrinter.Load

end
end

-- Row Encoding Rows
section

/-! Algorithm 5.1, lines 10–12. The signed transpose, the inverse
permutation and the forward permutation are compiled on a single
workspace. Daggers reverse the actual device lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
open scoped Classical
namespace FourierSchur.RowEncoding
open Model NandCompiler QueryPhysical RectShift RecursionNodeTrans
open RowHalvingScale (Trace TracedMove)
open RowRecursionLedger (Encoder)
open RowRecursionChild (cap)
open RectEncoder (Label input output)
open InitLaunch (Domain)
open RowHalving (permutation)
variable {M m d v : ℕ} {g G B δ ε η : ℝ} {lib : Library} {l i j : List ℕ}

theorem weaken {X : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b}
    (h : TracedMove lib x y g δ l) (hg : g ≤ G) (hd : δ ≤ ε) :
    TracedMove lib x y G ε l := by
  obtain ⟨N,hx,hy,c,k,hc,hb,he⟩ := h.circuit
  exact ⟨h.iso,N,hx,hy,c,k,hc.trans hg,hb,fun f z =>
    (he f z).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))⟩

theorem reindex {X Y : Type} {a b : ℕ} {x : X → Space a} {y : X → Space b}
    (h : Trace lib x y g δ l) (f : Y → X) :
    Trace lib (fun z => x (f z)) (fun z => y (f z)) g δ l := by
  obtain ⟨N,hx,hy,c,k,hc,hb,he⟩ := h
  exact ⟨N,hx,hy,c,k,hc,hb,fun z => he (f z)⟩

theorem child (hd : 2 ≤ d)
    (h : TracedMove lib (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) g δ l) :
    Trace lib (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) g δ l := by
  obtain ⟨N,hx,hy,c,k,hc,hb,he⟩ := h.circuit
  refine ⟨N,hx,hy,c,k,hc,hb,?_⟩
  intro x
  have e := he id (coeff x)
  simp only [id_eq,← fourier_eq,← permutation_eq hd,fourier_norm,mul_one] at e
  exact e

theorem labels (hd : 2 ≤ d)
    (h : Trace lib (fourier (M:=M) (d:=d) (v:=v)) (permutation hd) g δ l) :
    TracedMove lib (fun q : Label M d v => ket (input q)) (output (by omega : 1 ≤ d)) g δ l := by
  apply RowRecursionLedger.normalized input_norm (output_norm hd)
  obtain ⟨N,hx,hy,c,k,hc,hb,he⟩ := h
  refine ⟨N,hx,hy,c,k,hc,hb,fun a => ?_⟩
  have e := he (realize a)
  rw [fourier_eq,permutation_eq hd,realize_eq] at e
  exact e

def V (lib : Library) (M d v : ℕ) (hd : 2 ≤ d) (g δ : ℝ) (l : List ℕ) :=
  Trace lib (fun x : Domain M d v => InitWires.src x.val) (permutation hd) g δ l

theorem of_certificate {F : ℕ} {H : ℝ} {hd : 2 ≤ d}
    (h : RowHalvingPaid.Certificate lib (fun x : Domain M d v => InitWires.src x.val)
      (permutation hd) g δ F H l) : V lib M d v hd g δ l := by
  obtain ⟨N,hx,hy,c,k,hc,hb,_,_,_,_,he⟩ := h
  exact ⟨N,hx,hy,c,k,hc,hb,fun x => (he x).1⟩

theorem turn (hd : 2 ≤ d) (hv : 2 ≤ v)
    (enc : Encoder lib m v d (by omega) g δ l)
    (a : V lib (cap m v d) v d hv G ε i)
    (b : V lib (cap m d v) d v hd B η j) :
    Encoder lib m d v (by omega) (price (cap m d v) g G B) (δ+ε+η) (l++i.reverse++j) := by
  have hc : cap m v d = cap m d v := by unfold cap; rw [mul_comm v d]
  unfold Encoder at enc ⊢
  rw [hc] at enc a
  apply labels hd
  let M := cap m d v
  let f := @twist M d v
  have top := reindex (child hv enc) f
  have dec := reindex (RowHalvingScale.Trace.symm a) f
  have h₁ := Trace.local_gates lib (on_fourier M d v).close.routed
  have h₂ := Trace.local_gates lib (on_images M d v).close.routed
  have h := ((((h₁.trans top).trans dec).trans h₂).trans b)
  simp only [List.nil_append,List.append_nil,zero_add,add_zero] at h
  exact h.mono (by unfold price; rw [Nat.cast_add]; unfold M; linarith) le_rfl

end FourierSchur.RowEncoding

/-! Algorithm 5.1, lines 16–18. The split, upper encoder and extension
use the same physical circuit as the ordered transcript. The row cut
keeps the lower positions and the two clocks as spectator data. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowEncoding
open Model NandCompiler QueryPhysical RectShift
open AppendInsert (Source restrict)
open AppendPort (label lower resize)
open RowRecursionChild (fits cap restore)
open RowRecursionLedger (Encoder)
open RowHalvingScale (TracedMove Extend)
variable {m M r d h w s v : ℕ} {G H δ ε : ℝ} {lib : Library} {l p : List ℕ}

theorem rebase (hm : M = min m (s*w)) (h : d*v ≤ s*w) {hd : 1 ≤ d} :
    Encoder lib M d v hd G δ l ↔ Encoder lib m d v hd G δ l := by
  unfold Encoder
  rw [RecursionNodeResize.child_cap hm h]

theorem upper (hu : 1 ≤ r+d) (h : ℕ) (hδ : 0 ≤ δ)
    (he : Encoder lib M (r+d) w hu G δ l) :
    TracedMove lib (fun x : Source M r d h w => ket (join (lower r d h x)
      (RectEncoder.input (resize (restrict r d h x) (fits _)))))
      (fun x => front (lower r d h x) (RectEncoder.output hu (label (restrict r d h x))))
      (G+RowRecursionBoundary.price M (cap M (r+d) w) (r+d)) δ l := by
  unfold Encoder at he
  have a := he.reindex (fun q : CutWidthProjection.Inputs M (r+d) w => resize q (fits q))
  have p := a.trans (TracedMove.local_gates lib (restore M w hu))
  rw [add_zero,List.append_nil] at p
  have b := (p.reindex (restrict r d h)).left hδ (lower r d h)
  simp only [front_ket] at b
  exact b

theorem extend (hu : 2 ≤ r+d) (hs : r+(d+h) ≤ 2*M)
    (hm : M = min m ((r+(d+h))*w)) (hδ : 0 ≤ δ)
    {hu' : 1 ≤ r+d} {hs' : 1 ≤ r+(d+h)}
    (he : Encoder lib M (r+d) w hu' G δ l) (hx : Extend lib M r d h w hu' hs' H ε p) :
    ∀ hy : 1 ≤ r+(d+h), Encoder lib m (r+(d+h)) w hy
      (RecursionNodeRows.charge M (r+d) w G H) (δ+ε) (l++p) := by
  intro hy
  have a := TracedMove.local_gates lib (exact_move (RecursionNodeSplit.split hu hs w))
  have b := ((a.trans (upper hu' h hδ he)).trans hx)
  rw [zero_add,Nat.cast_mul,Nat.cast_ofNat,List.nil_append] at b
  subst M
  exact b.reindex RecursionNodeResize.asInput

end FourierSchur.RowEncoding

end
end
end

-- Row Extension Placement
section

/-! Algorithm 5.2. Run the generated length restoration, stable split
and strict comparator at the rounded dimensions. On the promised input
the additive extension pays for the child only once. The stopped
extension controls the entire suffix and charges it accordingly. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5400
noncomputable section
open scoped Classical
namespace FourierSchur.RowExtension
open Model NandCompiler QueryPhysical RowRecursionLedger
open AppendInsert (parameter parameter_gt Source)
open RowHalvingScale (Shift Extend TracedMove)
open RowCut (Words)
open CutWidth (cutoff)
open RowRecursionBoundary (packed decoded)
open RowRecursion (linearPrice totalPrice clean_flag eight_errors packed_norm)

abbrev Post := Library → (M r d h w : ℕ) → 1 ≤ r+d → 1 ≤ r+(d+h) → 1 ≤ d →
  ℝ → ℝ → List ℕ → List ℕ → Prop

def plain : Post := fun lib M r d h w hu hs _ g ε _ l => Extend (Under lib) M r d h w hu hs g ε l

def Plan (out : Post) (A B C : ℝ) (c : ℕ) : Prop :=
    ∀ {lib : Library} {l₁ l₂ l₃ l₄ lE lF : List ℕ} {M r Δ h w : ℕ} {L g G₁ G₂ G₃ G₄ E η : ℝ},
    7 ≤ L → (M:ℝ) ≤ Real.exp (B*L) → 840+5*B+(A+1) ≤ L →
    ∀ hΔ : 1 ≤ Δ, 8*Δ ≤ r+2*Δ → r+(2*Δ+h) ≤ 2*M →
    let t := parameter L Δ
    let v := cutoff M (r+2*Δ) w
    let δ := Real.exp (-((A+1)*L))
    1 ≤ v → v ≤ w → 2*Δ*v ≤ M →
    Shift lib M (r+2*Δ) w (by omega) t G₁ δ l₁ →
    Shift lib M (2*Δ) v (by omega) t G₂ δ l₂ →
    Shift lib M (2*Δ+h) v (by omega) t G₃ δ l₃ →
    Shift lib M (r+(2*Δ+h)) w (by omega) t G₄ δ l₄ →
    0 ≤ η → Encoder lib M (2*Δ+h) v (by omega) E η lE →
    Fourier lib (2*Δ*v) w g (δ/80) lF →
    Extend lib M r (2*Δ) h w (by omega) (by omega)
      (linearPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (η + Real.exp (-A*L))
      (chain l₁ l₂ l₃ l₄ lE lF) ∧
    (η ≤ δ → out lib M r (2*Δ) h w (by omega) (by omega) (by omega)
      (totalPrice M (2*Δ) h v G₁ G₂ G₃ G₄ E g C L c) (Real.exp (-A*L)) l₁
      (chain l₁ l₂ l₃ l₄ lE lF))

open RowRecursionPrice

def BothUsing (out : Post) (A B C : ℝ) (c : ℕ) : Prop :=
    ∀ {lib : Library} {T : Change → List ℕ} {lE lF : List ℕ}
      {L M u s w : ℕ} {g E η : ℝ} {G : Change → ℝ},
    ∀ h : Input L M u s w, ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1) ≤ (L:ℝ) →
    BilledSupply lib L M u s w G (tolerance A L) T →
    0 ≤ η → (∀ hp : 1 ≤ rows L u s,
      Encoder lib M (rows L u s) (width M u w) hp E η lE) →
    Fourier lib (boundary L M u w) w g (tolerance A L/80) lF →
    Extend lib M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (linearCost L M u s w G E g C c) (η + Real.exp (-A*L)) (fullScript L M u s w T lE lF) ∧
    (η ≤ tolerance A L → out lib M (retained L u) (2*delta L u) (s-u) w
      (dimensions h).2.2.2.1 (dimensions h).2.2.2.2
      (by have := (cut_ok h).2.1; omega)
      (cost L M u s w G E g C c) (Real.exp (-A*L)) (T ⟨M,u,w,false⟩) (fullScript L M u s w T lE lF))

abbrev Both := BothUsing plain

theorem dispatch {out : Post} {A B C : ℝ} {c : ℕ} (hT : Plan out A B C c) :
    BothUsing out A B C c := by
  unfold Plan at hT
  intro lib T lE lF L M u s w g E η G h hb hl hL supply hη child hf
  obtain ⟨e₁,e₂,e₃,_,_⟩ := dimensions h
  obtain ⟨_,hΔ,hsize,_⟩ := cut_ok h
  obtain ⟨hv,hvw,_⟩ := width_ok h
  have hcap := (boundary_ok h).2.2
  have hs := h.upper
  have hu := h.site
  let v := width M u w
  let d := 2*delta L u
  let r := retained L u
  have a := supply ⟨M,u,w,false⟩ (by simp [changes])
  have b := supply ⟨M,d,v,true⟩ (by simp [changes,d,v])
  have f := supply ⟨M,rows L u s,v,false⟩ (by simp [changes,v])
  have k := supply ⟨M,s,w,true⟩ (by simp [changes])
  dsimp only at a b f k
  rw [parameter_eq] at a b f k
  have move {x y z : ℕ} {P : ℝ} {l : List ℕ} (e : x = y)
      (p : ∀ hy : 1 ≤ y, Shift lib M y z hy (parameter L (delta L u)) P (tolerance A L) l) :
      ∀ hx : 1 ≤ x, Shift lib M x z hx (parameter L (delta L u)) P (tolerance A L) l :=
    by subst y; exact p
  have child' : ∀ hx : 1 ≤ d+(s-u), Encoder lib M (d+(s-u)) v hx E η lE := by
    unfold d
    rw [e₂]
    exact child
  have e : CutWidth.cutoff M (r+d) w = width M u w := by
    unfold r d
    rw [e₁]
    rfl
  have q := hT (lib:=lib) (η:=η) (lF:=lF) (lE:=lE) (l₁:=T ⟨M,u,w,false⟩) (l₂:=T ⟨M,d,v,true⟩)
    (l₃:=T ⟨M,rows L u s,v,false⟩) (l₄:=T ⟨M,s,w,true⟩) (M:=M) (r:=r) (h:=s-u) (w:=w) (g:=g) (E:=E)
    (G₁:=G ⟨M,u,w,false⟩) (G₂:=G ⟨M,d,v,true⟩)
    (G₃:=G ⟨M,rows L u s,v,false⟩) (G₄:=G ⟨M,s,w,true⟩)
    hl (scale_ok h hb).2.1 hL hΔ (by unfold r; omega) (by unfold r; omega)
  dsimp only at q
  rw [e] at q
  exact q hv hvw hcap (move e₁ a _) (b _) (move e₂ f _) (move e₃ k _) hη (child' _) hf

theorem physical_uniform (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {A : ℝ}, 1 ≤ A → Both A B C c := by
  obtain ⟨C,c,h⟩ := RowRecursionLedger.Stage.assemble B hb
  exact ⟨C,c,fun {_} ha => dispatch (out:=plain) (h ha)⟩

end FourierSchur.RowExtension

end
end
