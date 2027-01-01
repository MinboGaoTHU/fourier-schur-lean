import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.ExteriorPowers.MomentEstimates
import Mathlib.Data.Finset.Sort
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.Interactions.PhaseLogBounds
import Mathlib.LinearAlgebra.Matrix.Vec
import FourierSchur.Hecke.Reduction
import Mathlib.Analysis.CStarAlgebra.Matrix
import FourierSchur.RepresentationTheory.ExteriorRepresentation
import FourierSchur.Foundations.Encodings
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.Hecke.Prefix
import FourierSchur.Interactions.PhaseLogCalls

-- Schur Trim Cost
section

/-! # Lemma 3.1. Common budget for length-controlled label conversions -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.SchurTrim
open BitCircuit RoutingCircuit StableRouting
open GateBounds (bits)
open LinearOccupationSort (sortBill)
variable {n d p a b : ℕ}

def size (n d : ℕ) := bits (n+1) + bits n + bits d + bits (d+n) + 1
def factor (n d : ℕ) := n*size n d*(bits n+1)^2
def budget (n d : ℕ) := 10000000 * factor n d

theorem size_le (n d : ℕ) (hd : 2 ≤ d) :
    size n d ≤ 8*bits d*(bits n+1) := by
  have h₀ : 1 ≤ bits d := Nat.clog_pos (by decide) hd
  have h₁ : bits (n+1) ≤ bits n+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have : n ≤ 2^bits n := Nat.le_pow_clog (by decide) _
    have := pow_pos (by decide : (0:ℕ) < 2) (bits n)
    omega
  have h₂ : bits (d+n) ≤ bits d+(bits n+1) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) d)
      ((Nat.le_pow_clog (by decide : 1 < 2) (n+1)).trans (Nat.pow_le_pow_right (by decide) h₁)))
    nlinarith
  unfold size
  linarith [Nat.le_mul_of_pos_left (bits n) h₀]

theorem budget_le (_hn : 2 ≤ n) (hd : 2 ≤ d) :
    budget n d ≤ 1000000000*n*Nat.clog 2 d*(Nat.clog 2 n + 1)^3 := by
  unfold budget factor
  calc
    _ ≤ 10000000 * (n*(8*bits d*(bits n+1))*(bits n+1)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (size_le _ _ hd)))
    _ = 80000000*n*bits d*(bits n+1)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem linear_le (n d : ℕ) : n*size n d ≤ factor n d :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem local_le (n d : ℕ) : n*(100*size n d) ≤ 100*factor n d := by
  linarith only [linear_le n d]

theorem sort_le (hn : 2 ≤ n) (hp : p ≤ 10*size n d) (ha : a ≤ size n d)
    (hb : b ≤ 3*size n d) :
    sortBill n p (4*b+5) a b ≤ 3000*factor n d := by
  have hC : count n < 2*n := Primitives.width_clog_lt n hn
  have hQ : (network n).cost ≤ 2*n*(bits n+1)^2 :=
    (Primitives.sorting_network (α:=ℕ) n hn).1.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 2))
  have hR : 5*((2*1+(2*p+(2*(4*Nat.clog 2 (n+1)+5)+(4*b+5)+2)+2)+2)+
      (1+(a+(Nat.clog 2 (n+1)+b)))*3) ≤ 1000*size n d := by
    unfold size bits at *
    omega
  have hm : n ≤ n*size n d*(bits n+1)^2 :=
    (Nat.le_mul_of_pos_right _ (show 0 < size n d by unfold size; omega)).trans (linear_le n d)
  unfold sortBill factor
  linarith only [hC, Nat.mul_le_mul hQ hR, hm, Nat.zero_le n]

theorem widths (hn : 2 ≤ n) :
    width (Layout n (d+n)) + width (Layout n d) ≤ 20*factor n d := by
  have hR : bits (n+1) ≤ n * size n d :=
    (show bits (n+1) ≤ size n d by unfold size; omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hs : n*size n d ≤ factor n d := linear_le n d
  change bits (n+1) + (n*(bits n+bits n+bits (d+n))+n*(bits n+bits n)) +
      (bits (n+1) + (n*(bits n+bits n+bits d)+n*(bits n+bits n))) ≤ _
  unfold size at hR hs
  linarith [Nat.zero_le (n*bits (n+1)), Nat.zero_le (n*bits n), Nat.zero_le (n*bits d),
    Nat.zero_le (n*bits (d+n))]

end FourierSchur.SchurTrim

end
end

-- Schur Trim Gates
section

/-! # Lemma 3.1. Binary gates for changing the alphabet width -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SchurTrim
open BitCircuit RoutingCircuit
open LabelConversion (code_fin)
open GateBounds (bits)

variable {n d s t u : ℕ} {X A B : Type} [Encoding A] [Encoding B] {a : X → A}

theorem choose {b : X → Bool} {v w : X → B}
    (h : From a b s) (hv : From a v t) (hw : From a w u) :
    From a (fun x => if b x then v x else w x) (s+(t+u)+width B*3) :=
  (h.pair (hv.pair hw)).map (RoutingCircuit.select B)

theorem constant (a : X → A) (b : B) : From a (fun _ => b) 2 :=
  ⟨_,HasCost.const _ _,fun _ => rfl⟩

theorem before (i : Fin n) {k : X → Fin (n+1)} (h : From a k 0) :
    From a (fun x => decide (i.val < (k x).val)) (4*bits (n+1)+7) :=
  ((h.pair (constant a i.castSucc)).map (show HasCost _ _ from fin_compare (n+1))).weaken
    (by unfold bits; omega)

theorem widen (h : d ≤ n) :
    HasCost (Fin.castLE h) (bits n * 2) := by
  apply ofCode (s:=2)
  intro i
  by_cases hi : i.val < bits d
  · have hp : HasCost (fun x : Fin d => code (Fin.castLE h x) i) 0 := by
      apply HasCost.rewire (fun _ => ⟨i.val,hi⟩)
      intro x
      funext j
      change code x ⟨i.val,hi⟩ = code (Fin.castLE h x) i
      rw [code_fin,code_fin]
      rfl
    exact hp.mono (by decide)
  · have hp : d ≤ 2^i.val := (Nat.le_pow_clog (by decide : 1 < 2) d).trans
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
    have e : (fun x : Fin d => code (Fin.castLE h x) i) = fun _ => false := by
      funext x
      rw [code_fin]
      exact Nat.testBit_lt_two_pow (x.isLt.trans_le hp)
    rw [e]
    exact HasCost.const _ _

variable [NeZero n] [NeZero d]

def bound (d n : ℕ) [NeZero n] : Fin (d+n) := ⟨d,by have := NeZero.pos n; omega⟩

def clip (d n : ℕ) [NeZero d] (i : Fin (d+n)) : Fin d :=
  if hi : i.val < d then ⟨i.val,hi⟩ else 0

omit [NeZero d] in
theorem test (d n : ℕ) [NeZero n] :
    HasCost (fun x : Fin (d+n) => decide (x.val < d)) (4*bits (d+n)+7) := by
  have c : HasCost (fun x : Fin (d+n) × Fin (d+n) => decide (x.2 < x.1)) _ :=
    fin_compare (d+n)
  exact (c.comp ((HasCost.const _ (bound d n)).pair (HasCost.id _))).mono
    (by unfold bits; omega)

omit [NeZero d] in
theorem fresh (d n : ℕ) [NeZero n] :
    HasCost (fun x : Fin (d+n) => decide (d ≤ x.val)) (4*bits (d+n)+10) := by
  have c := (HasCost.binary (fun a _ => !a)).comp ((test d n).pair (HasCost.const _ false))
  have e : (fun x : Fin (d+n) => !decide (x.val < d)) = (fun x => decide (d ≤ x.val)) := by
    funext x
    by_cases h : x.val < d
    · simp [h,not_le.mpr h]
    · simp [h,le_of_not_gt h]
  rw [e] at c
  exact c

theorem clip_cost : HasCost (clip d n) (7*bits (d+n)+9) := by
  let val := fun i : Fin (d+n) => if i.val < d then i else 0
  have h : HasCost val (7*bits (d+n)+9) := by
    have u := (RoutingCircuit.select (Fin (d+n))).comp
      ((test d n).pair ((HasCost.id _).pair (HasCost.const _ (0 : Fin (d+n)))))
    simp only [decide_eq_true_eq] at u
    exact u.mono (by change _ + bits (d+n)*3 ≤ _; omega)
  obtain ⟨m,hm,g,hg⟩ := h
  have hle : width (Fin d) ≤ width (Fin (d+n)) := Nat.clog_mono_right 2 (Nat.le_add_right _ _)
  obtain ⟨q,hq⟩ := cascade g (FanInTwo.CircuitDAG.outputs (Fin.castLE hle))
  refine ⟨_,by simpa only [zero_add] using hm,q,fun x => ?_⟩
  rw [hq,hg]
  funext i
  change code (val x) (Fin.castLE hle i) = code (clip d n x) i
  rw [code_fin,code_fin]
  by_cases hi : x.val < d
  · rw [show val x = x from if_pos hi,clip,dif_pos hi]
    rfl
  · rw [show val x = 0 from if_neg hi,clip,dif_neg hi]
    rfl

end FourierSchur.SchurTrim

end
end

-- Compaction
section

/-!
# A.5. Stable compaction with recorded original positions

Zero is the live marker. The selected slots occupy the prefix in their
original order. The output retains the input and the positions, with no
comparison log or padding records left over.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting FourierSchur.RoutingRecord FourierSchur.StableRouting
namespace FourierSchur.Compaction

variable {b m : ℕ}

def packed (x : Data 1 b m) (i : Fin m) : Cell 1 b m :=
  (ofLex (unpack ((result x).1 ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩))).2

theorem marker_count (x : Data 1 b m) (σ : Equiv.Perm (Fin m))
    (ho : ∀ i j, i ≤ j → (x (σ i)).1 ≤ (x (σ j)).1) (i : Fin m) :
    i.val < kept x ↔ (x (σ i)).1 = 0 := by
  unfold kept
  rw [← Equiv.sum_comp σ]
  constructor
  · intro h
    by_contra hn
    have hu : (∑ j, if (x (σ j)).1 = 0 then 1 else 0) ≤
        ∑ j : Fin m, if j < i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i hj
        have hji : j < i := by
          by_contra hg
          have hs := ho i j (le_of_not_gt hg)
          rw [hj] at hs
          exact hn (le_antisymm hs (Fin.zero_le _))
        rw [if_pos hji]
      · exact Nat.zero_le _
    have he : Finset.univ.filter (fun j : Fin m => j < i) = Finset.Iio i := by
      ext j
      simp
    simp only [Finset.sum_boole, he, Fin.card_Iio,Nat.cast_id] at hu h
    exact h.not_ge hu
  · intro h
    have hl : (∑ j : Fin m, if j ≤ i then 1 else 0) ≤
        ∑ j, if (x (σ j)).1 = 0 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i hj
        have hs := ho j i hj
        rw [h] at hs
        rw [if_pos (le_antisymm hs (Fin.zero_le _))]
      · exact Nat.zero_le _
    have he : Finset.univ.filter (fun j : Fin m => j ≤ i) = Finset.Iic i := by
      ext j
      simp
    simp only [Finset.sum_boole, he, Fin.card_Iic, Nat.cast_id] at hl ⊢
    exact hl

theorem stable_prefix (x : Data 1 b m) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ i, packed x i = toLex ((x (σ i)).1,
        toLex (⟨(σ i).val,by omega⟩,(x (σ i)).2))) ∧
      (∀ i, i.val < kept x ↔ (x (σ i)).1 = 0) ∧
      (∀ i j, i < j → j.val < kept x → σ i < σ j) := by
  obtain ⟨σ,hσ,ho,hs⟩ := SortedJoin.stable_all x
  have hc := marker_count x σ ho
  refine ⟨σ,?_,hc,?_⟩
  · intro i
    rw [packed,hσ i,tag,dif_pos (σ i).isLt]
    rfl
  · intro i j hij hj
    have hi := (hc i).mp (lt_trans hij hj)
    have ht := hs i j hij.le (hi.trans ((hc j).mp hj).symm)
    exact lt_of_le_of_ne ht (σ.injective.ne hij.ne)

theorem read_cells (b m : ℕ) :
    From (fun x : Data 1 b m => result x) packed 0 := by
  apply From.wires
  intro i
  let j : Fin (count m) := ⟨i.val,i.isLt.trans_le (Primitives.width_clog m)⟩
  have h := (From.self (fun x : Data 1 b m => result x)).fst.get j
  exact ((h.map (unpack_cost _)).map (asPair _ _)).snd

theorem packed_width (b m : ℕ) :
    width (Fin m → Cell 1 b m) = m*(1+(Nat.clog 2 (m+1)+b)) := by
  rw [width_function,Fintype.card_fin]
  have h := cell_width 1 b m
  change 1 + width (Cell 1 b m) = _ at h
  rw [Nat.add_left_cancel h]

theorem sort_le (b m a : ℕ) : SortedJoin.sortNodes 0 b m ≤ SortedJoin.nodes a b m := by
  unfold SortedJoin.nodes SortedJoin.sortNodes SortedJoin.comparator SortedJoin.taggedWidth
  apply le_trans _ (Nat.le_add_right _ _)
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  omega

def budget (b m : ℕ) := 260000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^2

theorem physical (b m : ℕ) :
    Reversible (fun x : Data 1 b m => x) (fun x => (x,packed x)) (budget b m) := by
  by_cases hm : 0 < m
  · have h := (SortedJoin.sort_cost 0 b m).trans (read_cells b m)
    refine realize ((From.self _).pair h) (From.self _).fst _ ?_
    rw [Nat.zero_add,Nat.add_zero]
    change 192 * SortedJoin.sortNodes 0 b m + width (Data 1 b m) +
      width (Data 1 b m × (Fin m → Cell 1 b m)) ≤ _
    rw [width_product,input_width,packed_width]
    let a := Nat.clog 2 (m+1)
    refine le_trans ?_ ((SortedJoin.budget_bound a b m hm).trans ?_)
    · have h₁ := Nat.mul_le_mul_left 192 (sort_le b m a)
      have h₂ := Nat.mul_le_mul_left m (show 1+b ≤ a+1+b by omega)
      have h₃ := Nat.mul_le_mul_left m (show 1+(a+b) ≤ 1+(1+(a+b)) by omega)
      unfold a at *
      omega
    · have hl : a ≤ Nat.clog 2 (2*m) := Nat.clog_mono_right 2 (by omega)
      unfold SortedJoin.budget budget
      apply Nat.mul_le_mul_right
      nlinarith only [Nat.mul_le_mul_left m hl,Nat.zero_le (m*b)]
  · have h : From (fun x : Data 1 b m => x) packed 0 := by
      apply From.wires
      intro i
      exact (hm (Nat.zero_lt_of_lt i.isLt)).elim
    refine realize ((From.self _).pair h) (From.self _).fst _ ?_
    simp [Data,budget,show m = 0 by omega]

end FourierSchur.Compaction

end
end

-- Fisher Gap
section

/-!
# Lemma 4.3. Converting distances to absolute positions

The same operation recovers the retained boundaries from the upper
limits on the insertion distances, and the insertion distances from
their destinations. Subtraction uses a complemented input and two
linear-size ripple-carry adders.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.PrefixCircuit
namespace FourierSchur.Fisher

variable {w : ℕ}

theorem gap_val (i x : Word w) : (gap i x).val = i.val - x.val := by
  rfl

theorem gap_inverse {i x : Word w} (hx : x ≤ i) : gap i (gap i x) = x := by
  apply Fin.ext
  rw [gap_val,gap_val]
  exact Nat.sub_sub_self hx

theorem gap_le (i x : Word w) : gap i x ≤ i := by
  exact Nat.sub_le _ _

theorem bits_cost (w : ℕ) :
    HasCost (fun x : Word w => BitVec.ofFin x) 0 := by
  refine HasCost.rewire (fun i : Fin w => ⟨i.val,i.isLt.trans_eq (SortedJoin.width_word w).symm⟩) ?_
  intro x
  funext i
  rw [Function.comp_apply,SortedJoin.code_word]
  change x.val.testBit i.val = (BitVec.ofFin x).getLsbD i.val
  rw [← BitVec.testBit_toNat]
  rfl

theorem word_cost (w : ℕ) : HasCost (fun x : BitVec w => x.toFin) 0 := by
  refine HasCost.rewire (fun i => (⟨i.val,i.isLt.trans_eq (SortedJoin.width_word w)⟩ : Fin w)) ?_
  intro x
  funext i
  rw [SortedJoin.code_word]
  change x.getLsbD i.val = x.toNat.testBit i.val
  rw [BitVec.testBit_toNat]

theorem complement_cost (w : ℕ) : HasCost (fun x : BitVec w => ~~~x) w := by
  refine (HasCost.ofBits (f := fun x : BitVec w => ~~~x) (s := 1) ?_).mono (by omega)
  intro i
  simp only [BitVec.getLsbD_not,decide_eq_true i.isLt,Bool.true_and]
  have h := (HasCost.id (BitVec w)).bit i
  exact BitArithmetic.gate (fun b _ => !b) h h

theorem modular_cost (i : Word w) :
    HasCost (fun x : Word w => (BitVec.ofFin i - BitVec.ofFin x).toFin) (13*w+8) := by
  have h := (ripple w).comp (((complement_cost w).comp (bits_cost w)).pair
    (HasCost.const (Word w) (1 : BitVec w)))
  have r := (word_cost w).comp ((ripple w).comp ((HasCost.const _ (BitVec.ofFin i)).pair h))
  simp only [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add]
  exact r.mono (by omega)

theorem word_lt (w : ℕ) : Compare (Word w) (4*w+5) := by
  have h := fin_compare (2^w)
  rw [Nat.clog_pow 2 w (by decide)] at h
  exact h

theorem gap_cost (i : Word w) : HasCost (gap i) (20*w+17) := by
  have lt := word_lt w
  unfold Compare at lt
  have h := lt.comp ((HasCost.id (Word w)).pair (HasCost.const _ i))
  have r := (select _).comp (h.pair ((HasCost.const _ (0 : Word w)).pair (modular_cost i)))
  have he : gap i = fun x : Word w => if decide (i < x) then 0
      else (BitVec.ofFin i - BitVec.ofFin x).toFin := by
    funext x
    simp only [decide_eq_true_eq]
    split
    · apply Fin.ext
      rw [gap_val,Fin.val_zero]
      exact Nat.sub_eq_zero_of_le (le_of_lt (show i.val < x.val from ‹i < x›))
    · apply Fin.ext
      change i.val - x.val = (BitVec.ofFin i - BitVec.ofFin x).toNat
      exact (BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def]
        change x.val ≤ i.val
        exact le_of_not_gt (show ¬i.val < x.val from ‹¬i < x›))).symm
  rw [he]
  exact r.mono (by rw [SortedJoin.width_word]; omega)

theorem widthFlag_cost (w : ℕ) :
    HasCost (fun x : Word w => widthFlag x) (w*(4*w+8)) := by
  have h (j : Fin w) : HasCost (fun x : Word w => widthFlag x j) (4*w+8) := by
    let a : Word w := ⟨2^j.val,Nat.pow_lt_pow_right (by decide) j.isLt⟩
    have lt := word_lt w
    unfold Compare at lt
    have cmp := lt.comp ((HasCost.const _ a).pair (HasCost.id (Word w)))
    have e : (fun x : Word w => widthFlag x j) = (fun x => !decide (x < a)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [widthFlag,Fin.lt_def,a]
    rw [e]
    have hn : HasCost (fun b : Bool => !b) 1 :=
      (HasCost.binary (fun b _ => !b)).comp ((HasCost.id Bool).pair (HasCost.id Bool))
    exact (hn.comp cmp).mono (by omega)
  simpa only [Fintype.card_fin] using
    HasCost.tabulate (f := fun (j : Fin w) x => widthFlag x j) h

def reflect (x : Word w → Word w) (i : Word w) : Word w := gap i (x i)

theorem reflect_inverse (x : Word w → Word w) (h : Valid x) : reflect (reflect x) = x := by
  exact funext (fun i => gap_inverse (h i))

theorem reflect_cost (w : ℕ) :
    HasCost (fun x : Word w → Word w => reflect x) (2^w*(20*w+17)) := by
  have h := HasCost.tabulate (fun i : Word w =>
    (gap_cost i).comp ((HasCost.id (Word w → Word w)).get i))
  rw [Fintype.card_fin] at h
  exact h.mono (by simp)

end FourierSchur.Fisher

end
end

-- Label Rank
section

/-! # Occupied letters and their compact ranks in Lemma 4.5

Letters and ranks are zero-based. The alphabet is the strictly increasing
list of occupied letters followed by invalid zero records. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRank
open RoutingRecord (Word)

variable {n d : ℕ}

def letters (x : Fin n → Fin d) : Finset (Fin d) := Finset.univ.image x

theorem mem_letters (x : Fin n → Fin d) (i : Fin n) : x i ∈ letters x :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem card_le (x : Fin n → Fin d) : (letters x).card ≤ min n d := by
  apply le_min
  · simpa [letters] using (Finset.card_image_le (f:=x) (s:=Finset.univ))
  · simpa using Finset.card_le_univ (letters x)

def letter (j : Fin d) : Word (Nat.clog 2 d) :=
  ⟨j.val, j.isLt.trans_le (Nat.le_pow_clog (by decide) d)⟩

def position (x : Fin n → Fin d) (i : Fin n) : Fin (letters x).card :=
  ((letters x).orderIsoOfFin rfl).symm ⟨x i, mem_letters x i⟩

def rank (x : Fin n → Fin d) (i : Fin n) : Word (Nat.clog 2 (n+1)) :=
  ⟨(position x i).val, ((position x i).isLt.trans_le ((card_le x).trans (min_le_left _ _))).trans_le
    ((Nat.le_succ n).trans (Nat.le_pow_clog (by decide) (n+1)))⟩

theorem rank_lt (x : Fin n → Fin d) (i : Fin n) : (rank x i).val < min n d :=
  (position x i).isLt.trans_le (card_le x)

theorem rank_sort (x : Fin n → Fin d) (i : Fin n) :
    (rank x i).val = (letters x).sort.idxOf (x i) :=
  (letters x).orderIsoOfFin_symm_apply rfl ⟨x i, mem_letters x i⟩

theorem rank_mono (x : Fin n → Fin d) (i j : Fin n) (h : x i ≤ x j) : rank x i ≤ rank x j :=
  ((letters x).orderIsoOfFin rfl).symm.monotone
    (show (⟨x i,mem_letters x i⟩ : letters x) ≤ ⟨x j,mem_letters x j⟩ from h)

theorem rank_lt_iff (x : Fin n → Fin d) (i j : Fin n) : rank x i < rank x j ↔ x i < x j := by
  change position x i < position x j ↔ _
  rw [position,position,OrderIso.lt_iff_lt]
  rfl

theorem rank_eq_iff (x : Fin n → Fin d) (i j : Fin n) : rank x i = rank x j ↔ x i = x j := by
  simp only [le_antisymm_iff, ← not_lt, rank_lt_iff]

theorem rank_surj (x : Fin n → Fin d) (j : ℕ) (hj : j < (letters x).card) :
    ∃ i : Fin n, (rank x i).val = j := by
  let z := (letters x).orderIsoOfFin rfl ⟨j,hj⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp z.property
  have he : (⟨x i, mem_letters x i⟩ : letters x) = z := Subtype.ext hi
  refine ⟨i,?_⟩
  change (position x i).val = j
  rw [position,he]
  exact congrArg Fin.val (((letters x).orderIsoOfFin rfl).symm_apply_apply ⟨j,hj⟩)

def alphabet (x : Fin n → Fin d) (j : Fin (min n d)) :
    Bool × Word (Nat.clog 2 d) :=
  if h : j.val < (letters x).card then
    (true,letter ((letters x).orderEmbOfFin rfl ⟨j.val,h⟩))
  else (false,0)

theorem alphabet_used (x : Fin n → Fin d) (j : Fin (min n d))
    (hj : j.val < (letters x).card) :
    alphabet x j = (true,letter ((letters x).orderEmbOfFin rfl ⟨j.val,hj⟩)) := by
  rw [alphabet, dif_pos hj]

theorem alphabet_spec (x : Fin n → Fin d) (i : Fin n) :
    (alphabet x ⟨(rank x i).val,rank_lt x i⟩).1 = true ∧
      (alphabet x ⟨(rank x i).val,rank_lt x i⟩).2.val = (x i).val := by
  have h := ((letters x).orderIsoOfFin rfl).apply_symm_apply ⟨x i,mem_letters x i⟩
  rw [alphabet_used x ⟨(rank x i).val,rank_lt x i⟩ (position x i).isLt]
  exact ⟨rfl,congrArg (fun z : letters x => z.val.val) h⟩

theorem alphabet_unused (x : Fin n → Fin d) (j : Fin (min n d))
    (hj : (letters x).card ≤ j.val) : alphabet x j = (false,0) := by
  rw [alphabet, dif_neg (not_lt.mpr hj)]

def budget (n d : ℕ) : ℕ :=
  100000000*n*(Nat.clog 2 (n+1)+Nat.clog 2 d)*(Nat.clog 2 (n+1))^3

end FourierSchur.LabelRank

end
end

-- Label Rank Bits
section

/-! # Wire conversions for the occupied-alphabet construction -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRankBits
open BitCircuit RoutingCircuit RoutingRecord SortedJoin
variable {n d a b : ℕ}

theorem const {A X B : Type} [Encoding A] [Encoding B] (f : X → A) (b : B) :
    From f (fun _ => b) 2 :=
  ⟨_, HasCost.const A b, fun _ => rfl⟩

theorem code_fin (x : Fin d) (i : Fin (width (Fin d))) :
    code x i = x.val.testBit i.val := by
  change (toBits x).getLsbD _ = _
  rw [← BitVec.testBit_toNat, toBits_val]

def widen (x : Fin d) : Word (Nat.clog 2 d) :=
  ⟨x.val,x.isLt.trans_le (Nat.le_pow_clog (by decide) d)⟩

theorem widen_cost (d : ℕ) :
    HasCost (fun x : Fin d => widen x) 0 := by
  refine HasCost.rewire (fun i => ⟨i.val,i.isLt.trans_eq (width_word _)⟩) ?_
  intro x
  funext i
  rw [Function.comp_apply, code_fin, code_word]
  rfl

def toWord (x : BitVec a) : Word a := ⟨x.toNat,x.isLt⟩

theorem toWord_cost (a : ℕ) : HasCost (fun x : BitVec a => toWord x) 0 := by
  refine HasCost.rewire (fun i => ⟨i.val,i.isLt.trans_eq (width_word _)⟩) ?_
  intro x
  funext i
  rw [Function.comp_apply,code_word]
  exact (BitVec.testBit_toNat x).symm

theorem pack_cost (a : ℕ) (q : Bool) :
    HasCost (fun w : Word a => pack w q) ((a+1)*2) := by
  have h : From (fun w : Word a => w) (fun w => code (pack w q)) (width (Word (a+1))*2) := by
    apply From.tab
    intro i
    by_cases hi : i.val = 0
    · have he (w : Word a) : code (pack w q) i = q := by
        rw [code_word,hi]
        have hu := update_pack w q
        simpa only [updateBit,Bool.not_not] using congrArg (!·) hu
      simp_rw [he]
      exact const _ _
    · let j : Fin (width (Word a)) := ⟨i.val-1,by
        rw [width_word]
        have := i.isLt.trans_eq (width_word (a+1))
        omega⟩
      have he (w : Word a) : code (pack w q) i = code w j := by
        rw [code_word,code_word,show i.val = j.val+1 by unfold j; simp; omega,
          ← Nat.testBit_div_two]
        exact congrArg (fun u : Word a => u.val.testBit j.val) (key_pack w q)
      simp_rw [he]
      exact ((From.self _).bit j).weaken (by decide)
  exact (PrefixCircuit.assemble _ h).mono (by rw [width_word])

def narrow (hd : 0 < d) (x : Word (Nat.clog 2 d)) : Fin d :=
  if h : x.val < d then ⟨x.val,h⟩ else ⟨0,hd⟩

theorem narrow_widen (hd : 0 < d) (x : Fin d) : narrow hd (widen x) = x := by
  rw [narrow, dif_pos (show (widen x).val < d from x.isLt)]
  rfl

theorem narrow_cost (hd : 0 < d) :
    HasCost (fun x : Word (Nat.clog 2 d) => narrow hd x) (7*Nat.clog 2 d+9) := by
  let b := Nat.clog 2 d
  let last : Word b := widen (⟨d-1,by omega⟩ : Fin d)
  let src := fun x : Word b => x
  have hs := From.self src
  have hcmp := fin_compare (2^b)
  rw [Nat.clog_pow 2 b (by decide)] at hcmp
  have h := (hs.pair (const src last)).map (show HasCost _ _ from hcmp)
  have h' := (h.pair ((const src (0 : Word b)).pair hs)).map (RoutingCircuit.select (Word b))
  have he (x : Word b) :
      (if decide (last < x) then (0 : Word b) else x) = widen (narrow hd x) := by
    apply Fin.ext
    simp only [decide_eq_true_eq,Fin.lt_def,narrow,widen,last]
    split <;> split <;> simp <;> omega
  have hz : From src (fun x => widen (narrow hd x)) (7*b+9) := by
    change From src (fun x => if decide (last < x) then (0 : Word b) else x) _ at h'
    simp_rw [he] at h'
    exact h'.weaken (by rw [width_word]; omega)
  apply PrefixCircuit.assemble
  refine hz.trans (t:=0) ?_
  apply From.wires
  intro i
  let j : Fin (width (Word b)) := ⟨i.val, i.isLt.trans_eq (width_word b).symm⟩
  have he' (x : Word b) : code (narrow hd x) i = code (widen (narrow hd x)) j := by
    rw [code_fin,code_word]
    rfl
  simp_rw [he']
  exact (From.self _).bit j

end FourierSchur.LabelRankBits

end
end

-- Label Rank Scan
section

/-! # Counting changes in a stable sorting network

Scan adjacent keys, retaining the count at every position. Undo the
network's permutation on the count words using its comparison trace. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LabelRankScan
open BitCircuit RoutingCircuit RoutingNetwork RoutingRecord StableRouting RestoreRouting
variable {n b w : ℕ}

def read (x : Data b 0 n) (i : ℕ) : Word b :=
  if h : i < count n then (ofLex (ofLex (unpack ((result x).1 ⟨i,h⟩))).2).1 else 0

def tally (w : ℕ) (x : Data b 0 n) : ℕ → BitVec w
  | 0 => 0
  | i+1 => tally w x i + (if decide (read x i < read x (i+1)) then 1 else 0)

def unsort (w : ℕ) (x : Data b 0 n) := restore x (tally w x)

theorem read_pos (x : Data b 0 n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i : Fin n, (result x).1 ⟨i.val, i.isLt.trans_le (Primitives.width_clog n)⟩ =
      ↑(tag x (σ i).val)) (i : Fin n) : read x i.val = (x (σ i)).1 := by
  rw [read,dif_pos (i.isLt.trans_le (Primitives.width_clog n)),hσ,tag,dif_pos (σ i).isLt]
  rfl

theorem read_cost (b n i : ℕ) : From (fun x : Data b 0 n => result x) (fun x => read x i) 2 := by
  by_cases hi : i < count n
  · simp only [read,dif_pos hi]
    have h := ((From.self (fun x : Data b 0 n => result x)).fst.get ⟨i,hi⟩).map
      (untag_cost b 0 n)
    exact h.fst.weaken (by decide)
  · simp only [read,dif_neg hi]
    exact ⟨_,HasCost.const _ _,fun _ => rfl⟩

def step (b w : ℕ) := 4 + (4*b+5) + 4 + w*3 + (6*w+2)

theorem scan_cost (b w n : ℕ) :
    From (fun x : Data b 0 n => result x) (fun x => take (count n) (tally w x))
      (2 + count n * step b w) := by
  have h₀ : From (fun x : Data b 0 n => result x) (fun x => tally w x 0) 2 :=
    ⟨_, HasCost.const _ (0 : BitVec w), fun _ => rfl⟩
  have h := PrefixCircuit.scan (n:=count n) (tally w) h₀ (t:=step b w)
  have hs : From (fun x : Data b 0 n => result x)
      (fun x => take (count n+1) (tally w x)) (2 + count n * step b w) := by
    apply h
    intro i _
    let u := fun x : Data b 0 n => (result x,tally w x i)
    have hu := From.self u
    have hr := (read_cost b n (i+1)).pair (read_cost b n i)
    have hc := fin_compare (2^b)
    rw [Nat.clog_pow 2 b (by decide)] at hc
    have hm := hu.fst.trans (hr.map (show HasCost _ _ from hc))
    have h₁ : From u (fun _ => (1 : BitVec w)) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
    have h₂ : From u (fun _ => (0 : BitVec w)) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
    have hy := (hm.pair (h₁.pair h₂)).map (RoutingCircuit.select (BitVec w))
    simp only [tally]
    refine ((hu.snd.pair hy).map (PrefixCircuit.ripple w)).weaken ?_
    have hw : width (BitVec w) = w := rfl
    unfold step
    rw [hw]
    omega
  refine hs.trans (t:=0) ?_
  exact From.wires (fun j => (From.self _).get j.castSucc)

theorem sort_cost (b w n : ℕ) :
    From (fun x : Data b 0 n => x) result (SortedJoin.sortNodes b w n) := by
  have h := (both (network n) (cell_compare b 0 n)).1
  rw [cell_width] at h
  have hc := (pad_cost b 0 n (count n)).trans (h.restrict (fun x : Data b 0 n => padded x))
  apply hc.weaken
  unfold SortedJoin.sortNodes SortedJoin.comparator SortedJoin.taggedWidth
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

def cost (b w n : ℕ) := SortedJoin.nodes b w n + (2 + count n * step b w)

theorem unsort_cost (b w n : ℕ) :
    From (fun x : Data b 0 n => x) (unsort w) (cost b w n) := by
  let u := fun x : Data b 0 n => (take (count n) (tally w x),(result x).2)
  have hu := From.self u
  have hr := restore_cost u (tally w) hu.fst hu.snd
  have hs := (sort_cost b w n).trans (((scan_cost b w n).pair (From.self _).snd).trans hr)
  apply hs.weaken
  have he : width (BitVec w) = w := rfl
  have hb : (network n).cost * (4*(width (BitVec w)*3)) ≤ SortedJoin.restoreNodes b w n := by
    unfold SortedJoin.restoreNodes
    exact Nat.mul_le_mul_left _ (by omega)
  unfold cost SortedJoin.nodes
  omega

end FourierSchur.LabelRankScan

end
end

-- Sparse Lookup
section

/-! # Batched lookup for Lemma 4.3
Stable sorting with identity on misses and consistent repeated entries. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingRecord
namespace FourierSchur.SparseLookup
open SortedJoin (pack key updateBit)

abbrev Arr (w k : ℕ) := Fin k → Word w
abbrev Table (w m : ℕ) := Fin m → Word w × Word w

variable {X A B : Type} [Encoding A] [Encoding B] {u : X → A} {w m k s t : ℕ}

theorem wires {f : X → Fin m → B} {g : X → Fin k → B}
    (hf : From u f 0) (hg : From u g 0) :
    From u (fun x => Fin.append (f x) (g x)) 0 := by
  apply From.wires
  intro i
  cases i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact hf.get j
  | right j =>
    simp only [Fin.append_right]
    exact hg.get j

theorem append {f : X → Fin m → B} {g : X → Fin k → B}
    (hf : From u f s) (hg : From u g t) :
    From u (fun x => Fin.append (f x) (g x)) (s+t) := by
  have h := From.self (fun x => (f x,g x))
  exact (hf.pair hg).trans (wires h.fst h.snd)

theorem from_eq {f g : X → B} (h : From u f s) (e : ∀ x, f x = g x) :
    From u g s := by
  rw [← funext e]
  exact h

theorem pack_cost (w : ℕ) (q : Bool) :
    HasCost (fun v : Word w => pack v q) ((w+1)*2) := by
  refine (ofCode (f := fun v : Word w => pack v q) (s := 2) ?_).mono
    (by rw [SortedJoin.width_word])
  intro i
  have hi := i.isLt.trans_eq (SortedJoin.width_word (w+1))
  simp only [SortedJoin.code_word]
  by_cases h : i.val = 0
  · have e (x : Word w) : (pack x q).val.testBit i.val = q := by
      rw [h]
      cases q <;> simp [pack]
    simp only [e]
    exact HasCost.const _ q
  · let j : Fin (width (Word w)) :=
      ⟨i.val-1, (show i.val-1 < w by omega).trans_eq (SortedJoin.width_word w).symm⟩
    have hbit : HasCost (fun v : Word w => code v j) 0 :=
      HasCost.rewire (fun _ => j) (fun _ => rfl)
    have he (x : Word w) : (pack x q).val.testBit i.val = code x j := by
      rw [SortedJoin.code_word]
      have hv : (pack x q).val / 2 = x.val := congrArg Fin.val (SortedJoin.key_pack x q)
      rw [show i.val = j.val + 1 by change i.val = i.val - 1 + 1; omega, Nat.testBit_succ,hv]
    simp only [he]
    exact hbit.mono (by decide)

def merged (d : Table w m) (q : Arr w k) : SortedJoin.Input w w (m+k) :=
  Fin.append (fun i => (pack (d i).1 false,(d i).2)) (fun i => (pack (q i) true,q i))

def read (d : Table w m) (q : Arr w k) (i : Fin k) : Word w :=
  let y := SortedJoin.answer (merged d q) (Fin.natAdd m i)
  if y.1 then y.2.2.2 else q i

theorem left (d : Table w m) (q : Arr w k) (i : Fin m) :
    merged d q (Fin.castAdd k i) = (pack (d i).1 false,(d i).2) :=
  Fin.append_left _ _ _

theorem right (d : Table w m) (q : Arr w k) (i : Fin k) :
    merged d q (Fin.natAdd m i) = (pack (q i) true,q i) :=
  Fin.append_right _ _ _

theorem read_correct (f : Word w → Word w) (d : Table w m) (q : Arr w k)
    (hd : ∀ j, f (d j).1 = (d j).2)
    (h₀ : ∀ v, (∀ j, (d j).1 ≠ v) → f v = v) (i : Fin k) :
    read d q i = f (q i) := by
  have hi : updateBit (merged d q (Fin.natAdd m i)).1 = false := by
    rw [right]
    exact SortedJoin.update_pack _ true
  rcases SortedJoin.exact_spec (merged d q) (Fin.natAdd m i) hi with
    ⟨he,hn⟩ | ⟨j,hj,_,he⟩
  · simp only [read,he,Bool.false_eq_true,if_false]
    symm
    apply h₀
    intro r hr
    apply hn (Fin.castAdd k r)
    simp [SortedJoin.Match,left,right,SortedJoin.update_pack,SortedJoin.key_pack,hr]
  · simp only [read,he,if_true]
    cases j using Fin.addCases with
    | left r =>
      have hv := hj.2
      simp only [left,right,SortedJoin.key_pack] at hv
      rw [left]
      exact (hd r).symm.trans (congrArg f hv)
    | right r =>
      have hv := hj.1
      simp [right,SortedJoin.update_pack] at hv

theorem merged_cost {d : X → Table w m} {q : X → Arr w k} (hd : From u d 0)
    (hq : From u q 0) : From u (fun x => merged (d x) (q x)) ((m+k)*((w+1)*2)) := by
  unfold merged
  rw [Nat.add_mul]
  apply append
  · apply From.tab
    intro i
    exact ((((hd.get i).fst).map (pack_cost _ false)).pair (hd.get i).snd).weaken (by omega)
  · apply From.tab
    intro i
    exact (((hq.get i).map (pack_cost _ true)).pair (hq.get i)).weaken (by omega)

theorem read_cost {d : X → Table w m} {q : X → Arr w k} (hd : From u d 0)
    (hq : From u q 0) : From u (fun x => read (d x) (q x))
      ((m+k)*((w+1)*2) + SortedJoin.nodes w w (m+k) + k*(w*3)) := by
  have h := (merged_cost hd hq).trans ((SortedJoin.answer_cost _ _ _).restrict
    (fun x => merged (d x) (q x)))
  refine (h.pair hq).trans (t := k*(w*3)) ?_
  apply From.tab
  intro i
  have a := From.self (fun x => (SortedJoin.answer (merged (d x) (q x)),q x))
  have y := a.fst.get (Fin.natAdd m i)
  exact (y.fst.select y.snd.snd.snd (a.snd.get i)).weaken (by rw [SortedJoin.width_word]; omega)

/-- Cost per participating record, including the query tag and default selection. -/
def rate (w : ℕ) : ℕ := 10000000 * (w+1)^3

theorem rate_pos (w : ℕ) : 1 ≤ rate w := by
  unfold rate
  exact Nat.succ_le_of_lt (by positivity)

theorem join_bound (w n : ℕ) (hn : 0 < n) (hs : n ≤ 8*2^w) :
    SortedJoin.nodes w w n ≤ n * (8320000 * (w+1)^3) := by
  have hl : Nat.clog 2 (2*n) ≤ w+4 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add]
    omega
  have h₁ : w+w+Nat.clog 2 (2*n) ≤ 4*(w+1) := by omega
  have h₂ : (Nat.clog 2 (2*n))^2 ≤ (4*(w+1))^2 := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ SortedJoin.budget w w n := by
      refine le_trans ?_ (SortedJoin.budget_bound w w n hn)
      omega
    _ ≤ 130000*n*(4*(w+1))*(4*(w+1))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) h₂
    _ = _ := by ring

theorem lookup_bound (w m k : ℕ) (hk : 0 < k) (hs : m+k ≤ 8*2^w) :
    (m+k)*((w+1)*2) + SortedJoin.nodes w w (m+k) + k*(w*3) ≤ (m+k)*rate w := by
  have hp : w+1 ≤ (w+1)^3 := Nat.le_self_pow (by decide) _
  have h₁ := Nat.mul_le_mul_left (m+k) hp
  have h₂ := Nat.mul_le_mul_right w (Nat.le_add_left k m)
  unfold rate
  nlinarith only [h₁,h₂,join_bound w (m+k) (by omega) hs,Nat.zero_le ((m+k)*(w+1))]

theorem lookup {d : X → Table w m} {q : X → Arr w k} (f : X → Word w → Word w)
    (hs : m+k ≤ 8*2^w) (hd : From u d 0) (hq : From u q 0)
    (hit : ∀ x j, f x (d x j).1 = (d x j).2)
    (miss : ∀ x v, (∀ j, (d x j).1 ≠ v) → f x v = v) :
    From u (fun x i => f x (q x i)) ((m+k)*rate w) := by
  by_cases hk : 0 < k
  · refine from_eq ((read_cost hd hq).weaken (lookup_bound w m k hk hs)) ?_
    intro x
    exact funext (read_correct _ _ _ (hit x) (miss x))
  · apply From.weaken (s := 0) _ (Nat.zero_le _)
    apply From.wires
    intro i
    exact (hk (Nat.zero_lt_of_lt i.isLt)).elim

end FourierSchur.SparseLookup

end
end

-- Uniform Digit
section

/-! # A coherent uniform digit with a variable binary upper bound
For the register x = k−1, the target is the equal positive superposition
over y ≤ x.  Both the bound and its width flags are retained. The
additional control wires have target value zero. The norm estimate
charges the entire residual, including every nonzero control outcome.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.UniformDigit
open Model NandCompiler UniformDigitCore UniformDigitStart
open RoutingRecord (Word)
open scoped InnerProductSpace ComplexConjugate
variable {w m : ℕ}

def steps (b : ℕ) : ℕ := Nat.clog 2 (16*b+1)
def cost (w b : ℕ) : ℕ := 200000*(w+16*b+2)^6*(2*(16*b+1))^8
def budget (w m : ℕ) : ℕ := 200000 * (w+m+1)^6 * 256^m

def Good (a : Word w → ℝ) (m : ℕ) : Prop :=
  ∀ x, 0 ≤ a x ∧ 0 ≤ 1 - ((x.val:ℝ)+1) * a x ^ 2 ∧
    1 - ((x.val:ℝ)+1) * a x ^ 2 ≤ (1/2:ℝ)^(2^m)

theorem raise_good {a : Word w → ℝ} (h : Good a m) : Good (raise a) (m+1) := by
  intro x
  obtain ⟨ha,hl,hu⟩ := h x
  let q := 1 - ((x.val:ℝ)+1) * a x ^ 2
  have hle : q ≤ 1 := by unfold q; exact sub_le_self _ (by positivity)
  have he : 1 - ((x.val:ℝ)+1) * raise a x ^ 2 = q^2 * ((3+q)/4) := by
    unfold q raise
    ring
  have hq : 0 ≤ q := hl
  rw [he,pow_succ (2:ℕ) m,pow_mul]
  refine ⟨?_,by positivity,?_⟩
  · unfold raise
    exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) ha
  · exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith)).trans (pow_le_pow_left₀ hq hu 2)

theorem budget_next (w m : ℕ) :
    44*(3*budget w m+3000*(w+m+1)^6)+2 ≤ budget w (m+1) := by
  let L := (w+m+1)^6
  have hl : 1 ≤ L := by unfold L; exact Nat.one_le_pow _ _ (by omega)
  have h₁ : L ≤ L*256^m := Nat.le_mul_of_pos_right _ (by positivity)
  have h₂ : L*256^m ≤ (w+(m+1)+1)^6 * 256^m :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  unfold budget
  rw [pow_succ (256:ℕ) m,← mul_assoc (200000 * (w+(m+1)+1)^6) (256^m),mul_assoc 200000 ((w+m+1)^6)]
  change 44*(3*(200000*(L*256^m))+3000*L)+2 ≤ _
  rw [mul_assoc 200000 _ (256^m)]
  omega

theorem budget_steps (w b : ℕ) : budget w (steps b) ≤ cost w b := by
  have ht : steps b ≤ 16*b + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 16*b + 1)).le
  have hp : 2^steps b ≤ 2*(16*b+1) := by
    by_cases h : steps b = 0
    · rw [h,pow_zero]; omega
    have he : steps b-1 < steps b := by omega
    have h' : 2^(steps b-1) < 16*b+1 := Nat.pow_lt_of_lt_clog he
    conv_lhs => rw [show steps b = steps b-1+1 by omega,pow_succ]
    omega
  refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ?_
  rw [show (256:ℕ) = 2^8 by decide,← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hp _

theorem recursive (w : ℕ) (hw : 0 < w) (m : ℕ) :
    ∃ c : Circuit (size w m), c.length ≤ budget w m ∧ CleanCols c ∧
      ∃ a : Word w → ℝ, FlatCols c a ∧ Good a m := by
  induction m with
  | zero =>
    obtain ⟨c,hc,h,he⟩ := start w
    refine ⟨c,?_,fun s t hst y _ => h s.1 t.1 s.2 t.2 hst y,scale,he,?_⟩
    · rw [hc,budget,pow_zero,mul_one]
      have hh : w + 1 ≤ (w+0+1)^6 := by
        rw [Nat.add_zero]
        exact Nat.le_self_pow (by decide) _
      omega
    · intro x
      simpa only [pow_zero,pow_one] using scale_bound x
  | succ m ih =>
    obtain ⟨c,hc,h,a,ha,hg⟩ := ih
    have hp : HasMarks w m := by
      intro z hz good
      obtain ⟨f,hf,he⟩ := UniformDigitPhase.phase w m hw z hz good
      exact ⟨f,hf,fun ψ s => he ψ s.1 s.2⟩
    obtain ⟨d,hd,h',ha'⟩ := amplify h ha hp
    exact ⟨d,hd.trans (le_trans (by gcongr) (budget_next w m)),h',raise a,ha',raise_good hg⟩

theorem deficit (b : ℕ) :
    (1/2 : ℝ)^(2^steps b) ≤ ((2:ℝ)^b)⁻¹ ^ 16 / 2 := by
  have ht : 16*b+1 ≤ 2^steps b := Nat.le_pow_clog (by decide : 1<2) _
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ht).trans_eq ?_
  rw [one_div,pow_succ,inv_pow,mul_comm (16:ℕ),pow_mul,inv_pow,div_eq_mul_inv]

theorem columns (w b : ℕ) (hw : 0 < w) :
    ∃ c : Circuit (size w (steps b)), c.length ≤ cost w b ∧ CleanCols c ∧
      ∃ a : Word w → ℝ, FlatCols c a ∧ ∀ x, 0 ≤ a x ∧
        1 - ((2:ℝ)^b)⁻¹ ^ 16 / 2 ≤ Real.sqrt ((x.val:ℝ)+1) * a x := by
  obtain ⟨c,hc,h,a,ha,hg⟩ := recursive w hw (steps b)
  refine ⟨c,hc.trans (budget_steps w b),h,a,ha,fun x => ?_⟩
  obtain ⟨ha',hl,hu⟩ := hg x
  let r := Real.sqrt ((x.val:ℝ)+1) * a x
  have he : r^2 = ((x.val:ℝ)+1) * a x ^ 2 := by
    unfold r
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hp : 0 ≤ r := by unfold r; positivity
  have hr : r ≤ 1 := by nlinarith
  have hh := hu.trans (deficit b)
  exact ⟨ha',by change _ ≤ r; nlinarith [mul_le_of_le_one_right hp hr]⟩

def ideal (x : Word w) (m : ℕ) : Space (size w m) :=
  (Real.sqrt ((x.val:ℝ)+1) : ℂ)⁻¹ • ∑ y ∈ Finset.Iic x, ket (spot (tag x) y m)

theorem ideal_at (x y z : Word w) :
    ideal x m (spot (tag y) z m) =
      if y = x ∧ z ≤ x then (Real.sqrt ((x.val:ℝ)+1) : ℂ)⁻¹ else 0 := by
  have ht (i : Word w) : spot (tag y) z m = spot (tag x) i m ↔ y = x ∧ z = i := by
    have e : tag y = tag x ↔ y = x := ⟨fun h => congrArg Prod.fst h,congrArg tag⟩
    exact (key_eq (tag y) (tag x) z i (zeros m)).trans (by simp [e])
  rw [ideal,PiLp.smul_apply,smul_eq_mul]
  rw [show (∑ i ∈ Finset.Iic x, ket (spot (tag x) i m)) (spot (tag y) z m) =
      ∑ i ∈ Finset.Iic x, ket (spot (tag x) i m) (spot (tag y) z m) from
    map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Bits (size w m) => ℂ) (spot (tag y) z m)) _ _]
  by_cases h : y = x
  · subst y
    simp [ket,ht,Finset.sum_ite_eq]
  · simp [ket,ht,h]

theorem ideal_inner (x y : Word w) :
    ⟪ideal x m,ideal y m⟫_ℂ = if x = y then 1 else 0 := by
  conv_lhs => lhs; rw [ideal]
  rw [inner_smul_left, sum_inner]
  by_cases h : x = y
  · subst y
    have he (i : Word w) (hi : i ∈ Finset.Iic x) :
        ⟪ket (spot (tag x) i m), ideal x m⟫_ℂ = (Real.sqrt ((x.val:ℝ)+1) : ℂ)⁻¹ := by
      rw [ket_read,ideal_at,if_pos ⟨rfl,Finset.mem_Iic.mp hi⟩]
    rw [Finset.sum_congr rfl he]
    have hs : (Real.sqrt ((x.val:ℝ)+1) : ℂ)^2 = (x.val:ℂ)+1 :=
      by exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ (x.val:ℝ)+1)
    have hn : (Real.sqrt ((x.val:ℝ)+1) : ℂ) ≠ 0 := by norm_cast; positivity
    simp
    field_simp
    exact hs.symm
  · simp [h, ket_read, ideal_at]

theorem mixed_inner {c : Circuit (size w m)} {a : Word w → ℝ}
    (h : CleanCols c) (ha : FlatCols c a) (x y : Word w) :
    ⟪ideal x m,column c (tag y)⟫_ℂ =
      if x = y then ((Real.sqrt ((x.val:ℝ)+1) * a x : ℝ) : ℂ) else 0 := by
  rw [ideal,inner_smul_left,sum_inner]
  by_cases e : x = y
  · subst y
    have hh (i : Word w) (hi : i ∈ Finset.Iic x) :
        ⟪ket (spot (tag x) i m), column c (tag x)⟫_ℂ = (a x : ℂ) := by
      rw [ket_read,ha _ _ (Finset.mem_Iic.mp hi)]
    rw [Finset.sum_congr rfl hh]
    have hs : (Real.sqrt ((x.val:ℝ)+1) : ℂ)^2 = (x.val:ℂ)+1 :=
      by exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ (x.val:ℝ)+1)
    have hn : (Real.sqrt ((x.val:ℝ)+1) : ℂ) ≠ 0 := by norm_cast; positivity
    simp
    field_simp
    rw [hs]
  · rw [if_neg e,Finset.sum_eq_zero,mul_zero]
    intro i hi
    rw [ket_read]
    exact h _ _ (fun he => e (congrArg Prod.fst he)) i (Finset.mem_Iic.mp hi)

theorem ideal_norm (x : Word w) :
    ‖ideal x m‖ ^ 2 = 1 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),ideal_inner,if_pos rfl]
  simp

theorem column_norm (c : Circuit (size w m)) (x : Word w) :
    ‖column c (tag x)‖ ^ 2 = 1 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner_columns,if_pos rfl]
  simp

theorem err_orthogonal {c : Circuit (size w m)} {a : Word w → ℝ}
    (h : CleanCols c) (ha : FlatCols c a) (x y : Word w) (he : x ≠ y) :
    ⟪column c (tag x) - ideal x m,column c (tag y) - ideal y m⟫_ℂ = 0 := by
  have hne : tag y ≠ tag x := fun e => he (congrArg Prod.fst e.symm)
  rw [inner_sub_left, inner_sub_right,inner_sub_right,inner_columns,ideal_inner,
    mixed_inner h ha, ← inner_conj_symm, mixed_inner h ha]
  simp [he,hne,Ne.symm he]

theorem pythagoras {ι : Type} [Fintype ι] {n : ℕ} (f : ι → Space n)
    (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i, f i‖^2 = ∑ i, ‖f i‖^2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [inner_sum,Finset.sum_eq_single i,inner_self_eq_norm_sq]
    · exact fun j _ h => hf i j h.symm
    · simp

/-- Uniform relative norm bound on arbitrary coherent inputs.
The work register is included in the error relative to its zero state. -/
theorem digit (w b : ℕ) (hw : 0 < w) :
    ∃ c : Circuit (size w (steps b)), c.length ≤ cost w b ∧
      ∀ α : Word w → ℂ,
        ‖run c (∑ x, α x • input (tag x) (steps b)) - (∑ x, α x • ideal x (steps b))‖ ≤
          ((2:ℝ)^b)⁻¹ ^ 8 * ‖WithLp.toLp 2 α‖ := by
  obtain ⟨c,hc,h,a,ha,he⟩ := columns w b hw
  refine ⟨c,hc,?_⟩
  intro α
  let err (x : Word w) := column c (tag x) - ideal x (steps b)
  have hb (x : Word w) : ‖err x‖ ^ 2 ≤ ((2:ℝ)^b)⁻¹ ^ 16 := by
    rw [show err x = column c (tag x) - ideal x (steps b) from rfl,norm_sub_rev,
      norm_sub_sq (𝕜 := ℂ),ideal_norm,column_norm,mixed_inner h ha,if_pos rfl]
    rw [RCLike.re_to_complex,Complex.ofReal_re]
    linarith [(he x).2]
  have ho : ∀ (x y : Word w), x ≠ y → ⟪α x • err x, α y • err y⟫_ℂ = 0 := by
    intro x y hx
    unfold err
    rw [inner_smul_left,inner_smul_right,err_orthogonal h ha x y hx,mul_zero,mul_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [map_sum,← Finset.sum_sub_distrib]
  simp only [map_smul,← smul_sub]
  change ‖∑ x, α x • err x‖^2 ≤ _
  rw [pythagoras _ ho,mul_pow,← pow_mul,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_smul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

end FourierSchur.UniformDigit

end
end

-- Design SK Seed
section

/-! # Lemma 7.3. An even-word seed on exactly one ordered pair of qubits -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.DesignSK
open Model SpecialLibrary DenseLibrary
open scoped Matrix.Norms.L2Operator

variable {I : Type*} (S : I → UnitaryOn 2)

def value (w : List I) := (w.map S).prod

def special (V : UnitaryOn 2) : Prop := LinearMap.det V.toLinearEquiv.toLinearMap = 1

def dense : Prop := ∀ V : UnitaryOn 2, special V → ∀ δ : ℝ, 0 < δ →
    ∃ w : List I, ‖difference V (value S w)‖ ≤ δ

def closed : Prop := ∀ i, ∃ j, S j = (S i)⁻¹

def Budget (δ : ℝ) (k : ℕ) : Prop := ∀ V : UnitaryOn 2, special V →
    ∃ w : List I, w.length ≤ k ∧ Near (value S w) V δ

def pair (q : I × I) := S q.1 * S q.2

theorem append (u v : List I) : value S (u ++ v) = value S u * value S v := by
  simp only [value,List.map_append,List.prod_append]

theorem inverse (hc : closed S) (w : List I) :
    ∃ u : List I, u.length = w.length ∧ value S u = (value S w)⁻¹ := by
  induction w with
  | nil => exact ⟨[],rfl,by simp [value]⟩
  | cons i w ih =>
    obtain ⟨j,hj⟩ := hc i
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨u ++ [j],by simp [hu],?_⟩
    rw [append,he]
    simp [value,hj]

theorem commutator (hc : closed S) (u v : List I) :
    ∃ w : List I, w.length = 2*(u.length+v.length) ∧
      value S w = comm (value S u) (value S v) := by
  obtain ⟨r,hr,er⟩ := inverse S hc u
  obtain ⟨s,hs,es⟩ := inverse S hc v
  refine ⟨u ++ v ++ r ++ s,by simp only [List.length_append,hr,hs]; omega,?_⟩
  rw [append,append,append,er,es]
  rfl

theorem regroup (n : ℕ) (w : List I) (hn : w.length = 2*n) :
    ∃ u : List (I × I), u.length = n ∧ value (pair S) u = value S w := by
  induction n generalizing w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    rcases w with _|⟨i,_|⟨j,w⟩⟩
    · simp only [List.length_nil] at hn
      omega
    · simp only [List.length_cons,List.length_nil] at hn
      omega
    obtain ⟨u,hu,he⟩ := ih w (by simp only [List.length_cons] at hn; omega)
    refine ⟨(i,j) :: u,by simp [hu],?_⟩
    change S i * S j * value (pair S) u = S i * (S j * value S w)
    rw [he,mul_assoc]

theorem near {δ : ℝ} {A B : UnitaryOn 2} (h : ‖difference A B‖ ≤ δ) : Near B A δ := by
  intro x hx
  rw [norm_sub_rev,← difference_apply]
  exact ((difference A B).le_opNorm x).trans (by rw [hx,mul_one]; exact h)

theorem norm {δ : ℝ} {A B : UnitaryOn 2} (hδ : 0 ≤ δ) (h : Near B A δ) :
    ‖difference A B‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hδ
  intro x hx
  rw [difference_apply,norm_sub_rev]
  exact h x hx

theorem pair_closed (hc : closed S) : closed (pair S) := by
  rintro ⟨i,j⟩
  obtain ⟨v,hv⟩ := hc i
  obtain ⟨w,hw⟩ := hc j
  exact ⟨(w,v),by simp [pair,hv,hw]⟩

theorem special_mul {U V : UnitaryOn 2} (hu : special U) (hv : special V) :
    special (U*V) := by
  change LinearMap.det (U.toLinearEquiv.toLinearMap.comp V.toLinearEquiv.toLinearMap) = 1
  rw [LinearMap.det_comp,show LinearMap.det U.toLinearEquiv.toLinearMap = 1 from hu,one_mul]
  exact hv

theorem pair_special (hs : ∀ i, special (S i)) : ∀ i, special (pair S i) :=
  fun _ => special_mul (hs _) (hs _)

theorem word_special (hs : ∀ i, special (S i)) (w : List I) : special (value S w) := by
  induction w with
  | nil => exact LinearMap.det_id
  | cons i w ih => exact special_mul (hs i) ih

theorem pair_dense (hc : closed S) (hd : dense S) : dense (pair S) := by
  intro V hV δ hδ
  obtain ⟨A,B,hA,hB,rfl⟩ := SKTransfer.special_factors V hV
  obtain ⟨u,hu⟩ := hd A hA (δ/4) (by positivity)
  obtain ⟨v,hv⟩ := hd B hB (δ/4) (by positivity)
  obtain ⟨w,hw,he⟩ := commutator S hc u v
  obtain ⟨p,_,hp⟩ := regroup S _ _ hw
  refine ⟨p,?_⟩
  rw [hp,he]
  exact norm hδ.le (SKTransfer.comm_error (near hu) (near hv))

theorem seed (hd : dense S) {δ : ℝ} (hδ : 0 < δ) : ∃ k, Budget S δ k := by
  classical
  let _ := compact_unitaries (Bits 2)
  let A : Set (GroupU (Bits 2)) := {V | special (gateEquiv 2 V)}
  have ht : TotallyBounded A := isCompact_univ.totallyBounded.subset (Set.subset_univ A)
  obtain ⟨t,hsub,hfin,hcover⟩ :=
    Metric.finite_approx_of_totallyBounded ht (δ / 2) (half_pos hδ)
  have hc : ∀ u : t, ∃ w : List I, Near (value S w) (gateEquiv 2 u) (δ / 2) := by
    intro u
    obtain ⟨w,hw⟩ := hd _ (hsub u.property) _ (half_pos hδ)
    exact ⟨w,near hw⟩
  choose word hw using hc
  let _ := hfin.fintype
  obtain ⟨b,hb⟩ := (Set.finite_range (fun z => (word z).length)).bddAbove
  refine ⟨b,?_⟩
  intro V hV
  obtain ⟨U,rfl⟩ := (gateEquiv 2).surjective V
  have hm := hcover (show U ∈ A from hV)
  simp only [Set.mem_iUnion,Metric.mem_ball] at hm
  obtain ⟨W,hW,hUW⟩ := hm
  let y : t := ⟨W,hW⟩
  refine ⟨word y,hb ⟨y,rfl⟩,fun x hx => ?_⟩
  have hWU : dist W U ≤ δ / 2 := by rw [dist_comm]; exact hUW.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (gateEquiv 2 W x) _).trans
    ((add_le_add (hw y x hx) ((gate_error W U x hx).trans hWU)).trans_eq (add_halves δ))

end FourierSchur.DesignSK

end
end

-- Solovay Kitaev
section

/-!
# Finite synthesis with an explicit polylogarithmic gate bound

Only the constant-accuracy net uses compactness. An inverse-closed library
dense on SU in small dimension need not itself consist of special unitaries.
At the final commutator all scalar factors cancel, even for controlled targets.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SolovayKitaev
open Library LibrarySynthesis Model SpecialLibrary SKPrecision EffectiveLibrary

variable {G : Alphabet} {n b : ℕ}

theorem iterate (hc : Closed G) (hs : Special G) (hn : 1 ≤ n) (hn' : n ≤ 3)
    (h : Budget G n (tol 0) b) (j : ℕ) :
    Budget G n (tol j) (b * 1089^j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have ha := SKStep.upgrade hc hs hn hn' (pos (2 * 2^j)) (small _) ih
    have hb := SKStep.upgrade hc hs hn hn' (pos (3 * 2^j)) (small _) (relax ha (first j))
    rw [show b * 1089^(j+1) = 33 * (33 * (b * 1089^j)) by ring]
    exact relax hb (second j)

/-- One library-dependent constant works simultaneously in dimensions four
and eight and for all reciprocal error bounds. -/
theorem budget (hc : Closed G) (hu : Universal G) :
    ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ k : ℕ, k = 1 ∨ k = 2 →
      Budget G (k+1) (1 / (N:ℝ)) (c * (1 + Nat.log 2 N)^11) := by
  obtain ⟨b,hb⟩ := common_budget (SKTransfer.universal hu) (tol 0) (pow_pos (pos _) _)
  refine ⟨4*b,fun N hN k hk => ?_⟩
  have h := iterate (SpecialNormalize.closed G) (SpecialNormalize.special G)
    (by omega : 1 ≤ k+1) (by omega) (hb k hk) (depth N)
  have hs := SKTransfer.budget hc (relax h (enough hN))
  exact budget_mono hs (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (counts N))

theorem finite_synthesis (hc : Closed G) (hu : Universal G) :
    ∃ c : ℕ, ∀ (n r : ℕ) (C : Circuit n),
      ∃ D : Circuit (n+1), Witness G c 11 r C D := by
  obtain ⟨c,hc'⟩ := budget hc hu
  refine ⟨c+2,fun n r C => ?_⟩
  by_cases ht : C.length = 0
  · have hnil := List.length_eq_zero_iff.mp ht
    subst C
    refine ⟨[],fun g h => (List.not_mem_nil h).elim,le_rfl,by simp,?_⟩
    intro x _
    change ‖clean n 1 x - clean n 1 x‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  · have hp := Nat.pos_of_ne_zero ht
    obtain ⟨D,hD,hL,hE⟩ := from_budget (hc' (C.length * (r+3)) (by positivity)) C
    have he : (C.length:ℝ) * (1 / ((C.length * (r+3) : ℕ):ℝ)) = 1 / ((r:ℝ)+3) := by
      push_cast
      field_simp
    rw [he] at hE
    exact SKPadding.pad hu hc C D hD hL hE

/-- A.6, size and approximation, for every target word. -/
theorem gate_bound (hc : Closed G) (hu : Universal G) : GateBound G := by
  obtain ⟨c,h⟩ := finite_synthesis hc hu
  exact ⟨c,11,h⟩

end FourierSchur.SolovayKitaev

end
end

-- Effective Library Time
section

/-! # Polynomial-time operations on encoded requests

A time measure may charge the length of the output circuit and the
fractional precision as in Definition 2.1. Composition also specializes
to the usual input-length cost. The machine receives only the indicated
tape, even when the measure or index has extra information.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.EffectiveLibraryTime
open Computability Turing Model Model.Generation EffectiveLibraryFrame
open EffectiveLibraryOutput (extend_time poly_mono request request_length)
open Polynomial

variable {ι κ : Type} {x y z : ι → Tape} {w : ι → ℕ} {v : κ → ℕ}

def Writes {α : Type} (w : α → ℕ) (x y : α → Tape) : Prop :=
  ∃ (M : Machine) (P : Polynomial ℕ), (∀ j, Finite (M.tm.Γ j)) ∧
    ∀ i, (x i).length ≤ P.eval (w i) ∧ Prints M (x i) (y i) (P.eval (w i))

def Poly (f : Tape → Tape) : Prop := Writes List.length id f

def growth (M : Machine) (P : Polynomial ℕ) := C (pace M.tm + 1) * P

theorem growth_bound {M : Machine} {P : Polynomial ℕ} {a b : Tape} {n : ℕ}
    (ha : a.length ≤ P.eval n) (h : Prints M a b (P.eval n)) :
    b.length ≤ (growth M P).eval n := by
  rw [growth,eval_mul,eval_C,add_mul,one_mul,add_comm]
  exact h.length.trans (Nat.add_le_add_right ha _)

theorem Writes.output_bound (h : Writes w x y) :
    ∃ Q : Polynomial ℕ, ∀ i, (y i).length ≤ Q.eval (w i) := by
  obtain ⟨M,P,_,h⟩ := h
  exact ⟨growth M P,fun i => growth_bound (h i).1 (h i).2⟩

theorem Writes.reindex (h : Writes w x y) (f : κ → ι) (Q : Polynomial ℕ)
    (hq : ∀ j, w (f j) ≤ Q.eval (v j)) :
    Writes v (fun j => x (f j)) (fun j => y (f j)) := by
  obtain ⟨M,P,hM,h⟩ := h
  refine ⟨M,P.comp Q,hM,?_⟩
  intro j
  rw [eval_comp]
  exact ⟨(h _).1.trans (poly_mono P (hq j)),extend_time (h _).2 (poly_mono P (hq j))⟩

theorem Writes.trans (h : Writes w x y) (h' : Writes w y z) : Writes w x z := by
  obtain ⟨M,P,hM,h⟩ := h
  obtain ⟨N,Q,hN,h'⟩ := h'
  refine ⟨EffectiveLibrarySeq.serial M N,
    P+Q+2*(P+Q+growth N Q)+6, EffectiveLibrarySeq.finite _ _ hM hN, ?_⟩
  intro i
  obtain ⟨hx,h₁⟩ := h i
  obtain ⟨hy,h₂⟩ := h' i
  have hz := growth_bound hy h₂
  simp only [eval_add,eval_mul,eval_ofNat]
  exact ⟨by omega,extend_time (EffectiveLibrarySeq.serial_prints _ _ h₁ h₂) (by omega)⟩

theorem Writes.append (h : Writes w x y) (h' : Writes w x z) :
    Writes w x (fun i => y i ++ z i) := by
  obtain ⟨M,P,hM,h⟩ := h
  obtain ⟨N,Q,hN,h'⟩ := h'
  refine ⟨EffectiveLibraryJoin.joined M N 0 0 [],
    2*P+P+Q+2*growth M P+2*growth N Q+6, EffectiveLibraryJoin.joined_finite _ _ hM hN _ _ _, ?_⟩
  intro i
  obtain ⟨hx,h₁⟩ := h i
  obtain ⟨hx',h₂⟩ := h' i
  have hy := growth_bound hx h₁
  have hz := growth_bound hx' h₂
  have hs := EffectiveLibraryJoin.concat M N [] (a:=[]) (b:=[]) (y:=y i) (z:=z i) h₁ h₂
  simp only [eval_add,eval_mul,eval_ofNat]
  exact ⟨by omega,extend_time hs (by omega)⟩

theorem Poly.const (s : Tape) : Poly (fun _ => s) := by
  refine ⟨EffectiveLibraryOutput.printer s,X+1,fun _ => inferInstanceAs (Finite Γ'),?_⟩
  intro t
  rw [eval_add,eval_X,eval_one]
  exact ⟨Nat.le_succ _,EffectiveLibraryOutput.output _ _⟩

theorem Poly.apply {f : Tape → Tape} (h : Poly f) {Q : Polynomial ℕ}
    (hx : ∀ i, (x i).length ≤ Q.eval (w i)) :
    Writes w x (fun i => f (x i)) := by
  exact Writes.reindex h x Q hx

theorem Writes.then_apply (h : Writes w x y) {f : Tape → Tape} (hf : Poly f) :
    Writes w x (fun i => f (y i)) := by
  obtain ⟨Q,hQ⟩ := h.output_bound
  exact h.trans (hf.apply hQ)

theorem Poly.comp {f g : Tape → Tape} (hf : Poly f) (hg : Poly g) : Poly (f ∘ g) := by
  exact Writes.then_apply hg hf

theorem Poly.append {f g : Tape → Tape} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := by
  exact Writes.append hf hg

def query (params : Encoding ι Bool) (t : ι × ℕ) : Tape :=
  (params.encode t.1).map Γ'.bit ++ request t.2

def charge (params : Encoding ι Bool) {width : ι → ℕ}
    (D : ∀ i, Circuit (width i)) (t : ι × ℕ) : ℕ :=
  (D t.1).length + t.2 + (params.encode t.1).length

theorem query_bound (params : Encoding ι Bool) {width : ι → ℕ}
    (D : ∀ i, Circuit (width i)) (t : ι × ℕ) :
    (query params t).length ≤ (X+2 : Polynomial ℕ).eval (charge params D t) := by
  have h := request_length t.2
  simp only [query,charge,List.length_append,List.length_map,eval_add,eval_X,eval_ofNat]
  omega

def describes {width : ι → ℕ} (D : ∀ i, Circuit (width i)) (t : ι × ℕ) (s : Tape) : Prop :=
  ∃ ts : List Tape, List.Forall₂ (Describes t.2) (D t.1) ts ∧ s = unsigned (width t.1) ++ ts.flatten

theorem uniform_iff (params : Encoding ι Bool) {width : ι → ℕ}
    (D : ∀ i, Circuit (width i)) :
    Generation.Uniform params width D ↔
      ∃ y, Writes (charge params D) (query params) y ∧ ∀ t, describes D t (y t) := by
  constructor
  · rintro ⟨M,P,hM,h⟩
    choose ts hs ht using h
    refine ⟨fun t => unsigned (width t.1) ++ (ts t.1 t.2).flatten, ⟨M,P+(X+2),hM,?_⟩,
      fun t => ⟨_,hs _ _,rfl⟩⟩
    intro t
    rw [eval_add]
    refine ⟨(query_bound params D t).trans (Nat.le_add_left _ _),?_⟩
    have h₁ : Prints M (query params t) (unsigned (width t.1) ++ (ts t.1 t.2).flatten)
        (P.eval (charge params D t)) := by
      simpa only [query,request,List.append_assoc,Prints,charge] using ht t.1 t.2
    exact extend_time h₁ (Nat.le_add_right _ _)
  · rintro ⟨y,⟨M,P,hM,h⟩,hy⟩
    refine ⟨M,P,hM,?_⟩
    intro i p
    obtain ⟨ts,hs,he⟩ := hy (i,p)
    have ht := (h (i,p)).2
    rw [he] at ht
    refine ⟨ts,hs,?_⟩
    simpa only [query,request,List.append_assoc,Prints,charge] using ht

/-- A polynomial-time change of input parameters preserves generation
when the original precision field is passed through intact. -/
theorem uniform_pullback {params : Encoding ι Bool} {width : ι → ℕ}
    {D : ∀ i, Circuit (width i)} (h : Generation.Uniform params width D)
    (f : κ → ι) (q : Encoding κ Bool) (r : Tape → Tape) (hr : Poly r)
    (he : ∀ i p, r (query q (i,p)) = query params (f i,p)) :
    Generation.Uniform q (fun i => width (f i)) (fun i => D (f i)) := by
  let E := fun i => D (f i)
  let g : κ × ℕ → ι × ℕ := fun t => (f t.1,t.2)
  obtain ⟨y,hw,hy⟩ := (uniform_iff params D).mp h
  have h₁ := hr.apply (query_bound q E)
  have h₂ : (fun i => r (query q i)) = fun i => query params (g i) := funext fun t => he _ _
  rw [h₂] at h₁
  obtain ⟨P,hP⟩ := h₁.output_bound
  apply (uniform_iff _ E).mpr
  refine ⟨fun t => y (g t),h₁.trans (hw.reindex g (X+P) ?_), fun t => hy (g t)⟩
  intro t
  have hi := hP t
  simp only [query,List.length_append,List.length_map,g] at hi
  simp only [charge,g,E,eval_add,eval_X] at hi ⊢
  omega

end FourierSchur.EffectiveLibraryTime

end

/-! # Single-pass tape transformations on the precise TM2 model

A finite-state transducer may output any fixed finite word on a
transition and an additional fixed word when the input is exhausted.
Its program uses one temporary stack and restores both states.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FourierSchur.EffectiveLibraryScan
open Computability Turing Model.Generation EffectiveLibraryFrame EffectiveLibraryTime
open Polynomial

structure Reader (S : Type) where
  initial : S
  next : S → Γ' → S
  emit : S → Γ' → Tape
  finish : S → Tape

variable {S : Type} (R : Reader S)

/-- Mathematical action, including the word emitted at end of input. -/
def scan : S → Tape → Tape
  | s, [] => R.finish s
  | s, a::xs => R.emit s a ++ scan (R.next s a) xs

def read (x : Tape) : Tape := scan R R.initial x

abbrev Letters (_ : Bool) := Γ'
abbrev Var (S : Type) := S × Option Γ'
abbrev Command (S : Type) := TM2.Stmt Letters Bool (Var S)
abbrev Config (S : Type) := TM2.Cfg Letters Bool (Var S)

def words (x y : Tape) : Stack Letters
  | false => x
  | true => y

theorem update_left (x y z : Tape) :
    Function.update (words x y) false z = words z y := by
  funext b; cases b <;> rfl

theorem update_right (x y z : Tape) :
    Function.update (words x y) true z = words x z := by
  funext b; cases b <;> rfl

open scoped Classical

def chooseCmd (f : Var S → Command S) : List (Var S) → Command S
  | [] => .halt
  | v::vs => .branch (fun w => decide (w = v)) (f v) (chooseCmd f vs)

theorem choose_eval (f : Var S → Command S) (v : Var S) (st : Stack Letters)
    (vs : List (Var S)) (hv : v ∈ vs) :
    TM2.stepAux (chooseCmd f vs) v st = TM2.stepAux (f v) v st := by
  induction vs with
  | nil => simp at hv
  | cons u vs ih =>
    rw [chooseCmd,TM2.stepAux]
    by_cases hu : v = u
    · subst u; simp
    · simp only [hu,decide_false,cond_false]
      exact ih ((List.mem_cons.mp hv).resolve_left hu)

def write : Tape → Command S → Command S
  | [], q => q
  | a::xs, q => .push true (fun _ => a) (write xs q)

theorem write_eval (b : Tape) (q : Command S) (v : Var S) (x y : Tape) :
    TM2.stepAux (write b q) v (words x y) =
      TM2.stepAux q v (words x (b.reverse ++ y)) := by
  induction b generalizing y with
  | nil => rfl
  | cons a xs ih =>
    rw [write,TM2.stepAux,update_right,ih,List.reverse_cons,List.append_assoc,List.singleton_append]
    rfl

def jump (s : S) (b : Bool) : Command S :=
  .load (fun _ => (s,none)) (.goto (fun _ => b))

def process : Var S → Command S
  | (s,none) => write (R.finish s) (jump R.initial true)
  | (s,some a) => write (R.emit s a) (jump (R.next s a) false)

variable [Fintype S]

def program : Bool → Command S
  | false => .pop false (fun v a => (v.1,a))
      (chooseCmd (process R) (Finset.univ.toList))
  | true => .pop true (fun v a => (v.1,a)) (.branch (fun v => v.2.isSome)
      (.push false (fun v => v.2.getD .comma) (jump R.initial true))
      (.load (fun _ => (R.initial,none)) .halt))

def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ := Letters
  Γk₀Fin := inferInstanceAs (Fintype Γ')
  Λ := Bool
  main := false
  σ := Var S
  initialState := (R.initial,none)
  m := program R

def aux : Machine where
  tm := machine R
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

def start (s : S) (x y : Tape) : Config S := ⟨some false,(s,none),words x y⟩
def reverseState (x y : Tape) : Config S := ⟨some true,(R.initial,none),words x y⟩
def stop (x : Tape) : Config S := ⟨none,(R.initial,none),words x []⟩

abbrev steps := Runs (TM2.step (program R))

theorem scanning (s : S) (x y : Tape) :
    steps R (x.length+1) (start s x y) (reverseState R [] ((scan R s x).reverse ++ y)) := by
  induction x generalizing s y with
  | nil =>
    apply Runs.step
    rw [start,TM2.step,program,TM2.stepAux,update_left,choose_eval _ _ _ _ (by simp)]
    change some (TM2.stepAux (write (R.finish s) (jump R.initial true)) (s,none) (words [] y)) = _
    rw [write_eval]; rfl
  | cons a x ih =>
    have h : steps R 1 (start s (a::x) y)
        (start (R.next s a) x ((R.emit s a).reverse ++ y)) := by
      apply Runs.step
      rw [start,TM2.step,program,TM2.stepAux,update_left,choose_eval _ _ _ _ (by simp)]
      change some (TM2.stepAux (write (R.emit s a) (jump (R.next s a) false))
        (s,some a) (words x y)) = _
      rw [write_eval]; rfl
    rw [scan,List.reverse_append,List.append_assoc,List.length_cons,Nat.add_comm (x.length+1)]
    exact h.trans (ih _ _)

theorem reversing (x y : Tape) :
    steps R (y.length+1) (reverseState R x y) (stop R (y.reverse ++ x)) := by
  induction y generalizing x with
  | nil =>
    apply Runs.step
    rw [reverseState,TM2.step,program,TM2.stepAux,update_right]; rfl
  | cons a y ih =>
    have h : steps R 1 (reverseState R x (a::y)) (reverseState R (a::x) y) := by
      apply Runs.step
      rw [reverseState,TM2.step,program,TM2.stepAux,update_right]
      change some (TM2.stepAux (.push false (fun v : Var S => v.2.getD .comma)
        (jump R.initial true)) (R.initial,some a) (words x y)) = _
      rw [TM2.stepAux,update_left]; rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm (y.length+1)]
    exact h.trans (ih _)

theorem writes_length (x : Tape) :
    (read R x).length ≤ pace (machine R) * (x.length+1) := by
  have h := machine_growth (machine R) (start R.initial x [])
    (reverseState R [] ((scan R R.initial x).reverse ++ [])) true (scanning R R.initial x [])
  change ((read R x).reverse ++ []).length ≤ 0 + pace (machine R) * (x.length+1) at h
  simpa using h

theorem prints (x : Tape) :
    Prints (aux R) x (read R x) (x.length + 1 + ((read R x).length + 1)) := by
  have hi : (initList (machine R) x : Config S) = start R.initial x [] := by
    have h : (initList (machine R) x : Config S).stk = words x [] := by
      funext b; cases b <;> rfl
    exact congrArg (fun s => (⟨some false,(R.initial,none),s⟩ : Config S)) h
  have he : (haltList (machine R) (read R x) : Config S) = stop R (read R x) := by
    have h : (haltList (machine R) (read R x) : Config S).stk = words (read R x) [] := by
      funext b; cases b <;> rfl
    exact congrArg (fun s => (⟨none,(R.initial,none),s⟩ : Config S)) h
  change steps R _ (initList (machine R) (x.map (id : Γ' → Γ')))
    (haltList (machine R) ((read R x).map (id : Γ' → Γ')))
  rw [List.map_id,List.map_id,hi,he]
  have h := scanning R R.initial x []
  have h' := reversing R [] (read R x).reverse
  simp only [List.append_nil] at h
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h'
  exact h.trans h'

theorem poly_read : Poly (read R) := by
  refine ⟨aux R,X+1+(C (pace (machine R))*(X+1)+1),
    fun _ => inferInstanceAs (Finite Γ'),?_⟩
  intro x
  simp only [eval_add,eval_mul,eval_C,eval_one,eval_X,id]
  have h := writes_length R x
  exact ⟨by omega,EffectiveLibraryOutput.extend_time (prints R x) (by omega)⟩

/-- Expanding individual input characters into fixed words. -/
theorem poly_flatMap (f : Γ' → Tape) : Poly (fun x => x.flatMap f) := by
  let T : Reader Unit := ⟨(),fun _ _ => (),fun _ => f,fun _ => []⟩
  have h : read T = fun x => x.flatMap f := by
    funext x
    change scan T () x = x.flatMap f
    induction x with
    | nil => rfl
    | cons a x ih =>
      rw [scan,List.flatMap_cons]
      exact congrArg (fun y => f a ++ y) ih
  rw [← h]
  exact poly_read T

theorem poly_map (f : Γ' → Γ') : Poly (fun x => x.map f) := by
  have h : (fun x : Tape => x.map f) = (fun x => x.flatMap (fun a => [f a])) := by
    funext x
    induction x <;> simp_all
  rw [h]
  exact poly_flatMap _

theorem poly_id : Poly id := by
  have h : (fun x : Tape => x.map id) = id := by funext x; rw [List.map_id]; rfl
  rw [← h]
  exact poly_map _

end FourierSchur.EffectiveLibraryScan

end

/-! # Generation under a change of request format -/
noncomputable section
namespace FourierSchur.EffectiveLibraryInput
open Computability Model Model.Generation EffectiveLibrary EffectiveLibraryOutput
open EffectiveLibraryTime EffectiveLibraryScan

inductive Phase where
  | tag | bit | skip | rest
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.tag,.bit,.skip,.rest}, by intro p; cases p <;> simp⟩

def untag (s : Phase) : Reader Phase where
  initial := s
  next := fun
    | .tag,.bit false => .bit
    | .tag,_ => .skip
    | .bit,_ => .tag
    | .skip,.comma => .rest
    | .skip,_ => .skip
    | .rest,_ => .rest
  emit := fun
    | .tag,_ => []
    | .bit,a => [a]
    | .skip,.comma => [.comma]
    | .skip,_ => []
    | .rest,a => [a]
  finish := fun _ => []

theorem rest (s : Phase) (xs : Tape) : scan (untag s) .rest xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [scan]; exact congrArg (List.cons a) ih

theorem skip (s : Phase) (xs : List Bool) (p : ℕ) :
    scan (untag s) .skip (xs.map Γ'.bit ++ request p) = request p := by
  induction xs with
  | nil =>
    change Γ'.comma :: scan (untag s) .rest (unsigned p) = Γ'.comma :: unsigned p
    rw [rest]
  | cons a xs ih => exact ih

theorem remove_extra (xs ys : List Bool) (p : ℕ) :
    scan (untag .tag) .tag ((pairBits xs ys).map Γ'.bit ++ request p) =
      xs.map Γ'.bit ++ request p := by
  induction xs with
  | nil => exact skip _ ys p
  | cons a xs ih => exact congrArg (List.cons (Γ'.bit a)) ih

/-- A target generator remains uniform when its instance is paired with a
separate binary accuracy request. The matrix precision p is passed through. -/
theorem requests_uniform {ι : Type} {params : Encoding ι Bool} {width : ι → ℕ}
    {D : ∀ i, Circuit (width i)} (h : Generation.Uniform params width D) :
    Generation.Uniform (requests params) (fun t => width t.1) (fun t => D t.1) := by
  refine uniform_pullback h Prod.fst (requests params) _ (poly_read (untag .tag)) ?_
  intro i p
  exact remove_extra (params.encode i.1) (encodeNat i.2) p

theorem uniform_constant {ι : Type} (params : Encoding ι Bool) {n : ℕ} {D : Circuit n}
    (h : Fixed D) : Generation.Uniform params (fun _ => n) (fun _ => D) := by
  refine uniform_pullback h (fun _ => ()) params _ (poly_read (untag .skip)) ?_
  intro i p
  exact skip .skip (params.encode i) p

theorem uniform_word {ι : Type} (params : Encoding ι Bool) {G : Library.Alphabet}
    (hG : Efficient G) {n : ℕ} (D : Circuit n) (hD : Library.Allowed G D) :
    Generation.Uniform params (fun _ => n) (fun _ => D) := by
  exact uniform_constant params (every_word hG D hD)

end FourierSchur.EffectiveLibraryInput

end
end

-- Phase Log Complete
section

/-!
# Lemma 6.4

The inputs from Lemmas 6.3 and F.4 are explicit. No regularity of the
individual phases, local approximation, Taylor coefficient bound or
dyadic partition is assumed. The ordinary operator norm is used on the
paired word space. The output error is the squared Hilbert-space error
on arbitrary superpositions of the labelled columns.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogComplete
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogLine PhaseLogOperator
open PhaseLogCalls PhaseLogResult PhaseLogRetained Transport Set Matrix

def applied {k d : ℕ} (S : ℂ → Matrix (Register k d) (Register k d) ℂ)
    (n p : ℕ) (h : ℝ) : Matrix (Register k d) (Register k d) ℂ :=
  run (fun a : ℝ => S a) (program n p h)

def Accurate {k d : ℕ} (T : Realization k d) (H : Matrix (Register k d) (Register k d) ℂ)
    (h ε : ℝ) : Prop :=
  ∀ x : Labels k d → ℂ,
    (∑ i, ‖(H *ᵥ (atParameter T 0 *ᵥ x) - atParameter T h *ᵥ x) i‖ ^ 2) ≤
      ε^2 * ∑ j, ‖x j‖^2

/-- The schedule is chosen before the tableau dimensions and the matrix
    family. All calls use a retained parameter between h and 0. -/
theorem lemma_6_4 {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ K : ℝ, 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ n : ℕ, ∀ h ∈ Icc (-1:ℝ) 0,
          program n p h = (program n p (-1)).map (scale (-h)) ∧
          Inside h (program n p h) ∧ ((program n p h).length : ℝ) ≤ B*L^2 ∧
          ∀ (k d : ℕ) (T : Realization k d) (S : ℂ → Matrix (Register k d) (Register k d) ℂ),
            DifferentiableOn ℂ S (Ω K) →
            (∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (C*K^r)) →
            (∀ a ∈ Icc (-1:ℝ) 0, (S a)ᴴ * S a = 1) → S 0 = 1 →
            CarriesLines T S →
            (applied S n p h)ᴴ * applied S n p h = 1 ∧
            Accurate T (applied S n p h) h (Real.exp (-A*L)) := by
  obtain ⟨B,hB,h⟩ := uniform ha (by positivity : 0 ≤ 3*C + r*C)
  refine ⟨B,hB,fun L hL => ?_⟩
  obtain ⟨p,hp,hpl,h⟩ := h L hL
  refine ⟨p,hp,hpl,fun K hk hk' => ?_⟩
  obtain ⟨h₁,h₂⟩ := growth r hc hL hk hk'
  obtain ⟨n,hn⟩ := h K hk h₁
  refine ⟨n,fun t ht => ?_⟩
  obtain ⟨hin,hsize,he⟩ := hn t ht
  refine ⟨(retained t n p).symm,hin,hsize,?_⟩
  intro k d T S hs hb hu hz hg
  have hpath := from_operator hs hb hu hz
  have hk₀ : 0 < K := by linarith
  constructor
  · exact run_unitary (S := fun a : ℝ => S a)
      (fun a ha => hu a ⟨ht.1.trans ha.1,ha.2⟩) hin
  · exact all_columns hg (he _ (by positivity) h₂ _ S hpath)

/-- The same bound holds for any finite coherent control and reference
    register. The parameter is read from the control and left in place. -/
theorem controlled {k d : ℕ} {Γ : Type*} [Fintype Γ] (T : Realization k d)
    (H : Γ → Matrix (Register k d) (Register k d) ℂ) (h : Γ → ℝ) (ε : ℝ)
    (he : ∀ j, Accurate T (H j) (h j) ε) (x : Γ → Labels k d → ℂ) :
    (∑ j, ∑ i, ‖(H j *ᵥ (atParameter T 0 *ᵥ x j) -
      atParameter T (h j) *ᵥ x j) i‖ ^ 2) ≤ ε^2 * ∑ j, ∑ a, ‖x j a‖^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => he j (x j)

end FourierSchur.PhaseLogComplete

end
end

-- Phase Log Image
section

/-!
# Lemma 6.3, equality of the two paired-word images

The assumptions are the output of the wrapping tree and stability under
the adjacent Hecke generators. Membership is expressed using the range
projection of the transported isometry. The dimension argument is the
finite square-matrix identity that a coisometry is unitary.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Kronecker
namespace FourierSchur.PhaseLogImage
open HeckeEncoding HeckeTensor PhaseLogHecke Matrix

variable {ι α : Type*} [Fintype ι] [Fintype α]

def Belongs (A : Matrix ι α ℂ) (v : ι → ℂ) : Prop := A *ᵥ (Aᴴ *ᵥ v) = v

theorem Belongs.add {A : Matrix ι α ℂ} {v w : ι → ℂ} (h : Belongs A v) (g : Belongs A w) :
    Belongs A (v + w) := by
  rw [Belongs,Matrix.mulVec_add,Matrix.mulVec_add,h,g]

theorem Belongs.scale {A : Matrix ι α ℂ} {v : ι → ℂ} (h : Belongs A v) (z : ℂ) :
    Belongs A (z • v) := by
  rw [Belongs,Matrix.mulVec_smul,Matrix.mulVec_smul,h]

theorem images [DecidableEq α] {A W : Matrix ι α ℂ} (hw : Wᴴ * W = 1)
    (hm : ∀ x, Belongs A (fun i => W i x)) :
    (Wᴴ * A)ᴴ * (Wᴴ * A) = 1 ∧ W * (Wᴴ * A) = A := by
  have ha : A * (Wᴴ * A)ᴴ = W := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    ext i x
    exact congrFun (hm x) i
  have hv : Wᴴ * A * (Wᴴ * A)ᴴ = 1 := by rw [Matrix.mul_assoc,ha,hw]
  have hu := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hv
  refine ⟨hu,?_⟩
  calc
    W * (Wᴴ * A) = (A * (Wᴴ * A)ᴴ) * (Wᴴ * A) := congrArg (· * (Wᴴ * A)) ha.symm
    _ = A := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]

variable {k d : ℕ} {T : Realization k d} {t : ℝ}
  {A : Matrix (Register k d) (Labels k d) ℂ}

def left (X : Mat k d) : Matrix (Register k d) (Register k d) ℂ :=
  X ⊗ₖ (1 : Mat k d)

def right (X : Mat k d) : Matrix (Register k d) (Register k d) ℂ :=
  (1 : Mat k d) ⊗ₖ Xᵀ

theorem left_action (X Y : Mat k d) :
    left X *ᵥ Hecke.vec Y = Hecke.vec (X * Y) := by
  change (X ⊗ₖ (1 : Mat k d)) *ᵥ Matrix.vec Yᵀ = Matrix.vec (X * Y)ᵀ
  rw [Matrix.kronecker_mulVec_vec,Matrix.one_mul,Matrix.transpose_mul]

theorem right_action (X Y : Mat k d) :
    right X *ᵥ Hecke.vec Y = Hecke.vec (Y * X) := by
  change ((1 : Mat k d) ⊗ₖ Xᵀ) *ᵥ Matrix.vec Yᵀ = Matrix.vec (Y * X)ᵀ
  rw [Matrix.kronecker_mulVec_vec,Matrix.transpose_one,Matrix.mul_one,Matrix.transpose_mul]

def Seed (t : ℝ) (A : Matrix (Register k d) (Labels k d) ℂ) : Prop :=
  Belongs A (Hecke.vec (half k (principal t d)))

def Stable (t : ℝ) (A : Matrix (Register k d) (Labels k d) ℂ) : Prop :=
  ∀ (u : ℕ) (x : Register k d → ℂ), Belongs A x → Belongs A (left (family t k d u) *ᵥ x)

theorem stable_lift (T : Realization k d) (ht : 0 < t) (ha : Stable t A)
    (B : Blocks k) (X : Mat k d) (hx : Belongs A (Hecke.vec X)) :
    Belongs A (Hecke.vec (T.L t B * X)) := by
  have hb : B ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) :=
    T.generated t ht ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction generalizing X with
  | mem B hb =>
    obtain ⟨u,rfl⟩ := hb
    rw [T.generator t ht,← left_action]
    exact ha _ _ hx
  | algebraMap r =>
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul]
    exact hx.scale _
  | add a b _ _ h g =>
    rw [map_add,Matrix.add_mul]
    exact (h X hx).add (g X hx)
  | mul a b _ _ h g =>
    rw [map_mul,Matrix.mul_assoc]
    exact h _ (g X hx)

theorem belongs_column (T : Realization k d) (ht : 0 < t) (ha : Stable t A)
    (hs : Seed t A) (x : Labels k d) :
    Belongs A (fun i => W T t (principal t d) i x) := by
  exact (stable_lift T ht ha (unit x.2.1 x.2.2) _ hs).scale
    ((Real.sqrt (Z x.1.val (principal t d)):ℂ)⁻¹)

theorem image_identification (T : Realization k d) (ht : 0 < t) (ha : Stable t A)
    (hs : Seed t A) :
    ((W T t (principal t d))ᴴ * A)ᴴ * ((W T t (principal t d))ᴴ * A) = 1 ∧
      W T t (principal t d) * ((W T t (principal t d))ᴴ * A) = A := by
  exact images (principal_iso T ht) (belongs_column T ht ha hs)

end FourierSchur.PhaseLogImage

end
end

-- Phase Log Rigidity
section

/-!
# Rigidity of paired prefix types in Lemma 6.3

The sum of the contents in a prefix is a statistic of the prefix shape.
Its successive increments separate the tableau paths. A continuous family
of conjugates of each corresponding projection that commutes with that
projection cannot transfer amplitude between its two eigenspaces.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.PhaseLogRigidity
open Transport HeckeEncoding YoungIrrep Matrix Set

theorem rigid {A : Type*} [NormedRing A] (V U : ℝ → A) (P : A)
    (hp : P * P = P) (hv : ContinuousOn V (Icc (-1:ℝ) 0))
    (hu : ContinuousOn U (Icc (-1:ℝ) 0)) (hv0 : V 0 = 1) (hu0 : U 0 = 1)
    (hi : ∀ a ∈ Icc (-1:ℝ) 0, U a * V a = 1)
    (hc : ∀ a ∈ Icc (-1:ℝ) 0, Commute P (V a * P * U a))
    (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) : P * (V a * P) = V a * P := by
  let F := fun a => V a * P * U a
  have hf : ContinuousOn F (Icc (-1:ℝ) 0) := (hv.mul continuousOn_const).mul hu
  have hd (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 0) : F b * F b = F b := by
    unfold F
    rw [mul_assoc,← mul_assoc (U b),← mul_assoc (U b),hi b hb,one_mul,
      ← mul_assoc,mul_assoc (V b) P P,hp]
  have hid (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 0) :
      ((1-P)*F b) * ((1-P)*F b) = (1-P)*F b := by
    have hh : F b * (1-P) = (1-P) * F b := by
      rw [mul_sub,mul_one,sub_mul,one_mul,(hc b hb).eq]
    have hh' : (1-P)*(1-P) = 1-P := by
      rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
    rw [mul_assoc,← mul_assoc (F b),hh,mul_assoc (1-P) (F b),hd _ hb,← mul_assoc,hh']
  have hz : (1-P)*F 0 = 0 := by simp [F,hv0,hu0,sub_mul,hp]
  have he := prefix_zero isPreconnected_Icc _ (continuousOn_const.mul hf) hid
    (by norm_num : (0:ℝ) ∈ Icc (-1:ℝ) 0) ha hz
  have h := congrArg (· * V a) he
  change (1-P) * (V a * P * U a) * V a = 0 * V a at h
  rw [mul_assoc,mul_assoc (V a * P),hi a ha,mul_one,zero_mul,sub_mul,one_mul] at h
  exact (sub_eq_zero.mp h).symm

variable {k d : ℕ}

def tableau (b : Bool) (x : Labels k d) : Tableaux.SYT x.1.val :=
  if b then x.2.2 else x.2.1

def statistic (b : Bool) (n : ℕ) (x : Labels k d) : ℤ :=
  ∑ i : Fin k, if i.val < n then colVal (tableau b x) i else 0

theorem increment (b : Bool) (i : Fin k) (x : Labels k d) :
    statistic b (i.val+1) x = statistic b i.val x + colVal (tableau b x) i := by
  have he (j : Fin k) :
      (if j.val < i.val+1 then colVal (tableau b x) j else 0) =
        (if j.val < i.val then colVal (tableau b x) j else 0) +
        (if j = i then colVal (tableau b x) i else 0) := by
    by_cases h : j = i
    · subst j; simp
    · have hh : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [hh,h]
  simp only [statistic,he,Finset.sum_add_distrib]
  simp

theorem separate {x y : Labels k d}
    (hs : ∀ b n, statistic b n x = statistic b n y) : x = y := by
  have hh (b : Bool) (i : Fin k) : colVal (tableau b x) i = colVal (tableau b y) i := by
    have he := hs b (i.val+1)
    rw [increment,increment,hs b i.val] at he
    exact add_left_cancel he
  obtain ⟨⟨s,hs⟩,P,Q⟩ := x
  obtain ⟨⟨r,hr⟩,U,V⟩ := y
  have hsr : s = r := YoungIrrep.shape_unique P U (hh false)
  subst r
  have hp := YoungIrrep.tableau_unique P U (hh false)
  have hq := YoungIrrep.tableau_unique Q V (hh true)
  subst U V
  rfl

def indicator (b : Bool) (n : ℕ) (c : ℤ) (x : Labels k d) : ℂ :=
  if statistic b n x = c then 1 else 0

def proj (k d : ℕ) (b : Bool) (n : ℕ) (c : ℤ) : Matrix (Labels k d) (Labels k d) ℂ :=
  diagonal (indicator b n c)

theorem idem (b : Bool) (n : ℕ) (c : ℤ) : proj k d b n c * proj k d b n c = proj k d b n c := by
  unfold proj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  unfold indicator
  split <;> simp

theorem matrix_rigid {α : Type*} [Fintype α] [DecidableEq α]
    {V : ℝ → Matrix α α ℂ} (P : Matrix α α ℂ) (hp : P * P = P)
    (hv : ContinuousOn V (Icc (-1:ℝ) 0)) (hv0 : V 0 = 1)
    (hi : ∀ a ∈ Icc (-1:ℝ) 0, (V a)ᴴ * V a = 1)
    (hc : ∀ a ∈ Icc (-1:ℝ) 0, Commute P (V a * P * (V a)ᴴ))
    (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) : P * (V a * P) = V a * P := by
  exact rigid V (fun t => (V t)ᴴ) P hp hv hv.star hv0 (by simp [hv0]) hi hc a ha

set_option maxHeartbeats 500000 in
theorem diagonality {V : ℝ → Matrix (Labels k d) (Labels k d) ℂ}
    (hv : ContinuousOn V (Icc (-1:ℝ) 0)) (hv0 : V 0 = 1)
    (hi : ∀ a ∈ Icc (-1:ℝ) 0, (V a)ᴴ * V a = 1)
    (hc : ∀ (b : Bool) (n : ℕ) (c : ℤ), ∀ a ∈ Icc (-1:ℝ) 0,
      Commute (proj k d b n c) (V a * proj k d b n c * (V a)ᴴ))
    (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) {x y : Labels k d} (hne : x ≠ y) : V a x y = 0 := by
  by_contra h
  apply hne
  apply separate
  intro b n
  let c := statistic b n y
  have hr := matrix_rigid _ (idem b n c) hv hv0 hi
    (hc b n c) a ha
  have he := congrArg (fun M => M x y) hr
  change (proj k d b n c * (V a * proj k d b n c)) x y = (V a * proj k d b n c) x y at he
  by_contra hn
  simp only [proj,Matrix.diagonal_mul,Matrix.mul_diagonal,indicator,c,if_neg hn,
    if_true,mul_one,zero_mul] at he
  exact h he.symm

end FourierSchur.PhaseLogRigidity

end
end

-- Init Decay
section

/-! # Algorithm 5.3. The geometric loss at the actual halving parameter -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.InitDecay
open Tableaux HeckeEncoding AlphabetRestriction

variable {k r j b : ℕ} {L : ℝ}

def parameter (b j : ℕ) (L : ℝ) : ℝ :=
  Real.exp (4*Real.pi*b*L^2 / (2*(j:ℝ)))

theorem greater (hb : 1 ≤ b) (hj : 0 < j) (hl : 0 < L) :
    1 < parameter b j L := by
  rw [parameter,Real.one_lt_exp_iff]
  positivity

theorem power (hb : 1 ≤ b) (hj : 0 < j) (hr : r + Encoding.up r b ≤ j)
    (L : ℝ) (e : ℕ) (he : j - r ≤ e) :
    ((parameter b j L)⁻¹^2)^e ≤ Real.exp (-2*Real.pi*L^2) := by
  have hs : 2*(j:ℝ) ≤ 4*b*e := by
    exact_mod_cast (Encoding.halving_slack hb hr).trans (Nat.mul_le_mul_left _ he)
  have h := mul_le_mul_of_nonneg_left hs (sq_nonneg L)
  rw [parameter,← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_nat_mul,
    Real.exp_le_exp]
  push_cast
  field_simp
  nlinarith only [h]

theorem squared (hb : 1 ≤ b) (hj : 0 < j) (hr : r + Encoding.up r b ≤ j)
    (hl : 0 < L) (p : Labels k r) :
    1 - (coefficient p.1.val (principal (parameter b j L) (2*j))
      (Fin.castLE (show j ≤ 2*j by omega)))^2 ≤
      k * Real.exp (-2*Real.pi*L^2) := by
  have hp := p.1.property
  exact (principal_loss (s:=p.1.val) (show height p.1.val ≤ j by omega)
      (show j ≤ 2*j by omega) (greater hb hj hl)).trans
    (mul_le_mul_of_nonneg_left (power hb hj hr L _ (by omega)) (by positivity))

theorem lower (hb : 1 ≤ b) (hj : 0 < j) (hr : r + Encoding.up r b ≤ j)
    (hl : 0 < L) (p : Labels k r) :
    1 - k * Real.exp (-2*Real.pi*L^2) ≤
      coefficient p.1.val (principal (parameter b j L) (2*j))
        (Fin.castLE (show j ≤ 2*j by omega)) := by
  have hp := p.1.property
  have h := coefficient_pos (s:=p.1.val) (show height p.1.val ≤ j by omega)
    (show height p.1.val ≤ 2*j by omega)
    (principal_pos (zero_lt_one.trans (greater hb hj hl)) (2*j))
    (Fin.castLE (show j ≤ 2*j by omega))
  by_contra! hc
  have he : 0 ≤ k * Real.exp (-2*Real.pi*L^2) := by positivity
  nlinarith only [h,hc,he,squared hb hj hr hl p]

end FourierSchur.InitDecay

end
end

-- Small Corner
section

/-! # A.7. Addable and removable rows

Rows and columns have zero-based indices. The contents of all corners
are read in these same coordinates. A removable row has a unique
rightmost cell and it can be the last step of a standard tableau.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.SmallCorner
open Tableaux Finset YoungPrefix
open AlphabetRestriction (lengths lengths_mono)
variable {k : ℕ} {μ : Shape k}

abbrev Down (μ : Shape k) :=
  {i : Fin k // lengths μ (i.val+1) < lengths μ i.val}

abbrev AddRow (μ : Shape k) :=
  {i : Fin (k+1) // ∀ j : ℕ, j < i.val → lengths μ i.val < lengths μ j}

def y (i : Down μ) : ℝ := (lengths μ i.val.val : ℝ) - i.val.val - 1

def fresh (i : AddRow μ) : ℝ := (lengths μ i.val.val : ℝ) - i.val.val

theorem fresh_injective (μ : Shape k) : Function.Injective (fresh (μ:=μ)) := by
  intro i j he
  apply Subtype.ext
  apply Fin.ext
  unfold fresh at he
  rcases lt_trichotomy i.val.val j.val.val with h|h|h
  · have h₁ : (lengths μ j.val.val:ℝ) < lengths μ i.val.val := by
      exact_mod_cast j.property _ h
    have h₂ : (i.val.val:ℝ) < j.val.val := by exact_mod_cast h
    linarith
  · exact h
  · have h₁ : (lengths μ i.val.val:ℝ) < lengths μ j.val.val := by
      exact_mod_cast i.property _ h
    have h₂ : (j.val.val:ℝ) < i.val.val := by exact_mod_cast h
    linarith

theorem y_injective (μ : Shape k) : Function.Injective (y (μ:=μ)) := by
  intro i j he
  apply Subtype.ext
  apply Fin.ext
  unfold y at he
  rcases lt_trichotomy i.val.val j.val.val with h|h|h
  · have h₁ : (lengths μ j.val.val:ℝ) ≤ lengths μ i.val.val := by
      exact_mod_cast lengths_mono μ h.le
    have h₂ : (i.val.val:ℝ) < j.val.val := by exact_mod_cast h
    linarith
  · exact h
  · have h₁ : (lengths μ i.val.val:ℝ) ≤ lengths μ j.val.val := by
      exact_mod_cast lengths_mono μ h.le
    have h₂ : (j.val.val:ℝ) < i.val.val := by exact_mod_cast h
    linarith

theorem fresh_ne (i : AddRow μ) (j : Down μ) : fresh i ≠ y j := by
  unfold fresh y
  intro he
  rcases le_or_gt i.val.val j.val.val with h|h
  · have h₁ : (lengths μ j.val.val:ℝ) ≤ lengths μ i.val.val := by
      exact_mod_cast lengths_mono μ h
    have h₂ : (i.val.val:ℝ) ≤ j.val.val := by exact_mod_cast h
    linarith
  · have h₁ : (lengths μ i.val.val:ℝ) < lengths μ j.val.val := by
      exact_mod_cast i.property _ h
    have h₂ : (j.val.val:ℝ)+1 ≤ i.val.val := by exact_mod_cast (show j.val.val + 1 ≤ i.val.val from h)
    linarith

def nextRow : Option (Down μ) → AddRow μ
  | none => ⟨0,by simp⟩
  | some j => ⟨j.val.succ,fun l hl =>
      j.property.trans_le (lengths_mono μ (Nat.le_of_lt_succ hl))⟩

theorem nextRow_bijective (μ : Shape k) : Function.Bijective (nextRow (μ:=μ)) := by
  constructor
  · rintro (_|i) (_|j) he
    · rfl
    · have h : (0 : Fin (k+1)) = j.val.succ := congrArg Subtype.val he
      exact False.elim (Fin.succ_ne_zero _ h.symm)
    · have h : i.val.succ = 0 := congrArg Subtype.val he
      exact False.elim (Fin.succ_ne_zero _ h)
    · have h : i.val.succ = j.val.succ := congrArg Subtype.val he
      exact congrArg some (Subtype.ext (Fin.succ_injective _ h))
  · rintro ⟨i,hi⟩
    induction i using Fin.cases with
    | zero => exact ⟨none,rfl⟩
    | succ j => exact ⟨some ⟨j,hi _ (Nat.lt_succ_self _)⟩,rfl⟩

theorem rows_card (μ : Shape k) : Fintype.card (AddRow μ) = Fintype.card (Down μ) + 1 := by
  rw [← Fintype.card_congr (Equiv.ofBijective nextRow (nextRow_bijective μ)),Fintype.card_option]

theorem at_position (μ : Shape k) (i j : ℕ) :
    j < lengths μ i ↔ ∃ c : Cell μ, (row c).val = i ∧ (col c).val = j :=
  Partition.in_row μ (⟨i,Nat.lt_succ_self i⟩ : Fin (i+1)) j

theorem at_cell (a : Cell μ) : (col a).val < lengths μ (row a).val :=
  (at_position _ _ _).mpr ⟨a,rfl,rfl⟩

theorem removable (i : Down μ) :
    ∃ a : Cell μ, (row a).val = i.val.val ∧ (col a).val+1 = lengths μ i.val.val ∧
      ∀ b : Cell μ, a ≤ b → b = a := by
  have hi := i.property
  have he : lengths μ i.val.val - 1 < lengths μ i.val.val := by omega
  obtain ⟨a,ha,hc⟩ := (at_position _ _ _).mp he
  refine ⟨a,ha,by omega,?_⟩
  intro b hb
  have hr : i.val.val ≤ (row b).val := ha ▸ (show (row a).val ≤ (row b).val from hb.1)
  have hj : (col a).val ≤ (col b).val := hb.2
  have hk := at_cell b
  have hr' : (row b).val = i.val.val := by
    by_contra hn
    have := lengths_mono μ (show i.val.val+1 ≤ (row b).val by omega)
    omega
  rw [hr'] at hk
  exact Subtype.ext (Prod.ext (Fin.ext (hr'.trans ha.symm))
    (Fin.ext (show (col b).val = (col a).val by omega)))

variable {s : Shape (k+1)}

theorem last_exists (a : Cell s) (ha : ∀ b : Cell s, a ≤ b → b = a) :
    ∃ P : SYT s, P.val.symm (Fin.last k) = a := by
  obtain ⟨T⟩ := YoungIrrep.nonempty_syt s
  let w (b : Cell s) : ℕ := if b = a then k+1 else (T.val b).val
  have hw (b : Cell s) (h : b ≠ a) : w b < w a := by
    simp only [w,if_neg h,if_pos rfl]
    exact (T.val b).isLt
  have hm : StrictMono w := by
    intro b c h
    have hb : b ≠ a := by
      rintro rfl
      exact h.ne (ha c h.le).symm
    by_cases hc : c = a
    · subst c
      exact hw b hb
    · simp only [w,if_neg hb,if_neg hc]
      exact T.property h
  let e := T.val.trans (Tuple.sort (w ∘ T.val.symm)).symm
  have hs : Monotone (w ∘ e.symm) := Tuple.monotone_sort (w ∘ T.val.symm)
  have he : StrictMono e := by
    intro b c h
    by_contra! hn
    have hh := hs hn
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hh
    exact (hm h).not_ge hh
  refine ⟨⟨e,he⟩,?_⟩
  by_contra hn
  have hh := hs (Fin.le_last (e a))
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hh
  exact (hw _ hn).not_ge hh

theorem realize (i : Down s) :
    ∃ P : SYT s, (YoungIrrep.colVal P (Fin.last k):ℝ) = y i := by
  obtain ⟨a,hr,hc,ha⟩ := removable i
  obtain ⟨P,hP⟩ := last_exists a ha
  refine ⟨P,?_⟩
  rw [YoungIrrep.colVal,hP,content,y,hr,← hc]
  push_cast
  ring

theorem last_removable (P : SYT s) :
    ∃ i : Down s, (row (P.val.symm (Fin.last k))).val = i.val.val ∧
      (col (P.val.symm (Fin.last k))).val + 1 = lengths s i.val.val ∧
      (YoungIrrep.colVal P (Fin.last k):ℝ) = y i := by
  let a := P.val.symm (Fin.last k)
  have ha (b : Cell s) (h : a ≤ b) : b = a := by
    apply P.val.injective
    apply le_antisymm _ (P.property.monotone h)
    rw [show P.val a = _ from P.val.apply_symm_apply (Fin.last k)]
    exact Fin.le_last _
  have hc : (col a).val + 1 = lengths s (row a).val := by
    have := at_cell a
    by_contra hn
    obtain ⟨b,hb,hb'⟩ := (at_position s (row a).val ((col a).val+1)).mp (by omega)
    have he := ha b ⟨(Fin.ext hb.symm).le,show (col a).val ≤ (col b).val by omega⟩
    subst b
    omega
  have hr : lengths s ((row a).val+1) < lengths s (row a).val := by
    by_contra! hn
    obtain ⟨b,hb,hb'⟩ := (at_position s ((row a).val+1) (col a).val).mp (by omega)
    have he := ha b ⟨show (row a).val ≤ (row b).val by omega,(Fin.ext hb'.symm).le⟩
    subst b
    omega
  refine ⟨⟨row a,hr⟩,rfl,hc,?_⟩
  change (content a:ℝ) = (lengths s (row a).val:ℝ) - (row a).val - 1
  rw [content,← hc]
  push_cast
  ring

end FourierSchur.SmallCorner
namespace FourierSchur.SmallCorner
open Tableaux Finset YoungPrefix SmallFourier
open AlphabetRestriction (lengths lengths_mono)
variable {k : ℕ} {μ : Shape k}

abbrev Pos (k : ℕ) := Fin (k+1) × Fin (k+1)

def base (μ : Shape k) : Finset (Pos k) := μ.val.image (liftPos (Nat.le_succ k))

theorem mem_base (μ : Shape k) (p : Pos k) :
    p ∈ base μ ↔ p.2.val < lengths μ p.1.val := by
  rw [base,mem_image,at_position]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,rfl,rfl⟩
  · rintro ⟨a,ha,hc⟩
    exact ⟨a.val,a.property,Prod.ext (Fin.ext ha) (Fin.ext hc)⟩

theorem base_card (μ : Shape k) : (base μ).card = k := by
  rw [base,card_image_of_injective _ (liftPos_injective _),μ.property.1]

theorem base_lower (μ : Shape k) : IsLowerSet (base μ : Set (Pos k)) := by
  intro p q h hp
  exact (mem_base μ q).mpr (lt_of_le_of_lt h.2
    (((mem_base μ p).mp hp).trans_le (lengths_mono μ h.1)))

theorem length_le (μ : Shape k) (j : ℕ) : lengths μ j ≤ k := by
  unfold lengths
  exact (card_filter_le _ _).trans_eq
    (by rw [card_univ,Fintype.card_coe,μ.property.1])

def corner (i : AddRow μ) : Pos k :=
  (i.val,⟨lengths μ i.val.val,Nat.lt_succ_of_le (length_le μ i.val.val)⟩)

theorem corner_new (i : AddRow μ) : corner i ∉ base μ := by
  rw [mem_base]
  exact lt_irrefl _

theorem corner_lower (i : AddRow μ) : IsLowerSet (↑(insert (corner i) (base μ)) : Set (Pos k)) := by
  intro p q h hp
  apply mem_insert.mpr
  rcases mem_insert.mp hp with rfl|hp
  · have hr : q.1.val ≤ i.val.val := h.1
    have hc : q.2.val ≤ lengths μ i.val.val := h.2
    rcases hr.eq_or_lt with he|hl
    · rcases hc.eq_or_lt with h₁|h₁
      · exact Or.inl (Prod.ext (Fin.ext he) (Fin.ext h₁))
      · exact Or.inr ((mem_base μ q).mpr (by rwa [he]))
    · exact Or.inr ((mem_base μ q).mpr (hc.trans_lt (i.property _ hl)))
  · exact Or.inr (base_lower μ h hp)

def add (i : AddRow μ) : Up μ :=
  ⟨⟨insert (corner i) (base μ),
    by rw [card_insert_of_notMem (corner_new i),base_card],corner_lower i⟩,
    fun p hp => mem_insert_of_mem (mem_image_of_mem _ hp)⟩

theorem add_inj (μ : Shape k) : Function.Injective (add (μ:=μ)) := by
  intro i j h
  have h₁ : corner i ∈ (add j).val.val := h ▸ (show corner i ∈ (add i).val.val from
    mem_insert_self _ _)
  have he := (mem_insert.mp h₁).resolve_right (corner_new i)
  exact Subtype.ext (congrArg Prod.fst he)

theorem covers_position (s : Up μ) :
    ∃ p : Pos k, p ∉ base μ ∧ s.val.val = insert p (base μ) := by
  have hs : base μ ⊆ s.val.val := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact s.property q hq
  have hc : (s.val.val \ base μ).card = 1 := by
    rw [card_sdiff_of_subset hs,s.val.property.1,base_card,Nat.add_sub_cancel_left]
  obtain ⟨p,hp⟩ := card_eq_one.mp hc
  have hm : p ∈ s.val.val \ base μ := hp.symm ▸ mem_singleton_self _
  refine ⟨p,(mem_sdiff.mp hm).2,?_⟩
  have hh := sdiff_union_of_subset hs
  rw [hp,singleton_union] at hh
  exact hh.symm

theorem add_surj (μ : Shape k) : Function.Surjective (add (μ:=μ)) := by
  intro s
  obtain ⟨p,hp,he⟩ := covers_position s
  have h₀ : p ∈ s.val.val := by rw [he]; exact mem_insert_self _ _
  have ht (q : Pos k) (h : q ≤ p) (hn : q ≠ p) : q.2.val < lengths μ q.1.val := by
    have hq : q ∈ s.val.val := s.val.property.2 h h₀
    rw [he,mem_insert] at hq
    exact (mem_base μ q).mp (hq.resolve_left hn)
  have hc : p.2.val = lengths μ p.1.val := by
    rw [mem_base] at hp
    by_contra hn
    let j : Fin (k+1) := ⟨lengths μ p.1.val,Nat.lt_succ_of_le (length_le _ _)⟩
    have hh := ht (p.1,j) ⟨le_rfl, Nat.le_of_not_gt hp⟩
      (fun e => hn (congrArg (fun z : Pos k => z.2.val) e).symm)
    exact lt_irrefl _ hh
  have hr (j : ℕ) (hj : j < p.1.val) : lengths μ p.1.val < lengths μ j := by
    let i : Fin (k+1) := ⟨j,hj.trans p.1.isLt⟩
    rw [← hc]
    exact ht (i,p.2) ⟨hj.le,le_rfl⟩ (fun e => hj.ne (congrArg (fun z : Pos k => z.1.val) e))
  let i : AddRow μ := ⟨p.1,hr⟩
  have hcorner : corner i = p := Prod.ext rfl (Fin.ext hc.symm)
  refine ⟨i,Subtype.ext (Subtype.ext ?_)⟩
  change insert (corner i) (base μ) = s.val.val
  rw [hcorner,he]

def rows (μ : Shape k) : AddRow μ ≃ Up μ :=
  Equiv.ofBijective add ⟨add_inj μ,add_surj μ⟩

def x (s : Up μ) : ℝ := fresh ((rows μ).symm s)

theorem card (μ : Shape k) :
    Fintype.card (Up μ) = Fintype.card (Down μ) + 1 :=
  (Fintype.card_congr (rows μ).symm).trans (rows_card μ)

theorem x_injective (μ : Shape k) : Function.Injective (x (μ:=μ)) :=
  (fresh_injective μ).comp (rows μ).symm.injective

theorem separate (i : Up μ) (j : Down μ) : x i ≠ y j :=
  fresh_ne _ j

def xZ (s : Up μ) : ℤ :=
  let i := (rows μ).symm s
  (lengths μ i.val.val : ℤ) - i.val.val

def yZ (i : Down μ) : ℤ := (lengths μ i.val.val : ℤ) - i.val.val - 1

theorem x_int (i : Up μ) : (xZ i : ℝ) = x i := by
  simp [xZ,x,fresh]

theorem y_int (i : Down μ) : (yZ i : ℝ) = y i := by
  simp [yZ,y]

theorem x_bound (s : Up μ) : (xZ s).natAbs ≤ k := by
  let i := (rows μ).symm s
  change ((lengths μ i.val.val : ℤ) - i.val.val).natAbs ≤ k
  have hl := length_le μ i.val.val
  have hi := i.val.isLt
  omega

theorem y_bound (i : Down μ) : (yZ i).natAbs ≤ k := by
  unfold yZ
  have hl := length_le μ i.val.val
  have hi := i.val.isLt
  omega

theorem added_content (s : Up μ) (a : Cell s.val) (ha : a.val ∉ base μ) :
    (content a : ℝ) = x s := by
  let i := (rows μ).symm s
  have hs : add i = s := (rows μ).apply_symm_apply _
  have hh : a.val ∈ (add i).val.val := by rw [hs]; exact a.property
  have hp : a.val = corner i := (mem_insert.mp hh).resolve_right ha
  change (((a.val.2.val:ℤ) - a.val.1.val : ℤ):ℝ) = fresh i
  rw [hp]
  simp [corner,fresh]

end FourierSchur.SmallCorner

end
end

-- Small Dimension Card
section

/-! # A.7. Number of removable corners of an arbitrary Young diagram -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallDimension
open Finset Tableaux AlphabetRestriction
variable {k : ℕ}

theorem triangular (S : Finset ℕ) (h : ∀ j ∈ S, 0 < j) :
    S.card * (S.card + 1) ≤ 2 * ∑ j ∈ S, j := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have hs : ∀ j ∈ s, 0 < j := fun j hj => h j (mem_insert_of_mem hj)
    have hx := h a (mem_insert_self _ _)
    have ht : s ⊆ Ico 1 a := fun j hj => mem_Ico.mpr ⟨hs j hj,ha j hj⟩
    have hc := Finset.card_le_card ht
    rw [Nat.card_Ico] at hc
    have h₁ : s.card + 1 ≤ a := by omega
    rw [card_insert_of_notMem hn,sum_insert hn]
    nlinarith [ih hs]

theorem total_rows (μ : Shape k) : ∑ i : Fin k, lengths μ i.val = k := by
  have hh : height μ ≤ k := Finset.sup_le fun p _ => p.1.isLt
  change ∑ i, HighestWeight.shapeWeight μ k i = k
  rw [← HighestWeight.highest_weight μ hh,HighestWeight.weight_sum]

def corners (μ : Shape k) :=
  univ.filter fun i : Fin k => lengths μ (i.val+1) < lengths μ i.val

theorem row_inj (μ : Shape k) :
    Set.InjOn (fun i : Fin k => lengths μ i.val) (corners μ) := by
  intro i hi j hj h
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (ne_of_gt ((lengths_mono μ (show i.val+1 ≤ j.val from hij)).trans_lt hi') h).elim
  · exact hij
  · exact (ne_of_lt ((lengths_mono μ (show j.val+1 ≤ i.val from hij)).trans_lt hj') h).elim

theorem corners_bound (μ : Shape k) :
    (corners μ).card * ((corners μ).card + 1) ≤ 2*k := by
  let w (i : Fin k) := lengths μ i.val
  have h := triangular ((corners μ).image w) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hi).2)
  have hi : Set.InjOn w (corners μ) := row_inj μ
  rw [card_image_of_injOn hi,sum_image hi] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  exact (Finset.sum_le_sum_of_subset (subset_univ (corners μ))).trans_eq (total_rows μ)

theorem corners_sqrt (μ : Shape k) : (corners μ).card ≤ Nat.sqrt (2*k) := by
  exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (corners_bound μ))

end FourierSchur.SmallDimension

end
end

-- Hecke Position
section

/-! D.4. Positioning the final tensor factor gives a two-term span
description of the represented algebra. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckePosition
open Tableaux HeckeTensor Matrix Orthogonality.TypeA HeckePrefix
variable {k d : ℕ} {t : ℝ}

/-- Membership of an operator in the algebra acting on the prefix alone. -/
def OnPrefix (t : ℝ) (A : Mat (k+1) d) : Prop :=
  ∃ P : Blocks k, Extend A (HeckeCharacter.lift k d t P)

/-- The prefix algebra together with its products around the last generator. -/
def pieces (t : ℝ) (k d : ℕ) : Set (Mat (k+1) d) :=
  {X | OnPrefix t X ∨ ∃ A B : Mat (k+1) d, OnPrefix t A ∧ OnPrefix t B ∧
      X = A * family t (k+1) d (k-1) * B}

theorem extend_lift (ht : 0 < t) (d : ℕ) (P : Blocks k) :
    ∃ A : Blocks (k+1), Extend (HeckeCharacter.lift (k+1) d t A)
      (HeckeCharacter.lift k d t P) := by
  have hp : P ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) :=
    HeckeUnits.generated ht k ▸ Algebra.mem_top
  induction hp using Algebra.adjoin_induction with
  | mem B h =>
    obtain ⟨i,rfl⟩ := h
    rw [HeckeCharacter.lift_generator _ _ ht]
    by_cases hi : i+1 < k
    · refine ⟨HeckeForm.family t (k+1) i, ?_⟩
      rw [HeckeCharacter.lift_generator _ _ ht]
      exact extend_family _ _ _ _ hi
    · refine ⟨1, ?_⟩
      rw [map_one, (HeckeTensor.relations ht k d).outside _ (by omega)]
      exact extend_one k d
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ r, ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    intro x y i j
    rw [Matrix.smul_apply, Matrix.smul_apply, (extend_one k d) x y i j]
    split <;> simp
  | add a b _ _ ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨A+B, ?_⟩
    rw [map_add, map_add]
    intro x y i j
    rw [Matrix.add_apply, Matrix.add_apply, hA x y i j, hB x y i j]
    split <;> simp
  | mul a b _ _ ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨A*B, ?_⟩
    rw [map_mul, map_mul]
    exact hA.mul hB

theorem onPrefix_mem (ht : 0 < t) {X : Mat (k+1) d} (hX : OnPrefix t X) :
    X ∈ Set.range (HeckeCharacter.lift (k+1) d t) := by
  obtain ⟨P,hP⟩ := hX
  obtain ⟨A,hA⟩ := extend_lift ht d P
  refine ⟨A, ?_⟩
  ext x y
  rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hA, hP]

theorem piece_mem (ht : 0 < t) {X : Mat (k+1) d} (hX : X ∈ pieces t k d) :
    X ∈ Set.range (HeckeCharacter.lift (k+1) d t) := by
  rcases hX with hX | ⟨A,B,hA,hB,rfl⟩
  · exact onPrefix_mem ht hX
  obtain ⟨a,rfl⟩ := onPrefix_mem ht hA
  obtain ⟨b,rfl⟩ := onPrefix_mem ht hB
  refine ⟨a * HeckeForm.family t (k+1) (k-1) * b, ?_⟩
  rw [map_mul, map_mul, HeckeCharacter.lift_generator _ _ ht]

theorem word_mem (ht : 0 < t) (d : ℕ) {w : List ℕ}
    (hw : HeckeReduction.Reduced (k+1) 0 w) :
    eval (reverseGen t k d) w ∈ pieces t k d := by
  obtain ⟨i,v,_,hi,hv,_,_,he⟩ :=
    HeckeReduction.split_reduced (reverse_relations ht k d) (Nat.succ_pos k) hw
  rw [he]
  cases i with
  | zero =>
    rw [move_same, one_mul]
    exact Or.inl (extend_tail ht d hv.1)
  | succ n =>
    obtain ⟨U,hU⟩ := extend_tail ht d (HeckeReduction.path_allowed 1 hi)
    rw [HeckeReduction.eval_path] at hU
    rw [move_first, show reverseGen t k d 0 = family t (k+1) d (k-1) by
      rw [reverseGen, if_pos (by omega), Nat.sub_zero]]
    exact Or.inr ⟨_, _, ⟨U,hU⟩, extend_tail ht d hv.1, rfl⟩

/-- The represented (k+1)-site algebra is spanned by the prefix algebra and
products with exactly one insertion of the final generator. -/
theorem two_term_span (ht : 0 < t) (k d : ℕ) :
    (HeckeCharacter.lift (k+1) d t).toLinearMap.range =
      Submodule.span ℂ (pieces t k d) := by
  apply le_antisymm
  · rintro _ ⟨A,rfl⟩
    have h : HeckeCharacter.lift (k+1) d t A ∈
        (Algebra.adjoin ℂ (Set.range (reverseGen t k d))).toSubmodule := lift_adjoin ht d A
    rw [HeckeReduction.adjoin_eq_span (reverse_relations ht k d)] at h
    refine (Submodule.span_le.mpr ?_) h
    rintro _ ⟨g,rfl⟩
    exact Submodule.subset_span (word_mem ht d (HeckeReduction.word_spec g).1)
  · exact Submodule.span_le.mpr fun _ hX => piece_mem ht hX

end FourierSchur.HeckePosition

end
end

-- Hecke Factor
section

/-! # Lemma D.3. Alphabet factorization

We specialize to the actual tensor representation and the principal
weight. This includes both orders and the equality for repeated cuts.
The output on the residual tableau register is given by the adjoint
of the smaller alphabet encoder, conditioned on the masks. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeFactor
open AlphabetMask AlphabetJoin HeckeEncoding HeckeSplit Matrix
open HeckeCharacter (realization)

variable {a b c d f k : ℕ} {t : ℝ}

def encode (k d : ℕ) (t : ℝ) : Matrix (Pair k d) (Labels k d) ℂ :=
  W (realization k d) t (principal t d)

theorem encode_iso (k d : ℕ) (ht : 0 < t) :
    (encode k d t)ᴴ * encode k d t = 1 :=
  principal_iso _ ht

def residual (k a b : ℕ) (t : ℝ) : Matrix (Paired k a b) (Residual k a b) ℂ :=
  blockDiagonal' (fun z : Tag k a => encode z.1.val b t)

theorem residual_iso (k a b : ℕ) (ht : 0 < t) :
    (residual k a b t)ᴴ * residual k a b t = 1 := by
  unfold residual
  rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  simp_rw [encode_iso _ _ ht]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ e,Matrix.one_apply,if_neg]
    exact fun h => e (congrArg Sigma.fst h)

def split (C : Cut a b d) (k : ℕ) (t : ℝ) : Matrix (Paired k a b) (Labels k d) ℂ :=
  (encode k d t).submatrix (mergePair C) id

/-- Existence and uniqueness in (5.6), for arbitrary ordered interval cuts. -/
theorem lemma_D_3 (C : Cut a b d) (k : ℕ) (ht : 0 < t) :
    ∃! U : Matrix (Residual k a b) (Labels k d) ℂ,
      residual k a b t * U = split C k t ∧ Uᴴ * U = 1 := by
  obtain ⟨r,hr⟩ := translate C
  refine factor C (realization k d) ht (principal t d) (principal_pos ht d)
    (principal t b) (principal_pos ht b) (((t⁻¹:ℝ):ℂ)^r) ?_ (fun n => realization n b)
  intro i
  simp only [principal,hr,pow_add,Complex.ofReal_mul,Complex.ofReal_pow]

theorem retain_smaller (k a b : ℕ) (ht : 1 ≤ t) :
    ∃! U : Matrix (Residual k a b) (Labels k (a+b)) ℂ,
      residual k a b t * U = split (low a b) k t ∧ Uᴴ * U = 1 :=
  lemma_D_3 (low a b) k (zero_lt_one.trans_le ht)

theorem retain_larger (k a b : ℕ) (ht : 1 ≤ t) :
    ∃! U : Matrix (Residual k a b) (Labels k (b+a)) ℂ,
      residual k a b t * U = split (high a b) k t ∧ Uᴴ * U = 1 :=
  lemma_D_3 (high a b) k (zero_lt_one.trans_le ht)

def U (C : Cut a b d) (k : ℕ) (t : ℝ) : Matrix (Residual k a b) (Labels k d) ℂ :=
  (residual k a b t)ᴴ * split C k t

theorem U_spec (C : Cut a b d) (k : ℕ) (ht : 0 < t) :
    residual k a b t * U C k t = split C k t ∧ (U C k t)ᴴ * U C k t = 1 := by
  obtain ⟨V,hV,_⟩ := lemma_D_3 C k ht
  have he : U C k t = V := by
    rw [U,← hV.1, ← Matrix.mul_assoc,residual_iso _ _ _ ht, Matrix.one_mul]
  rw [he]
  exact hV

/-- The rows of U with a specified pair of retained words and masks. -/
def slice (C : Cut a b d) (z : Tag k a) (t : ℝ) :
    Matrix (Labels z.1.val b) (Labels k d) ℂ :=
  (U C k t).submatrix (fun p => ⟨z,p⟩) id

theorem slice_eq (C : Cut a b d) (z : Tag k a) (ht : 0 < t)
    (x : Pair z.1.val b) (j : Labels k d) :
    (encode z.1.val b t * slice C z t) x j =
      encode k d t (mergePair C ⟨z,x⟩) j := by
  have he := congrArg (fun M : Matrix (Paired k a b) (Labels k d) ℂ => M ⟨z,x⟩ j)
    (U_spec C k ht).1
  dsimp only [residual,split,Matrix.submatrix_apply,id_eq] at he
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ,Finset.sum_sigma,Finset.sum_eq_single z] at he
  · simp only [Matrix.blockDiagonal'_apply_eq] at he
    exact he
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro p _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hr),zero_mul]
  · simp

/-- Successive splits for each pair of retained masks agree with their
combined split, including the induced identification of residual labels. -/
theorem successive (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (z : Tag k a) (y : Tag z.1.val c) (ht : 0 < t) :
    slice E y t * slice C z t = slice (combine C E h) (combineTag z y) t := by
  let V : Matrix (Labels y.1.val f) (Labels k d) ℂ :=
    slice (combine C E h) (combineTag z y) t
  have he : encode y.1.val f t * (slice E y t * slice C z t) =
      encode y.1.val f t * V := by
    rw [← Matrix.mul_assoc]
    ext x j
    rw [Matrix.mul_apply]
    simp_rw [slice_eq E y ht]
    have hj := slice_eq (combine C E h) (combineTag z y) ht x j
    rw [merge_fuse C E h z y x] at hj
    exact (slice_eq C z ht (mergePair E ⟨y,x⟩) j).trans hj.symm
  have e := congrArg ((encode y.1.val f t)ᴴ * ·) he
  simpa only [← Matrix.mul_assoc,encode_iso _ _ ht, Matrix.one_mul] using e

theorem low_aligned (a c f : ℕ) : Aligned (low a (c+f)) (low c f) := by
  left
  constructor
  · intro i j
    change i.val < a+j.val
    omega
  · intro i j
    change i.val < c+j.val
    omega

theorem high_aligned (a c f : ℕ) : Aligned (high a (f+c)) (high c f) := by
  right
  constructor
  · intro i j
    change j.val < (f+c)+i.val
    omega
  · intro i j
    change j.val < f+i.val
    omega

end FourierSchur.HeckeFactor

end
end
