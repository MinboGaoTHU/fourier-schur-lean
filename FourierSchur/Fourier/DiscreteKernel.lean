import FourierSchur.Foundations.Interpolation

-- C Four Kernel
section

/-! The two traversals and the actual dyadic cells of C.4. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourKernel
open Interpolation Finset Matrix

variable {m n L : ℕ}

def rank (b : Bool) (i : Fin m) := if b then i.val else m-1-i.val

def dir (i j : Fin m) : Bool := decide (j < i)

theorem rank_lt {i j : Fin m} {b : Bool} :
    rank b j < rank b i ↔ j ≠ i ∧ b = dir i j := by
  cases b <;> simp [rank,dir] <;> omega

theorem rank_eq {i j : Fin m} {b : Bool} : rank b j = rank b i ↔ j = i := by
  cases b <;> simp [rank] <;> omega

def size (L : ℕ) : ℝ := 2^L

structure Sites (m L : ℕ) where
  x : Nodes m
  tick : Bool → Fin m → ℕ
  monotone : ∀ b i j, tick b j < tick b i ↔ rank b j < rank b i
  gap : ∀ b i j, (tick b i : ℝ) - tick b j = signed 1 b * (x i - x j)
  cap : ∀ b i, tick b i ≤ 2^L
  geom : Geometry x (size L)
  large : 32 ≤ size L
  count : 2*(m : ℝ) ≤ size L

def clockTick (n : ℕ) (v : Fin m → ℤ) (b : Bool) (i : Fin m) :=
  if b then ((n : ℤ)+v i).toNat else ((n : ℤ)-v i).toNat

theorem tick_laws {v : Fin m → ℤ} (hv : StrictMono v)
    (hb : ∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) (hn : 1 ≤ n) (hm : m ≤ n)
    (hN : 32*n ≤ 2^L) :
    (∀ b i j, clockTick n v b j < clockTick n v b i ↔ rank b j < rank b i) ∧
    (∀ b i j, (clockTick n v b i : ℝ) - clockTick n v b j =
      signed 1 b * ((v i:ℝ) - v j)) ∧
    (∀ b i, clockTick n v b i ≤ 2^L) ∧ Geometry (fun i => (v i:ℝ)) (size L) ∧
    32 ≤ size L ∧ 2*(m : ℝ) ≤ size L := by
  have hnr : 32*(n:ℝ) ≤ size L := by unfold size; exact_mod_cast hN
  refine ⟨?_, ?_, ?_, geometry_of_integer hv hb hn hnr, ?_, ?_⟩
  · intro b i j
    have := hb i
    have := hb j
    have h₁ := hv.lt_iff_lt (a := j) (b := i)
    have h₂ := hv.lt_iff_lt (a := i) (b := j)
    cases b <;> simp [rank,clockTick] <;> omega
  · intro b i j
    have hcast (x : ℤ) (hx : 0 ≤ x) : (x.toNat : ℝ) = (x : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hx
    cases b
    · simp only [clockTick,signed,Bool.false_eq_true,if_false,neg_one_mul]
      rw [hcast _ (by have := hb i; omega : 0 ≤ (n:ℤ) - v i),
        hcast _ (by have := hb j; omega : 0 ≤ (n:ℤ) - v j)]
      push_cast
      ring
    · simp only [clockTick,signed,if_true,one_mul]
      rw [hcast _ (by have := hb i; omega : 0 ≤ (n:ℤ) + v i),
        hcast _ (by have := hb j; omega : 0 ≤ (n:ℤ) + v j)]
      push_cast
      ring
  · intro b i
    have := hb i
    cases b <;> simp only [clockTick,Bool.false_eq_true,if_false,if_true] <;> omega
  · have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have : (m:ℝ) ≤ n := by exact_mod_cast hm
    linarith

def from_int {v : Fin m → ℤ} (hv : StrictMono v)
    (hb : ∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) (hn : 1 ≤ n) (hm : m ≤ n)
    (hN : 32*n ≤ 2^L) : Sites m L :=
  let P := tick_laws hv hb hn hm hN
  ⟨fun i => (v i:ℝ), clockTick n v, P.1, P.2.1, P.2.2.1, P.2.2.2.1, P.2.2.2.2.1, P.2.2.2.2.2⟩

def left (L t z : ℕ) : ℕ := z / 2^(level L t z) * 2^(level L t z)

theorem cell {z t : ℕ} (_hz : z < t) (L : ℕ) :
    let w := 2^(level L t z)
    left L t z ≤ z ∧ z < left L t z + w ∧
    (w = 1 ∨ left L t z + 2*w ≤ t) := by
  let w := 2^(level L t z)
  have hw : 0 < w := by unfold w; positivity
  have h : left L t z + z%w = z := by
    rw [left,mul_comm]
    exact Nat.div_add_mod z w
  have := Nat.mod_lt z hw
  refine ⟨by omega,by change z < left L t z + w; omega,?_⟩
  rcases level_eligible L t z with h'|h'
  · left; rw [h',pow_zero]
  right
  rw [left,← add_mul]
  exact (Nat.le_div_iff_mul_le hw).mp h'

variable (A : Sites m L)

def lower (b : Bool) (i j : Fin m) : ℝ := left L (A.tick b i) (A.tick b j)

def gap (b : Bool) (i j : Fin m) (s : ℝ) :=
  (A.tick b i : ℝ) + signed 1 b * s - lower A b i j

def fraction (b : Bool) (i j : Fin m) (s : ℝ) :=
  ((A.tick b j : ℝ) - lower A b i j) / gap A b i j s

theorem separation {b : Bool} {i j : Fin m} {s : ℝ} (hij : rank b j < rank b i)
    (hs : |s| ≤ 1/2) :
    1/2 ≤ gap A b i j s ∧ 0 ≤ fraction A b i j s ∧ fraction A b i j s ≤ 1/2 := by
  have ht := (A.monotone b i j).mpr hij
  obtain ⟨ha,hb,hc⟩ := cell ht L
  let w := 2^level L (A.tick b i) (A.tick b j)
  have h₁ : lower A b i j ≤ (A.tick b j : ℝ) := by unfold lower; exact_mod_cast ha
  have h₂ : (A.tick b j : ℝ)+1 ≤ lower A b i j + w := by
    unfold lower
    exact_mod_cast (show A.tick b j + 1 ≤ _ from hb)
  have h₃ : (A.tick b j : ℝ)+1 ≤ (A.tick b i : ℝ) := by exact_mod_cast ht
  have h₄ : -(1:ℝ)/2 ≤ signed 1 b*s := by
    cases b <;> simp [signed] <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]
  have hd : 1/2 ≤ gap A b i j s := by unfold gap; linarith
  refine ⟨hd,interval_ratio (w := w) hd (by linarith) (by linarith) ?_⟩
  rcases hc with he | he
  · left; exact_mod_cast he
  right
  have h₅ : lower A b i j + 2*(w:ℝ) ≤ A.tick b i := by unfold lower; exact_mod_cast he
  unfold gap
  linarith

theorem gap_formula {b : Bool} {i j : Fin m} {s : ℝ} (hij : rank b j < rank b i)
    (hs : |s| ≤ 1/2) : gap A b i j s * (1-fraction A b i j s) =
      signed 1 b * (A.x i + s - A.x j) := by
  have hd : gap A b i j s ≠ 0 := by linarith [(separation A hij hs).1]
  unfold fraction
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hd]
  unfold gap
  linear_combination A.gap b i j

def reciprocal (i : Fin m) (s : ℝ) (j : Fin m) :=
  let b := dir i j
  signed 1 b * ((∑ k ∈ range (100*L+1), fraction A b i j s ^ k) / gap A b i j s)

def logarithm (i : Fin m) (s : ℝ) (j : Fin m) :=
  let b := dir i j
  Real.log (gap A b i j s) - ∑ k ∈ range (100*L), fraction A b i j s ^ (k+1) / (k+1)

theorem reciprocal_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) {j : Fin m} (h : j ≠ i) :
    |reciprocal A i s j - 1/(A.x i+s-A.x j)| ≤ 2/(size L)^100 := by
  have he := rank_lt.mpr (show j ≠ i ∧ dir i j = dir i j from ⟨h,rfl⟩)
  obtain ⟨hd,ha,hb⟩ := separation A he hs
  have ht := reciprocal_tail ha hb hd (100*L)
  rw [gap_formula A he hs,degree_choice,mul_one_div,abs_sub_comm] at ht
  unfold reciprocal size
  dsimp only
  generalize dir i j = b at *
  cases b
  · simp only [signed,Bool.false_eq_true,if_false,neg_one_mul,div_neg] at ht ⊢
    rw [← abs_neg,neg_sub,sub_neg_eq_add,add_comm]
    rw [sub_neg_eq_add] at ht
    exact ht
  · simpa [signed] using ht

theorem logarithm_error (i : Fin m) {s : ℝ} (hs : |s| ≤ 1/2) {j : Fin m} (h : j ≠ i) :
    |logarithm A i s j - Real.log (A.x i+s-A.x j)| ≤ 1/(size L)^100 := by
  have he := rank_lt.mpr (show j ≠ i ∧ dir i j = dir i j from ⟨h,rfl⟩)
  obtain ⟨hd,ha,hb⟩ := separation A he hs
  have ht := logarithm_tail ha hb (by linarith : 0 < gap A (dir i j) i j s) (100*L)
  rw [gap_formula A he hs,degree_choice,abs_sub_comm] at ht
  unfold logarithm size
  dsimp only
  generalize dir i j = b at *
  cases b <;> simpa only [signed,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,Real.log_neg_eq_log] using ht

end FourierSchur.CFourKernel

end
end

-- C Four Route
section

/-! C.4. Incoming moment errors follow a unique sequence of slots, in
either traversal, and interval boundaries truncate the same sequence. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourRoute
open Interpolation CFourKernel Finset Matrix

variable {m : ℕ} {S : Type*}

structure Plan (m : ℕ) (S : Type*) where
  go : Bool → Fin m → Fin m → S → S
  refl : ∀ b j s, go b j j s = s
  trans : ∀ b i j k s, rank b k ≤ rank b j → rank b j ≤ rank b i →
    go b i j (go b j k s) = go b i k s

def Interval (J : Finset (Fin m)) : Prop :=
  ∀ i ∈ J, ∀ k ∈ J, ∀ j, i ≤ j → j ≤ k → j ∈ J

variable {J : Finset (Fin m)}

theorem advance (h : Interval J) (b : Bool) (j i : J) (he : rank b j.val < rank b i.val) :
    ∃ k : J, rank b k.val = rank b j.val + 1 := by
  cases b
  · simp only [rank,Bool.false_eq_true,if_false] at he
    let k : Fin m := ⟨j.val.val-1,by omega⟩
    have hk := h i.val i.property j.val j.property k
      (by change i.val.val ≤ j.val.val-1; omega)
      (by change j.val.val-1 ≤ j.val.val; omega)
    exact ⟨⟨k,hk⟩,by simp only [rank,k,Bool.false_eq_true,if_false]; omega⟩
  · simp only [rank,if_true] at he
    let k : Fin m := ⟨j.val.val+1,by omega⟩
    have hk := h j.val j.property i.val i.property k
      (by change j.val.val ≤ j.val.val+1; omega)
      (by change j.val.val+1 ≤ i.val.val; omega)
    exact ⟨⟨k,hk⟩,rfl⟩

abbrev State (J : Finset (Fin m)) (S : Type*) := J × Bool × S

variable (A : Plan m S)

def Path (i j : State J S) : Prop :=
  i.2.1 = j.2.1 ∧ rank j.2.1 j.1.val ≤ rank j.2.1 i.1.val ∧
    i.2.2 = A.go j.2.1 i.1.val j.1.val j.2.2

def Step (i j : State J S) : Prop :=
  Path A i j ∧ rank j.2.1 i.1.val = rank j.2.1 j.1.val + 1

def R (J : Finset (Fin m)) : Matrix (State J S) (State J S) ℝ :=
  of fun i j => if Step A i j then 1 else 0

def P (J : Finset (Fin m)) : Matrix (State J S) (State J S) ℝ :=
  of fun i j => if Path A i j then 1 else 0

def Z [DecidableEq S] (J : Finset (Fin m)) : Matrix (State J S) (State J S) ℝ := 1 - R A J

theorem equal (i j : State J S) (h : Path A i j)
    (he : rank j.2.1 i.1.val = rank j.2.1 j.1.val) : i = j := by
  rcases i with ⟨i,b,x⟩
  rcases j with ⟨j,c,y⟩
  have hij : i = j := Subtype.ext (rank_eq.mp he)
  obtain ⟨rfl,_,e⟩ := h
  subst i
  simp only [A.refl] at e
  subst x
  rfl

theorem trans {i k j : State J S} (hi : Path A i k) (hj : Step A k j) :
    Path A i j ∧ i ≠ j := by
  obtain ⟨h₁,h₂,h₃⟩ := hi
  obtain ⟨⟨h₄,h₅,h₆⟩,h₇⟩ := hj
  rw [h₄] at h₂ h₃
  refine ⟨⟨h₁.trans h₄,by omega,?_⟩,?_⟩
  · rw [h₃,h₆,A.trans _ _ _ _ _ h₅ h₂]
  · rintro rfl
    omega

theorem unique {k l j : State J S} (hk : Step A k j) (hl : Step A l j) : k = l := by
  have h : k.1 = l.1 := Subtype.ext (rank_eq.mp (hk.2.trans hl.2.symm))
  apply Prod.ext h
  apply Prod.ext (hk.1.1.trans hl.1.1.symm)
  simpa only [h] using hk.1.2.2.trans (by rw [h]; exact hl.1.2.2.symm)

theorem split (h : Interval J) (i j : State J S) (hi : Path A i j) (hn : i ≠ j) :
    ∃ k, Path A i k ∧ Step A k j := by
  have hh := hi.2.1.lt_of_ne (fun e => hn (equal A i j hi e.symm))
  obtain ⟨k,hk⟩ := advance h _ _ _ hh
  refine ⟨⟨k,j.2.1,A.go j.2.1 k.val j.1.val j.2.2⟩,⟨hi.1,?_,?_⟩,
    ⟨rfl,?_,rfl⟩,hk⟩
  · exact hk.le.trans hh
  · exact hi.2.2.trans (A.trans j.2.1 i.1.val k.val j.1.val j.2.2 (by omega) (by omega)).symm
  · exact le_of_lt hk.ge

variable [Fintype S] [DecidableEq S]

theorem inverse (h : Interval J) : P A J * Z A J = 1 := by
  rw [Z,Matrix.mul_sub,Matrix.mul_one]
  ext i j
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.one_apply]
  by_cases he : Path A i j ∧ i ≠ j
  · obtain ⟨k,hi,hk⟩ := split A h i j he.1 he.2
    rw [sum_eq_single k]
    · simp [P,R,hi,hk,he.1,he.2]
    · intro l _ hl
      have h' : ¬Step A l j := fun e => hl (unique A e hk)
      simp [R,h']
    · simp
  have hz : ∀ k : State J S, P A J i k * R A J k j = 0 := by
    intro k
    by_cases hj : Step A k j
    · have h' : ¬Path A i k := fun e => he (trans A e hj)
      simp [P,h']
    · simp [R,hj]
  simp_rw [hz,sum_const_zero,sub_zero]
  by_cases hij : i = j
  · subst i
    simp [P,Path,A.refl]
  · have h' : ¬Path A i j := fun e => he ⟨e,hij⟩
    simp [P,h',hij]

theorem right_inverse (h : Interval J) : Z A J * P A J = 1 :=
  by
    have e := inverse A h
    rw [← inv_eq_left_inv e,Matrix.mul_nonsing_inv _ (isUnit_det_of_left_inverse e)]

omit [Fintype S] [DecidableEq S] in
theorem restrict (J : Finset (Fin m)) (i j : State J S) :
    P A J i j = P A univ (⟨i.1.val,mem_univ _⟩,i.2) (⟨j.1.val,mem_univ _⟩,j.2) := rfl

omit [Fintype S] [DecidableEq S] in
theorem propagation (J : Finset (Fin m)) (i j : State J S) : |P A J i j| ≤ 1 := by
  simp only [P,of_apply]
  split <;> norm_num

end FourierSchur.CFourRoute

end
end
