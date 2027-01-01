import FourierSchur.Foundations.Interpolation
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Matrix.Normed
import FourierSchur.Foundations.CircuitModel
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Data.Fintype.Sum
import FourierSchur.Foundations.ErrorBounds

-- C Four Blocks
section

/-! Entry bounds for the block system and its exact inverse on arbitrary right sides.
Each matrix multiplication accounts for the full intermediate dimension. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourBlocks
open Interpolation Matrix Finset

variable {X Y Z T : Type*} {Q : ℝ} {n k : ℕ}

def Bound (Q : ℝ) (n : ℕ) (A : Matrix X Y ℝ) := ∀ i j, |A i j| ≤ Q^n

theorem Bound.raise {A : Matrix X Y ℝ} (h : Bound Q n A) (hq : 2 ≤ Q) (hk : n ≤ k) :
    Bound Q k A :=
  fun i j => (h i j).trans (pow_le_pow_right₀ (by linarith) hk)

theorem Bound.zero (hq : 2 ≤ Q) : Bound Q n (0 : Matrix X Y ℝ) := by
  have : 0 ≤ Q := by linarith
  intro i j
  rw [Matrix.zero_apply,abs_zero]
  positivity

theorem Bound.one [DecidableEq X] (hq : 2 ≤ Q) : Bound Q n (1 : Matrix X X ℝ) := by
  intro i j
  have h : 1 ≤ Q^n := one_le_pow₀ (by linarith)
  rw [one_apply]
  split <;> simp <;> linarith

theorem Bound.neg {A : Matrix X Y ℝ} (h : Bound Q n A) : Bound Q n (-A) := by
  intro i j
  simpa only [Matrix.neg_apply,abs_neg] using h i j

theorem Bound.sub {A B : Matrix X Y ℝ} (ha : Bound Q n A) (hb : Bound Q n B) (hq : 2 ≤ Q) :
    Bound Q (n+1) (A-B) := by
  intro i j
  rw [Matrix.sub_apply,pow_succ]
  have : 0 ≤ Q := by linarith
  apply (abs_sub _ _).trans
  nlinarith [ha i j,hb i j,mul_le_mul_of_nonneg_left hq (pow_nonneg this n)]

theorem Bound.mul [Fintype Y] {A : Matrix X Y ℝ} {B : Matrix Y Z ℝ}
    (ha : Bound Q n A) (hb : Bound Q k B) (hq : 2 ≤ Q) (hy : (Fintype.card Y : ℝ) ≤ Q) :
    Bound Q (n+k+1) (A*B) := by
  have : 0 ≤ Q := by linarith
  intro i j
  rw [mul_apply,pow_succ',pow_add]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Y, Q^n*Q^k := by
      apply sum_le_sum
      intro y _
      rw [abs_mul]
      exact mul_le_mul (ha i y) (hb y j) (abs_nonneg _) (by positivity)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hy (show 0 ≤ Q^n*Q^k by positivity)

theorem Bound.block {A : Matrix X Z ℝ} {B : Matrix X T ℝ} {C : Matrix Y Z ℝ} {D : Matrix Y T ℝ}
    (ha : Bound Q n A) (hb : Bound Q n B) (hc : Bound Q n C) (hd : Bound Q n D) :
    Bound Q n (fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hb i j
  · exact hc i j
  · exact hd i j

theorem Bound.rows {A : Matrix X Z ℝ} {B : Matrix Y Z ℝ}
    (ha : Bound Q n A) (hb : Bound Q n B) : Bound Q n (fromRows A B) := by
  rintro (i|i) j
  · exact ha i j
  · exact hb i j

theorem Bound.cols {A : Matrix X Y ℝ} {B : Matrix X Z ℝ}
    (ha : Bound Q n A) (hb : Bound Q n B) : Bound Q n (fromCols A B) := by
  rintro i (j|j)
  · exact ha i j
  · exact hb i j

theorem Bound.euclidean [Fintype X] [Fintype Y] {A : Matrix X Y ℝ}
    (ha : Bound Q n A) (hq : 2 ≤ Q) (hx : (Fintype.card X : ℝ) ≤ Q)
    (hy : (Fintype.card Y : ℝ) ≤ Q) : EuclideanLE A (Q^(n+1)) := by
  have h : 0 ≤ Q := by linarith
  rw [pow_succ']
  exact euclidean_of_entries h hx hy (by positivity) ha

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (K : Matrix X Y ℝ) (B : Matrix Y X ℝ) (D W : Matrix Y Y ℝ) (G : Matrix X X ℝ)

def H : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := fromBlocks 0 K (-B) D

def Hinv : Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  fromBlocks G (-(G*K*W)) (W*B*G) (W-W*B*G*K*W)

theorem inverse_formula (hw : D*W = 1) (hg : K*(W*B)*G = 1) :
    H K B D * Hinv K B W G = 1 := by
  have h₁ : K * (W*B*G) = 1 := by rw [← Matrix.mul_assoc]; exact hg
  have h₂ : K * (W*B*G*K*W) = K*W := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,h₁,Matrix.one_mul]
  have h₃ : D * (W*B*G) = B*G := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hw,Matrix.one_mul]
  have h₄ : D * (W*B*G*K*W) = B*(G*K*W) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,h₃]
    simp only [Matrix.mul_assoc]
  rw [H,Hinv,fromBlocks_multiply,Matrix.zero_mul,Matrix.zero_mul,zero_add,zero_add,h₁,
    Matrix.mul_sub,h₂,sub_self,Matrix.neg_mul,h₃,neg_add_cancel,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
    Matrix.mul_sub,hw,h₄,add_sub_cancel,fromBlocks_one]

theorem full_bound (hq : 2 ≤ Q) (hx : (Fintype.card X : ℝ) ≤ Q) (hy : (Fintype.card Y : ℝ) ≤ Q)
    (hxy : (Fintype.card (X ⊕ Y) : ℝ) ≤ Q)
    (hk : Bound Q 1 K) (hb : Bound Q 1 B) (hd : Bound Q 2 D)
    (hw : Bound Q 3 W) (hg : Bound Q 1 G) (hD : D*W = 1) (hG : K*(W*B)*G = 1) :
    IsUnit (H K B D).det ∧ EuclideanLE (H K B D) (Q^15) ∧
      EuclideanLE (H K B D)⁻¹ (Q^15) := by
  have h := inverse_formula K B D W G hD hG
  refine ⟨isUnit_det_of_right_inverse h,?_,?_⟩
  · have hs : Bound Q 14 (H K B D) := Bound.block (Bound.zero hq)
      (hk.raise hq (by decide)) (hb.neg.raise hq (by decide)) (hd.raise hq (by decide))
    exact hs.euclidean hq hxy hxy
  rw [inv_eq_right_inv h]
  have hxg := (hw.mul hb hq hy).mul hg hq hx
  have h₁ := (hg.mul hk hq hx).mul hw hq hy
  have h₂ := (hxg.mul hk hq hx).mul hw hq hy
  have hs : Bound Q 14 (Hinv K B W G) :=
    Bound.block (hg.raise hq (by decide)) (h₁.neg.raise hq (by decide))
      (hxg.raise hq (by decide)) ((hw.raise hq (by decide)).sub h₂ hq)
  exact hs.euclidean hq hxy hxy

end FourierSchur.CFourBlocks

end
end

-- C Four Polynomial
section

/-! Expansion in raw powers and dyadic quantization of the expanded
coefficient. These lemmas include the cost in the error estimate of
multiplication by a large raw moment. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourPolynomial
open Finset

variable {L D k a : ℕ} {N x l d : ℝ}

def mono (l d : ℝ) (k a : ℕ) := (-l)^(k-a)*(k.choose a : ℝ)/d^k

def poly (D : ℕ) (l d : ℝ) (a : ℕ) := ∑ k ∈ range (D+1), mono l d k a

theorem mono_eq (l d x : ℝ) (hk : k ≤ D) :
    (∑ a ∈ range (D+1), mono l d k a*x^a) = ((x-l)/d)^k := by
  rw [← sum_subset (range_mono (Nat.succ_le_succ hk)) (by
    intro a ha h'
    have : k < a := by simp only [mem_range] at *; omega
    simp [mono,Nat.choose_eq_zero_of_lt this])]
  rw [div_pow,sub_eq_add_neg,add_pow,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  unfold mono
  ring

theorem poly_eq (l d x : ℝ) (D : ℕ) :
    (∑ a : Fin (D+1), poly D l d a.val*x^a.val) =
      ∑ k ∈ range (D+1), ((x-l)/d)^k := by
  rw [Fin.sum_univ_eq_sum_range (fun a => poly D l d a*x^a)]
  simp_rw [poly,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ hk => mono_eq l d x (Nat.le_of_lt_succ (mem_range.mp hk))

theorem mono_bound (hn : 2 ≤ N) (hl : |l| ≤ N) (hd : 1/2 ≤ d) (hk : k ≤ D) :
    |mono l d k a| ≤ N^(3*D) := by
  have hp : 0 < d := by linarith
  have hn' : 1 ≤ N := by linarith
  have hl' : |l|^(k-a) ≤ N^D :=
    (pow_le_pow_left₀ (abs_nonneg _) hl _).trans (pow_le_pow_right₀ hn' (by omega))
  have hc : (k.choose a : ℝ) ≤ N^D := by
    have hh : (k.choose a : ℝ) ≤ 2^k := by exact_mod_cast Nat.choose_le_two_pow k a
    exact hh.trans ((pow_le_pow_left₀ (by norm_num) hn _).trans (pow_le_pow_right₀ hn' hk))
  have hd' : d⁻¹^k ≤ N^D := by
    have hi : d⁻¹ ≤ N := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith
    exact (pow_le_pow_left₀ (by positivity) hi _).trans (pow_le_pow_right₀ hn' hk)
  rw [mono,div_eq_mul_inv,← inv_pow,abs_mul,abs_mul,abs_pow,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (k.choose a:ℝ)),abs_of_nonneg (by positivity : 0 ≤ d⁻¹^k),
    show 3*D = D+D+D by omega,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul hl' hc (by positivity) (by positivity)) hd'
    (by positivity) (by positivity)

theorem poly_bound (hn : 2 ≤ N) (hl : |l| ≤ N) (hd : 1/2 ≤ d) (hD : (D:ℝ)+1 ≤ N^3) :
    |poly D l d a| ≤ N^(3*D+3) := by
  have : 0 < N := by linarith
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (D+1), N^(3*D) :=
      sum_le_sum fun _ hk => mono_bound hn hl hd (Nat.le_of_lt_succ (mem_range.mp hk))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,pow_add,mul_comm]
      exact mul_le_mul_of_nonneg_left hD (by positivity)

def quantize (T x : ℝ) : ℝ := (⌊T*x⌋ : ℤ) / T

theorem quantize_close {T : ℝ} (hT : 0 < T) (x : ℝ) : |quantize T x - x| ≤ 1/T := by
  rw [quantize,div_sub' hT.ne',abs_div,abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (T*x),Int.lt_floor_add_one (T*x)]

theorem quantize_bound {T : ℝ} (hT : 2 ≤ T) (hx : |x| ≤ T/2) : |quantize T x| ≤ T := by
  have h := quantize_close (by linarith : 0 < T) x
  have h₁ : 1/T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  rw [abs_le] at h hx ⊢
  constructor <;> linarith

theorem quantize_bits {T : ℝ} (hT : 2 ≤ T) (hx : |x| ≤ T/2) :
    ∃ z : ℤ, |(z:ℝ)| ≤ T^2 ∧ quantize T x = (z:ℝ)/T := by
  have h := quantize_bound hT hx
  have hp : 0 < T := by linarith
  rw [quantize,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h
  exact ⟨⌊T*x⌋,by rw [sq]; exact h,rfl⟩

end FourierSchur.CFourPolynomial

end
end

-- C Four Principal
section

/-! Uniform bounds for all principal systems after replacing the interpolation rows.
The auxiliary operator norm in the resolvent argument is the maximum absolute row sum. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.Operator Ring
namespace FourierSchur.CFourPrincipal
open Interpolation Matrix Finset WithLp

variable {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℝ} {N K : ℝ}

theorem row_sum (M : Matrix α β ℝ) (h : 0 ≤ K) :
    ‖M‖ ≤ K ↔ ∀ i, (∑ j, |M i j|) ≤ K := by
  change ‖fun i => toLp 1 (M i)‖ ≤ K ↔ _
  simp only [pi_norm_le_iff_of_nonneg h, PiLp.norm_eq_of_L1, Real.norm_eq_abs]

theorem entry_bound (M : Matrix α β ℝ) (h : ‖M‖ ≤ K) (i : α) (j : β) : |M i j| ≤ K :=
  (single_le_sum (f := fun y => |M i y|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
    ((row_sum M ((norm_nonneg _).trans h)).mp h i)

theorem norm_bound (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hn : (Fintype.card β : ℝ) ≤ N) (he : ∀ i j, |M i j| ≤ K) : ‖M‖ ≤ N*K := by
  refine (row_sum _ (mul_nonneg hN hK)).mpr fun i => ?_
  calc
    _ ≤ ∑ _ : β, K := sum_le_sum fun _ _ => he _ _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hn hK

variable {m : ℕ} {x : Nodes m}
abbrev Output (m : ℕ) := Matrix (Fin m × Bool) (Fin m) ℝ

def selected (p : Bits m) (U : Finset (Fin m)) (F : Output m) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => if i ∈ U then (F (i,false) j + F (i,true) j) / 2 else F (i,p i) j

theorem selected_E (x : Nodes m) (p : Bits m) (U : Finset (Fin m)) (a : ℝ) :
    selected p U (E x a) = A x a p U := by
  ext i j
  by_cases h : i ∈ U
  · simp [selected,E,A,h,signed]; ring
  · simp [selected,E,A,h]

theorem selected_close (p : Bits m) (U : Finset (Fin m)) {F G : Output m}
    (he : ∀ i j, |F i j - G i j| ≤ K) (i j : Fin m) :
    |selected p U F i j - selected p U G i j| ≤ K := by
  by_cases h : i ∈ U
  · simp only [selected,of_apply,if_pos h]
    have h₁ := abs_le.mp (he (i,false) j)
    have h₂ := abs_le.mp (he (i,true) j)
    rw [abs_le]
    constructor <;> linarith
  · simpa [selected,h] using he (i,p i) j

theorem card_le (hm : (m : ℝ) ≤ N) (J : Finset (Fin m)) : (Fintype.card J : ℝ) ≤ N := by
  apply le_trans _ hm
  rw [Fintype.card_coe]
  exact_mod_cast (show J.card ≤ m by simpa using J.card_le_univ)

/-- The envelope allows an extra error of N⁻⁹⁰ from coefficient quantization. -/
theorem principal (gx : Geometry x N) (hN : 32 ≤ N) (hm : (m : ℝ) ≤ N)
    {F : Output m} (he : ∀ i j, |F i j - E x (shiftScale N) i j| ≤ 1/N^81)
    (p : Bits m) (U J : Finset (Fin m)) :
    IsUnit (restricted (selected p U F) J).det ∧
    ∀ i j, |(restricted (selected p U F) J)⁻¹ i j| ≤ 2*N^28 := by
  have hp : 0 < N := by linarith
  let M := restricted (A x (shiftScale N) p U) J
  let D := restricted (selected p U F) J - M
  have hξ : 1 ≤ N ^ 12 := one_le_pow₀ (by linarith)
  obtain ⟨hu,hb⟩ := principal_bound gx (ξ := 1 / N^12) (by positivity)
    ((div_le_one (by positivity)).mpr hξ) p U J
  have hm' : IsUnit M := (isUnit_iff_isUnit_det M).mpr hu
  have hb' : ‖M⁻¹ʳ‖ ≤ N^28 := by
    rw [← nonsing_inv_eq_ringInverse]
    have h := norm_bound hp.le (by positivity) (card_le hm J) hb
    rw [show N*((N/(1 / N^12))^2*N) = N^28 by rw [div_div_eq_mul_div]; ring] at h
    exact h
  have hd : ‖D‖ ≤ 1/N^80 := by
    rw [show 1/N^80 = N*(1/N^81) by field_simp]
    apply norm_bound hp.le (by positivity) (card_le hm J)
    intro i j
    have h := selected_close p U he i.val j.val
    rw [selected_E] at h
    exact h
  have hs : N^28*(1/N^80) ≤ 1/2 := by
    rw [← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    rw [show 80 = 28 + 52 by decide,pow_add]
    exact mul_le_mul_of_nonneg_left ((show 2 ≤ N by linarith).trans
      (le_self_pow₀ (by linarith) (by decide))) (by positivity)
  obtain ⟨hu',hb',_⟩ := perturb_inverse hm' hb' hd hs
  rw [show M+D = restricted (selected p U F) J from add_sub_cancel _ _] at hu' hb'
  rw [← nonsing_inv_eq_ringInverse] at hb'
  exact ⟨(isUnit_iff_isUnit_det _).mp hu',entry_bound _ hb'⟩

end FourierSchur.CFourPrincipal

end
end

-- C One Law
section

/-! # C.1. A partition of the occupied bit positions into consecutive lists
Empty lists contribute no bits and can be omitted.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneLaw
open Finset Interpolation

structure Lists (m n : ℕ) where
  count : ℕ
  len : Fin count → ℕ
  positive : ∀ b, 0 < len b
  ix : (Σ b, Fin (len b)) ≃ Fin m
  ix_order : ∀ b (j : Fin (len b)), (ix ⟨b,j⟩).val = (∑ c ∈ Iio b, len c) + j.val
  x : ∀ b, Fin (len b) → ℤ
  mono : ∀ b, StrictMono (x b)
  bound : ∀ b j, -(n:ℤ) ≤ x b j ∧ x b j ≤ n
  le : m ≤ n

variable {m n N : ℕ}

def Lists.coord (L : Lists m n) (i : Fin m) : ℤ :=
  L.x (L.ix.symm i).1 (L.ix.symm i).2

def Lists.block (L : Lists m n) (i : Fin m) : Fin L.count := (L.ix.symm i).1

def Lists.nodes (L : Lists m n) (b : Fin L.count) : Nodes (L.len b) :=
  fun j => L.x b j

def Lists.read (L : Lists m n) : Bits m ≃ (∀ b, Bits (L.len b)) :=
  (Equiv.arrowCongr L.ix.symm (Equiv.refl Bool)).trans (Equiv.piCurry (fun _ _ => Bool))

theorem Lists.read_ix (L : Lists m n) (z : Bits m) (b : Fin L.count) (j : Fin (L.len b)) :
    L.read z b j = z (L.ix ⟨b,j⟩) := by rfl

theorem Lists.coord_ix (L : Lists m n) (b : Fin L.count) (j : Fin (L.len b)) :
    L.coord (L.ix ⟨b,j⟩) = L.x b j := by
  exact congrArg (fun s => L.x s.1 s.2) (L.ix.symm_apply_apply ⟨b,j⟩)

theorem Lists.block_ix (L : Lists m n) (b : Fin L.count) (j : Fin (L.len b)) :
    L.block (L.ix ⟨b,j⟩) = b := by simp [Lists.block]

theorem Lists.coord_bound (L : Lists m n) (i : Fin m) :
    -(n:ℤ) ≤ L.coord i ∧ L.coord i ≤ n := by exact L.bound _ _

theorem Lists.ix_mono (L : Lists m n) (b : Fin L.count) :
    StrictMono (fun j : Fin (L.len b) => L.ix ⟨b,j⟩) := by
  intro i j hij
  exact Fin.lt_def.mpr (by rw [L.ix_order,L.ix_order]; exact Nat.add_lt_add_left hij _)

theorem Lists.total (L : Lists m n) : ∑ b, L.len b = m := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr L.ix

theorem Lists.len_le (L : Lists m n) (b : Fin L.count) : L.len b ≤ m := by
  have h : L.len b ≤ ∑ c, L.len c :=
    single_le_sum (f:=L.len) (fun _ _ => Nat.zero_le _) (mem_univ _)
  rw [L.total] at h
  exact h

theorem Lists.separated (L : Lists m n) (b : Fin L.count) :
    Refinement.Separated (L.nodes b) := by
  exact Refinement.separated_int _ (L.mono b)

theorem Lists.geometry (L : Lists m n) (hN : 32*n ≤ N) (b : Fin L.count) :
    Geometry (L.nodes b) (N:ℝ) := by
  exact geometry_of_integer (L.mono b) (L.bound b)
    ((L.positive b).trans_le ((L.len_le b).trans L.le)) (by exact_mod_cast hN)

/-- Equation (4.3), multiplied over disjoint lists. -/
def P (L : Lists m n) (z : Bits m) : ℝ :=
  ∏ b, Refinement.prob (L.nodes b) 1 (L.read z b)

/-- The softened shift is 2a = 1 - 1/N^12. -/
def Q (L : Lists m n) (N : ℕ) (z : Bits m) : ℝ :=
  ∏ b, law (L.nodes b) (shiftScale N) (L.read z b)

/-- Conditional probability of zero. Only positions preceding i are read. -/
def cond (L : Lists m n) (N : ℕ) (z : Bits m) (i : Fin m) : ℝ :=
  (∑ y : Bits m with (∀ j < i, y j = z j) ∧ y i = false, Q L N y) /
  (∑ y : Bits m with ∀ j < i, y j = z j, Q L N y)

end FourierSchur.COneLaw

end
end

-- Init Dimension
section

/-! # D.4. Dimension loss in permutation initialization

Stable refinement recovers a standard tableau together with a weakly
increasing letter sequence. Adding the position to each letter makes
the sequence strictly increasing, giving the stars and bars bound. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.InitDimension
open Tableaux
variable {k s : ℕ} {a : Shape k}

def shifted (G : SSYT a s) : Fin k ↪o Fin (s+k-1) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨(letters G i).val + i.val,by have := (letters G i).isLt; omega⟩)
    (by
      intro i j hij
      have hmon : Monotone (letters G) :=
        Tuple.monotone_sort (G.val ∘ (enumerate a).symm)
      exact Nat.add_lt_add_of_le_of_lt (hmon hij.le) hij)

def record (G : SSYT a s) : SYT a × Set.powersetCard (Fin (s+k-1)) k :=
  (standardize G,Set.powersetCard.ofFinEmbEquiv (shifted G))

theorem record_inj : Function.Injective (record (a:=a) (s:=s)) := by
  intro G H h
  obtain ⟨ht,he⟩ := Prod.mk.inj h
  have hsh : shifted G = shifted H := Set.powersetCard.ofFinEmbEquiv.injective he
  refine refinement_decodes (standardize G) (standardize_refines G)
    (ht.symm ▸ standardize_refines H) ?_
  funext i
  apply Fin.ext
  exact Nat.add_right_cancel (show (letters G i).val + i.val =
      (letters H i).val + i.val from congrArg (fun f => (f i).val) hsh)

theorem bound (a : Shape k) :
    Fintype.card (SSYT a s) ≤ Fintype.card (SYT a) * (s+k-1).choose k := by
  have h := Fintype.card_le_of_injective _ (record_inj (a:=a) (s:=s))
  rwa [Fintype.card_prod,← Nat.card_eq_fintype_card (α:=Set.powersetCard (Fin (s+k-1)) k),
    Set.powersetCard.card,Nat.card_fin] at h

theorem products (hk : k ≤ s) :
    ((s:ℝ) - 2*(k:ℝ)^2) * s.ascFactorial k ≤ (s:ℝ) * s.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl : (k:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show k ≤ s by omega)
    have ht : ((s:ℝ) - 2*((k:ℝ)+1)^2) * (s+k) ≤
        ((s:ℝ) - k) * (s-2*(k:ℝ)^2) := by
      nlinarith only [show (0:ℝ) ≤ s by positivity,show (0:ℝ) ≤ k by positivity,
        show (0:ℝ) ≤ (k:ℝ)^2 by positivity,show (0:ℝ) ≤ (k:ℝ)^3 by positivity,
        show (0:ℝ) ≤ (s:ℝ)*k by positivity]
    rw [Nat.ascFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by omega : k ≤ s),Nat.cast_succ,Nat.cast_add,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ s.ascFactorial k)).trans ?_
    rw [mul_assoc,mul_left_comm (s:ℝ)]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr hl)

theorem ratio (hs : 0 < s) (hk : k ≤ s) :
    (1 - 2*(k:ℝ)^2/s) * s.ascFactorial k ≤ (s.descFactorial k : ℝ) := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']
  exact products hk

theorem sqrt_bound (a : Shape k) (hs : 0 < s) (hk : k ≤ s) (ha : Nonempty (SSYT a s)) :
    1 - 2*(k:ℝ)^2/(s:ℝ) ≤ Real.sqrt (((s.choose k:ℝ) * Fintype.card (SYT a) /
      Fintype.card (SSYT a s)) * ((s.choose k:ℝ) * k.factorial / (s:ℝ)^k)) := by
  let u := 1 - 2*(k:ℝ)^2/(s:ℝ)
  by_cases hu : 0 ≤ u
  · have hs' : (0:ℝ) < s := by exact_mod_cast hs
    have hd : (0:ℝ) < Fintype.card (SSYT a s) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ha
    have hp : u * ((s+k-1).choose k:ℝ) ≤ (s.choose k:ℝ) := by
      have h := ratio hs hk
      rw [Nat.ascFactorial_eq_factorial_mul_choose',Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul,Nat.cast_mul,mul_left_comm] at h
      exact (mul_le_mul_iff_right₀ (show (0:ℝ) < k.factorial by positivity)).mp h
    have h₁ : u ≤ (s.choose k:ℝ) * Fintype.card (SYT a) / Fintype.card (SSYT a s) := by
      apply (le_div_iff₀ hd).mpr
      have hdim : (Fintype.card (SSYT a s):ℝ) ≤
          (Fintype.card (SYT a):ℝ) * ((s+k-1).choose k:ℝ) := by
        exact_mod_cast bound (s:=s) a
      refine (mul_le_mul_of_nonneg_left hdim hu).trans ?_
      rw [mul_comm (Fintype.card (SYT a):ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    have h₂ : u ≤ (s.choose k:ℝ) * k.factorial / (s:ℝ)^k := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < (s:ℝ)^k)).mpr
      have ha' : (s:ℝ)^k ≤ (s.ascFactorial k:ℝ) := by
        exact_mod_cast Nat.pow_succ_le_ascFactorial s k
      refine ((mul_le_mul_of_nonneg_left ha' hu).trans (ratio hs hk)).trans_eq ?_
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,mul_comm]
    exact (Real.sqrt_sq hu).symm.trans_le
      (Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul h₁ h₂ hu (hu.trans h₁)))
  · exact (le_of_not_ge hu).trans (Real.sqrt_nonneg _)

end FourierSchur.InitDimension

end
end

-- Refinement Pad Shape
section

/-! Theorem 3.1. Extension of a diagram by filling the end of its first row. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefinementPad
open Tableaux Finset
variable {k n : ℕ} (hn : k ≤ n)

theorem width_le (s : Shape k) : width s ≤ k :=
  Finset.sup_le fun x _ => x.2.isLt

theorem col_lt {s : Shape k} (c : Cell s) : (col c).val < width s :=
  le_sup (f:=fun x : Fin k × Fin k => x.2.val+1) c.property

def loc (s : Shape k) : Cell s ⊕ Fin (n-k) → Fin n × Fin n
  | .inl c => (Fin.castLE hn (row c),Fin.castLE hn (col c))
  | .inr j => (⟨0,by have := j.isLt; omega⟩,⟨width s + j.val,by have := width_le s; have := j.isLt; omega⟩)

theorem loc_injective (s : Shape k) : Function.Injective (loc hn s) := by
  rintro (a|i) (b|j) h
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext (congrArg (@Fin.val n) h₁))
      (Fin.ext (congrArg (@Fin.val n) h₂))))
  · have h' : (col a).val = width s + j.val := congrArg (fun x : Fin n × Fin n => x.2.val) h
    have := col_lt a
    omega
  · have h' : width s + i.val = (col b).val := congrArg (fun x : Fin n × Fin n => x.2.val) h
    have := col_lt b
    omega
  · have h' : width s + i.val = width s + j.val := congrArg (fun x : Fin n × Fin n => x.2.val) h
    exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h'))

def region (s : Shape k) := univ.image (loc hn s)

theorem region_card (s : Shape k) : (region hn s).card = n := by
  rw [region,card_image_of_injective _ (loc_injective hn s),card_univ,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_coe,s.property.1]
  omega

theorem below {s : Shape k} (a : Fin n × Fin n) (c : Cell s) (h : a ≤ loc hn s (.inl c)) :
    a ∈ region hn s := by
  have h₁ : a.1.val ≤ (row c).val := h.1
  have h₂ : a.2.val ≤ (col c).val := h.2
  let r : Fin k := ⟨a.1.val,lt_of_le_of_lt h₁ (row c).isLt⟩
  let j : Fin k := ⟨a.2.val,lt_of_le_of_lt h₂ (col c).isLt⟩
  let b : Cell s := ⟨(r,j),s.property.2 (show (r,j) ≤ c.val from ⟨h₁,h₂⟩) c.property⟩
  exact mem_image.mpr ⟨.inl b,mem_univ _,rfl⟩

theorem region_lower (s : Shape k) : IsLowerSet (region hn s : Set (Fin n × Fin n)) := by
  intro b a h hb
  obtain ⟨c,_,rfl⟩ := mem_image.mp hb
  cases c with
  | inl c => exact below hn a c h
  | inr j =>
    have h₁ : a.1.val ≤ 0 := h.1
    have h₂ : a.2.val ≤ width s + j.val := h.2
    by_cases hc : a.2.val < width s
    · obtain ⟨x,hx,hx'⟩ : ∃ x ∈ s.val, a.2.val < x.2.val+1 := by
        by_contra! hf
        exact hc.not_ge (Finset.sup_le hf)
      apply below hn a (⟨x,hx⟩ : Cell s)
      exact ⟨show a.1.val ≤ x.1.val by omega,show a.2.val ≤ x.2.val by omega⟩
    · let i : Fin (n-k) := ⟨a.2.val-width s,by omega⟩
      refine mem_image.mpr ⟨.inr i,mem_univ _,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · exact (Nat.eq_zero_of_le_zero h₁).symm
      · exact Nat.add_sub_of_le (le_of_not_gt hc)

def shape (s : Shape k) : Shape n :=
  ⟨region hn s,region_card hn s,region_lower hn s⟩

def cells (s : Shape k) : Cell s ⊕ Fin (n-k) ≃ Cell (shape hn s) :=
  Equiv.ofBijective
    (fun x => ⟨loc hn s x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => loc_injective hn s (congrArg Subtype.val h), by
      intro y
      obtain ⟨x,_,hx⟩ := mem_image.mp y.property
      exact ⟨x,Subtype.ext hx⟩⟩

def old {s : Shape k} (c : Cell s) : Cell (shape hn s) := cells hn s (.inl c)
def extra (s : Shape k) (j : Fin (n-k)) : Cell (shape hn s) := cells hn s (.inr j)

theorem cells_old {s : Shape k} (c : Cell s) : cells hn s (.inl c) = old hn c := rfl

theorem cells_extra (s : Shape k) (j : Fin (n-k)) : cells hn s (.inr j) = extra hn s j := rfl

theorem old_row {s : Shape k} (c : Cell s) : (row (old hn c)).val = (row c).val := rfl

theorem old_col {s : Shape k} (c : Cell s) : (col (old hn c)).val = (col c).val := rfl

theorem extra_row (s : Shape k) (j : Fin (n-k)) : (row (extra hn s j)).val = 0 := rfl

theorem extra_col (s : Shape k) (j : Fin (n-k)) :
    (col (extra hn s j)).val = width s + j.val := rfl

theorem equal_of_width_le {s t : Shape k} (h : shape hn s = shape hn t)
    (hw : width s ≤ width t) : s = t := by
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (by rw [s.property.1,t.property.1])
  intro x hx
  let c : Cell s := ⟨x,hx⟩
  have hc : loc hn s (.inl c) ∈ (shape hn t).val := by
    rw [← h]
    exact (old hn c).property
  obtain ⟨y,_,hy⟩ := mem_image.mp hc
  cases y with
  | inl y =>
    have hr : (row y).val = x.1.val := congrArg (fun z : Fin n × Fin n => z.1.val) hy
    have hj : (col y).val = x.2.val := congrArg (fun z : Fin n × Fin n => z.2.val) hy
    have he : x = y.val := (Prod.ext (Fin.ext hr) (Fin.ext hj)).symm
    rw [he]
    exact y.property
  | inr j =>
    have hj : width t + j.val = (col c).val := congrArg (fun z : Fin n × Fin n => z.2.val) hy
    have := col_lt c
    omega

theorem shape_injective : Function.Injective (shape hn) := by
  intro s t h
  rcases le_total (width s) (width t) with hw|hw
  · exact equal_of_width_le hn h hw
  · exact (equal_of_width_le hn h.symm hw).symm

end FourierSchur.RefinementPad

end
end

-- Small Fourier Digit
section

/-! Lemma A.7. Last-image cosets of the subgroup fixing the maximum. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux
variable {k : ℕ}

def cycle (i : Fin (k+1)) : Perm (k+1) := Errors.insertDigit (i,1)
def lift (g : Perm k) : Perm (k+1) := Errors.insertDigit (Fin.last k,g)

theorem cycle_last (i : Fin (k+1)) : cycle i (Fin.last k) = i :=
  Errors.insertDigit_last _

theorem cycle_cast (i : Fin (k+1)) (j : Fin k) : cycle i j.castSucc = i.succAbove j :=
  Errors.insertDigit_castSucc _ _

theorem lift_last (g : Perm k) : lift g (Fin.last k) = Fin.last k :=
  Errors.insertDigit_last _

theorem lift_cast (g : Perm k) (i : Fin k) : lift g i.castSucc = (g i).castSucc := by
  rw [lift, Errors.insertDigit_castSucc, Fin.succAbove_last]

theorem lift_one (k : ℕ) : lift (1 : Perm k) = 1 := by
  apply Equiv.ext
  intro i
  cases i using Fin.lastCases
  · exact lift_last _
  · exact lift_cast _ _

theorem cycle_one (k : ℕ) : cycle (Fin.last k) = 1 := lift_one k

theorem lift_mul (g h : Perm k) : lift (g*h) = lift g * lift h := by
  apply Equiv.ext
  intro i
  cases i using Fin.lastCases <;>
    simp only [Equiv.Perm.mul_apply, lift_last, lift_cast]

theorem swap_cast (i j z : Fin k) :
    Equiv.swap i.castSucc j.castSucc z.castSucc = (Equiv.swap i j z).castSucc := by
  simp only [Equiv.swap_apply_def, Fin.castSucc_inj]
  split_ifs <;> rfl

theorem swap_last (i j : Fin k) :
    Equiv.swap i.castSucc j.castSucc (Fin.last k) = Fin.last k :=
  Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm

theorem lift_swap (i j : Fin k) :
    lift (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  apply Equiv.ext
  intro z
  cases z using Fin.lastCases
  · rw [lift_last, swap_last]
  · rw [lift_cast, swap_cast]

theorem insert_eq (i : Fin (k+1)) (g : Perm k) :
    Errors.insertDigit (i,g) = cycle i * lift g := by
  apply Equiv.ext
  intro z
  cases z using Fin.lastCases <;>
    simp only [Equiv.Perm.mul_apply, lift_last, lift_cast, cycle_last, cycle_cast,
      Errors.insertDigit_last, Errors.insertDigit_castSucc]

theorem sum_digits {A : Type} [AddCommMonoid A] (f : Perm (k+1) → A) :
    ∑ z, f z = ∑ i : Fin (k+1), ∑ g : Perm k, f (cycle i * lift g) := by
  rw [← (Errors.removeDigit k).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [← insert_eq]
  rfl

end FourierSchur.SmallFourier

end
end
