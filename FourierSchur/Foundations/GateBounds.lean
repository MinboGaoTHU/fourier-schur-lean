import FourierSchur.Foundations.CircuitModel
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import FourierSchur.Foundations.MatrixMultiplication
import Mathlib.Tactic.Choose
import Mathlib.Order.PiLex
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Fin

-- Strip
section

/-! Existence of positive refinement vectors. We use the product (4.2) over
all equal-letter pairs and omit the factorials, which depend only on G.
This argument needs just the explicit adjacent matrices (B.1). -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace FourierSchur.Strip
open FourierSchur.Tableaux

variable {k d : ℕ} {s : Shape k}

def pairs (G : SSYT s d) : Finset (Fin k × Fin k) :=
  univ.filter fun p => p.1 < p.2 ∧ letters G p.1 = letters G p.2

def factor (T : SYT s) (p : Fin k × Fin k) : ℝ := 1 + (axial T p.1 p.2 : ℝ)⁻¹

def mass (G : SSYT s d) (T : SYT s) : ℝ := ∏ p ∈ pairs G, factor T p

def raw (G : SSYT s d) (T : SYT s) : ℝ := if Refines G T then Real.sqrt (mass G T) else 0

/-- If the second column is farther right in the same strip, its row
cannot be strictly lower. The intervening cell would force a strict
letter increase. -/
theorem same_strip_rows (G : SSYT s d) (a b : Cell s) (he : G.val a = G.val b)
    (hc : col a < col b) : row b ≤ row a := by
  by_contra! hr
  let c : Cell s := ⟨(row a, col b),
    s.property.2 (show (row a, col b) ≤ b.val from ⟨hr.le,le_rfl⟩) b.property⟩
  have h₁ := G.property.1 (show a ≤ c from ⟨le_rfl,hc.le⟩)
  have h₂ := G.property.2 c b rfl hr
  exact (lt_of_le_of_lt h₁ h₂).ne he

theorem strip_separation (G : SSYT s d) (T : SYT s) (ht : Refines G T)
    (i j : Fin k) (hij : i < j) (hs : letters G i = letters G j) :
    1 ≤ axial T i j ∨ axial T i j ≤ -2 := by
  have he : G.val (T.val.symm i) = G.val (T.val.symm j) := by
    rw [← ht, ← ht, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs]
  rcases lt_trichotomy (col (T.val.symm i)) (col (T.val.symm j)) with hc | hc | hc
  · have hr := same_strip_rows G _ _ he hc
    unfold axial content
    omega
  · exact (hij.ne (T.val.symm.injective (equal_letter_strip G _ _ he hc))).elim
  · have hr : row (T.val.symm i) < row (T.val.symm j) := by
      by_contra! hh
      have ht' := T.property.monotone
        (show T.val.symm j ≤ T.val.symm i from ⟨hh,hc.le⟩)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at ht'
      exact hij.not_ge ht'
    unfold axial content
    omega

theorem mass_positive (G : SSYT s d) (T : SYT s) (ht : Refines G T) :
    0 < mass G T := by
  refine Finset.prod_pos fun p hp => ?_
  have h := (mem_filter.mp hp).2
  unfold factor
  rcases strip_separation G T ht _ _ h.1 h.2 with ha | ha
  · have hpos : (0 : ℝ) < (axial T p.1 p.2 : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < axial T p.1 p.2 by omega)
    exact add_pos zero_lt_one (inv_pos.mpr hpos)
  · have hneg : (axial T p.1 p.2 : ℝ) ≤ -2 := by exact_mod_cast ha
    have hi : -1 < 1 / (axial T p.1 p.2 : ℝ) := by
      rw [lt_div_iff_of_neg (by linarith : (axial T p.1 p.2 : ℝ) < 0)]
      linarith
    rw [one_div] at hi
    linarith

theorem raw_positive (G : SSYT s d) (T : SYT s) (ht : Refines G T) : 0 < raw G T := by
  rw [raw, if_pos ht]
  exact Real.sqrt_pos.mpr (mass_positive G T ht)

theorem raw_support (G : SSYT s d) (T : SYT s) (ht : ¬Refines G T) : raw G T = 0 := by
  rw [raw, if_neg ht]

theorem mass_balance (G : SSYT s d) (T U : SYT s) (i j : Fin k)
    (h : i.val + 1 = j.val) (hs : letters G i = letters G j)
    (he : U.val = T.val.trans (Equiv.swap i j)) :
    (1 - (axial T i j : ℝ)⁻¹) * mass G T = (1 + (axial T i j : ℝ)⁻¹) * mass G U := by
  let σ := Equiv.swap i j
  let flip : Fin k × Fin k → Fin k × Fin k := fun p => (σ p.1, σ p.2)
  let rest := (pairs G).erase (i,j)
  have hl (a : Fin k) : letters G (σ a) = letters G a := by
    unfold σ
    rw [Equiv.swap_apply_def]
    split_ifs with ha ha'
    · rw [ha,hs]
    · rw [ha',hs]
    · rfl
  have keep (p : Fin k × Fin k) (hp : p ∈ rest) : flip p ∈ rest := by
    rcases p with ⟨x,y⟩
    simp only [rest, mem_erase, pairs, mem_filter, mem_univ, true_and, ne_eq,
      Prod.mk.injEq, flip, hl] at hp ⊢
    refine ⟨?_, adjacent_order h hp.2.1 hp.1, hp.2.2⟩
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> omega
  have inv (p : Fin k × Fin k) (_ : p ∈ rest) : flip (flip p) = p := by simp [flip,σ]
  have hp : ∏ p ∈ rest, factor U p = ∏ p ∈ rest, factor T p := by
    refine Finset.prod_bij' (fun p _ => flip p) (fun p _ => flip p) keep keep inv inv ?_
    intro p _
    simp [factor, axial, he, flip, σ]
  have hmem : (i,j) ∈ pairs G :=
    mem_filter.mpr ⟨mem_univ _, show i < j by omega, hs⟩
  have hu : factor U (i,j) = 1 - (axial T i j : ℝ)⁻¹ := by
    simp [factor, axial_swap U T i j he, sub_eq_add_neg]
  unfold mass
  rw [← mul_prod_erase _ (factor T) hmem,
    ← mul_prod_erase _ (factor U) hmem, hu, hp]
  unfold factor
  ring

theorem fixed_pair (G : SSYT s d) (T U : SYT s) (i j : Fin k)
    (h : i.val + 1 = j.val) (hs : letters G i = letters G j)
    (he : U.val = T.val.trans (Equiv.swap i j)) :
    raw G T * (axial T i j : ℝ)⁻¹ +
    raw G U * Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) = raw G T := by
  by_cases ht : Refines G T
  · have hu := exchange_refines i j he hs ht
    rw [raw, raw, if_pos ht, if_pos hu]
    let a := (axial T i j : ℝ)⁻¹
    have hunit := coeff_unit (axial T i j) (axial_ne_zero T h)
    have ha : 0 ≤ 1 - a^2 := by
      unfold a
      linarith [sq_nonneg (Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2))]
    have hb : 0 ≤ 1-a := by nlinarith [sq_nonneg (a-1)]
    have hbal : (1 - a) * mass G T = (1+a) * mass G U := mass_balance G T U i j h hs he
    have hsqrt : Real.sqrt (mass G U) * Real.sqrt (1 - a^2) =
        (1-a) * Real.sqrt (mass G T) := by
      rw [← Real.sqrt_mul' _ ha]
      have hd : mass G U * (1 - a^2) = ((1-a) * Real.sqrt (mass G T))^2 := by
        rw [mul_pow, Real.sq_sqrt (mass_positive G T ht).le]
        linarith [congrArg (fun x => (1-a) * x) hbal]
      rw [hd, Real.sqrt_sq (mul_nonneg hb (Real.sqrt_nonneg _))]
    rw [hsqrt]
    unfold a
    ring
  · have hu : ¬Refines G U := fun hr => ht (exchange_refines i j (swap_back U T i j he) hs hr)
    simp [raw_support G T ht, raw_support G U hu]

theorem raw_fixed (G : SSYT s d) (i j : Fin k) (h : i.val + 1 = j.val)
    (hs : letters G i = letters G j) (T : SYT s) :
    (∑ U, generator s i j T U * raw G U) = raw G T := by
  have hsum : (∑ U, generator s i j T U * raw G U) =
      ∑ U, raw G U * generator s i j U T := by
    refine sum_congr rfl fun U _ => ?_
    rw [mul_comm, generator_symmetric s i j U T]
  rw [hsum]
  by_cases hc : CanSwap T i j
  · let U : SYT s := ⟨_, hc⟩
    have he : U.val = T.val.trans (Equiv.swap i j) := rfl
    rw [generator_apply_swappable T U i j he]
    exact fixed_pair G T U i j h hs he
  · simp_rw [generator_blocked T h hc]
    by_cases ht : Refines G T
    · simp [mul_ite, strip_blocked ht h hs hc]
    · simp [mul_ite, raw_support G T ht]

theorem raw_exists (G : SSYT s d) :
    ∃ x : SYT s → ℝ, (∀ T, Refines G T → 0 < x T) ∧ (∀ T, ¬Refines G T → x T = 0) ∧
      ∀ i j : Fin k, i.val + 1 = j.val → letters G i = letters G j →
        ∀ T, (∑ U, generator s i j T U * x U) = x T :=
  ⟨raw G, raw_positive G, raw_support G, raw_fixed G⟩

end FourierSchur.Strip

end
end

-- Vertical
section

/-!
# A vertical obstruction inside a sorted-word block (Lemma 4.1)

Reorder a marked tableau by letter, then column, then row. Each fixed
letter and column occupies an interval in this order. In particular a
repeated letter in a column gives consecutive entries in the same column.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux
namespace FourierSchur.Vertical

variable {k d : ℕ} {s : Shape k} {μ : Word k d}

def stamp (μ : Word k d) (T : SYT s) (a : Cell s) : Fin d ×ₗ (Fin k ×ₗ Fin k) :=
  toLex (μ (T.val a), toLex (col a, row a))

theorem stamp_strict (T : SYT s) (hμ : Monotone μ) : StrictMono (stamp μ T) := by
  intro a b hab
  have hc : col a ≤ col b := hab.le.2
  have hr : row a ≤ row b := hab.le.1
  apply Prod.Lex.toLex_lt_toLex'.mpr
  refine ⟨hμ (T.property.monotone hab.le), fun _ => ?_⟩
  apply Prod.Lex.toLex_lt_toLex'.mpr
  exact ⟨hc, fun he => lt_of_le_of_ne hr (fun h => hab.ne (Subtype.ext (Prod.ext h he)))⟩

/-- Existence of a standard tableau in the marked fiber ordered by columns
inside every equal-letter block. -/
theorem column_order (T : SYT s) (hμ : Monotone μ) :
    ∃ U : SYT s, μ ∘ U.val = μ ∘ T.val ∧
      Monotone (stamp μ T ∘ U.val.symm) := by
  let e := T.val.trans (Tuple.sort (stamp μ T ∘ T.val.symm)).symm
  have hm : Monotone (stamp μ T ∘ e.symm) :=
    Tuple.monotone_sort (stamp μ T ∘ T.val.symm)
  have hs : StrictMono e := by
    intro a b hab
    by_contra! h
    have h' := hm h
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h'
    exact (stamp_strict T hμ hab).not_ge h'
  have ht : Monotone ((μ ∘ T.val) ∘ e.symm) := by
    intro a b h
    exact (Prod.Lex.toLex_le_toLex'.mp (hm h)).1
  have he : (μ ∘ T.val) ∘ e.symm = μ :=
    Tuple.unique_monotone (f := μ) (σ := e.symm.trans T.val)
      (τ := Equiv.refl _) ht hμ
  refine ⟨⟨e, hs⟩, ?_, hm⟩
  funext c
  change μ (e c) = μ (T.val c)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using (congrFun he (e c)).symm

theorem same_column_between (T U : SYT s) (hm : Monotone (stamp μ T ∘ U.val.symm))
    (a b c : Cell s) (hac : U.val a ≤ U.val c) (hcb : U.val c ≤ U.val b)
    (hc : col a = col b) (he : μ (T.val a) = μ (T.val b)) :
    col a = col c ∧ μ (T.val a) = μ (T.val c) := by
  have h1 := hm hac
  have h2 := hm hcb
  simp only [Function.comp_apply, Equiv.symm_apply_apply, stamp, Prod.Lex.toLex_le_toLex']
    at h1 h2
  have h : μ (T.val a) = μ (T.val c) := le_antisymm h1.1 (h2.1.trans_eq he.symm)
  exact ⟨le_antisymm (h1.2 h).1 ((h2.2 (h.symm.trans he)).1.trans_eq hc.symm), h⟩

/-- A column collision can be brought onto two successive ranks, without
changing the marking of any cell. The first cell can be kept fixed. -/
theorem adjacent_vertical (T : SYT s) (hμ : Monotone μ)
    (a b : Cell s) (hc : col a = col b) (hr : row a < row b)
    (he : μ (T.val a) = μ (T.val b)) :
    ∃ (U : SYT s) (c : Cell s), μ ∘ U.val = μ ∘ T.val ∧
      (U.val a).val + 1 = (U.val c).val ∧ μ (U.val a) = μ (U.val c) ∧
      col a = col c ∧ (row a).val + 1 = (row c).val := by
  obtain ⟨U, hU, hm⟩ := column_order T hμ
  have hab : a < b := lt_of_le_not_ge ⟨hr.le, hc.le⟩ (fun h => hr.not_ge h.1)
  have hi : (U.val a).val + 1 ≤ (U.val b).val := U.property hab
  let j : Fin k := ⟨(U.val a).val + 1, lt_of_le_of_lt hi (U.val b).isLt⟩
  let c := U.val.symm j
  have hj : U.val c = j := U.val.apply_symm_apply j
  have haj : U.val a < U.val c := by rw [hj]; exact Nat.lt_succ_self _
  have hjb : U.val c ≤ U.val b := by rw [hj]; exact hi
  obtain ⟨hcol, hμc⟩ := same_column_between T U hm a b c haj.le hjb hc he
  have hrow : row a < row c := by
    by_contra! h
    exact haj.not_ge (U.property.monotone ⟨h, hcol.ge⟩)
  have hstep : (U.val a).val + 1 = (U.val c).val := by rw [hj]
  have hpair := adjacent_comparable U a c hstep ⟨hrow.le, hcol.le⟩
  have hletter : μ (U.val a) = μ (U.val c) :=
    (congrFun hU a).trans (hμc.trans (congrFun hU c).symm)
  exact ⟨U, c, hU, hstep, hletter, hpair.resolve_left (fun h => hrow.ne h.1)⟩

/-- An equal-letter generator acting by -1 in the marked fiber. -/
theorem collision (T : SYT s) (hμ : Monotone μ) (a b : Cell s)
    (hc : col a = col b) (hr : row a < row b) (he : μ (T.val a) = μ (T.val b)) :
    ∃ (U : SYT s) (i j : Fin k), μ ∘ U.val = μ ∘ T.val ∧ i.val + 1 = j.val ∧
      μ i = μ j ∧ ¬ CanSwap U i j ∧ axial U i j = -1 := by
  obtain ⟨U, c, hU, hstep, hletter, hcol, hrow⟩ := adjacent_vertical T hμ a b hc hr he
  refine ⟨U, U.val a, U.val c, hU, hstep, hletter, ?_, ?_⟩
  · rw [canSwap_iff U hstep, not_not, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ⟨show row a ≤ row c by omega, hcol.le⟩
  · rw [axial, Equiv.symm_apply_apply, Equiv.symm_apply_apply, content, content, hcol]
    omega

end FourierSchur.Vertical

end
end

-- Young Relations
section

/-! Coxeter relations for Young's explicit matrices. The unrestricted
labeling operator allows expansion of a product without making any
case assumptions on intermediate tableaux. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.YoungRelations
open Tableaux Matrix
variable {k : ℕ} {s : Shape k} {i j l p : Fin k}

abbrev Filling (s : Shape k) := Cell s ≃ Fin k

def gap (T : Filling s) (i j : Fin k) : ℤ :=
  content (T.symm j) - content (T.symm i)

def swap (T : Filling s) (i j : Fin k) : Filling s :=
  T.trans (Equiv.swap i j)

def diagC (a : ℤ) : ℝ := (a : ℝ)⁻¹

def offC (a : ℤ) : ℝ := Real.sqrt (1 - (diagC a)^2)

def op (i j : Fin k) (f : Filling s → ℝ) (T : Filling s) : ℝ :=
  diagC (gap T i j) * f T + offC (gap T i j) * f (swap T i j)

def restrict (f : Filling s → ℝ) (T : SYT s) : ℝ := f T.val

theorem restricted (h : i.val + 1 = j.val) (f : Filling s → ℝ) :
    generator s i j *ᵥ restrict f = restrict (op i j f) := by
  funext T
  change ∑ U, generator s i j T U * f U.val =
    diagC (axial T i j) * f T.val + offC (axial T i j) * f (swap T.val i j)
  have symm : ∀ U : SYT s, generator s i j T U * f U.val =
      f U.val * generator s i j U T :=
    fun U => by rw [generator_symmetric s i j T U, mul_comm]
  simp_rw [symm]
  by_cases hw : CanSwap T i j
  · let U : SYT s := ⟨_, hw⟩
    rw [generator_apply_swappable T U i j rfl (fun X => f X.val)]
    exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  · simp_rw [generator_blocked T h hw]
    rcases blocked_axial T h hw with ⟨_,he⟩|⟨_,he⟩ <;> simp [diagC, offC, he]

theorem far_swap (T : Filling s) (hi : i.val + 1 = j.val) (hl : l.val + 1 = p.val)
    (hf : j < l) : swap (swap T i j) l p = swap (swap T l p) i j := by
  apply Equiv.ext
  intro c
  have il := Equiv.swap_apply_of_ne_of_ne (show i ≠ l by omega) (show i ≠ p by omega)
  have jl := Equiv.swap_apply_of_ne_of_ne (show j ≠ l by omega) (show j ≠ p by omega)
  have li := Equiv.swap_apply_of_ne_of_ne (show l ≠ i by omega) (show l ≠ j by omega)
  have pi := Equiv.swap_apply_of_ne_of_ne (show p ≠ i by omega) (show p ≠ j by omega)
  by_cases hi' : T c = i
  · simp [swap,hi',il,jl]
  by_cases hj' : T c = j
  · simp [swap,hj',il,jl]
  by_cases hl' : T c = l
  · simp [swap,hl',li,pi]
  by_cases hp' : T c = p
  · simp [swap,hp',li,pi]
  simp only [swap, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi' hj',
    Equiv.swap_apply_of_ne_of_ne hl' hp']

theorem far_gap (T : Filling s) (hil : i ≠ l) (hip : i ≠ p)
    (hjl : j ≠ l) (hjp : j ≠ p) : gap (swap T l p) i j = gap T i j := by
  simp only [gap, swap, Equiv.symm_trans_apply, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne hil hip, Equiv.swap_apply_of_ne_of_ne hjl hjp]

theorem op_far (f : Filling s → ℝ) (hi : i.val + 1 = j.val) (hl : l.val + 1 = p.val)
    (hf : j < l) : op l p (op i j f) = op i j (op l p f) := by
  funext T
  simp only [op, far_swap T hi hl hf,
    far_gap T (i := i) (j := j) (l := l) (p := p) (by omega) (by omega) (by omega) (by omega),
    far_gap T (i := l) (j := p) (l := i) (p := j) (by omega) (by omega) (by omega) (by omega)]
  ring

theorem ext_restrict {A B : Matrix (SYT s) (SYT s) ℝ}
    (he : ∀ f : Filling s → ℝ, A *ᵥ restrict f = B *ᵥ restrict f) : A = B := by
  ext U T
  have h := congrFun (he (fun X => if X = T.val then 1 else 0)) U
  simpa [mulVec, dotProduct, restrict, Subtype.val_inj] using h

theorem generator_far (s : Shape k) (hi : i.val + 1 = j.val) (hl : l.val + 1 = p.val)
    (hf : j < l) :
    generator s l p * generator s i j = generator s i j * generator s l p := by
  apply ext_restrict
  intro f
  rw [← mulVec_mulVec, ← mulVec_mulVec, restricted hi, restricted hl, restricted hl,
    restricted hi, op_far f hi hl hf]

/-- Equal contents force two intervening entries, because both opposite
corners of the rectangle occur strictly between its diagonal corners. -/
theorem same_diagonal (T : SYT s) (a b : Cell s)
    (h : (T.val a).val + 2 = (T.val b).val) : content a ≠ content b := by
  intro he
  have hn : ¬ (row b ≤ row a ∧ col b ≤ col a) := by
    intro hb
    have hv := T.property.monotone (show b ≤ a from hb)
    omega
  unfold content at he
  have hr : row a < row b := by omega
  have hc : col a < col b := by omega
  have h₁ : (row a,col b) ≤ b.val := ⟨hr.le,le_rfl⟩
  have h₂ : (row b,col a) ≤ b.val := ⟨le_rfl,hc.le⟩
  let x : Cell s := ⟨(row a,col b),s.property.2 h₁ b.property⟩
  let y : Cell s := ⟨(row b,col a),s.property.2 h₂ b.property⟩
  have hax := T.property (show a < x from lt_of_le_not_ge ⟨le_rfl,hc.le⟩
    (fun hv => hc.not_ge hv.2))
  have hay := T.property (show a < y from lt_of_le_not_ge ⟨hr.le,le_rfl⟩
    (fun hv => hr.not_ge hv.1))
  have hxb := T.property (show x < b from lt_of_le_not_ge h₁ (fun hv => hr.not_ge hv.1))
  have hyb := T.property (show y < b from lt_of_le_not_ge h₂ (fun hv => hc.not_ge hv.2))
  have hxy : x = y := T.val.injective (by omega)
  exact hr.ne (show row x = row y from congrArg (fun z : Cell s => row z) hxy)

theorem braid_gap (T : SYT s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap T.val i l ≠ 0 := by
  have hd := same_diagonal T (T.val.symm i) (T.val.symm l) (by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; omega)
  exact sub_ne_zero.mpr (Ne.symm hd)

theorem double_swap (T : Filling s) (i j : Fin k) :
    swap (swap T i j) i j = T := by
  rw [swap, swap, Equiv.trans_assoc, Equiv.swap_swap, Equiv.trans_refl]

theorem triple_swap (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    swap (swap (swap T i j) j l) i j = swap (swap (swap T j l) i j) j l := by
  apply Equiv.ext
  intro c
  by_cases hi : T c = i
  · simp [swap, hi, Equiv.swap_apply_of_ne_of_ne (show i ≠ j by omega)
      (show i ≠ l by omega), Equiv.swap_apply_of_ne_of_ne (show l ≠ i by omega)
      (show l ≠ j by omega)]
  by_cases hj : T c = j
  · simp [swap, hj, Equiv.swap_apply_of_ne_of_ne (show i ≠ j by omega)
      (show i ≠ l by omega), Equiv.swap_apply_of_ne_of_ne (show l ≠ i by omega)
      (show l ≠ j by omega)]
  by_cases hl : T c = l
  · simp [swap, hl, Equiv.swap_apply_of_ne_of_ne (show i ≠ j by omega)
      (show i ≠ l by omega), Equiv.swap_apply_of_ne_of_ne (show l ≠ i by omega)
      (show l ≠ j by omega)]
  simp only [swap, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi hj,
    Equiv.swap_apply_of_ne_of_ne hj hl]

theorem swap_gap (T : Filling s) (i j : Fin k) :
    gap (swap T i j) i j = -gap T i j := by
  simp [gap, swap, sub_eq_add_neg, add_comm]

theorem swap_left (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap (swap T i j) j l = gap T i l := by
  simp [gap, swap, Equiv.swap_apply_of_ne_of_ne (show l ≠ i by omega) (show l ≠ j by omega)]

theorem swap_right (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap (swap T j l) i j = gap T i l := by
  simp [gap, swap, Equiv.swap_apply_of_ne_of_ne (show i ≠ j by omega) (show i ≠ l by omega)]

theorem swap_left_left (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap (swap T i j) i l = gap T j l := by
  simp [gap, swap, Equiv.swap_apply_of_ne_of_ne (show l ≠ i by omega) (show l ≠ j by omega)]

theorem swap_right_right (T : Filling s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    gap (swap T j l) i l = gap T i j := by
  simp [gap, swap, Equiv.swap_apply_of_ne_of_ne (show i ≠ j by omega) (show i ≠ l by omega)]

theorem diag_add (T : SYT s) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    diagC (gap T.val i j) * diagC (gap T.val j l) =
    (diagC (gap T.val i j) + diagC (gap T.val j l)) * diagC (gap T.val i l) := by
  have ha : (gap T.val i j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (axial_ne_zero T h)
  have hb : (gap T.val j l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (axial_ne_zero T h')
  have hc : (gap T.val i l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (braid_gap T h h')
  unfold diagC
  field_simp
  unfold gap
  push_cast
  ring

theorem diag_neg (x : ℤ) : diagC (-x) = -diagC x := by simp [diagC]

theorem off_neg (x : ℤ) : offC (-x) = offC x := by simp [offC,diag_neg]

/-- Coefficients of the six permutations of three successive letters. -/
theorem braid_six (x y z A B C f u v w t m : ℝ) (h : x * y = (x + y) * z)
    (hA : x ^ 2 + A ^ 2 = 1) (hB : y ^ 2 + B ^ 2 = 1) :
    x * (y * (x * f + A * u) + B * (z * v + C * w)) +
      A * (z * (-x * u + A * f) + C * (y * t + B * m)) =
    y * (x * (y * f + B * v) + A * (z * u + C * t)) +
      B * (z * (-y * v + B * f) + C * (x * w + A * m)) := by
  linear_combination ((x-y)*f + A*u - B*v) * h + z*f*hA - z*f*hB

theorem op_braid (f : Filling s → ℝ) (T : SYT s)
    (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    op i j (op j l (op i j f)) T.val = op j l (op i j (op j l f)) T.val := by
  simp only [op, triple_swap T.val h h', double_swap, swap_gap,
    swap_left _ h h', swap_right _ h h', swap_left_left _ h h',
    swap_right_right _ h h', diag_neg, off_neg]
  exact braid_six _ _ _ _ _ _ _ _ _ _ _ _ (diag_add T h h')
    (coeff_unit _ (axial_ne_zero T h)) (coeff_unit _ (axial_ne_zero T h'))

theorem generator_braid (s : Shape k) (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    generator s i j * generator s j l * generator s i j =
    generator s j l * generator s i j * generator s j l := by
  apply ext_restrict
  intro f
  simp only [← mulVec_mulVec, restricted h, restricted h']
  funext T
  exact op_braid f T h h'

end FourierSchur.YoungRelations

end
end

-- Gate Bounds
section

/-! # The gate bounds, conditional on the local circuit reductions

These interfaces quantify over physical lists of gates and arbitrary
superpositions, including coherent lengths. The classical uniformity issue
is separate from per-instance existence. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Tableaux FourierSchur.Recursion
namespace FourierSchur.GateBounds

abbrev Images (n : ℕ) := Σ l : Fin (n+1), Perm l.val
abbrev Pairs (n : ℕ) := Σ l : Fin (n+1), FourierLabel l.val

structure Code (I O : Type) where
  wires : ℕ
  input : I ↪ Bits wires
  output : O ↪ Bits wires

def load {I : Type} [Fintype I] {b : ℕ} (enc : I ↪ Bits b) (x : I → ℂ) : Space b :=
  ∑ i, PiLp.single 2 (enc i) (x i)

structure Task where
  wires : ℕ
  valid : Space wires → Space wires → Prop

def Task.has (T : Task) (g e : ℝ) : Prop :=
  ∃ a : ℕ, ∃ C : Circuit (T.wires + a), (C.length : ℝ) ≤ g ∧
    ∀ x y, T.valid x y → ‖x‖ = 1 →
      ‖run C (clean T.wires a x) - clean T.wires a y‖ ≤ e

def Task.both (T : Task) (g e : ℝ) : Prop :=
  ∃ a : ℕ, ∃ C : Circuit (T.wires + a), (C.length : ℝ) ≤ g ∧
    ∀ x y, T.valid x y → ‖x‖ = 1 →
      ‖run C (clean T.wires a x) - clean T.wires a y‖ ≤ e ∧
      ‖run (dagger C) (clean T.wires a y) - clean T.wires a x‖ ≤ e

theorem mono {T : Task} {g e g' e' : ℝ} (h : T.has g e) (hg : g ≤ g') (he : e ≤ e') :
    T.has g' e' := by
  obtain ⟨a,C,hC,h⟩ := h
  exact ⟨a,C,hC.trans hg,fun x y hv hx => (h x y hv hx).trans he⟩

theorem reverse {T : Task} {g e : ℝ} (h : T.has g e) : T.both g e := by
  obtain ⟨a,C,hC,h⟩ := h
  refine ⟨a,C,hC,fun x y hv hx => ⟨h x y hv hx, ?_⟩⟩
  rw [run_dagger, ← LinearIsometryEquiv.norm_map (run C), map_sub,
    LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
  exact h x y hv hx

def qft {n : ℕ} (R : ∀ k, YoungSystem k) (x : Images n → ℂ) (l : Pairs n) : ℂ :=
  ∑ g : Perm l.1.val, (fourier (R l.1.val) l.2 g : ℂ) * x ⟨l.1,g⟩

def fourierTask {n : ℕ} (R : ∀ k, YoungSystem k) (E : Code (Images n) (Pairs n))
    (cut : Pairs n → Prop) : Task where
  wires := E.wires
  valid u v := ∃ x : Images n → ℂ, (∀ l, ¬cut l → qft R x l = 0) ∧
    u = load E.input x ∧ v = load E.output (qft R x)

def schurEntry {n d : ℕ} (R : YoungSystem n)
    (V : ∀ {s : Shape n}, ∀ G : SSYT s d, Positive R G)
    (l : SchurLabel n d) (x : Word n d) : ℝ :=
  ∑ T : SYT l.1, (V l.2.1).coeff T *
    ∑ g : Perm n, fourier R ⟨l.1,T,l.2.2⟩ g * coset n d (letters l.2.1,g) x

structure Data where
  R : ∀ k, YoungSystem k
  V : ∀ {n d : ℕ} {s : Shape n}, ∀ G : SSYT s d, Positive (R n) G
  F : ∀ n, Code (Images n) (Pairs n)
  S : ∀ n d, Code (Word n d) (SchurLabel n d)

def full (D : Data) (n : ℕ) : Task := fourierTask D.R (D.F n) (fun _ => True)

def narrow (D : Data) (n w : ℕ) : Task :=
  fourierTask D.R (D.F n) (fun l => width l.2.1 ≤ w)

def short (D : Data) (n w : ℕ) : Task :=
  fourierTask D.R (D.F n) (fun l => height l.2.1 ≤ w)

def schur (D : Data) (n d : ℕ) : Task where
  wires := (D.S n d).wires
  valid u v := ∃ x : Word n d → ℂ, u = load (D.S n d).input x ∧
    v = load (D.S n d).output (fun l =>
      ∑ i, (schurEntry (D.R n) D.V l i : ℂ) * x i)

variable {D : Data} {n w d : ℕ} {p g e B ε : ℝ}

theorem all_width (l : Pairs n) : width l.2.1 ≤ n := by
  apply Finset.sup_le
  intro i _
  have := l.1.isLt
  have := i.2.isLt
  omega

theorem cap (h : (narrow D n (min w n)).has g e) :
    (narrow D n w).has g e := by
  obtain ⟨a,C,hg,h⟩ := h
  refine ⟨a,C,hg,?_⟩
  rintro u v ⟨x,hx,hu,hv⟩
  exact h u v ⟨x,fun l hl => hx l (fun h' => hl (le_min h' (all_width l))),hu,hv⟩

theorem unrestrict (h : (narrow D n n).has g e) :
    (full D n).has g e := by
  obtain ⟨a,C,hg,h⟩ := h
  refine ⟨a,C,hg,?_⟩
  rintro u v ⟨x,_,hu,hv⟩
  exact h u v ⟨x,fun l hl => (hl (all_width l)).elim,hu,hv⟩

theorem min_weight (p : ℝ) (n w : ℕ) :
    weight p n (min w n) = weight p n w := by
  unfold weight radius
  rw [Nat.cast_min, min_assoc, show min (n:ℝ) (Real.sqrt n) = _ from radius_full n]

def bits (d : ℕ) : ℕ := Nat.clog 2 d
def localError (n : ℕ) (ε p : ℝ) := tolerance p (Real.log (2*n/ε))

/-- These are the unresolved physical construction obligations. The segmentation
and induction themselves have already been proved for arbitrary reduction data. -/
structure Local (D : Data) (n : ℕ) (p ε B : ℝ) : Prop where
  nodes : Reduces (fun m v => (narrow D m v).has) n p B (localError n ε p)
  transpose : ∀ v g, 1 ≤ v → (narrow D n v).has g (ε/3) →
    (short D n v).has (g + n*B) (ε/3)
  decode : ∀ d g, 2 ≤ d → (short D n d).has g (ε/3) →
    (schur D n d).has (g + n*(bits d:ℝ)*B) ε

def Bounds (D : Data) (n d w : ℕ) (p ε K : ℝ) : Prop :=
  (full D n).both ((n:ℝ)^((2+p)/2)*K) ε ∧
  (narrow D n w).both (weight p n w * K) ε ∧
  (short D n w).both (weight p n w * K) ε ∧
  (schur D n d).both (((n:ℝ)*bits d + weight p n d) * K) ε

theorem width_bound (H : Local D n p ε B) (hp : 0 < p) (hb : 2 ≤ B)
    (hn : 2 ≤ n) (hw : 1 ≤ w) (he : 0 < ε) (he' : ε ≤ 1/10) :
    (narrow D n w).has (weight p n w * (16 * B ^ exponent p)) (ε/3) := by
  apply cap
  rw [← min_weight p n w]
  exact fourier_bound H.nodes hp hb hn (le_min hw (by omega)) (min_le_right _ _)
    he he' le_rfl

theorem paper_bounds (H : Local D n p ε B) (hp : 0 < p) (hb : 2 ≤ B)
    (hn : 2 ≤ n) (hd : 2 ≤ d) (hw : 1 ≤ w) (he : 0 < ε) (he' : ε ≤ 1/10) :
    Bounds D n d w p ε (17 * B ^ exponent p) := by
  have hb' : 1 ≤ B := by linarith
  have hB : B ≤ B ^ exponent p := Real.self_le_rpow_of_one_le hb'
    (by have ht : 0 < 10/p := by positivity
        unfold exponent
        linarith)
  have hb0 : 0 ≤ B := by linarith
  have hv : ∀ v : ℕ, 1 ≤ v → (short D n v).has
      (weight p n v * (17 * B ^ exponent p)) (ε/3) := by
    intro v hv
    apply mono (H.transpose v _ hv (width_bound H hp hb hn hv he he')) _ le_rfl
    have hw' := weight_lower hp (by omega : 1 ≤ n) hv
    have ht := mul_le_mul hw' hB hb0 (le_trans (by positivity) hw')
    linarith
  have hn' : 1 ≤ n := by omega
  refine ⟨reverse ?_, reverse ?_, reverse ?_, reverse ?_⟩
  · have hf := unrestrict (width_bound H hp hb hn hn' he he')
    rw [weight_full hp] at hf
    exact mono hf (mul_le_mul_of_nonneg_left
      (by linarith : 16 * B ^ exponent p ≤ 17 * B ^ exponent p) (by positivity)) (by linarith)
  · exact mono (width_bound H hp hb hn hw he he')
      (mul_le_mul_of_nonneg_left (by linarith)
        (le_trans (by positivity) (weight_lower hp hn' hw))) (by linarith)
  · exact mono (hv w hw) le_rfl (by linarith)
  · apply mono (H.decode d _ hd (hv d (by omega))) _ le_rfl
    have hm := mul_le_mul_of_nonneg_left (show B ≤ 17 * B ^ exponent p by linarith)
      (show 0 ≤ (n:ℝ) * bits d by positivity)
    linarith

/-- A precise per-instance target for the exponents in Theorem 1.1.
The statement of classical uniform generation is a further obligation. -/
def GateTheorem (D : Data) (τ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n d w : ℕ, ∀ ε : ℝ,
    2 ≤ n → 2 ≤ d → 1 ≤ w → 0 < ε → ε ≤ 1/10 →
      Bounds D n d w (τ-2) ε (C * Real.log (2*n/ε) ^ c)

def LocalConstruction (D : Data) (τ : ℝ) : Prop :=
  ∀ v r : ℕ, 2 ≤ v → Rank.HasAlgorithm v r → (r:ℝ) < (v:ℝ)^τ →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ ε : ℝ, 2 ≤ n → 0 < ε → ε ≤ 1/10 →
      2 ≤ Real.log (2*n/ε) ^ c ∧ Local D n (τ-2) ε (Real.log (2*n/ε) ^ c)

theorem theorem_1_1_of_local {τ : ℝ} (hτ : Rank.omega < τ)
    (H : LocalConstruction D τ) : GateTheorem D τ := by
  obtain ⟨v,r,hv,ha,hr⟩ := Rank.exists_algorithm hτ
  obtain ⟨c,hc,L⟩ := H v r hv ha hr
  have hp : 0 < τ - 2 := by linarith [Rank.two_le_omega]
  refine ⟨17, c * exponent (τ-2), by norm_num, by unfold exponent; positivity, ?_⟩
  intro n d w ε hn hd hw he he'
  obtain ⟨hb,h⟩ := L n ε hn he he'
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (2*n/ε) :=
    Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  rw [Real.rpow_mul hl]
  exact paper_bounds h hp hb hn hd hw he he'

end FourierSchur.GateBounds

end
end

-- Schur Basis
section

/-!
Young orthogonal Fourier and Schur transforms in concrete tableau coordinates.
The two representation hypotheses concern the simple modules of the symmetric
group. The refinement hypothesis supplies the positive fixed vectors. There
is no Fourier inversion or Schur phase identity in these hypotheses.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace FourierSchur.SchurBasis
open Tableaux Matrix

variable {k d : ℕ} {s : Shape k} (R : YoungSystem k)

/-- Young orthogonal representations interpreted on complex amplitudes. -/
def action : Coset.Orthogonal k (SYT (k := k)) where
  ρ s g i j := R.rho s g i j
  mul := by
    intro s g h i j
    simp [map_mul, Matrix.mul_apply]
  transpose := by
    intro s g i j
    rw [R.inverse]
  real := by
    intro s g i j
    exact Complex.conj_ofReal _

def Irreps : Prop :=
  (∀ a, (Orthogonality.rep (Orthogonality.complexify R.rho a)).IsIrreducible) ∧
  ∀ a b, a ≠ b →
    ¬ Nonempty ((Orthogonality.rep (Orthogonality.complexify R.rho a)).Equiv
      (Orthogonality.rep (Orthogonality.complexify R.rho b)))

/-- Either the classification by simple modules or the degree-sum identity
suffices for inversion. The second route only uses a finite dimension count. -/
def Complete : Prop :=
  Orthogonality.Exhaustive (Orthogonality.complexify R.rho) ∨
    Fintype.card (FourierLabel k) = Fintype.card (Perm k)

theorem complete_of_degrees
    (h : (∑ a : Shape k, Fintype.card (SYT a) ^ 2) = Fintype.card (Perm k)) :
    Complete R := by
  right
  simpa only [FourierLabel, Fintype.card_sigma, Fintype.card_prod, sq] using h

theorem orthogonal_family (h : Irreps R) :
    Orthogonality.OrthogonalFamily (Orthogonality.complexify R.rho) := by
  refine Orthogonality.complexify_orthogonal _ ?_ h.1 h.2
  intro a g
  ext i j
  exact R.inverse a g i j

theorem qft_matrix : fourier R = Orthogonality.realQft R.rho := by
  ext l g
  simp [fourier, Orthogonality.realQft, Perm, Fintype.card_perm]

theorem qft_orthogonal (h : Irreps R) (hc : Complete R) :
    fourier R * (fourier R)ᵀ = 1 ∧ (fourier R)ᵀ * fourier R = 1 := by
  rw [qft_matrix]
  have hr := Orthogonality.realQft_rows R.rho (orthogonal_family R h)
  refine ⟨hr, ?_⟩
  rcases hc with hc|hc
  · exact Orthogonality.realQft_columns _ (orthogonal_family R h) hc
  · exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hc).some).mp hr

theorem inversion (h : Irreps R) (hc : Complete R) (x : Perm k → ℂ) :
    (Orthogonality.qft (Orthogonality.complexify R.rho))ᴴ *ᵥ
      (Orthogonality.qft (Orthogonality.complexify R.rho) *ᵥ x) = x := by
  rcases hc with hc|hc
  · exact Orthogonality.qft_inversion _ (orthogonal_family R h) hc x
  · have hr := Orthogonality.qft_rows _ (orthogonal_family R h)
    have he := (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hc).some).mp hr
    rw [mulVec_mulVec, he, one_mulVec]

def pack (w : Coset.Spectrum (SYT (k := k))) (l : FourierLabel k) : ℂ :=
  w l.1 l.2.1 l.2.2

theorem pack_injective : Function.Injective (pack (k := k)) := by
  intro w z hw
  funext a i j
  exact congrFun hw ⟨a,i,j⟩

theorem qft_action (f : Perm k → ℂ) :
    pack (Coset.fourier (action R) f) =
      Orthogonality.qft (Orthogonality.complexify R.rho) *ᵥ f := by
  funext l
  change (Real.sqrt ((Fintype.card (SYT l.1) : ℝ) / Nat.factorial k) : ℂ) *
    (∑ g, (↑(R.rho l.1 g l.2.1 l.2.2) : ℂ) * f g) =
    ∑ g, (Real.sqrt ((Fintype.card (SYT l.1) : ℝ) / Fintype.card (Perm k)) : ℂ) *
      (↑(R.rho l.1 g l.2.1 l.2.2) : ℂ) * f g
  simp [Perm, Fintype.card_perm, Finset.mul_sum, mul_assoc]

theorem qft_bijective (h : Irreps R) (hc : Complete R) :
    Function.Bijective (Coset.fourier (action R)) := by
  constructor
  · intro x y he
    have hm := congrArg (pack (k := k)) he
    rw [qft_action, qft_action] at hm
    rw [← inversion R h hc x, hm, inversion R h hc]
  · intro y
    refine ⟨(Orthogonality.qft (Orthogonality.complexify R.rho))ᴴ *ᵥ pack y, ?_⟩
    apply pack_injective
    rw [qft_action, Orthogonality.inverse_qft_inversion _ (orthogonal_family R h)]

def μ (G : SSYT s d) : Coset.Sorted k (Fin d) :=
  ⟨letters G, Tuple.monotone_sort _⟩

def coeff {G : SSYT s d} (v : Positive R G) (T : SYT s) : ℂ := v.coeff T

theorem fixed {G : SSYT s d} (v : Positive R G) :
    Coset.Fixed (action R) (μ G) s (coeff R v) := by
  intro h i
  have e := congrArg Complex.ofReal (v.fixed h.val h.property i)
  simpa only [action, coeff, Complex.ofReal_sum, Complex.ofReal_mul] using e

/-- For each G,P the identity (2.6) determines one word vector on its orbit.
The Schur phase convention includes all signs and both tableau indices. -/
theorem phase (h : Irreps R) (hc : Complete R) {G : SSYT s d} (v : Positive R G)
    (P : SYT s) :
    ∃! ψ, Coset.fourier (action R) (Coset.J (μ G) ψ) =
      Coset.column s (coeff R v) P := by
  exact Coset.schur_preimage (action R) (qft_bijective R h hc) _ _ _ (fixed R v) _

/-! ### Algorithm 4.1 as a transform on complex amplitudes -/

variable (V : ∀ (s : Shape k) (G : SSYT s d), Positive R G)

/-- Keep both indices, and unprepare only the refinement index. -/
def decodeColumn (φ : Coset.Spectrum (SYT (k := k))) (l : SchurLabel k d) : ℂ :=
  ∑ T, coeff R (V l.1 l.2.1) T * φ l.1 T l.2.2

/-- Full transform in the normalized, positive refinement convention. -/
def schur (ψ : Word k d → ℂ) (l : SchurLabel k d) : ℂ :=
  decodeColumn R V (Coset.fourier (action R) (Coset.fullJ ψ (μ l.2.1))) l

theorem coeff_inner {G H : SSYT s d} (e : μ G = μ H) :
    (∑ T, coeff R (V s H) T * coeff R (V s G) T) = if H = G then 1 else 0 := by
  have he : letters H = letters G := congrArg Subtype.val e.symm
  have h := decode_positive R (V s) G H
  rw [decode, if_pos he] at h
  simpa only [coeff, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero] using congrArg Complex.ofReal h

def extend (m : Coset.Sorted k (Fin d)) (ψ : Coset.Orbit m → ℂ) (x : Word k d) : ℂ :=
  if hx : Coset.sort x = m then ψ ⟨x,hx⟩ else 0

theorem extend_block (m : Coset.Sorted k (Fin d)) (ψ : Coset.Orbit m → ℂ) :
    Coset.fullJ (extend m ψ) m = Coset.J m ψ := by
  have h : (fun x : Coset.Orbit m => extend m ψ x.val) = ψ := by
    funext x
    simp [extend, x.property]
  exact congrArg (Coset.J m) h

theorem extend_other {m n : Coset.Sorted k (Fin d)} (h : n ≠ m)
    (ψ : Coset.Orbit m → ℂ) : Coset.fullJ (extend m ψ) n = 0 := by
  funext g
  simp [Coset.fullJ, Coset.J, extend, (Coset.recover n g).property, h]

theorem schur_other {m : Coset.Sorted k (Fin d)} (ψ : Coset.Orbit m → ℂ)
    (l : SchurLabel k d) (hn : μ l.2.1 ≠ m) : schur R V (extend m ψ) l = 0 := by
  rw [schur, extend_other hn]
  simp [decodeColumn, Coset.fourier]

theorem decode_column (G : SSYT s d) (P : SYT s) (l : SchurLabel k d)
    (he : μ l.2.1 = μ G) :
    decodeColumn R V (Coset.column s (coeff R (V s G)) P) l =
      if l = ⟨s,G,P⟩ then 1 else 0 := by
  rcases l with ⟨a,H,Q⟩
  by_cases hs : a = s
  · subst a
    by_cases hq : Q = P
    · subst Q
      simpa [decodeColumn, Coset.column] using coeff_inner R V he.symm
    · simp [decodeColumn, Coset.column,hq]
  · have hn : (⟨a,H,Q⟩ : SchurLabel k d) ≠ ⟨s,G,P⟩ := fun h => hs (congrArg Sigma.fst h)
    rw [if_neg hn]
    simp [decodeColumn, Coset.column, hs]

/-- Equation (2.6) and both output indices of (4.1), including every other
content block. No assumption of a decoding map is needed. -/
theorem algorithm41 (h : Irreps R) (hc : Complete R) (G : SSYT s d) (P : SYT s) :
    ∃ ψ : Word k d → ℂ,
      Coset.fourier (action R) (Coset.fullJ ψ (μ G)) =
        Coset.column s (coeff R (V s G)) P ∧
      ∀ l : SchurLabel k d, schur R V ψ l = if l = ⟨s,G,P⟩ then 1 else 0 := by
  obtain ⟨ψ, hψ, _⟩ := phase R h hc (V s G) P
  refine ⟨extend (μ G) ψ, by rw [extend_block, hψ], ?_⟩
  intro l
  by_cases he : μ l.2.1 = μ G
  · rw [schur, he, extend_block, hψ, decode_column R V G P l he]
  · have hn : l ≠ ⟨s,G,P⟩ := fun e => he (by rw [e])
    rw [schur_other R V ψ l he, if_neg hn]

/-- Completeness of the refinement vectors inside the equal-letter fixed space. -/
def Separates : Prop :=
  ∀ (m : Coset.Sorted k (Fin d)) (a : Shape k) (v w : SYT a → ℂ),
    Coset.Fixed (action R) m a v → Coset.Fixed (action R) m a w →
    (∀ G : SSYT a d, μ G = m →
      ∑ T, coeff R (V a G) T * v T = ∑ T, coeff R (V a G) T * w T) → v = w

theorem height_support (hs : Separates R V) (ψ : Word k d → ℂ)
    (m : Coset.Sorted k (Fin d)) (a : Shape k) (ha : d < height a)
    (T P : SYT a) : Coset.fourier (action R) (Coset.fullJ ψ m) a T P = 0 := by
  refine Coset.height_support (action R) m (fun x => ψ x.val) a ?_ T P
  intro v hv
  refine hs m a v 0 hv ?_ ?_
  · intro g i
    simp
  · intro G
    exact (ha.not_ge (height_le G)).elim

theorem injective (h : Irreps R) (hc : Complete R) (hs : Separates R V) :
    Function.Injective (schur R V) := by
  intro x y he
  have hJ : ∀ m : Coset.Sorted k (Fin d), Coset.fullJ x m = Coset.fullJ y m := by
    intro m
    apply (qft_bijective R h hc).injective
    funext a T P
    refine congrFun (hs m a _ _
      (Coset.first_index (action R) m (fun z => x z.val) a P)
      (Coset.first_index (action R) m (fun z => y z.val) a P) ?_) T
    intro G hG
    subst m
    exact congrFun he (⟨a,G,P⟩ : SchurLabel k d)
  funext z
  let m := Coset.sort z
  have hm := congrArg (Coset.adj m) (hJ m)
  rw [Coset.fullJ, Coset.fullJ, Coset.adj_J, Coset.adj_J] at hm
  exact congrFun hm ⟨z,rfl⟩

def schurLinear : (Word k d → ℂ) →ₗ[ℂ] (SchurLabel k d → ℂ) where
  toFun := schur R V
  map_add' := by
    intro x y
    funext l
    simp only [schur, decodeColumn, Coset.fourier, Coset.fullJ, Coset.J, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    funext l
    simp only [schur, decodeColumn, Coset.fourier, Coset.fullJ, Coset.J, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun g _ => ?_
    ac_rfl

theorem surjective (h : Irreps R) (hc : Complete R) :
    Function.Surjective (schur R V) := by
  have hy : ∀ l : SchurLabel k d, ∃ x, ∀ m, schur R V x m = if m = l then 1 else 0 := by
    intro l
    obtain ⟨x,_,hx⟩ := algorithm41 R V h hc l.2.1 l.2.2
    exact ⟨x,hx⟩
  choose x hx using hy
  intro y
  refine ⟨∑ l, y l • x l, ?_⟩
  change schurLinear R V (∑ l, y l • x l) = y
  rw [map_sum]
  simp_rw [map_smul]
  funext m
  simp [Finset.sum_apply, schurLinear, hx]

/-- Exact inverse on arbitrary superpositions once the branching space
is known to be spanned by the refinement vectors. -/
def schurEquiv (h : Irreps R) (hc : Complete R) (hs : Separates R V) :
    (Word k d → ℂ) ≃ₗ[ℂ] (SchurLabel k d → ℂ) :=
  LinearEquiv.ofBijective (schurLinear R V) ⟨injective R V h hc hs, surjective R V h hc⟩

theorem fourier_ip (h : Irreps R) (hc : Complete R) (x y : Perm k → ℂ) :
    Coset.ip (pack (Coset.fourier (action R) x)) (pack (Coset.fourier (action R) y)) =
    Coset.ip x y := by
  rw [qft_action, qft_action]
  let Q := Orthogonality.qft (Orthogonality.complexify R.rho)
  change star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = star x ⬝ᵥ y
  rw [star_mulVec, ← dotProduct_mulVec, inversion R h hc]

theorem column_ip (G : SSYT s d) (P : SYT s) (w : Coset.Spectrum (SYT (k := k))) :
    Coset.ip (pack (Coset.column s (coeff R (V s G)) P)) (pack w) =
      decodeColumn R V w ⟨s,G,P⟩ := by
  rw [Coset.ip, Fintype.sum_sigma, Finset.sum_eq_single s]
  · rw [Fintype.sum_prod_type]
    simp [pack, Coset.column, decodeColumn, coeff, apply_ite (starRingEnd ℂ)]
  · intro a _ he
    simp [pack, Coset.column, he]
  · simp

def schurBasis (h : Irreps R) (hc : Complete R) (l : SchurLabel k d) : Word k d → ℂ :=
  extend (μ l.2.1) (phase R h hc (V l.1 l.2.1) l.2.2).exists.choose

theorem schurBasis_formula (h : Irreps R) (hc : Complete R) (l : SchurLabel k d) :
    Coset.fourier (action R) (Coset.fullJ (schurBasis R V h hc l) (μ l.2.1)) =
      Coset.column l.1 (coeff R (V l.1 l.2.1)) l.2.2 := by
  rw [schurBasis, extend_block]
  exact (phase R h hc _ _).exists.choose_spec

theorem schur_entry (h : Irreps R) (hc : Complete R) (l : SchurLabel k d) (x : Word k d → ℂ) :
    Coset.ip (schurBasis R V h hc l) x = schur R V x l := by
  rw [← Coset.fullJ_inner, Finset.sum_eq_single (μ l.2.1)]
  · rw [← fourier_ip R h hc, schurBasis_formula, column_ip]
    rfl
  · intro m _ he
    rw [schurBasis, extend_other he]
    simp [Coset.ip]
  · simp

theorem schur_orthonormal (h : Irreps R) (hc : Complete R) (l r : SchurLabel k d) :
    Coset.ip (schurBasis R V h hc l) (schurBasis R V h hc r) = if l = r then 1 else 0 := by
  rw [schur_entry]
  by_cases he : μ l.2.1 = μ r.2.1
  · rw [schur, he, schurBasis_formula, decode_column R V _ _ _ he]
  · have hn : l ≠ r := fun e => he (by rw [e])
    rw [schurBasis, schur_other R V _ l he, if_neg hn]

theorem schur_inverse (h : Irreps R) (hc : Complete R) (hs : Separates R V)
    (x : Word k d → ℂ) :
    ∑ l, schur R V x l • schurBasis R V h hc l = x := by
  apply injective R V h hc hs
  change schurLinear R V (∑ l, schur R V x l • schurBasis R V h hc l) = schur R V x
  rw [map_sum]
  simp_rw [map_smul]
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ m, schur R V x m * schur R V (schurBasis R V h hc m) l = _
  have he (m : SchurLabel k d) : schur R V (schurBasis R V h hc m) l =
      if l = m then 1 else 0 := by
    rw [← schur_entry R V h hc, schur_orthonormal]
  simp [he]

/-- Preservation of the full complex inner product, without measurement. -/
theorem schur_ip (h : Irreps R) (hc : Complete R) (hs : Separates R V)
    (x y : Word k d → ℂ) :
    Coset.ip (schur R V x) (schur R V y) = Coset.ip x y := by
  calc
    _ = ∑ l, conj (schur R V x l) * Coset.ip (schurBasis R V h hc l) y := by
      exact Finset.sum_congr rfl (fun l _ => congrArg (conj (schur R V x l) * ·)
        (schur_entry R V h hc l y).symm)
    _ = Coset.ip (∑ l, schur R V x l • schurBasis R V h hc l) y := by
      simp only [Coset.ip, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by rw [schur_inverse R V h hc hs]

end FourierSchur.SchurBasis

end
end

-- Young Irrep
section

/-! Irreducibility of the Young orthogonal representation by diagonal
content operators and connectivity under adjacent standard exchanges. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.YoungIrrep

open Tableaux Orthogonality
open scoped Matrix
variable {k : ℕ} {s t : Shape k} {i j : Fin k}

def colVal (T : SYT s) (i : Fin k) : ℤ := content (T.val.symm i)

theorem nonempty_syt (s : Shape k) : Nonempty (SYT s) := by
  let G : SSYT s k := ⟨row, fun _ _ h => h.1, fun _ _ _ h => h⟩
  exact ⟨standardize G⟩

theorem equal_cell (T : SYT s) (U : SYT t) (he : ∀ i, colVal T i = colVal U i)
    (i : Fin k) : (T.val.symm i).val = (U.val.symm i).val := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have step : ∀ {a b : Shape k} (P : SYT a) (Q : SYT b),
        (∀ j, j < i → (P.val.symm j).val = (Q.val.symm j).val) →
        (P.val.symm i).val ≤ (Q.val.symm i).val →
        (P.val.symm i).val = (Q.val.symm i).val := by
      intro a b P Q h hle
      by_contra hn
      let c : Cell b := ⟨_, b.property.2 hle (Q.val.symm i).property⟩
      have hl : c < Q.val.symm i := lt_of_le_of_ne (show c ≤ Q.val.symm i from hle) (fun h => hn (congrArg Subtype.val h))
      have hi := Q.property hl
      rw [Equiv.apply_symm_apply] at hi
      have hj := h (Q.val c) hi
      rw [Equiv.symm_apply_apply] at hj
      exact hi.ne (P.val.symm.injective (Subtype.ext hj))
    have hi := he i
    unfold colVal content at hi
    by_cases hr : row (T.val.symm i) ≤ row (U.val.symm i)
    · exact step T U ih ⟨hr, show col (T.val.symm i) ≤ col (U.val.symm i) by omega⟩
    · exact (step U T (fun j hj => (ih j hj).symm) ⟨le_of_not_ge hr,
        show col (U.val.symm i) ≤ col (T.val.symm i) by omega⟩).symm

theorem shape_unique (T : SYT s) (U : SYT t) (he : ∀ i, colVal T i = colVal U i) :
    s = t := by
  have sub : ∀ {a b : Shape k} (P : SYT a) (Q : SYT b), (∀ i, colVal P i = colVal Q i) →
      a.val ⊆ b.val := by
    intro a b P Q h x hx
    let c : Cell a := ⟨x,hx⟩
    have e := equal_cell P Q h (P.val c)
    rw [Equiv.symm_apply_apply] at e
    change c.val ∈ b.val
    rw [e]
    exact (Q.val.symm (P.val c)).property
  exact Subtype.ext (Finset.Subset.antisymm (sub T U he) (sub U T (fun i => (he i).symm)))

theorem tableau_unique (T U : SYT s) (he : ∀ i, colVal T i = colVal U i) : T = U := by
  have h : T.val.symm = U.val.symm := Equiv.ext fun i => Subtype.ext (equal_cell T U he i)
  exact Subtype.ext (congrArg Equiv.symm h)

theorem first_color (T : SYT s) (hi : i.val = 0) : colVal T i = 0 := by
  let o : Fin k := ⟨0,by omega⟩
  let a := T.val.symm i
  have hl : (o,o) ≤ a.val := ⟨Nat.zero_le _,Nat.zero_le _⟩
  let b : Cell s := ⟨(o,o),s.property.2 hl a.property⟩
  have hle : b ≤ a := hl
  have he := T.property.monotone hle
  change T.val b ≤ T.val (T.val.symm i) at he
  rw [Equiv.apply_symm_apply] at he
  have hb : b = T.val.symm i := T.val.injective (by rw [Equiv.apply_symm_apply]; omega)
  unfold colVal
  rw [← hb]
  simp [content,row,col,b]

/-- The graph on standard tableaux given by admissible adjacent swaps is connected. -/
theorem connected (p : SYT s → Prop) (hn : ∃ T, p T)
    (hc : ∀ T U : SYT s, ∀ i j : Fin k, i.val + 1 = j.val →
      U.val = T.val.trans (Equiv.swap i j) → p T → p U) (V : SYT s) : p V := by
  let f (T : SYT s) := toLex (fun i => V.val (T.val.symm i))
  obtain ⟨T,hT,hmin⟩ := (Finset.univ.filter p).exists_min_image f
    (by obtain ⟨W,hW⟩ := hn; exact ⟨W,by simp [hW]⟩)
  have hp := (Finset.mem_filter.mp hT).2
  have hinc : ∀ i j : Fin k, i.val + 1 = j.val →
      V.val (T.val.symm i) < V.val (T.val.symm j) := by
    intro i j hij
    by_contra! hh
    have hn' := (V.val.injective.comp T.val.symm.injective).ne (show j ≠ i by omega)
    have hlt := lt_of_le_of_ne hh hn'
    have hw : CanSwap T i j :=
      (canSwap_iff T hij).mpr (fun h => hlt.not_ge (V.property.monotone h))
    let U : SYT s := ⟨T.val.trans (Equiv.swap i j),hw⟩
    have hU : p U := hc T U i j hij rfl hp
    apply (hmin U (by simp [hU])).not_gt
    refine ⟨i, ?_, ?_⟩
    · intro l hl
      simp [f,U,Equiv.swap_apply_of_ne_of_ne (show l ≠ i by omega) (show l ≠ j by omega)]
    · simpa [f,U] using hlt
  have hm : StrictMono (fun i => V.val (T.val.symm i)) := by
    cases k with
    | zero => intro i; exact Fin.elim0 i
    | succ k => exact Fin.strictMono_iff_lt_succ.mpr (fun i => hinc i.castSucc i.succ rfl)
  have he : V = T := by
    apply Subtype.ext
    apply Equiv.ext
    intro c
    simpa using congrFun hm.eq_id (T.val c)
  exact he.symm ▸ hp

variable (R : YoungSystem k)

abbrev Y (s : Shape k) := rep (complexify R.rho s)

def D (i : Fin k) (v : SYT s → ℂ) (T : SYT s) := (colVal T i : ℂ) * v T

def e (T : SYT s) : SYT s → ℂ := fun U => if U = T then 1 else 0

theorem D_zero (hi : i.val = 0) (v : SYT s → ℂ) : D i v = 0 := by
  funext T
  simp [D, first_color T hi]

theorem D_e (i : Fin k) (T : SYT s) : D i (e T) = (colVal T i : ℂ) • e T := by
  funext U
  by_cases h : U = T <;> simp [D,e,h]

theorem adjacent_action (h : i.val + 1 = j.val) (v : SYT s → ℂ) (U : SYT s) :
    Y R s (Equiv.swap i j) v U = ∑ T, (generator s i j U T : ℂ) * v T := by
  change (∑ T, (R.rho s (Equiv.swap i j) U T : ℂ) * v T) = _
  rw [R.adjacent s i j h]

theorem jucys_entry (h : i.val + 1 = j.val) (U T : SYT s) :
    ((colVal U j : ℂ) - colVal T i) * (generator s i j U T : ℂ) = if U = T then 1 else 0 := by
  have ha : ((colVal T j : ℂ) - colVal T i) = ((axial T i j : ℝ) : ℂ) := by
    simp [colVal,axial]
  have hs (he : U.val = T.val.trans (Equiv.swap i j)) : colVal U j = colVal T i := by
    simp [colVal,he]
  by_cases he : U = T
  · subst U
    have hn' : T.val ≠ T.val.trans (Equiv.swap i j) := by
      intro h'
      have hh := axial_swap T T i j h'
      have hz := axial_ne_zero T h
      omega
    rw [ha]
    simp [generator,hn',axial_ne_zero T h]
  · by_cases hw : U.val = T.val.trans (Equiv.swap i j)
    · simp [hs hw, he]
    · simp [generator,he,hw]

theorem jucys (h : i.val + 1 = j.val) (v : SYT s → ℂ) :
    D j (Y R s (Equiv.swap i j) v) = Y R s (Equiv.swap i j) (D i v) + v := by
  funext U
  simp only [D, adjacent_action R h, Pi.add_apply, Finset.mul_sum]
  apply sub_eq_iff_eq_add'.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ T : SYT s, (if U = T then (1 : ℂ) else 0) * v T := by
      apply Finset.sum_congr rfl
      intro T _
      rw [← jucys_entry h]
      ring
    _ = v U := by simp

theorem jucys_step (h : i.val + 1 = j.val) (v : SYT s → ℂ) :
    D j v = Y R s (Equiv.swap i j) (D i (Y R s (Equiv.swap i j) v)) +
      Y R s (Equiv.swap i j) v := by
  have hm : Y R s (Equiv.swap i j) (Y R s (Equiv.swap i j) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, Equiv.swap_mul_self, map_one, Module.End.one_apply]
  simpa only [hm] using jucys R h (Y R s (Equiv.swap i j) v)

theorem D_induction (P : Fin k → Prop) (h0 : ∀ i, i.val = 0 → P i)
    (h1 : ∀ i j : Fin k, i.val + 1 = j.val → P i → P j) (i : Fin k) : P i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i.val = 0
    · exact h0 _ h
    let j : Fin k := ⟨i.val - 1,by omega⟩
    have hj : j.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
    exact h1 _ _ hj (ih _ (by omega))

theorem D_mem (W : Subrepresentation (Y R s)) (i : Fin k) :
    ∀ v, v ∈ W.toSubmodule → D i v ∈ W.toSubmodule := by
  induction i using D_induction with
  | h0 i hi => intro v _; rw [D_zero hi]; exact W.toSubmodule.zero_mem
  | h1 i j hij ih =>
    intro v hv
    rw [jucys_step R hij]
    exact W.toSubmodule.add_mem (W.apply_mem_toSubmodule _ (ih _ (W.apply_mem_toSubmodule _ hv)))
      (W.apply_mem_toSubmodule _ hv)

theorem D_intertwine (f : (Y R s).Equiv (Y R t)) (i : Fin k) :
    ∀ v, f (D i v) = D i (f v) := by
  have hf : ∀ g v, f (Y R s g v) = Y R t g (f v) :=
    Representation.IntertwiningMap.isIntertwining _ _ f.toIntertwiningMap
  induction i using D_induction with
  | h0 i hi => intro v; rw [D_zero hi, D_zero hi, map_zero]
  | h1 i j hij ih =>
    intro v
    rw [jucys_step R hij, jucys_step R hij (f v), map_add, hf, hf, ih, hf]

theorem inequivalent (hne : s ≠ t) : ¬ Nonempty ((Y R s).Equiv (Y R t)) := by
  rintro ⟨f⟩
  obtain ⟨T⟩ := nonempty_syt s
  have h : f (e T) ≠ 0 := by
    intro hz
    have he : e T = 0 := f.injective (hz.trans (map_zero f).symm)
    simpa [e] using congrFun he T
  obtain ⟨U,hu⟩ := Function.ne_iff.mp h
  change f (e T) U ≠ 0 at hu
  apply hne
  apply shape_unique T U
  intro i
  have hv := D_intertwine R f i (e T)
  rw [D_e, map_smul] at hv
  have hc : (colVal T i : ℂ) = (colVal U i : ℂ) := mul_right_cancel₀ hu (congrFun hv U)
  exact_mod_cast hc

theorem extract (W : Subrepresentation (Y R s)) (T : SYT s) (v : SYT s → ℂ)
    (hv : v ∈ W.toSubmodule) (hT : v T ≠ 0) : e T ∈ W.toSubmodule := by
  have filter : ∀ S : Finset (SYT s), ∃ u ∈ W.toSubmodule, u T ≠ 0 ∧
      ∀ U ∈ S, U ≠ T → u U = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨v,hv,hT,by simp⟩
    | @insert U S _ ih =>
      obtain ⟨u,hu,huT,hS⟩ := ih
      by_cases h : U = T
      · exact ⟨u,hu,huT,fun V hV hn => hS V ((Finset.mem_insert.mp hV).resolve_left
          (fun e => hn (e.trans h))) hn⟩
      have hn : ¬ ∀ i, colVal T i = colVal U i := fun h' => h (tableau_unique T U h').symm
      obtain ⟨i,hi⟩ := not_forall.mp hn
      let w := D i u - (colVal U i : ℂ) • u
      have hw (V) : w V = ((colVal V i : ℂ) - colVal U i) * u V := by
        simp [w,D,sub_mul]
      refine ⟨w,W.toSubmodule.sub_mem (D_mem R W i u hu) (W.toSubmodule.smul_mem _ hu),?_,?_⟩
      · rw [hw]
        exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hi)) huT
      · intro V hV hn
        rw [hw]
        rcases Finset.mem_insert.mp hV with rfl|h
        · simp
        · rw [hS _ h hn,mul_zero]
  obtain ⟨u,hu,hT,hU⟩ := filter Finset.univ
  have he : (u T)⁻¹ • u = e T := by
    funext U
    by_cases h : U = T
    · subst U; simp [e,hT]
    · simp [e,h,hU U (Finset.mem_univ _) h]
  exact he ▸ W.toSubmodule.smul_mem (u T)⁻¹ hu

theorem propagate (W : Subrepresentation (Y R s)) (T U : SYT s) (i j : Fin k)
    (h : i.val + 1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j))
    (hT : e T ∈ W.toSubmodule) : e U ∈ W.toSubmodule := by
  have hw : CanSwap T i j := by rw [CanSwap,← he]; exact U.property
  have ha := allowed_axial T h hw
  have hsq : 1 < (axial T i j : ℝ)^2 := by
    have hh : (1 : ℤ) < axial T i j ^ 2 := by rcases ha with hl|hr <;> nlinarith
    exact_mod_cast hh
  have hp : 0 < Real.sqrt (1 - ((axial T i j : ℝ)⁻¹)^2) := by
    rw [Real.sqrt_pos,sub_pos,inv_pow]
    exact inv_lt_one_of_one_lt₀ hsq
  have hn : U ≠ T := by
    intro e
    subst U
    have hh := axial_swap T T i j he
    omega
  apply extract R W U (Y R s (Equiv.swap i j) (e T)) (W.apply_mem_toSubmodule _ hT)
  rw [adjacent_action R h]
  simp [e,generator,hn,he]
  simpa only [inv_pow] using hp.ne'

theorem irreducible (s : Shape k) : (Y R s).IsIrreducible := by
  let := nonempty_syt s
  have hnt : (⊤ : Subrepresentation (Y R s)) ≠ ⊥ := by
    intro h
    exact top_ne_bot (α := Submodule ℂ (SYT s → ℂ)) (congrArg Subrepresentation.toSubmodule h)
  let : Nontrivial (Subrepresentation (Y R s)) := ⟨⊤,⊥,hnt⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hw
  have hw' : W.toSubmodule ≠ ⊥ := fun h => hw (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v,hv,hne⟩ := W.toSubmodule.ne_bot_iff.mp hw'
  obtain ⟨T,hT⟩ := Function.ne_iff.mp hne
  have he : ∀ U, e U ∈ W.toSubmodule :=
    connected _ ⟨T,extract R W T v hv hT⟩ (propagate R W)
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule = ⊤
  apply top_unique
  intro w _
  have hsum : (∑ T : SYT s, w T • e T) = w := by
    funext U
    simp [Finset.sum_apply,e]
  have hmem : (∑ T : SYT s, w T • e T) ∈ W.toSubmodule :=
    W.toSubmodule.sum_mem (fun T _ => W.toSubmodule.smul_mem _ (he T))
  rw [hsum] at hmem
  exact hmem

theorem young_family : OrthogonalFamily (complexify R.rho) := by
  refine complexify_orthogonal _ ?_ (irreducible R) (fun _ _ h => inequivalent R h)
  intro a g
  ext U T
  exact R.inverse a g U T

theorem young_qft_rows : fourier R * (fourier R)ᵀ = 1 := by
  have h : fourier R = realQft R.rho := by
    ext l g
    simp [fourier, realQft, Perm, Fintype.card_perm]
  rw [h, realQft_rows _ (young_family R)]

theorem young_qft_columns_of_card
    (h : Fintype.card (FourierLabel k) = Fintype.card (Perm k)) :
    (fourier R)ᵀ * fourier R = 1 := by
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp h).some).mp (young_qft_rows R)

end FourierSchur.YoungIrrep

end
end

-- Stabilizer
section

/-! # From adjacent exchanges to the entire word stabilizer

A descent of the inverse permutation must occur within a constant-letter
block of the sorted word. Multiplication on the left by the corresponding
adjacent swap strictly decreases the inversion count. This gives an induction
principle for the stabilizer and proves the full fixed-vector equation. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Stabilizer
open FourierSchur.Tableaux
open scoped Classical

variable {k d : ℕ} {s : Shape k}

def inversions (g : Perm k) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p => g p.1 < g p.2 ∧ p.2 < p.1

theorem mem_inversions {g : Perm k} {x y : Fin k} :
    (x,y) ∈ inversions g ↔ g x < g y ∧ y < x := by
  simp [inversions]

theorem decrease (g : Perm k) (i j : Fin k) (h : i.val + 1 = j.val)
    (hd : g⁻¹ j < g⁻¹ i) :
    inversions (Equiv.swap i j * g) ⊂ inversions g := by
  have hlt : i < j := by omega
  let z : Perm k := Equiv.swap i j * g
  have cancel (a : Fin k) : g a = Equiv.swap i j (z a) := by
    simp [z]
  constructor
  · rintro ⟨x,y⟩ he
    obtain ⟨hxy,hyx⟩ := mem_inversions.mp he
    refine mem_inversions.mpr ⟨?_, hyx⟩
    rw [cancel x, cancel y]
    apply adjacent_order h hxy
    rintro ⟨hx,hy⟩
    have gx : g x = j := by rw [cancel x, hx, Equiv.swap_apply_left]
    have gy : g y = i := by rw [cancel y, hy, Equiv.swap_apply_right]
    change g.symm j < g.symm i at hd
    rw [← gx, ← gy, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hd
    exact hyx.not_ge hd.le
  · intro hsub
    have he : (g⁻¹ i, g⁻¹ j) ∈ inversions g := mem_inversions.mpr ⟨by simpa using hlt, hd⟩
    have bad := (mem_inversions.mp (hsub he)).1
    have bad' : j < i := by simpa using bad
    exact hlt.not_ge bad'.le

/-- Induction on the generators of the sorted-word stabilizer. -/
theorem generated (m : Word k d) (hm : Monotone m) (P : Perm k → Prop)
    (one : P 1) (step : ∀ i j : Fin k, i.val + 1 = j.val → m i = m j →
      ∀ a : Perm k, P a → P (Equiv.swap i j * a))
    (g : Perm k) (hg : m ∘ (g⁻¹ : Perm k) = m) : P g := by
  suffices ∀ n : ℕ, ∀ a : Perm k, (inversions a).card = n →
      m ∘ (a⁻¹ : Perm k) = m → P a from this _ g rfl hg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha he
    by_cases mono : Monotone (a⁻¹ : Perm k)
    · have eq : (a⁻¹ : Perm k) = 1 := by
        apply Equiv.ext
        intro i
        exact congrFun (Tuple.unique_monotone (f := id) (σ := a⁻¹)
          (τ := Equiv.refl (Fin k)) mono monotone_id) i
      rw [inv_eq_one.mp eq]
      exact one
    obtain ⟨i,j,hij,hd⟩ := Connectivity.descent mono
    have hij' : m i = m j := by
      apply le_antisymm (hm (by omega))
      exact (congrFun he j).symm.trans_le ((hm hd.le).trans_eq (congrFun he i))
    let z : Perm k := Equiv.swap i j * a
    have hz : m ∘ (z⁻¹ : Perm k) = m := by
      funext l
      change m (a⁻¹ ((Equiv.swap i j)⁻¹ l)) = m l
      exact (congrFun he _).trans (congrFun (stabilizes_swap hij') l)
    have hdrop := Finset.card_lt_card (decrease a i j hij hd)
    have hP := step i j hij hij' z (ih _ (hdrop.trans_eq ha) z rfl hz)
    simpa [z, ← mul_assoc] using hP

/-- The adjacent (B.1) generator equations imply invariance under every
permutation fixing the sorted word, including the empty word. -/
theorem promote (R : YoungSystem k) (m : Word k d) (hm : Monotone m)
    (x : SYT s → ℝ)
    (hx : ∀ i j : Fin k, i.val + 1 = j.val → m i = m j →
      ∀ T, (∑ U, generator s i j T U * x U) = x T)
    (g : Perm k) (hg : m ∘ (g⁻¹ : Perm k) = m) (T : SYT s) :
    (∑ U, R.rho s g T U * x U) = x T := by
  refine generated m hm (fun a => ∀ Y, (∑ U, R.rho s a Y U * x U) = x Y)
    ?_ ?_ g hg T
  · intro Y
    simp [Matrix.one_apply]
  · intro i j hij he a ha Y
    rw [map_mul, R.adjacent s i j hij]
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ha]
    exact hx i j hij he Y

end FourierSchur.Stabilizer

end
end

-- Fixed Space
section

/-! The equal-letter fixed space, including the vanishing of columns
supported on non-semistandard markings. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux
namespace FourierSchur.FixedSpace

variable {k d : ℕ} {s : Shape k} {m : Word k d} {x y : SYT s → ℂ}

def Invariant (m : Word k d) (x : SYT s → ℂ) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → m i = m j → ∀ U : SYT s,
    (∑ T, x T * (generator s i j T U : ℂ)) = x U

theorem linear (hx : Invariant m x) (hy : Invariant m y) (a : ℂ) :
    Invariant m (fun T => x T - a * y T) := by
  intro i j hij hm U
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hx i j hij hm U, hy i j hij hm U]

theorem of_representation (R : YoungSystem k)
    (hx : ∀ h : Perm k, m ∘ (h⁻¹ : Perm k) = m →
      ∀ T, (∑ U, (R.rho s h T U : ℂ) * x U) = x T) : Invariant m x := by
  intro i j hij hm T
  have h := hx _ (stabilizes_swap hm) T
  rw [R.adjacent s i j hij] at h
  refine (Finset.sum_congr rfl fun U _ => ?_).trans h
  rw [generator_symmetric, mul_comm]

theorem from_positive {R : YoungSystem k} {G : SSYT s d} (v : Positive R G) :
    Invariant (letters G) (fun T => (v.coeff T : ℂ)) := by
  apply of_representation R
  intro h hh T
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
    congrArg Complex.ofReal (v.fixed h hh T)

theorem vertical_zero (hx : Invariant m x) (T : SYT s) {i j : Fin k}
    (h : i.val + 1 = j.val) (hm : m i = m j) (hb : ¬CanSwap T i j)
    (ha : axial T i j = -1) : x T = 0 := by
  have hi := hx i j h hm T
  simp [generator_blocked T h hb, ha, apply_ite Complex.ofReal, mul_ite] at hi
  linear_combination -hi / 2

theorem exchange_zero (hx : Invariant m x) (U T : SYT s) {i j : Fin k}
    (h : i.val + 1 = j.val) (hm : m i = m j)
    (hs : U.val = T.val.trans (Equiv.swap i j)) (hu : x U = 0) : x T = 0 := by
  have hiff : ∀ V : SYT s, V.val = T.val.trans (Equiv.swap i j) ↔ V = U := by
    intro V
    rw [← hs, Subtype.val_inj]
  have hf := hx i j h hm T
  simp [generator, hiff, mul_add, Finset.sum_add_distrib, hu, apply_ite Complex.ofReal, mul_ite] at hf
  have hc : CanSwap T i j := by rw [CanSwap, ← hs]; exact U.property
  have hh := allowed_axial T h hc
  have ha : axial T i j ≠ 1 := by omega
  have hne : (axial T i j : ℂ)⁻¹ ≠ 1 := inv_ne_one.mpr (by exact_mod_cast ha)
  by_contra hn
  exact hne (mul_left_cancel₀ hn (hf.trans (mul_one _).symm))

theorem letters_eq (hm : Monotone m) (G : SSYT s d) (T : SYT s)
    (he : m ∘ T.val = G.val) : letters G = m := by
  let f := G.val ∘ (enumerate s).symm
  let σ := T.val.symm.trans (enumerate s)
  have hs : f ∘ σ = m := by
    funext i
    simp [f,σ,← he]
  have h : Monotone (f ∘ σ) := by rw [hs]; exact hm
  exact (Tuple.unique_monotone (Tuple.monotone_sort f) h).trans hs

theorem propagate (hx : Invariant m x) (hm : Monotone m) (U T : SYT s)
    (h : m ∘ U.val = m ∘ T.val) : x U = 0 ↔ x T = 0 := by
  refine Connectivity.same_marking m hm (fun Z => x Z = 0) ?_ U T h
  intro X Y i j hij he hY
  exact ⟨exchange_zero hx X Y hij he (swap_back Y X i j hY),
    exchange_zero hx Y X hij he hY⟩

theorem detected (hx : Invariant m x) (hm : Monotone m) (T : SYT s)
    (ht : x T ≠ 0) : ∃ G : SSYT s d, letters G = m ∧ Refines G T := by
  have hmo := hm.comp T.property.monotone
  have hc : ∀ a b : Cell s, col a = col b → row a < row b → m (T.val a) < m (T.val b) := by
    intro a b he hr
    refine lt_of_le_of_ne (hmo (show a ≤ b from ⟨hr.le, he.le⟩)) ?_
    intro h
    obtain ⟨U,i,j,hU,hij,hij',hb,ha⟩ := Vertical.collision T hm a b he hr h
    exact ht ((propagate hx hm U T hU).mp (vertical_zero hx U hij hij' hb ha))
  let G : SSYT s d := ⟨m ∘ T.val, hmo, hc⟩
  have h := letters_eq hm G T rfl
  exact ⟨G,h,fun c => by rw [h]; rfl⟩

/-- The component on a refinement fibre is forced by one coefficient. -/
theorem fibre_zero {R : YoungSystem k} (hm : Monotone m) (hx : Invariant m x)
    (G : SSYT s d) (v : Positive R G) (he : letters G = m)
    (horth : (∑ T, (v.coeff T : ℂ) * x T) = 0)
    (T : SYT s) (ht : Refines G T) : x T = 0 := by
  subst m
  let a := x T / (v.coeff T : ℂ)
  have hn : (v.coeff T : ℂ) ≠ 0 := by exact_mod_cast (v.positive T ht).ne'
  have hw := linear hx (from_positive v) a
  have h0 : x T - a * (v.coeff T : ℂ) = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  have hs : (∑ U, (v.coeff U : ℂ) * x U) = a * ∑ U, (v.coeff U : ℂ)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hu : Refines G U
    · have hmark : letters G ∘ T.val = letters G ∘ U.val :=
        funext fun c => (ht c).trans (hu c).symm
      have heq : x U = a * (v.coeff U : ℂ) :=
        sub_eq_zero.mp ((propagate hw hm T U hmark).mp h0)
      rw [heq]
      ring
    · simp [v.support U hu]
  have hv : (∑ U, (v.coeff U : ℂ)^2) = 1 := by exact_mod_cast v.norm_sq
  rw [horth,hv,mul_one] at hs
  rw [← hs,zero_mul,sub_zero] at h0
  exact h0

theorem separates (R : YoungSystem k) (V : ∀ G : SSYT s d, Positive R G)
    (hm : Monotone m) (hx : Invariant m x) (hy : Invariant m y)
    (hh : ∀ G : SSYT s d, letters G = m →
      ∑ U, ((V G).coeff U : ℂ) * x U = ∑ U, ((V G).coeff U : ℂ) * y U) :
    x = y := by
  let z := fun U => x U - 1 * y U
  have hz : Invariant m z := linear hx hy 1
  funext T
  suffices z T = 0 by simpa [z,sub_eq_zero] using this
  by_contra ht
  obtain ⟨G,hG,hr⟩ := detected hz hm T ht
  exact ht (fibre_zero hm hz G (V G) hG
    (by simp only [z, one_mul, mul_sub, Finset.sum_sub_distrib, hh G hG, sub_self]) T hr)

end FourierSchur.FixedSpace

end
end

-- Young Form
section

/-! Lemma B.1 via the adjacent-transposition presentation. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.YoungForm
open Tableaux Matrix Orthogonality
variable {k : ℕ}

def simple (s : Shape k) (i : ℕ) : Matrix (SYT s) (SYT s) ℝ :=
  if h : i + 1 < k then generator s ⟨i,by omega⟩ ⟨i+1,h⟩ else 1

theorem simple_eq (s : Shape k) {i j : Fin k} (h : i.val + 1 = j.val) :
    simple s i.val = generator s i j := by
  rw [simple, dif_pos (show i.val + 1 < k by omega)]
  congr 1
  exact Fin.ext h

theorem relations (s : Shape k) : TypeA.Relations k (simple s) := by
  constructor
  · intro i hi
    rw [simple, dif_pos hi]
    exact generator_involution _ _ _ rfl
  · intro i j hij hj
    simp only [simple, dif_pos hj, dif_pos (show i + 1 < k by omega)]
    exact YoungRelations.generator_far s rfl rfl hij
  · intro i hi
    simp only [simple, dif_pos hi, dif_pos (show i + 1 < k by omega)]
    exact YoungRelations.generator_braid s rfl rfl

theorem exists_rep (s : Shape k) :
    ∃ ρ : Perm k →* Matrix (SYT s) (SYT s) ℝ,
      ∀ i j : Fin k, i.val + 1 = j.val → ρ (Equiv.swap i j) = generator s i j := by
  obtain ⟨ρ,hρ⟩ := TypeA.lift_exists (relations s)
  exact ⟨ρ, fun i j h => (hρ i j h).trans (simple_eq s h)⟩

theorem rep_inverse {s : Shape k} (ρ : Perm k →* Matrix (SYT s) (SYT s) ℝ)
    (hρ : ∀ i j : Fin k, i.val + 1 = j.val → ρ (Equiv.swap i j) = generator s i j)
    (g : Perm k) : ρ g⁻¹ = (ρ g)ᵀ := by
  refine TypeA.adjacent_induction (fun u : Perm k => ρ u⁻¹ = (ρ u)ᵀ) ?_ ?_ g
  · simp
  · intro i j h u hu
    have ht : generator s i j = (generator s i j)ᵀ := by
      ext X Y
      exact generator_symmetric s i j X Y
    have hinv : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.symm_swap _ _
    rw [_root_.mul_inv_rev, map_mul, map_mul, hinv, hu, Matrix.transpose_mul, hρ i j h]
    exact congrArg ((ρ u)ᵀ * ·) ht

/-- A simultaneous choice for every shape, including k = 0. -/
def young (k : ℕ) : YoungSystem k where
  rho s := (exists_rep s).choose
  inverse s g T U := congrArg (fun M : Matrix (SYT s) (SYT s) ℝ => M T U)
    (rep_inverse _ (exists_rep s).choose_spec g)
  adjacent s := (exists_rep s).choose_spec

theorem lemma_B_1 (k : ℕ) :
    ∃ ρ : ∀ a : Shape k, Perm k →* Matrix (SYT a) (SYT a) ℝ,
      (∀ a g, ρ a g⁻¹ = (ρ a g)ᵀ) ∧
      (∀ a (i j : Fin k), i.val + 1 = j.val → ρ a (Equiv.swap i j) = generator a i j) := by
  exact ⟨(young k).rho, fun a => rep_inverse _ ((young k).adjacent a), (young k).adjacent⟩

end FourierSchur.YoungForm

end
end

-- Identification
section

/-! From the local Young equations to the full coset decoder and its
physical input/output coefficient convention. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SchurBasis
namespace FourierSchur.Identification

variable {k d : ℕ} (R : YoungSystem k)
    (V : ∀ (s : Shape k) (G : SSYT s d), Positive R G)

theorem separation : Separates R V := by
  intro m s x y hx hy h
  apply FixedSpace.separates R (V s) m.property
  · exact FixedSpace.of_representation R (fun g hg => hx ⟨g,hg⟩)
  · exact FixedSpace.of_representation R (fun g hg => hy ⟨g,hg⟩)
  · exact fun G hG => h G (Subtype.ext hG)

theorem coset_coeff (m : Coset.Sorted k (Fin d)) (g : Perm k)
    (x : Word k d → ℂ) :
    (∑ i, (coset k d (m.val,g) i : ℂ) * x i) = Coset.fullJ x m g := by
  rw [Finset.sum_eq_single (Coset.recover m g).val]
  · have hs : sorted (Coset.recover m g).val = m.val :=
      congrArg Subtype.val (Coset.recover m g).property
    have he := (Coset.recover_eq (Coset.recover m g) g).mp rfl
    rw [coset, Matrix.of_apply, if_pos ⟨hs, he⟩, Complex.ofReal_inv]
    rfl
  · intro i _ hn
    have hi : ¬ (sorted i = m.val ∧ i ∘ (g⁻¹ : Perm k) = m.val) := by
      rintro ⟨hs,hm⟩
      have he : Coset.recover m g = ⟨i, Subtype.ext hs⟩ := (Coset.recover_eq _ _).mpr hm
      exact hn (congrArg Subtype.val he.symm)
    rw [coset, Matrix.of_apply, if_neg hi, Complex.ofReal_zero, zero_mul]
  · simp

theorem action_formula (x : Word k d → ℂ) (l : SchurLabel k d) :
    (∑ i, (GateBounds.schurEntry R (fun {_} => V _) l i : ℂ) * x i) =
      schur R V x l := by
  simp only [GateBounds.schurEntry, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, schur, decodeColumn]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.mul_sum]
  apply congrArg (fun z => ((V l.1 l.2.1).coeff T : ℂ) * z)
  rw [Finset.sum_comm, Coset.fourier, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.mul_sum]
  erw [coset_coeff (μ l.2.1) g x]
  simp only [fourier, Matrix.of_apply, Complex.ofReal_mul, mul_assoc]
  rfl

theorem schur_isometry (h : Irreps R) (hc : Complete R) (x y : Word k d → ℂ) :
    Coset.ip (schur R V x) (schur R V y) = Coset.ip x y :=
  schur_ip R V h hc (separation R V) x y

theorem schur_inversion (h : Irreps R) (hc : Complete R) (x : Word k d → ℂ) :
    ∑ l, schur R V x l • schurBasis R V h hc l = x :=
  schur_inverse R V h hc (separation R V) x

end FourierSchur.Identification

end
end

-- Positive
section

/-! Existence and uniqueness in the positive phase convention in (2.6). -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux
noncomputable section
namespace FourierSchur.PositiveRefinement

variable {k d : ℕ} {s : Shape k} (R : YoungSystem k) (G : SSYT s d)

theorem positive_exists : Nonempty (Positive R G) := by
  obtain ⟨x,hp,hs,hg⟩ := Strip.raw_exists G
  let a := Real.sqrt (∑ T, x T ^ 2)
  have hx : 0 < ∑ T, x T ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨standardize G, Finset.mem_univ _, pow_pos (hp _ (standardize_refines G)) 2⟩
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  refine ⟨⟨fun T => x T / a, fun T h => div_pos (hp T h) ha,
    fun T h => by rw [hs T h, zero_div], ?_, ?_⟩⟩
  · simp only [mul_pow, inv_pow, a, Real.sq_sqrt hx.le, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hx.ne']
  · intro g hg' T
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [Stabilizer.promote R (letters G) (Tuple.monotone_sort _) x hg g hg' T]

def canonical : Positive R G := Classical.choice (positive_exists R G)

theorem unique_coeff (u v : Positive R G) : u.coeff = v.coeff := by
  let T := standardize G
  have ht : Refines G T := standardize_refines G
  let a := u.coeff T / v.coeff T
  have ha : 0 < a := div_pos (u.positive T ht) (v.positive T ht)
  have h₀ : u.coeff T = a * v.coeff T :=
    (div_mul_cancel₀ _ (v.positive T ht).ne').symm
  have hall : ∀ U, u.coeff U = a * v.coeff U := by
    intro U
    by_cases hu : Refines G U
    · have hw := FixedSpace.linear (FixedSpace.from_positive u)
        (FixedSpace.from_positive v) (a:ℂ)
      have hm : Monotone (letters G) := Tuple.monotone_sort _
      have hm' : letters G ∘ T.val = letters G ∘ U.val :=
        funext fun c => (ht c).trans (hu c).symm
      have hz : (u.coeff T : ℂ) - a * v.coeff T = 0 := by rw [h₀]; simp
      have hh := sub_eq_zero.mp ((FixedSpace.propagate hw hm T U hm').mp hz)
      exact_mod_cast hh
    · rw [u.support U hu, v.support U hu, mul_zero]
  have hu := u.norm_sq
  simp_rw [hall, mul_pow, ← Finset.mul_sum, v.norm_sq, mul_one] at hu
  have h1 : a = 1 := by nlinarith
  funext U
  rw [hall, h1, one_mul]

end FourierSchur.PositiveRefinement

end
end

-- Schur Assembly
section

/-! Assemble the exact label-level statements from the independent Coxeter,
irreducibility, Fourier, coset and fixed-space arguments. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurAssembly
open scoped Classical Matrix
open Tableaux SchurBasis
variable {k d : ℕ} (R : YoungSystem k)

theorem irreps : Irreps R := by
  exact ⟨(YoungIrrep.young_family R).1, (YoungIrrep.young_family R).2.2⟩

/-- The height-d promise for Algorithm 4.1 follows from local invariance
and column strictness alone. No positive vector or completeness assumption
occurs in the result. -/
theorem support (ψ : Word k d → ℂ) (m : Coset.Sorted k (Fin d)) (a : Shape k)
    (ha : d < height a) (T P : SYT a) :
    Coset.fourier (action R) (Coset.fullJ ψ m) a T P = 0 := by
  let x := fun U : SYT a => Coset.fourier (action R) (Coset.fullJ ψ m) a U P
  have hx : FixedSpace.Invariant m.val x := by
    apply FixedSpace.of_representation R
    intro g hg U
    exact Coset.first_index (action R) m (fun z => ψ z.val) a P ⟨g,hg⟩ U
  by_contra hn
  obtain ⟨G,_,_⟩ := FixedSpace.detected hx m.property T hn
  exact ha.not_ge (height_le G)

/-- The actual Young matrices satisfy row orthonormality without a
classification or dimension assumption. -/
theorem young_rows (k : ℕ) :
    fourier (YoungForm.young k) * (fourier (YoungForm.young k))ᵀ = 1 := by
  exact YoungIrrep.young_qft_rows _

end FourierSchur.SchurAssembly

end
end

-- Young Complete
section

/-! A dimension proof for Young's family. Partition diagrams separate
conjugacy classes. Pushing the character orthogonality identity through
that indexing gives the degree sum without invoking classification. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.YoungComplete
open Tableaux Orthogonality

section Partitions

variable {k : ℕ}
def heightAt (m : Multiset ℕ) (i : ℕ) := m.countP (i < ·)

theorem ht_le (m : Multiset ℕ) (i : ℕ) : heightAt m i ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [heightAt]
  | @cons a m ih =>
    unfold heightAt at *
    rw [Multiset.countP_cons,Multiset.sum_cons]
    split <;> omega

theorem ht_anti (m : Multiset ℕ) {i j : ℕ} (h : i ≤ j) : heightAt m j ≤ heightAt m i := by
  induction m using Multiset.induction_on with
  | empty => simp [heightAt]
  | @cons a m ih =>
    unfold heightAt at *
    rw [Multiset.countP_cons,Multiset.countP_cons]
    split_ifs <;> omega

theorem sum_ht (m : Multiset ℕ) (h : m.sum ≤ k) :
    (∑ i : Fin k, heightAt m i.val) = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [heightAt]
  | @cons a m ih =>
    rw [Multiset.sum_cons] at h ⊢
    unfold heightAt at *
    simp only [Multiset.countP_cons,Finset.sum_add_distrib,ih (by omega)]
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (show a ≤ k by omega)]
    simp [add_comm]

theorem ht_count (m : Multiset ℕ) (i : ℕ) :
    heightAt m i = heightAt m (i+1) + m.count (i+1) := by
  induction m using Multiset.induction_on with
  | empty => simp [heightAt]
  | @cons a m ih =>
    unfold heightAt at *
    rw [Multiset.countP_cons,Multiset.countP_cons,Multiset.count_cons]
    split_ifs <;> omega

def cells (p : Nat.Partition k) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun c => c.2.val < heightAt p.parts c.1.val

theorem cells_card (p : Nat.Partition k) : (cells p).card = k := by
  rw [cells, Finset.card_filter, Fintype.sum_prod_type]
  refine Eq.trans (b := ∑ i : Fin k, heightAt p.parts i.val) ?_
    ((sum_ht p.parts p.parts_sum.le).trans p.parts_sum)
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [Finset.sum_boole,Fin.card_filter_val_lt,
    min_eq_right ((ht_le p.parts i.val).trans p.parts_sum.le)]
  simp

def diagram (p : Nat.Partition k) : Shape k :=
  ⟨cells p,cells_card p,by
    intro b a hab hb
    change b ∈ cells p at hb
    change a ∈ cells p
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hab.2
      (lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (ht_anti p.parts hab.1))⟩⟩

theorem diagram_injective : Function.Injective (diagram (k := k)) := by
  intro p q h
  have ht (i : ℕ) : heightAt p.parts i = heightAt q.parts i := by
    by_cases hi : i < k
    · have h₁ := (ht_le p.parts i).trans p.parts_sum.le
      have h₂ := (ht_le q.parts i).trans q.parts_sum.le
      have h' (a : ℕ) (ha : a < k) : a < heightAt p.parts i ↔ a < heightAt q.parts i := by
        have he : ((⟨i,hi⟩,⟨a,ha⟩) : Fin k × Fin k) ∈ (diagram p).val ↔
            ((⟨i,hi⟩,⟨a,ha⟩) : Fin k × Fin k) ∈ (diagram q).val := by rw [h]
        simpa [diagram,cells] using he
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hlt
      · exact lt_irrefl _ ((h' _ (hlt.trans_le h₂)).mpr hlt)
      · exact lt_irrefl _ ((h' _ (hlt.trans_le h₁)).mp hlt)
    · have hz (r : Nat.Partition k) : heightAt r.parts i = 0 := by
        exact Multiset.countP_eq_zero.mpr fun _ hm => not_lt.mpr
          ((Nat.Partition.le_of_mem_parts hm).trans (le_of_not_gt hi))
      rw [hz,hz]
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro i
  cases i with
  | zero =>
    have hz (r : Nat.Partition k) : r.parts.count 0 = 0 := by
      exact Multiset.count_eq_zero.mpr fun hm => (lt_irrefl 0) (r.parts_pos hm)
    rw [hz,hz]
  | succ i =>
    have hp := ht_count p.parts i
    rw [ht,ht (i+1),ht_count q.parts i] at hp
    exact Nat.add_left_cancel hp.symm

def classIdx (g : Perm k) : Shape k :=
  diagram ⟨g.partition.parts, g.partition.parts_pos,
    g.partition.parts_sum.trans (Fintype.card_fin k)⟩

theorem classIdx_inj {g h : Perm k} (he : classIdx g = classIdx h) : IsConj g h := by
  apply Equiv.Perm.partition_eq_of_isConj.mpr
  let toK (u : Perm k) : Nat.Partition k :=
    ⟨u.partition.parts, u.partition.parts_pos, u.partition.parts_sum.trans (Fintype.card_fin k)⟩
  change diagram (toK g) = diagram (toK h) at he
  have hh := diagram_injective he
  exact Nat.Partition.ext (congrArg (fun p : Nat.Partition k => p.parts) hh)

end Partitions

section Table

variable {k : ℕ}
    (ρ : ∀ s : Shape k, Perm k →* Matrix (SYT s) (SYT s) ℂ)

def A : Matrix (Shape k) (Perm k) ℂ := Matrix.of fun s g =>
  (Fintype.card (Perm k) : ℂ)⁻¹ * Matrix.trace (ρ s g)

def B : Matrix (Perm k) (Shape k) ℂ := Matrix.of fun g s =>
  star (Matrix.trace (ρ s g))

theorem trace_sum (a b : Shape k) :
    (A ρ * B ρ) a b =
      ∑ i : SYT a, ∑ j : SYT b, (Fintype.card (Perm k) : ℂ)⁻¹ *
        ∑ g, ρ a g i i * star (ρ b g j j) := by
  rw [Matrix.mul_apply]
  have hh (g : Perm k) : A ρ a g * B ρ g b =
      ∑ i : SYT a, ∑ j : SYT b, (Fintype.card (Perm k) : ℂ)⁻¹ *
          (ρ a g i i * star (ρ b g j j)) := by
    simp only [A,B,Matrix.of_apply,Matrix.trace,Matrix.diag_apply,star_sum,
      mul_assoc,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem trace_right (h : OrthogonalFamily ρ) (hn : ∀ a : Shape k, Nonempty (SYT a)) :
    A ρ * B ρ = 1 := by
  ext a b
  rw [trace_sum,Matrix.one_apply]
  simp_rw [schur_orthogonality ρ h]
  by_cases he : a = b
  · subst b
    let := hn a
    have hne : (Fintype.card (SYT a) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Fintype.card_ne_zero (α := SYT a))
    simp [← Finset.sum_div,hne]
  · have hh (i : SYT a) (j : SYT b) : (Sigma.mk a (i,i) : Label (SYT (k := k))) ≠ ⟨b,j,j⟩ :=
      fun e => he (congrArg Sigma.fst e)
    simp [hh,he]

def D (k : ℕ) : Matrix (Perm k) (Shape k) ℂ :=
  Matrix.of fun g a => if classIdx g = a then 1 else 0

def C : Matrix (Shape k) (Shape k) ℂ :=
  Matrix.of fun a b => B ρ (Function.invFun classIdx a) b

theorem trace_factors : B ρ = D k * C ρ := by
  ext g a
  simp only [Matrix.mul_apply, D, C, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have he : classIdx (Function.invFun classIdx (classIdx g)) = classIdx g :=
    Function.invFun_eq ⟨g,rfl⟩
  obtain ⟨c,hc⟩ := isConj_iff.mp (classIdx_inj he.symm)
  rw [← hc]
  simp only [B,Matrix.of_apply,map_mul]
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]

theorem trace_projection (h : OrthogonalFamily ρ) (hn : ∀ a : Shape k, Nonempty (SYT a)) :
    B ρ * A ρ * D k = D k := by
  have hr := trace_right ρ h hn
  rw [trace_factors, ← Matrix.mul_assoc] at hr
  rw [trace_factors, Matrix.mul_assoc, Matrix.mul_assoc,
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hr, Matrix.mul_one]

theorem class_one (g : Perm k) : classIdx g = classIdx 1 ↔ g = 1 := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := isConj_iff.mp (classIdx_inj h.symm)
    simpa using hc.symm
  · exact congrArg classIdx

theorem degree_sum (h : OrthogonalFamily ρ) (hn : ∀ a : Shape k, Nonempty (SYT a)) :
    (∑ a : Shape k, Fintype.card (SYT a) ^ 2) = Fintype.card (Perm k) := by
  have hm := congrFun (congrFun (trace_projection ρ h hn) 1) (classIdx 1)
  rw [Matrix.mul_apply] at hm
  simp only [D,Matrix.of_apply,class_one,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at hm
  rw [Matrix.mul_apply] at hm
  simp only [A,B,Matrix.of_apply,map_one,Matrix.trace_one,star_natCast] at hm
  have he : (Fintype.card (Perm k) : ℂ)⁻¹ *
      (∑ a : Shape k, (Fintype.card (SYT a) : ℂ)^2) = 1 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hm
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hnz : (Fintype.card (Perm k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he' := congrArg ((Fintype.card (Perm k) : ℂ) * ·) he
  rw [← mul_assoc,mul_inv_cancel₀ hnz,one_mul,mul_one] at he'
  exact_mod_cast he'

end Table

section Young
variable {k : ℕ} (R : YoungSystem k)

theorem label_count (k : ℕ) :
    Fintype.card (FourierLabel k) = Fintype.card (Perm k) := by
  simpa only [FourierLabel,Fintype.card_sigma,Fintype.card_prod,sq] using
    degree_sum _ (YoungIrrep.young_family (YoungForm.young k)) YoungIrrep.nonempty_syt

theorem young_unitary : fourier R * (fourier R)ᵀ = 1 ∧ (fourier R)ᵀ * fourier R = 1 := by
  exact ⟨YoungIrrep.young_qft_rows R,YoungIrrep.young_qft_columns_of_card R (label_count k)⟩

theorem young_gram :
    qft (complexify R.rho) * (qft (complexify R.rho))ᴴ = 1 ∧
    (qft (complexify R.rho))ᴴ * qft (complexify R.rho) = 1 := by
  have hr := qft_rows _ (YoungIrrep.young_family R)
  exact ⟨hr,(Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp (label_count k)).some).mp hr⟩

theorem young_inverse (x : Perm k → ℂ) :
    (qft (complexify R.rho))ᴴ *ᵥ (qft (complexify R.rho) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec,(young_gram R).2,Matrix.one_mulVec]

theorem coherent_gram {m : ℕ} (S : ∀ i : Fin (m+1), YoungSystem i.val) :
    let Q := Matrix.blockDiagonal' (fun i => qft (complexify (S i).rho))
    Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
  dsimp only
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  simp only [fun i => (young_gram (S i)).1,fun i => (young_gram (S i)).2]
  constructor <;> ext ⟨i,x⟩ ⟨j,y⟩ <;> by_cases h : i = j
  · subst j; simp [Matrix.one_apply]
  · simp [Matrix.blockDiagonal'_apply', h]
  · subst j; simp [Matrix.one_apply]
  · simp [Matrix.blockDiagonal'_apply', h]

theorem concrete_gram (k : ℕ) :
    let Q := qft (complexify (YoungForm.young k).rho)
    Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
  exact (young_gram (YoungForm.young k)).symm

end Young
end FourierSchur.YoungComplete

end
end

-- Canonical
section

/-! Exact realization of (2.3)–(2.6). All representations and
positive refinements in this file are constructed. -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SchurBasis
noncomputable section
namespace FourierSchur.Canonical
variable {k d : ℕ}

def vectors (s : Shape k) (G : SSYT s d) : Positive (YoungForm.young k) G :=
  PositiveRefinement.canonical _ G

theorem complete (k : ℕ) : Complete (YoungForm.young k) :=
  Or.inr (YoungComplete.label_count k)

def transform (x : Word k d → ℂ) : SchurLabel k d → ℂ :=
  schur (YoungForm.young k) vectors x

def basis (l : SchurLabel k d) : Word k d → ℂ :=
  schurBasis (YoungForm.young k) vectors (SchurAssembly.irreps _) (complete k) l

theorem phase_convention (l : SchurLabel k d) :
    Coset.fourier (action (YoungForm.young k)) (Coset.fullJ (basis l) (μ l.2.1)) =
      Coset.column l.1 (coeff _ (vectors l.1 l.2.1)) l.2.2 :=
  schurBasis_formula (YoungForm.young k) vectors (SchurAssembly.irreps _) (complete k) l

theorem orthonormal (l r : SchurLabel k d) :
    Coset.ip (basis l) (basis r) = if l = r then 1 else 0 :=
  schur_orthonormal (YoungForm.young k) vectors (SchurAssembly.irreps _) (complete k) l r

theorem decode (l r : SchurLabel k d) :
    transform (basis l) r = if r = l then 1 else 0 := by
  exact (schur_entry (YoungForm.young k) vectors (SchurAssembly.irreps _)
    (complete k) r (basis l)).symm.trans (orthonormal r l)

theorem inversion (x : Word k d → ℂ) : ∑ l, transform x l • basis l = x :=
  Identification.schur_inversion (YoungForm.young k) vectors (SchurAssembly.irreps _)
    (complete k) x

theorem inner (x y : Word k d → ℂ) :
    Coset.ip (transform x) (transform y) = Coset.ip x y :=
  Identification.schur_isometry (YoungForm.young k) vectors (SchurAssembly.irreps _)
    (complete k) x y

theorem coefficients (x : Word k d → ℂ) (l : SchurLabel k d) :
    (∑ i, (GateBounds.schurEntry (YoungForm.young k) (fun {_} => vectors _) l i : ℂ) * x i) =
      transform x l :=
  Identification.action_formula (YoungForm.young k) vectors x l

theorem schur_bijective :
    Function.Bijective (transform (k := k) (d := d)) :=
  ⟨SchurBasis.injective _ vectors (SchurAssembly.irreps _) (complete k)
      (Identification.separation _ _),
    SchurBasis.surjective _ vectors (SchurAssembly.irreps _) (complete k)⟩

end FourierSchur.Canonical

end
end
