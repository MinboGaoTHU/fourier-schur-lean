import FourierSchur.Foundations.GateBounds
import FourierSchur.Foundations.Interpolation
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Foundations.Encodings
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import FourierSchur.Foundations.PulseOperations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall
import FourierSchur.Interactions.CollectiveOperators
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow
import FourierSchur.MatrixMultiplication.RationalRank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

-- Strip Rows
section

/-!
The row formula (B.3) at any refinement step. We use the actual prefix
of T and the actual letter subdiagram of G. Both are padded to k rows.
The current row is indexed from zero, so differences of row numbers
agree with the one-based convention in (B.3).
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace FourierSchur.StripRows
open Tableaux

variable {k d : ℕ} {s : Shape k}

def remCells (G : SSYT s d) (T : SYT s) (i : Fin k) : Finset (Cell s) :=
  Finset.univ.filter fun c => i ≤ T.val c ∧ G.val c = letters G i

def localProb (G : SSYT s d) (T : SYT s) (i : Fin k) : ℝ :=
  ((remCells G T i).card : ℝ)⁻¹ * ∏ c ∈ (remCells G T i).erase (T.val.symm i),
    (1 + ((content c : ℝ) - (content (T.val.symm i) : ℝ))⁻¹)

/-- Row lengths on lower subsets of an ambient Young diagram. -/
def rowLen (D : Finset (Cell s)) (j : Fin k) : ℕ :=
  (D.filter fun c => row c = j).sup (fun c => (col c).val + 1)

def before (T : SYT s) (i : Fin k) : Fin k → ℕ := rowLen (path T i.val)
def after (G : SSYT s d) (i : Fin k) : Fin k → ℕ := rowLen (gt G ((letters G i).val + 1))

def rowProb (G : SSYT s d) (T : SYT s) (i : Fin k) : ℝ :=
  let α := before T i
  let ν := after G i
  let r := row (T.val.symm i)
  ((remCells G T i).card : ℝ)⁻¹ *
    ((∏ j, ((ν j : ℝ) - j.val - α r + r.val)) /
     ∏ j ∈ univ.erase r, ((α j : ℝ) - j.val - α r + r.val))

theorem rowLen_bound {D : Finset (Cell s)} {c : Cell s} (h : c ∈ D) :
    (col c).val < rowLen D (row c) := by
  exact Finset.le_sup (f := fun b : Cell s => (col b).val + 1)
    (mem_filter.mpr ⟨h,rfl⟩)

theorem row_exists {D : Finset (Cell s)} (hD : IsLowerSet (D : Set (Cell s)))
    (j : Fin k) (n : ℕ) (h : n < rowLen D j) :
    ∃ c ∈ D, row c = j ∧ (col c).val = n := by
  have hex : ∃ c ∈ D, row c = j ∧ n ≤ (col c).val := by
    by_contra! hv
    apply h.not_ge
    apply Finset.sup_le
    intro c hc
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hc
    exact hv c h₁ h₂
  obtain ⟨b,hb,rfl,hn⟩ := hex
  let l : Fin k := ⟨n,lt_of_le_of_lt hn (col b).isLt⟩
  have hl : (row b,l) ≤ b.val := ⟨le_rfl,hn⟩
  let c : Cell s := ⟨(row b,l),s.property.2 hl b.property⟩
  exact ⟨c,hD (show c ≤ b from hl) hb,rfl,rfl⟩

theorem row_mem {D : Finset (Cell s)} (hD : IsLowerSet (D : Set (Cell s))) (c : Cell s) :
    c ∈ D ↔ (col c).val < rowLen D (row c) := by
  refine ⟨rowLen_bound,?_⟩
  intro h
  obtain ⟨a,ha,hr,hc⟩ := row_exists hD _ _ h
  have he : a = c := Subtype.ext (Prod.ext hr (Fin.ext hc))
  exact he ▸ ha

theorem before_iff (T : SYT s) (i : Fin k) (c : Cell s) :
    (col c).val < before T i (row c) ↔ T.val c < i := by
  unfold before
  rw [← row_mem (path_lower T _)]
  simp [path]

theorem after_iff (G : SSYT s d) (i : Fin k) (c : Cell s) :
    (col c).val < after G i (row c) ↔ G.val c ≤ letters G i := by
  unfold after
  rw [← row_mem (gt_lower G _), gt_mem]
  exact Nat.lt_succ_iff

theorem rem_iff (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (c : Cell s) :
    c ∈ remCells G T i ↔
      before T i (row c) ≤ (col c).val ∧ (col c).val < after G i (row c) := by
  rw [← not_lt, before_iff, not_lt, after_iff, remCells, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,e.le⟩
  · rintro ⟨h,he⟩
    have hm : Monotone (letters G) := Tuple.monotone_sort _
    exact ⟨h, le_antisymm he ((hm h).trans_eq (ht c))⟩

theorem current_mem (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    T.val.symm i ∈ remCells G T i := by
  rw [remCells, mem_filter]
  rw [← ht (T.val.symm i), Equiv.apply_symm_apply]
  exact ⟨mem_univ _, le_rfl,rfl⟩

theorem current_col (T : SYT s) (i : Fin k) :
    (col (T.val.symm i)).val = before T i (row (T.val.symm i)) := by
  let c := T.val.symm i
  have hc : T.val c = i := T.val.apply_symm_apply _
  apply le_antisymm
  · by_contra! h
    let j : Fin k := ⟨before T i (row c),lt_trans h (col c).isLt⟩
    have hj : j < col c := h
    have hl : (row c,j) ≤ c.val := ⟨le_rfl,hj.le⟩
    let a : Cell s := ⟨(row c,j),s.property.2 hl c.property⟩
    have ha : a < c := lt_of_le_not_ge hl (fun he => hj.not_ge he.2)
    have hat := (T.property ha).trans_eq hc
    exact lt_irrefl _ ((before_iff T i a).mpr hat)
  · apply le_of_not_gt
    rw [before_iff, Equiv.apply_symm_apply]
    exact lt_irrefl _

theorem step_inclusion (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i j : Fin k) :
    before T i j ≤ after G i j := by
  apply Finset.sup_le
  intro c hc
  obtain ⟨h,rfl⟩ := mem_filter.mp hc
  apply (after_iff G i c).mpr
  have hm : Monotone (letters G) := Tuple.monotone_sort _
  rw [← ht]
  exact hm ((before_iff T i c).mp (rowLen_bound h)).le

theorem step_interlacing (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i a b : Fin k)
    (hab : a < b) : after G i b ≤ before T i a := by
  apply Finset.sup_le
  intro c hc
  obtain ⟨h,hrow⟩ := mem_filter.mp hc
  have hab' : a < row c := hab.trans_eq hrow.symm
  have hl : (a,col c) ≤ c.val := ⟨hab'.le,le_rfl⟩
  let u : Cell s := ⟨(a,col c),s.property.2 hl c.property⟩
  have he : G.val c ≤ letters G i := (after_iff G i c).mp (rowLen_bound h)
  have hlt : G.val u < letters G i := (G.property.2 u c rfl hab').trans_le he
  have hm : Monotone (letters G) := Tuple.monotone_sort _
  have hti : T.val u < i := by
    by_contra! hge
    exact hlt.not_ge ((hm hge).trans_eq (ht u))
  exact (before_iff T i u).mpr hti

theorem step_available (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    before T i (row (T.val.symm i)) < after G i (row (T.val.symm i)) :=
  lt_of_le_of_lt ((rem_iff G T ht i _).mp (current_mem G T ht i)).1
    ((rem_iff G T ht i _).mp (current_mem G T ht i)).2

def start (T : SYT s) (i j : Fin k) : ℕ :=
  before T i j + if j = row (T.val.symm i) then 1 else 0

def rest (G : SSYT s d) (T : SYT s) (i : Fin k) : Finset (Cell s) :=
  (remCells G T i).erase (T.val.symm i)

theorem rest_iff (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (c : Cell s) :
    c ∈ rest G T i ↔ start T i (row c) ≤ (col c).val ∧ (col c).val < after G i (row c) := by
  rw [rest, mem_erase, rem_iff G T ht i c, start]
  split
  · rename_i he
    have hn : c = T.val.symm i ↔ (col c).val = before T i (row c) := by
      constructor
      · rintro rfl
        exact current_col T i
      · intro h
        have hc : (col c).val = (col (T.val.symm i)).val := by
          rw [current_col, ← he]
          exact h
        exact Subtype.ext (Prod.ext he (Fin.ext hc))
    rw [Ne, hn]
    omega
  · rename_i he
    have hn : c ≠ T.val.symm i := fun h => he (congrArg row h)
    simp [hn]

/-- Enumerate one row by consecutive offsets after the first cell is deleted. -/
theorem prod_row (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i j : Fin k)
    (f : Cell s → ℝ) (g : ℕ → ℝ)
    (he : ∀ c ∈ rest G T i, row c = j → f c = g ((col c).val - start T i j)) :
    (∏ c ∈ (rest G T i).filter (fun c => row c = j), f c) =
    ∏ n ∈ range (after G i j - start T i j), g n := by
  have hc (c : Cell s) (h : c ∈ (rest G T i).filter (fun c => row c = j)) :
      row c = j ∧ start T i j ≤ (col c).val ∧ (col c).val < after G i j := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨h₂,by rw [← h₂]; exact (rest_iff G T ht i c).mp h₁⟩
  refine Finset.prod_bij (fun c _ => (col c).val - start T i j) ?_ ?_ ?_ ?_
  · intro c h
    rw [mem_range]
    have := hc c h
    omega
  · intro a ha b hb heq
    obtain ⟨hra, hca,_⟩ := hc a ha
    obtain ⟨hrb, hcb,_⟩ := hc b hb
    have eq : (col a).val = (col b).val := by omega
    exact Subtype.ext (Prod.ext (hra.trans hrb.symm) (Fin.ext eq))
  · intro n hn
    rw [mem_range] at hn
    have hlen : start T i j + n < after G i j := by omega
    obtain ⟨c,_,hr,hcol⟩ := row_exists (gt_lower G _) j _ hlen
    refine ⟨c, mem_filter.mpr ⟨?_,hr⟩, by omega⟩
    rw [rest_iff G T ht i c, hr, hcol]
    exact ⟨Nat.le_add_right _ _, hlen⟩
  · intro c h
    exact he c (mem_filter.mp h).1 (mem_filter.mp h).2

def cellFactor (T : SYT s) (i : Fin k) (c : Cell s) : ℝ :=
  1 + ((content c : ℝ) - (content (T.val.symm i) : ℝ))⁻¹

def offset (T : SYT s) (i j : Fin k) : ℝ :=
  (before T i j : ℝ) - j.val - before T i (row (T.val.symm i)) + (row (T.val.symm i)).val

def lengths (G : SSYT s d) (T : SYT s) (i j : Fin k) : ℕ :=
  after G i j - before T i j

theorem row_factor (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i j : Fin k) :
    (∏ c ∈ (rest G T i).filter (fun c => row c = j), cellFactor T i c) =
    Refinement.rowFactor (offset T i) (lengths G T i) (row (T.val.symm i)) j := by
  have h := prod_row G T ht i j (cellFactor T i)
  rw [Refinement.rowFactor]
  split
  · rename_i he
    have hl : lengths G T i j - 1 = after G i j - start T i j := by
      rw [lengths, start, if_pos he, Nat.sub_sub]
    rw [hl]
    apply h
    intro c hc hr
    have hstart := ((rest_iff G T ht i c).mp hc).1
    rw [hr] at hstart
    rw [cellFactor, one_div, Nat.cast_sub hstart, start, if_pos he]
    simp only [content, hr, current_col, he]
    push_cast
    ring
  · rename_i he
    have hl : lengths G T i j = after G i j - start T i j := by
      rw [lengths, start, if_neg he, Nat.add_zero]
    rw [hl]
    apply h
    intro c hc hr
    have hstart := ((rest_iff G T ht i c).mp hc).1
    rw [hr] at hstart
    rw [cellFactor, one_div, Nat.cast_sub hstart, start, if_neg he, offset]
    simp only [content, hr, current_col]
    push_cast
    ring

/-- The exact squared coefficient of (B.3). -/
theorem row_formula (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    localProb G T i = rowProb G T i := by
  change ((remCells G T i).card : ℝ)⁻¹ * ∏ c ∈ rest G T i, cellFactor T i c = _
  rw [← Finset.prod_fiberwise _ row]
  simp_rw [row_factor G T ht i]
  exact congrArg (((remCells G T i).card : ℝ)⁻¹ * ·)
    (Refinement.strip_coefficient (before T i) (after G i) (row (T.val.symm i))
      (step_inclusion G T ht i) (step_interlacing G T ht i) (step_available G T ht i))

theorem amplitude_formula (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    Real.sqrt (localProb G T i) = Real.sqrt (rowProb G T i) :=
  congrArg Real.sqrt (row_formula G T ht i)

/-- The remaining strip is literally ν / α. -/
theorem remaining_shape (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    remCells G T i = gt G ((letters G i).val + 1) \ path T i.val := by
  ext c
  rw [rem_iff G T ht i, mem_sdiff, row_mem (gt_lower G _), row_mem (path_lower T _), not_lt]
  exact and_comm

theorem remaining_size (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    (remCells G T i).card = (gt G ((letters G i).val + 1)).card - i.val := by
  have hs : path T i.val ⊆ gt G ((letters G i).val + 1) := by
    intro c hc
    exact (row_mem (gt_lower G _) c).mpr ((rowLen_bound hc).trans_le (step_inclusion G T ht i _))
  rw [remaining_shape G T ht, card_sdiff_of_subset hs, path_size T _ i.isLt.le]

theorem localProb_pos (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    0 < localProb G T i := by
  have hp : 0 < (remCells G T i).card := card_pos.mpr ⟨_,current_mem G T ht i⟩
  unfold localProb
  refine mul_pos (inv_pos.mpr (by exact_mod_cast hp)) (prod_pos ?_)
  intro c hc
  obtain ⟨hne,hmem⟩ := mem_erase.mp hc
  obtain ⟨hle,hletter⟩ := (mem_filter.mp hmem).2
  have hlt : i < T.val c :=
    lt_of_le_of_ne hle (fun h => hne (by rw [h, Equiv.symm_apply_apply]))
  have hsep := Strip.strip_separation G T ht i (T.val c) hlt (hletter.symm.trans (ht c).symm)
  let x := (content c : ℝ) - (content (T.val.symm i) : ℝ)
  have hx : (axial T i (T.val c) : ℝ) = x := by
    simp [x, axial]
  change 0 < 1 + x⁻¹
  rcases hsep with h | h
  · have hpos : 0 < x := by
      rw [← hx]
      exact_mod_cast (show (0 : ℤ) < axial T i (T.val c) by omega)
    exact add_pos zero_lt_one (inv_pos.mpr hpos)
  · have hneg : x ≤ -2 := by rw [← hx]; exact_mod_cast h
    have hi : -1 < 1 / x := by
      rw [lt_div_iff_of_neg (by linarith : x < 0)]
      linarith
    rw [one_div] at hi
    linarith

def activeRows (G : SSYT s d) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => 0 < after G i j

theorem active_iff (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i j : Fin k) :
    j ∈ activeRows G i ↔ j.val < (activeRows G i).card := by
  have lower : ∀ a b, a ≤ b → b ∈ activeRows G i → a ∈ activeRows G i := by
    intro a b h hb
    rcases h.eq_or_lt with rfl|hl
    · exact hb
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hb).2.trans_le
      (step_interlacing G T ht i a b hl)).trans_le (step_inclusion G T ht i a)⟩
  constructor
  · intro hj
    have hs : Finset.Iic j ⊆ activeRows G i := fun a ha => lower a j (mem_Iic.mp ha) hj
    simpa using card_le_card hs
  · intro hj
    by_contra hh
    have hs : activeRows G i ⊆ Finset.Iio j := fun a ha =>
      mem_Iio.mpr (lt_of_not_ge fun h => hh (lower j a h ha))
    exact hj.not_ge (by simpa using card_le_card hs)

theorem ratio_erase (S : Finset (Fin k)) (r : Fin k) (hr : r ∈ S) (N D : Fin k → ℝ) :
    (∏ j ∈ S, N j) / (∏ j ∈ S.erase r, D j) =
    N r * ∏ j ∈ S.erase r, N j / D j := by
  rw [← mul_prod_erase S N hr, prod_div_distrib, mul_div_assoc]

/-- Remove every trailing zero row. The two products are over the first
ℓ(ν) rows by `active_iff`, and the integer m is |ν| − |α|. -/
theorem displayed_formula (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    let α := before T i
    let ν := after G i
    let r := row (T.val.symm i)
    let m := (gt G ((letters G i).val + 1)).card - i.val
    let S := activeRows G i
    Real.sqrt (localProb G T i) =
      Real.sqrt ((∏ j ∈ S, ((ν j : ℝ) - j.val - α r + r.val)) /
        ((m : ℝ) * ∏ j ∈ S.erase r, ((α j : ℝ) - j.val - α r + r.val))) := by
  intro α ν r m S
  let N := fun j : Fin k => (ν j : ℝ) - j.val - α r + r.val
  let D := fun j : Fin k => (α j : ℝ) - j.val - α r + r.val
  have hr : r ∈ S := mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (Nat.zero_le _) (step_available G T ht i)⟩
  have he : (∏ j ∈ S.erase r, N j / D j) = ∏ j ∈ univ.erase r, N j / D j := by
    apply prod_subset (erase_subset_erase r (subset_univ S))
    intro j hj hjs
    have hne := (mem_erase.mp hj).1
    have hnot : j ∉ S := fun h => hjs (mem_erase.mpr ⟨hne,h⟩)
    have hz : ν j = 0 := Nat.eq_zero_of_not_pos (fun h => hnot (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hz' : α j = 0 := Nat.eq_zero_of_le_zero ((step_inclusion G T ht i j).trans_eq hz)
    have hlt : r < j := by
      rcases lt_or_gt_of_ne hne with hjr | hjr
      · have h := step_interlacing G T ht i j r hjr
        exact ((mem_filter.mp hr).2.not_ge (h.trans_eq hz')).elim
      · exact hjr
    have hl : (r.val : ℝ) < j.val := by exact_mod_cast (show r.val < j.val from hlt)
    unfold N D
    rw [hz, hz', Nat.cast_zero, div_self]
    linarith [Nat.cast_nonneg (α := ℝ) (α r)]
  rw [row_formula G T ht]
  apply congrArg Real.sqrt
  unfold rowProb
  rw [remaining_size G T ht]
  change (m : ℝ)⁻¹ * ((∏ j, N j) / ∏ j ∈ univ.erase r, D j) =
    (∏ j ∈ S, N j) / ((m : ℝ) * ∏ j ∈ S.erase r, D j)
  rw [ratio_erase univ r (mem_univ _) N D, ← he, ← ratio_erase S r hr N D]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end FourierSchur.StripRows

end
end

-- Design Local Base
section

/-! # Lemma 7.3. Nearest-neighbour placement on the line -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignLocal
open Model
variable {b k a : ℕ}

def pins (b : ℕ) (i : Fin (b-1)) : Fin 2 ↪ Fin b where
  toFun j := ⟨i.val+j.val,by omega⟩
  inj' := by
    intro j l e
    have h : i.val+j.val = i.val+l.val := congrArg Fin.val e
    exact Fin.ext (Nat.add_left_cancel h)

def edge (b : ℕ) (i : Fin (b-1)) :
    Layout b 2 (layout_exists (pins b i)).choose :=
  (layout_exists (pins b i)).choose_spec.choose

theorem edge_apply (i : Fin (b-1)) (j : Fin 2) :
    edge b i (.inl j) = pins b i j :=
  (layout_exists (pins b i)).choose_spec.choose_spec j

theorem edge_val (i : Fin (b-1)) (j : Fin 2) :
    (edge b i (.inl j)).val = i.val+j.val := by
  rw [edge_apply]
  rfl

def extendHom (e : Layout b k a) : UnitaryOn k →* UnitaryOn b where
  toFun := extend e
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro ψ
    apply (split e).injective
    apply PiLp.ext
    intro r
    rw [extend_block]
    rfl
  map_mul' U V := by
    apply LinearIsometryEquiv.ext
    intro ψ
    apply (split e).injective
    apply PiLp.ext
    intro r
    change split e (extend e (U*V) ψ) r = split e (extend e U (extend e V ψ)) r
    rw [extend_block,extend_block,extend_block]
    rfl

def place (b : ℕ) (i : Fin (b-1)) : UnitaryOn 2 →* UnitaryOn b :=
  extendHom (edge b i)

theorem place_apply (i : Fin (b-1)) (U : UnitaryOn 2) :
    place b i U = extend (edge b i) U := rfl

theorem place_scalar (i : Fin (b-1)) (U V : UnitaryOn 2) (z : ℂ)
    (h : ∀ x, U x = z • V x) (ψ : Space b) :
    place b i U ψ = z • place b i V ψ := by
  rw [place_apply,place_apply]
  apply (split (edge b i)).injective
  rw [map_smul]
  apply PiLp.ext
  intro r
  rw [extend_block,PiLp.smul_apply,extend_block,h]

abbrev Letter (b : ℕ) := Fin (b-1) × UnitaryOn 2

def localGate (p : Letter b) : Gate b :=
  ⟨2,Or.inr rfl,_,edge b p.1,p.2⟩

theorem localGate_act (p : Letter b) : (localGate p).act = place b p.1 p.2 := rfl

def Adjacent (g : Gate b) : Prop :=
  ∃ i : Fin (b-1), ∃ U : UnitaryOn 2, g.act = place b i U

end FourierSchur.DesignLocal

end
end

-- Tensor Fiber
section

/-! # Section 8. One global shuffle implements all symmetric rows

Shuffle the sorted row labels, carry the data back by the inverse stable sort,
then invert a single shuffle of the paired symbols. Every possible stable
ordering gives the same amplitude because it differs by a row stabilizer. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorFiber
open Coset WithLp
open scoped Classical
variable {k a b c : ℕ}

def Fixed (m : Sorted k (Fin b)) (f : Word k (Fin a) → ℂ) : Prop :=
  ∀ g : Perm k, move g m.val = m.val → ∀ x, f (move g x) = f x

theorem transport {m : Sorted k (Fin b)} {f : Word k (Fin a) → ℂ} (hf : Fixed m f)
    (u v : Perm k) (w : Word k (Fin b))
    (hu : move u w = m.val) (hv : move v w = m.val) (x : Word k (Fin a)) :
    f (move u x) = f (move v x) := by
  have h : move (u*v⁻¹) m.val = m.val := by
    rw [← hv,move_mul,move_cancel,hu,hv]
  simpa only [move_mul,move_cancel] using hf _ h (move v x)

def lift (r : Fin c → Fin b) (p : Fin c → Fin a) (m : Sorted k (Fin b))
    (f : Word k (Fin a) → ℂ) (z : Word k (Fin c)) : ℂ :=
  if sort (r ∘ z) = m then amp (Orbit m) * f (move (sorter (r ∘ z)) (p ∘ z)) else 0

variable (r : Fin c → Fin b) (p : Fin c → Fin a)
  {m : Sorted k (Fin b)} {f : Word k (Fin a) → ℂ}

theorem invariant (hf : Fixed m f) (g : Perm k) (z : Word k (Fin c)) :
    lift r p m f (move g z) = lift r p m f z := by
  have hr : r ∘ move g z = move g (r ∘ z) := rfl
  have hp : p ∘ move g z = move g (p ∘ z) := rfl
  unfold lift
  rw [hr,hp,sort_move,← move_mul]
  by_cases hw : sort (r ∘ z) = m
  · rw [if_pos hw,if_pos hw]
    exact congrArg (amp (Orbit m) * ·) (transport hf _ _ (r ∘ z)
      (by rw [move_mul,sorter_spec,sort_move,hw]) (by rw [sorter_spec,hw]) _)
  · rw [if_neg hw,if_neg hw]

def compress (m : Sorted k (Fin b)) (f : Word k (Fin a) → ℂ) : State (Sorted k (Fin c)) :=
  toLp 2 fun μ => lift r p m f μ.val / amp (Orbit μ)

theorem nonzero (μ : Sorted k (Fin c)) : amp (Orbit μ) ≠ 0 := by
  letI : Nonempty (Orbit μ) := ⟨μ.val,sort_id μ⟩
  exact fun h => by simpa only [h,zero_mul,zero_ne_one] using amp_sq (Orbit μ)

theorem expand (hf : Fixed m f) (z : Word k (Fin c)) :
    symmetric k (Fin c) (compress r p m f) z = lift r p m f z := by
  rw [symmetric_apply]
  change amp (Orbit (sort z)) * (lift r p m f (sort z).val / amp (Orbit (sort z))) = _
  rw [mul_div_cancel₀ _ (nonzero (sort z)), ← sorter_spec, invariant r p hf]

theorem paired (hf : Fixed m f) (z : Word k (Fin c)) (h : r ∘ z = m.val) :
    compress r p m f (sort z) = amp (Orbit m) * f (p ∘ z) / amp (Orbit (sort z)) := by
  have he := expand r p hf z
  rw [symmetric_apply,lift,h,if_pos (sort_id m),
    hf _ (by rw [sorter_spec,sort_id])] at he
  exact (eq_div_iff (nonzero _)).mpr ((mul_comm _ _).trans he)

end FourierSchur.TensorFiber

end
end

-- Recursion Node Plan
section

/-! Algorithm 5.1. Generate the ordered list of chargeable sites directly
from the three integer parameters. A row extension is charged before its
supplied encoder, as its inverse Rect comes first. The signed conversion
is charged after descending into a flipped child. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FourierSchur.RecursionNode
open Encoding (Plan up)
variable {L m W d s v a : ℕ}

inductive Site where
  | small
  | leaf (s v : ℕ)
  | extend (u s v : ℕ)
  | perm (r v : ℕ) (inverse : Bool)

def Site.cap (m : ℕ) : Site → ℕ
  | .small => m
  | .leaf s v => min m (s*v)
  | .extend _ s v => min m (s*v)
  | .perm r v _ => min m (r*v)

def Site.divisor (m : ℕ) : Site → ℕ
  | .small => m
  | .leaf s _ => s
  | .extend _ s v => s + v
  | .perm r _ _ => r

def Site.Valid (L m W : ℕ) : Site → Prop
  | .small => 1 ≤ W ∧ W ≤ m ∧ m ≤ (L^5)^4
  | .leaf s v => 1 ≤ v ∧ v ≤ W ∧ v ≤ s ∧ s ≤ (L^5)^2 ∧ s*v ≤ m
  | .extend u s v =>
    v ≤ W ∧ v ≤ s ∧ RowRecursionPrice.Input L (min m (s*v)) u s v
  | .perm r v _ => 1 ≤ v ∧ v ≤ W ∧ 1 ≤ r ∧ (L^5)^2 ≤ 4*r ∧
      v ≤ 3*r ∧ r ≤ min m (r*v)

def convertPair (s v : ℕ) : List Site :=
  if s < v then [.perm v s true, .perm s v false] else []

def sites (L m : ℕ) : ℕ → ℕ → ℕ → List Site
  | 0, _, _ => []
  | d+1, s, v =>
    if s ≤ (L^5)^2 then [.leaf s v]
    else
      let u := up s 2
      let p := s-u+2*up u (L^5)
      let w := min v (up (2*min m (s*v)) u)
      sites L m d (max u v) (min u v) ++ convertPair u v ++ [.extend u s v] ++
        (sites L m d (max p w) (min p w) ++ convertPair p w)

def program (L m W : ℕ) : List Site :=
  if m ≤ (L^5)^4 then [.small]
  else sites L m (12*L) m W ++ [.perm m W true]

def load (m : ℕ) (xs : List Site) := (xs.map (Site.cap m)).sum

theorem load_append (m : ℕ) (xs ys : List Site) :
    load m (xs ++ ys) = load m xs + load m ys := by
  simp [load]

/-- The two conversions use different alphabets and different widths.
Both use exactly the capacity of the child being converted. -/
theorem conversion (hm : max s v ≤ m) (hw : v ≤ W)
    (hs : 1 ≤ s) (ht : (L^5)^2 ≤ 4*s) (hv : v ≤ 3*s) :
    (∀ q ∈ convertPair s v, Site.Valid L m W q) ∧
    load m (convertPair s v) ≤ 2 * min m (s*v) := by
  by_cases h : s < v
  · have hu := Nat.le_mul_of_pos_right s (show 0 < v by omega)
    have hz := Nat.le_mul_of_pos_right v hs
    rw [convertPair,if_pos h]
    constructor
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl <;> simp only [Site.Valid] <;> omega
    · simp [load,Site.cap,Nat.mul_comm v s,two_mul]
  · simp [convertPair,h,load]

theorem child_account {xs : List Site} (hm : max s v ≤ m) (hw : v ≤ W)
    (hs : 1 ≤ s) (ht : (L^5)^2 ≤ 4*s) (hv : v ≤ 3*s)
    (h : (∀ q ∈ xs, Site.Valid L m W q) ∧
      load m xs + 2*min m (max s v * min s v) ≤ 3*a) :
    (∀ q ∈ xs ++ convertPair s v, Site.Valid L m W q) ∧
      load m (xs ++ convertPair s v) ≤ 3*a := by
  obtain ⟨h₁,h₂⟩ := conversion hm hw hs ht hv
  rw [Encoding.oriented_area] at h
  rw [load_append]
  exact ⟨fun q hq => (List.mem_append.mp hq).elim (h.1 q) (h₁ q),
    (Nat.add_le_add_left h₂ _).trans h.2⟩

theorem from_plan (hL : 2 ≤ L) (hbig : (L^5)^4 < m)
    (plan : Plan (L^5) m W d s v a) :
    (∀ q ∈ sites L m d s v, Site.Valid L m W q) ∧
    load m (sites L m d s v) + 2*min m (s*v) ≤ 3*a := by
  induction plan with
  | @leaf d s v hv ho hm hw hs =>
    have hz : s*v ≤ m := by
      calc
        _ ≤ (L^5)^2 * (L^5)^2 := Nat.mul_le_mul hs (ho.trans hs)
        _ = (L^5)^4 := by ring
        _ ≤ _ := hbig.le
    rw [sites,if_pos hs]
    constructor
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨hv,hw,ho,hs,hz⟩
    · simp only [load,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Site.cap]
      omega
  | @node d s v u p w a b hv ho hm hw hs hu hp hw' hc upper lower iha ihb =>
    have h := hc.upper
    have h' := hc.lower
    have hn := hc.width
    have h₁ := child_account (by omega : max u v ≤ m) hw hc.upper_pos
      hc.transposeUpper.1 hc.transposeUpper.2 iha
    have h₂ := child_account (by omega : max p w ≤ m) (hn.trans hw) hc.lower_pos
      hc.transposeLower.1 hc.transposeLower.2 ihb
    have he : Site.Valid L m W (.extend u s v) :=
      ⟨hw,ho,hL,hc.transposeUpper.1,hc.rowCut.2.2.1,hc.rowCut.2.2.2.1,
        hc.transposeUpper.2,hc.rowCut.2.2.2.2,min_le_right _ _⟩
    rw [sites,if_neg (not_le.mpr hs)]
    dsimp only
    rw [← hu,← hp,← hw']
    constructor
    · intro q hq
      rcases List.mem_append.mp hq with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact h₁.1 q hx
        · rw [List.mem_singleton.mp hx]
          exact he
      · exact h₂.1 q hx
    · rw [load_append,load_append]
      have hz : load m [.extend u s v] = min m (s*v) := by simp [load,Site.cap]
      rw [hz]
      have hx := h₁.2
      have hy := h₂.2
      omega

end FourierSchur.RecursionNode

end

-- Design Walk Gap
section

/-! # Lemma 7.3. Explicit one-sided and absolute gaps of the uniform walk -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open Finset
open scoped InnerProductSpace

variable {G E I : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Nonempty I] [CompleteSpace E]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : I → G) {K : ℕ}

theorem upper (h : Net ρ S K) (hk : 0 < K) {x : E} (hx : x ∈ (fixed ρ)ᗮ) :
    (⟪step ρ S x,x⟫_ℂ).re ≤ (1 - 1/(8*(Fintype.card I:ℝ)*(K:ℝ)^2))*‖x‖^2 := by
  have he := compare ρ S h x
  rw [(Submodule.starProjection_apply_eq_zero_iff (K:=fixed ρ)).mpr hx,sub_zero,energy] at he
  have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [he]

theorem upper_eigenvalue (h : Net ρ S K) (hk : 0 < K) {x : E} (hx : x ∈ (fixed ρ)ᗮ)
    (hz : x ≠ 0) {z : ℂ} (he : step ρ S x = z • x) :
    z.re ≤ 1 - 1/(8*(Fintype.card I:ℝ)*(K:ℝ)^2) := by
  have ht := upper ρ S h hk hx
  have hs : ⟪x,x⟫_ℂ = ((‖x‖^2 : ℝ):ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  rw [he,inner_smul_left,hs] at ht
  simp only [Complex.mul_re,Complex.conj_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at ht
  exact le_of_mul_le_mul_right ht (pow_pos (norm_pos_iff.mpr hz) 2)

/-- A comparison inequality with an arbitrary center gives a norm gap.
The center can in particular be the mean of a larger walk. -/
def Comparison (C : ℝ) : Prop :=
  ∀ x y, ‖x - (fixed ρ).starProjection x‖^2 ≤ C * ∑ i, ‖ρ (S i) x - y‖^2

def rate (C : ℝ) (n : ℕ) := 1 - 1/(2*C*n)

theorem rate_nonneg {C : ℝ} (hC : 1 ≤ C) {n : ℕ} (hn : 0 < n) : 0 ≤ rate C n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hC,h]

theorem rate_lt {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n) : rate C n < 1 :=
  sub_lt_self _ (by positivity)

theorem contraction {C : ℝ} (hC : 0 < C) (h : Comparison ρ S C) {x : E}
    (hx : x ∈ (fixed ρ)ᗮ) : ‖step ρ S x‖ ≤ rate C (Fintype.card I) * ‖x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  have he := h x (step ρ S x)
  rw [(Submodule.starProjection_apply_eq_zero_iff (K:=fixed ρ)).mpr hx,sub_zero,variance] at he
  have hi : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [rate,sub_mul,one_mul,div_mul_eq_mul_div,one_mul,le_sub_comm,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linarith only [he,mul_nonneg (mul_pos hC hi).le (sq_nonneg (‖x‖-‖step ρ S x‖))]

theorem contract (h : EvenNet ρ S K) (hinv : InverseClosed S) (hk : 0 < K)
    {x : E} (hx : x ∈ (fixed ρ)ᗮ) :
    ‖step ρ S x‖ ≤ (1-1/(32*(Fintype.card I:ℝ)*(K:ℝ)^2))*‖x‖ := by
  have hh := contraction ρ S (C:=16*(K:ℝ)^2) (by positivity)
    (compare_even ρ S h hinv) hx
  rwa [rate,show 2*(16*(K:ℝ)^2)*(Fintype.card I:ℝ) =
    32*(Fintype.card I:ℝ)*(K:ℝ)^2 by ring] at hh

end FourierSchur.DesignWalk

end
end

-- Design Gap Subspace
section

/-! # Lemma 7.3. Interval estimates on fixed subspaces -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignGap
open scoped InnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n ℓ : ℕ} (U : ℕ → ℕ → Submodule ℂ E) [∀ i j, (U i j).HasOrthogonalProjection]

def projections : Family E := fun i j => (U i j).starProjection

theorem projects (n : ℕ) : Projections (projections U) n :=
  fun _ _ _ _ => orthogonal _

theorem nested
    (h : ∀ i a j b, i ≤ a → a+2 ≤ j → j ≤ b → b ≤ n → U i b ≤ U a j) :
    Nested (projections U) n := by
  intro i a j b hi ha hj hb x
  exact (U a j).starProjection_eq_self_iff.mpr (h i a j b hi ha hj hb
    ((U i b).starProjection_apply_mem x))

def Overlap (U : ℕ → ℕ → Submodule ℂ E) (n ℓ : ℕ) : Prop :=
  ∀ i a j b, i < a → a < j → j < b → b ≤ n → ℓ ≤ j-a →
    ∀ u v : E, u ∈ U i j → v ∈ U a b → u ∈ (U i b)ᗮ →
    ‖⟪u,v⟫_ℂ‖ ≤ (‖u‖^2+‖v‖^2)/15

theorem angle (h : Overlap U n ℓ) : Angle (projections U) n ℓ := by
  apply angle_of_fifteen
  intro i a j b hi ha hj hb hℓ u v hu hv hz
  exact h i a j b hi ha hj hb hℓ u v ((U i j).starProjection_eq_self_iff.mp hu)
    ((U a b).starProjection_eq_self_iff.mp hv) ((U i b).starProjection_apply_eq_zero_iff.mp hz)

def Decreasing (U : ℕ → ℕ → Submodule ℂ E) (n : ℕ) : Prop :=
  ∀ i a j b, i ≤ a → a+2 ≤ j → j ≤ b → b ≤ n → U i b ≤ U a j

theorem subspace (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hd : Decreasing U n)
    (ha : Overlap U n ℓ) {C : ℝ} (hC : 0 ≤ C) {energy : ℕ → E → ℝ}
    (he : ∀ k, k < n-1 → ∀ x, 0 ≤ energy k x)
    (hs : Local (projections U) n ℓ C energy) (x : E) :
    ‖x - (U 0 n).starProjection x‖^2 ≤ (n:ℝ)^3 * C * ∑ k ∈ range (n-1), energy k x :=
  full hn hℓ (projects U n) (nested U hd) (angle U ha) hC he hs x

theorem subspace_point (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hd : Decreasing U n)
    (ha : Overlap U n ℓ) (x : E) {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → ‖x - (U i j).starProjection x‖^2 ≤ D) :
    ‖x - (U 0 n).starProjection x‖^2 ≤ (n:ℝ)^3*D :=
  bound hn hℓ (projects U n) (nested U hd) (angle U ha) x hD hs

end FourierSchur.DesignGap

end
end

-- Design Size
section

/-! # Lemma 7.3. Explicit polynomial length of a nearest-neighbour random word -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignSize
variable {t T b : ℕ} {C δ : ℝ}

def overlap (t : ℕ) := 9 * Nat.clog 2 (t+1)

theorem valid (ht : 1 ≤ t) : 1 ≤ overlap t ∧ 128*t^2 ≤ 2^overlap t := by
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (t+1)
  have hs : 1 ≤ Nat.clog 2 (t+1) := by
    by_contra! h
    rw [show Nat.clog 2 (t+1) = 0 by omega,pow_zero] at hp
    omega
  unfold overlap
  constructor
  · omega
  rw [show 9*Nat.clog 2 (t+1) = 7*Nat.clog 2 (t+1)+Nat.clog 2 (t+1)*2 by omega,
    pow_add,pow_mul 2 (Nat.clog 2 (t+1))]
  exact Nat.mul_le_mul (show 2^7 ≤ _ from Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_left (by omega) _)

def rate (C : ℝ) (b T : ℕ) : ℝ := (b:ℝ)^3 * (C*(T:ℝ)^4044) + 1

theorem lower (hC : 0 ≤ C) (b T : ℕ) : 1 ≤ rate C b T := by
  unfold rate
  exact le_add_of_nonneg_left (by positivity)

theorem increase (hC : 0 ≤ C) (b : ℕ) (h : t ≤ T) :
    (b:ℝ)^3 * (C*(t:ℝ)^4044) ≤ rate C b T := by
  unfold rate
  apply le_add_of_le_of_nonneg _ zero_le_one
  gcongr

def steps (C : ℝ) (m b T : ℕ) (δ : ℝ) : ℕ :=
  ⌈2*rate C b T*((b-1)*m:ℕ)*Real.log (1/δ)⌉₊

theorem length (hC : 0 ≤ C) (m b T : ℕ) (hd : 0 < δ) (hd' : δ < 1) :
    (steps C m b T δ : ℝ) ≤
      2*((b:ℝ)^3*(C*(T:ℝ)^4044)+1)*(b*m:ℕ)*Real.log (1/δ)+1 := by
  have h : 0 ≤ Real.log (1/δ) := Real.log_nonneg ((one_le_div hd).mpr hd'.le)
  have hr : 0 ≤ rate C b T := zero_le_one.trans (lower hC _ _)
  apply (Nat.ceil_lt_add_one (show 0 ≤ 2*rate C b T*((b-1)*m:ℕ)*Real.log (1/δ) by positivity)).le.trans
  change _ ≤ 2*rate C b T*(b*m:ℕ)*Real.log (1/δ)+1
  gcongr
  omega

end FourierSchur.DesignSize

end
end

-- Design Three
section

/-! # Lemma 7.3. Separation of overlapping permutation spans -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignOverlap
open Finset
open scoped InnerProductSpace Classical

variable {I : Type} [Fintype I] {E A B C : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]

structure Embedding (A B C E : Type)
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  run : A → B → C → E
  factor : ∀ a b c x y z, ⟪run a b c,run x y z⟫_ℂ =
    ⟪a,x⟫_ℂ * ⟪b,y⟫_ℂ * ⟪c,z⟫_ℂ

variable (f : Embedding A B C E)
theorem Embedding.norm (a : A) (b : B) (c : C) :
    ‖f.run a b c‖ = ‖a‖ * ‖b‖ * ‖c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := congrArg (fun z : ℂ => ‖z‖) (f.factor a b c a b c)
  simpa only [inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,RCLike.norm_ofReal,
    abs_norm,mul_pow] using h

def gram (b : I → B) (i j : I) := if i = j then (0:ℝ) else ‖⟪b i,b j⟫_ℂ‖

theorem small {b : I → B} (hb : ∀ i, ∑ j ∈ univ.erase i, ‖⟪b i,b j⟫_ℂ‖ ≤ 1/16) :
    Small (gram b) := by
  refine ⟨fun i j => ?_,fun i j => ?_,fun i => ?_⟩
  · unfold gram
    split <;> positivity
  · by_cases h : i = j
    · rw [h]
    simp only [gram,if_neg h,if_neg (Ne.symm h),norm_inner_symm (b i) (b j)]
  · rw [← add_sum_erase _ _ (mem_univ i), show gram b i i = 0 by simp [gram],zero_add]
    exact le_trans (le_of_eq (sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj).symm)) (hb i)

omit [Fintype I] in
theorem Embedding.off (a a' : I → A) (b : I → B) (hb : ∀ i, ‖b i‖ = 1)
    (c c' : I → C) :
    Off (gram b) (fun i => f.run (a i) (b i) (c i)) (fun i => f.run (a' i) (b i) (c' i)) := by
  intro i j h
  rw [gram,if_neg h,f.factor,norm_mul,norm_mul,f.norm,f.norm,hb,hb]
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (norm_inner_le_norm (a i) (a' j)) (norm_nonneg _))
    (norm_inner_le_norm (c i) (c' j)) (norm_nonneg _) (by positivity))
  exact le_of_eq (by ring)

theorem Embedding.angle (a y : I → A) (b : I → B) (c x : I → C)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1)
    (hg : ∀ i, ∑ j ∈ univ.erase i, ‖⟪b i,b j⟫_ℂ‖ ≤ 1/16)
    (hp : ∀ i, ⟪∑ j, f.run (a j) (b j) (x j),f.run (a i) (b i) (c i)⟫_ℂ = 0) :
    ‖⟪∑ i, f.run (a i) (b i) (x i),∑ i, f.run (y i) (b i) (c i)⟫_ℂ‖ ≤
      (‖∑ i, f.run (a i) (b i) (x i)‖^2 + ‖∑ i, f.run (y i) (b i) (c i)‖^2)/15 := by
  let z (i : I) := ⟪a i,y i⟫_ℂ • a i
  refine DesignOverlap.angle (small hg) (f.off a a b hb x x) (f.off y y b hb c c)
    (f.off a y b hb x c) _ (fun i => ?_) (f.off a z b hb x c) (fun i => ?_) ?_
  · simpa [f.norm,z,norm_smul,ha,hb,hc] using norm_inner_le_norm (a i) (y i)
  · simp only [f.factor,z,inner_smul_right,inner_self_eq_norm_sq_to_K,ha,RCLike.ofReal_one,
      one_pow,mul_one]
  · rw [inner_sum]
    refine sum_eq_zero fun i _ => ?_
    have h := hp i
    simp only [sum_inner,f.factor] at h
    simp only [sum_inner,f.factor,z,inner_smul_right]
    apply Eq.trans _ (mul_eq_zero_of_right ⟪a i,y i⟫_ℂ h)
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by ring)

end FourierSchur.DesignOverlap

end
end

-- Duhamel Closure
section

/-! # Simultaneous approximation of a continuously driven path
A closed-set argument concatenates arbitrarily short tangent pulses.
No modulus of continuity or bound on the number of pieces is needed.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelClosure

open FourierSchur.Pulse FourierSchur.Duhamel Set Filter Topology

variable {ι H : Type*} [NormedAddCommGroup H]

def Steps (P : Word ι → H → H) (y : ℝ → H) (B C : ℝ) : Prop :=
  ∀ t ∈ Ico (0:ℝ) 1, ∀ e r : ℝ, 0 < e → 0 < r → ∃ h > (0:ℝ), ∃ w : Word ι,
    h ≤ r ∧ charge id w ≤ B*h ∧
    (∀ x z, ‖P w x - P w z‖ ≤ (1+C*h) * ‖x-z‖) ∧
    ‖P w (y t) - y (t+h)‖ ≤ e*h

theorem growth {C e t h : ℝ} (hC : 0 ≤ C) (he : 0 < e) (ht : 0 ≤ t) (hh : 0 < h) :
    (1+C*h) * (e * Real.exp ((C+2)*t)) + e*h < e * Real.exp ((C+2)*(t+h)) := by
  rw [mul_add, Real.exp_add]
  have h1 := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (C+2)*t)
  have h2 := Real.add_one_le_exp ((C+2)*h)
  nlinarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ e * Real.exp ((C+2)*t)),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ e*h), mul_pos he hh]

theorem concatenate (P : Word ι → H → H) (y : ℝ → H) {B C : ℝ}
    (hC : 0 ≤ C) (hP : ∀ w v x, P (w++v) x = P v (P w x))
    (h₀ : P [] (y 0) = y 0) (hy : ContinuousOn y (Icc (0:ℝ) 1))
    (hs : Steps P y B C) {e : ℝ} (he : 0 < e) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ δ > (0:ℝ), ∃ w,
      charge id w < (B+1)*t + e + δ ∧ ‖P w (y 0) - y t‖ < e * Real.exp ((C+2)*t) + δ := by
  let f (t : ℝ) := e * Real.exp ((C+2)*t)
  let S := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ ∃ w,
      charge id w < (B+1)*t + e ∧ ‖P w (y 0) - y t‖ < f t}
  have close : ∀ t ∈ closure S, t ∈ Icc (0:ℝ) 1 → ∀ δ > (0:ℝ), ∃ w,
      charge id w < (B+1)*t+e+δ ∧ ‖P w (y 0)-y t‖ < f t + δ := by
    intro t ht hI δ hδ
    have hm : ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] t, (B+1)*u+e < (B+1)*t+e+δ ∧
        f u + ‖y u - y t‖ < f t + δ := by
      have h1 : ContinuousWithinAt (fun u => (B+1)*u+e) (Icc (0:ℝ) 1) t := by fun_prop
      have h2 : ContinuousWithinAt (fun u => f u + ‖y u - y t‖) (Icc (0:ℝ) 1) t :=
        (show Continuous f by unfold f; fun_prop).continuousWithinAt.add
          (((hy t hI).sub continuousWithinAt_const).norm)
      exact (h1.eventually (gt_mem_nhds (by dsimp; linarith))).and
        (h2.eventually (gt_mem_nhds (by simp [hδ])))
    rw [eventually_nhdsWithin_iff] at hm
    obtain ⟨u,hu,hu'⟩ := (mem_closure_iff_frequently.mp ht).and_eventually hm |>.exists
    obtain ⟨huI,w,hw,hz⟩ := hu
    refine ⟨w,hw.trans (hu' huI).1,?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ (y u) _).trans_lt
      ((add_lt_add_of_lt_of_le hz le_rfl).trans (hu' huI).2)
  have hsub : Icc (0:ℝ) 1 ⊆ closure S := by
    apply (isClosed_closure.inter isClosed_Icc).Icc_subset_of_forall_exists_gt
    · apply subset_closure
      exact ⟨by simp,[], by simp [charge,he], by simp [h₀,f,he]⟩
    intro t ht b hb
    obtain ⟨h,hh,w,h1,hw,hP',hd⟩ := hs t ht.2 (e/2) (min (1-t) (b-t)) (by positivity) (lt_min (sub_pos.mpr ht.2.2) (sub_pos.mpr hb))
    obtain ⟨h1, h2⟩ := le_min_iff.mp h1
    -- Pick a short pulse inside the requested right interval.
    have hh' := growth hC he ht.2.1 hh
    have he' : (1+C*h) * f t + e*h < f (t+h) := hh'
    obtain ⟨δ,hδ,hδ₁,hδ₂⟩ : ∃ δ > (0:ℝ), δ < h ∧ (1+C*h)*(f t+δ)+e*h < f (t+h) := by
      have hc : Continuous (fun d : ℝ => (1+C*h)*(f t+d)+e*h) := by fun_prop
      have hl : ∀ᶠ d in 𝓝[>] (0:ℝ), (1+C*h)*(f t+d)+e*h < f (t+h) :=
        hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using he'))
      have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
      have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), d < h := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh)
      exact (hd.and (hu.and hl)).exists
    obtain ⟨v,hv,hv'⟩ := close t ht.1 (Ico_subset_Icc_self ht.2) δ hδ
    refine ⟨t+h, subset_closure ?_, ?_⟩
    · refine ⟨⟨by linarith [ht.2.1],by linarith⟩,v++w,?_,?_⟩
      · rw [charge_append]
        linarith
      rw [hP]
      have hj := (hP' (P v (y 0)) (y t)).trans (mul_le_mul_of_nonneg_left hv'.le (by positivity))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (P w (y t)) _).trans_lt ?_
      exact (add_le_add hj (hd.trans (by nlinarith))).trans_lt hδ₂
    · exact ⟨by linarith, by linarith⟩
  exact fun t ht => close t (hsub ht) ht

end FourierSchur.DuhamelClosure

end
end

-- Duhamel Dynkin
section

/-! # Right nesting as a representation of the free associative algebra

A generator acts on (B,c) by ([X,B]+cX,0). Its product evaluated at
(0,1) is the right-nested commutator. Its homogeneous Lie part at degree
d acts by ([Y,B]+dcY,0), giving the exact factor d.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelDynkin

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.FreeWords Finset
open scoped Classical

variable {ι R : Type*} [Ring R] [Algebra ℂ R]

def Pure (d : ℕ) (f : Poly ι) : Prop := ∀ w ∈ f.coeff.support, w.toList.length = d

variable {d e : ℕ} {f g : Poly ι}

theorem Pure.single (w : FreeMonoid ι) (c : ℂ) (hw : w.toList.length = d) :
    Pure d (MonoidAlgebra.single w c) := by
  intro v hv
  obtain rfl : v = w := Finsupp.support_single_subset hv |> Finset.mem_singleton.mp
  exact hw

theorem Pure.sum {α : Type*} (s : Finset α) (a : α → Poly ι) (h : ∀ i ∈ s, Pure d (a i)) :
    Pure d (∑ i ∈ s, a i) := by
  intro w hw
  by_contra hn
  apply Finsupp.mem_support_iff.mp hw
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun i hi =>
    Finsupp.notMem_support_iff.mp (fun hm => hn (h i hi w hm))

theorem Pure.mul (h : Pure d f) (k : Pure e g) : Pure (d+e) (f*g) := by
  rw [MonoidAlgebra.mul_def]
  simp only [Finsupp.sum]
  apply Pure.sum
  intro i hi
  apply Pure.sum
  intro j hj
  apply Pure.single
  simp [h i hi, k j hj]

theorem Pure.add (h : Pure d f) (k : Pure d g) : Pure d (f + g) := by
  intro w hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with ha|ha
  · exact h _ ha
  · exact k _ ha

theorem Pure.smul (h : Pure d f) (z : ℂ) : Pure d (z • f) := by
  intro w hw
  apply h
  contrapose! hw
  simp only [Finsupp.notMem_support_iff, MonoidAlgebra.coeff_smul_apply] at hw ⊢
  rw [hw, smul_zero]

theorem tangent_linear_add (d : ℕ) (A : R) (x y : R × ℂ) :
    ((bracket A (x+y).1 + ((x+y).2 * d) • A, 0) : R × ℂ) =
    (bracket A x.1 + (x.2 * d) • A, 0) + (bracket A y.1 + (y.2 * d) • A, 0) := by
    simp only [bracket, Prod.fst_add, Prod.snd_add, add_mul, mul_add, add_smul,
      Prod.mk_add_mk, add_zero]
    congr 1
    abel

def tangent (d : ℕ) (A : R) : Module.End ℂ (R × ℂ) where
  toFun x := (bracket A x.1 + (x.2 * d) • A, 0)
  map_add' := tangent_linear_add d A
  map_smul' c x := by
    simp only [bracket, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul_comm,
      smul_mul_assoc, smul_sub, smul_add, smul_smul, mul_assoc, Prod.smul_mk, mul_zero]

theorem tangent_apply (d : ℕ) (A : R) (x : R × ℂ) :
    tangent d A x = (bracket A x.1 + (x.2 * d) • A, 0) := rfl

def action (X : ι → R) : Poly ι →ₐ[ℂ] Module.End ℂ (R × ℂ) :=
  MonoidAlgebra.lift ℂ _ _ (FreeMonoid.lift (fun i => tangent 1 (X i)))

structure Realizes (X : ι → R) (d : ℕ) (f : Poly ι) (A : R) : Prop where
  homogeneous : Pure d f
  acts : action X f = tangent d A

variable {X : ι → R} {A B : R}

theorem Realizes.letter (X : ι → R) (i : ι) : Realizes X 1 (letter i) (X i) := by
  refine ⟨Pure.single _ _ rfl, ?_⟩
  simp [action, FreeWords.letter]

theorem Realizes.zero (X : ι → R) (d : ℕ) : Realizes X d 0 0 := by
  refine ⟨by simp [Pure], ?_⟩
  apply LinearMap.ext
  intro x
  simp [tangent_apply, bracket]
  rfl

theorem Realizes.add (h : Realizes X d f A) (k : Realizes X d g B) :
    Realizes X d (f+g) (A+B) := by
  refine ⟨h.homogeneous.add k.homogeneous, ?_⟩
  rw [map_add, h.acts, k.acts]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, tangent_apply, bracket, add_mul, mul_add, smul_add,
    Prod.mk_add_mk, add_zero]
  congr 1
  abel

theorem Realizes.smul (h : Realizes X d f A) (c : ℂ) :
    Realizes X d (c • f) (c • A) := by
  refine ⟨h.homogeneous.smul c, ?_⟩
  rw [map_smul, h.acts]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.smul_apply, tangent_apply, bracket, mul_smul_comm, smul_mul_assoc,
    smul_add, smul_sub, Prod.smul_mk, smul_zero, smul_comm _ c]

theorem Realizes.sub (h : Realizes X d f A) (k : Realizes X d g B) :
    Realizes X d (f-g) (A-B) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem Realizes.sum {α : Type*} (s : Finset α) (a : α → Poly ι) (b : α → R)
    (h : ∀ i ∈ s, Realizes X d (a i) (b i)) :
    Realizes X d (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Realizes.zero X d
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Realizes.comm (h : Realizes X d f A) (k : Realizes X e g B) :
    Realizes X (d+e) (bracket f g) (bracket A B) := by
  constructor
  · have ht := (k.homogeneous.mul h.homogeneous).smul (-1:ℂ)
    rw [Nat.add_comm, neg_one_smul] at ht
    rw [bracket, sub_eq_add_neg]
    exact (h.homogeneous.mul k.homogeneous).add ht
  rw [bracket, map_sub, map_mul, map_mul, h.acts, k.acts]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, tangent_apply, bracket, Prod.mk_sub_mk,
    sub_zero, zero_mul, zero_smul, add_zero, Nat.cast_add, mul_add, add_mul, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, smul_sub, add_smul]
  congr 1
  simp only [mul_assoc]
  abel

end FourierSchur.DuhamelDynkin

end
end

-- Duhamel Jet
section

/-! # Finite expansions for conjugation by a pulse word
No infinite series of unbounded operators is evaluated.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelJet

open FourierSchur.Pulse FourierSchur.Duhamel Finset

variable {ι R : Type*} [Ring R] [Algebra ℂ R]

def factor (b : ℝ) (k : ℕ) : ℝ := b^k / k.factorial

/-- Coefficient at degree n of conjugating a nested commutator by the word. -/
def jet (X : ι → R) : Word ι → ℕ → List ι → ι → R
  | [], n, p, j => if n = 0 then nest X p j else 0
  | (i,b)::w, n, p, j => ∑ k ∈ range (n+1),
      (factor b k : ℂ) • jet X w (n-k) (List.replicate k i ++ p) j

/-- Right logarithmic derivative, with n recording degree n+1. -/
def logJet (X : ι → R) : Word ι → ℕ → R
  | [], _ => 0
  | (i,b)::w, n => logJet X w n + (b:ℂ) • jet X w n [] i

theorem factor_deriv (b : ℝ) (k : ℕ) :
    HasDerivAt (fun a => factor a (k+1)) (factor b k) b := by
  convert! ((hasDerivAt_id' b).pow (k+1)).div_const ((k+1).factorial : ℝ) using 1
  simp only [factor, Nat.factorial_succ, Nat.cast_mul, mul_one, Nat.add_sub_cancel]
  rw [mul_div_mul_left _ _ (by positivity)]

theorem jet_zero (X : ι → R) (w : Word ι) (n : ℕ) (i j : ι) (p : List ι) :
    jet X ((i,0)::w) n p j = jet X w n p j := by
  rw [jet, sum_eq_single 0]
  · simp [factor]
  · intro k _ hk
    simp [factor, zero_pow hk]
  · simp

theorem jet_const (X : ι → R) (w : Word ι) (p : List ι) (j : ι) :
    jet X w 0 p j = nest X p j := by
  induction w with
  | nil => simp [jet]
  | cons a w ih => cases a; simp [jet, factor, ih]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (X : ι → End E)

theorem jet_apply (w : Word ι) (i j : ι) (p : List ι) (v : E) (n : ℕ) (a : ℝ) :
    jet X ((i,a)::w) n p j v = ∑ k ∈ range (n+1), factor a k •
      jet X w (n-k) (List.replicate k i ++ p) j v := by
  rw [jet]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Complex.coe_smul]

theorem jet_deriv (w : Word ι) (i j : ι) (p : List ι) (v : E) (n : ℕ) (b : ℝ) :
    HasDerivAt (fun a => jet X ((i,a)::w) (n+1) p j v)
      (jet X ((i,b)::w) n (i::p) j v) b := by
  simp_rw [jet_apply]
  simp_rw [sum_range_succ' _ (n+1)]
  simp only [Nat.succ_sub_succ_eq_sub, List.replicate_succ', List.append_assoc,
    List.cons_append, List.nil_append]
  simp only [show ∀ a, factor a 0 = 1 by simp [factor], one_smul]
  refine HasDerivAt.add_const _ ?_
  refine HasDerivAt.fun_sum fun k _ => ?_
  exact (factor_deriv b k).smul_const _

def truncation (L : ℕ) (w : Word ι) (p : List ι) (j : ι) (u : ℝ) (v : E) : E :=
  ∑ n ∈ range L, u^n • jet X w n p j v

theorem truncation_nil (k : ℕ) (p : List ι) (j : ι) (u : ℝ) (v : E) :
    truncation X (k+1) [] p j u v = nest X p j v := by
  rw [truncation, sum_eq_single 0]
  · simp [jet]
  · intro n _ hn
    simp [jet, hn]
  · simp

theorem truncation_deriv (L : ℕ) (w : Word ι) (i j : ι) (p : List ι) (v : E) (u b : ℝ) :
    HasDerivAt (fun a => truncation X (L+1) ((i,a)::w) p j u v)
      (u • truncation X L ((i,b)::w) (i::p) j u v) b := by
  simp only [truncation, sum_range_succ' _ L, jet_const, smul_sum]
  refine HasDerivAt.add_const _ ?_
  refine HasDerivAt.fun_sum fun n _ => ?_
  rw [smul_smul, ← pow_succ']
  exact (jet_deriv X w i j p v n b).const_smul _

def approxLog (L : ℕ) (w : Word ι) (u : ℝ) (v : E) : E :=
  ∑ n ∈ range L, u^n • logJet X w n v

theorem approxLog_cons (L : ℕ) (w : Word ι) (i : ι) (v : E) (u b : ℝ) :
    approxLog X L ((i,b)::w) u v = approxLog X L w u v + b • truncation X L w [] i u v := by
  simp only [approxLog, logJet, LinearMap.add_apply, LinearMap.smul_apply, Complex.coe_smul,
    smul_add, sum_add_distrib, smul_comm _ b, truncation, smul_sum]

end FourierSchur.DuhamelJet

end
end

-- Query Flow Exp
section

/-! # Lemma 6.1. The exponential flow of finite-dimensional skew generators -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.QueryFlow
open Duhamel NormedSpace
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pulse (A : E →L[ℂ] E) (t : ℝ) : End E :=
  (exp (t • A)).toLinearMap

theorem smooth_pulse [FiniteDimensional ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (B : End E) (v : E) (t : ℝ) :
    HasDerivAt (fun u => B (pulse A u v)) (B (A (pulse A t v))) t := by
  let e := (ContinuousLinearMap.apply ℂ E v : (E →L[ℂ] E) →L[ℂ] E)
  let c := ((LinearMap.toContinuousLinearMap B).comp e).restrictScalars ℝ
  exact c.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

theorem unitary_pulse [CompleteSpace E] (A : E →L[ℂ] E) (h : star A = -A) (t : ℝ) :
    exp (t • A) ∈ unitary (E →L[ℂ] E) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  simp [skewAdjoint.mem_iff,star_smul,h]

theorem inverse_pulse [CompleteSpace E] (A : E →L[ℂ] E) (t : ℝ) :
    pulse A t * pulse A (-t) = 1 := by
  let +nondep : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have h : exp (t • A) * exp ((-t) • A) = 1 := by
    rw [neg_smul,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  exact congrArg ContinuousLinearMap.toLinearMap h

theorem commute_pulse (A : E →L[ℂ] E) (v : E) (t : ℝ) :
    A (pulse A t v) = pulse A t (A v) := by
  have h : Commute A (t • A) := by
    change A * _ = _ * A
    rw [mul_smul_comm,smul_mul_assoc]
  exact DFunLike.congr_fun h.exp_right.eq v

def flow [FiniteDimensional ℂ E] [CompleteSpace E] (X : ι → E →L[ℂ] E) (hX : ∀ i, star (X i) = -(X i)) :
    Flow (fun i => (X i).toLinearMap) where
  P i := pulse (X i)
  norm i t v := ContinuousLinearMap.norm_map_of_mem_unitary (unitary_pulse _ (hX i) t) v
  zero i := by simp [pulse]
  inv i := inverse_pulse (X i)
  smooth w i := smooth_pulse (X i) _
  intertwine i t v := commute_pulse (X i) v t

end FourierSchur.QueryFlow

end
end

-- Free Words Chi
section

/-!
# Appendix G. Coefficient bound for the Bernoulli kernel

The recurrence for χ is majorized by the sequence with terms 2^(-j)
for j≥1. This yields a uniform bound of one on every coefficient,
without invoking analytic continuation.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries

theorem expTail_bound (n : ℕ) : ‖coeff n expTail‖ ≤ (1/2 : ℝ)^n := by
  have h : 2^n ≤ (n+1).factorial := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  rw [expTail, coeff_mk, norm_inv, Complex.norm_natCast, one_div, inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast h)

theorem chi_one : coeff 0 chi = 1 := by
  have h := congrArg constantCoeff expTail_chi
  rw [map_mul, expTail_one, one_mul, map_one] at h
  rwa [coeff_zero_eq_constantCoeff_apply]

theorem chi_rec (n : ℕ) :
    coeff (n+1) chi =
      -(∑ i ∈ range (n+1), coeff (i+1) expTail * coeff (n+1-(i+1)) chi) := by
  have h := congrArg (coeff (n+1)) expTail_chi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i expTail * coeff j chi), sum_range_succ', Nat.sub_zero,
    coeff_zero_eq_constantCoeff_apply, expTail_one, one_mul, coeff_one,
    if_neg (by omega)] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

theorem chi_bound (n : ℕ) : ‖coeff n chi‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [chi_one]
    | succ n =>
      rw [chi_rec, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ range (n+1), (1/2 : ℝ)^(i+1) := by
          refine sum_le_sum fun i hi => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (ih _ (by omega))).trans (expTail_bound _)
        _ ≤ 1 := by
          simp_rw [pow_succ]
          rw [← Finset.sum_mul]
          have h := geom_sum_mul_neg (1/2 : ℝ) (n+1)
          rw [show 1 - (1/2 : ℝ) = 1/2 by norm_num] at h
          rw [h]
          exact sub_le_self _ (by positivity)

end FourierSchur.FreeWords

end
end

-- Free Words Algebra
section

/-!
# Appendix G. The free word algebra A_L and polynomial inversion

The ambient jet algebra also allows polynomials of mixed word length at
a given order. The subalgebra `words` contains exactly the jets of graded
free polynomials. Its quotient map identifies precisely the polynomials
agreeing on all words of length ≤ L. The degree filtration is defined on
the ambient algebra to allow the same arguments on auxiliary series.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries

variable {ι : Type*} {L : ℕ} {ρ : ℝ}

def project (L : ℕ) : Poly ι →ₐ[ℂ] Jet ι L := (cut L).comp grade

/-- The truncated free associative algebra A_L. -/
def words (ι : Type*) (L : ℕ) : Subalgebra ℂ (Jet ι L) := (project L).range

abbrev jetNormOne (ι : Type*) (L : ℕ) (hρ : 0 < ρ) :
    let _ := jetNormedRing ι L hρ
    NormOneClass (Jet ι L) := by
  letI := jetNormedRing ι L hρ
  exact ⟨weight_one (ι := ι) (L := L) (ρ := ρ)⟩

theorem project_eq {f g : Poly ι} : project L f = project L g ↔ truncate L f = truncate L g := by
  exact cut_eq.trans truncate_eq.symm

@[simp]
theorem project_truncate (f : Poly ι) : project L (truncate L f) = project L f := by
  rw [project_eq, truncate_truncate]

theorem project_mass (f : Poly ι) : jetMass ρ (project L f) = wordNorm L ρ f := by
  exact weight_grade f

theorem project_single_zero (w : FreeMonoid ι) (hw : L < w.length) (z : ℂ) :
    project L (MonoidAlgebra.single w z) = 0 := by
  change cut L (grade _) = 0
  rw [grade_single, ← map_zero (cut L), cut_eq]
  intro i hi
  rw [coeff_monomial, if_neg (by omega), map_zero]

theorem wordNorm_eq_zero (hρ : 0 < ρ) (f : Poly ι) :
    wordNorm L ρ f = 0 ↔ truncate L f = 0 := by
  rw [← weight_grade, weight_eq_zero hρ]
  change project L f = 0 ↔ _
  rw [← map_zero (project L), project_eq]
  apply iff_of_eq
  have hz : truncate L (0 : Poly ι) = 0 := by
    apply MonoidAlgebra.coeff_injective
    ext w
    simp
  rw [hz]

/-- Filtration by least word length. -/
def Order (n : ℕ) (a : Jet ι L) : Prop := ∃ u : Series ι, X^n ∣ u ∧ cut L u = a

theorem order_any (a : Jet ι L) : Order 0 a := by
  obtain ⟨u, rfl⟩ := cut_surjective L a
  exact ⟨u, by simp, rfl⟩

theorem order_zero (n : ℕ) : Order n (0 : Jet ι L) := by
  exact ⟨0, dvd_zero _, map_zero _⟩

theorem Order.add {a b : Jet ι L} {n : ℕ} (ha : Order n a) (hb : Order n b) :
    Order n (a+b) := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  exact ⟨u+v, dvd_add hu hv, map_add _ _ _⟩

theorem Order.mul {a b : Jet ι L} {m n : ℕ} (ha : Order m a) (hb : Order n b) :
    Order (m+n) (a*b) := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  exact ⟨u*v, Pulse.order_mul hu hv, map_mul _ _ _⟩

theorem Order.smul {a : Jet ι L} {n : ℕ} (ha : Order n a) (z : ℂ) :
    Order n (z • a) := by
  rw [Algebra.smul_def]
  simpa only [zero_add] using (order_any (algebraMap ℂ (Jet ι L) z)).mul ha

theorem order_sum {α : Type*} (s : Finset α) (f : α → Jet ι L) (n : ℕ)
    (hf : ∀ i ∈ s, Order n (f i)) : Order n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using order_zero (ι := ι) (L := L) n
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Order.eq_zero {a : Jet ι L} (ha : Order (L+1) a) : a = 0 := by
  obtain ⟨u, hu, rfl⟩ := ha
  rw [← map_zero (cut L), cut_eq]
  intro n hn
  rw [map_zero]
  exact X_pow_dvd_iff.mp hu n (Nat.lt_succ_of_le hn)

theorem order_one_of_constant (u : Series ι) (hu : constantCoeff u = 1) :
    Order 1 (1 - cut L u) := by
  exact ⟨1-u, by rw [pow_one, X_dvd_iff, map_sub, map_one, hu, sub_self],
    by rw [map_sub, map_one]⟩

theorem Order.pow {a : Jet ι L} (ha : Order 1 a) (n : ℕ) : Order n (a^n) := by
  induction n with
  | zero => exact order_any _
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul ha

/-- The nonconstant part of an expansion has nilpotence index ≤ L+1. -/
theorem Order.nilpotent {a : Jet ι L} (ha : Order 1 a) : a^(L+1) = 0 := by
  exact (ha.pow _).eq_zero

/-- Equation (G.3) in the actual quotient, for any operator preserving
the word-length filtration after multiplication by the positive-degree A. -/
theorem finite_solution (a : Jet ι L) (ha : Order 1 a) (J : Jet ι L →+ Jet ι L)
    (hJ : ∀ n x, Order n x → Order n (J x)) :
    let T : Jet ι L →+ Jet ι L := J.comp (AddMonoidHom.mulLeft a)
    Pulse.neumann T 1 L = 1 + T (Pulse.neumann T 1 L) := by
  intro T
  refine Pulse.neumann_fixed T 1 Order (order_any _) ?_ (fun _ h => h.eq_zero)
  intro n x hx
  change Order (n+1) (J (a*x))
  rw [Nat.add_comm]
  exact hJ _ _ (ha.mul hx)

/-- An explicit polynomial expression for an inverse, including the endpoint
inverses in Q. -/
def geometric {R : Type*} [Ring R] (L : ℕ) (u : R) : R :=
  ∑ i ∈ range (L+1), (1-u)^i

theorem geometric_inverse {R : Type*} [Ring R] (u : R) (hu : (1-u)^(L+1) = 0) :
    geometric L u * u = 1 ∧ u * geometric L u = 1 := by
  constructor
  · simpa only [geometric, hu, sub_zero, sub_sub_cancel] using geom_sum_mul_neg (1-u) (L+1)
  · simpa only [geometric, hu, sub_zero, sub_sub_cancel] using mul_neg_geom_sum (1-u) (L+1)

/-- The inverse bound from the geometric series. -/
theorem inverse_bound {R : Type*} [NormedRing R] (u ui : R) (h : u*ui = 1)
    (h1 : ‖(1 : R)‖ ≤ 1) (hu : ‖1-u‖ ≤ 1/2) : ‖ui‖ ≤ 2 := by
  have he : 1 + (1 - u)*ui = ui := by rw [sub_mul, one_mul, h]; abel
  have hh := (norm_add_le 1 ((1-u)*ui)).trans (add_le_add h1
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))))
  rw [he] at hh
  linarith

theorem geometric_bound (hρ : 0 < ρ) (u : Jet ι L) (hu : Order 1 (1-u))
    (hb : jetMass ρ (1-u) ≤ 1/2) : jetMass ρ (geometric L u) ≤ 2 := by
  let _ := jetNormedRing ι L hρ
  exact inverse_bound u _ (geometric_inverse u hu.nilpotent).2
    (weight_one (ι := ι) (L := L) (ρ := ρ)).le hb

/-- No full-series inverse is needed for the logarithmic derivative estimate.
The two unit constant coefficients and the single weighted bound for the
unperturbed expansion suffice. -/
theorem logarithmic_constant (hρ : 0 < ρ) (u v du dv : Series ι)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (hu' : weight L ρ (1-u) ≤ 1/2)
    (he : weight L ρ (v-u) ≤ 1/4)
    (hdu : ∀ i ≤ L, coeff i (du*u) = i • coeff i u)
    (hdv : ∀ i ≤ L, coeff i (dv*v) = i • coeff i v) :
    ∑ i ∈ range L, ρ^(i+1) * mass (coeff (i+1) dv - coeff (i+1) du) ≤
      20 * L * weight L ρ (v-u) := by
  have hu₁ := order_one_of_constant (L := L) u hu
  have hv₁ := order_one_of_constant (L := L) v hv
  have hmu : weight L ρ u ≤ 2 := by
    have h := weight_add (L := L) hρ.le (1 : Series ι) (-(1-u))
    rw [← sub_eq_add_neg, sub_sub_cancel, weight_neg, weight_one] at h
    linarith
  have hui := geometric_bound hρ (cut L u) hu₁ (by rwa [← map_one (cut L), ← map_sub, jetMass_cut])
  obtain ⟨ui, hui₀⟩ := cut_surjective L (geometric L (cut L u))
  obtain ⟨vi, hvi₀⟩ := cut_surjective L (geometric L (cut L v))
  rw [← hui₀, jetMass_cut] at hui
  apply logarithmic_cut hρ.le u v ui vi du dv _ _ _ hmu hui he hdu hdv
  · rw [map_mul, hui₀]; exact (geometric_inverse _ hu₁.nilpotent).1
  · rw [map_mul, hui₀]; exact (geometric_inverse _ hu₁.nilpotent).2
  · rw [map_mul, hvi₀]; exact (geometric_inverse _ hv₁.nilpotent).2

end FourierSchur.FreeWords

end
end

-- Free Words Polynomial
section

/-!
# Appendix G. Finite evaluation of the auxiliary polynomial

A finite w-expansion evaluates multiplicatively in a possibly noncommutative
algebra. This identifies the signed extrapolation product of formal series
with the ordered product evaluated at the numerical sine-squared nodes.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse

variable {ι R : Type*} [Ring R] {L M N : ℕ}

/-- A central series which is polynomial of degree at most N. -/
def Bounded (N : ℕ) (p : PowerSeries R) : Prop := ∀ i, N < i → coeff i p = 0

theorem Bounded.weaken {p : PowerSeries R} (h : Bounded M p) (h' : M ≤ N) :
    Bounded N p := by
  exact fun i hi => h _ (lt_of_le_of_lt h' hi)

theorem bounded_one : Bounded N (1 : PowerSeries R) := by
  intro i hi
  rw [coeff_one, if_neg (by omega)]

theorem Bounded.sub {p q : PowerSeries R} (h : Bounded N p) (g : Bounded N q) :
    Bounded N (p-q) := by
  intro i hi
  rw [map_sub, h i hi, g i hi, sub_zero]

theorem Bounded.mul {p q : PowerSeries R} (h : Bounded M p) (g : Bounded N q) :
    Bounded (M+N) (p*q) := by
  intro i hi
  rw [coeff_mul]
  refine sum_eq_zero fun a ha => ?_
  have he := mem_antidiagonal.mp ha
  by_cases hl : M < a.1
  · rw [h _ hl, zero_mul]
  · rw [g _ (by omega), mul_zero]

theorem Bounded.pow {p : PowerSeries R} (h : Bounded N p) (i : ℕ) : Bounded (i*N) (p^i) := by
  induction i with
  | zero => rw [pow_zero]; exact bounded_one
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

theorem bounded_ordered (f : ℕ → PowerSeries R) (n : ℕ) (hf : ∀ i, Bounded M (f i)) :
    Bounded (n*M) (ordered f n) := by
  induction n generalizing f with
  | zero => rw [ordered]; exact bounded_one
  | succ n ih =>
    rw [ordered, Nat.succ_mul, Nat.add_comm]
    exact (hf 0).mul (ih _ fun i => hf _)

theorem Bounded.dilate [Algebra ℂ R] {p : PowerSeries R} (hp : Bounded N p) (c : ℂ) :
    Bounded N (dilate c p) := by
  intro i hi
  rw [coeff_dilate, hp _ hi, smul_zero]

theorem bounded_extrapolate [Algebra ℂ R] {q : PowerSeries R} {u : Rˣ}
    (hq : Bounded N q) (hi : Bounded N (invOfUnit q u)) :
    Bounded ((2*L-1)*N) (extrapolate q u L) := by
  apply bounded_ordered
  intro i
  apply Bounded.dilate
  split <;> assumption

variable [Algebra ℂ R]

/-- Evaluation including all coefficients through the prescribed degree. -/
def eval (N : ℕ) (z : ℂ) (p : PowerSeries R) : R :=
  ∑ j ∈ range (N+1), z^j • coeff j p

@[simp]
theorem eval_one (z : ℂ) : eval N z (1 : PowerSeries R) = 1 := by
  rw [eval, sum_range_succ']
  simp [coeff_one]

theorem Bounded.eval_eq {p : PowerSeries R} (h : Bounded M p) (hle : M ≤ N) (z : ℂ) :
    eval N z p = eval M z p := by
  symm
  refine sum_subset (range_mono (Nat.add_le_add_right hle 1)) ?_
  intro j _ hj
  rw [h j (by simp only [mem_range] at hj; omega), smul_zero]

theorem eval_dilate (N : ℕ) (z c : ℂ) (p : PowerSeries R) :
    eval N z (dilate c p) = eval N (z*c) p := by
  simp [eval, coeff_dilate, mul_pow, smul_smul]

theorem eval_mul {p q : PowerSeries R} (hp : Bounded M p) (hq : Bounded N q) (z : ℂ) :
    eval (M+N) z (p*q) = eval M z p * eval N z q := by
  let s := range (M+1) ×ˢ range (N+1)
  let F (a : ℕ × ℕ) := (z^a.1 • coeff a.1 p) * (z^a.2 • coeff a.2 q)
  have he (i : ℕ) : z^i • coeff i (p*q) =
      ∑ a ∈ s, if a.1+a.2 = i then F a else 0 := by
    rw [coeff_mul, Finset.smul_sum, ← sum_filter]
    have hb : s.filter (fun a => a.1+a.2 = i) ⊆ antidiagonal i :=
      fun a ha => mem_antidiagonal.mpr (mem_filter.mp ha).2
    calc
      _ = ∑ a ∈ antidiagonal i, F a := by
        refine sum_congr rfl fun a ha => ?_
        unfold F
        rw [← mem_antidiagonal.mp ha, pow_add, smul_mul_smul_comm]
      _ = _ := by
        symm
        refine sum_subset hb fun a ha hna => ?_
        have hns : a ∉ s := fun h => hna (mem_filter.mpr ⟨h, mem_antidiagonal.mp ha⟩)
        simp only [s, mem_product, mem_range] at hns
        unfold F
        by_cases h : M < a.1
        · rw [hp _ h, smul_zero, zero_mul]
        · rw [hq _ (by omega), smul_zero, mul_zero]
  unfold eval
  simp_rw [he]
  rw [sum_comm, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← sum_product' _ _ (fun i j => (z^i • coeff i p) * (z^j • coeff j q))]
  refine sum_congr rfl fun a ha => ?_
  have h : a.1+a.2 ∈ range (M+N+1) := by
    simp only [mem_product, mem_range] at ha ⊢
    omega
  rw [sum_ite_eq, if_pos h]

theorem eval_ordered (f : ℕ → PowerSeries R) (n : ℕ) (hf : ∀ i, Bounded M (f i)) (z : ℂ) :
    eval (n*M) z (ordered f n) = ordered (fun i => eval M z (f i)) n := by
  induction n generalizing f with
  | zero => simp [ordered]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm, ordered, ordered,
      eval_mul (hf 0) (bounded_ordered _ n (fun i => hf (i+1))), ih _ (fun i => hf (i+1))]

/-- Evaluation at the actual nodes in lines 3 and 13 of Algorithm G.1. -/
theorem eval_extrapolate {q : PowerSeries R} {u : Rˣ} (hq : Bounded N q)
    (hi : Bounded N (invOfUnit q u)) (L : ℕ) (z : ℂ) :
    eval ((2*L-1)*N) z (extrapolate q u L) =
      ordered (fun j => eval N (z * node L (j+1))
        (if (j+1)%2 = 0 then invOfUnit q u else q)) (2*L-1) := by
  let f (j : ℕ) := dilate (node L (j+1))
    (if (j+1)%2 = 0 then invOfUnit q u else q)
  have hf : ∀ i, Bounded N (f i) := by
    intro i
    apply Bounded.dilate
    split <;> assumption
  rw [extrapolate, eval_ordered f _ hf]
  simp only [f, eval_dilate]

theorem eval_inverse {p q : PowerSeries R} (hp : Bounded M p) (hq : Bounded N q)
    (h : p*q = 1) (z : ℂ) : eval M z p * eval N z q = 1 := by
  rw [← eval_mul hp hq, h, eval_one]

section Budget

variable {A : Type*} [NormedRing A] {ρ : ℝ}

theorem Bounded.budget_eq {p : PowerSeries A} (h : Bounded M p) (hle : M ≤ N) :
    budget N ρ p = budget M ρ p := by
  symm
  refine sum_subset (range_mono (Nat.add_le_add_right hle 1)) ?_
  intro j _ hj
  rw [h j (by simp only [mem_range] at hj; omega), norm_zero, mul_zero]

theorem eval_norm [NormedAlgebra ℂ A] {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (p : PowerSeries A) : ‖eval N z p‖ ≤ budget N ρ p := by
  unfold eval
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz i) (norm_nonneg _)

end Budget
end FourierSchur.FreeWords

end
end

-- Grid Endpoint ODE
section

/-! # Lemma G.3. Cancelling the common negative-time propagation

Both curves solve the same left multiplication equation after time zero.
The comparison curve must retain the old initial value on its right.
Grönwall uniqueness then identifies the endpoint products.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridSymbol
open Set FreeWords
variable {ι : Type*} {L : ℕ} {ν ρ K : ℝ}

def specialize (L : ℕ) (E : ℕ → Field ι) (t θ : ℝ) (w : ℂ) : Jet ι L :=
  cut L (PowerSeries.mk fun n => E n t θ w)

theorem cancel_ode {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (E A U : ℝ → R) (h0 : U 0 = 1)
    (hE : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt E (A t * E t) t)
    (hU : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt U (A t * U t) t)
    (hEc : ContinuousOn E (Icc 0 1)) (hUc : ContinuousOn U (Icc 0 1))
    (hA : ∀ t ∈ Ico (0:ℝ) 1, ‖A t‖ ≤ K) :
    E 1 = U 1 * E 0 := by
  let D := fun t => E t - U t * E 0
  have hc : ContinuousOn D (Icc 0 1) := hEc.sub (hUc.mul continuousOn_const)
  have hd : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt D (A t * D t) (Ici t) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    exact ((hE t ht).sub ((hU t ht).mul_const (E 0))).congr_deriv (by
      dsimp [D]
      rw [mul_assoc,mul_sub])
  have hb : ∀ t ∈ Ico (0:ℝ) 1, ‖A t * D t‖ ≤ K * ‖D t‖ :=
    fun t ht => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _))
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f':=fun t => A t * D t) hc hd (by simp [D,h0]) hb 1 (by constructor <;> norm_num))

theorem cancel (hr : 0 < ρ) (E A : ℕ → Field ι) (U : ℝ → Series ι) (h0 : U 0 = 1)
    (hE : let _ := jetNormedRing ι L hr
          let _ := jetNormedAlgebra ι L hr
          ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt (fun x => specialize L E x (ν*x) 0)
            (specialize L A t (ν*t) 0 * specialize L E t (ν*t) 0) t)
    (hU : let _ := jetNormedRing ι L hr
          let _ := jetNormedAlgebra ι L hr
          ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt (fun x => cut L (U x))
            (specialize L A t (ν*t) 0 * cut L (U t)) t)
    (hEc : let _ := jetNormedRing ι L hr
           ContinuousOn (fun x => specialize L E x (ν*x) 0) (Icc 0 1))
    (hUc : let _ := jetNormedRing ι L hr
           ContinuousOn (fun x => cut L (U x)) (Icc 0 1))
    (hA : ∀ t ∈ Ico (0:ℝ) 1, jetMass ρ (specialize L A t (ν*t) 0) ≤ K) :
    specialize L E 1 (ν*1) 0 = cut L (U 1) * specialize L E 0 (ν*0) 0 := by
  let _ := jetNormedRing ι L hr
  let _ := jetNormedAlgebra ι L hr
  exact cancel_ode (K:=K) (fun x => specialize L E x (ν*x) 0)
    (fun x => specialize L A x (ν*x) 0) (fun x => cut L (U x))
    (by rw [h0,map_one]) hE hU hEc hUc hA

end FourierSchur.GridSymbol

end
end

-- Query Coefficients Defs
section

/-! # Proof of Lemma 6.1. Profiles after extraction of the small amplitude

The finite chart uses u+δt. The phase variable in the infinite chart
receives xδt, so x+θ is the actual affine time x(1+δt).
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCoefficients
open GridSymbol

inductive Profile
  | constant
  | finite (left : Bool) (u δ : ℝ)
  | infinite (x φ δ : ℝ)

def Valid : Profile → Prop
  | .constant => True
  | .finite _ _ δ | .infinite _ _ δ => |δ| ≤ 1/2

def logistic (u : ℝ) := (1 + Real.exp (-u))⁻¹

def value (p : Profile) (t θ : ℝ) : ℝ :=
  match p with
  | .constant => 1
  | .finite left u δ => if left then 1-logistic (u+δ*t) else -logistic (u+δ*t)
  | .infinite x φ δ => Transport.weight (x+θ) φ / (1+δ*t)

def base (p : Profile) (t : ℝ) : ℝ :=
  match p with
  | .constant => 1
  | .finite left u δ => if left then 1-logistic (u+δ*t) else -logistic (u+δ*t)
  | .infinite _ _ δ => (1+δ*t)⁻¹

def mode (p : Profile) (m : ℤ) : ℂ :=
  match p with
  | .infinite x φ _ => phase m (x-φ) / 3
  | _ => if m = 0 then 1 else 0

def coefficient (a : ℝ) (p : Profile) (m : ℤ) (t : ℝ) : ℂ :=
  ((a:ℂ) * mode p m) * base p t

theorem infinite_value (x φ δ t : ℝ) :
    value (.infinite x φ δ) t (x*δ*t) = Transport.weight (x*(1+δ*t)) φ / (1+δ*t) := by
  rw [value,show x+x*δ*t = x*(1+δ*t) by ring]

end FourierSchur.QueryCoefficients

end
end

-- Fock Unitary Extension
section

/-! Unitary extension from the invariant graph domain. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (F : Family E) {A : Module.End ℂ F.V} (G : Flow A)

theorem embedding_dense : DenseRange F.space.subtypeₗᵢ := by
  intro x
  refine closure_mono ?_ (Completion.denseRange_coe x)
  rintro _ ⟨v,rfl⟩
  exact ⟨F.incl v,rfl⟩

def extension : ℝ → Completion E ≃ₗᵢ[ℂ] Completion E :=
  full F.space.subtypeₗᵢ F.embedding_dense G

theorem extension_zero (x : Completion E) : F.extension G 0 x = x :=
  full_zero F.space.subtypeₗᵢ F.embedding_dense G x

theorem extension_add (s t : ℝ) (x : Completion E) :
    F.extension G (s+t) x = F.extension G s (F.extension G t x) :=
  full_add F.space.subtypeₗᵢ F.embedding_dense G s t x

theorem extension_continuous (x : Completion E) : Continuous (fun t => F.extension G t x) :=
  full_continuous F.space.subtypeₗᵢ F.embedding_dense G x

theorem extension_domain (t : ℝ) (x : F.V) :
    F.extension G t x.val = (G.U t x).val :=
  full_apply F.space.subtypeₗᵢ F.embedding_dense G t x

theorem extension_deriv (x : F.V) (t : ℝ) :
    HasDerivAt (fun s => F.extension G s x.val) (A (G.U t x)).val t := by
  have h := G.deriv x t
  rw [← G.commute] at h
  simp only [extension_domain]
  let e : F.V →ₗᵢ[ℝ] Completion E := {
    toLinearMap := F.space.subtypeₗᵢ.toLinearMap.restrictScalars ℝ
    norm_map' := fun _ => rfl }
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

end FourierSchur.FockUnitary.Family

end
end

-- Recursion Node Tensor List
section

/-! Expand the segmented costs of Section 3 into lists. The final
remainder slot is retained for ordinary overhead, including when it
has length zero. Capacities zero and one require no recursive calls. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion

variable {m W s n l a : ℕ} {B X : ℝ}

def segmentList (s n : ℕ) := List.replicate (n / s) s ++ [n % s]

def fourierList (l : ℕ) : List (ℕ × ℕ) :=
  if l ≤ 1 then [] else List.replicate 4 (l,l)

def tensorCalls (s a : ℕ) :=
  (segmentList s (a^2)).flatMap fourierList

def childList (W s : ℕ) (calls tensors : List ℕ) :=
  calls.map (fun c => (c,min W c)) ++ tensors.flatMap (tensorCalls s)

def invoice (f : ℕ → ℕ → ℝ) (z : List (ℕ × ℕ)) :=
  (z.map (fun i => f i.1 i.2)).sum

theorem segment_cover (s n : ℕ) :
    (segmentList s n).length = n/s+1 ∧ (segmentList s n).sum = n := by
  simp only [segmentList,List.length_append,List.length_replicate,List.length_singleton,
    List.sum_append,List.sum_replicate,smul_eq_mul,List.sum_singleton]
  exact ⟨trivial,Nat.div_add_mod' n s⟩

theorem segment_fit (hs : 0 < s) (hl : l ∈ segmentList s n) : l ≤ s ∧ l ≤ n := by
  rw [segmentList,List.mem_append,List.mem_replicate,List.mem_singleton] at hl
  rcases hl with ⟨h,rfl⟩|rfl
  · exact ⟨le_rfl, (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans
      (Nat.div_mul_le_self _ _)⟩
  · exact ⟨(Nat.mod_lt _ hs).le,Nat.mod_le _ _⟩

theorem invoice_flat {α : Type} (f : ℕ → ℕ → ℝ) (z : List α) (g : α → List (ℕ × ℕ)) :
    invoice f (z.flatMap g) = (z.map fun i => invoice f (g i)).sum := by
  induction z with
  | nil => simp [invoice]
  | cons a z ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,← ih]
    simp only [invoice,List.map_append,List.sum_append]

theorem invoice_four (f : ℕ → ℕ → ℝ) (l : ℕ) :
    invoice f (fourierList l) = 4 * (if l ≤ 1 then 0 else f l l) := by
  by_cases h : l ≤ 1
  · simp [h,invoice,fourierList]
  · simp only [h,invoice,fourierList,if_false,List.map_replicate,List.sum_replicate,
      nsmul_eq_mul]
    norm_num

theorem invoice_tensor (f : ℕ → ℕ → ℝ) (s a : ℕ) :
    invoice f (tensorCalls s a) =
      4 * packed (fun l => if l ≤ 1 then 0 else f l l) s (a^2) := by
  rw [tensorCalls,invoice_flat,segmentList,List.map_append,List.sum_append,List.map_replicate,
    List.sum_replicate,nsmul_eq_mul,List.map_singleton,List.sum_singleton,invoice_four,
    invoice_four,packed]
  ring

theorem child_equation (D : Node m W B) (X : ℝ) (f : ℕ → ℕ → ℝ)
    {calls tensors : List ℕ} (hc : List.ofFn D.d = calls) (ht : List.ofFn D.a = tensors) :
    invoice f (childList W (segmentSize (radius m W) X) calls tensors) =
      D.children X f := by
  subst calls tensors
  unfold childList
  rw [show ∀ u v, invoice f (u ++ v) = invoice f u + invoice f v from
      fun u v => by simp [invoice], invoice_flat]
  simp only [invoice,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Node.children]
  have e (a : ℕ) := invoice_tensor f (segmentSize (radius m W) X) a
  unfold invoice at e
  simp only [e,Finset.mul_sum]

theorem child_valid (D : Node m W B) (hm : 2 ≤ m) (hw : 1 ≤ W) (hx : 1 < X)
    {calls tensors : List ℕ} (hc : List.ofFn D.d = calls) (ht : List.ofFn D.a = tensors)
    {c : ℕ × ℕ} (h : c ∈ childList W (segmentSize (radius m W) X) calls tensors) :
    2 ≤ c.1 ∧ c.1 < m ∧ 1 ≤ c.2 ∧ c.2 ≤ c.1 ∧
      (c.2 = min W c.1 ∨ (c.2 = c.1 ∧ c.1 ≤ segmentSize (radius m W) X)) := by
  subst calls tensors
  rw [childList,List.mem_append,List.mem_map,List.mem_flatMap] at h
  rcases h with ⟨d,hd,rfl⟩|⟨u,_,hu⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
    exact ⟨D.nontrivial i,child_lt D hm i,le_min hw (le_trans (by decide) (D.nontrivial i)),
      min_le_right _ _,Or.inl rfl⟩
  · obtain ⟨k,hk,he⟩ := List.mem_flatMap.mp hu
    have hl := (segment_fit (size_pos _ _) hk).1
    have hb := size_lt (w:=W) hm hx
    by_cases h : k ≤ 1
    · simp [fourierList,h] at he
    · rw [fourierList,if_neg h,List.mem_replicate] at he
      obtain ⟨_,rfl⟩ := he
      exact ⟨by change 2 ≤ k; omega,lt_of_le_of_lt hl hb,by change 1 ≤ k; omega,
        le_rfl,Or.inr ⟨rfl,hl⟩⟩

def residueCost (p : ℝ) (s a : ℕ) :=
  ((segmentList s (a^2)).length : ℝ) * (a:ℝ) ^ (2+p)

theorem work_equation (D : Node m W B) (p X : ℝ)
    {tensors : List ℕ} (ht : List.ofFn D.a = tensors) :
    D.work p X = m * B +
      (tensors.map (residueCost p (segmentSize (radius m W) X))).sum * B := by
  subst tensors
  simp only [Node.work,List.map_ofFn,List.sum_ofFn,Function.comp_apply,residueCost,
    (segment_cover _ _).1,Nat.cast_add,Nat.cast_one]

end FourierSchur.RecursionNode

end
end

-- Fourier Code
section

/-! # Binary register layout for the coherent Fourier transform

The first unsigned register stores the length k. Each of the next n records
contains four unsigned fields. On input the first field is the image of the
entry and three fields are zero. On output these are (row P, column P, row Q,
column Q) in increasing entry order. Inactive records are zero. Coordinates
and images use zero-based indices, and fields are little-endian. The set of
coordinates of either tableau recovers its shape. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.FourierCode
open FourierSchur.Tableaux FourierSchur.Model FourierSchur.GateBounds

variable {n k w : ℕ}

/-- Flatten unsigned registers into consecutive little-endian bit blocks. -/
def pack (n w : ℕ) (f : Fin w → Fin (n+1)) : Bits (w * bits (n+1)) :=
  fun p =>
    let b := bits (n+1)
    if h : p.val / b < w then (f ⟨p.val / b,h⟩).val.testBit (p.val % b) else false

theorem at_bit (f : Fin w → Fin (n+1)) (i : Fin w) (j : Fin (bits (n+1)))
    (p : Fin (w * bits (n+1))) (hp : p.val = j.val + i.val * bits (n+1)) :
    pack n w f p = (f i).val.testBit j.val := by
  have hb : 0 < bits (n+1) := Nat.zero_lt_of_lt j.isLt
  have hd : p.val / bits (n+1) = i.val := by
    rw [hp, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.isLt, zero_add]
  have hm : p.val % bits (n+1) = j.val := by
    rw [hp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp [pack, hd, hm, i.isLt]

theorem pack_injective (n w : ℕ) : Function.Injective (pack n w) := by
  intro f g h
  funext i
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < bits (n+1)
  · have hpos : j + i.val * bits (n+1) < w * bits (n+1) := by
      have hi := Nat.mul_le_mul_right (bits (n+1)) i.isLt
      rw [Nat.succ_mul] at hi
      omega
    let p : Fin (w * bits (n+1)) := ⟨_,hpos⟩
    exact (at_bit f i ⟨j,hj⟩ p rfl).symm.trans
      ((congrFun h p).trans (at_bit g i ⟨j,hj⟩ p rfl))
  · have hsize : n+1 ≤ 2^j := (Nat.le_pow_clog (by decide : 1 < 2) (n+1)).trans
      (Nat.pow_le_pow_right (by decide) (not_lt.mp hj))
    rw [Nat.testBit_lt_two_pow ((f i).isLt.trans_le hsize),
      Nat.testBit_lt_two_pow ((g i).isLt.trans_le hsize)]

/-- The logical payload, before padding to capacity n. -/
abbrev Frame (n : ℕ) := Σ l : Fin (n+1), Fin l.val → Fin 4 → Fin l.val

def fields (x : Frame n) : Fin (n*4+1) → Fin (n+1) :=
  Fin.cases x.1 fun j =>
    let p : Fin n × Fin 4 := finProdFinEquiv.symm j
    if h : p.1.val < x.1.val then
      (x.2 ⟨p.1.val,h⟩ p.2).castLE x.1.isLt.le
    else 0

theorem first (x : Frame n) : fields x 0 = x.1 := rfl

theorem record (x : Frame n) (i : Fin n) (z : Fin 4) (h : i.val < x.1.val) :
    (fields x (finProdFinEquiv (i,z)).succ).val = (x.2 ⟨i.val,h⟩ z).val := by
  simp only [fields, Fin.cases_succ, Equiv.symm_apply_apply, dif_pos h, Fin.val_castLE]

theorem padding (x : Frame n) (i : Fin n) (z : Fin 4) (h : x.1.val ≤ i.val) :
    fields x (finProdFinEquiv (i,z)).succ = 0 := by
  simp only [fields, Fin.cases_succ, Equiv.symm_apply_apply, dif_neg (not_lt.mpr h)]

theorem fields_injective (n : ℕ) : Function.Injective (fields (n := n)) := by
  rintro ⟨l,f⟩ ⟨r,g⟩ h
  have hr : l = r := congrFun h 0
  subst r
  have eq : f = g := by
    funext i z
    apply Fin.ext
    let j : Fin n := ⟨i.val, by have := l.isLt; omega⟩
    have hf := record (n := n) ⟨l,f⟩ j z i.isLt
    have hg := record (n := n) ⟨l,g⟩ j z i.isLt
    rw [h] at hf
    exact hf.symm.trans hg
  rw [eq]

def images (x : Images n) : Frame n :=
  ⟨x.1,fun i z => if z = 0 then x.2 i else ⟨0,Nat.zero_lt_of_lt i.isLt⟩⟩

theorem images_injective (n : ℕ) : Function.Injective (images (n := n)) := by
  rintro ⟨l,g⟩ ⟨r,h⟩ e
  have hr : l = r := congrArg Sigma.fst e
  subst r
  have eq : g = h := by
    apply Equiv.ext
    intro i
    have hf := eq_of_heq (Sigma.mk.inj e).2
    simpa [images] using congrFun (congrFun hf i) (0 : Fin 4)
  rw [eq]

def coords (L : FourierLabel k) (i : Fin k) : Fin 4 → Fin k :=
  ![row (L.2.1.val.symm i), col (L.2.1.val.symm i),
    row (L.2.2.val.symm i), col (L.2.2.val.symm i)]

theorem shape_range {s : Shape k} (P : SYT s) (x : Fin k × Fin k) :
    x ∈ s.val ↔ ∃ i, (P.val.symm i).val = x := by
  constructor
  · intro hx
    exact ⟨P.val ⟨x,hx⟩, by rw [Equiv.symm_apply_apply]⟩
  · rintro ⟨i,rfl⟩
    exact (P.val.symm i).property

theorem coords_injective (k : ℕ) : Function.Injective (coords (k := k)) := by
  rintro ⟨s,P,Q⟩ ⟨t,R,S⟩ h
  have e₁ (i : Fin k) : (P.val.symm i).val = (R.val.symm i).val :=
    Prod.ext (congrFun (congrFun h i) 0) (congrFun (congrFun h i) 1)
  have e₂ (i : Fin k) : (Q.val.symm i).val = (S.val.symm i).val :=
    Prod.ext (congrFun (congrFun h i) 2) (congrFun (congrFun h i) 3)
  have hs : s = t := by
    apply Subtype.ext
    apply Finset.ext
    intro x
    rw [shape_range P, shape_range R]
    simp_rw [e₁]
  subst t
  have hP : P.val.symm = R.val.symm := Equiv.ext fun i => Subtype.ext (e₁ i)
  have hQ : Q.val.symm = S.val.symm := Equiv.ext fun i => Subtype.ext (e₂ i)
  have hP' : P = R := Subtype.ext (by simpa using congrArg Equiv.symm hP)
  have hQ' : Q = S := Subtype.ext (by simpa using congrArg Equiv.symm hQ)
  rw [hP',hQ']

def pairs (x : Pairs n) : Frame n := ⟨x.1,coords x.2⟩

theorem pairs_injective (n : ℕ) : Function.Injective (pairs (n := n)) := by
  rintro ⟨l,f⟩ ⟨r,g⟩ e
  have hr : l = r := congrArg Sigma.fst e
  subst r
  have hf : coords f = coords g := eq_of_heq (Sigma.mk.inj e).2
  rw [coords_injective l.val hf]

/-- One length field followed by n entry records, four fields per entry. -/
def code (n : ℕ) : GateBounds.Code (GateBounds.Images n) (GateBounds.Pairs n) where
  wires := (n*4+1) * bits (n+1)
  input := ⟨pack n _ ∘ fields ∘ images,
    (pack_injective n _).comp ((fields_injective n).comp (images_injective n))⟩
  output := ⟨pack n _ ∘ fields ∘ pairs,
    (pack_injective n _).comp ((fields_injective n).comp (pairs_injective n))⟩

theorem wires (n : ℕ) : (code n).wires = (n*4+1)*Nat.clog 2 (n+1) := rfl

theorem wires_le (hn : 1 ≤ n) : (code n).wires ≤ 5*n*bits (n+1) :=
  Nat.mul_le_mul_right _ (show n*4+1 ≤ 5*n by omega)

/-- The retained length occupies the same low bits on input and output. -/
theorem length_bits (l : Fin (n+1)) (g : Perm l.val) (L : FourierLabel l.val)
    (j : Fin (bits (n+1))) (p : Fin (code n).wires) (hp : p.val = j.val) :
    (code n).input ⟨l,g⟩ p = l.val.testBit j.val ∧
    (code n).output ⟨l,L⟩ p = l.val.testBit j.val := by
  have he : p.val = j.val + (0 : Fin (n*4+1)).val * bits (n+1) := by simp [hp]
  exact ⟨at_bit (fields (images (n := n) ⟨l,g⟩)) 0 j p he,
    at_bit (fields (pairs (n := n) ⟨l,L⟩)) 0 j p he⟩

/-- At an occupied slot the first input field stores the image. -/
theorem image_record (l : Fin (n+1)) (g : Perm l.val)
    (i : Fin n) (hi : i.val < l.val) :
    (fields (images (n := n) ⟨l,g⟩) (finProdFinEquiv (i, (0 : Fin 4))).succ).val =
    (g ⟨i.val,hi⟩).val := record (images (n := n) ⟨l,g⟩) i 0 hi

/-- Entry t of both output tableaux can be read directly from record t. -/
theorem pair_record (l : Fin (n+1)) (L : FourierLabel l.val)
    (i : Fin n) (hi : i.val < l.val) (z : Fin 4) :
    (fields (pairs (n := n) ⟨l,L⟩) (finProdFinEquiv (i,z)).succ).val =
    (coords L ⟨i.val,hi⟩ z).val := record (pairs (n := n) ⟨l,L⟩) i z hi

end FourierSchur.FourierCode

end
end

-- Uniform
section

/-! The uniform statement. Use reciprocal integer accuracy, then round any
admissible real tolerance down by a factor of at most two. Parameters are
binary. The circuit generator must describe the forward and adjoint lists. -/
set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.GateBounds FourierSchur.Recursion
namespace FourierSchur.Uniform

abbrev Instance := ℕ × ℕ × ℕ

def params : Computability.Encoding Instance Bool where
  encode x := Computability.encodeNat (Nat.pair x.1 (Nat.pair x.2.1 x.2.2))
  decode b := some ((Nat.unpair (Computability.decodeNat b)).1,
      Nat.unpair (Nat.unpair (Computability.decodeNat b)).2)
  decode_encode := by intro x; simp

def problem (t : ℕ → ℕ → Task) (x : Instance) : Task := t x.1 x.2.1

def generated (t : ℕ → ℕ → Task) (ok : ℕ → ℕ → Prop)
    (cost : ℕ → ℕ → ℝ) (C c : ℝ) : Prop :=
  ∃ (a : Instance → ℕ)
    (circs : ∀ x : Instance, Circuit ((problem t x).wires + a x)),
    Generation.Uniform params (fun x => (problem t x).wires + a x) circs ∧
    Generation.Uniform params (fun x => (problem t x).wires + a x)
      (fun x => dagger (circs x)) ∧
    ∀ x : Instance, ok x.1 x.2.1 → 10 ≤ x.2.2 →
      ((circs x).length : ℝ) ≤ cost x.1 x.2.1 *
        (C * Real.log (2 * (x.1 : ℝ) * x.2.2) ^ c) ∧
      ∀ u v, (problem t x).valid u v → ‖u‖ = 1 →
        ‖run (circs x) (clean _ (a x) u) - clean _ (a x) v‖ ≤ 1 / (x.2.2 : ℝ)

def statement (D : Data) (τ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    generated (fun n _ => full D n) (fun n v => 2 ≤ n ∧ v = 0)
      (fun n _ => (n:ℝ) ^ ((2+(τ-2))/2)) C c ∧
    generated (narrow D) (fun n v => 2 ≤ n ∧ 1 ≤ v) (weight (τ-2)) C c ∧
    generated (short D) (fun n v => 2 ≤ n ∧ 1 ≤ v) (weight (τ-2)) C c ∧
    generated (schur D) (fun n d => 2 ≤ n ∧ 2 ≤ d)
      (fun n d => (n:ℝ) * bits d + weight (τ-2) n d) C c

theorem accuracy {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1 / 10) :
    ∃ q : ℕ, 10 ≤ q ∧ 1 / (q:ℝ) ≤ ε ∧ 0 ≤ Real.log (2 * (n:ℝ) * q) ∧
      Real.log (2 * (n:ℝ) * q) ≤ 2 * Real.log (2 * n / ε) := by
  let q := ⌈1/ε⌉₊
  have hq : 1/ε ≤ (q:ℝ) := Nat.le_ceil _
  have hq' : (q:ℝ) < 1/ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h10 : (10:ℝ) ≤ q := (le_div_iff₀ he).mpr (by linarith) |>.trans hq
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < (q:ℝ) := by linarith
  refine ⟨q, by exact_mod_cast h10, (div_le_iff₀ hq0).mpr ?_, Real.log_nonneg ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ he).mp hq
  · nlinarith
  · have hv : 1 ≤ 1/ε := (le_div_iff₀ he).mpr (by linarith)
    have hz : 2 * (n:ℝ) * q ≤ (2 * n / ε)^2 := by
      rw [show 2 * (n:ℝ) / ε = 2 * n * (1/ε) by ring, mul_pow]
      have h1 : (q:ℝ) ≤ (2 * n) * (1/ε)^2 := by
        have hsq : 1 / ε ≤ (1 / ε)^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (1/ε))]
      rw [sq (2 * (n:ℝ)), mul_assoc (2 * (n:ℝ)) (2 * n)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h := Real.log_le_log (by positivity) hz
    rwa [Real.log_pow, Nat.cast_ofNat] at h

theorem specialize {t : ℕ → ℕ → Task} {ok : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}
    {C c ε : ℝ} {n v : ℕ} (h : generated t ok cost C c) (hC : 0 < C) (hc : 0 < c)
    (ho : ok n v) (hw : 0 ≤ cost n v)
    (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    (t n v).both (cost n v * ((C * 2^c) * Real.log (2*n/ε)^c)) ε := by
  obtain ⟨q,hq,heq,hl,hu⟩ := accuracy hn he he'
  obtain ⟨a,f,_,_,h⟩ := h
  obtain ⟨hg,hf⟩ := h (n,v,q) ho hq
  apply GateBounds.reverse
  refine ⟨a (n,v,q), f (n,v,q), hg.trans ?_,
      fun x y hxy hx => (hf x y hxy hx).trans heq⟩
  have hr := Real.rpow_le_rpow hl hu hc.le
  have hp : 0 ≤ Real.log (2*n/ε) := by linarith
  rw [Real.mul_rpow (by norm_num) hp] at hr
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hC.le) hw

theorem to_instances {D : Data} {τ : ℝ} (h : statement D τ) : GateTheorem D τ := by
  obtain ⟨C,c,hC,hc,hf,hw,hh,hs⟩ := h
  refine ⟨C * 2^c,c,by positivity,hc,?_⟩
  intro n d w ε hn hd hv he he'
  have hwt (v : ℕ) : 0 ≤ weight (τ-2) n v := by
    have := radius_nonneg n v
    unfold weight
    positivity
  exact ⟨specialize hf hC hc ⟨hn,rfl⟩ (by positivity) hn he he',
    specialize hw hC hc ⟨hn,hv⟩ (hwt w) hn he he',
    specialize hh hC hc ⟨hn,hv⟩ (hwt w) hn he he',
    specialize hs hC hc ⟨hn,hd⟩ (add_nonneg (by positivity) (hwt d)) hn he he'⟩

end FourierSchur.Uniform

end
end

-- Grid Cutoff Extension
section

/-! # Appendix G. Extending a coefficient from nonnegative times

The Taylor coefficients are right derivatives on the original closed
interval. The estimates apply to arbitrary real normed vector spaces,
including a finite family of complex modes with its sum norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridCutoff
open Set Finset

variable {L n p : ℕ} {P t : ℝ}

theorem flat_left (hp : p ≤ degree L) (ht : t ≤ -1) : iteratedDeriv p (g L) t = 0 := by
  have e : EqOn (g L) (fun _ => 0) (Iio (-1)) := fun _ hx => left L (le_of_lt hx)
  have hh := (e.iteratedDeriv_of_isOpen isOpen_Iio p).closure
    ((smooth_to hp).continuous_iteratedDeriv' p)
    ((contDiff_const (𝕜:=ℝ)).continuous_iteratedDeriv' p)
  rw [closure_Iio] at hh
  rw [hh ht,iteratedDeriv_const]
  simp

theorem flat_right (hp : p ≤ degree L) (hp' : 0 < p) (ht : 0 ≤ t) :
    iteratedDeriv p (g L) t = 0 := by
  have e : EqOn (g L) (fun _ => 1) (Ioi 0) := fun _ hx => right L (le_of_lt hx)
  have hh := (e.iteratedDeriv_of_isOpen isOpen_Ioi p).closure
    ((smooth_to hp).continuous_iteratedDeriv' p)
    ((contDiff_const (𝕜:=ℝ)).continuous_iteratedDeriv' p)
  rw [closure_Ioi] at hh
  rw [hh ht,iteratedDeriv_const,if_neg hp'.ne']

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def poly (n : ℕ) (f : ℝ → E) := taylorWithinEval f n (Icc 0 1) 0

theorem poly_deriv (hp : p ≤ n) (f : ℝ → E) :
    iteratedDeriv p (poly n f) = poly (n-p) (iteratedDerivWithin p f (Icc 0 1)) := by
  induction p generalizing n f with
  | zero => simp
  | succ p ih =>
    obtain _|n := n
    · omega
    have he : deriv (poly (n+1) f) = poly n (derivWithin f (Icc 0 1)) :=
      funext fun x => (hasDerivAt_taylorWithinEval_succ (x₀:=0) (x:=x)
        (s:=Icc 0 1) f n).deriv
    rw [iteratedDeriv_succ',he,ih (by omega),iteratedDerivWithin_succ',Nat.succ_sub_succ_eq_sub]

theorem poly_smooth (n p : ℕ) (f : ℝ → E) : ContDiff ℝ p (poly n f) := by
  have he : poly n f = fun x => ∑ k ∈ range (n+1),
      ((k.factorial:ℝ)⁻¹ * (x-0)^k) • iteratedDerivWithin k f (Icc 0 1) 0 :=
    funext fun x => taylor_within_apply f n (Icc 0 1) 0 x
  rw [he]
  fun_prop

theorem poly_origin (hp : p ≤ n) (f : ℝ → E) :
    iteratedDeriv p (poly n f) 0 = iteratedDerivWithin p f (Icc 0 1) 0 := by
  rw [poly_deriv hp,poly,taylorWithinEval_self]

theorem within_add (i p : ℕ) (f : ℝ → E) :
    iteratedDerivWithin i (iteratedDerivWithin p f (Icc 0 1)) (Icc 0 1) =
      iteratedDerivWithin (i+p) f (Icc 0 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDerivWithin_succ,ih,Nat.succ_add,iteratedDerivWithin_succ]

theorem poly_bound (hp : p ≤ n) (hP : 0 < P) (ht : |t| * P ≤ 1)
    (f : ℝ → E) (hf : ∀ j ≤ n, ‖iteratedDerivWithin j f (Icc 0 1) 0‖ ≤ P^(j+1)) :
    ‖iteratedDeriv p (poly n f) t‖ ≤
      P^(p+1) * ∑ i ∈ range (n-p+1), (i.factorial:ℝ)⁻¹ := by
  rw [poly_deriv hp,poly,taylor_within_apply,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  have hin := mem_range.mp hi
  have hf' := hf (i+p) (by omega)
  rw [norm_smul,within_add,sub_zero,norm_mul,norm_pow,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (i.factorial:ℝ)⁻¹),Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hf' (by positivity)).trans ?_
  calc
    _ = (P^(p+1) * (i.factorial:ℝ)⁻¹) * (|t| * P)^i := by
      rw [mul_pow,add_assoc,pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) ht)

def tail (L : ℕ) (P : ℝ) (f : ℝ → E) (t : ℝ) :=
  g L (P*t) • poly (4*L) f t

theorem tail_smooth (hp : p ≤ 4*L) (P : ℝ) (f : ℝ → E) :
    ContDiff ℝ p (tail L P f) := by
  have hg := smooth_to (L:=L) (p:=p) (by unfold degree; omega)
  exact (hg.comp (contDiff_const.mul contDiff_id)).smul (poly_smooth _ _ _)

theorem tail_zero (L : ℕ) (hP : 0 < P) (f : ℝ → E) (ht : t ≤ -1/P) :
    tail L P f t = 0 := by
  rw [tail,left L (show P*t ≤ -1 by rw [mul_comm]; exact (le_div_iff₀ hP).mp ht),zero_smul]

theorem tail_origin (hp : p ≤ 4*L) (hP : 0 < P) (f : ℝ → E) :
    iteratedDeriv p (tail L P f) 0 = iteratedDerivWithin p f (Icc 0 1) 0 := by
  have he : EqOn (tail L P f) (poly (4*L) f) (Ioi 0) := by
    intro x hx
    rw [tail,right _ (mul_nonneg hP.le (le_of_lt hx)),one_smul]
  have hh := (he.iteratedDeriv_of_isOpen isOpen_Ioi p).closure
    ((tail_smooth hp P f).continuous_iteratedDeriv' p)
    ((poly_smooth _ _ f).continuous_iteratedDeriv' p)
  rw [closure_Ioi] at hh
  exact (hh (mem_Ici.mpr le_rfl)).trans (poly_origin hp f)

end FourierSchur.GridCutoff

end
end

-- Grid Seed Profiles
section

/-! # G.3. Scalar symbols of the cutoff and the three frequency modes -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords Finset
variable {ι : Type*} {N L : ℕ} {B P : ℝ}

theorem scalar_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ N f) {p : ℕ} (hp : p ≤ N) :
    iteratedDeriv p (fun t => (f t:ℂ)) = fun t => Complex.ofReal (iteratedDeriv p f t) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ,ih (by omega),iteratedDeriv_succ]
    funext t
    exact ((hf.differentiable_iteratedDeriv p (Nat.cast_lt.mpr hp) t).hasDerivAt.ofReal_comp).deriv

theorem derivative_price (hp : 0 ≤ P) (hB : P ≤ B) (p : ℕ) :
    P^(p+1) ≤ P * p.factorial * B^p := by
  have h : (1:ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [pow_succ']
  exact mul_le_mul (le_mul_of_one_le_right hp h) (pow_le_pow_left₀ hp hB p)
    (pow_nonneg hp p) (by positivity)

theorem cutoff_bound (hL : 4 ≤ L) (hB : (L:ℝ)^4 ≤ B) :
    Bound (4*L) B 0 True ((L:ℝ)^4) (fun t _ _ => (GridCutoff.g L t : ℂ) • (1 : Poly ι)) := by
  let f := fun t => (GridCutoff.g L t : ℂ)
  have hs : ContDiff ℝ (4*L:ℕ) f := Complex.ofRealCLM.contDiff.comp (GridCutoff.smooth hL)
  have hz : True → ∀ t ≤ -1, f t = 0 := fun _ t ht => by simp [f,GridCutoff.left L ht]
  have hh : ∀ p ≤ 4*L, ∀ t ≤ 1, ‖iteratedDeriv p f t‖ ≤ (L:ℝ)^4 * p.factorial * B^p := by
    intro p hp t _
    unfold f
    rw [scalar_derivative (GridCutoff.smooth hL) hp,Complex.norm_real]
    have h := GridCutoff.derivative_bound hL hp t
    rw [pow_mul] at h
    exact h.trans (derivative_price (by positivity) hB p)
  simpa [f] using Bound.single f 0 0 (1 : Poly ι) mass_one.le
    (show Int.natAbs 0 ≤ 0 by decide) hs hz (by positivity) hh

theorem frequency_bound (hp : 0 ≤ P) (hB : P ≤ B) (c : ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℂ)
    (hs : ∀ m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ N (a m))
    (hc : ∀ t θ, (c t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, Complex.exp ((m:ℂ)*Complex.I*θ) * a m t)
    (hb : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ N, ∀ t ≤ 1, ‖iteratedDeriv p (a m) t‖ ≤ P^(p+1)) :
    Bound N B 1 False (3*P) (fun t θ _ => (c t θ:ℂ) • (1:Poly ι)) := by
  let s := Icc (-1:ℤ) 1
  let F := fun m : ℤ => atom (a m) m 0 (1 : Poly ι)
  have hm : ∀ m ∈ s, Bound N B 1 False P (F m) := by
    intro m hm
    have hn : m.natAbs ≤ 1 := by
      obtain ⟨_,_⟩ := mem_Icc.mp hm
      omega
    exact Bound.single (a m) m 0 (1 : Poly ι) mass_one.le hn (hs m hm)
      (fun h => False.elim h) hp
      (fun p h t ht => (hb m hm p h t ht).trans (derivative_price hp hB p))
  have he : (∑ m ∈ s, F m) = fun t θ (_ : ℂ) => (c t θ:ℂ) • (1:Poly ι) := by
    funext t θ w
    simp only [Finset.sum_apply,F,atom,phase,pow_zero,one_mul,hc,sum_smul]
    rfl
  have hw : ∑ _m ∈ s, P = 3*P := by
    rw [sum_const,nsmul_eq_mul,show s.card = 3 by decide]
    norm_num
  rw [← he,← hw]
  exact Bound.sum s F (fun _ => P) hm

end FourierSchur.GridSeed

end
end

-- Grid Primitive
section

/-!
# Lemma G.3, uniform bounds on the Fourier jet

Induct over the power of w. Each step spends one derivative in the source
and another in integration by parts. The estimate includes derivatives of
the resulting primitive.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridPrimitive
variable {f : ℝ → ℂ} {p : ℕ} {ν M : ℝ}

theorem source_smooth (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ p f) :
    ContDiff ℝ p ((if j = 0 then f else 0) - deriv (J ν m j f)) := by
  have h : ContDiff ℝ p (if j = 0 then f else 0) := by
    split
    · exact hf
    exact contDiff_const
  exact h.sub (diff_deriv (J_smooth _ _ _ hf))

theorem source_zero (ν : ℝ) (m : ℤ) (j : ℕ) (hz : ∀ t ≤ -1, f t = 0) :
    ∀ t ≤ -1, ((if j = 0 then f else 0) - deriv (J ν m j f)) t = 0 := by
  intro t ht
  rw [Pi.sub_apply,flat_deriv (J_zero ν m j hz) t ht,sub_zero]
  split
  · exact hz _ ht
  rfl

theorem source_norm (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ p f) (hM : 0 ≤ M)
    (hfM : ∀ t ≤ 1, ‖iteratedDeriv p f t‖ ≤ M)
    (hjM : ∀ t ≤ 1, ‖iteratedDeriv (p+1) (J ν m j f) t‖ ≤ 12^(j+1)*M) :
    ∀ t ≤ 1, ‖iteratedDeriv p ((if j = 0 then f else 0) - deriv (J ν m j f)) t‖ ≤
      2*(12^(j+1)*M) := by
  intro t ht
  have hs : ContDiff ℝ p (if j = 0 then f else 0) := by
    split
    · exact hf
    exact contDiff_const
  have hsM : ‖iteratedDeriv p (if j = 0 then f else 0) t‖ ≤ M := by
    split
    · exact hfM t ht
    rw [iteratedDeriv_const_zero,norm_zero]
    exact hM
  have hle : M ≤ 12^(j+1)*M := by
    exact le_mul_of_one_le_left hM (one_le_pow₀ (by norm_num))
  rw [iteratedDeriv_sub hs.contDiffAt (diff_deriv (J_smooth ν m j hf)).contDiffAt,
    ← iteratedDeriv_succ',two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hsM.trans hle) (hjM t ht))

theorem J_norm (hν : 0 ≤ ν) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ (p+2*j : ℕ) f)
    (hz : ∀ t ≤ -1, f t = 0) (hM : ∀ q ≤ p+2*j, ∀ t ≤ 1, ‖iteratedDeriv q f t‖ ≤ M) :
    ∀ t ≤ 1, ‖iteratedDeriv p (J ν m j f) t‖ ≤ 12^(j+1)*M := by
  have hM₀ : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Nat.zero_le _) 1 le_rfl)
  induction j generalizing p with
  | zero =>
    intro t ht
    rw [J,base_iterated _ (diff_le hf (by omega)) hz,pow_one]
    exact (norm_base ν m (flat_iterated hz p) (hM p (by omega)) t ht).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hM₀)
  | succ j ih =>
    by_cases hm : m = 0
    · subst m
      intro t _
      rw [J_mode_zero ν j hf.continuous,iteratedDeriv_const_zero,norm_zero]
      positivity
    have h₁ := source_smooth ν m j (diff_le hf (show p+1 ≤ p+2*(j+1) by omega))
    have h₂ := source_zero ν m j hz
    have h₃ : ∀ q ≤ p+1, ∀ t ≤ 1,
        ‖iteratedDeriv q ((if j = 0 then f else 0) - deriv (J ν m j f)) t‖ ≤
          2*(12^(j+1)*M) := by
      intro q hq
      refine source_norm ν m j (diff_le hf (by omega)) hM₀ (hM q (by omega)) ?_
      exact ih (diff_le hf (by omega)) (fun r hr => hM r (by omega))
    intro t ht
    refine (norm_base_scale_iterated hν hm h₁ h₂ h₃ t ht).trans ?_
    rw [pow_succ (12:ℝ) (j+1)]
    have h₄ : 0 ≤ 12^(j+1)*M := by positivity
    linarith only [h₄]

end FourierSchur.GridPrimitive

end
end

-- Grid Primitive Partial
section

/-!
# The exact endpoint term for truncated Fourier primitives

The last coefficient is retained, including its order-one correction,
before restricting the identity to the transport characteristic.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridPrimitive
open Finset
variable {ν : ℝ}

def partialSum (ν : ℝ) (m : ℤ) (d : ℕ) (f : ℝ → ℂ) (w : ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ range d, w^j * J ν m j f t

theorem partial_hasDerivAt (_hν : 0 ≤ ν) (m : ℤ) {d : ℕ} (_hd : 0 < d)
    (f : ℝ → ℂ) (hf : Continuous f) (w : ℂ) (t : ℝ) :
    HasDerivAt (partialSum ν m d f w) (∑ j ∈ range d, w^j * deriv (J ν m j f) t) t := by
  refine HasDerivAt.fun_sum (A := fun j u => w^j * J ν m j f u) (fun j _ => ?_)
  have hf₀ : ContDiff ℝ (0:ℕ) f := by simpa using hf
  have h₁ : ContDiff ℝ 1 (J ν m j f) := by simpa using J_smooth ν m j hf₀
  exact ((h₁.differentiable one_ne_zero t).hasDerivAt).const_mul _

theorem partial_eq (hν : 0 ≤ ν) (m : ℤ) {d : ℕ} (hd : 0 < d)
    (f : ℝ → ℂ) (hf : Continuous f) (w : ℂ) (t : ℝ) :
    ((a ν : ℂ) + w) * (∑ j ∈ range d, w^j * deriv (J ν m j f) t) +
        (m : ℂ) * Complex.I * (b ν : ℂ) * partialSum ν m d f w t =
      ((a ν : ℂ) + w) * f t + w^d *
        (deriv (J ν m (d-1) f) t - (if d = 1 then f t else 0)) := by
  unfold partialSum
  change 1 ≤ d at hd
  induction d, hd using Nat.le_induction with
  | base =>
    simp only [sum_range_one,pow_zero,one_mul,Nat.sub_self,if_true,pow_one]
    linear_combination J_eq_zero ν m hf t
  | succ d hd ih =>
    have h := J_eq_succ hν m (d-1) hf t
    have he : (d-1 = 0) ↔ (d = 1) := by omega
    simp only [Nat.sub_add_cancel hd,he] at h
    rw [sum_range_succ,sum_range_succ (fun j => w^j * J ν m j f t),Nat.add_sub_cancel,
      if_neg (show d+1 ≠ 1 by omega),sub_zero,pow_succ]
    linear_combination ih + w^d * h

theorem affine_deriv (x h y τ : ℝ) :
    HasDerivAt (fun s => x+s*h*y) (h*y) τ := by
  simpa using (((hasDerivAt_id' τ).mul_const h).mul_const y).const_add x

theorem trajectory_hasDerivAt (hν : 0 ≤ ν) (m : ℤ) {d : ℕ} (hd : 0 < d)
    (f : ℝ → ℂ) (hf : Continuous f) (w t θ h τ : ℝ) :
    HasDerivAt
      (fun s : ℝ => Complex.exp ((m:ℂ) * Complex.I * (↑(θ+s*h*b ν) : ℂ)) *
        partialSum ν m d f w (t+s*h*(a ν+w)))
      ((h : ℂ) * Complex.exp ((m:ℂ) * Complex.I * (↑(θ+τ*h*b ν) : ℂ)) *
        (((a ν : ℂ) + w) * f (t+τ*h*(a ν+w)) + (w:ℂ)^d *
          (deriv (J ν m (d-1) f) (t+τ*h*(a ν+w)) -
            (if d = 1 then f (t+τ*h*(a ν+w)) else 0)))) τ := by
  have he := (((affine_deriv θ h (b ν) τ).ofReal_comp).const_mul
    ((m:ℂ)*Complex.I)).cexp
  have hu := (partial_hasDerivAt hν m hd f hf w (t+τ*h*(a ν+w))).scomp τ
    (affine_deriv t h (a ν+w) τ)
  rw [← partial_eq hν m hd f hf w (t+τ*h*(a ν+w))]
  convert he.mul hu using 1 <;> try rfl
  simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add]
  ring

end FourierSchur.GridPrimitive

end
end
