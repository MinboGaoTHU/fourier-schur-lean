import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr

-- Encoding
section

/-! # Signed transposition and capacity accounting for §5

Rows and columns in the transposed representation are reindexed by the original
tableaux. Its contents are negated, and the exchange relation is unchanged.
For the recursive encoder we count *all* nodes, including leaves. A bound for
the sum of capped areas is sharper than a bound on the initial area m*w. -/

set_option autoImplicit false
namespace FourierSchur.Encoding
open Equiv

noncomputable section
section Transpose
variable {n : ℕ} {T : Type*} [DecidableEq T]

/-- Scalar sign, also used for the list of entries read in row order. -/
def parity (g : Perm (Fin n)) : ℝ := ((Perm.sign g : ℤ) : ℝ)

theorem parity_mul (g h : Perm (Fin n)) :
    parity (g * h) = parity g * parity h := by
  simp [parity]

theorem parity_sq (g : Perm (Fin n)) : parity g * parity g = 1 := by
  rcases Int.units_eq_one_or (Perm.sign g) with h | h <;> simp [parity, h]

def adjacent (i : Fin n) : Perm (Fin (n+1)) := swap i.castSucc i.succ

theorem parity_adjacent (i : Fin n) : parity (adjacent i) = -1 := by
  have h : i.castSucc ≠ i.succ := by intro h; simpa using congrArg Fin.val h
  simp [parity, adjacent, Perm.sign_swap h]

/-- Entry of (B.1) in row P and column Q, in tableau coordinates. The test on
the row-reading permutation is false for all P if the exchange is not standard. -/
def youngEntry (read : T → Perm (Fin (n+1))) (ct : T → Fin (n+1) → ℝ)
    (i : Fin n) (P Q : T) : ℝ :=
  let a := ct Q i.succ - ct Q i.castSucc
  if P = Q then a⁻¹
  else if read P = adjacent i * read Q then Real.sqrt (1 - (a⁻¹)^2)
  else 0

theorem transpose_adjacent (read : T → Perm (Fin (n+1)))
    (ct : T → Fin (n+1) → ℝ) (i : Fin n) (P Q : T) :
    youngEntry read ct i P Q =
      parity (read P) * parity (read Q) * parity (adjacent i) *
        youngEntry read (fun U j => -ct U j) i P Q := by
  have h : -ct Q i.succ - -ct Q i.castSucc = -(ct Q i.succ - ct Q i.castSucc) := by ring
  simp only [youngEntry, h, inv_neg, neg_sq, parity_adjacent]
  split
  · subst P
    rw [parity_sq]
    ring
  · split
    · rename_i e
      rw [e, parity_mul, parity_adjacent, mul_assoc (-1), parity_sq]
      ring
    · ring

/-- Lemma 5.4 for the normalized coefficients of (2.3). Input from B.1 consists
of two representations specified only on adjacent transpositions, in original
and transposed coordinates respectively. The common basis is a finite type of
tableaux. The scalar `z` can in particular be `sqrt (f^λ / k!)`. -/
theorem transpose_fourier [Fintype T] (read : T → Perm (Fin (n+1)))
    (ct : T → Fin (n+1) → ℝ)
    (ρ ρt : Perm (Fin (n+1)) →* Matrix T T ℝ)
    (hρ : ∀ (i : Fin n) P Q, ρ (adjacent i) P Q = youngEntry read ct i P Q)
    (hρt : ∀ (i : Fin n) P Q, ρt (adjacent i) P Q =
      youngEntry read (fun U j => -ct U j) i P Q)
    (g : Perm (Fin (n+1))) (P Q : T) (z : ℝ) :
    z * ρ g P Q =
      parity (read P) * parity (read Q) * parity g * (z * ρt g P Q) := by
  let S := Set.range (@adjacent n)
  have hg : g ∈ Submonoid.closure S := by
    rw [show Submonoid.closure S = ⊤ from Perm.mclosure_swap_castSucc_succ n]
    trivial
  have main : ∀ U V, ρ g U V =
      parity (read U) * parity (read V) * parity g * ρt g U V := by
    induction hg using Submonoid.closure_induction with
    | mem g h =>
      obtain ⟨i, rfl⟩ := h
      intro U V
      rw [hρ, hρt]
      exact transpose_adjacent read ct i U V
    | one =>
      intro U V
      have one : parity (1 : Perm (Fin (n+1))) = 1 := by simp [parity]
      simp only [map_one, Matrix.one_apply, one]
      split
      · subst U
        simp [parity_sq]
      · simp
    | mul x y _ _ hx hy =>
      intro U V
      rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro W _
      rw [hx, hy, parity_mul]
      calc
        _ = parity (read W) * parity (read W) *
            (parity (read U) * parity (read V) * (parity x * parity y) *
              (ρt x U W * ρt y W V)) := by ring
        _ = _ := by rw [parity_sq, one_mul]
  rw [main]
  ring

/-- For a fixed shape, transposition changes row order by a fixed permutation
of cells. The comparison with the row-reading permutation after exchanging
entries is unaffected. The contents are computed directly from the coordinates. -/
theorem transpose_coordinates (read : T → Perm (Fin (n+1)))
    (cell : T → Fin (n+1) → ℕ × ℕ) (τ : Perm (Fin (n+1)))
    (i : Fin n) (P Q : T) :
    youngEntry (fun U => read U * τ)
      (fun U j => ((cell U j).1 : ℝ) - (cell U j).2) i P Q =
    youngEntry read (fun U j => -(((cell U j).2 : ℝ) - (cell U j).1)) i P Q := by
  simp [youngEntry, ← mul_assoc, neg_sub]

/-- At length zero both rows of the transform are evaluated at the unique
group element and its sign is positive. -/
theorem transpose_empty [Fintype T] (read : T → Perm (Fin 0))
    (ρ ρt : Perm (Fin 0) →* Matrix T T ℝ) (g : Perm (Fin 0)) (P Q : T) (z : ℝ) :
    z * ρ g P Q =
      parity (read P) * parity (read Q) * parity g * (z * ρt g P Q) := by
  have he : ∀ x : Perm (Fin 0), x = 1 := fun x => Equiv.ext (fun i => Fin.elim0 i)
  rw [he g, he (read P), he (read Q)]
  simp [parity]

end Transpose
end

section Geometry
/-- Upward division, used for the half cut, its boundary, and the capped width. -/
def up (a b : ℕ) := (a+b-1)/b

theorem up_bounds (a b : ℕ) (hb : 0 < b) :
    a ≤ b * up a b ∧ b * up a b < a + b := by
  have h := Nat.div_add_mod (a+b-1) b
  have hr := Nat.mod_lt (a+b-1) hb
  unfold up
  omega

theorem up_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < up a b := by
  have h := (up_bounds a b hb).1
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z, mul_zero] at h
  omega

/-- Constants for both the boundary decoder in Algorithm 5.2 and the final
inverse extension in Algorithm 5.3. These hold before charging any Fourier
calls. The second inequality counts three copies of the boundary height Δ. -/
theorem boundary {B M u v : ℕ} (hb : 16 ≤ B) (hu : B ≤ u) (hm : u ≤ M) :
    8 * up u B ≤ u ∧
    B * (3 * up u B * min v (up (2*M) u)) ≤ 18*M := by
  have hd : B * up u B ≤ 2*u := by
    have := (up_bounds u B (by omega)).2
    omega
  have hw : u * min v (up (2*M) u) ≤ 3*M := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_right _ _))
    have := (up_bounds (2*M) u (by omega)).2
    omega
  constructor
  · have := Nat.mul_le_mul_right (up u B) hb
    omega
  · calc
      _ = 3 * (B * up u B) * min v (up (2*M) u) := by ring
      _ ≤ 3 * (2*u) * min v (up (2*M) u) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
      _ = 6 * (u * min v (up (2*M) u)) := by ring
      _ ≤ 18*M := by omega

/-- All local area inequalities for a nonleaf oriented rectangle. -/
structure Cut (B m s v u p w : ℕ) : Prop where
  upper : 4*u ≤ 3*s
  lower : 4*p ≤ 3*s
  upper_pos : 0 < u
  lower_pos : 0 < p
  width_pos : 0 < w
  width : w ≤ v
  allowance : B * (u*v + p*w) ≤ (B+4) * (s*v)
  budget : p*w ≤ 6 * min m (s*v)
  transposeUpper : B^2 ≤ 4*u ∧ v ≤ 3*u
  transposeLower : B^2 ≤ 4*p ∧ w ≤ 3*p
  rowCut : 1 ≤ up u B ∧ 8 * up u B ≤ u ∧ u < s ∧ s ≤ 2*u ∧ u ≤ min m (s*v)

/-- The exact integer parameters of Algorithm 5.1 and Algorithm 5.2. -/
theorem cut {B m s v : ℕ} (hb : 16 ≤ B) (hv : 0 < v) (ho : v ≤ s)
    (hs : B^2 < s) (hm : s ≤ m) :
    Cut B m s v (up s 2) (s - up s 2 + 2 * up (up s 2) B)
      (min v (up (2 * min m (s*v)) (up s 2))) := by
  let u := up s 2
  let M := min m (s*v)
  let D := up u B
  let w := min v (up (2*M) u)
  let p := s - u + 2 * D
  change Cut B m s v u p w
  have hu : s ≤ 2*u ∧ 2*u < s+2 := up_bounds s 2 (by decide)
  have hB : 16*B ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hb
  have huB : B ≤ u := by omega
  have hv' : s ≤ s*v := Nat.le_mul_of_pos_right _ hv
  have hsM : s ≤ M := le_min hm hv'
  have huM : u ≤ M := by omega
  have hD : 8*D ≤ u := (boundary (v := v) hb huB huM).1
  have hDp : 0 < D := up_pos (by omega) (by omega)
  have hD' : B * D ≤ 2*s := by
    have h : B*D < u+B := (up_bounds u B (by omega)).2
    omega
  have hwp : 0 < w := lt_min hv (up_pos (by omega) (by omega))
  have hw : w ≤ v := min_le_left _ _
  have hw' : u * w ≤ 3*M := by
    apply le_trans (Nat.mul_le_mul_left _ (min_le_right _ _))
    have := (up_bounds (2*M) u (by omega)).2
    omega
  have hp : p = s - u + 2 * D := rfl
  refine ⟨by omega, by omega, by omega, by omega, hwp, hw, ?_, ?_, by omega, by omega, by omega⟩
  · calc
      _ ≤ B * (u*v + p*v) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _)
      _ = (B * (u+p))*v := by ring
      _ = (B * (s+2*D))*v := by rw [show u+p = s+2*D by omega]
      _ ≤ ((B+4) * s)*v := Nat.mul_le_mul_right _ (by linarith only [hD'])
      _ = _ := by ring
  · exact (Nat.mul_le_mul_right w (show p ≤ 2*u by omega)).trans (by
      rw [mul_assoc]
      change 2 * (u * w) ≤ 6*M
      omega)
end Geometry

section Recursion

/-- Algorithm 5.1, oriented before descending. Children whose argument order
was reversed use the signed conversion at lines 10–12. The indices are
available depth, oriented height, width and sum of capped areas. An internal
node certificate records both conversion preconditions and the exact split. -/
inductive Plan (B m W : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | leaf {d s v : ℕ} (hv : 0 < v) (hor : v ≤ s) (hm : s ≤ m)
      (hw : v ≤ W) (hs : s ≤ B^2) :
      Plan B m W (d+1) s v (min m (s*v))
  | node {d s v u p w a b : ℕ} (hv : 0 < v) (hor : v ≤ s) (hm : s ≤ m)
      (hw : v ≤ W) (hs : B^2 < s)
      (hu : u = up s 2) (hp : p = s-u+2*up u B)
      (hw' : w = min v (up (2*min m (s*v)) u))
      (hc : Cut B m s v u p w)
      (upper : Plan B m W d (max u v) (min u v) a)
      (lower : Plan B m W d (max p w) (min p w) b) :
      Plan B m W (d+1) s v (min m (s*v)+a+b)

theorem oriented_area (s v : ℕ) : max s v * min s v = s*v := by
  rcases le_total s v with h|h
  · rw [max_eq_right h, min_eq_left h, mul_comm]
  · rw [max_eq_left h, min_eq_right h]

theorem child_depth {d s v y z : ℕ} (h : s*v*3^(d+1) < 4^(d+1))
    (hy : 4*y ≤ 3*s) (hz : z ≤ v) :
    max y z * min y z * 3^d < 4^d := by
  rw [oriented_area]
  rw [pow_succ, pow_succ] at h
  have h₁ := Nat.mul_le_mul_right (3^d) (Nat.mul_le_mul hy hz)
  linarith only [h, h₁]

/-- Sufficient depth. All widths, capacities and the two admissibility
conditions for the transposition branch are maintained in the tree. -/
theorem plan_exists {B m W d s v : ℕ} (hb : 16 ≤ B)
    (hv : 0 < v) (ho : v ≤ s) (hm : s ≤ m) (hw : v ≤ W)
    (hd : s*v*3^d < 4^d) : ∃ a, Plan B m W d s v a := by
  induction d generalizing s v with
  | zero =>
    have ht : 0 < s*v := Nat.mul_pos (by omega) hv
    simp only [pow_zero, mul_one] at hd
    omega
  | succ d ih =>
    by_cases hs : s ≤ B^2
    · exact ⟨_, .leaf hv ho hm hw hs⟩
    have hs' := Nat.lt_of_not_le hs
    let u := up s 2
    let p := s-u+2*up u B
    let w := min v (up (2*min m (s*v)) u)
    have h : Cut B m s v u p w := cut hb hv ho hs' hm
    have hu := h.upper
    have hp := h.lower
    have hw' := h.width
    obtain ⟨a, ha⟩ := ih (lt_min h.upper_pos hv) (by omega) (by omega) (by omega)
      (child_depth hd hu le_rfl)
    obtain ⟨b, hbb⟩ := ih (lt_min h.lower_pos h.width_pos) (by omega) (by omega) (by omega)
      (child_depth hd hp hw')
    exact ⟨_, .node hv ho hm hw hs' rfl rfl rfl h ha hbb⟩

/-- Total capped area, first in terms of the oriented area, then in terms
of the capacity alone. The second estimate charges only right subtrees by
area, using the 6M bound on each such root. -/
theorem plan_mass {B m W d s v a : ℕ} (plan : Plan B m W d s v a)
    (hb : 16 ≤ B) (hd : 8*d ≤ B) :
    B*a ≤ d*(B+8*d)*(s*v) ∧ a ≤ 12*d^2*m := by
  induction plan with
  | @leaf d s v hv hor hm hw hs =>
    have hsm : min m (s*v) ≤ s*v := min_le_right _ _
    have hmm : min m (s*v) ≤ m := min_le_left _ _
    constructor
    · refine (Nat.mul_le_mul_left B hsm).trans (Nat.mul_le_mul_right (s*v) ?_)
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · refine hmm.trans (Nat.le_mul_of_pos_left _ ?_)
      exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  | @node d s v u p w a b hv hor hm hw hs hu hp hw' hc upper lower iha ihb =>
    have h₀ : 8*d ≤ B := by omega
    obtain ⟨ha, ha'⟩ := iha h₀
    obtain ⟨hb', _⟩ := ihb h₀
    rw [oriented_area] at ha hb'
    have hsmall : min m (s*v) ≤ s*v := min_le_right _ _
    have hcap : min m (s*v) ≤ m := min_le_left _ _
    constructor
    · have factor : (B+8*d)*(u*v+p*w) ≤ (B+8*(d+1))*(s*v) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
        calc
          _ = (B+8*d) * (B * (u*v+p*w)) := by ring
          _ ≤ (B+8*d) * ((B+4)*(s*v)) := Nat.mul_le_mul_left _ hc.allowance
          _ = ((B+8*d)*(B+4))*(s*v) := by ring
          _ ≤ (B*(B+8*(d+1)))*(s*v) := Nat.mul_le_mul_right _ (by linarith only [h₀])
          _ = _ := by ring
      have hnow := Nat.mul_le_mul (show B ≤ B+8*(d+1) by omega) hsmall
      have hnext := Nat.mul_le_mul_left d factor
      linarith only [ha, hb', hnow, hnext]
    · have hright : b ≤ 12*d*m := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
        refine hb'.trans ?_
        calc
          _ ≤ d*(2*B)*(6*m) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
              (hc.budget.trans (Nat.mul_le_mul_left _ hcap))
          _ = _ := by ring
      linarith only [ha', hcap, hright, Nat.zero_le m, Nat.zero_le (d*m)]
end Recursion

/-- Twelve levels per unit of the logarithmic precision budget suffice for
a root area bounded by m² with m ≤ 4^L. -/
theorem logarithmic_depth {m w L : ℕ} (hL : 0 < L) (hw : w ≤ m) (hm : m ≤ 4^L) :
    m*w*3^(12*L) < 4^(12*L) := by
  calc
    _ ≤ (4^L*4^L)*3^(12*L) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hm (hw.trans hm))
    _ = ((4*4)*3^12)^L := by rw [mul_pow, mul_pow, pow_mul]
    _ < (4^12)^L := Nat.pow_lt_pow_left (by decide) (by omega)
    _ = _ := by rw [pow_mul]

theorem specialize_plan {m w L C a : ℕ} (hL : 4 ≤ L) (hc : 3458*C ≤ L^3)
    (plan : Plan (L^5) m w (12*L) m w a) :
    a ≤ 1728*L^2*m ∧ m+a ≤ 1729*L^2*m ∧
      ∀ calls : ℕ, L^5*calls ≤ C*(m+a) → 2*calls ≤ m := by
  have hb : 16 ≤ L^5 := le_trans (by decide : 16 ≤ 4^5) (Nat.pow_le_pow_left hL _)
  have hd : 8*(12*L) ≤ L^5 := by
    have ht : 96 ≤ L^4 := le_trans (by decide : 96 ≤ 4^4) (Nat.pow_le_pow_left hL _)
    rw [show 8*(12*L) = 96*L by ring, pow_succ]
    exact Nat.mul_le_mul_right L ht
  have ha : a ≤ 1728*L^2*m := by
    convert (plan_mass plan hb hd).2 using 1
    ring
  have hsmall : m ≤ L^2*m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hsum : m+a ≤ 1729*L^2*m := by linarith only [ha, hsmall]
  refine ⟨ha, hsum, ?_⟩
  intro calls h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L^5 by omega)
  calc
    _ = 2*(L^5*calls) := by ring
    _ ≤ 2*(C*(1729*L^2*m)) := Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_left _ hsum))
    _ = (3458*C)*(L^2*m) := by ring
    _ ≤ L^3*(L^2*m) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

/-- Quantitative form of the Fourier-capacity argument in Proposition 3.2.
The local constant C accounts for extension/transpose calls and the final
Vₘ†. A call allowance C·M/B at each node and C·m/B at the root gives
total capacity at most m/2, independently of the initial width. -/
theorem capacity_contraction {m w L C : ℕ} (hL : 4 ≤ L) (hw : w ≤ m)
    (hw' : 0 < w) (hm : m ≤ 4^L) (hc : 3458*C ≤ L^3) :
    ∃ a, Plan (L^5) m w (12*L) m w a ∧ a ≤ 1728*L^2*m ∧
      ∀ calls : ℕ, L^5*calls ≤ C*(m+a) → 2*calls ≤ m := by
  have hb : 16 ≤ L^5 := le_trans (by decide : 16 ≤ 4^5) (Nat.pow_le_pow_left hL _)
  obtain ⟨a, plan⟩ := plan_exists hb hw' hw le_rfl le_rfl
    (logarithmic_depth (by omega) hw hm)
  have bound := specialize_plan hL hc plan
  exact ⟨a, plan, bound.1, bound.2.2⟩

/-- Proposition 3.2 cost summation with separate local bills. Each node has
a capacity M, a total Fourier-call capacity F, a sum of squared alphabets S,
and other gates g. The final root conversion is charged independently. -/
theorem aggregate_cost {m w L C P : ℕ} (hL : 4 ≤ L)
    (hc : 3458*C ≤ L^3)
    {ι : Type*} (nodes : Finset ι) (M F S g : ι → ℕ)
    (fc sc gc : ℕ) (hfc : L^5*fc ≤ C*m) (hsc : sc ≤ P*m) (hgc : gc ≤ P*m)
    (hf : ∀ i ∈ nodes, L^5*F i ≤ C*M i)
    (hs : ∀ i ∈ nodes, S i ≤ P*M i)
    (hg : ∀ i ∈ nodes, g i ≤ P*M i)
    (plan : Plan (L^5) m w (12*L) m w (∑ i ∈ nodes, M i)) :
    2*(fc + ∑ i ∈ nodes, F i) ≤ m ∧
    sc + ∑ i ∈ nodes, S i ≤ P*(1729*L^2*m) ∧
    gc + ∑ i ∈ nodes, g i ≤ P*(1729*L^2*m) := by
  obtain ⟨_, hsum, hbound⟩ := specialize_plan hL hc plan
  have total (A : ι → ℕ) (a : ℕ) (ha : a ≤ P*m)
      (h : ∀ i ∈ nodes, A i ≤ P*M i) :
      a + ∑ i ∈ nodes, A i ≤ P*(1729*L^2*m) := by
    apply le_trans _ (Nat.mul_le_mul_left P hsum)
    rw [mul_add, Finset.mul_sum]
    exact Nat.add_le_add ha (Finset.sum_le_sum h)
  refine ⟨?_, total S sc hsc hs, total g gc hgc hg⟩
  have hfull : L^5*(fc+∑ i ∈ nodes, F i) ≤ C*(m+∑ i ∈ nodes, M i) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact Nat.add_le_add hfc (Finset.sum_le_sum hf)
  exact hbound _ hfull

/-- Aspect ratios behind the maximum-alphabet bound (5.4), with D equal
to r in the permutation encoder. The extension uses an even larger D. -/
theorem alphabet_size {M r v W : ℕ} (ha : M ≤ r*v)
    (hv : v ≤ W) (ho : v ≤ 3*r) :
    M ≤ r*W ∧ M^2 ≤ 3*M*r^2 := by
  refine ⟨ha.trans (Nat.mul_le_mul_left _ hv), ?_⟩
  calc
    _ = M*M := sq M
    _ ≤ M*(r*(3*r)) := Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_left _ ho))
    _ = _ := by ring

section Paired
open Matrix

variable {Λ I : Type*} {T : Λ → Type*} [Fintype I] [∀ t, DecidableEq (T t)]

/-- The input from Lemmas D.1–D.2 for one retained length. The columns of
the matrix units are indexed by standard tableaux, the matrix itself by
words. D denotes the square root of the tensorized letter weight. -/
structure WeightedUnits (T : Λ → Type*) (I : Type*) [Fintype I]
    [∀ t, DecidableEq (T t)] where
  E : ∀ t, T t → T t → Matrix I I ℂ
  D : Matrix I I ℂ
  z : Λ → ℂ
  nonzero : ∀ t, z t ≠ 0
  adjoint : ∀ t i j, (E t i j)ᴴ = E t j i
  product : ∀ t i j k l, E t i j * E t k l = if j = k then E t i l else 0
  disjoint : ∀ t r, t ≠ r → ∀ i j k l, E t i j * E r k l = 0
  hermitian : Dᴴ = D
  commute : ∀ t i j, D * E t i j = E t i j * D
  character : ∀ t i, trace (E t i i * D * D) = star (z t) * z t

/-- Equation (5.2), as a two-word amplitude matrix. -/
noncomputable def paired (A : WeightedUnits T I) (t : Λ) (P Q : T t) : Matrix I I ℂ :=
  (A.z t)⁻¹ • (A.E t P Q * A.D)

theorem off_diagonal (A : WeightedUnits T I) (t : Λ) (i j : T t) (h : i ≠ j) :
    trace (A.E t i j * A.D * A.D) = 0 := by
  have hi : A.E t i i * A.E t i j = A.E t i j := by rw [A.product, if_pos rfl]
  calc
    _ = trace (A.E t i i * (A.E t i j * A.D * A.D)) := by rw [← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hi]
    _ = trace (A.E t i j * A.D * A.D * A.E t i i) := Matrix.trace_mul_comm _ _
    _ = 0 := by
      rw [Matrix.mul_assoc, A.commute, ← Matrix.mul_assoc, Matrix.mul_assoc (A.E t i j),
        A.commute, ← Matrix.mul_assoc, A.product, if_neg (Ne.symm h), Matrix.zero_mul,
        Matrix.zero_mul, Matrix.trace_zero]

/-- Distinct Fourier shapes give orthogonal columns of W. -/
theorem paired_distinct (A : WeightedUnits T I) (t r : Λ) (h : t ≠ r)
    (P Q : T t) (S U : T r) :
    trace ((paired A t P Q)ᴴ * paired A r S U) = 0 := by
  rw [paired, paired, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, A.hermitian,
    A.adjoint, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc A.D,
    A.disjoint t r h, Matrix.mul_zero, Matrix.zero_mul, smul_zero, smul_zero, Matrix.trace_zero]

/-- Within each shape the complete Gram matrix of (5.2) is the identity. -/
theorem paired_gram (A : WeightedUnits T I) (t : Λ) (P Q S U : T t) :
    trace ((paired A t P Q)ᴴ * paired A t S U) = if P = S ∧ Q = U then 1 else 0 := by
  rw [paired, paired, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, A.hermitian,
    A.adjoint, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc A.D,
    A.product, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  by_cases h : P = S
  · rw [if_pos h, A.commute]
    by_cases e : Q = U
    · subst U
      rw [A.character, if_pos ⟨h,rfl⟩, star_inv₀, ← mul_assoc, mul_comm (star (A.z t))⁻¹,
        mul_assoc, inv_mul_cancel_left₀ (star_ne_zero.mpr (A.nonzero t)), inv_mul_cancel₀ (A.nonzero t)]
    · rw [off_diagonal A t Q U e, mul_zero, mul_zero, if_neg (fun a => e a.2)]
  · simp [h]

end Paired

section PermutationEncoding

/-- On the zero-collision branch of Algorithm 5.3 the input permutation
can be uniquely recovered by matching letters in the two words. -/
theorem recover_permutation {I A : Type*} {x : I → A} (hx : Function.Injective x)
    {g h : Perm I} (hgh : ∀ i, x (g⁻¹ i) = x (h⁻¹ i)) : g = h := by
  apply inv_injective
  exact Equiv.ext fun i => hx (hgh i)

/-- For every halving in Algorithm 5.3, the lower alphabet has the slack
needed in the exponent of (5.8). Here j denotes half the current alphabet. -/
theorem halving_slack {r B j : ℕ} (hb : 1 ≤ B) (hj : r + up r B ≤ j) :
    2*j ≤ 4*B*(j-r) := by
  have hu := (up_bounds r B hb).1
  have hr : r ≤ B*(j-r) := hu.trans (Nat.mul_le_mul_left _ (by omega))
  have hd : j-r ≤ B*(j-r) := Nat.le_mul_of_pos_left _ hb
  rw [mul_assoc]
  omega

/-- A lower bound on a product of overlaps, with losses additive. -/
theorem overlap_product {ι : Type*} (s : Finset ι) (f : ι → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hp : ∀ i ∈ s, 0 ≤ f i) (hf : ∀ i ∈ s, 1-δ ≤ f i) :
    1-(s.card:ℝ)*δ ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hi := hf i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hpos : 0 ≤ ∏ j ∈ s, f j :=
      Finset.prod_nonneg fun j hj => hp j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert h, Finset.card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
    by_cases hd : 1 ≤ δ
    · apply le_trans _ (mul_nonneg (hp i (Finset.mem_insert_self _ _)) hpos)
      have hc : 0 ≤ (s.card:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ
      linarith only [hc, hd]
    · calc
        _ ≤ (1-δ)*(1-(s.card:ℝ)*δ) := by
          have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg δ)
          linarith only [hc]
        _ ≤ (1-δ)*(∏ j ∈ s, f j) := mul_le_mul_of_nonneg_left hs (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right hi hpos

/-- The product bound used in Appendix D.4 after dividing the two binomial
coefficients. Each ratio is at least 1 − 2j/s. -/
theorem initialization_product {k : ℕ} {s : ℝ} (hs : 0 < s) (hk : (k:ℝ) ≤ s) :
    1 - (k:ℝ)*(2*k/s) ≤ ∏ j ∈ Finset.range k, (s-j)/(s+j) := by
  have hj : ∀ j ∈ Finset.range k, (j:ℝ) ≤ (k:ℝ) := fun j h =>
    Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp h))
  have hδ : 0 ≤ 2*(k:ℝ)/s := div_nonneg
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hs.le
  have h := overlap_product (Finset.range k) (fun j => (s-j)/(s+j)) (2*k/s) hδ
  rw [Finset.card_range] at h
  apply h
  · intro j hj'
    exact div_nonneg (sub_nonneg.mpr ((hj j hj').trans hk)) (add_nonneg hs.le (Nat.cast_nonneg _))
  · intro j hj'
    have hpos : 0 < s+(j:ℝ) := add_pos_of_pos_of_nonneg hs (Nat.cast_nonneg _)
    rw [← div_self hs.ne', ← sub_div, div_le_div_iff₀ hs hpos]
    have h1 := mul_le_mul_of_nonneg_left (hj j hj') hs.le
    have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) j)
    linarith only [h1,h2]

/-- The inequality in (5.8) and its additive version for repeated halving.
Here a,b are the numerator and denominator exponents of each cell, and h
denotes j+1−height. -/
theorem restriction_product {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (h : ℕ)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (hpos : 0 < h)
    (ha : ∀ i ∈ s, h ≤ a i) (hb : ∀ i ∈ s, a i ≤ b i) :
    (1-q^h)^s.card ≤ ∏ i ∈ s, (1-q^(a i))/(1-q^(b i)) ∧
    1-(s.card:ℝ)*q^h ≤ ∏ i ∈ s, (1-q^(a i))/(1-q^(b i)) := by
  have h0 : 0 ≤ 1-q^h := sub_nonneg.mpr (pow_le_one₀ hq hq'.le)
  have each : ∀ i ∈ s, 1-q^h ≤ (1-q^(a i))/(1-q^(b i)) := by
    intro i hi
    have hbi := hpos.trans_le ((ha i hi).trans (hb i hi))
    apply (le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hq hq' hbi.ne'))).mpr
    have h1 := pow_le_pow_of_le_one hq hq'.le (ha i hi)
    have h2 := mul_nonneg h0 (pow_nonneg hq (b i))
    linarith only [h1,h2]
  constructor
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => h0) each
  · exact overlap_product s _ _ (pow_nonneg hq _) (fun i hi => h0.trans (each i hi)) each

end PermutationEncoding

section Rectangle
variable {s v : ℕ}

/-- Coordinates start at zero. The full rectangle is `Fin s × Fin v`. -/
abbrev Cell (s v : ℕ) := Fin s × Fin v

/-- Keys for the column-order completion in Appendix D.3. Their ranks,
rather than the keys themselves, are entries of the completed tableau. -/
def completionKey (shape : Finset (Cell s v)) (P : Cell s v → ℕ) (x : Cell s v) : ℕ :=
  if x ∈ shape then P x else shape.card + (x.2 : ℕ)*s + (x.1 : ℕ)

def rank {α : Type*} [Fintype α] (f : α → ℕ) (x : α) : ℕ :=
  (Finset.univ.filter fun y => f y < f x).card

theorem rank_lt {α : Type*} [Fintype α] {f : α → ℕ} {x y : α} (h : f x < f y) :
    rank f x < rank f y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans h
  · intro hsub
    have h' := hsub (show x ∈ Finset.univ.filter (fun z => f z < f y) by simp [h])
    simp at h'

theorem rank_bijection {α : Type*} [Fintype α] {f : α → ℕ} (hf : Function.Injective f) :
    Function.Bijective (fun x => (⟨rank f x, by
      apply Finset.card_lt_card
      exact Finset.filter_ssubset.mpr ⟨x, Finset.mem_univ _, lt_irrefl _⟩⟩ : Fin (Fintype.card α))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro x y e
  have heq : rank f x = rank f y := congrArg Fin.val e
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · exact False.elim ((rank_lt h).ne heq)
  · exact hf h
  · exact False.elim ((rank_lt h).ne heq.symm)

theorem column_key_lt {shape : Finset (Cell s v)} {P : Cell s v → ℕ}
    {x y : Cell s v} (hx : x ∉ shape) (hy : y ∉ shape) (h : x.2 < y.2) :
    completionKey shape P x < completionKey shape P y := by
  have hmul := Nat.mul_le_mul_right s (show (x.2:ℕ)+1 ≤ (y.2:ℕ) from h)
  rw [Nat.add_mul, one_mul] at hmul
  simp only [completionKey, if_neg hx, if_neg hy]
  omega

/-- The column-order completion is still a standard tableau. Its restriction
to the original shape preserves every entry, and its remaining entries are
ordered by column. This is the combinatorial padding step of Lemma 5.2. -/
theorem complete_rectangle (shape : Finset (Cell s v)) (P : Cell s v → ℕ)
    (hshape : ∀ x y, x ≤ y → y ∈ shape → x ∈ shape)
    (hbound : ∀ x ∈ shape, P x < shape.card)
    (hinj : Set.InjOn P (↑shape))
    (hmono : ∀ x y, x < y → y ∈ shape → P x < P y) :
    let f := completionKey shape P
    Function.Injective f ∧ StrictMono (rank f) ∧
    (∀ x ∈ shape, rank f x = P x) ∧
    (∀ x ∉ shape, ∀ y ∉ shape, x.2 < y.2 → rank f x < rank f y) := by
  let f := completionKey shape P
  have low (x : Cell s v) (hx : x ∈ shape) : f x = P x := if_pos hx
  have high (x : Cell s v) (hx : x ∉ shape) :
      f x = shape.card+(x.2:ℕ)*s+(x.1:ℕ) := if_neg hx
  have first (x y : Cell s v) (hx : x ∈ shape) (hy : y ∉ shape) : f x < f y := by
    rw [low x hx, high y hy]
    have := hbound x hx
    omega
  have col (x y : Cell s v) (hx : x ∉ shape) (hy : y ∉ shape) (h : x.2 < y.2) :
      f x < f y := column_key_lt hx hy h
  have inj : Function.Injective f := by
    intro x y e
    by_cases hx : x ∈ shape
    · by_cases hy : y ∈ shape
      · rw [low x hx, low y hy] at e
        exact hinj hx hy e
      · exact False.elim ((first x y hx hy).ne e)
    · by_cases hy : y ∈ shape
      · exact False.elim ((first y x hy hx).ne e.symm)
      · rcases lt_trichotomy x.2 y.2 with h|h|h
        · exact False.elim ((col x y hx hy h).ne e)
        · rw [high x hx, high y hy, h] at e
          exact Prod.ext (Fin.ext (Nat.add_left_cancel e)) h
        · exact False.elim ((col y x hy hx h).ne e.symm)
  refine ⟨inj, ?_, ?_, fun x hx y hy h => rank_lt (col x y hx hy h)⟩
  · intro x y hxy
    apply rank_lt
    change f x < f y
    by_cases hy : y ∈ shape
    · rw [low x (hshape x y hxy.le hy), low y hy]
      exact hmono x y hxy hy
    by_cases hx : x ∈ shape
    · exact first x y hx hy
    have h := hxy.le
    rcases lt_or_eq_of_le h.2 with ht|ht
    · exact col x y hx hy ht
    have hr : x.1 < y.1 := lt_of_le_of_ne h.1 (fun e => hxy.ne (Prod.ext e ht))
    rw [high x hx, high y hy, ht]
    exact Nat.add_lt_add_left hr _
  · intro x hx
    have image : shape.image P = Finset.range shape.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_range.mpr (hbound z hz)
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    let S := Finset.univ.filter (fun y => f y < f x)
    have eq : S.image f = Finset.range (P x) := by
      ext j
      constructor
      · intro hj
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_range, ← low x hx]
        exact (Finset.mem_filter.mp hy).2
      · intro hj
        have hj' := (Finset.mem_range.mp hj).trans (hbound x hx)
        have hj'' : j ∈ shape.image P := by rw [image]; exact Finset.mem_range.mpr hj'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj''
        refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, low y hy⟩
        rw [low y hy, low x hx]
        exact Finset.mem_range.mp hj
    change S.card = P x
    rw [← Finset.card_image_of_injective S inj, eq, Finset.card_range]

end Rectangle

section Extension
/-- For a decreasing shape of size at most M, every added row fits the
capped width in Algorithm 5.2. -/
theorem lower_rows_fit {u M v : ℕ} {f : ℕ → ℕ} (h : Antitone f)
    (hu : 0 < u) (hsize : ∑ i ∈ Finset.range (u+1), f i ≤ M)
    (hwidth : f 0 ≤ v) (j : ℕ) (hj : u ≤ j) : f j ≤ min v (up (2*M) u) := by
  refine le_min ((h (Nat.zero_le j)).trans hwidth) ?_
  apply Nat.le_of_mul_le_mul_left _ hu
  calc
    _ ≤ (u+1)*f j := Nat.mul_le_mul_right _ (Nat.le_succ u)
    _ = ∑ _i ∈ Finset.range (u+1), f j := by simp
    _ ≤ ∑ i ∈ Finset.range (u+1), f i := Finset.sum_le_sum fun i hi =>
      h (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hj)
    _ ≤ M := hsize
    _ ≤ 2*M := by omega
    _ ≤ _ := (up_bounds (2*M) u hu).1

/-- The overflow branch is contained in the bad-width subspace. No converse
is used about the width of states that pass the length test. -/
theorem length_overflow {Δ v : ℕ} (f : ℕ → ℕ) (h : Antitone f)
    (hover : 2*Δ*v < ∑ i ∈ Finset.range (2*Δ), f i) : v < f 0 := by
  by_contra! hv
  have ht : ∑ i ∈ Finset.range (2*Δ), f i ≤ ∑ _i ∈ Finset.range (2*Δ), v :=
    Finset.sum_le_sum fun i _ => (h (Nat.zero_le i)).trans hv
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at ht
  exact hover.not_ge ht

/-- Explicit bound on D·|h| after clearing the denominator Δ. -/
theorem extension_parameters {u s v M B L : ℕ} (hs : s ≤ 2*u) (hv : v ≤ 3*u)
    (hb : 0 < B) (hM : M ≤ s*v) :
    M ≤ (s+v)^2 ∧ (s+v)*L^2 ≤ 5*B*L^2*up u B := by
  constructor
  · exact hM.trans (by nlinarith [Nat.zero_le (s*v), Nat.zero_le (s^2), Nat.zero_le (v^2)])
  · have h := (up_bounds u B hb).1
    have h₀ : s+v ≤ 5*B*up u B := by rw [mul_assoc]; omega
    exact (Nat.mul_le_mul_right (L^2) h₀).trans_eq (by ring)

end Extension
end FourierSchur.Encoding

end

-- Design Gram
section

/-! # Lemma 7.3. Overlap estimates for the normalized permutation vectors

Deleting the first slot of a permutation either frees its letter or
forces the letter of one of the remaining slots. Counting the fixed words
in this way gives a rising factorial and a uniform bound on Gram rows. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignGram
open Finset Equiv
open scoped Classical InnerProductSpace

variable {d t : ℕ}

abbrev W (d t : ℕ) := Fin t → Fin d
abbrev V (d t : ℕ) := EuclideanSpace ℂ (W d t × W d t)

def scale (d t : ℕ) : ℝ := (Real.sqrt ((d:ℝ)^t))⁻¹

def e (d t : ℕ) (π : Perm (Fin t)) : V d t :=
  WithLp.toLp 2 fun q => if q.1 = q.2 ∘ π then (scale d t : ℂ) else 0

theorem e_apply (π : Perm (Fin t)) (i j : W d t) :
    e d t π (i,j) = if i = j ∘ π then (scale d t : ℂ) else 0 := rfl

def fixed (d : ℕ) (σ : Perm (Fin t)) : ℝ :=
  ∑ x : W d t, if x ∘ σ = x then (1:ℝ) else 0

def total (d t : ℕ) : ℝ := ∑ σ : Perm (Fin t), fixed d σ

theorem fixed_nonneg (d : ℕ) (σ : Perm (Fin t)) : 0 ≤ fixed d σ := by
  apply sum_nonneg
  intro i _
  split <;> simp

theorem fixed_one (d t : ℕ) : fixed d (1 : Perm (Fin t)) = (d:ℝ)^t := by
  simp [fixed,W]

theorem agree (π σ : Perm (Fin t)) (x : W d t) :
    x ∘ π = x ∘ σ ↔ x ∘ (σ * π⁻¹) = x := by
  constructor
  · intro h
    funext j
    change (x ∘ σ) (π.symm j) = x j
    rw [← h,Function.comp_apply,Equiv.apply_symm_apply]
  · intro h
    funext j
    have he := congrFun h (π j)
    change x (σ (π.symm (π j))) = x (π j) at he
    rw [Equiv.symm_apply_apply] at he
    exact he.symm

theorem contribution (π σ : Perm (Fin t)) (x : W d t) :
    (∑ i : W d t, ⟪e d t π (i,x),e d t σ (i,x)⟫_ℂ) =
      ((if x ∘ (σ * π⁻¹) = x then (1:ℝ) else 0) * (scale d t)^2 : ℝ) := by
  rw [sum_eq_single (x ∘ π)]
  · rw [e_apply,e_apply,if_pos rfl]
    by_cases h : x ∘ π = x ∘ σ
    · rw [if_pos h,if_pos ((agree π σ x).mp h)]
      simp [pow_two,abs_of_nonneg (show 0 ≤ scale d t by unfold scale; positivity)]
    · rw [if_neg h,if_neg (mt (agree π σ x).mpr h)]
      simp
  · intro i _ hi
    rw [e_apply,if_neg hi,inner_zero_left]
  · simp

theorem gram (π σ : Perm (Fin t)) :
    ⟪e d t π,e d t σ⟫_ℂ = ((fixed d (σ * π⁻¹) / (d:ℝ)^t:ℝ):ℂ) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,sum_comm]
  simp_rw [contribution]
  rw [← Complex.ofReal_sum,← Finset.sum_mul]
  have hs : (scale d t)^2 = ((d:ℝ)^t)⁻¹ := by
    rw [scale,inv_pow,Real.sq_sqrt (by positivity)]
  rw [hs,div_eq_mul_inv]
  rfl

theorem gram_norm (π σ : Perm (Fin t)) :
    ‖⟪e d t π,e d t σ⟫_ℂ‖ = fixed d (σ * π⁻¹) / (d:ℝ)^t := by
  rw [gram,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (fixed_nonneg ..) (by positivity))]

theorem gram_self (hd : 1 ≤ d) (π : Perm (Fin t)) :
    ⟪e d t π,e d t π⟫_ℂ = 1 := by
  rw [gram,mul_inv_cancel,fixed_one,div_self (by positivity),Complex.ofReal_one]

theorem norm_e (hd : 1 ≤ d) (π : Perm (Fin t)) : ‖e d t π‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),gram_self hd]
  simp

theorem gram_total (d : ℕ) (π : Perm (Fin t)) :
    (∑ σ, ‖⟪e d t π,e d t σ⟫_ℂ‖) = total d t / (d:ℝ)^t := by
  simp_rw [gram_norm]
  rw [← Finset.sum_div]
  exact congrArg (fun x : ℝ => x / (d:ℝ)^t)
    (Equiv.sum_comp (Equiv.mulRight π⁻¹) (fun σ => fixed d σ))

theorem swap_value (x : W d (t+1)) (p : Fin (t+1)) (h : x p = x 0) (j : Fin (t+1)) :
    x (Equiv.swap 0 p j) = x j := by
  by_cases hj : j = 0
  · rw [hj,Equiv.swap_apply_left,h]
  by_cases hp : j = p
  · rw [hp,Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hj hp]

theorem insert_iff (x : W d (t+1)) (p : Fin (t+1)) (σ : Perm (Fin t)) :
    x ∘ Perm.decomposeFin.symm (p,σ) = x ↔
      x p = x 0 ∧ (x ∘ Fin.succ) ∘ σ = x ∘ Fin.succ := by
  constructor
  · intro h
    have hp : x p = x 0 := by
      simpa only [Function.comp_apply,Perm.decomposeFin_symm_apply_zero] using congrFun h 0
    refine ⟨hp,?_⟩
    funext j
    simpa only [Function.comp_apply, Perm.decomposeFin_symm_apply_succ,
      swap_value x p hp] using congrFun h j.succ
  · rintro ⟨hp,h⟩
    funext j
    cases j using Fin.cases with
    | zero => rw [Function.comp_apply,Perm.decomposeFin_symm_apply_zero,hp]
    | succ j =>
      rw [Function.comp_apply,Perm.decomposeFin_symm_apply_succ,swap_value x p hp]
      exact congrFun h j

theorem first_free (d : ℕ) (σ : Perm (Fin t)) :
    fixed d (Perm.decomposeFin.symm (0,σ)) = d * fixed d σ := by
  unfold fixed
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Fin d)).sum_comp
      (fun x => if x ∘ Perm.decomposeFin.symm (0,σ) = x then (1:ℝ) else 0),
    Fintype.sum_prod_type]
  simp only [insert_iff,Fin.consEquiv,Equiv.coe_fn_mk]
  simp [Function.comp_def]

theorem first_forced (d : ℕ) (σ : Perm (Fin t)) (j : Fin t) :
    fixed d (Perm.decomposeFin.symm (j.succ,σ)) = fixed d σ := by
  unfold fixed
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Fin d)).sum_comp
      (fun x => if x ∘ Perm.decomposeFin.symm (j.succ,σ) = x then (1:ℝ) else 0),
    Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [insert_iff,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_succ,Fin.cons_zero]
  rw [sum_eq_single (x j)]
  · simp [Function.comp_def]
  · intro y _ h
    simp [Ne.symm h]
  · simp

theorem total_succ (d t : ℕ) :
    total d (t+1) = ((d:ℝ)+t) * total d t := by
  rw [total,← Perm.decomposeFin.symm.sum_comp (fun σ : Perm (Fin (t+1)) => fixed d σ),
    Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [first_free,first_forced,← Finset.mul_sum]
  simp [total,add_mul]

theorem total_zero (d : ℕ) : total d 0 = 1 := by
  rw [total,Fintype.sum_subsingleton _ (1 : Perm (Fin 0)),fixed_one,pow_zero]

theorem total_bound (d t : ℕ) (ht : t^2 ≤ d) :
    (d:ℝ) * total d t ≤ ((d:ℝ)+2*(t:ℝ)^2) * (d:ℝ)^t := by
  induction t with
  | zero => simp [total_zero]
  | succ t ih =>
    have hh : t^2 ≤ d := le_trans (Nat.pow_le_pow_left (Nat.le_succ t) 2) ht
    have hh' : (t:ℝ)^2 ≤ (d:ℝ) := by exact_mod_cast hh
    rw [total_succ,Nat.cast_succ,pow_succ (d:ℝ) t,← mul_assoc,mul_comm (d:ℝ) (_+_),mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (ih hh) (by positivity))
    rw [← mul_assoc,mul_comm ((d:ℝ)^t) (d:ℝ),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg t),
      mul_nonneg (show (0:ℝ) ≤ t by positivity) (Nat.cast_nonneg d),show (0:ℝ) ≤ d by positivity]

theorem row_sum (hd : 1 ≤ d) (ht : 128*t^2 ≤ d) (π : Perm (Fin t)) :
    ∑ σ ∈ univ.erase π, ‖⟪e d t π,e d t σ⟫_ℂ‖ ≤ 1/16 := by
  have h : (128:ℝ)*(t:ℝ)^2 ≤ (d:ℝ) := by exact_mod_cast ht
  have hu := total_bound d t (by omega)
  have hb : total d t / (d:ℝ)^t ≤ 17/16 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
    apply hu.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t:ℝ)]) (by positivity)
  have hh := gram_total d π
  rw [← add_sum_erase _ _ (mem_univ π),gram_self hd,norm_one] at hh
  linarith only [hh,hb]

end FourierSchur.DesignGram

end
end

-- Design Walk Orbit
section

/-! # Lemma 7.3. Displacement on the orthogonal complement of the invariants

A bounded orbit in a small ball has an invariant point within that ball. We
minimize the norm in the intersection of all translates of the ball. This
does not require a topology on the group or a finite-dimensionality bound. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open scoped InnerProductSpace
open Metric

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E))

def fixed : Submodule ℂ E where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  smul_mem' := fun a _ hx g => by rw [map_smul,hx g]

theorem act (g h : G) (x : E) : ρ (g*h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

theorem act_one (x : E) : ρ 1 x = x := by
  rw [map_one]
  rfl

theorem map_perp {x : E} (hx : x ∈ (fixed ρ)ᗮ) (g : G) : ρ g x ∈ (fixed ρ)ᗮ := by
  intro y hy
  change ∀ h, ρ h y = y at hy
  rw [← hy g,(ρ g).inner_map_map]
  exact hx y hy

variable [CompleteSpace E]

theorem nearby_fixed (x : E) (r : ℝ) (h : ∀ g, ‖x - ρ g x‖ ≤ r) :
    ∃ y ∈ fixed ρ, ‖y - x‖ ≤ r := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let C := ⋂ g : G, closedBall (ρ g x) r
  have hc : IsClosed C := isClosed_iInter fun _ => isClosed_closedBall
  have hv : Convex ℝ C := convex_iInter fun _ => convex_closedBall _ _
  have hm (v : E) : v ∈ C ↔ ∀ g, ‖v - ρ g x‖ ≤ r := by
    simp only [C,Set.mem_iInter,mem_closedBall,dist_eq_norm]
  obtain ⟨y,hy,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨x,(hm x).mpr h⟩ hc.isComplete hv 0
  have hpoint := (hm y).mp hy
  refine ⟨y,?_,by simpa only [act_one] using hpoint 1⟩
  intro g
  have hgy : ρ g y ∈ C := by
    refine (hm _).mpr fun u => ?_
    have e : ρ u x = ρ g (ρ (g⁻¹*u) x) := by
      rw [← act, mul_inv_cancel_left]
    rw [e,← map_sub,LinearIsometryEquiv.norm_map]
    exact hpoint _
  have he' := (norm_eq_iInf_iff_real_inner_le_zero hv hy).mp he _ hgy
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at he'
  have hz : ‖y - ρ g y‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,LinearIsometryEquiv.norm_map]
    linarith only [he']
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))))).symm

theorem far {x : E} (hx : x ∈ (fixed ρ)ᗮ) (h0 : x ≠ 0) :
    ∃ g, 3*‖x‖/4 < ‖ρ g x - x‖ := by
  by_contra! h
  obtain ⟨y,hy,hd⟩ := nearby_fixed ρ x (3*‖x‖/4) fun g => by
    rw [norm_sub_rev]
    exact h g
  have hsq := norm_sub_sq (𝕜:=ℂ) y x
  rw [hx y hy,map_zero] at hsq
  nlinarith only [hsq, norm_pos_iff.mpr h0, sq_nonneg ‖y‖,
    pow_le_pow_left₀ (norm_nonneg _) hd 2]

end FourierSchur.DesignWalk

end
end

-- Design Slice
section

/-! # Lemma 7.3. Restricting the word registers at fixed external coordinates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignInterval
open scoped InnerProductSpace

variable {ι κ η : Type}
  (e : ι ≃ κ × η)

def slice (r : η) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ where
  toFun x := WithLp.toLp 2 fun i => x (e.symm (i,r))
  map_add' _ _ := by apply PiLp.ext; intro i; rfl
  map_smul' _ _ := by apply PiLp.ext; intro i; rfl

theorem slice_apply (r : η) (x : EuclideanSpace ℂ ι) (i : κ) :
    slice e r x i = x (e.symm (i,r)) := rfl

theorem slice_injective : Function.Injective (fun x r => slice e r x) := by
  intro x y h
  apply PiLp.ext
  intro j
  obtain ⟨⟨i,r⟩,rfl⟩ := e.symm.surjective j
  exact congrArg (fun v : EuclideanSpace ℂ κ => v i) (congrFun h r)

def slices (K : Submodule ℂ (EuclideanSpace ℂ κ)) :
    Submodule ℂ (EuclideanSpace ℂ ι) where
  carrier := {x | ∀ r, slice e r x ∈ K}
  zero_mem' := fun _ => by simp
  add_mem' := fun hx hy r => by rw [map_add]; exact K.add_mem (hx r) (hy r)
  smul_mem' := fun c _ hx r => by rw [map_smul]; exact K.smul_mem c (hx r)

theorem mem_slices (K : Submodule ℂ (EuclideanSpace ℂ κ)) (x : EuclideanSpace ℂ ι) :
    x ∈ slices e K ↔ ∀ r, slice e r x ∈ K := Iff.rfl

end FourierSchur.DesignInterval

end
end

-- Design Gap Pair
section

/-! # Lemma 7.3. Energy of two projections at an angle -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignGap
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {L R S : E →L[ℂ] E}

/-- A complex orthogonal projection described by the two operator identities. -/
structure Projection (T : E →L[ℂ] E) : Prop where
  idem : ∀ x, T (T x) = T x
  self : ∀ x y, ⟪T x,y⟫_ℂ = ⟪x,T y⟫_ℂ

theorem orthogonal (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    Projection K.starProjection := by
  refine ⟨fun x => ?_,K.inner_starProjection_left_eq_right⟩
  exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)

theorem Projection.absorb (hL : Projection L) (hS : Projection S)
    (h : ∀ x, L (S x) = S x) (x : E) : S (L x) = S x := by
  apply ext_inner_left ℂ
  intro y
  rw [← hS.self,← hL.self,h,hS.self]

theorem Projection.pythagoras (hL : Projection L) (x : E) :
    ‖x - L x‖^2 + ‖L x‖^2 = ‖x‖^2 := by
  have h : ⟪x - L x,L x⟫_ℂ = 0 := by
    rw [inner_sub_left,hL.self x (L x),hL.idem,sub_self]
  simp only [pow_two]
  exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h).symm.trans
    (by rw [sub_add_cancel])

theorem Projection.overlap (hL : Projection L) (x : E) :
    (⟪x,L x⟫_ℂ).re = ‖L x‖^2 := by
  have h := hL.self x (L x)
  rw [hL.idem] at h
  rw [← h]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) (L x)).symm

def Separated (L R S : E →L[ℂ] E) : Prop :=
  ∀ u v : E, L u = u → R v = v → S u = 0 →
    ‖⟪u,v⟫_ℂ‖ ≤ (‖u‖^2 + ‖v‖^2) / 8

theorem separated_of_product (hL : Projection L) (hS : Projection S)
    (hp : ∀ x, ‖L (R x) - S x‖ ≤ 1/4 * ‖x‖) : Separated L R S := by
  intro u v hu hv hs
  have ht : ⟪u,L (R v) - S v⟫_ℂ = ⟪u,v⟫_ℂ := by
    rw [inner_sub_right,← hL.self,← hS.self,hu,hv,hs,inner_zero_left,sub_zero]
  rw [← ht]
  calc
    _ ≤ ‖u‖ * ‖L (R v) - S v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (1/4 * ‖v‖) := mul_le_mul_of_nonneg_left (hp v) (norm_nonneg _)
    _ ≤ _ := by linarith only [sq_nonneg (‖u‖-‖v‖)]

theorem sum_square (x y : E) (h : ‖⟪x,y⟫_ℂ‖ ≤ (‖x‖^2 + ‖y‖^2)/8) :
    ‖x+y‖^2 ≤ 5/4 * (‖x‖^2 + ‖y‖^2) := by
  rw [norm_add_sq (𝕜:=ℂ),RCLike.re_to_complex]
  linarith only [(Complex.re_le_norm _).trans h]

theorem combined (hL : Projection L) (hR : Projection R) (z : E)
    (ha : ‖⟪L z,R z⟫_ℂ‖ ≤ (‖L z‖^2+‖R z‖^2)/8) :
    ‖L z‖^2 + ‖R z‖^2 ≤ 5/4 * ‖z‖^2 := by
  have hi := re_inner_le_norm (𝕜:=ℂ) z (L z + R z)
  rw [RCLike.re_to_complex,inner_add_right,Complex.add_re,hL.overlap,hR.overlap] at hi
  linarith only [hi,sum_square _ _ ha,sq_nonneg (‖L z+R z‖ - 5/4 * ‖z‖)]

theorem pair (hL : Projection L) (hR : Projection R) (hS : Projection S)
    (hl : ∀ x, L (S x) = S x) (hr : ∀ x, R (S x) = S x)
    (ha : Separated L R S) (x : E) :
    ‖x-S x‖^2 ≤ 4/3 * (‖x-L x‖^2 + ‖x-R x‖^2) := by
  let z := x - S x
  have hz : S (L z) = 0 := by
    rw [hL.absorb hS hl]
    unfold z
    rw [map_sub,hS.idem,sub_self]
  have hb := combined hL hR z (ha _ _ (hL.idem z) (hR.idem z) hz)
  have hv : z-L z = x-L x := by
    unfold z
    rw [map_sub,hl,sub_sub_sub_cancel_right]
  have hw : z-R z = x-R x := by
    unfold z
    rw [map_sub,hr,sub_sub_sub_cancel_right]
  rw [← hv,← hw]
  change ‖z‖^2 ≤ _
  linarith only [hb,hL.pythagoras z,hR.pythagoras z]

end FourierSchur.DesignGap

end
end

-- Design Gap Recursion
section

/-! # Lemma 7.3. Balanced recursion for interval energies -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignGap
variable {n ℓ i b : ℕ}

/-- Half-open intervals [i,j) and [a,b) overlap on exactly ℓ sites.
Both outside pieces have at least ℓ sites, and each child contains
at most two thirds of the sites of its parent. -/
theorem split (hℓ : 1 ≤ ℓ) (h : 4*ℓ < b-i) :
    ∃ a j : ℕ, i+ℓ ≤ a ∧ a+ℓ = j ∧ j+ℓ ≤ b ∧
      3*(j-i) ≤ 2*(b-i) ∧ 3*(b-a) ≤ 2*(b-i) := by
  let m := (b-i-ℓ)/2
  have hm : ℓ+1 ≤ m := by unfold m; omega
  have hp : 2*m+ℓ ≤ b-i := by unfold m; omega
  have hq : b-i ≤ 2*m+ℓ+1 := by unfold m; omega
  exact ⟨i+m,i+m+ℓ,by omega, rfl, by omega, by omega, by omega⟩

theorem combine_cubic {x y z : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hx : 3*x ≤ 2*z) (hy : 3*y ≤ 2*z) :
    4/3 * ((x:ℝ)^3*C + (y:ℝ)^3*C) ≤ (z:ℝ)^3*C := by
  have hx' : (3:ℝ)*x ≤ 2*z := by exact_mod_cast hx
  have hy' : (3:ℝ)*y ≤ 2*z := by exact_mod_cast hy
  rw [← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hC
  linarith only [pow_le_pow_left₀ (by positivity) hx' 3,
    pow_le_pow_left₀ (by positivity) hy' 3,show 0 ≤ (z:ℝ)^3 by positivity]

theorem recurse (hℓ : 1 ≤ ℓ) {C : ℝ} (hC : 0 ≤ C) (loss : ℕ → ℕ → ℝ)
    (short : ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → loss i j ≤ C)
    (step : ∀ i a j b, i+ℓ ≤ a → a+ℓ = j → j+ℓ ≤ b → b ≤ n →
      loss i b ≤ 4/3*(loss i j + loss a b)) (hib : i+2 ≤ b) (hb : b ≤ n) :
    loss i b ≤ ((b-i:ℕ):ℝ)^3*C := by
  suffices ∀ m : ℕ, ∀ i b, b-i ≤ m → i+2 ≤ b → b ≤ n →
      loss i b ≤ ((b-i:ℕ):ℝ)^3*C from this (b-i) i b le_rfl hib hb
  intro m
  induction m with
  | zero => intro i b h hi; omega
  | succ m ih =>
    intro i b hm hi hb
    by_cases hs : b-i ≤ 4*ℓ
    · have hx : 1 ≤ ((b-i:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ b-i by omega)
      exact (short i b hi hb hs).trans (le_mul_of_one_le_left hC (one_le_pow₀ hx))
    obtain ⟨a,j,ha,he,hj,h₁,h₂⟩ := split hℓ (lt_of_not_ge hs)
    have hL := ih i j (by omega) (by omega) (by omega)
    have hR := ih a b (by omega) (by omega) hb
    exact (step i a j b ha he hj hb).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hL hR) (by positivity)).trans
        (combine_cubic hC h₁ h₂))

end FourierSchur.DesignGap

end
end

-- Haar Trace
section

/-!
# Cycle trace bounds from collective operator estimates (Appendix H.2)

Use the Hilbert direct sum norm on vectors of data states. The compression
and Cauchy–Schwarz arguments do not require positive block entries.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarTrace

open scoped Matrix
open Finset
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H

variable [Fintype I] [Fintype J]

/-- A vector in the direct sum of the data Hilbert spaces. -/
def energy (x : I → H) : ℝ := ∑ i, ‖x i‖ ^ 2

omit [InnerProductSpace ℂ H] in
theorem energy_nonneg (v : I → H) : 0 ≤ energy v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem inner_sum_bound (f g : I → H) :
    ‖∑ i, inner ℂ (f i) (g i)‖ ^ 2 ≤ energy f * energy g := by
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖f i‖) (fun i => ‖g i‖))
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => norm_inner_le_norm _ _)) _

def run (A : Matrix I I (Op H)) (v : I → H) : I → H :=
  fun i => ∑ j, A i j (v j)

def BlockBound (A : Matrix I I (Op H)) (K : ℝ) : Prop :=
  ∀ v : I → H, energy (run A v) ≤ K^2 * energy v

def EndBound (A : Matrix I I (Op H)) (R : ℝ) : Prop :=
  ∀ v : H, (∑ i, ∑ j, ‖A i j v‖^2) ≤ R * ‖v‖^2

theorem run_mul (A B : Matrix I I (Op H)) (v : I → H) :
    run (A * B) v = run A (run B v) := by
  funext i
  simp only [run, Matrix.mul_apply, _root_.sum_apply,
    mul_apply_eq_comp, map_sum]
  exact sum_comm

theorem BlockBound.mul {A B : Matrix I I (Op H)} {K L : ℝ}
    (hA : BlockBound A K) (hB : BlockBound B L) : BlockBound (A * B) (K*L) := by
  intro v
  rw [run_mul, mul_pow, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB _) (sq_nonneg _))

theorem BlockBound.prod [DecidableEq I] (A : List (Matrix I I (Op H))) {K : ℝ}
    (h : ∀ a ∈ A, BlockBound a K) : BlockBound A.prod (K^A.length) := by
  induction A with
  | nil =>
    intro v
    have he : run (1 : Matrix I I (Op H)) v = v := by
      funext i
      unfold run
      rw [sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Matrix.one_apply, Ne.symm hji]
      · simp
    simp [he]
  | cons x xs ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (h x (by simp)).mul (ih fun y hy => h y (by simp [hy]))

theorem embedded_sum (x : I → ℝ) (e : J ↪ I) (hx : ∀ i, 0 ≤ x i) :
    (∑ j, x (e j)) ≤ ∑ i, x i := by
  classical
  rw [← sum_image e.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hx i)

theorem compress_end {A : Matrix I I (Op H)} {R : ℝ}
    (ha : EndBound A R) (e f : J ↪ I) : EndBound (A.submatrix e f) R := by
  intro v
  apply le_trans _ (ha v)
  apply le_trans _ (embedded_sum (fun i => ∑ j, ‖A i j v‖^2) e
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun j _ => embedded_sum (fun i => ‖A (e j) i v‖^2) f (fun _ => sq_nonneg _)

theorem compress_block {A : Matrix I I (Op H)} {K : ℝ}
    (ha : BlockBound A K) (e f : J ↪ I) : BlockBound (A.submatrix e f) K := by
  intro v
  let w : I → H := Function.extend f v (fun _ => 0)
  have hw (j : J) : w (f j) = v j := f.injective.extend_apply _ _ _
  have hz (i : I) (hi : i ∉ Set.range f) : w i = 0 := by
    classical
    exact dif_neg (show ¬∃ j, f j = i from hi)
  have he : energy v = energy w := by
    apply Fintype.sum_of_injective _ f.injective
    · exact fun i hi => by simp [hz i hi]
    · exact fun j => by rw [hw]
  have hrun (j : J) : run (A.submatrix e f) v j = run A w (e j) := by
    apply Fintype.sum_of_injective _ f.injective
    · exact fun i hi => by simp [hz i hi]
    · exact fun k => by simp [hw]
  rw [he]
  apply le_trans _ (ha w)
  unfold energy
  simp_rw [hrun]
  exact embedded_sum (fun i => ‖run A w i‖^2) e (fun _ => sq_nonneg _)

variable [CompleteSpace H]

theorem trace_inner (A B : Matrix I I (Op H)) (v w : H) :
    inner ℂ w (Matrix.trace (A*B) v) =
      ∑ ij : I × I, inner ℂ (ContinuousLinearMap.adjoint (A ij.1 ij.2) w) (B ij.2 ij.1 v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, _root_.sum_apply,
    mul_apply_eq_comp, inner_sum, Fintype.sum_prod_type,
    ContinuousLinearMap.adjoint_inner_left]

/-- Cauchy–Schwarz with the row and column energies on the endpoint factors. -/
theorem trace_cs {A B : Matrix I I (Op H)} {R L : ℝ}
    (ha : EndBound (Aᴴ) R) (hb : EndBound B L) (hR : 0 ≤ R) (_hL : 0 ≤ L)
    (v w : H) :
    ‖inner ℂ w (Matrix.trace (A*B) v)‖^2 ≤ (R * ‖w‖^2) * (L * ‖v‖^2) := by
  rw [trace_inner]
  apply (inner_sum_bound (fun ij : I × I => ContinuousLinearMap.adjoint (A ij.1 ij.2) w)
    (fun ij => B ij.2 ij.1 v)).trans
  apply mul_le_mul _ _ (energy_nonneg _) (by positivity)
  · unfold energy
    rw [Fintype.sum_prod_type, sum_comm]
    exact ha w
  · unfold energy
    rw [Fintype.sum_prod_type, sum_comm]
    exact hb v

omit [CompleteSpace H] in
theorem end_of_block_mul {B C : Matrix I I (Op H)} {K R : ℝ}
    (hb : BlockBound B K) (hc : EndBound C R) : EndBound (B * C) (K^2 * R) := by
  intro v
  rw [sum_comm, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hc v) (sq_nonneg K))
  rw [sum_comm (f := fun i j => ‖C i j v‖^2), mul_sum]
  apply sum_le_sum
  intro j _
  simpa only [run, energy, Matrix.mul_apply, _root_.sum_apply,
    mul_apply_eq_comp] using hb (fun i => C i j v)

/-- A cycle of length two or longer. The interior product has norm at most K.
The squared endpoint bounds are both R. -/
theorem cycle_bound {A B C : Matrix I I (Op H)} {K R : ℝ}
    (ha : EndBound (Aᴴ) R) (hb : BlockBound B K) (hc : EndBound C R)
    (hK : 0 ≤ K) (hR : 0 ≤ R) : ‖Matrix.trace (A*B*C)‖ ≤ R * K := by
  rw [mul_assoc]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := Matrix.trace (A*(B*C)) v
  have ht := trace_cs ha (end_of_block_mul hb hc) hR (by positivity) v w
  change ‖inner ℂ w w‖^2 ≤ _ at ht
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at ht
  change ‖w‖ ≤ _
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hw))
  calc
    _ = (‖w‖^2)^2 := by ring
    _ ≤ _ := ht
    _ = _ := by ring

/-- The concrete cycle estimate in H.2 with the intermediate product
expanded. Restricting to independent test sets does not increase the
operator or endpoint budgets. -/
theorem compressed_cycle [DecidableEq J] (A C : Matrix I I (Op H))
    (i j k : J ↪ I) (middle : List (Matrix J J (Op H))) {s r K : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hk : 0 ≤ K)
    (ha : EndBound (Aᴴ) (3*s^2*r)) (hc : EndBound C (3*s^2*r))
    (hm : ∀ B ∈ middle, ∃ D : Matrix I I (Op H), BlockBound D K ∧
      ∃ e f : J ↪ I, B = D.submatrix e f) :
    ‖Matrix.trace (A.submatrix i j * middle.prod * C.submatrix k i)‖ ≤
      3*s^2*r * K^middle.length := by
  apply cycle_bound _ _ (compress_end hc k i) (by positivity) (by positivity)
  · exact compress_end ha j i
  · apply BlockBound.prod
    intro B h
    obtain ⟨D, hD, e, f, rfl⟩ := hm B h
    exact compress_block hD e f

end FourierSchur.HaarTrace

end
end

-- Design Walk Energy
section

/-! # Lemma 7.3. Exact variance of a uniform step -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open Finset
open scoped InnerProductSpace

variable {G E I : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : I → G)

def step : E →L[ℂ] E :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, (ρ (S i)).toLinearIsometry.toContinuousLinearMap

theorem step_apply (x : E) :
    step ρ S x = (Fintype.card I : ℂ)⁻¹ • ∑ i, ρ (S i) x := by
  simp only [step,smul_apply,_root_.sum_apply]
  rfl

variable [Nonempty I]

theorem sum_act (x : E) : ∑ i, ρ (S i) x = (Fintype.card I : ℂ) • step ρ S x := by
  have h : (Fintype.card I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [step_apply,smul_smul,mul_inv_cancel₀ h,one_smul]

theorem energy (x y : E) :
    ∑ i, ‖ρ (S i) x - y‖^2 =
      (Fintype.card I:ℝ) * (‖x‖^2 - 2*(⟪step ρ S x,y⟫_ℂ).re + ‖y‖^2) := by
  have he : (∑ i, RCLike.re ⟪ρ (S i) x,y⟫_ℂ) =
      (Fintype.card I:ℝ) * (⟪step ρ S x,y⟫_ℂ).re := by
    rw [← map_sum,← sum_inner,sum_act,inner_smul_left]
    simp
  simp only [norm_sub_sq (𝕜:=ℂ),LinearIsometryEquiv.norm_map,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,he,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem variance (x : E) :
    ∑ i, ‖ρ (S i) x - step ρ S x‖^2 =
      (Fintype.card I:ℝ) * (‖x‖^2 - ‖step ρ S x‖^2) := by
  have h : (⟪step ρ S x,step ρ S x⟫_ℂ).re = ‖step ρ S x‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [energy,h]
  ring

end FourierSchur.DesignWalk

end
end
