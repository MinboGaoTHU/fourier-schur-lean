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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    parity (g * h) = parity g * parity h := by sorry

theorem parity_sq (g : Perm (Fin n)) : parity g * parity g = 1 := by sorry

def adjacent (i : Fin n) : Perm (Fin (n+1)) := swap i.castSucc i.succ

theorem parity_adjacent (i : Fin n) : parity (adjacent i) = -1 := by sorry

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
        youngEntry read (fun U j => -ct U j) i P Q := by sorry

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
      parity (read P) * parity (read Q) * parity g * (z * ρt g P Q) := by sorry

/-- For a fixed shape, transposition changes row order by a fixed permutation
of cells. The comparison with the row-reading permutation after exchanging
entries is unaffected. The contents are computed directly from the coordinates. -/
theorem transpose_coordinates (read : T → Perm (Fin (n+1)))
    (cell : T → Fin (n+1) → ℕ × ℕ) (τ : Perm (Fin (n+1)))
    (i : Fin n) (P Q : T) :
    youngEntry (fun U => read U * τ)
      (fun U j => ((cell U j).1 : ℝ) - (cell U j).2) i P Q =
    youngEntry read (fun U j => -(((cell U j).2 : ℝ) - (cell U j).1)) i P Q := by sorry

/-- At length zero both rows of the transform are evaluated at the unique
group element and its sign is positive. -/
theorem transpose_empty [Fintype T] (read : T → Perm (Fin 0))
    (ρ ρt : Perm (Fin 0) →* Matrix T T ℝ) (g : Perm (Fin 0)) (P Q : T) (z : ℝ) :
    z * ρ g P Q =
      parity (read P) * parity (read Q) * parity g * (z * ρt g P Q) := by sorry

end Transpose
end

section Geometry
/-- Upward division, used for the half cut, its boundary, and the capped width. -/
def up (a b : ℕ) := (a+b-1)/b

theorem up_bounds (a b : ℕ) (hb : 0 < b) :
    a ≤ b * up a b ∧ b * up a b < a + b := by sorry

theorem up_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < up a b := by sorry

/-- Constants for both the boundary decoder in Algorithm 5.2 and the final
inverse extension in Algorithm 5.3. These hold before charging any Fourier
calls. The second inequality counts three copies of the boundary height Δ. -/
theorem boundary {B M u v : ℕ} (hb : 16 ≤ B) (hu : B ≤ u) (hm : u ≤ M) :
    8 * up u B ≤ u ∧
    B * (3 * up u B * min v (up (2*M) u)) ≤ 18*M := by sorry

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
      (min v (up (2 * min m (s*v)) (up s 2))) := by sorry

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

theorem oriented_area (s v : ℕ) : max s v * min s v = s*v := by sorry

theorem child_depth {d s v y z : ℕ} (h : s*v*3^(d+1) < 4^(d+1))
    (hy : 4*y ≤ 3*s) (hz : z ≤ v) :
    max y z * min y z * 3^d < 4^d := by sorry

/-- Sufficient depth. All widths, capacities and the two admissibility
conditions for the transposition branch are maintained in the tree. -/
theorem plan_exists {B m W d s v : ℕ} (hb : 16 ≤ B)
    (hv : 0 < v) (ho : v ≤ s) (hm : s ≤ m) (hw : v ≤ W)
    (hd : s*v*3^d < 4^d) : ∃ a, Plan B m W d s v a := by sorry

/-- Total capped area, first in terms of the oriented area, then in terms
of the capacity alone. The second estimate charges only right subtrees by
area, using the 6M bound on each such root. -/
theorem plan_mass {B m W d s v a : ℕ} (plan : Plan B m W d s v a)
    (hb : 16 ≤ B) (hd : 8*d ≤ B) :
    B*a ≤ d*(B+8*d)*(s*v) ∧ a ≤ 12*d^2*m := by sorry

end Recursion

/-- Twelve levels per unit of the logarithmic precision budget suffice for
a root area bounded by m² with m ≤ 4^L. -/
theorem logarithmic_depth {m w L : ℕ} (hL : 0 < L) (hw : w ≤ m) (hm : m ≤ 4^L) :
    m*w*3^(12*L) < 4^(12*L) := by sorry

theorem specialize_plan {m w L C a : ℕ} (hL : 4 ≤ L) (hc : 3458*C ≤ L^3)
    (plan : Plan (L^5) m w (12*L) m w a) :
    a ≤ 1728*L^2*m ∧ m+a ≤ 1729*L^2*m ∧
      ∀ calls : ℕ, L^5*calls ≤ C*(m+a) → 2*calls ≤ m := by sorry

/-- Quantitative form of the Fourier-capacity argument in Proposition 3.2.
The local constant C accounts for extension/transpose calls and the final
Vₘ†. A call allowance C·M/B at each node and C·m/B at the root gives
total capacity at most m/2, independently of the initial width. -/
theorem capacity_contraction {m w L C : ℕ} (hL : 4 ≤ L) (hw : w ≤ m)
    (hw' : 0 < w) (hm : m ≤ 4^L) (hc : 3458*C ≤ L^3) :
    ∃ a, Plan (L^5) m w (12*L) m w a ∧ a ≤ 1728*L^2*m ∧
      ∀ calls : ℕ, L^5*calls ≤ C*(m+a) → 2*calls ≤ m := by sorry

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
    gc + ∑ i ∈ nodes, g i ≤ P*(1729*L^2*m) := by sorry

/-- Aspect ratios behind the maximum-alphabet bound (5.4), with D equal
to r in the permutation encoder. The extension uses an even larger D. -/
theorem alphabet_size {M r v W : ℕ} (ha : M ≤ r*v)
    (hv : v ≤ W) (ho : v ≤ 3*r) :
    M ≤ r*W ∧ M^2 ≤ 3*M*r^2 := by sorry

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
    trace (A.E t i j * A.D * A.D) = 0 := by sorry

/-- Distinct Fourier shapes give orthogonal columns of W. -/
theorem paired_distinct (A : WeightedUnits T I) (t r : Λ) (h : t ≠ r)
    (P Q : T t) (S U : T r) :
    trace ((paired A t P Q)ᴴ * paired A r S U) = 0 := by sorry

/-- Within each shape the complete Gram matrix of (5.2) is the identity. -/
theorem paired_gram (A : WeightedUnits T I) (t : Λ) (P Q S U : T t) :
    trace ((paired A t P Q)ᴴ * paired A t S U) = if P = S ∧ Q = U then 1 else 0 := by sorry

end Paired

section PermutationEncoding

/-- On the zero-collision branch of Algorithm 5.3 the input permutation
can be uniquely recovered by matching letters in the two words. -/
theorem recover_permutation {I A : Type*} {x : I → A} (hx : Function.Injective x)
    {g h : Perm I} (hgh : ∀ i, x (g⁻¹ i) = x (h⁻¹ i)) : g = h := by sorry

/-- For every halving in Algorithm 5.3, the lower alphabet has the slack
needed in the exponent of (5.8). Here j denotes half the current alphabet. -/
theorem halving_slack {r B j : ℕ} (hb : 1 ≤ B) (hj : r + up r B ≤ j) :
    2*j ≤ 4*B*(j-r) := by sorry

/-- A lower bound on a product of overlaps, with losses additive. -/
theorem overlap_product {ι : Type*} (s : Finset ι) (f : ι → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hp : ∀ i ∈ s, 0 ≤ f i) (hf : ∀ i ∈ s, 1-δ ≤ f i) :
    1-(s.card:ℝ)*δ ≤ ∏ i ∈ s, f i := by sorry

/-- The product bound used in Appendix D.4 after dividing the two binomial
coefficients. Each ratio is at least 1 − 2j/s. -/
theorem initialization_product {k : ℕ} {s : ℝ} (hs : 0 < s) (hk : (k:ℝ) ≤ s) :
    1 - (k:ℝ)*(2*k/s) ≤ ∏ j ∈ Finset.range k, (s-j)/(s+j) := by sorry

/-- The inequality in (5.8) and its additive version for repeated halving.
Here a,b are the numerator and denominator exponents of each cell, and h
denotes j+1−height. -/
theorem restriction_product {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (h : ℕ)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (hpos : 0 < h)
    (ha : ∀ i ∈ s, h ≤ a i) (hb : ∀ i ∈ s, a i ≤ b i) :
    (1-q^h)^s.card ≤ ∏ i ∈ s, (1-q^(a i))/(1-q^(b i)) ∧
    1-(s.card:ℝ)*q^h ≤ ∏ i ∈ s, (1-q^(a i))/(1-q^(b i)) := by sorry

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
    rank f x < rank f y := by sorry

theorem rank_bijection {α : Type*} [Fintype α] {f : α → ℕ} (hf : Function.Injective f) :
    Function.Bijective (fun x => (⟨rank f x, by
      apply Finset.card_lt_card
      exact Finset.filter_ssubset.mpr ⟨x, Finset.mem_univ _, lt_irrefl _⟩⟩ : Fin (Fintype.card α))) := by sorry

theorem column_key_lt {shape : Finset (Cell s v)} {P : Cell s v → ℕ}
    {x y : Cell s v} (hx : x ∉ shape) (hy : y ∉ shape) (h : x.2 < y.2) :
    completionKey shape P x < completionKey shape P y := by sorry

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
    (∀ x ∉ shape, ∀ y ∉ shape, x.2 < y.2 → rank f x < rank f y) := by sorry

end Rectangle

section Extension
/-- For a decreasing shape of size at most M, every added row fits the
capped width in Algorithm 5.2. -/
theorem lower_rows_fit {u M v : ℕ} {f : ℕ → ℕ} (h : Antitone f)
    (hu : 0 < u) (hsize : ∑ i ∈ Finset.range (u+1), f i ≤ M)
    (hwidth : f 0 ≤ v) (j : ℕ) (hj : u ≤ j) : f j ≤ min v (up (2*M) u) := by sorry

/-- The overflow branch is contained in the bad-width subspace. No converse
is used about the width of states that pass the length test. -/
theorem length_overflow {Δ v : ℕ} (f : ℕ → ℕ) (h : Antitone f)
    (hover : 2*Δ*v < ∑ i ∈ Finset.range (2*Δ), f i) : v < f 0 := by sorry

/-- Explicit bound on D·|h| after clearing the denominator Δ. -/
theorem extension_parameters {u s v M B L : ℕ} (hs : s ≤ 2*u) (hv : v ≤ 3*u)
    (hb : 0 < B) (hM : M ≤ s*v) :
    M ≤ (s+v)^2 ∧ (s+v)*L^2 ≤ 5*B*L^2*up u B := by sorry

end Extension
end FourierSchur.Encoding

end

-- Design Gram
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    e d t π (i,j) = if i = j ∘ π then (scale d t : ℂ) else 0 := by sorry

def fixed (d : ℕ) (σ : Perm (Fin t)) : ℝ :=
  ∑ x : W d t, if x ∘ σ = x then (1:ℝ) else 0

def total (d t : ℕ) : ℝ := ∑ σ : Perm (Fin t), fixed d σ

theorem fixed_nonneg (d : ℕ) (σ : Perm (Fin t)) : 0 ≤ fixed d σ := by sorry

theorem fixed_one (d t : ℕ) : fixed d (1 : Perm (Fin t)) = (d:ℝ)^t := by sorry

theorem agree (π σ : Perm (Fin t)) (x : W d t) :
    x ∘ π = x ∘ σ ↔ x ∘ (σ * π⁻¹) = x := by sorry

theorem contribution (π σ : Perm (Fin t)) (x : W d t) :
    (∑ i : W d t, ⟪e d t π (i,x),e d t σ (i,x)⟫_ℂ) =
      ((if x ∘ (σ * π⁻¹) = x then (1:ℝ) else 0) * (scale d t)^2 : ℝ) := by sorry

theorem gram (π σ : Perm (Fin t)) :
    ⟪e d t π,e d t σ⟫_ℂ = ((fixed d (σ * π⁻¹) / (d:ℝ)^t:ℝ):ℂ) := by sorry

theorem gram_norm (π σ : Perm (Fin t)) :
    ‖⟪e d t π,e d t σ⟫_ℂ‖ = fixed d (σ * π⁻¹) / (d:ℝ)^t := by sorry

theorem gram_self (hd : 1 ≤ d) (π : Perm (Fin t)) :
    ⟪e d t π,e d t π⟫_ℂ = 1 := by sorry

theorem norm_e (hd : 1 ≤ d) (π : Perm (Fin t)) : ‖e d t π‖ = 1 := by sorry

theorem gram_total (d : ℕ) (π : Perm (Fin t)) :
    (∑ σ, ‖⟪e d t π,e d t σ⟫_ℂ‖) = total d t / (d:ℝ)^t := by sorry

theorem swap_value (x : W d (t+1)) (p : Fin (t+1)) (h : x p = x 0) (j : Fin (t+1)) :
    x (Equiv.swap 0 p j) = x j := by sorry

theorem insert_iff (x : W d (t+1)) (p : Fin (t+1)) (σ : Perm (Fin t)) :
    x ∘ Perm.decomposeFin.symm (p,σ) = x ↔
      x p = x 0 ∧ (x ∘ Fin.succ) ∘ σ = x ∘ Fin.succ := by sorry

theorem first_free (d : ℕ) (σ : Perm (Fin t)) :
    fixed d (Perm.decomposeFin.symm (0,σ)) = d * fixed d σ := by sorry

theorem first_forced (d : ℕ) (σ : Perm (Fin t)) (j : Fin t) :
    fixed d (Perm.decomposeFin.symm (j.succ,σ)) = fixed d σ := by sorry

theorem total_succ (d t : ℕ) :
    total d (t+1) = ((d:ℝ)+t) * total d t := by sorry

theorem total_zero (d : ℕ) : total d 0 = 1 := by sorry

theorem total_bound (d t : ℕ) (ht : t^2 ≤ d) :
    (d:ℝ) * total d t ≤ ((d:ℝ)+2*(t:ℝ)^2) * (d:ℝ)^t := by sorry

theorem row_sum (hd : 1 ≤ d) (ht : 128*t^2 ≤ d) (π : Perm (Fin t)) :
    ∑ σ ∈ univ.erase π, ‖⟪e d t π,e d t σ⟫_ℂ‖ ≤ 1/16 := by sorry

end FourierSchur.DesignGram

end
end

-- Design Walk Orbit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem act (g h : G) (x : E) : ρ (g*h) x = ρ g (ρ h x) := by sorry

theorem act_one (x : E) : ρ 1 x = x := by sorry

theorem map_perp {x : E} (hx : x ∈ (fixed ρ)ᗮ) (g : G) : ρ g x ∈ (fixed ρ)ᗮ := by sorry

variable [CompleteSpace E]

theorem nearby_fixed (x : E) (r : ℝ) (h : ∀ g, ‖x - ρ g x‖ ≤ r) :
    ∃ y ∈ fixed ρ, ‖y - x‖ ≤ r := by sorry

theorem far {x : E} (hx : x ∈ (fixed ρ)ᗮ) (h0 : x ≠ 0) :
    ∃ g, 3*‖x‖/4 < ‖ρ g x - x‖ := by sorry

end FourierSchur.DesignWalk

end
end

-- Design Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    slice e r x i = x (e.symm (i,r)) := by sorry

theorem slice_injective : Function.Injective (fun x r => slice e r x) := by sorry

def slices (K : Submodule ℂ (EuclideanSpace ℂ κ)) :
    Submodule ℂ (EuclideanSpace ℂ ι) where
  carrier := {x | ∀ r, slice e r x ∈ K}
  zero_mem' := fun _ => by simp
  add_mem' := fun hx hy r => by rw [map_add]; exact K.add_mem (hx r) (hy r)
  smul_mem' := fun c _ hx r => by rw [map_smul]; exact K.smul_mem c (hx r)

theorem mem_slices (K : Submodule ℂ (EuclideanSpace ℂ κ)) (x : EuclideanSpace ℂ ι) :
    x ∈ slices e K ↔ ∀ r, slice e r x ∈ K := by sorry

end FourierSchur.DesignInterval

end
end

-- Design Gap Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Projection K.starProjection := by sorry

theorem Projection.absorb (hL : Projection L) (hS : Projection S)
    (h : ∀ x, L (S x) = S x) (x : E) : S (L x) = S x := by sorry

theorem Projection.pythagoras (hL : Projection L) (x : E) :
    ‖x - L x‖^2 + ‖L x‖^2 = ‖x‖^2 := by sorry

theorem Projection.overlap (hL : Projection L) (x : E) :
    (⟪x,L x⟫_ℂ).re = ‖L x‖^2 := by sorry

def Separated (L R S : E →L[ℂ] E) : Prop :=
  ∀ u v : E, L u = u → R v = v → S u = 0 →
    ‖⟪u,v⟫_ℂ‖ ≤ (‖u‖^2 + ‖v‖^2) / 8

theorem separated_of_product (hL : Projection L) (hS : Projection S)
    (hp : ∀ x, ‖L (R x) - S x‖ ≤ 1/4 * ‖x‖) : Separated L R S := by sorry

theorem sum_square (x y : E) (h : ‖⟪x,y⟫_ℂ‖ ≤ (‖x‖^2 + ‖y‖^2)/8) :
    ‖x+y‖^2 ≤ 5/4 * (‖x‖^2 + ‖y‖^2) := by sorry

theorem combined (hL : Projection L) (hR : Projection R) (z : E)
    (ha : ‖⟪L z,R z⟫_ℂ‖ ≤ (‖L z‖^2+‖R z‖^2)/8) :
    ‖L z‖^2 + ‖R z‖^2 ≤ 5/4 * ‖z‖^2 := by sorry

theorem pair (hL : Projection L) (hR : Projection R) (hS : Projection S)
    (hl : ∀ x, L (S x) = S x) (hr : ∀ x, R (S x) = S x)
    (ha : Separated L R S) (x : E) :
    ‖x-S x‖^2 ≤ 4/3 * (‖x-L x‖^2 + ‖x-R x‖^2) := by sorry

end FourierSchur.DesignGap

end
end

-- Design Gap Recursion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      3*(j-i) ≤ 2*(b-i) ∧ 3*(b-a) ≤ 2*(b-i) := by sorry

theorem combine_cubic {x y z : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hx : 3*x ≤ 2*z) (hy : 3*y ≤ 2*z) :
    4/3 * ((x:ℝ)^3*C + (y:ℝ)^3*C) ≤ (z:ℝ)^3*C := by sorry

theorem recurse (hℓ : 1 ≤ ℓ) {C : ℝ} (hC : 0 ≤ C) (loss : ℕ → ℕ → ℝ)
    (short : ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → loss i j ≤ C)
    (step : ∀ i a j b, i+ℓ ≤ a → a+ℓ = j → j+ℓ ≤ b → b ≤ n →
      loss i b ≤ 4/3*(loss i j + loss a b)) (hib : i+2 ≤ b) (hb : b ≤ n) :
    loss i b ≤ ((b-i:ℕ):ℝ)^3*C := by sorry

end FourierSchur.DesignGap

end
end

-- Haar Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
theorem energy_nonneg (v : I → H) : 0 ≤ energy v := by sorry

theorem inner_sum_bound (f g : I → H) :
    ‖∑ i, inner ℂ (f i) (g i)‖ ^ 2 ≤ energy f * energy g := by sorry

def run (A : Matrix I I (Op H)) (v : I → H) : I → H :=
  fun i => ∑ j, A i j (v j)

def BlockBound (A : Matrix I I (Op H)) (K : ℝ) : Prop :=
  ∀ v : I → H, energy (run A v) ≤ K^2 * energy v

def EndBound (A : Matrix I I (Op H)) (R : ℝ) : Prop :=
  ∀ v : H, (∑ i, ∑ j, ‖A i j v‖^2) ≤ R * ‖v‖^2

theorem run_mul (A B : Matrix I I (Op H)) (v : I → H) :
    run (A * B) v = run A (run B v) := by sorry

theorem BlockBound.mul {A B : Matrix I I (Op H)} {K L : ℝ}
    (hA : BlockBound A K) (hB : BlockBound B L) : BlockBound (A * B) (K*L) := by sorry

theorem BlockBound.prod [DecidableEq I] (A : List (Matrix I I (Op H))) {K : ℝ}
    (h : ∀ a ∈ A, BlockBound a K) : BlockBound A.prod (K^A.length) := by sorry

theorem embedded_sum (x : I → ℝ) (e : J ↪ I) (hx : ∀ i, 0 ≤ x i) :
    (∑ j, x (e j)) ≤ ∑ i, x i := by sorry

theorem compress_end {A : Matrix I I (Op H)} {R : ℝ}
    (ha : EndBound A R) (e f : J ↪ I) : EndBound (A.submatrix e f) R := by sorry

theorem compress_block {A : Matrix I I (Op H)} {K : ℝ}
    (ha : BlockBound A K) (e f : J ↪ I) : BlockBound (A.submatrix e f) K := by sorry

variable [CompleteSpace H]

theorem trace_inner (A B : Matrix I I (Op H)) (v w : H) :
    inner ℂ w (Matrix.trace (A*B) v) =
      ∑ ij : I × I, inner ℂ (ContinuousLinearMap.adjoint (A ij.1 ij.2) w) (B ij.2 ij.1 v) := by sorry

/-- Cauchy–Schwarz with the row and column energies on the endpoint factors. -/
theorem trace_cs {A B : Matrix I I (Op H)} {R L : ℝ}
    (ha : EndBound (Aᴴ) R) (hb : EndBound B L) (hR : 0 ≤ R) (_hL : 0 ≤ L)
    (v w : H) :
    ‖inner ℂ w (Matrix.trace (A*B) v)‖^2 ≤ (R * ‖w‖^2) * (L * ‖v‖^2) := by sorry

omit [CompleteSpace H] in
theorem end_of_block_mul {B C : Matrix I I (Op H)} {K R : ℝ}
    (hb : BlockBound B K) (hc : EndBound C R) : EndBound (B * C) (K^2 * R) := by sorry

/-- A cycle of length two or longer. The interior product has norm at most K.
The squared endpoint bounds are both R. -/
theorem cycle_bound {A B C : Matrix I I (Op H)} {K R : ℝ}
    (ha : EndBound (Aᴴ) R) (hb : BlockBound B K) (hc : EndBound C R)
    (hK : 0 ≤ K) (hR : 0 ≤ R) : ‖Matrix.trace (A*B*C)‖ ≤ R * K := by sorry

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
      3*s^2*r * K^middle.length := by sorry

end FourierSchur.HaarTrace

end
end

-- Design Walk Energy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    step ρ S x = (Fintype.card I : ℂ)⁻¹ • ∑ i, ρ (S i) x := by sorry

variable [Nonempty I]

theorem sum_act (x : E) : ∑ i, ρ (S i) x = (Fintype.card I : ℂ) • step ρ S x := by sorry

theorem energy (x y : E) :
    ∑ i, ‖ρ (S i) x - y‖^2 =
      (Fintype.card I:ℝ) * (‖x‖^2 - 2*(⟪step ρ S x,y⟫_ℂ).re + ‖y‖^2) := by sorry

theorem variance (x : E) :
    ∑ i, ‖ρ (S i) x - step ρ S x‖^2 =
      (Fintype.card I:ℝ) * (‖x‖^2 - ‖step ρ S x‖^2) := by sorry

end FourierSchur.DesignWalk

end
end
