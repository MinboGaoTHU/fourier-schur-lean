import Reference.Foundations.GateBounds
import Reference.Foundations.Interpolation
import Reference.Synthesis.DenseLibrary
import Reference.Fourier.CosetCircuits
import Reference.Foundations.Encodings
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Reference.Foundations.PulseOperations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Reference.Interactions.CollectiveOperators
import Reference.HarmonicAnalysis.FockUnitaryFlow
import Reference.MatrixMultiplication.RationalRank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

-- Strip Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (col c).val < rowLen D (row c) := by sorry

theorem row_exists {D : Finset (Cell s)} (hD : IsLowerSet (D : Set (Cell s)))
    (j : Fin k) (n : ℕ) (h : n < rowLen D j) :
    ∃ c ∈ D, row c = j ∧ (col c).val = n := by sorry

theorem row_mem {D : Finset (Cell s)} (hD : IsLowerSet (D : Set (Cell s))) (c : Cell s) :
    c ∈ D ↔ (col c).val < rowLen D (row c) := by sorry

theorem before_iff (T : SYT s) (i : Fin k) (c : Cell s) :
    (col c).val < before T i (row c) ↔ T.val c < i := by sorry

theorem after_iff (G : SSYT s d) (i : Fin k) (c : Cell s) :
    (col c).val < after G i (row c) ↔ G.val c ≤ letters G i := by sorry

theorem rem_iff (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (c : Cell s) :
    c ∈ remCells G T i ↔
      before T i (row c) ≤ (col c).val ∧ (col c).val < after G i (row c) := by sorry

theorem current_mem (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    T.val.symm i ∈ remCells G T i := by sorry

theorem current_col (T : SYT s) (i : Fin k) :
    (col (T.val.symm i)).val = before T i (row (T.val.symm i)) := by sorry

theorem step_inclusion (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i j : Fin k) :
    before T i j ≤ after G i j := by sorry

theorem step_interlacing (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i a b : Fin k)
    (hab : a < b) : after G i b ≤ before T i a := by sorry

theorem step_available (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    before T i (row (T.val.symm i)) < after G i (row (T.val.symm i)) := by sorry

def start (T : SYT s) (i j : Fin k) : ℕ :=
  before T i j + if j = row (T.val.symm i) then 1 else 0

def rest (G : SSYT s d) (T : SYT s) (i : Fin k) : Finset (Cell s) :=
  (remCells G T i).erase (T.val.symm i)

theorem rest_iff (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k)
    (c : Cell s) :
    c ∈ rest G T i ↔ start T i (row c) ≤ (col c).val ∧ (col c).val < after G i (row c) := by sorry

/-- Enumerate one row by consecutive offsets after the first cell is deleted. -/
theorem prod_row (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i j : Fin k)
    (f : Cell s → ℝ) (g : ℕ → ℝ)
    (he : ∀ c ∈ rest G T i, row c = j → f c = g ((col c).val - start T i j)) :
    (∏ c ∈ (rest G T i).filter (fun c => row c = j), f c) =
    ∏ n ∈ range (after G i j - start T i j), g n := by sorry

def cellFactor (T : SYT s) (i : Fin k) (c : Cell s) : ℝ :=
  1 + ((content c : ℝ) - (content (T.val.symm i) : ℝ))⁻¹

def offset (T : SYT s) (i j : Fin k) : ℝ :=
  (before T i j : ℝ) - j.val - before T i (row (T.val.symm i)) + (row (T.val.symm i)).val

def lengths (G : SSYT s d) (T : SYT s) (i j : Fin k) : ℕ :=
  after G i j - before T i j

theorem row_factor (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i j : Fin k) :
    (∏ c ∈ (rest G T i).filter (fun c => row c = j), cellFactor T i c) =
    Refinement.rowFactor (offset T i) (lengths G T i) (row (T.val.symm i)) j := by sorry

/-- The exact squared coefficient of (B.3). -/
theorem row_formula (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    localProb G T i = rowProb G T i := by sorry

theorem amplitude_formula (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    Real.sqrt (localProb G T i) = Real.sqrt (rowProb G T i) := by sorry

/-- The remaining strip is literally ν / α. -/
theorem remaining_shape (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    remCells G T i = gt G ((letters G i).val + 1) \ path T i.val := by sorry

theorem remaining_size (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    (remCells G T i).card = (gt G ((letters G i).val + 1)).card - i.val := by sorry

theorem localProb_pos (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i : Fin k) :
    0 < localProb G T i := by sorry

def activeRows (G : SSYT s d) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => 0 < after G i j

theorem active_iff (G : SSYT s d) (T : SYT s) (ht : Refines G T) (i j : Fin k) :
    j ∈ activeRows G i ↔ j.val < (activeRows G i).card := by sorry

theorem ratio_erase (S : Finset (Fin k)) (r : Fin k) (hr : r ∈ S) (N D : Fin k → ℝ) :
    (∏ j ∈ S, N j) / (∏ j ∈ S.erase r, D j) =
    N r * ∏ j ∈ S.erase r, N j / D j := by sorry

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
        ((m : ℝ) * ∏ j ∈ S.erase r, ((α j : ℝ) - j.val - α r + r.val))) := by sorry

end FourierSchur.StripRows

end
end

-- Design Local Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    edge b i (.inl j) = pins b i j := by sorry

theorem edge_val (i : Fin (b-1)) (j : Fin 2) :
    (edge b i (.inl j)).val = i.val+j.val := by sorry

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
    place b i U = extend (edge b i) U := by sorry

theorem place_scalar (i : Fin (b-1)) (U V : UnitaryOn 2) (z : ℂ)
    (h : ∀ x, U x = z • V x) (ψ : Space b) :
    place b i U ψ = z • place b i V ψ := by sorry

abbrev Letter (b : ℕ) := Fin (b-1) × UnitaryOn 2

def localGate (p : Letter b) : Gate b :=
  ⟨2,Or.inr rfl,_,edge b p.1,p.2⟩

theorem localGate_act (p : Letter b) : (localGate p).act = place b p.1 p.2 := by sorry

def Adjacent (g : Gate b) : Prop :=
  ∃ i : Fin (b-1), ∃ U : UnitaryOn 2, g.act = place b i U

end FourierSchur.DesignLocal

end
end

-- Tensor Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    f (move u x) = f (move v x) := by sorry

def lift (r : Fin c → Fin b) (p : Fin c → Fin a) (m : Sorted k (Fin b))
    (f : Word k (Fin a) → ℂ) (z : Word k (Fin c)) : ℂ :=
  if sort (r ∘ z) = m then amp (Orbit m) * f (move (sorter (r ∘ z)) (p ∘ z)) else 0

variable (r : Fin c → Fin b) (p : Fin c → Fin a)
  {m : Sorted k (Fin b)} {f : Word k (Fin a) → ℂ}

theorem invariant (hf : Fixed m f) (g : Perm k) (z : Word k (Fin c)) :
    lift r p m f (move g z) = lift r p m f z := by sorry

def compress (m : Sorted k (Fin b)) (f : Word k (Fin a) → ℂ) : State (Sorted k (Fin c)) :=
  toLp 2 fun μ => lift r p m f μ.val / amp (Orbit μ)

theorem nonzero (μ : Sorted k (Fin c)) : amp (Orbit μ) ≠ 0 := by sorry

theorem expand (hf : Fixed m f) (z : Word k (Fin c)) :
    symmetric k (Fin c) (compress r p m f) z = lift r p m f z := by sorry

theorem paired (hf : Fixed m f) (z : Word k (Fin c)) (h : r ∘ z = m.val) :
    compress r p m f (sort z) = amp (Orbit m) * f (p ∘ z) / amp (Orbit (sort z)) := by sorry

end FourierSchur.TensorFiber

end
end

-- Recursion Node Plan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    load m (xs ++ ys) = load m xs + load m ys := by sorry

/-- The two conversions use different alphabets and different widths.
Both use exactly the capacity of the child being converted. -/
theorem conversion (hm : max s v ≤ m) (hw : v ≤ W)
    (hs : 1 ≤ s) (ht : (L^5)^2 ≤ 4*s) (hv : v ≤ 3*s) :
    (∀ q ∈ convertPair s v, Site.Valid L m W q) ∧
    load m (convertPair s v) ≤ 2 * min m (s*v) := by sorry

theorem child_account {xs : List Site} (hm : max s v ≤ m) (hw : v ≤ W)
    (hs : 1 ≤ s) (ht : (L^5)^2 ≤ 4*s) (hv : v ≤ 3*s)
    (h : (∀ q ∈ xs, Site.Valid L m W q) ∧
      load m xs + 2*min m (max s v * min s v) ≤ 3*a) :
    (∀ q ∈ xs ++ convertPair s v, Site.Valid L m W q) ∧
      load m (xs ++ convertPair s v) ≤ 3*a := by sorry

theorem from_plan (hL : 2 ≤ L) (hbig : (L^5)^4 < m)
    (plan : Plan (L^5) m W d s v a) :
    (∀ q ∈ sites L m d s v, Site.Valid L m W q) ∧
    load m (sites L m d s v) + 2*min m (s*v) ≤ 3*a := by sorry

end FourierSchur.RecursionNode

end

-- Design Walk Gap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (⟪step ρ S x,x⟫_ℂ).re ≤ (1 - 1/(8*(Fintype.card I:ℝ)*(K:ℝ)^2))*‖x‖^2 := by sorry

theorem upper_eigenvalue (h : Net ρ S K) (hk : 0 < K) {x : E} (hx : x ∈ (fixed ρ)ᗮ)
    (hz : x ≠ 0) {z : ℂ} (he : step ρ S x = z • x) :
    z.re ≤ 1 - 1/(8*(Fintype.card I:ℝ)*(K:ℝ)^2) := by sorry

/-- A comparison inequality with an arbitrary center gives a norm gap.
The center can in particular be the mean of a larger walk. -/
def Comparison (C : ℝ) : Prop :=
  ∀ x y, ‖x - (fixed ρ).starProjection x‖^2 ≤ C * ∑ i, ‖ρ (S i) x - y‖^2

def rate (C : ℝ) (n : ℕ) := 1 - 1/(2*C*n)

theorem rate_nonneg {C : ℝ} (hC : 1 ≤ C) {n : ℕ} (hn : 0 < n) : 0 ≤ rate C n := by sorry

theorem rate_lt {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n) : rate C n < 1 := by sorry

theorem contraction {C : ℝ} (hC : 0 < C) (h : Comparison ρ S C) {x : E}
    (hx : x ∈ (fixed ρ)ᗮ) : ‖step ρ S x‖ ≤ rate C (Fintype.card I) * ‖x‖ := by sorry

theorem contract (h : EvenNet ρ S K) (hinv : InverseClosed S) (hk : 0 < K)
    {x : E} (hx : x ∈ (fixed ρ)ᗮ) :
    ‖step ρ S x‖ ≤ (1-1/(32*(Fintype.card I:ℝ)*(K:ℝ)^2))*‖x‖ := by sorry

end FourierSchur.DesignWalk

end
end

-- Design Gap Subspace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Interval estimates on fixed subspaces -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignGap
open scoped InnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n ℓ : ℕ} (U : ℕ → ℕ → Submodule ℂ E) [∀ i j, (U i j).HasOrthogonalProjection]

def projections : Family E := fun i j => (U i j).starProjection

theorem projects (n : ℕ) : Projections (projections U) n := by sorry

theorem nested
    (h : ∀ i a j b, i ≤ a → a+2 ≤ j → j ≤ b → b ≤ n → U i b ≤ U a j) :
    Nested (projections U) n := by sorry

def Overlap (U : ℕ → ℕ → Submodule ℂ E) (n ℓ : ℕ) : Prop :=
  ∀ i a j b, i < a → a < j → j < b → b ≤ n → ℓ ≤ j-a →
    ∀ u v : E, u ∈ U i j → v ∈ U a b → u ∈ (U i b)ᗮ →
    ‖⟪u,v⟫_ℂ‖ ≤ (‖u‖^2+‖v‖^2)/15

theorem angle (h : Overlap U n ℓ) : Angle (projections U) n ℓ := by sorry

def Decreasing (U : ℕ → ℕ → Submodule ℂ E) (n : ℕ) : Prop :=
  ∀ i a j b, i ≤ a → a+2 ≤ j → j ≤ b → b ≤ n → U i b ≤ U a j

theorem subspace (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hd : Decreasing U n)
    (ha : Overlap U n ℓ) {C : ℝ} (hC : 0 ≤ C) {energy : ℕ → E → ℝ}
    (he : ∀ k, k < n-1 → ∀ x, 0 ≤ energy k x)
    (hs : Local (projections U) n ℓ C energy) (x : E) :
    ‖x - (U 0 n).starProjection x‖^2 ≤ (n:ℝ)^3 * C * ∑ k ∈ range (n-1), energy k x := by sorry

theorem subspace_point (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) (hd : Decreasing U n)
    (ha : Overlap U n ℓ) (x : E) {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ i j, i+2 ≤ j → j ≤ n → j-i ≤ 4*ℓ → ‖x - (U i j).starProjection x‖^2 ≤ D) :
    ‖x - (U 0 n).starProjection x‖^2 ≤ (n:ℝ)^3*D := by sorry

end FourierSchur.DesignGap

end
end

-- Design Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Explicit polynomial length of a nearest-neighbour random word -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignSize
variable {t T b : ℕ} {C δ : ℝ}

def overlap (t : ℕ) := 9 * Nat.clog 2 (t+1)

theorem valid (ht : 1 ≤ t) : 1 ≤ overlap t ∧ 128*t^2 ≤ 2^overlap t := by sorry

def rate (C : ℝ) (b T : ℕ) : ℝ := (b:ℝ)^3 * (C*(T:ℝ)^4044) + 1

theorem lower (hC : 0 ≤ C) (b T : ℕ) : 1 ≤ rate C b T := by sorry

theorem increase (hC : 0 ≤ C) (b : ℕ) (h : t ≤ T) :
    (b:ℝ)^3 * (C*(t:ℝ)^4044) ≤ rate C b T := by sorry

def steps (C : ℝ) (m b T : ℕ) (δ : ℝ) : ℕ :=
  ⌈2*rate C b T*((b-1)*m:ℕ)*Real.log (1/δ)⌉₊

theorem length (hC : 0 ≤ C) (m b T : ℕ) (hd : 0 < δ) (hd' : δ < 1) :
    (steps C m b T δ : ℝ) ≤
      2*((b:ℝ)^3*(C*(T:ℝ)^4044)+1)*(b*m:ℕ)*Real.log (1/δ)+1 := by sorry

end FourierSchur.DesignSize

end
end

-- Design Three
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ‖f.run a b c‖ = ‖a‖ * ‖b‖ * ‖c‖ := by sorry

def gram (b : I → B) (i j : I) := if i = j then (0:ℝ) else ‖⟪b i,b j⟫_ℂ‖

theorem small {b : I → B} (hb : ∀ i, ∑ j ∈ univ.erase i, ‖⟪b i,b j⟫_ℂ‖ ≤ 1/16) :
    Small (gram b) := by sorry

omit [Fintype I] in
theorem Embedding.off (a a' : I → A) (b : I → B) (hb : ∀ i, ‖b i‖ = 1)
    (c c' : I → C) :
    Off (gram b) (fun i => f.run (a i) (b i) (c i)) (fun i => f.run (a' i) (b i) (c' i)) := by sorry

theorem Embedding.angle (a y : I → A) (b : I → B) (c x : I → C)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1)
    (hg : ∀ i, ∑ j ∈ univ.erase i, ‖⟪b i,b j⟫_ℂ‖ ≤ 1/16)
    (hp : ∀ i, ⟪∑ j, f.run (a j) (b j) (x j),f.run (a i) (b i) (c i)⟫_ℂ = 0) :
    ‖⟪∑ i, f.run (a i) (b i) (x i),∑ i, f.run (y i) (b i) (c i)⟫_ℂ‖ ≤
      (‖∑ i, f.run (a i) (b i) (x i)‖^2 + ‖∑ i, f.run (y i) (b i) (c i)‖^2)/15 := by sorry

end FourierSchur.DesignOverlap

end
end

-- Duhamel Closure
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (1+C*h) * (e * Real.exp ((C+2)*t)) + e*h < e * Real.exp ((C+2)*(t+h)) := by sorry

theorem concatenate (P : Word ι → H → H) (y : ℝ → H) {B C : ℝ}
    (hC : 0 ≤ C) (hP : ∀ w v x, P (w++v) x = P v (P w x))
    (h₀ : P [] (y 0) = y 0) (hy : ContinuousOn y (Icc (0:ℝ) 1))
    (hs : Steps P y B C) {e : ℝ} (he : 0 < e) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ δ > (0:ℝ), ∃ w,
      charge id w < (B+1)*t + e + δ ∧ ‖P w (y 0) - y t‖ < e * Real.exp ((C+2)*t) + δ := by sorry

end FourierSchur.DuhamelClosure

end
end

-- Duhamel Dynkin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Pure d (MonoidAlgebra.single w c) := by sorry

theorem Pure.sum {α : Type*} (s : Finset α) (a : α → Poly ι) (h : ∀ i ∈ s, Pure d (a i)) :
    Pure d (∑ i ∈ s, a i) := by sorry

theorem Pure.mul (h : Pure d f) (k : Pure e g) : Pure (d+e) (f*g) := by sorry

theorem Pure.add (h : Pure d f) (k : Pure d g) : Pure d (f + g) := by sorry

theorem Pure.smul (h : Pure d f) (z : ℂ) : Pure d (z • f) := by sorry

theorem tangent_linear_add (d : ℕ) (A : R) (x y : R × ℂ) :
    ((bracket A (x+y).1 + ((x+y).2 * d) • A, 0) : R × ℂ) =
    (bracket A x.1 + (x.2 * d) • A, 0) + (bracket A y.1 + (y.2 * d) • A, 0) := by sorry

def tangent (d : ℕ) (A : R) : Module.End ℂ (R × ℂ) where
  toFun x := (bracket A x.1 + (x.2 * d) • A, 0)
  map_add' := tangent_linear_add d A
  map_smul' c x := by
    simp only [bracket, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul_comm,
      smul_mul_assoc, smul_sub, smul_add, smul_smul, mul_assoc, Prod.smul_mk, mul_zero]

theorem tangent_apply (d : ℕ) (A : R) (x : R × ℂ) :
    tangent d A x = (bracket A x.1 + (x.2 * d) • A, 0) := by sorry

def action (X : ι → R) : Poly ι →ₐ[ℂ] Module.End ℂ (R × ℂ) :=
  MonoidAlgebra.lift ℂ _ _ (FreeMonoid.lift (fun i => tangent 1 (X i)))

structure Realizes (X : ι → R) (d : ℕ) (f : Poly ι) (A : R) : Prop where
  homogeneous : Pure d f
  acts : action X f = tangent d A

variable {X : ι → R} {A B : R}

theorem Realizes.letter (X : ι → R) (i : ι) : Realizes X 1 (letter i) (X i) := by sorry

theorem Realizes.zero (X : ι → R) (d : ℕ) : Realizes X d 0 0 := by sorry

theorem Realizes.add (h : Realizes X d f A) (k : Realizes X d g B) :
    Realizes X d (f+g) (A+B) := by sorry

theorem Realizes.smul (h : Realizes X d f A) (c : ℂ) :
    Realizes X d (c • f) (c • A) := by sorry

theorem Realizes.sub (h : Realizes X d f A) (k : Realizes X d g B) :
    Realizes X d (f-g) (A-B) := by sorry

theorem Realizes.sum {α : Type*} (s : Finset α) (a : α → Poly ι) (b : α → R)
    (h : ∀ i ∈ s, Realizes X d (a i) (b i)) :
    Realizes X d (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by sorry

theorem Realizes.comm (h : Realizes X d f A) (k : Realizes X e g B) :
    Realizes X (d+e) (bracket f g) (bracket A B) := by sorry

end FourierSchur.DuhamelDynkin

end
end

-- Duhamel Jet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HasDerivAt (fun a => factor a (k+1)) (factor b k) b := by sorry

theorem jet_zero (X : ι → R) (w : Word ι) (n : ℕ) (i j : ι) (p : List ι) :
    jet X ((i,0)::w) n p j = jet X w n p j := by sorry

theorem jet_const (X : ι → R) (w : Word ι) (p : List ι) (j : ι) :
    jet X w 0 p j = nest X p j := by sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (X : ι → End E)

theorem jet_apply (w : Word ι) (i j : ι) (p : List ι) (v : E) (n : ℕ) (a : ℝ) :
    jet X ((i,a)::w) n p j v = ∑ k ∈ range (n+1), factor a k •
      jet X w (n-k) (List.replicate k i ++ p) j v := by sorry

theorem jet_deriv (w : Word ι) (i j : ι) (p : List ι) (v : E) (n : ℕ) (b : ℝ) :
    HasDerivAt (fun a => jet X ((i,a)::w) (n+1) p j v)
      (jet X ((i,b)::w) n (i::p) j v) b := by sorry

def truncation (L : ℕ) (w : Word ι) (p : List ι) (j : ι) (u : ℝ) (v : E) : E :=
  ∑ n ∈ range L, u^n • jet X w n p j v

theorem truncation_nil (k : ℕ) (p : List ι) (j : ι) (u : ℝ) (v : E) :
    truncation X (k+1) [] p j u v = nest X p j v := by sorry

theorem truncation_deriv (L : ℕ) (w : Word ι) (i j : ι) (p : List ι) (v : E) (u b : ℝ) :
    HasDerivAt (fun a => truncation X (L+1) ((i,a)::w) p j u v)
      (u • truncation X L ((i,b)::w) (i::p) j u v) b := by sorry

def approxLog (L : ℕ) (w : Word ι) (u : ℝ) (v : E) : E :=
  ∑ n ∈ range L, u^n • logJet X w n v

theorem approxLog_cons (L : ℕ) (w : Word ι) (i : ι) (v : E) (u b : ℝ) :
    approxLog X L ((i,b)::w) u v = approxLog X L w u v + b • truncation X L w [] i u v := by sorry

end FourierSchur.DuhamelJet

end
end

-- Query Flow Exp
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HasDerivAt (fun u => B (pulse A u v)) (B (A (pulse A t v))) t := by sorry

theorem unitary_pulse [CompleteSpace E] (A : E →L[ℂ] E) (h : star A = -A) (t : ℝ) :
    exp (t • A) ∈ unitary (E →L[ℂ] E) := by sorry

theorem inverse_pulse [CompleteSpace E] (A : E →L[ℂ] E) (t : ℝ) :
    pulse A t * pulse A (-t) = 1 := by sorry

theorem commute_pulse (A : E →L[ℂ] E) (v : E) (t : ℝ) :
    A (pulse A t v) = pulse A t (A v) := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem expTail_bound (n : ℕ) : ‖coeff n expTail‖ ≤ (1/2 : ℝ)^n := by sorry

theorem chi_one : coeff 0 chi = 1 := by sorry

theorem chi_rec (n : ℕ) :
    coeff (n+1) chi =
      -(∑ i ∈ range (n+1), coeff (i+1) expTail * coeff (n+1-(i+1)) chi) := by sorry

theorem chi_bound (n : ℕ) : ‖coeff n chi‖ ≤ 1 := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Algebra
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem project_eq {f g : Poly ι} : project L f = project L g ↔ truncate L f = truncate L g := by sorry

@[simp]
theorem project_truncate (f : Poly ι) : project L (truncate L f) = project L f := by sorry

theorem project_mass (f : Poly ι) : jetMass ρ (project L f) = wordNorm L ρ f := by sorry

theorem project_single_zero (w : FreeMonoid ι) (hw : L < w.length) (z : ℂ) :
    project L (MonoidAlgebra.single w z) = 0 := by sorry

theorem wordNorm_eq_zero (hρ : 0 < ρ) (f : Poly ι) :
    wordNorm L ρ f = 0 ↔ truncate L f = 0 := by sorry

/-- Filtration by least word length. -/
def Order (n : ℕ) (a : Jet ι L) : Prop := ∃ u : Series ι, X^n ∣ u ∧ cut L u = a

theorem order_any (a : Jet ι L) : Order 0 a := by sorry

theorem order_zero (n : ℕ) : Order n (0 : Jet ι L) := by sorry

theorem Order.add {a b : Jet ι L} {n : ℕ} (ha : Order n a) (hb : Order n b) :
    Order n (a+b) := by sorry

theorem Order.mul {a b : Jet ι L} {m n : ℕ} (ha : Order m a) (hb : Order n b) :
    Order (m+n) (a*b) := by sorry

theorem Order.smul {a : Jet ι L} {n : ℕ} (ha : Order n a) (z : ℂ) :
    Order n (z • a) := by sorry

theorem order_sum {α : Type*} (s : Finset α) (f : α → Jet ι L) (n : ℕ)
    (hf : ∀ i ∈ s, Order n (f i)) : Order n (∑ i ∈ s, f i) := by sorry

theorem Order.eq_zero {a : Jet ι L} (ha : Order (L+1) a) : a = 0 := by sorry

theorem order_one_of_constant (u : Series ι) (hu : constantCoeff u = 1) :
    Order 1 (1 - cut L u) := by sorry

theorem Order.pow {a : Jet ι L} (ha : Order 1 a) (n : ℕ) : Order n (a^n) := by sorry

/-- The nonconstant part of an expansion has nilpotence index ≤ L+1. -/
theorem Order.nilpotent {a : Jet ι L} (ha : Order 1 a) : a^(L+1) = 0 := by sorry

/-- Equation (G.3) in the actual quotient, for any operator preserving
the word-length filtration after multiplication by the positive-degree A. -/
theorem finite_solution (a : Jet ι L) (ha : Order 1 a) (J : Jet ι L →+ Jet ι L)
    (hJ : ∀ n x, Order n x → Order n (J x)) :
    let T : Jet ι L →+ Jet ι L := J.comp (AddMonoidHom.mulLeft a)
    Pulse.neumann T 1 L = 1 + T (Pulse.neumann T 1 L) := by sorry

/-- An explicit polynomial expression for an inverse, including the endpoint
inverses in Q. -/
def geometric {R : Type*} [Ring R] (L : ℕ) (u : R) : R :=
  ∑ i ∈ range (L+1), (1-u)^i

theorem geometric_inverse {R : Type*} [Ring R] (u : R) (hu : (1-u)^(L+1) = 0) :
    geometric L u * u = 1 ∧ u * geometric L u = 1 := by sorry

/-- The inverse bound from the geometric series. -/
theorem inverse_bound {R : Type*} [NormedRing R] (u ui : R) (h : u*ui = 1)
    (h1 : ‖(1 : R)‖ ≤ 1) (hu : ‖1-u‖ ≤ 1/2) : ‖ui‖ ≤ 2 := by sorry

theorem geometric_bound (hρ : 0 < ρ) (u : Jet ι L) (hu : Order 1 (1-u))
    (hb : jetMass ρ (1-u) ≤ 1/2) : jetMass ρ (geometric L u) ≤ 2 := by sorry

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
      20 * L * weight L ρ (v-u) := by sorry

end FourierSchur.FreeWords

end
end

-- Free Words Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Bounded N p := by sorry

theorem bounded_one : Bounded N (1 : PowerSeries R) := by sorry

theorem Bounded.sub {p q : PowerSeries R} (h : Bounded N p) (g : Bounded N q) :
    Bounded N (p-q) := by sorry

theorem Bounded.mul {p q : PowerSeries R} (h : Bounded M p) (g : Bounded N q) :
    Bounded (M+N) (p*q) := by sorry

theorem Bounded.pow {p : PowerSeries R} (h : Bounded N p) (i : ℕ) : Bounded (i*N) (p^i) := by sorry

theorem bounded_ordered (f : ℕ → PowerSeries R) (n : ℕ) (hf : ∀ i, Bounded M (f i)) :
    Bounded (n*M) (ordered f n) := by sorry

theorem Bounded.dilate [Algebra ℂ R] {p : PowerSeries R} (hp : Bounded N p) (c : ℂ) :
    Bounded N (dilate c p) := by sorry

theorem bounded_extrapolate [Algebra ℂ R] {q : PowerSeries R} {u : Rˣ}
    (hq : Bounded N q) (hi : Bounded N (invOfUnit q u)) :
    Bounded ((2*L-1)*N) (extrapolate q u L) := by sorry

variable [Algebra ℂ R]

/-- Evaluation including all coefficients through the prescribed degree. -/
def eval (N : ℕ) (z : ℂ) (p : PowerSeries R) : R :=
  ∑ j ∈ range (N+1), z^j • coeff j p

@[simp]
theorem eval_one (z : ℂ) : eval N z (1 : PowerSeries R) = 1 := by sorry

theorem Bounded.eval_eq {p : PowerSeries R} (h : Bounded M p) (hle : M ≤ N) (z : ℂ) :
    eval N z p = eval M z p := by sorry

theorem eval_dilate (N : ℕ) (z c : ℂ) (p : PowerSeries R) :
    eval N z (dilate c p) = eval N (z*c) p := by sorry

theorem eval_mul {p q : PowerSeries R} (hp : Bounded M p) (hq : Bounded N q) (z : ℂ) :
    eval (M+N) z (p*q) = eval M z p * eval N z q := by sorry

theorem eval_ordered (f : ℕ → PowerSeries R) (n : ℕ) (hf : ∀ i, Bounded M (f i)) (z : ℂ) :
    eval (n*M) z (ordered f n) = ordered (fun i => eval M z (f i)) n := by sorry

/-- Evaluation at the actual nodes in lines 3 and 13 of Algorithm G.1. -/
theorem eval_extrapolate {q : PowerSeries R} {u : Rˣ} (hq : Bounded N q)
    (hi : Bounded N (invOfUnit q u)) (L : ℕ) (z : ℂ) :
    eval ((2*L-1)*N) z (extrapolate q u L) =
      ordered (fun j => eval N (z * node L (j+1))
        (if (j+1)%2 = 0 then invOfUnit q u else q)) (2*L-1) := by sorry

theorem eval_inverse {p q : PowerSeries R} (hp : Bounded M p) (hq : Bounded N q)
    (h : p*q = 1) (z : ℂ) : eval M z p * eval N z q = 1 := by sorry

section Budget

variable {A : Type*} [NormedRing A] {ρ : ℝ}

theorem Bounded.budget_eq {p : PowerSeries A} (h : Bounded M p) (hle : M ≤ N) :
    budget N ρ p = budget M ρ p := by sorry

theorem eval_norm [NormedAlgebra ℂ A] {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (p : PowerSeries A) : ‖eval N z p‖ ≤ budget N ρ p := by sorry

end Budget
end FourierSchur.FreeWords

end
end

-- Grid Endpoint ODE
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    E 1 = U 1 * E 0 := by sorry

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
    specialize L E 1 (ν*1) 0 = cut L (U 1) * specialize L E 0 (ν*0) 0 := by sorry

end FourierSchur.GridSymbol

end
end

-- Query Coefficients Defs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    value (.infinite x φ δ) t (x*δ*t) = Transport.weight (x*(1+δ*t)) φ / (1+δ*t) := by sorry

end FourierSchur.QueryCoefficients

end
end

-- Fock Unitary Extension
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Unitary extension from the invariant graph domain. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.FockUnitary.Family
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (F : Family E) {A : Module.End ℂ F.V} (G : Flow A)

theorem embedding_dense : DenseRange F.space.subtypeₗᵢ := by sorry

def extension : ℝ → Completion E ≃ₗᵢ[ℂ] Completion E :=
  full F.space.subtypeₗᵢ F.embedding_dense G

theorem extension_zero (x : Completion E) : F.extension G 0 x = x := by sorry

theorem extension_add (s t : ℝ) (x : Completion E) :
    F.extension G (s+t) x = F.extension G s (F.extension G t x) := by sorry

theorem extension_continuous (x : Completion E) : Continuous (fun t => F.extension G t x) := by sorry

theorem extension_domain (t : ℝ) (x : F.V) :
    F.extension G t x.val = (G.U t x).val := by sorry

theorem extension_deriv (x : F.V) (t : ℝ) :
    HasDerivAt (fun s => F.extension G s x.val) (A (G.U t x)).val t := by sorry

end FourierSchur.FockUnitary.Family

end
end

-- Recursion Node Tensor List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (segmentList s n).length = n/s+1 ∧ (segmentList s n).sum = n := by sorry

theorem segment_fit (hs : 0 < s) (hl : l ∈ segmentList s n) : l ≤ s ∧ l ≤ n := by sorry

theorem invoice_flat {α : Type} (f : ℕ → ℕ → ℝ) (z : List α) (g : α → List (ℕ × ℕ)) :
    invoice f (z.flatMap g) = (z.map fun i => invoice f (g i)).sum := by sorry

theorem invoice_four (f : ℕ → ℕ → ℝ) (l : ℕ) :
    invoice f (fourierList l) = 4 * (if l ≤ 1 then 0 else f l l) := by sorry

theorem invoice_tensor (f : ℕ → ℕ → ℝ) (s a : ℕ) :
    invoice f (tensorCalls s a) =
      4 * packed (fun l => if l ≤ 1 then 0 else f l l) s (a^2) := by sorry

theorem child_equation (D : Node m W B) (X : ℝ) (f : ℕ → ℕ → ℝ)
    {calls tensors : List ℕ} (hc : List.ofFn D.d = calls) (ht : List.ofFn D.a = tensors) :
    invoice f (childList W (segmentSize (radius m W) X) calls tensors) =
      D.children X f := by sorry

theorem child_valid (D : Node m W B) (hm : 2 ≤ m) (hw : 1 ≤ W) (hx : 1 < X)
    {calls tensors : List ℕ} (hc : List.ofFn D.d = calls) (ht : List.ofFn D.a = tensors)
    {c : ℕ × ℕ} (h : c ∈ childList W (segmentSize (radius m W) X) calls tensors) :
    2 ≤ c.1 ∧ c.1 < m ∧ 1 ≤ c.2 ∧ c.2 ≤ c.1 ∧
      (c.2 = min W c.1 ∨ (c.2 = c.1 ∧ c.1 ≤ segmentSize (radius m W) X)) := by sorry

def residueCost (p : ℝ) (s a : ℕ) :=
  ((segmentList s (a^2)).length : ℝ) * (a:ℝ) ^ (2+p)

theorem work_equation (D : Node m W B) (p X : ℝ)
    {tensors : List ℕ} (ht : List.ofFn D.a = tensors) :
    D.work p X = m * B +
      (tensors.map (residueCost p (segmentSize (radius m W) X))).sum * B := by sorry

end FourierSchur.RecursionNode

end
end

-- Fourier Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    pack n w f p = (f i).val.testBit j.val := by sorry

theorem pack_injective (n w : ℕ) : Function.Injective (pack n w) := by sorry

/-- The logical payload, before padding to capacity n. -/
abbrev Frame (n : ℕ) := Σ l : Fin (n+1), Fin l.val → Fin 4 → Fin l.val

def fields (x : Frame n) : Fin (n*4+1) → Fin (n+1) :=
  Fin.cases x.1 fun j =>
    let p : Fin n × Fin 4 := finProdFinEquiv.symm j
    if h : p.1.val < x.1.val then
      (x.2 ⟨p.1.val,h⟩ p.2).castLE x.1.isLt.le
    else 0

theorem first (x : Frame n) : fields x 0 = x.1 := by sorry

theorem record (x : Frame n) (i : Fin n) (z : Fin 4) (h : i.val < x.1.val) :
    (fields x (finProdFinEquiv (i,z)).succ).val = (x.2 ⟨i.val,h⟩ z).val := by sorry

theorem padding (x : Frame n) (i : Fin n) (z : Fin 4) (h : x.1.val ≤ i.val) :
    fields x (finProdFinEquiv (i,z)).succ = 0 := by sorry

theorem fields_injective (n : ℕ) : Function.Injective (fields (n := n)) := by sorry

def images (x : Images n) : Frame n :=
  ⟨x.1,fun i z => if z = 0 then x.2 i else ⟨0,Nat.zero_lt_of_lt i.isLt⟩⟩

theorem images_injective (n : ℕ) : Function.Injective (images (n := n)) := by sorry

def coords (L : FourierLabel k) (i : Fin k) : Fin 4 → Fin k :=
  ![row (L.2.1.val.symm i), col (L.2.1.val.symm i),
    row (L.2.2.val.symm i), col (L.2.2.val.symm i)]

theorem shape_range {s : Shape k} (P : SYT s) (x : Fin k × Fin k) :
    x ∈ s.val ↔ ∃ i, (P.val.symm i).val = x := by sorry

theorem coords_injective (k : ℕ) : Function.Injective (coords (k := k)) := by sorry

def pairs (x : Pairs n) : Frame n := ⟨x.1,coords x.2⟩

theorem pairs_injective (n : ℕ) : Function.Injective (pairs (n := n)) := by sorry

/-- One length field followed by n entry records, four fields per entry. -/
def code (n : ℕ) : GateBounds.Code (GateBounds.Images n) (GateBounds.Pairs n) where
  wires := (n*4+1) * bits (n+1)
  input := ⟨pack n _ ∘ fields ∘ images,
    (pack_injective n _).comp ((fields_injective n).comp (images_injective n))⟩
  output := ⟨pack n _ ∘ fields ∘ pairs,
    (pack_injective n _).comp ((fields_injective n).comp (pairs_injective n))⟩

theorem wires (n : ℕ) : (code n).wires = (n*4+1)*Nat.clog 2 (n+1) := by sorry

theorem wires_le (hn : 1 ≤ n) : (code n).wires ≤ 5*n*bits (n+1) := by sorry

/-- The retained length occupies the same low bits on input and output. -/
theorem length_bits (l : Fin (n+1)) (g : Perm l.val) (L : FourierLabel l.val)
    (j : Fin (bits (n+1))) (p : Fin (code n).wires) (hp : p.val = j.val) :
    (code n).input ⟨l,g⟩ p = l.val.testBit j.val ∧
    (code n).output ⟨l,L⟩ p = l.val.testBit j.val := by sorry

/-- At an occupied slot the first input field stores the image. -/
theorem image_record (l : Fin (n+1)) (g : Perm l.val)
    (i : Fin n) (hi : i.val < l.val) :
    (fields (images (n := n) ⟨l,g⟩) (finProdFinEquiv (i, (0 : Fin 4))).succ).val =
    (g ⟨i.val,hi⟩).val := by sorry

/-- Entry t of both output tableaux can be read directly from record t. -/
theorem pair_record (l : Fin (n+1)) (L : FourierLabel l.val)
    (i : Fin n) (hi : i.val < l.val) (z : Fin 4) :
    (fields (pairs (n := n) ⟨l,L⟩) (finProdFinEquiv (i,z)).succ).val =
    (coords L ⟨i.val,hi⟩ z).val := by sorry

end FourierSchur.FourierCode

end
end

-- Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      Real.log (2 * (n:ℝ) * q) ≤ 2 * Real.log (2 * n / ε) := by sorry

theorem specialize {t : ℕ → ℕ → Task} {ok : ℕ → ℕ → Prop} {cost : ℕ → ℕ → ℝ}
    {C c ε : ℝ} {n v : ℕ} (h : generated t ok cost C c) (hC : 0 < C) (hc : 0 < c)
    (ho : ok n v) (hw : 0 ≤ cost n v)
    (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    (t n v).both (cost n v * ((C * 2^c) * Real.log (2*n/ε)^c)) ε := by sorry

theorem to_instances {D : Data} {τ : ℝ} (h : statement D τ) : GateTheorem D τ := by sorry

end FourierSchur.Uniform

end
end

-- Grid Cutoff Extension
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem flat_left (hp : p ≤ degree L) (ht : t ≤ -1) : iteratedDeriv p (g L) t = 0 := by sorry

theorem flat_right (hp : p ≤ degree L) (hp' : 0 < p) (ht : 0 ≤ t) :
    iteratedDeriv p (g L) t = 0 := by sorry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def poly (n : ℕ) (f : ℝ → E) := taylorWithinEval f n (Icc 0 1) 0

theorem poly_deriv (hp : p ≤ n) (f : ℝ → E) :
    iteratedDeriv p (poly n f) = poly (n-p) (iteratedDerivWithin p f (Icc 0 1)) := by sorry

theorem poly_smooth (n p : ℕ) (f : ℝ → E) : ContDiff ℝ p (poly n f) := by sorry

theorem poly_origin (hp : p ≤ n) (f : ℝ → E) :
    iteratedDeriv p (poly n f) 0 = iteratedDerivWithin p f (Icc 0 1) 0 := by sorry

theorem within_add (i p : ℕ) (f : ℝ → E) :
    iteratedDerivWithin i (iteratedDerivWithin p f (Icc 0 1)) (Icc 0 1) =
      iteratedDerivWithin (i+p) f (Icc 0 1) := by sorry

theorem poly_bound (hp : p ≤ n) (hP : 0 < P) (ht : |t| * P ≤ 1)
    (f : ℝ → E) (hf : ∀ j ≤ n, ‖iteratedDerivWithin j f (Icc 0 1) 0‖ ≤ P^(j+1)) :
    ‖iteratedDeriv p (poly n f) t‖ ≤
      P^(p+1) * ∑ i ∈ range (n-p+1), (i.factorial:ℝ)⁻¹ := by sorry

def tail (L : ℕ) (P : ℝ) (f : ℝ → E) (t : ℝ) :=
  g L (P*t) • poly (4*L) f t

theorem tail_smooth (hp : p ≤ 4*L) (P : ℝ) (f : ℝ → E) :
    ContDiff ℝ p (tail L P f) := by sorry

theorem tail_zero (L : ℕ) (hP : 0 < P) (f : ℝ → E) (ht : t ≤ -1/P) :
    tail L P f t = 0 := by sorry

theorem tail_origin (hp : p ≤ 4*L) (hP : 0 < P) (f : ℝ → E) :
    iteratedDeriv p (tail L P f) 0 = iteratedDerivWithin p f (Icc 0 1) 0 := by sorry

end FourierSchur.GridCutoff

end
end

-- Grid Seed Profiles
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Scalar symbols of the cutoff and the three frequency modes -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords Finset
variable {ι : Type*} {N L : ℕ} {B P : ℝ}

theorem scalar_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ N f) {p : ℕ} (hp : p ≤ N) :
    iteratedDeriv p (fun t => (f t:ℂ)) = fun t => Complex.ofReal (iteratedDeriv p f t) := by sorry

theorem derivative_price (hp : 0 ≤ P) (hB : P ≤ B) (p : ℕ) :
    P^(p+1) ≤ P * p.factorial * B^p := by sorry

theorem cutoff_bound (hL : 4 ≤ L) (hB : (L:ℝ)^4 ≤ B) :
    Bound (4*L) B 0 True ((L:ℝ)^4) (fun t _ _ => (GridCutoff.g L t : ℂ) • (1 : Poly ι)) := by sorry

theorem frequency_bound (hp : 0 ≤ P) (hB : P ≤ B) (c : ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℂ)
    (hs : ∀ m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ N (a m))
    (hc : ∀ t θ, (c t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, Complex.exp ((m:ℂ)*Complex.I*θ) * a m t)
    (hb : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ N, ∀ t ≤ 1, ‖iteratedDeriv p (a m) t‖ ≤ P^(p+1)) :
    Bound N B 1 False (3*P) (fun t θ _ => (c t θ:ℂ) • (1:Poly ι)) := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Primitive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ContDiff ℝ p ((if j = 0 then f else 0) - deriv (J ν m j f)) := by sorry

theorem source_zero (ν : ℝ) (m : ℤ) (j : ℕ) (hz : ∀ t ≤ -1, f t = 0) :
    ∀ t ≤ -1, ((if j = 0 then f else 0) - deriv (J ν m j f)) t = 0 := by sorry

theorem source_norm (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ p f) (hM : 0 ≤ M)
    (hfM : ∀ t ≤ 1, ‖iteratedDeriv p f t‖ ≤ M)
    (hjM : ∀ t ≤ 1, ‖iteratedDeriv (p+1) (J ν m j f) t‖ ≤ 12^(j+1)*M) :
    ∀ t ≤ 1, ‖iteratedDeriv p ((if j = 0 then f else 0) - deriv (J ν m j f)) t‖ ≤
      2*(12^(j+1)*M) := by sorry

theorem J_norm (hν : 0 ≤ ν) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ (p+2*j : ℕ) f)
    (hz : ∀ t ≤ -1, f t = 0) (hM : ∀ q ≤ p+2*j, ∀ t ≤ 1, ‖iteratedDeriv q f t‖ ≤ M) :
    ∀ t ≤ 1, ‖iteratedDeriv p (J ν m j f) t‖ ≤ 12^(j+1)*M := by sorry

end FourierSchur.GridPrimitive

end
end

-- Grid Primitive Partial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HasDerivAt (partialSum ν m d f w) (∑ j ∈ range d, w^j * deriv (J ν m j f) t) t := by sorry

theorem partial_eq (hν : 0 ≤ ν) (m : ℤ) {d : ℕ} (hd : 0 < d)
    (f : ℝ → ℂ) (hf : Continuous f) (w : ℂ) (t : ℝ) :
    ((a ν : ℂ) + w) * (∑ j ∈ range d, w^j * deriv (J ν m j f) t) +
        (m : ℂ) * Complex.I * (b ν : ℂ) * partialSum ν m d f w t =
      ((a ν : ℂ) + w) * f t + w^d *
        (deriv (J ν m (d-1) f) t - (if d = 1 then f t else 0)) := by sorry

theorem affine_deriv (x h y τ : ℝ) :
    HasDerivAt (fun s => x+s*h*y) (h*y) τ := by sorry

theorem trajectory_hasDerivAt (hν : 0 ≤ ν) (m : ℤ) {d : ℕ} (hd : 0 < d)
    (f : ℝ → ℂ) (hf : Continuous f) (w t θ h τ : ℝ) :
    HasDerivAt
      (fun s : ℝ => Complex.exp ((m:ℂ) * Complex.I * (↑(θ+s*h*b ν) : ℂ)) *
        partialSum ν m d f w (t+s*h*(a ν+w)))
      ((h : ℂ) * Complex.exp ((m:ℂ) * Complex.I * (↑(θ+τ*h*b ν) : ℂ)) *
        (((a ν : ℂ) + w) * f (t+τ*h*(a ν+w)) + (w:ℂ)^d *
          (deriv (J ν m (d-1) f) (t+τ*h*(a ν+w)) -
            (if d = 1 then f (t+τ*h*(a ν+w)) else 0)))) τ := by sorry

end FourierSchur.GridPrimitive

end
end
