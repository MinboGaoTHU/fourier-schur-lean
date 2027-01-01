import Reference.Foundations.Interpolation
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Matrix.Normed
import Reference.Foundations.CircuitModel
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Data.Fintype.Sum
import Reference.Foundations.ErrorBounds

-- C Four Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Bound Q k A := by sorry

theorem Bound.zero (hq : 2 ≤ Q) : Bound Q n (0 : Matrix X Y ℝ) := by sorry

theorem Bound.one [DecidableEq X] (hq : 2 ≤ Q) : Bound Q n (1 : Matrix X X ℝ) := by sorry

theorem Bound.neg {A : Matrix X Y ℝ} (h : Bound Q n A) : Bound Q n (-A) := by sorry

theorem Bound.sub {A B : Matrix X Y ℝ} (ha : Bound Q n A) (hb : Bound Q n B) (hq : 2 ≤ Q) :
    Bound Q (n+1) (A-B) := by sorry

theorem Bound.mul [Fintype Y] {A : Matrix X Y ℝ} {B : Matrix Y Z ℝ}
    (ha : Bound Q n A) (hb : Bound Q k B) (hq : 2 ≤ Q) (hy : (Fintype.card Y : ℝ) ≤ Q) :
    Bound Q (n+k+1) (A*B) := by sorry

theorem Bound.block {A : Matrix X Z ℝ} {B : Matrix X T ℝ} {C : Matrix Y Z ℝ} {D : Matrix Y T ℝ}
    (ha : Bound Q n A) (hb : Bound Q n B) (hc : Bound Q n C) (hd : Bound Q n D) :
    Bound Q n (fromBlocks A B C D) := by sorry

theorem Bound.rows {A : Matrix X Z ℝ} {B : Matrix Y Z ℝ}
    (ha : Bound Q n A) (hb : Bound Q n B) : Bound Q n (fromRows A B) := by sorry

theorem Bound.cols {A : Matrix X Y ℝ} {B : Matrix X Z ℝ}
    (ha : Bound Q n A) (hb : Bound Q n B) : Bound Q n (fromCols A B) := by sorry

theorem Bound.euclidean [Fintype X] [Fintype Y] {A : Matrix X Y ℝ}
    (ha : Bound Q n A) (hq : 2 ≤ Q) (hx : (Fintype.card X : ℝ) ≤ Q)
    (hy : (Fintype.card Y : ℝ) ≤ Q) : EuclideanLE A (Q^(n+1)) := by sorry

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (K : Matrix X Y ℝ) (B : Matrix Y X ℝ) (D W : Matrix Y Y ℝ) (G : Matrix X X ℝ)

def H : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := fromBlocks 0 K (-B) D

def Hinv : Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  fromBlocks G (-(G*K*W)) (W*B*G) (W-W*B*G*K*W)

theorem inverse_formula (hw : D*W = 1) (hg : K*(W*B)*G = 1) :
    H K B D * Hinv K B W G = 1 := by sorry

theorem full_bound (hq : 2 ≤ Q) (hx : (Fintype.card X : ℝ) ≤ Q) (hy : (Fintype.card Y : ℝ) ≤ Q)
    (hxy : (Fintype.card (X ⊕ Y) : ℝ) ≤ Q)
    (hk : Bound Q 1 K) (hb : Bound Q 1 B) (hd : Bound Q 2 D)
    (hw : Bound Q 3 W) (hg : Bound Q 1 G) (hD : D*W = 1) (hG : K*(W*B)*G = 1) :
    IsUnit (H K B D).det ∧ EuclideanLE (H K B D) (Q^15) ∧
      EuclideanLE (H K B D)⁻¹ (Q^15) := by sorry

end FourierSchur.CFourBlocks

end
end

-- C Four Polynomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (∑ a ∈ range (D+1), mono l d k a*x^a) = ((x-l)/d)^k := by sorry

theorem poly_eq (l d x : ℝ) (D : ℕ) :
    (∑ a : Fin (D+1), poly D l d a.val*x^a.val) =
      ∑ k ∈ range (D+1), ((x-l)/d)^k := by sorry

theorem mono_bound (hn : 2 ≤ N) (hl : |l| ≤ N) (hd : 1/2 ≤ d) (hk : k ≤ D) :
    |mono l d k a| ≤ N^(3*D) := by sorry

theorem poly_bound (hn : 2 ≤ N) (hl : |l| ≤ N) (hd : 1/2 ≤ d) (hD : (D:ℝ)+1 ≤ N^3) :
    |poly D l d a| ≤ N^(3*D+3) := by sorry

def quantize (T x : ℝ) : ℝ := (⌊T*x⌋ : ℤ) / T

theorem quantize_close {T : ℝ} (hT : 0 < T) (x : ℝ) : |quantize T x - x| ≤ 1/T := by sorry

theorem quantize_bound {T : ℝ} (hT : 2 ≤ T) (hx : |x| ≤ T/2) : |quantize T x| ≤ T := by sorry

theorem quantize_bits {T : ℝ} (hT : 2 ≤ T) (hx : |x| ≤ T/2) :
    ∃ z : ℤ, |(z:ℝ)| ≤ T^2 ∧ quantize T x = (z:ℝ)/T := by sorry

end FourierSchur.CFourPolynomial

end
end

-- C Four Principal
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform bounds for all principal systems after replacing the interpolation rows.
The auxiliary operator norm in the resolvent argument is the maximum absolute row sum. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.Operator Ring
namespace FourierSchur.CFourPrincipal
open Interpolation Matrix Finset WithLp

variable {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℝ} {N K : ℝ}

theorem row_sum (M : Matrix α β ℝ) (h : 0 ≤ K) :
    ‖M‖ ≤ K ↔ ∀ i, (∑ j, |M i j|) ≤ K := by sorry

theorem entry_bound (M : Matrix α β ℝ) (h : ‖M‖ ≤ K) (i : α) (j : β) : |M i j| ≤ K := by sorry

theorem norm_bound (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hn : (Fintype.card β : ℝ) ≤ N) (he : ∀ i j, |M i j| ≤ K) : ‖M‖ ≤ N*K := by sorry

variable {m : ℕ} {x : Nodes m}
abbrev Output (m : ℕ) := Matrix (Fin m × Bool) (Fin m) ℝ

def selected (p : Bits m) (U : Finset (Fin m)) (F : Output m) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => if i ∈ U then (F (i,false) j + F (i,true) j) / 2 else F (i,p i) j

theorem selected_E (x : Nodes m) (p : Bits m) (U : Finset (Fin m)) (a : ℝ) :
    selected p U (E x a) = A x a p U := by sorry

theorem selected_close (p : Bits m) (U : Finset (Fin m)) {F G : Output m}
    (he : ∀ i j, |F i j - G i j| ≤ K) (i j : Fin m) :
    |selected p U F i j - selected p U G i j| ≤ K := by sorry

theorem card_le (hm : (m : ℝ) ≤ N) (J : Finset (Fin m)) : (Fintype.card J : ℝ) ≤ N := by sorry

/-- The envelope allows an extra error of N⁻⁹⁰ from coefficient quantization. -/
theorem principal (gx : Geometry x N) (hN : 32 ≤ N) (hm : (m : ℝ) ≤ N)
    {F : Output m} (he : ∀ i j, |F i j - E x (shiftScale N) i j| ≤ 1/N^81)
    (p : Bits m) (U J : Finset (Fin m)) :
    IsUnit (restricted (selected p U F) J).det ∧
    ∀ i j, |(restricted (selected p U F) J)⁻¹ i j| ≤ 2*N^28 := by sorry

end FourierSchur.CFourPrincipal

end
end

-- C One Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    L.read z b j = z (L.ix ⟨b,j⟩) := by sorry

theorem Lists.coord_ix (L : Lists m n) (b : Fin L.count) (j : Fin (L.len b)) :
    L.coord (L.ix ⟨b,j⟩) = L.x b j := by sorry

theorem Lists.block_ix (L : Lists m n) (b : Fin L.count) (j : Fin (L.len b)) :
    L.block (L.ix ⟨b,j⟩) = b := by sorry

theorem Lists.coord_bound (L : Lists m n) (i : Fin m) :
    -(n:ℤ) ≤ L.coord i ∧ L.coord i ≤ n := by sorry

theorem Lists.ix_mono (L : Lists m n) (b : Fin L.count) :
    StrictMono (fun j : Fin (L.len b) => L.ix ⟨b,j⟩) := by sorry

theorem Lists.total (L : Lists m n) : ∑ b, L.len b = m := by sorry

theorem Lists.len_le (L : Lists m n) (b : Fin L.count) : L.len b ≤ m := by sorry

theorem Lists.separated (L : Lists m n) (b : Fin L.count) :
    Refinement.Separated (L.nodes b) := by sorry

theorem Lists.geometry (L : Lists m n) (hN : 32*n ≤ N) (b : Fin L.count) :
    Geometry (L.nodes b) (N:ℝ) := by sorry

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem record_inj : Function.Injective (record (a:=a) (s:=s)) := by sorry

theorem bound (a : Shape k) :
    Fintype.card (SSYT a s) ≤ Fintype.card (SYT a) * (s+k-1).choose k := by sorry

theorem products (hk : k ≤ s) :
    ((s:ℝ) - 2*(k:ℝ)^2) * s.ascFactorial k ≤ (s:ℝ) * s.descFactorial k := by sorry

theorem ratio (hs : 0 < s) (hk : k ≤ s) :
    (1 - 2*(k:ℝ)^2/s) * s.ascFactorial k ≤ (s.descFactorial k : ℝ) := by sorry

theorem sqrt_bound (a : Shape k) (hs : 0 < s) (hk : k ≤ s) (ha : Nonempty (SSYT a s)) :
    1 - 2*(k:ℝ)^2/(s:ℝ) ≤ Real.sqrt (((s.choose k:ℝ) * Fintype.card (SYT a) /
      Fintype.card (SSYT a s)) * ((s.choose k:ℝ) * k.factorial / (s:ℝ)^k)) := by sorry

end FourierSchur.InitDimension

end
end

-- Refinement Pad Shape
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Theorem 3.1. Extension of a diagram by filling the end of its first row. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefinementPad
open Tableaux Finset
variable {k n : ℕ} (hn : k ≤ n)

theorem width_le (s : Shape k) : width s ≤ k := by sorry

theorem col_lt {s : Shape k} (c : Cell s) : (col c).val < width s := by sorry

def loc (s : Shape k) : Cell s ⊕ Fin (n-k) → Fin n × Fin n
  | .inl c => (Fin.castLE hn (row c),Fin.castLE hn (col c))
  | .inr j => (⟨0,by have := j.isLt; omega⟩,⟨width s + j.val,by have := width_le s; have := j.isLt; omega⟩)

theorem loc_injective (s : Shape k) : Function.Injective (loc hn s) := by sorry

def region (s : Shape k) := univ.image (loc hn s)

theorem region_card (s : Shape k) : (region hn s).card = n := by sorry

theorem below {s : Shape k} (a : Fin n × Fin n) (c : Cell s) (h : a ≤ loc hn s (.inl c)) :
    a ∈ region hn s := by sorry

theorem region_lower (s : Shape k) : IsLowerSet (region hn s : Set (Fin n × Fin n)) := by sorry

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

theorem cells_old {s : Shape k} (c : Cell s) : cells hn s (.inl c) = old hn c := by sorry

theorem cells_extra (s : Shape k) (j : Fin (n-k)) : cells hn s (.inr j) = extra hn s j := by sorry

theorem old_row {s : Shape k} (c : Cell s) : (row (old hn c)).val = (row c).val := by sorry

theorem old_col {s : Shape k} (c : Cell s) : (col (old hn c)).val = (col c).val := by sorry

theorem extra_row (s : Shape k) (j : Fin (n-k)) : (row (extra hn s j)).val = 0 := by sorry

theorem extra_col (s : Shape k) (j : Fin (n-k)) :
    (col (extra hn s j)).val = width s + j.val := by sorry

theorem equal_of_width_le {s t : Shape k} (h : shape hn s = shape hn t)
    (hw : width s ≤ width t) : s = t := by sorry

theorem shape_injective : Function.Injective (shape hn) := by sorry

end FourierSchur.RefinementPad

end
end

-- Small Fourier Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. Last-image cosets of the subgroup fixing the maximum. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux
variable {k : ℕ}

def cycle (i : Fin (k+1)) : Perm (k+1) := Errors.insertDigit (i,1)
def lift (g : Perm k) : Perm (k+1) := Errors.insertDigit (Fin.last k,g)

theorem cycle_last (i : Fin (k+1)) : cycle i (Fin.last k) = i := by sorry

theorem cycle_cast (i : Fin (k+1)) (j : Fin k) : cycle i j.castSucc = i.succAbove j := by sorry

theorem lift_last (g : Perm k) : lift g (Fin.last k) = Fin.last k := by sorry

theorem lift_cast (g : Perm k) (i : Fin k) : lift g i.castSucc = (g i).castSucc := by sorry

theorem lift_one (k : ℕ) : lift (1 : Perm k) = 1 := by sorry

theorem cycle_one (k : ℕ) : cycle (Fin.last k) = 1 := by sorry

theorem lift_mul (g h : Perm k) : lift (g*h) = lift g * lift h := by sorry

theorem swap_cast (i j z : Fin k) :
    Equiv.swap i.castSucc j.castSucc z.castSucc = (Equiv.swap i j z).castSucc := by sorry

theorem swap_last (i j : Fin k) :
    Equiv.swap i.castSucc j.castSucc (Fin.last k) = Fin.last k := by sorry

theorem lift_swap (i j : Fin k) :
    lift (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by sorry

theorem insert_eq (i : Fin (k+1)) (g : Perm k) :
    Errors.insertDigit (i,g) = cycle i * lift g := by sorry

theorem sum_digits {A : Type} [AddCommMonoid A] (f : Perm (k+1) → A) :
    ∑ z, f z = ∑ i : Fin (k+1), ∑ g : Perm k, f (cycle i * lift g) := by sorry

end FourierSchur.SmallFourier

end
end
