import Reference.Encodings.RectCorner
import Reference.SchurTransform.LabelConversion
import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.CircuitPrimitives.WidthSubset
import Reference.CircuitPrimitives.CapacityInput
import Reference.Synthesis.EffectiveLibrary
import Reference.RepresentationTheory.YoungClassification
import Reference.Fourier.RestrictedTransform
import Reference.Arithmetic.FisherSampling
import Reference.CircuitPrimitives.CountPhase
import Reference.Uniformity.LetterEncoding
import Reference.SchurTransform.TrimmingCost
import Reference.Interactions.PhaseLogarithm
import Reference.Hecke.InitialState
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Uniformity.ReversibleEvaluation
import Reference.Hecke.SuccessiveMeasurements
import Reference.Interactions.ApproximateDesigns
import Reference.Arithmetic.ConditionalProbabilities
import Reference.Arithmetic.ModularOperations
import Reference.ExteriorPowers.MomentEstimates
import Reference.Fourier.BinaryTransform
import Reference.CircuitPrimitives.SmallAmplify
import Reference.SchurTransform.TrimmingCircuit

-- Last Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Last-row deletion on the normalized paired-word isometry

The map from shortened words to original words is an explicit insertion
at the prescribed bottom-row times. Its range is exactly the projected
support. The shortened tableau uses the same cells in their original order.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.LastRow
open Tableaux BottomRoute BottomSort
open AlphabetRestriction (lengths column column_apply)
open HeckeEncoding (principal)
open BottomPrefix (Matches)
open BottomFactors (product)
open HeckeInitial (J)
open HeckeInitialTrace (gamma)
open HeckeUniform (Starts)

variable {k n d : ℕ} {t : ℝ} {s : Shape (k+n)} {r : Shape k}

/-- The shortened tableau contains the original upper cells in the same
order, skipping precisely the bottom steps. -/
structure Deletes (d : ℕ) (P : SYT s) (T : SYT r) (σ : BottomRoute.Perm (k+n)) : Prop where
  mono : StrictMono (slots k n σ)
  steps : ∀ a : Fin (k+n), rowAt P (σ a) = d ↔ k ≤ a.val
  cells : ∀ i : Fin k,
    YoungPrefix.liftPos (Nat.le_add_right k n) (T.val.symm i).val =
      (P.val.symm (slots k n σ i)).val

theorem deletes_of_sorted {P R : SYT s} {T : SYT r} {σ : BottomRoute.Perm (k+n)}
    (hn : lengths s d = n) (h : Sorts d P R σ) (hp : Starts R T) :
    Deletes d P T σ := by sorry

theorem word_slot (n : ℕ) (σ : BottomRoute.Perm (k+n)) (x : Word k d) (i : Fin k) :
    word n σ x (slots k n σ i) = (x i).castSucc := by sorry

theorem word_last (n : ℕ) (σ : BottomRoute.Perm (k+n)) (x : Word k d) (j : Fin n) :
    word n σ x (σ (Fin.natAdd k j)) = Fin.last d := by sorry

theorem word_injective (d k n : ℕ) (σ : BottomRoute.Perm (k+n)) :
    Function.Injective (word (k:=k) (d:=d) n σ) := by sorry

theorem Deletes.word_iff {P : SYT s} {T : SYT r} {σ : BottomRoute.Perm (k+n)}
    (h : Deletes d P T σ) (x : Word (k+n) (d+1)) :
    x ∈ Set.range (word (k:=k) (d:=d) n σ) ↔ Matches d P x := by sorry

theorem sort_pair (ht : 1 < t) (hs : height s ≤ d+1) (hn : lengths s d = n)
    (P Q : SYT s) :
    ∃ (R S : SYT s) (σ τ : BottomRoute.Perm (k+n)), Sorts d P R σ ∧ Sorts d Q S τ ∧
      ∀ x y : Word k d,
      column t (principal t (d+1)) hs P Q (word n σ x) (word n τ y) =
        (product t d P : ℂ) * (product t d Q : ℂ) *
          column t (principal t (d+1)) hs R S (J n x) (J n y) := by sorry

def Factors (q : ℝ) (d : ℕ) (P Q : SYT s) : Prop :=
  ∀ i < d, 0 < BottomProducts.pair q d i P Q ∧
    BottomProducts.pair q d i P Q = RowCut.pairWeight q (d-i) (lengths s i) (lengths s d)
      (BottomRestriction.compact P i d i) (BottomRestriction.compact P i d d)
      (BottomRestriction.compact Q i d i) (BottomRestriction.compact Q i d d) ∧
    ∃ m ≤ 2 + 4 * lengths s i * lengths s d,
      RowCut.Ratio q (d-i) m (BottomProducts.pair q d i P Q)

theorem factors (ht : 1 < t) (d : ℕ) (P Q : SYT s) : Factors (t⁻¹^2) d P Q := by sorry

/-- Lemma D.5. The original size is k+n and the removed row contains n
cells. The permutations encode the entry positions before deletion.
The squared coefficient is the product of positive two-row functions. -/
theorem lemma_D_5 (ht : 1 < t) (hs : height s ≤ d+1) (hn : lengths s d = n)
    (P Q : SYT s) :
    ∃ (r : Shape k) (hr : height r ≤ d) (T V : SYT r) (σ τ : BottomRoute.Perm (k+n)) (g : ℝ),
      Deletes d P T σ ∧ Deletes d Q V τ ∧
      (∀ w, w ∈ Set.range (word (k:=k) (d:=d) n σ) ↔ Matches d P w) ∧
      (∀ w, w ∈ Set.range (word (k:=k) (d:=d) n τ) ↔ Matches d Q w) ∧
      0 < g ∧
      g ^ 2 = (∏ i ∈ Finset.range d, BottomProducts.pair (t⁻¹^2) d i P Q) ∧
      Factors (t⁻¹^2) d P Q ∧
      ∀ x y : Word k d,
        column t (principal t (d+1)) hs P Q (word n σ x) (word n τ y) =
          (g : ℂ) * column t (principal t d) hr T V x y := by sorry

end FourierSchur.LastRow

end
end

-- Pulse Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Stable group compaction and its inverse
The mask records precisely the positions belonging to the group. Residual
letters on its complement, and only those letters, are retained as spectators.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.PulseCompact
open Tableaux Collective WordCasimir SiteWidth SiteRestriction Finset
open scoped Classical
variable {k d u : ℕ}

def mask (e : Fin u ↪ Fin d) (v : Word k d) : Finset (Fin k) :=
  univ.filter (fun i => v i ∈ Set.range e)

def OutsideOnly (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d) :=
  ∀ a, x a ∉ Set.range e

abbrev Packed (k : ℕ) (e : Fin u ↪ Fin d) :=
  Σ s : Finset (Fin k), {x : Outside s d // OutsideOnly e s x} × Word s.card u

def insert (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (z : Word s.card u) : Word k d := (wordEquiv s).symm (x,e ∘ z)

theorem outside (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (z : Word s.card u) (i : Fin k) (hi : i ∉ s) :
    insert e s x z i = x ⟨i,mem_compl.mpr hi⟩ := by sorry

theorem inside (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (z : Word s.card u) (i : Fin s.card) :
    insert e s x z (s.orderIsoOfFin rfl i).val = e (z i) := by sorry

theorem ins_update (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (z : Word s.card u) (a : Fin s.card) (j : Fin u) :
    Function.update (insert e s x z) (s.orderIsoOfFin rfl a).val (e j) =
      insert e s x (Function.update z a j) := by sorry

theorem mask_insert (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (hx : OutsideOnly e s x) (z : Word s.card u) : mask e (insert e s x z) = s := by sorry

def unpack (e : Fin u ↪ Fin d) (x : Packed k e) : Word k d := insert e x.1 x.2.1.val x.2.2

theorem unpack_injective (e : Fin u ↪ Fin d) : Function.Injective (unpack (k:=k) e) := by sorry

theorem unpack_surjective (e : Fin u ↪ Fin d) : Function.Surjective (unpack (k:=k) e) := by sorry

def order (k : ℕ) (e : Fin u ↪ Fin d) : Packed k e ≃ Word k d :=
  Equiv.ofBijective (unpack e) ⟨unpack_injective e,unpack_surjective e⟩

end FourierSchur.PulseCompact

end
end

-- Query Physical Slot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The single-slot promise used in Lemma 6.1
Both masks, the sign and the fixed-point time are quantum controls.  The
width restrictions apply separately to the two active subwords in each
branch.  Neither the specification nor the precision analysis tests width.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPhysical
open Model
open NandCompiler (ket)
open QueryPrecision Tableaux ElementaryFixed
open scoped Classical
variable {p K j D k : ℕ}

local instance finiteBits (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

abbrev Controls (p K : ℕ) := W p × Bool × Bits K × Bits K
abbrev Words (K j : ℕ) := EuclideanSpace ℂ (Word (K+K) j)
abbrev Sections (p K j : ℕ) := Controls p K → Words K j
abbrev wiresCount (p K j : ℕ) := BitCircuit.width (Controls p K × Word (K+K) j)

def left (c : Controls p K) : Finset (Fin (K+K)) :=
  (Finset.univ.filter fun i => c.2.2.1 i).image (Fin.castAdd K)

def right (c : Controls p K) : Finset (Fin (K+K)) :=
  (Finset.univ.filter fun i => c.2.2.2 i).image (Fin.natAdd K)

theorem masks (c : Controls p K) :
    Disjoint (left c) (right c) ∧ (left c).card ≤ K ∧ (right c).card ≤ K := by sorry

def fits (D : ℕ) (s : Finset (Fin k)) (v : EuclideanSpace ℂ (Word k j)) : Prop :=
  ∀ z : SiteWidth.Outside s j, SiteWidth.Width D
    (SiteWidth.subword s ((WordCasimir.vec k j).symm (fun w => v w)) z)

def Supported (D : ℕ) (v : Sections p K j) : Prop :=
  ∀ c, v c ≠ 0 → |val c.1| ≤ 1 ∧ fits D (left c) (v c) ∧ fits D (right c) (v c)

def pulse (D : ℕ) (t : Controls p K → ℝ) (v : Sections p K j) : Sections p K j :=
  fun c => evolution (interaction j (left c) (right c) c.2.1) D (t c) (v c)

def state (v : Sections p K j) : Space (wiresCount p K j) :=
  ∑ z : Controls p K × Word (K+K) j, v z.1 z.2 • ket (BitCircuit.code z)

theorem state_norm (v : Sections p K j) : ‖state v‖^2 = ∑ c, ‖v c‖^2 := by sorry

theorem state_sub (v w : Sections p K j) : state v - state w = state (v-w) := by sorry

theorem state_pulse (D : ℕ) (t : Controls p K → ℝ) (v : Sections p K j) :
    ‖state (pulse D t v)‖ = ‖state v‖ := by sorry

def digital (c : Controls p K) := val c.1

def roundoff (p K j D : ℕ) : ℝ := ((2:ℝ)^p)⁻¹ * ((j:ℝ)*K)^2 / D

theorem rounding (hD : 0 < D) (t : Controls p K → ℝ) (v : Sections p K j)
    (ht : ∀ c, v c ≠ 0 → |t c| ≤ 1 ∧ quant p (t c) = c.1) :
    ‖state (pulse D digital v) - state (pulse D t v)‖ ≤ roundoff p K j D * ‖state v‖ := by sorry

def digitalStep (p K j D : ℕ) (x y : Space (wiresCount p K j)) : Prop :=
  ∃ v : Sections p K j, Supported D v ∧ x = state v ∧ y = state (pulse D digital v)

def idealStep (p K j D : ℕ) (x y : Space (wiresCount p K j)) : Prop :=
  ∃ (v : Sections p K j) (t : Controls p K → ℝ), Supported D v ∧
    (∀ c, v c ≠ 0 → |t c| ≤ 1 ∧ quant p (t c) = c.1) ∧
    x = state v ∧ y = state (pulse D t v)

theorem real_times {lib : Library} {B : ℕ} {H δ : ℝ} (hD : 0 < D)
    (hc : Compiles lib (digitalStep p K j D) B H δ) :
    Compiles lib (idealStep p K j D) B H (δ + roundoff p K j D) := by sorry

end FourierSchur.QueryPhysical

/-! # Compiling a list of simultaneous interaction requests
The ideal schedule is a statement about the split amplitudes in the
specified registers, including the promise at each slot.  Only digital
single-slot queries are requested from the supplied physical library. -/
set_option autoImplicit false
namespace FourierSchur.QueryPhysical
open Model QueryCapacity

variable {p M K j r D G R n : ℕ} {lib : Library} {δ : ℝ} {X : Type}

def Proposition71 (lib : Library) (p M r D G : ℕ) (δ : ℝ) : Prop :=
  ∀ K j : ℕ, 0 < K → K ≤ M → 0 < j → j ≤ r →
    Compiles lib (digitalStep p K j D) (K*G) (max 1 ((K:ℝ)/D)*G) δ

def Step (p K j D : ℕ) (x y : X → Space n) : Prop :=
  ∃ t, ∃ e : Layout n (wiresCount p K j) t, ∀ i z,
    idealStep p K j D (split e (x i) z) (split e (y i) z)

def Schedule (p D : ℕ) : List (ℕ × ℕ) → (X → Space n) → (X → Space n) → Prop
  | [], x, y => x = y
  | (K,j)::l, x, y => ∃ z, Step p K j D x z ∧ Schedule p D l z y

theorem Step.norm {x y : X → Space n} (h : Step p K j D x y) (i : X) :
    ‖y i‖ = ‖x i‖ := by sorry

theorem roundoff_mono (p D : ℕ) (hK : K ≤ M) (hj : j ≤ r) :
    roundoff p K j D ≤ roundoff p M r D := by sorry

def work (q : List (ℕ × ℕ)) := (q.map Prod.fst).sum

def Suitable (M r : ℕ) (q : List (ℕ × ℕ)) : Prop :=
  ∀ K j, (K,j) ∈ q → 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ r

theorem assemble (h71 : Proposition71 lib p M r D G δ) (hp : Priced lib R)
    (hδ : 0 ≤ δ) (hr : 0 < r) (hrD : r ≤ D) {q : List (ℕ × ℕ)}
    (hq : Suitable M r q) {x y : X → Space n} (hs : Schedule p D q x y)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ l : List ℕ, squares l ≤ work q * G ∧ (∀ b ∈ l, (b:ℝ) ≤ max 1 ((M:ℝ)/r)*G) ∧
      Close x y (work q*G + squares l*R) (q.length * (δ + roundoff p M r D)) := by sorry

def capBill (M : ℕ) := 2*((Nat.clog 2 M+1)*(4*M))

theorem count_le (q : List (ℕ × ℕ)) (h : Suitable M r q) : q.length ≤ work q := by sorry

theorem schedule (h71 : Proposition71 lib p M r D G δ) (hp : Priced lib R)
    (hδ : 0 ≤ δ) (hM : 0 < M) (hr : 0 < r) (hrD : r ≤ D)
    {sizes : Finset ℕ} (hsz : sizes.card ≤ 2) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r)
    {x y : X → Space n} (hs : Schedule p D (requests M sizes) x y)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ l : List ℕ, squares l ≤ work (requests M sizes) * G ∧
      (∀ b ∈ l, (b:ℝ) ≤ max 1 ((M:ℝ)/r)*G) ∧
      Close x y (work (requests M sizes)*G + squares l*R)
        ((requests M sizes).length * (δ + roundoff p M r D)) ∧
      (requests M sizes).length ≤ work (requests M sizes) ∧
      work (requests M sizes) ≤ capBill M := by sorry

end FourierSchur.QueryPhysical

end
end

-- Query Segments Parents
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Distinct child blocks and supports for a layer of alphabet bisections -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegmentsParents
open Finset TransportBlocks TransportRectangles

variable {S ι : Type} [DecidableEq S] [Fintype ι] {k d : ℕ}

def labels (A B : ι → Finset S) := univ.image A ∪ univ.image B

abbrev Parent (A B : ι → Finset S) := ↥(labels A B)

variable (A B : ι → Finset S)

def left (i : ι) : Parent A B := ⟨A i,mem_union_left _ (mem_image_of_mem A (mem_univ i))⟩
def right (i : ι) : Parent A B := ⟨B i,mem_union_right _ (mem_image_of_mem B (mem_univ i))⟩
def pair (i : ι) := ({left A B i,right A B i} : Finset (Parent A B))
def blocks (e : Fin k ≃ S) (a : Parent A B) := a.val.map e.symm.toEmbedding

def tone (o : S → Bool) (a : Parent A B) := by classical exact decide (∃ x ∈ a.val, o x = true)

theorem member (a : Parent A B) : ∃ i, a.val = A i ∨ a.val = B i := by sorry

theorem tone_eq (o : S → Bool) (ha : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, o x = o y)
    (hb : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, o x = o y) (a : Parent A B)
    (x : S) (hx : x ∈ a.val) : o x = tone A B o a := by sorry

theorem different (hd : ∀ i, Disjoint (A i) (B i)) (ha : ∀ i, (A i).Nonempty)
    (i : ι) : left A B i ≠ right A B i := by sorry

theorem unique (e : Fin k ≃ S) (hd : ∀ i, Disjoint (A i) (B i))
    (hs : ∀ i j, Disjoint (A i ∪ B i) (A j ∪ B j) ∨ A i = A j ∧ B i = B j) :
    Separate (blocks A B e) := by sorry

theorem small (i : ι) : (pair A B i).card ≤ 4 := by sorry

theorem cover (i : ι) (a : Parent A B) (ha : a ∈ pair A B i) :
    a.val ⊆ A i ∪ B i := by sorry

theorem partition (I : ι → Finset (Fin d)) (ha : ∀ i, (A i).Nonempty)
    (hb : ∀ i, (B i).Nonempty) (hc : Pairwise fun i j =>
      Disjoint (A i ∪ B i) (A j ∪ B j) ∨ Disjoint (I i) (I j)) :
    partitioned (pair A B) (fun i => (I i : Set (Fin d))) := by sorry

theorem live (e : Fin k ≃ S) (I : ι → Finset (Fin d)) (ha : ∀ i, (A i).Nonempty)
    (hi : ∀ i, (I i).Nonempty) (i : ι) :
    ∃ a ∈ pair A B i, (blocks A B e a).Nonempty ∧ (I i : Set (Fin d)).Nonempty := by sorry

end FourierSchur.QuerySegmentsParents

end
end

-- Count Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Precision schedule for scalar shear readout and retained
occupation preparation. The number of count labels is r = 2^b. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CountBudget
open OccupationPreparation GridGaussian Real
open scoped Real

variable {κ b m : ℕ} {r : ℝ}

def budget (κ : ℕ) (r : ℝ) := 1000000*((κ:ℝ)+1)*r^6*tolerance κ

theorem step_le (κ : ℕ) : step κ ≤ 3 * tolerance κ := by sorry

theorem small (hκ : 2 ≤ κ) (hr : 1 ≤ r) (h : budget κ r ≤ 1) :
    Fits κ ⌊r⌋₊ ∧ 40*step κ^2*r ≤ 1/2 := by sorry

theorem small_binary (hκ : 2 ≤ κ) (h : budget κ (2^b) ≤ 1) :
    Fits κ (2^b) ∧ 40*step κ^2*(2:ℝ)^b ≤ 1/2 := by sorry

theorem preparation (κ b : ℕ) :
    LinearOccupationOracle.accuracy κ b ≤
      20000*((κ:ℝ)+1)*((2:ℝ)^b)^2*tolerance κ := by sorry

theorem linear_power (κ : ℕ) :
    ((κ:ℝ)+1) * tolerance κ ≤ 2 * ((4:ℝ)/3)⁻¹ ^ κ := by sorry

def slope (A c : ℝ) := (A + 12*c + log (2000000*4^6)) / log (4/3)

theorem exponential {A c L : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r)
    (h : r ≤ 4 * Real.exp (2*c*L)) (hk : slope A c * L ≤ (κ:ℝ)) :
    budget κ r ≤ exp (-A*L) := by sorry

end FourierSchur.CountBudget

end
end

-- Linear Occupation Array
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.2. One circuit prepares every target in a sorted array -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.LinearOccupationParallel
open Model Control BitCircuit GridFlagAux
open ExactThree (ket zeroBits)
open LinearOccupationSort
open OccupationPreparation OccupationSigned
open LinearOccupationRetained LinearOccupationOracle
variable {κ m b q r n : ℕ}

theorem branch_split (e : Layout q b r) (i : Bits b) (y z : Bits r) (v : Space n) :
    split (promote (flat n q) e) (branch (pack e y i) v) z =
      if z = y then branch i v else 0 := by sorry

theorem branch_error (e : Layout q b r) (i : Bits b) (y : Bits r) (c : Circuit (n+b))
    (v w : Space n) :
    ‖run (place (promote (flat n q) e) c) (branch (pack e y i) v) -
       branch (pack e y i) w‖ = ‖run c (branch i v) - branch i w‖ := by sorry

def low (hb : b ≤ q) : Fin b ↪ Fin q :=
  ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val q) h)⟩

theorem cut (hb : b ≤ q) (x : BitVec q) :
    (splitBits (BinaryQFT.localLayout (low hb)) (code x)).2 = code (x.setWidth b) := by sorry

theorem gate (hκ : 2 ≤ κ) (hb : b ≤ q) (fit : Fits κ (2^q)) :
    ∃ t, t ≤ workspace κ+tableBits κ ∧ ∃ c : Circuit (2*κ+2*κ+t+q),
      c.length ≤ 2^b*perLabel κ ∧ ∀ u : BitVec q, u.toNat < 2^b →
      ‖run c (branch (code u) (ket (zeroBits (2*κ+2*κ+t)))) -
        branch (code u) (clean (2*κ+2*κ) t (signedFamily κ q (code u)))‖ ≤ accuracy κ b := by sorry

abbrev Labels (m : ℕ) := Fin m → BitVec (bits m)
abbrev States (m κ : ℕ) := Fin m → BitVec (2*κ+2*κ)
def valid (x : Labels m) : Prop := (∑ i, (x i).toNat) ≤ m
def sorted (x : Labels m) : Labels m := x ∘ Tuple.sort x
def target (κ : ℕ) (x : Labels m) (i : Fin m) := signedFamily κ (bits m) (code (x i))
def cost (m κ : ℕ) := (bits m+1)*(8*m)*perLabel κ
def scratch (m κ : ℕ) := m * (workspace κ+tableBits κ)
def error (m κ : ℕ) := ∑ i : Fin m, accuracy κ (localBits i)

theorem sorted_bound (x : Labels m) (hx : valid x) (i : Fin m) :
    (sorted x i).toNat < 2^localBits i := by sorry

theorem prepare (hm : 0 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    ∃ T, T ≤ scratch m κ ∧
      ∃ D : Circuit (width (States m κ)+T+width (Labels m)),
        D.length ≤ cost m κ ∧ ∀ x : Labels m, valid x →
        ‖run D (branch (code (sorted x)) (ket (zeroBits (width (States m κ)+T)))) -
          branch (code (sorted x))
            (clean (width (States m κ)) T (GridTensor.tensor (target κ (sorted x))))‖ ≤
          error m κ := by sorry

end FourierSchur.LinearOccupationParallel

end
/-! # E.2. Reversible transports, orthogonal reference sectors and scratch wires -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.LinearOccupationTransport
open Model Control NandCompiler GridFlagAux
open LinearOccupationRetained (clean_at clean_zero)
variable {n t u b d k N : ℕ} {X : Type}

def sector (L : Layout N d k) (r : Bits k) : Space d →ₗ[ℂ] Space N where
  toFun v := (split L).symm (PiLp.single 2 r v)
  map_add' x y := by rw [PiLp.single_add,map_add]
  map_smul' c x := by
    rw [RingHom.id_apply,← map_smul]
    apply congrArg
    apply PiLp.ext
    intro j
    by_cases h : j = r <;> simp [h]

theorem sector_at (L : Layout N d k) (r j : Bits k) (v : Space d) :
    split L (sector L r v) j = if j = r then v else 0 := by sorry

theorem sector_ket (L : Layout N d k) (r : Bits k) (x : Bits d) :
    sector L r (ket x) = ket (pack L r x) := by sorry

theorem sector_run (L : Layout N d k) (r : Bits k) (c : Circuit d) (v : Space d) :
    run (place L c) (sector L r v) = sector L r (run c v) := by sorry

theorem sector_norm (L : Layout N d k) (s : X → Bits k) (hs : Function.Injective s)
    (S : Finset X) (w : X → Space d) :
    ‖∑ i ∈ S, sector L (s i) (w i)‖^2 = ∑ i ∈ S, ‖w i‖^2 := by sorry

theorem sector_bound (L : Layout N d k) (s : X → Bits k) (hs : Function.Injective s)
    (S : Finset X) (w : X → Space d) (α : X → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ S, ‖w i‖ ≤ δ) :
    ‖∑ i ∈ S, sector L (s i) (α i • w i)‖ ≤ δ * Real.sqrt (∑ i ∈ S, ‖α i‖^2) := by sorry

def layout (n b t u : ℕ) : Layout (n+(t+u)+b) (n+b+t+u) 0 :=
  promote (promote
    (promote (nest (flat (n+(t+u)) b) (flat n (t+u))) (turn (flat (t+u) b))) (flat t u))
    (Equiv.sumEmpty _ _)

theorem pack_layout (r : Bits 0) (x : Bits n) (i : Bits b) (z : Bits t) (w : Bits u) :
    pack (layout n b t u) r (pack (flat (n+b+t) u) w
      (pack (flat (n+b) t) z (pack (flat n b) i x))) =
      pack (flat (n+(t+u)) b) i (pack (flat n (t+u)) (pack (flat t u) w z) x) := by sorry

theorem branch_pack (i j : Bits b) (v : Space n) (x : Bits n) :
    branch i v (pack (flat n b) j x) = if j = i then v x else 0 := by sorry

def src (t u : ℕ) (i : Bits b) (v : Space n) : Space (n+b+t+u) :=
  clean (n+b+t) u (clean (n+b) t (branch i v))

theorem source_split (r : Bits 0) (i : Bits b) (v : Space n) :
    split (layout n b t u) (branch i (clean n (t+u) v)) r = src t u i v := by sorry

theorem conjugate (L : Layout (n+b+t+u) d k) (s : X → Bits k) (hs : Function.Injective s)
    (S : Finset X) (i : X → Bits b) (v : X → Space n) (α : X → ℂ)
    (C : Circuit (n+b+t+u)) (D : Circuit d) (a z : X → Space d)
    (hc : ∀ x, run C (src t u (i x) (ket (zeros n))) = sector L (s x) (a x))
    (hv : ∀ x, run C (src t u (i x) (v x)) = sector L (s x) (z x))
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ x ∈ S, ‖run D (a x)-z x‖ ≤ δ) :
    ‖run (C ++ place L D ++ dagger C) (∑ x ∈ S, α x • src t u (i x) (ket (zeros n))) -
      ∑ x ∈ S, α x • src t u (i x) (v x)‖ ≤ δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

theorem transfer (c : Circuit (n+b+t+u)) (S : Finset X) (i : X → Bits b) (v : X → Space n)
    (α : X → ℂ) {δ : ℝ}
    (h : ‖run c (∑ x ∈ S, α x • src t u (i x) (ket (zeros n))) -
      ∑ x ∈ S, α x • src t u (i x) (v x)‖ ≤ δ) :
    ‖run (place (layout n b t u) c)
      (∑ x ∈ S, α x • branch (i x) (ket (zeros (n+(t+u))))) -
      ∑ x ∈ S, α x • branch (i x) (clean n (t+u) (v x))‖ ≤ δ := by sorry

end FourierSchur.LinearOccupationTransport

end
/-! # E.2. Routing and coherent parallel synthesis on an arbitrary finite support -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace FourierSchur.LinearOccupationArray
open Model Control BitCircuit NandCompiler
open GridFlagAux (branch branch_ket pack_eq pack_turn turn code_pack bitvec bitvec_code code_bitvec)
open LinearOccupationSort LinearOccupationParallel LinearOccupationTransport
open OccupationPreparation
variable {m κ u n b t r : ℕ}

abbrev planeBits (κ : ℕ) := 2*κ+2*κ
abbrev N (m κ : ℕ) := width (States m κ)
abbrev B (m : ℕ) := width (Labels m)
abbrev P (m κ : ℕ) := N m κ+B m
abbrev A (m κ t : ℕ) := N m κ+t+B m
abbrev R (m : ℕ) := width (Labels m × (Fin m → Fin (m+1)))
abbrev T (m κ t : ℕ) := A m κ t+R m
abbrev K (m κ t u : ℕ) := P m κ+T m κ t+u

def wires (m κ t u : ℕ) : Layout (K m κ t u) (A m κ t) (R m+P m κ+u) :=
  nest (flat (P m κ+T m κ t) u)
    (nest (turn (flat (P m κ) (T m κ t))) (flat (A m κ t) (R m)))

def metadata (x : Labels m) := (x,fun i => (Tuple.sort x i).castSucc)

def key (κ u : ℕ) (x : Labels m) : Bits (R m+P m κ+u) :=
  pack (flat (R m+P m κ) u) (zeros u)
    (pack (flat (R m) (P m κ)) (zeros (P m κ)) (code (metadata x)))

theorem key_injective (κ u : ℕ) : Function.Injective (key (m:=m) κ u) := by sorry

theorem code_zero (t : ℕ) : code (0 : BitVec t) = zeros t := by sorry

theorem basis_after (x : Labels m) (y : States m κ) :
    sector (wires m κ t u) (key κ u x)
      (branch (code (LinearOccupationParallel.sorted x))
        (clean (N m κ) t (ket (code (y ∘ Tuple.sort x))))) =
      PhysicalRouting.after (code (sortedData t (y,x))) (P m κ) u := by sorry

def payload (m κ : ℕ) : States m κ ≃ Bits (N m κ) where
  toFun := code
  invFun w i := bitvec _ (GridTensorCore.read (GridTensor.array (Fin m) (planeBits κ)) w i)
  left_inv y := by
    funext i
    dsimp only
    rw [GridTensor.read_code,bitvec_code]
  right_inv w := by
    apply (GridTensorCore.read (GridTensor.array (Fin m) (planeBits κ))).injective
    rw [GridTensor.read_code]
    funext i
    rw [code_bitvec]

local instance finiteWord (q : ℕ) : Fintype (BitVec q) :=
  Fintype.ofEquiv (Bits q) (bitvec q)

theorem expansion (v : Space (N m κ)) (σ : Equiv.Perm (States m κ)) :
    v = ∑ y : States m κ, v (code (σ y)) • ket (code (σ y)) := by sorry

def reindex (x : Labels m) (κ : ℕ) : Equiv.Perm (States m κ) :=
  Equiv.arrowCongr (Tuple.sort x).symm (Equiv.refl _)

theorem probability (x : Labels m) (y : States m κ) :
    GridTensor.tensor (target κ (LinearOccupationParallel.sorted x)) (code (reindex x κ y)) =
    GridTensor.tensor (target κ x) (code y) := by sorry

def blank (m κ : ℕ) : States m κ := fun _ => 0

theorem empty (m κ : ℕ) : code (blank m κ) = zeros (N m κ) := by sorry

def Action (C : Circuit (K m κ t u)) : Prop :=
  ∀ x : Labels m, ∀ y : States m κ,
    run C (src (T m κ t) u (code x) (ket (code y))) =
      sector (wires m κ t u) (key κ u x)
        (branch (code (LinearOccupationParallel.sorted x))
          (clean (N m κ) t (ket (code (reindex x κ y)))))

def sortCost (m κ t : ℕ) := LinearOccupationSort.cost m (bits m) (planeBits κ) t

theorem compile (hm : 0 < m) (κ t : ℕ) :
    ∃ u, u ≤ sortCost m κ t ∧ ∃ C : Circuit (K m κ t u),
      C.length ≤ sortCost m κ t ∧ Action C := by sorry

variable {C : Circuit (K m κ t u)}

theorem start (h : Action C) (x : Labels m) :
    run C (src (T m κ t) u (code x) (ket (zeros (N m κ)))) =
      sector (wires m κ t u) (key κ u x)
        (branch (code (LinearOccupationParallel.sorted x)) (ket (zeros (N m κ+t)))) := by sorry

theorem finish (h : Action C) (x : Labels m) :
    run C (src (T m κ t) u (code x) (GridTensor.tensor (target κ x))) =
      sector (wires m κ t u) (key κ u x)
        (branch (code (LinearOccupationParallel.sorted x))
          (clean (N m κ) t (GridTensor.tensor (target κ (LinearOccupationParallel.sorted x))))) := by sorry

def cost (m κ : ℕ) :=
  T m κ (scratch m κ) + 2*sortCost m κ (scratch m κ)+LinearOccupationParallel.cost m κ

theorem sort_mono (m κ : ℕ) {t v : ℕ} (h : t ≤ v) : sortCost m κ t ≤ sortCost m κ v := by sorry

theorem scratch_mono (m κ : ℕ) {t v : ℕ} (h : t ≤ v) : T m κ t ≤ T m κ v := by sorry

theorem prepare_pos (hm : 0 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ cost m κ ∧ ∃ G : Circuit (N m κ+t+B m), G.length ≤ cost m κ ∧
      ∀ α : Labels m → ℂ, ‖run G
        (∑ x ∈ S, α x • branch (code x) (ket (zeros (N m κ+t)))) -
        ∑ x ∈ S, α x • branch (code x) (clean (N m κ) t (GridTensor.tensor (target κ x)))‖ ≤
          error m κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

theorem prepare (hm : 1 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ cost m κ ∧ ∃ G : Circuit (N m κ+t+B m), G.length ≤ cost m κ ∧
      ∀ α : Labels m → ℂ, ‖run G
        (∑ x ∈ S, α x • branch (code x) (ket (zeros (N m κ+t)))) -
        ∑ x ∈ S, α x • branch (code x) (clean (N m κ) t (GridTensor.tensor (target κ x)))‖ ≤
          error m κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

theorem prepare_zero (κ : ℕ) (S : Finset (Labels 0)) :
    ∃ G : Circuit (N 0 κ+0+B 0), G.length = 0 ∧ ∀ α : Labels 0 → ℂ,
      run G (∑ x ∈ S, α x • branch (code x) (ket (zeros (N 0 κ+0)))) =
        ∑ x ∈ S, α x • branch (code x) (clean (N 0 κ) 0 (GridTensor.tensor (target κ x))) := by sorry

theorem reference {X : Type} {N n a : ℕ} (S : Finset X)
    (f g : (X → ℂ) → Space n) (c : Circuit n) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ α, ‖run c (f α)-g α‖ ≤ δ * Real.sqrt (∑ i ∈ S, ‖α i‖^2))
    (e : Layout N n a) (A : Bits a → X → ℂ) :
    ‖run (place e c) ((split e).symm (WithLp.toLp 2 (fun j => f (A j)))) -
      (split e).symm (WithLp.toLp 2 (fun j => g (A j)))‖ ≤
      δ * Real.sqrt (∑ j, ∑ i ∈ S, ‖A j i‖^2) := by sorry

theorem reverse {n : ℕ} (c : Circuit n) (f g : Space n) :
    ‖run (dagger c) g - f‖ = ‖run c f - g‖ := by sorry

end FourierSchur.LinearOccupationArray

/-! The full routing budget is linear in the array size with an explicit
polynomial coefficient in the grid precision. -/
namespace FourierSchur.LinearOccupationArray
open LinearOccupationSort LinearOccupationParallel OccupationPreparation BitCircuit
open LinearOccupationRetained (workspace tableBits perLabel)

def comparisons (b n : ℕ) :=
  8 + 2*b^2 * (5*((2*1+(2*(4*b+5)+(2*(4*b+5)+(4*n+5)+2)+2)+2)
    +(1+(b+(b+n)))*3))

theorem cmp_le {m b q : ℕ} (hm : 0 < m) (hb : bits m ≤ b)
    (hq : q ≤ b) (n : ℕ) :
    sortBill m (4*q+5) (4*n+5) q n ≤ m*comparisons b n := by sorry

def fee (κ : ℕ) :=
  let n := planeBits κ
  let b := κ + 1
  let z := n + (workspace κ + tableBits κ) + b + (b + b)
  z + 2*(192*(comparisons b n + 2 + comparisons b n) + (n+b) + z) + (b+1)*8*perLabel κ

theorem cost_le_pos {m κ : ℕ} (hm : 0 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    cost m κ ≤ m * fee κ := by sorry

theorem error_le_pos {m : ℕ} (hm : 0 < m) (κ : ℕ) :
    error m κ ≤ (m:ℝ)*step κ*((4*Real.pi+1)*(160+16*κ*(4*m)*(4*m))+80+16*κ*(4*m)*(4*m)) := by sorry

open LinearOccupationRetained (Growth const_growth var_growth add_growth mul_growth
  pow_growth workspace_growth table_growth cost_growth)

theorem plane_growth : Growth planeBits 1 := by sorry

theorem comparisons_growth :
    Growth (fun κ => comparisons (κ+1) (planeBits κ)) 3 := by sorry

theorem fee_growth : Growth fee 22 := by sorry

theorem gate_bound_pos {m κ : ℕ} (hm : 0 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    cost m κ ≤ m*(fee 1 * (κ+1)^22) := by sorry

theorem cost_le {m κ : ℕ} (hm : 1 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    cost m κ ≤ m * fee κ := by sorry

theorem error_le {m : ℕ} (hm : 1 < m) (κ : ℕ) :
    error m κ ≤ (m:ℝ)*step κ*((4*Real.pi+1)*(160+16*κ*(4*m)*(4*m))+80+16*κ*(4*m)*(4*m)) := by sorry

theorem gate_bound {m κ : ℕ} (hm : 1 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    cost m κ ≤ m*(fee 1 * (κ+1)^22) := by sorry

end FourierSchur.LinearOccupationArray

end
end

-- Init Convert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.3. Switching a live Fourier input to a padded image list

First retain the live length and rewrite inactive records to fixed points.
The fixed-length permutation can then be wired into the padded array.
In reverse the circuit erases all fixed points beyond the live length.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.InitConvert
open Model BitCircuit RoutingCircuit NandCompiler SchurFront InitLayout
open FisherParallel (Raw)
open GateBounds (bits)

variable {X A B : Type} [Encoding A] [Encoding B] {M a b s t : ℕ}

/-- Evaluate the same DAG on bit strings, with its correctness promise restricted
to the original encoded inputs. -/
theorem raw {x : X → A} {y : X → B} (h : From x y s) :
    From (fun i => Raw.mk (code (x i))) (fun i => Raw.mk (code (y i))) s := by sorry

theorem combine {u : X → A} {x : X → Bits a} {y : X → Bits b}
    (h : From u (fun i => Raw.mk (x i)) s) (g : From u (fun i => Raw.mk (y i)) t) :
    From u (fun i => Raw.mk (join (x i) (y i))) (s+t) := by sorry

theorem discard {u : X → A} {x : X → Bits a} {y : X → Bits b}
    (h : From u (fun i => Raw.mk (join (x i) (y i))) s) :
    From u (fun i => Raw.mk (y i)) s := by sorry

def frame (z : Index M) : FrameKey M 1 := ⟨z.1,(fun _ => 0),z.2⟩

def full (z : Index M) := CosetPad.perm (Nat.le_of_lt_succ z.1.isLt) z.2

def src (z : Index M) := Raw.mk ((FourierCode.code M).input z)

def dst (z : Index M) := Raw.mk (code (data z))

theorem length_from (M : ℕ) :
    From (@src M) (fun i => Raw.mk (code i.1)) 0 := by sorry

theorem translate {u : Index M → A} {F G : FrameKey M 1 → GateBounds.Images M}
    (h : From (port F) (port G) (frameCost M))
    (hk : From u (fun i => Raw.mk (code i.1)) 0)
    (hx : From u (fun i => Raw.mk ((FourierCode.code M).input (F (frame i)))) s) :
    From u (fun i => Raw.mk ((FourierCode.code M).input (G (frame i)))) (2+s+frameCost M) := by sorry

theorem forward (M : ℕ) :
    From (@src M) dst (2+0+frameCost M+CosetCode.m M*2) := by sorry

theorem backward (M : ℕ) :
    From (@dst M) src (2+(FourierCode.code M).wires*2+frameCost M) := by sorry

def budget (M : ℕ) := 30000 * M * (Nat.clog 2 (M+1) + 1)

theorem convert (M : ℕ) (hm : 2 ≤ M) :
    Reach (fun z : Index M => ket ((FourierCode.code M).input z))
      (fun z => ket (code (data z))) (budget M) := by sorry

theorem bounded (M : ℕ) (hm : 2 ≤ M) :
    budget M ≤ 100000 * M * (Nat.clog 2 (M+1) + 1)^2 := by sorry

end FourierSchur.InitConvert

end
end

-- Tensor Call Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Expansion of the overwritten tableau into its orthogonal branches -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler Control BitCircuit
open Tableaux (SSYT SYT Word SchurLabel)
open SchurFront (VariableInput variableWord)
open SlotBlocks (S)
open ShuffleLift (slot slot_ket slot_block)
open GridFlagAux (turn pack_turn)
open scoped Classical InnerProductSpace

variable {l a n : ℕ} [NeZero l]

def tag (r : Key l) : Bits (width (Header l)) := code (header r)

theorem tag_injective : Function.Injective (@tag l _) := by sorry

def store (r : Key l) : Space n →ₗᵢ[ℂ] Space (width (Header l) + n) :=
  slot (turn (flat (width (Header l)) n)) (tag r)

theorem store_ket (r : Key l) (z : Bits n) :
    store r (ket z) = ket (join (code (header r)) z) := by sorry

theorem norm_store (v : Key l → Space n) :
    ‖∑ r, store r (v r)‖^2 = ∑ r, ‖v r‖^2 := by sorry

theorem encoded_sum (ha : 2 ≤ a) (x : VariableInput l a) :
    encoded ha x = ∑ r : Key l, store r (fixedSrc ha r.1 (block x r)) := by sorry

variable [NeZero a]

def staged (x : VariableInput l a) :=
  ∑ r : Key l, store r (fixedDst r.1 (block x r))

def targetKet (x : SchurTrim.Label l a) :=
  ket (join (code (header (key x))) (code (SchurTrim.out (rowLabel x))))

theorem branch (x : VariableInput l a) (r : Key l) :
    store r (fixedDst r.1 (block x r)) = ∑ G : SSYT r.2.1 a,
      S r.1.val a (x.val r.1) ⟨r.2.1,G,r.2.2⟩ •
        targetKet (l:=l) ⟨r.1,r.2.1,G,r.2.2⟩ := by sorry

theorem staged_sum (x : VariableInput l a) :
    staged x = ∑ k : Fin (l+1), ∑ y : SchurLabel k.val a,
      S k.val a (x.val k) y • targetKet (l:=l) ⟨k,y⟩ := by sorry

end FourierSchur.TensorCall

end
end

-- Grid Cutoff Modes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # After Algorithm G.1. Reduction from an arbitrary signed frequency
and data supplied only on the original evolution interval -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.GridCutoff
open GridSymbol Set
variable {ι : Type*} {L : ℕ} {P : ℝ}

theorem reflect_modes (a : ℤ → ℝ → ℂ) (t θ : ℝ) :
    (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m (-θ) * a m t) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a (-m) t := by sorry

theorem normalize_modes (hL : 4 ≤ L) (hP : 0 < P)
    (ν : ℝ) (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc 0 1))
    (hc : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedDerivWithin p (f i m) (Icc 0 1) t‖ ≤ P^(p+1)) :
    ∃ (c' : ι → ℝ → ℝ → ℝ) (f' : ι → ℤ → ℝ → ℂ),
      (∀ i, ∀ t ∈ Icc (0:ℝ) 1, c' i t (|ν| * t) = c i t (ν*t)) ∧
      (∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f' i m)) ∧
      (∀ i t θ, (c' i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f' i m t) ∧
      (∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Icc (-1:ℝ) 1,
        ‖iteratedDeriv p (f' i m) t‖ ≤ (P*(L:ℝ)^8)^(p+1)) := by sorry

end FourierSchur.GridCutoff

/-! # G.1 and G.3. The grid approximation with arbitrary frequency and no
classical coefficient data at negative times -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridCutoff
open GridSymbol Set Pulse
variable {ι : Type} {L p D H : ℕ} {ν P : ℝ}

theorem linear_on_unit_interval (hL : 4 ≤ L) (ν : ℝ)
    (hD : 2*(2*(p+8)+25)+12 ≤ D) (hH : D+5 ≤ H) (hH' : 4*(2*(p+8)+25)+41 ≤ H)
    (l : List ι) (hl : (l.length:ℝ) ≤ (L:ℝ)^p) (hP : 1 ≤ P) (hp : P ≤ (L:ℝ)^p)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiffOn ℝ (4*L:ℕ) (f i m) (Icc 0 1))
    (hc : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ∀ θ, (c i t θ:ℂ) =
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ j ≤ 4*L, ∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedDerivWithin j (f i m) (Icc 0 1) t‖ ≤ P^(j+1)) :
    ∃ c' : ι → ℝ → ℝ → ℝ,
      (∀ i, ∀ t ∈ Icc (0:ℝ) 1, c' i t (|ν| * t) = c i t (ν*t)) ∧
      Result L 1 (2*(p+8)+25) D H |ν| (linearGenerator l c ν) (linearSeed (g L) c' l) := by sorry

end FourierSchur.GridCutoff

end
end
end

-- C Two High
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm C.1 with the finer output grid from line 6 -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
noncomputable section
namespace FourierSchur.CTwoHigh
open CTwoSystem CTwoBase CTwoStability CTwoAccuracy CTwoOutput
open CTwoRound (Kernel)
open CBuildBase (Lane)
open COneFlow BitCircuit RoutingCircuit

def digits (L : ℕ) := 7500*L^2

open ElementarySize CTwoComplexity in
theorem step_polynomial : ElementarySize.IsPolynomial
    (fun L => CTwoFlow.step (CFour.width L) (precision L) (CTwoHigh.digits L)) := by sorry

variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (K : Kernel ι (precision L)) (T : Data m ι (precision L))

theorem rounding (h : Stable (band T) L) (hs : Size m ι L) (p : Fin m → Bool)
    (i : Fin m) (a b : ι) :
    |val (guess K T p (digits L) a b i) - min 1 (max 0 ((center K T p i)⁻¹ a b/2))| ≤
      1/(scale L^2)^6 := by sorry

theorem correct (h : Stable (band T) L) (hs : Size m ι L) (p : Fin m → Bool)
    (i : Fin m) (a b : ι) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ho : |output (band T) p i a b - q| ≤ 1/((2:ℝ)^L)^20) :
    |val (guess K T p (digits L) a b i) - q| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by sorry

end FourierSchur.CTwoHigh

end
end

-- Refine Input Tick
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 4.2. Build the shifted content coordinates in both
directions with signed subtraction carried out modulo the word size. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineInput
open BitCircuit RoutingCircuit RefineCode CBuildBase

variable {n d L : ℕ} {X I A : Type} [Encoding I] [Encoding A]

def tick (n L : ℕ) (x : ℤ) (b : Bool) : Tick L :=
  BitVec.ofNat _ (if b then ((n:ℤ)+x).toNat else ((n:ℤ)-x).toNat)

def oneTick (L : ℕ) :=
  2 + ((L+2)*2) + 8*((L+2)+1)^2 + (L+2)*2 + (2+16*((L+2)+1)^3+8*((L+2)+1)^2)

theorem both {f : X → I} {g : X → Bool → A} {s : ℕ}
    (h : ∀ b, From f (fun x => g x b) s) : From f g (2*s) := by sorry

theorem cast_fin (n w : ℕ) :
    HasCost (fun i : Fin n => BitVec.ofNat w i.val) (w*2) := by sorry

theorem shifted {f : X → I} {i j : X → Fin n}
    (hN : 32*n ≤ 2^L) (hi : From f i 0) (hj : From f j 0) :
    From f (fun x => BitVec.ofNat (L+2) (n+(i x).val-(j x).val)) (oneTick L) := by sorry

theorem site_ticks (hN : 32*n ≤ 2^L) :
    From (fun l : Label n d => data l)
      (fun l i => tick n L ((sites l).pos i)) (n*(2*oneTick L)) := by sorry

theorem consecutive_ticks (n d L : ℕ) :
    From (fun l : Label n d => data l)
      (fun l i => tick n L ((consecutive l).pos i)) 2 := by sorry

theorem sites_key (n d : ℕ) :
    From (fun l : Label n d => data l)
      (fun l => ((sites l).letter,(sites l).col)) 0 := by sorry

theorem sorted_letters (l : Label n d) {h : ℕ} (K : Keys n h) :
    (sites l).letter ∘ order (sites l) K = (consecutive l).letter := by sorry

end FourierSchur.RefineInput

end
end

-- C Build Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Modular sums retain their exact value whenever the final
difference of sums fits, independently of intermediate wraparound. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildSum
open ElementaryFixed (W val val_int)
open CFourKernel CFourNumeric CFourSlots CBuildFixed CBuildBase
open Finset hiding val
variable {m L : ℕ}

theorem code_sum {α : Type} (x : α → ℤ) (S : Finset α) (k : ℕ) :
    BitVec.ofInt k (∑ i ∈ S, x i) = ∑ i ∈ S, BitVec.ofInt k (x i) := by sorry

theorem modular {α : Type} [Fintype α] {k : ℕ} (x y : α → W k)
    (h : |∑ i, (val (x i) - val (y i))| ≤ 4*2^k) :
    val (∑ i, (x i - y i)) = ∑ i, (val (x i) - val (y i)) := by sorry

theorem count (h : 32 ≤ size L) :
    (Fintype.card (Bool × Code L) : ℝ) ≤ size L ^ 2 := by sorry

theorem loss (h : 32 ≤ size L) :
    (Fintype.card (Bool × Code L) : ℝ) * (((2:ℝ)^(2000*L^2))⁻¹ + ((2:ℝ)^(2000*L^2))⁻¹) ≤
      ((2:ℝ)^(1000*L^2))⁻¹ := by sorry

theorem aggregated (A : Sites m L) (i : Fin m) (c : Bool) (x y : Bool × Code L → Word L)
    (hx : ∀ t, |val (x t) - CFourLog.evaluate A i (scale L c) t| ≤ ((2:ℝ)^(2000*L^2))⁻¹)
    (hy : ∀ t, |val (y t) - CFourLog.evaluate A i 0 t| ≤ ((2:ℝ)^(2000*L^2))⁻¹) :
    |val (∑ t, (x t - y t)) - logSum A i (scale L c)| ≤ ((2:ℝ)^(1000*L^2))⁻¹ := by sorry

end FourierSchur.CBuildSum

end
end

-- C Build Values
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Computation of the entries of one site. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildValues
open CFourCoeff (Deg)
open CFourSlots CBuildBase CBuildFixed CBuildPower
open CBuildLists (Context)
open ElementaryFixed (val)

def shifted (L : ℕ) (c : Bool) (t : Bool × Code L) (x : Context L) : Scalar L :=
  evaluate L (evalArgs L c t.1 t.2 (x t.1).1)

def center (L : ℕ) (t : Bool × Code L) (x : Context L) : Scalar L :=
  evaluate L (evalZero L t.1 t.2 (x t.1).1)

def logs (L : ℕ) (c : Bool) (x : Context L) : Scalar L :=
  ∑ t : Bool × Code L, (shifted L c t x - center L t x)

def base (L : ℕ) (c : Bool) (x : Context L) : Scalar L :=
  diagonal L (logs L c x)

def argsRaw (L : ℕ) (c b : Bool) (s : Code L) (x : Context L) : rawInput L :=
  let a := evalArgs L c b s (x b).1
  (base L c x,offset L c b,a.1,a.2.1)

def coeff (L : ℕ) (c b : Bool) (s : Code L) (a : Deg L) (x : Context L) : Scalar L :=
  if s = none then 0 else
    if ((x b).1.2 s).1 then raw L a (argsRaw L c b s x) else 0

def weights {m L : ℕ} (x : Fin m → Context L) : CBuildModel.Weights m L where
  diag i c := val (base L c (x i))
  tap i c b s a := val (coeff L c b s a (x i))

end FourierSchur.CBuildValues

end
end

-- C Build Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Polynomial budget for site powers and evaluation inputs -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildPower

open Polynomial FourierSchur.BitCircuit FourierSchur.CBuildBase FourierSchur.CBuildFixed
open FourierSchur.CFourSlots (Code)

def budget : Polynomial ℕ :=
  let w : Polynomial ℕ := 500*X^2+2
  let r : Polynomial ℕ := 5000*X^2
  let d : Polynomial ℕ := 100*X
  let c := 100000*(r+1)^4
  let b := CBuildCell.budget + c
  let g := ((c+2+c)+b)+c
  let u := c+2+(2*r+4)*3
  (d+1)*(2+d*(w*2+16*(w+1)^3)) + (b+(g+(d+1)*u))

theorem bound (L : ℕ) : siteCost L + argsCost L ≤ budget.eval L := by sorry

theorem site_cost (L : ℕ) : HasCost (site L) (budget.eval L) := by sorry

theorem evalArgs_cost (L : ℕ) (c b : Bool) (s : Code L) :
    HasCost (evalArgs L c b s) (budget.eval L) := by sorry

theorem evalZero_cost (L : ℕ) (b : Bool) (s : Code L) :
    HasCost (evalZero L b s) (budget.eval L) := by sorry

end FourierSchur.CBuildPower

end
end

-- C Build Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Costed local transfer between successive sites -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff BitCircuit Finset
open scoped Classical

variable {m L c : ℕ}

theorem route_R {A : Sites m L} {b : Bool} {J : Finset (Fin m)} {i j : J}
    {q : SlotState L} (z : SiteInfo L) (h : Good A b j.val q)
    (hij : rank b i.val = rank b j.val + 1) (hz : z.1.toNat = A.tick b i.val)
    (s t : Code L) (a d : Deg L) :
    CFourRoute.R (plan A (Deg L)) J (i,b,t,d) (j,b,s,a) =
      if route L (q,z) s t = true ∧ d = a then 1 else 0 := by sorry

def slotPrice {R : Type*} [CommSemiring R] (L c : R) : R :=
  4 + (pickPrice L c + (pickPrice L c + (100*L+1)*sumPrice L c))

theorem slotPrice_ge (L c : ℕ) : 4 ≤ slotPrice L c := by sorry

theorem initial_cost (t : Code L) : HasCost (fun z => first L z t) 4 := by sorry

theorem next_cost (h : HasCost (tile L) c) (t : Code L) :
    HasCost (fun x => step L x t) (slotPrice L c) := by sorry

open Polynomial

def budget : Polynomial ℕ :=
  ((X+1)*3+1)*CBuildCell.budget + ((X+1)*3+1)*slotPrice X CBuildCell.budget

theorem budget_eval (L : ℕ) :
    budget.eval L = ((L+1)*3+1)*CBuildCell.budget.eval L +
      ((L+1)*3+1)*slotPrice L (CBuildCell.budget.eval L) := by sorry

theorem first_cost (L : ℕ) : HasCost (first L) (budget.eval L) := by sorry

theorem step_cost (L : ℕ) : HasCost (step L) (budget.eval L) := by sorry

theorem route_cost (L : ℕ) : HasCost (route L) (budget.eval L) := by sorry

end FourierSchur.CBuildScan

end
end

-- C One Apply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. Composition with the Boolean conditional-probability theorem,
including zero-length inputs and disabled blocks. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COne
open Model BitCircuit COneFlow COneLaw COneCost COneError COneMasked ElementarySize

variable {m n L G : ℕ} {I : Type} [Encoding I] {input : Lists m n → I}

def overhead (G L : ℕ) := 2 * per (bound G L) L

theorem overhead_poly {g : ℕ → ℕ} (hg : IsPolynomial g) :
    IsPolynomial (fun L => overhead (g L) L) := by sorry

theorem cost_cap (hm : m ≤ n) (hn : n ≠ 0) (G L : ℕ) :
    (m+1)*per (bound G L) L ≤ n * overhead G L := by sorry

theorem scale_cast (L n : ℕ) :
    (n:ℝ) * scale L = (n:ℝ) / ((↑(2^L : ℕ) : ℝ)^6) := by sorry

theorem from_CTwo (hm : m ≤ n) (hN : 32*n ≤ 2^L)
    (h : CTwoResult input (fun x => COneLaw.cond x (2^L)) L G) :
    Prepared input P (fun _ _ => true) (epsilon n L) (n*overhead G L) := by sorry

theorem from_CTwo_masked (hm : m ≤ n) (hN : 32*n ≤ 2^L)
    (h : CTwoResult input (fun x => COneLaw.cond x (2^L)) L G) :
    Prepared (fun x : Packed m n => (input x.1,sites x)) (fun x => COneMaskLaw.P x.1 x.2)
      sites (epsilon n L) (n*overhead G L) := by sorry

end FourierSchur.COne

end
end

-- C One Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. Recover the full list data from the retained physical controls. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COne
open COneLaw Finset
open CBuildLists (encoded)
variable {m n L : ℕ}

def beginAt (s : Lists m n) (b : Fin s.count) : Fin m :=
  s.ix ⟨b,⟨0,s.positive b⟩⟩

theorem beginAt_mono (s : Lists m n) : StrictMono (beginAt s) := by sorry

theorem beginAt_iff (s : Lists m n) (b : Fin s.count) (i : Fin m) :
    beginAt s b ≤ i ↔ b ≤ s.block i := by sorry

def breaks (s : Lists m n) : Finset (Fin m) := univ.image (beginAt s)

theorem breaks_iff (s : Lists m n) (i : Fin m) :
    i ∈ breaks s ↔ (s.ix.symm i).2.val = 0 := by sorry

theorem breaks_count (s : Lists m n) : (breaks s).card = s.count := by sorry

theorem breaks_rank (s : Lists m n) (i : Fin m) :
    ((breaks s).filter (· ≤ i)).card = (s.block i).val+1 := by sorry

theorem len_from_block (s : Lists m n) (b : Fin s.count) :
    (univ.filter (fun i => (s.block i).val = b.val)).card = s.len b := by sorry

theorem by_breaks_coord {s t : Lists m n} (hb : breaks s = breaks t) (hc : s.coord = t.coord) :
    s = t := by sorry

theorem encoded_injective (hN : 32*n ≤ 2^L) :
    Function.Injective (fun s : Lists m n => encoded s L) := by sorry

theorem packed_injective (hN : 32*n ≤ 2^L) :
    Function.Injective (fun x : Packed m n => (encoded x.1 L,sites x)) := by sorry

end FourierSchur.COne

end
end

-- Refine Bit Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A routed, clean prefix step of Algorithm 4.2

The raw list data are recomputed when inverting a transfer. The new
qubits are routed to original cell order before joining the key array.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Classical
namespace FourierSchur.RefineBitStep
open RefineCode RefineLists Model BitCircuit RoutingCircuit NandCompiler Control
open FisherParallel (Raw)
open ShuffleLift (slot slot_ket norm_basis)
open GridFlagAux (turn pack_turn code_pair)
variable {n d h b r : ℕ} {X J I B : Type} [Encoding I] [Encoding B] {δ : ℝ}

theorem raw_unit {f : Bits n → ℂ} {p : Bits b} {a : ℕ}
    {c : Circuit (b+n+a)}
    (h : run c (ket (join (join p (zeros n)) (zeros a))) =
      ∑ z, f z • ket (join (join p z) (zeros a))) : ∑ z, ‖f z‖^2 = 1 := by sorry

def castBits (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) :=
  Equiv.arrowCongr σ.symm (Equiv.refl Bool)

theorem slot_code (x : B) (y : I) :
    slot (turn (flat (width B) (width I))) (code x) (ket (code y)) = ket (code (x,y)) := by sorry

theorem raw_reach (base : X → B) (input : J → I) (j : X → J)
    (σ : X → Equiv.Perm (Fin n)) (p : J → Bits n → ℝ) (active : J → Bits n)
    (hc : COne.Prepared input p active δ b) :
    ∃ g : X → Bits n → ℂ,
      Reach (fun x => ket (code (base x,input (j x),Raw.mk (zeros n))))
        (fun x => ∑ z, g x z • ket (code (base x,input (j x),Raw.mk (z ∘ σ x)))) b ∧
      (∀ x, ∑ z, ‖g x z‖^2 = 1) ∧
      ∀ x, ∑ z, ‖g x z - (Real.sqrt (p (j x) (z ∘ σ x)):ℂ)‖^2 ≤ δ^2 := by sorry

theorem sum_reach {v : X × J → Space n} {w : X × J → Space h} [Fintype J]
    (hv : Reach v w b) (f : X → J → ℂ) :
    Reach (fun x => ∑ j, f x j • v (x,j)) (fun x => ∑ j, f x j • w (x,j)) b := by sorry

abbrev Slice (n d h : ℕ) := Label n d × Keys n h

def saved (x : Slice n d h) := (data x.1,x.2)
def next (x : Slice n d h × Bits n) := (data x.1.1,RefineKeys.append x.1.2 x.2)

def blocks (A : Label n d → Sites n d) (x : Slice n d h) := lists (A x.1) x.2
def route (A : Label n d → Sites n d) (x : Slice n d h) := order (A x.1) x.2

def packed (A : Label n d → Sites n d) (input : COneLaw.Lists n n → I)
    (x : Slice n d h × Bits n) :=
  (saved x.1,input (blocks A x.1),Raw.mk (x.2 ∘ route A x.1))

def Step (A : Label n d → Sites n d) (h : ℕ) (b : ℕ) (δ : ℝ) : Prop :=
  ∃ g : Slice n d h → Bits n → ℂ,
    Reach (fun x => ket (code (saved x)))
      (fun x => ∑ z, g x z • ket (code (next (x,z)))) b ∧
    (∀ x, ∑ z, ‖g x z‖^2 = 1) ∧
    ∀ x, ∑ z, ‖g x z - (Real.sqrt (layer (A x.1) x.2 z):ℂ)‖^2 ≤ δ^2

def stepPrice (n d h b r m : ℕ) :=
  let s := width (Data n d × Keys n h)
  let t := width (Data n d × Keys n (h+1))
  let p := s + (m+n)
  (192*(r+2+0)+3*(s+p))+b+(192*(r+r)+3*(p+t))

theorem step (A : Label n d → Sites n d) (input : COneLaw.Lists n n → I)
    (hc : COne.Prepared input COneLaw.P (fun _ _ => true) δ b)
    (hin : From (saved (h:=h)) (fun x => input (blocks A x)) r)
    (hout : From (packed A input (h:=h)) next r)
    (hback : From (next (h:=h)) (packed A input) r) :
    Step A h (stepPrice n d h b r (width I)) δ := by sorry

end FourierSchur.RefineBitStep

end
end

-- Small Prepare Ratio
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. Conditional branching uses one integer division on sums
of selected scores. The accumulator has a sign bit and enough carry bits
even on tables that do not encode any Young diagram. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.SmallPrepare
open Model BitCircuit Finset COneError COneFlow COneTree ElementaryRatio CTwoRoundScalar
open scoped Classical
variable {N L : ℕ}

def wide (L : ℕ) := L+precision L+3

def test (z : Addr N) (i : Fin (digits N)) (b : Bool) (y : Addr N) : Prop :=
  (∀ t < i, y t = z t) ∧ (b = true → y i = false)

def amount (x : Scores N L) (z : Addr N) (i : Fin (digits N)) (b : Bool) : ℕ :=
  ∑ j : Fin N, if test z i b (code j) then (x j).toNat else 0

def word (x : Scores N L) (z : Addr N) (i : Fin (digits N)) (b : Bool) : BitVec (wide L) :=
  BitVec.ofInt _ (amount x z i b)

def reading (x : Scores N L) (z : Addr N) (i : Fin (digits N)) : Prob L :=
  clip (wide L) (12*L+1) (division (12*L+1) (word x z i true,word x z i false))

theorem amount_bound (hN : N ≤ 2^L) (x : Scores N L)
    (z : Addr N) (i : Fin (digits N)) (b : Bool) :
    amount x z i b < 2^(wide L-1) := by sorry

theorem word_exact (hN : N ≤ 2^L) (x : Scores N L)
    (z : Addr N) (i : Fin (digits N)) (b : Bool) :
    (word x z i b).toInt = amount x z i b := by sorry

theorem part (x : Scores N L) (z : Addr N) (i : Fin (digits N)) (b : Bool) :
    (∑ y with test z i b y, law x y) =
      ((amount x z i b : ℕ) : ℝ) / 2^precision L / mass x := by sorry

theorem parts (x : Scores N L) (z : Addr N) (i : Fin (digits N)) :
    (∑ y : Addr N with ∀ j < i, y j = z j, law x y) =
      ((amount x z i false:ℕ):ℝ) / 2^precision L / mass x ∧
    (∑ y : Addr N with (∀ j < i, y j = z j) ∧ y i = false, law x y) =
      ((amount x z i true:ℕ):ℝ) / 2^precision L / mass x := by sorry

theorem accurate (hN : N ≤ 2^L) (x : Scores N L) (hm : 0 < mass x) :
    Accurate (law x) (reading x) := by sorry

end FourierSchur.SmallPrepare

end
end

-- Small Young Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Uniform operator bound on the physical valid code. The two
coefficient errors are bounded separately on two injective sets of
basis vectors. These sets need not be disjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SmallYoung
open Tableaux SmallValid Model NandCompiler BitCircuit ShuffleLift
open YoungRotation (cosine sine)
open scoped Classical
variable {k : ℕ} {i j : Fin k} {δ : ℝ}

theorem diagonal_error {I : Type} [Fintype I] {b : ℕ}
    (f : I → Bits b) (hf : Function.Injective f) (z : I → ℂ) (a a' : I → ℝ)
    (hδ : 0 ≤ δ) (h : ∀ i, |a i - a' i| ≤ δ) :
    ‖(∑ i, z i • ((a i : ℂ) • ket (f i))) -
      ∑ i, z i • ((a' i : ℂ) • ket (f i))‖ ≤
      δ * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ I)‖ := by sorry

theorem input_norm (z : FourierLabel k → ℂ) :
    ‖input z‖ = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (FourierLabel k))‖ := by sorry

theorem error (h : i.val+1 = j.val) (z : FourierLabel k → ℂ)
    (c s : BitVec (w k) → ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ x, |c x - cosine x| ≤ δ) (hs : ∀ x, |s x - sine x| ≤ δ) :
    ‖image i j c s z - input (SmallFourier.action (Equiv.swap i j) z)‖ ≤
      (2*δ) * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (FourierLabel k))‖ := by sorry

end FourierSchur.SmallYoung

end
end

-- Young Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. A coherent Young reflection controlled by the axial distance

The input is an arbitrary binary distance and either of the two tableau
branches. Both branches use one and the same reflection, so the negative
diagonal entry is retained on the second branch. All work bits return
exactly to zero. The two real entries have absolute error at most 2⁻ᵖ.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace FourierSchur.YoungRotation
open Model NandCompiler BitCircuit ElementaryFixed ElementarySize COneRotation

def cost (L : ℕ) :=
  let s := wordCost L + angleFee L
  16*s+1 + (1+(bitsOut L+1)*(384*s+3))

theorem price : IsPolynomial (fun m => cost (m+1)) := by sorry

def B : Polynomial ℕ := price.choose

theorem budget (m : ℕ) : B.eval m = cost (m+1) := by sorry

theorem action {w p s u : ℕ} (f : BitVec w → W p) (hf : HasCost f s) (hu : 16*s+1 ≤ u) :
    Reach (fun q : BitVec w × Bool => ket (code q))
      (fun q => ((if q.2 then -Real.cos (2*val (f q.1)) else Real.cos (2*val (f q.1)) : ℝ) : ℂ)
        • ket (code q) + (Real.sin (2*val (f q.1)) : ℂ) • ket (code (q.1,!q.2)))
      (u + (1+(2*p+4+1)*(384*s+3))) := by sorry

theorem rotate (w p : ℕ) :
    ∃ c s : BitVec w → ℝ,
      (∀ x, |c x - cosine x| ≤ ((2:ℝ)^p)⁻¹) ∧
      (∀ x, |s x - sine x| ≤ ((2:ℝ)^p)⁻¹) ∧
      Reach (fun q : BitVec w × Bool => ket (code q))
        (fun q => ((if q.2 then -c q.1 else c q.1 : ℝ) : ℂ) • ket (code q) +
          (s q.1 : ℂ) • ket (code (q.1,!q.2))) (B.eval (w+p)) := by sorry

end FourierSchur.YoungRotation

end
end

-- Schur Pad Field
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preserve live coordinates, add the first row continuation to both
tableaux, and restore padding by masking inactive records. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPad
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open Tableaux hiding width
open LabelConversion (digits Packed pack_cost_zero unpack_cost_zero)
open DecodeWiring (Frame Slot slot)
variable {n k d : ℕ}

open RefinementPad

def full (p : Pairs n) : Pairs n :=
  ⟨Fin.last n,SchurPadLabel.pair (Nat.le_of_lt_succ p.1.isLt) p.2⟩

theorem live_coord (h : k ≤ n) (L : FourierLabel k) (j : Fin k) (z : Fin 4) :
    (FourierCode.coords (SchurPadLabel.pair h L) (Fin.castLE h j) z).val =
      (FourierCode.coords L j z).val := by sorry

theorem extra_coord (h : k ≤ n) (L : FourierLabel k) (i : Fin n) (hi : k ≤ i.val)
    (z : Fin 4) :
    (FourierCode.coords (SchurPadLabel.pair h L) i z).val =
      if z = 1 ∨ z = 3 then Tableaux.width L.1 + (i.val-k) else 0 := by sorry

theorem raw_full (p : Pairs n) (i : Fin n) (z : Fin 4) :
    (raw (full p) (slot i z)).toNat =
      (FourierCode.coords (SchurPadLabel.pair (Nat.le_of_lt_succ p.1.isLt) p.2) i z).val := by sorry

theorem raw_eq (p : Pairs n) (i : Fin n) (z : Fin 4) (hi : i.val < p.1.val) :
    raw (full p) (slot i z) = raw p (slot i z) := by sorry

theorem fill_eq (p : Pairs n) (i : Fin n) (z : Fin 4) :
    raw (full p) (slot i z) = if i.val < p.1.val then raw p (slot i z)
    else if z = 1 ∨ z = 3 then state p i.val else 0 := by sorry

theorem clear_eq (p : Pairs n) (i : Fin n) (z : Fin 4) :
    raw p (slot i z) = if i.val < p.1.val then raw (full p) (slot i z) else 0 := by sorry

end FourierSchur.SchurPad

end
end

-- Schur Pad Scan Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Shared prefix circuit for the first-row counter. The accumulator is
only as wide as a single Fourier coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurPad
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open Tableaux hiding width
open LabelConversion (digits Packed pack_cost_zero unpack_cost_zero)
open DecodeWiring (Frame Slot slot)
variable {n k d : ℕ}

variable {X A : Type} [Encoding A] {a : X → A} {b : X → Fin (n+1)}

theorem field_cost {p : X → Pairs n} (h : From a (fun x => frame (p x)) 0) (i : Slot n) :
    From a (fun x => raw (p x) i) 0 := by sorry

theorem active_cost (h : From a b 0) (i : Fin n) :
    From a (fun x => decide (i.val < (b x).val)) (4*digits n+7) := by sorry

def update (x : Bool × Digit n × Digit n) : Digit n :=
  let t := x.2.2 + BitVec.ofNat _ 1
  if x.1 then if x.2.1.ult t then t else x.2.1 else x.2.1 + BitVec.ofNat _ 1

theorem update_cost (n : ℕ) :
    HasCost (@update n) (30*digits n+20) := by sorry

theorem update_eq (p : Pairs n) (i : Fin n) :
    update (n:=n) (decide (i.val < p.1.val),state p i.val,raw p (slot i 1)) =
      state p (i.val+1) := by sorry

def start (p : Pairs n) := (p.1,frame p)

def trace (p : Pairs n) : Fin (n+1) → Digit n := fun j => state p j.val

def scanPrice (n : ℕ) := 2 + n * (34*digits n+27)

theorem trace_cost (n : ℕ) :
    From (@start n) trace (scanPrice n) := by sorry

end FourierSchur.SchurPad

end
end

-- Hodge Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Wiring the padded column and permutation registers -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeRoute
open Model NandCompiler RoutingCircuit BitCircuit RectSpec
open CosetPad (pad perm)
open CosetCode (images)
open Tableaux (Word)
variable {I X T : Type} [Encoding T] {N k d v : ℕ}

def fee (A B : Type) [Encoding A] [Encoding B] := 3*(width A + width B)

theorem wires {A B : Type} [Encoding A] [Encoding B] {u : I → A} {v : I → B}
    (hu : From u v 0) (hv : From v u 0) :
    Reach (fun i => ket (code (u i))) (fun i => ket (code (v i))) (fee A B) := by sorry

theorem sign_perm (hk : k ≤ N) (p : Tableaux.Perm k) :
    sign (perm hk p) = sign p := by sorry

abbrev R (N d : ℕ) := Word N (d+N)
abbrev P (N : ℕ) := Fisher.Vec (CosetCode.w N)
abbrev X₀ (T : Type) (N d : ℕ) := T × R N d
abbrev X₁ (T : Type) (N d v : ℕ) := X₀ T N d × R N v
abbrev X₂ (T : Type) (N d v : ℕ) := X₀ T N d × R N v × P N
abbrev X₃ (T : Type) (N d v : ℕ) := T × R N v × R N d × P N
abbrev X₄ (T : Type) (N d v : ℕ) := T × R N v × R N d

def firstFee (T : Type) [Encoding T] (N d v : ℕ) :=
  fee (X₀ T N d) (X₁ T N d v)

def lastFee (T : Type) [Encoding T] (N d v : ℕ) :=
  fee (X₂ T N d v) (X₃ T N d v) + HodgePermute.budget N d v + fee (X₄ T N d v) (X₀ T N d)

theorem first (c : I → T) (x : I → R N d) (m : I → R N v) (hc : From c m 0) :
    Reach (fun i => ket (code (c i,x i))) (fun i => ket (code ((c i,x i),m i)))
      (firstFee T N d v) := by sorry

theorem carry {A B : Type} [Encoding A] [Encoding B] (c : I → T)
    {u : I → A} {v : I → B} {g : ℕ}
    (h : Reach (fun i => ket (code (u i))) (fun i => ket (code (v i))) g) :
    Reach (fun i => ket (code (c i,u i))) (fun i => ket (code (c i,v i))) g := by sorry

theorem last (hN : 2 ≤ N) (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N)
    (m : ∀ i, Word (k i) v) (x : ∀ i, Word (k i) d) (p : ∀ i, Stab (m i))
    (hm : ∀ i, Monotone (m i)) (hx : ∀ i, HodgeCode.ordered (m i) (x i))
    (hc : From c (fun i => pad (hk i) (m i)) 0) :
    Reach (fun i => ket (code ((c i,pad (hk i) (x i)),pad (hk i) (m i),
      images (perm (hk i) (p i).val))))
      (fun i => ket (code (c i,pad (hk i) (x i ∘ (p i).val)))) (lastFee T N d v) := by sorry

end FourierSchur.HodgeRoute

end
end
