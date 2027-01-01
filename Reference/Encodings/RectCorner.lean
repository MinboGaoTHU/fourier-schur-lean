import Reference.Uniformity.LetterEncoding
import Reference.Foundations.RegisterBlocks
import Reference.Foundations.GateBounds
import Mathlib.Logic.Equiv.Fintype
import Reference.Foundations.Encodings
import Reference.RepresentationTheory.BottomSwap
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.CircuitPrimitives.WidthSubset
import Reference.ExteriorPowers.MomentEstimates
import Reference.Hecke.SuccessiveMeasurements
import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.CircuitPrimitives.CountPhase
import Reference.Hecke.InitialState
import Reference.Fourier.CosetCircuits
import Reference.Interactions.ApproximateDesigns
import Reference.Arithmetic.ModularOperations
import Reference.Fourier.BinaryTransform
import Reference.Synthesis.EffectiveLibrary
import Reference.SchurTransform.LabelConversion

-- Rect Corner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Restricting a reordered rectangular matrix unit

At parameter one the contraction with a signed word is an ordinary partial
trace. Membership in the prefix algebra follows from the prefix theorem
of D.4. Left support is the initial Young path. The right column is
determined by antisymmetry on the original blocks.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.RectCorner
open Tableaux HeckeTensor HeckeCharacter HeckePrefix Matrix
open RectSpec (schur rows cols full)
variable {k n d v : ℕ} {r : Shape k} {s : Shape (k+n)}

theorem swap (M : Mat k d) {i j : Fin k} (h : i.val+1 = j.val) (x y : Word k d) :
    (M * family 1 k d i.val) x y = M x (y ∘ Equiv.swap i j) := by sorry

theorem right (d : ℕ) (π : Perm k) :
    ∃ A : Blocks k, ∀ (M : Mat k d) (x y : Word k d),
      (M * lift k d 1 A) x y = M x (y ∘ π) := by sorry

theorem ordinary (k d : ℕ) : D k (powers (d:=d) 1) = 1 := by sorry

theorem restrict_path (d : ℕ) (S T : SYT s) (P : SYT r) (hp : HeckeUniform.Starts S P)
    (A : Blocks (k+n)) :
    ∃ B : Blocks k,
      traceSuffix k n (lift (k+n) d 1 (unit S T * A)) =
        lift k d 1 (unit P P * B) := by sorry

theorem faithful {A B : Blocks k} (he : lift k d 1 A = lift k d 1 B)
    (hd : height r ≤ d) (P Q : SYT r) : A r P Q = B r P Q := by sorry

def RightAlt (C : SYT r) (M : Mat k d) : Prop :=
  ∀ i j : Fin k, i.val+1 = j.val → col (C.val.symm i) = col (C.val.symm j) →
    ∀ x y, M x (y ∘ Equiv.swap i j) = -M x y

def Unique (C : SYT r) : Prop :=
  ∀ b : SYT r → ℂ, (∀ i j : Fin k, i.val+1 = j.val → col (C.val.symm i) = col (C.val.symm j) →
    ∀ U, (∑ T, b T * (generator r i j T U:ℂ)) = -b U) →
    ∀ U, U ≠ C → b U = 0

theorem select (hd : height r ≤ d) (P C : SYT r) (B : Blocks k)
    (hc : Unique C) (ha : RightAlt C (lift k d 1 (unit P P * B))) :
    lift k d 1 (unit P P * B) = B r P C • lift k d 1 (unit P C) := by sorry

theorem corner (hd : height r ≤ d) (S T : SYT s) (P C : SYT r)
    (hp : HeckeUniform.Starts S P) (hc : Unique C)
    (π : Perm (k+n)) (M : Mat k d) (a : ℂ)
    (he : ∀ x y, M x y = a * ∑ z : Word n d,
      lift (k+n) d 1 (unit S T) (Fin.append x z) ((Fin.append y z) ∘ π))
    (ha : RightAlt C M) :
    ∃ b : ℂ, M = b • lift k d 1 (unit P C) := by sorry

theorem only_highest (T : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (hf : full (cols T hv) (rows T hd)) (G : SSYT r d) :
    G = HighestWeight.highest r hd := by sorry

theorem rectangle_unit (T S : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (hf : full (cols T hv) (rows T hd)) (x y : Word k d) :
    lift k d 1 (unit S T) x y = schur S hd x * star (schur T hd y) := by sorry

end FourierSchur.RectCorner

/-! # Lemma 5.2. Reordering the rectangular signed word and fixing the phase -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped Classical
namespace FourierSchur.RectTrace
open Tableaux RectSpec HeckeTensor HeckeCharacter HeckeEncoding Matrix
variable {k n d v : ℕ} {r : Shape k}

theorem reorder {m : Word k v} {f : Word k d → ℂ} (π : Perm k)
    (ha : alt (m ∘ π) f) : alt m (fun z => f (z ∘ π)) := by sorry

theorem real (m : Word k v) (a x : Word k d) : star (signed m a x) = signed m a x := by sorry

theorem positive (m : Word k v) : 0 < Fintype.card (Stab m) := by sorry

theorem factor_pos (m : Word k v) (u : Word n v) : 0 < factor m u := by sorry

def asPair (k n d : ℕ) : Word k d × Word n d ≃ Word (k+n) d where
  toFun z := Fin.append z.1 z.2
  invFun x := (x ∘ Fin.castAdd n,x ∘ Fin.natAdd k)
  left_inv z := by
    apply Prod.ext
    · funext i; exact Fin.append_left _ _ _
    · funext i; exact Fin.append_right _ _ _
  right_inv x := by
    funext i
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

theorem norm_schur (S : SYT r) (hd : height r ≤ d) :
    ∑ x, ‖schur S hd x‖^2 = 1 := by sorry

def W1 (P Q : SYT r) (hd : height r ≤ d) : Mat k d :=
  Matrix.of fun x y => W (realization k d) 1 (principal 1 d) (x,y) ⟨⟨r,hd⟩,P,Q⟩

theorem W1_formula (P Q : SYT r) (hd : height r ≤ d) (x y : Word k d) :
    W1 P Q hd x y =
      (∑ G : SSYT r d, Canonical.basis ⟨r,G,P⟩ x * star (Canonical.basis ⟨r,G,Q⟩ y)) /
        (Real.sqrt (Fintype.card (SSYT r d)) : ℂ) := by sorry

theorem W1_unit (P Q : SYT r) (hd : height r ≤ d) (x y : Word k d) :
    W1 P Q hd x y = lift k d 1 (unit P Q) x y / (Real.sqrt (Fintype.card (SSYT r d)) : ℂ) := by sorry

theorem W1_norm (P Q : SYT r) (hd : height r ≤ d) :
    ∑ x, ∑ y, ‖W1 P Q hd x y‖^2 = 1 := by sorry

theorem dim_pos (r : Shape k) (hd : height r ≤ d) :
    0 < Real.sqrt (Fintype.card (SSYT r d)) := by sorry

theorem W1_pos (P Q : SYT r) (hd : height r ≤ d)
    (hp : ∃ a : ℝ, 0 < a ∧ schur P hd (rows P hd) = (a:ℂ))
    (hq : ∃ b : ℝ, 0 < b ∧ schur Q hd (rows Q hd) = (b:ℂ))
    (hz : ∀ G : SSYT r d, G ≠ HighestWeight.highest r hd →
      Canonical.basis ⟨r,G,P⟩ (rows P hd) = 0) :
    ∃ z : ℝ, 0 < z ∧ W1 P Q hd (rows P hd) (rows Q hd) = (z:ℂ) := by sorry

theorem fix_phase (P Q : SYT r) (hd : height r ≤ d) (M : Mat k d)
    (h : ∃ b : ℂ, M = b • lift k d 1 (unit P Q))
    (hn : ∑ x, ∑ y, ‖M x y‖^2 = 1)
    (hp : ∃ z : ℝ, 0 < z ∧ M (rows P hd) (rows Q hd) = (z:ℂ))
    (hq : ∃ z : ℝ, 0 < z ∧ W1 P Q hd (rows P hd) (rows Q hd) = (z:ℂ)) :
    M = W1 P Q hd := by sorry

end FourierSchur.RectTrace

end
end

-- Rect Det
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 5.2. An adjacent pair in a column acts by minus one on
every Schur basis word with this standard-tableau index. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RectDet
open Tableaux SlotBlocks
variable {k d : ℕ} {r : Shape k} {i j : Fin k}

theorem basis_lift (G : SSYT r d) (P : SYT r) :
    Canonical.basis ⟨r,G,P⟩ = liftBlock G (YoungIrrep.e P) := by sorry

theorem vertical (T : SYT r) (h : i.val + 1 = j.val)
    (hc : col (T.val.symm i) = col (T.val.symm j)) :
    ¬ CanSwap T i j ∧ axial T i j = -1 := by sorry

theorem vertical_action (T : SYT r) (h : i.val + 1 = j.val)
    (hc : col (T.val.symm i) = col (T.val.symm j)) :
    Y r (Equiv.swap i j) (YoungIrrep.e T) = -YoungIrrep.e T := by sorry

theorem adjacent (G : SSYT r d) (T : SYT r) (h : i.val + 1 = j.val)
    (hc : col (T.val.symm i) = col (T.val.symm j)) (x : Word k d) :
    Canonical.basis ⟨r,G,T⟩ (x ∘ Equiv.swap i j) = -Canonical.basis ⟨r,G,T⟩ x := by sorry

end FourierSchur.RectDet

namespace FourierSchur.RectDet
open Tableaux RectSpec
variable {k n d v : ℕ} {r : Shape k}

theorem promote (m : Word k v) (f : Word k d → ℂ) (hm : Monotone m)
    (ha : ∀ i j : Fin k, i.val+1 = j.val → m i = m j → ∀ z,
      f (z ∘ Equiv.swap i j) = -f z) :
    alt m f := by sorry

theorem alternating (T : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (hm : Monotone (cols T hv)) : alt (cols T hv) (schur T hd) := by sorry

theorem append_swap (x : Word k d) (z : Word n d) (i j : Fin n) :
    Fin.append x z ∘ Equiv.swap (Fin.natAdd k i) (Fin.natAdd k j) =
      Fin.append x (z ∘ Equiv.swap i j) := by sorry

theorem tail_alt (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (L : Layout n P hd hv) (x : Word k d) :
    alt (suffix (k:=k) (n:=n) (cols L.S L.wr))
      (fun z => schur L.S L.hr (Fin.append x z)) := by sorry

theorem injective {m : Word k v} {f : Word k d → ℂ} (h : alt m f)
    {x : Word k d} (hx : f x ≠ 0) : Function.Injective (fun i => (m i,x i)) := by sorry

theorem unique_perm {m : Word k v} {a : Word k d} (hf : full m a)
    {g h : Stab m} (he : a ∘ g.val = a ∘ h.val) : g = h := by sorry

theorem signed_on {m : Word k v} {a : Word k d} (hf : full m a) (g : Stab m) :
    signed m a (a ∘ g.val) = sign g.val := by sorry

theorem source {m : Word k v} {a x : Word k d} (hf : full m a)
    (hx : Function.Injective (fun i => (m i,x i))) :
    ∃ g : Stab m, x = a ∘ g.val := by sorry

theorem formula {m : Word k v} {a : Word k d} (hf : full m a)
    {f : Word k d → ℂ} (ha : alt m f) (x : Word k d) :
    f x = f a * signed m a x := by sorry

theorem determinant (T : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (hf : full (cols T hv) (rows T hd)) (hm : Monotone (cols T hv)) (x : Word k d) :
    schur T hd x = schur T hd (rows T hd) * signed (cols T hv) (rows T hd) x := by sorry

end FourierSchur.RectDet

end
end

-- Rect Hodge Fiber
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Complementary fillings of a rectangular collection of columns -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open scoped Classical
namespace FourierSchur.RectHodge
open RectSpec Tableaux
variable {k n d v : ℕ}
  {m : Word k v} {u : Word n v} {a y : Word k d} {b z z' : Word n d}

abbrev fills (m : Word k v) (u : Word n v) (y : Word k d) (z : Word n d) : Prop :=
  full (Fin.append m u) (Fin.append y z)

def pairs (m : Word k v) (u : Word n v) (y : Word k d) (z : Word n d) :
    Fin k ⊕ Fin n → Fin v × Fin d :=
  Sum.elim (fun i => (m i,y i)) (fun j => (u j,z j))

theorem fills_iff : fills m u y z ↔ Function.Bijective (pairs m u y z) := by sorry

theorem flip (h : fills m u y z) : fills u m z y := by sorry

theorem collision_free (h : fills m u y z) :
    Function.Injective (fun i => (u i,z i)) := by sorry

/-- Within each column the specified suffix occupies distinct rows.
Extend the prescribed bijection between occupied rows to a row permutation. -/
theorem complete (hf : fills m u a b) (hz : Function.Injective (fun j => (u j,z j))) :
    ∃ x, fills m u x z := by sorry

theorem orbit (h : fills m u y z) (h' : fills m u y z') :
    ∃ p : Stab u, z ∘ p.val = z' := by sorry

theorem orbit_free (h : fills m u y z) : Function.Injective (fun p : Stab u => z ∘ p.val) := by sorry

theorem shifted (h : fills m u y z) (p : Stab u) : fills m u y (z ∘ p.val) := by sorry

theorem sum_fiber (h : fills m u y z) {R : Type*} [AddCommMonoid R]
    (F : Word n d → R) (hF : ∀ w, ¬ fills m u y w → F w = 0) :
    ∑ w, F w = ∑ p : Stab u, F (z ∘ p.val) := by sorry

end FourierSchur.RectHodge

end
end

-- Rect Layout Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Embedding a Young diagram in an actual rectangle -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RectLayout
open Tableaux RectSpec Finset
open scoped Classical

variable {k d v N : ℕ} {r : Shape k}

def loc (hd : height r ≤ d) (hv : width r ≤ v) (x : Cell r) : Fin d × Fin v :=
  (⟨(row x).val,(le_sup (f:=fun a : Fin k × Fin k => a.1.val+1) x.property).trans hd⟩,
   ⟨(col x).val,(le_sup (f:=fun a : Fin k × Fin k => a.2.val+1) x.property).trans hv⟩)

theorem loc_inj (hd : height r ≤ d) (hv : width r ≤ v) : Function.Injective (loc hd hv) := by sorry

theorem loc_mono (hd : height r ≤ d) (hv : width r ≤ v) : StrictMono (loc hd hv) := by sorry

theorem loc_strict (hd : height r ≤ d) (hv : width r ≤ v) {x y : Cell r}
    (h : loc hd hv x < loc hd hv y) : x < y := by sorry

theorem card_cells (r : Shape k) : Fintype.card (Cell r) = k := by sorry

theorem fits (hd : height r ≤ d) (hv : width r ≤ v) : k ≤ d*v := by sorry

def included (hd : height r ≤ d) (hv : width r ≤ v) : Finset (Fin d × Fin v) :=
  univ.image (loc hd hv)

theorem included_card (hd : height r ≤ d) (hv : width r ≤ v) :
    (included hd hv).card = k := by sorry

theorem included_mem (hd : height r ≤ d) (hv : width r ≤ v) (z : Fin d × Fin v) :
    z ∈ included hd hv ↔ ∃ x : Cell r, loc hd hv x = z := by sorry

theorem included_lower (hd : height r ≤ d) (hv : width r ≤ v) (x y : Fin d × Fin v)
    (h : x ≤ y) (hy : y ∈ included hd hv) : x ∈ included hd hv := by sorry

def frame (d v N : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter (fun z => z.1.val < d ∧ z.2.val < v)

theorem frame_mem (x : Fin N × Fin N) :
    x ∈ frame d v N ↔ x.1.val < d ∧ x.2.val < v := by sorry

def frame_equiv (hd : d ≤ N) (hv : v ≤ N) : ↥(frame d v N) ≃ Fin d × Fin v where
  toFun z := (⟨z.val.1.val, (frame_mem z.val |>.mp z.property).1⟩,
    ⟨z.val.2.val, (frame_mem z.val |>.mp z.property).2⟩)
  invFun x := ⟨(x.1.castLE hd,x.2.castLE hv), (frame_mem _).mpr ⟨x.1.isLt,x.2.isLt⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem frame_card (hd : d ≤ N) (hv : v ≤ N) : (frame d v N).card = d*v := by sorry

theorem rectangle (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v) :
    ∃ R : Shape N, height R ≤ d ∧ width R ≤ v := by sorry

theorem loc_bijective (he : k = d*v) (hd : height r ≤ d) (hv : width r ≤ v) :
    Function.Bijective (loc hd hv) := by sorry

theorem full_rect (he : k = d*v) (hd : height r ≤ d) (hv : width r ≤ v) (T : SYT r) :
    full (cols T hv) (rows T hd) := by sorry

end FourierSchur.RectLayout

end
end

-- Bottom Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Transport of a prescribed bottom-row word through a sorting sequence -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomRoute
open Tableaux HeckeTensor HeckeCharacter BottomSort
open HeckeInitial (J)
open BottomPrefix (Matches)
open BottomFactors (product)
open AlphabetRestriction (lengths column column_apply)
open HeckeEncoding (principal)

variable {k n d : ℕ} {t : ℝ} {s : Shape (k+n)}

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

/-- The original time of each non-bottom step in the sorted path. -/
def slots (k n : ℕ) (σ : Perm (k+n)) : Fin k → Fin (k+n) := σ ∘ Fin.castAdd n

def word (n : ℕ) (σ : Perm (k+n)) (x : Word k d) : Word (k+n) (d+1) :=
  J n x ∘ σ.symm

structure Sorts (d : ℕ) (P R : SYT s) (σ : Perm (k+n)) : Prop where
  last : BottomSort.last d R
  mono : StrictMono (slots k n σ)
  cell : ∀ a, R.val.symm a = P.val.symm (σ a)

theorem Sorts.row {P R : SYT s} {σ : Perm (k+n)} (h : Sorts d P R σ)
    (a : Fin (k+n)) : rowAt R a = rowAt P (σ a) := by sorry

theorem Sorts.positions {P R : SYT s} {σ : Perm (k+n)} (h : Sorts d P R σ)
    (hn : lengths s d = n) (a : Fin (k+n)) :
    rowAt P (σ a) = d ↔ k ≤ a.val := by sorry

theorem Sorts.matches {P R : SYT s} {σ : Perm (k+n)} (h : Sorts d P R σ)
    (hn : lengths s d = n) (x : Word k d) : Matches d P (word n σ x) := by sorry

theorem Sorts.step {P U R : SYT s} {σ : Perm (k+n)} (h : Sorts d U R σ)
    (hn : lengths s d = n) {i j : Fin (k+n)} (hij : i.val+1 = j.val)
    (hi : rowAt P i = d) (hu : U.val = P.val.trans (Equiv.swap i j)) :
    Sorts d P R (σ.trans (Equiv.swap i j)) := by sorry

theorem sort_column (ht : 1 < t) (hs : height s ≤ d+1) (hn : lengths s d = n)
    (P : SYT s) :
    ∃ (R : SYT s) (σ : Perm (k+n)), Sorts d P R σ ∧
      ∀ (Q : SYT s) (x : Word k d) (y : Word (k+n) (d+1)),
        lift (k+n) (d+1) t (unit P Q) (word n σ x) y =
          (product t d P : ℂ) * lift (k+n) (d+1) t (unit R Q) (J n x) y := by sorry

end FourierSchur.BottomRoute

end
end

-- Mask Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Splitting a word commutes with taking a prefix

The residual prefix length is determined by the mask. Changing just
these residual letters changes only the corresponding original prefix.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.MaskPrefix
open AlphabetMask Hecke
open BottomPrefix (insert)

variable {k n r m d c : ℕ}

def early (k n : ℕ) (u : Mask (k+n) r m) (a : Fin m) : Prop :=
  ∃ i : Fin k, u.val (Fin.castAdd n i) = Sum.inr a

def size (k n : ℕ) (u : Mask (k+n) r m) : ℕ :=
  (Finset.univ.filter (early k n u)).card

theorem early_iff (k n : ℕ) (u : Mask (k+n) r m) (a : Fin m) :
    a.val < size k n u ↔ early k n u a := by sorry

theorem size_le (k n : ℕ) (u : Mask (k+n) r m) : size k n u ≤ m := by sorry

def shorten (k n : ℕ) (u : Mask (k+n) r m) (i : Fin k) : Fin r ⊕ Fin (size k n u) :=
  match hi : u.val (Fin.castAdd n i) with
  | .inl l => .inl l
  | .inr a => .inr ⟨a.val,(early_iff k n u a).mpr ⟨i,hi⟩⟩

theorem shorten_iff (k n : ℕ) (u : Mask (k+n) r m) (i : Fin k) (a : Fin (size k n u)) :
    shorten k n u i = .inr a ↔ u.val (Fin.castAdd n i) = .inr (Fin.castLE (size_le k n u) a) := by sorry

def take (k n : ℕ) (u : Mask (k+n) r m) : Mask k r (size k n u) :=
  ⟨shorten k n u,by
    constructor
    · intro i j p q hij hp hq
      exact u.property.ordered (show Fin.castAdd n i < Fin.castAdd n j from hij)
        ((shorten_iff _ _ _ _ _).mp hp) ((shorten_iff _ _ _ _ _).mp hq)
    · intro p
      obtain ⟨i,hi⟩ := (early_iff k n u (Fin.castLE (size_le k n u) p)).mp p.isLt
      exact ⟨i,(shorten_iff _ _ _ _ _).mpr hi⟩⟩

theorem size_bound (k n : ℕ) (u : Mask (k+n) r m) : size k n u ≤ k := by sorry

def front (k n : ℕ) (x : Word (k+n) d) : Word k d := x ∘ Fin.castAdd n

def project (k n : ℕ) (u : Mask (k+n) r m) (x : Word m d) : Word (size k n u) d :=
  x ∘ Fin.castLE (size_le k n u)

variable (C : Cut r d c)

theorem front_fill (k n : ℕ) (u : Mask (k+n) r m) (x : Word m d) :
    front k n (fill C.l C.r u.val x) =
      fill C.l C.r (take k n u).val (project k n u x) := by sorry

theorem replace_fill (k n : ℕ) (u : Mask (k+n) r m) (x : Word m d)
    (y : Word (size k n u) d) :
    insert (fill C.l C.r u.val x) (fill C.l C.r (take k n u).val y) =
      fill C.l C.r u.val (insert x y) := by sorry

end FourierSchur.MaskPrefix

end
end

-- Bottom Restriction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The dependence on two-row restrictions in Lemma D.5

Restricting a tableau to two rows deletes all other labels, retaining the
original relative order. Within each row the entries stay in column order.
We record the resulting binary sequence by the positions occupied by each
row. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomRestriction
open Tableaux BottomSort BottomFactors BottomProducts Finset

variable {k : ℕ} {s : Shape k} {d i r : ℕ} {q : ℝ}

def slots (P : SYT s) (i d : ℕ) : Finset (Fin k) :=
  (univ.filter fun x => rowAt P x = i) ∪ (univ.filter fun x => rowAt P x = d)

theorem mem_slots (P : SYT s) (x : Fin k) :
    x ∈ slots P i d ↔ rowAt P x = i ∨ rowAt P x = d := by sorry

theorem slots_card (P : SYT s) (hi : i < d) :
    (slots P i d).card = count i s + count d s := by sorry

def rank (P : SYT s) (i d x : ℕ) : ℕ :=
  ((slots P i d).filter fun y => y.val < x).card

theorem rank_mono (P : SYT s) (i d : ℕ) : Monotone (rank P i d) := by sorry

theorem rank_strict (P : SYT s) {x : Fin k} (hx : x ∈ slots P i d)
    {y : ℕ} (h : x.val < y) : rank P i d x.val < rank P i d y := by sorry

theorem rank_lt (P : SYT s) {x : Fin k} (hx : x ∈ slots P i d) :
    rank P i d x.val < (slots P i d).card := by sorry

theorem ranks (P : SYT s) (hi : i < d) :
    (slots P i d).image (fun x => rank P i d x.val) = range (count i s + count d s) := by sorry

def compact (P : SYT s) (i d r a : ℕ) : ℕ :=
  rank P i d (time P r a)

theorem located (P : SYT s) (hr : r = i ∨ r = d) (a : ℕ) (ha : a < count r s) :
    ∃ x ∈ slots P i d, x.val = time P r a := by sorry

theorem compact_mono (P : SYT s) (i d r : ℕ) : Monotone (compact P i d r) := by sorry

theorem compact_strict (P : SYT s) (hr : r = i ∨ r = d)
    {a b : ℕ} (hab : a < b) (hb : b < count r s) :
    compact P i d r a < compact P i d r b := by sorry

theorem compact_all (P : SYT s) (hi : i < d) :
    (range (count i s)).image (compact P i d i) ∪
      (range (count d s)).image (compact P i d d) = range (count i s + count d s) := by sorry

theorem compact_iff (P : SYT s) {a b : ℕ} (hb : b < count d s) :
    compact P i d d b < compact P i d i a ↔ time P d b < time P i a := by sorry

theorem preserved (P : SYT s) (i d : ℕ) :
    RowCut.inversions (count i s) (count d s) (compact P i d i) (compact P i d d) =
      RowCut.inversions (count i s) (count d s) (time P i) (time P d) := by sorry

theorem pair_compact (P Q : SYT s) (q : ℝ) (i d : ℕ) :
    pair q d i P Q = RowCut.pairWeight q (d-i) (count i s) (count d s)
      (compact P i d i) (compact P i d d) (compact Q i d i) (compact Q i d d) := by sorry

theorem pair_pos (P Q : SYT s) (hq : 0 ≤ q) (hq' : q < 1) (hi : i < d) :
    0 < pair q d i P Q := by sorry

end FourierSchur.BottomRestriction

end
end

-- Query Precision Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equations (2.9) and (6.1) in the Hilbert space of physical words -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QueryPrecision
open Finset MixedConnection HilbertConnection Collective Tableaux WordCasimir TransportWords
variable {k d K : ℕ}

abbrev direct (s : Finset (Fin k)) (u v : Fin d) := MixedConnection.block (fun _ => false) s u v

def interaction (d : ℕ) (s t : Finset (Fin k)) (neg : Bool) :
    Op (EuclideanSpace ℂ (Word k d)) :=
  if neg then contractSum (direct s) (direct t) else swapSum (direct s) (direct t)

theorem direct_apply (s : Finset (Fin k)) (u v : Fin d) (w : V k d) :
    direct s u v (wordMap k d w) = wordMap k d (units s u v w) := by sorry

theorem interaction_apply (s t : Finset (Fin k)) (neg : Bool) (w : V k d) :
    interaction d s t neg (wordMap k d w) =
      wordMap k d ((if neg then contractSum (units s) (units t) else
        swapSum (units s) (units t)) w) := by sorry

theorem interaction_self (d : ℕ) {s t : Finset (Fin k)} (hst : Disjoint s t) (neg : Bool) :
    IsSelfAdjoint (interaction d s t neg) := by sorry

theorem direct_norm {s : Finset (Fin k)} (hs : s.card ≤ K) (i j : Fin d) :
    ‖direct s i j‖ ≤ K := by sorry

theorem interaction_norm (d : ℕ) {s t : Finset (Fin k)}
    (hs : s.card ≤ K) (ht : t.card ≤ K) (neg : Bool) :
    ‖interaction d s t neg‖ ≤ ((d:ℝ) * K)^2 := by sorry

theorem interaction_exp_norm {s t : Finset (Fin k)} (hs : s.card ≤ K) (ht : t.card ≤ K)
    (neg : Bool) {C : ℝ} {L : ℕ} (hd : (d:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L)) : ‖interaction d s t neg‖ ≤ Real.exp (4*C*L) := by sorry

theorem interaction_precision {s t : Finset (Fin k)} (hst : Disjoint s t)
    (hs : s.card ≤ K) (ht : t.card ≤ K) (neg : Bool) (B : ℝ) {C : ℝ} {L : ℕ}
    (hd : (d:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    {D : ℝ} (hD : 1 ≤ D) {x : ℝ} (hx : |x| ≤ 1) :
    ‖evolution (interaction d s t neg) D (time (bits (B+4*C) L) x) -
      evolution (interaction d s t neg) D x‖ ≤ Real.exp (-B*L) := by sorry

end FourierSchur.QueryPrecision

end
end

-- Linear Occupation Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.1. Explicit polynomial bounds for one occupation slot -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.LinearOccupationRetained
open FourierSchur.BitCircuit
open FourierSchur.LinearOccupationOracle FourierSchur.LinearOccupationSampling
open FourierSchur.LinearOccupationDAG (Aux budget)

def tableBits (κ : ℕ) := width (Aux (precision κ))
def slots (κ b : ℕ) := 2*(b+tableBits κ) + 500*budget (precision κ) b (depth κ)
  + 1000020*(precision κ+1)^3
def workspace (κ : ℕ) := slots κ (κ+1)
def perLabel (κ : ℕ) := (128*κ+1)*
    (MPS.planeCost (2*κ) 0 + workspace κ + 9*(2*κ+2*κ+workspace κ)^4)
  + 2*(18*(κ+3)^4*tableBits κ) + 2

theorem slot_bound {κ b : ℕ} (hb : b ≤ κ+1) : slots κ b ≤ workspace κ := by sorry

theorem bill {κ b L t : ℕ} (hb : b ≤ κ+1)
    (hL : L ≤ MPS.planeCost (2*κ) 0) (ht : t ≤ slots κ b) :
    (2*count κ b+1)*(L+slots κ b+9*(2*κ+2*κ+t)^4)
      + 2*(2^b*(18*(b+2)^4*tableBits κ))+2 ≤ 2^b*perLabel κ := by sorry

structure Growth (f : ℕ → ℕ) (d : ℕ) : Prop where
  le : ∀ k, f k ≤ f 1 * (k+1)^d

variable {f g : ℕ → ℕ} {d e : ℕ}

theorem const_growth (n : ℕ) : Growth (fun _ => n) 0 := by sorry

theorem var_growth : Growth (fun k => k) 1 := by sorry

theorem add_growth (hf : Growth f d) (hg : Growth g e) :
    Growth (fun k => f k + g k) (max d e) := by sorry

theorem mul_growth (hf : Growth f d) (hg : Growth g e) :
    Growth (fun k => f k * g k) (d+e) := by sorry

theorem pow_growth (hf : Growth f d) (n : ℕ) :
    Growth (fun k => f k ^ n) (d*n) := by sorry

theorem precision_growth : Growth precision 1 := by sorry

theorem table_growth : Growth tableBits 1 := by sorry

theorem fixed_growth : Growth (fun k => ElementaryFixed.cost (precision k)) 4 := by sorry

theorem power_growth (hf : Growth f 1) :
    Growth (fun k => ElementaryPower.powerCost (precision k) (f k)) 5 := by sorry

theorem workspace_growth : Growth workspace 5 := by sorry

theorem cost_growth : Growth perLabel 21 := by sorry

end FourierSchur.LinearOccupationRetained
end

/-! # E.1. Put all scratch wires between the Cartesian register and the label -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.LinearOccupationRetained
open Model Control NandCompiler GridFlagAux MPSControl

variable {n a t b : ℕ}

def flip (b a : ℕ) : Layout (a+b) (b+a) 0 :=
  (Equiv.sumEmpty _ _).trans ((flat b a).symm.trans (turn (flat a b)))

theorem pack_flip (r : Bits 0) (i : Bits b) (z : Bits a) :
    pack (flip b a) r (pack (flat b a) z i) = pack (flat a b) i z := by sorry

def layout (n t a b : ℕ) : Layout (n+(t+a)+b) (n+t+(b+a)) 0 :=
  promote (nest (flat (n+(t+a)) b) (promote (flat n (t+a)) (flat t a))) (flip b a)

theorem pack_layout (r : Bits 0) (x : Bits n) (y : Bits t) (i : Bits b) (z : Bits a) :
    pack (layout n t a b) r (pack (flat (n+t) (b+a)) (pack (flat b a) z i)
      (pack (flat n t) y x)) =
      pack (flat (n+(t+a)) b) i (pack (flat n (t+a)) (pack (flat t a) z y) x) := by sorry

theorem clean_at (v : Space n) (y : Bits t) (x : Bits n) :
    clean n t v (pack (flat n t) y x) = if y = zeros t then v x else 0 := by sorry

theorem loaded_coord (v : Bits b → Space n) (α : Space b) (i : Bits b) (x : Bits n) :
    loaded v α (pack (flat n b) i x) = α i * v i x := by sorry

theorem split_loaded (r : Bits 0) (v : Bits b → Space n) (α : Space b) :
    split (layout n t a b) (loaded (fun i => clean n (t+a) (v i)) α) r =
      loaded (fun j => clean n t (v ((splitBits (flat b a) j).2))) (clean b a α) := by sorry

theorem clean_zero (n t : ℕ) : clean n t (ket (zeros n)) = ket (zeros (n+t)) := by sorry

theorem split_start (r : Bits 0) (α : Space b) :
    split (layout n t a b) (start (n+(t+a)) α) r =
      start (n+t) (clean b a α) := by sorry

theorem tidy (A : Circuit (n+t+(b+a))) (v : Bits b → Space n) (δ : ℝ)
    (h : ∀ α : Space b, ‖run A (start (n+t) (clean b a α)) -
      loaded (fun j => clean n t (v ((splitBits (flat b a) j).2))) (clean b a α)‖ ≤ δ*‖α‖) :
    ∃ c : Circuit (n+(t+a)+b), c.length = A.length ∧
      ∀ α : Space b, ‖run c (start (n+(t+a)) α) -
        loaded (fun i => clean n (t+a) (v i)) α‖ ≤ δ*‖α‖ := by sorry

theorem loaded_ket (v : Bits b → Space n) (i : Bits b) :
    loaded v (ket i) = branch i (v i) := by sorry

end FourierSchur.LinearOccupationRetained
end

/-! # E.1. Coherent occupation preparation at linear cost in the dyadic cutoff -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Real
namespace FourierSchur.LinearOccupationRetained
open FourierSchur.Model FourierSchur.Control FourierSchur.BitCircuit FourierSchur.MPSControl
open FourierSchur.LinearOccupationOracle FourierSchur.LinearOccupationSampling
open FourierSchur.OccupationPreparation FourierSchur.OccupationSigned

theorem accuracy_eq (κ b : ℕ) :
    accuracy κ b = step κ * ((4*π+1)*(160+16*(κ:ℝ)*2^b*2^b)+80+16*κ*2^b*2^b) := by sorry

theorem dyadic (κ b : ℕ) (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    ∃ t, t ≤ workspace κ ∧ ∃ H : Circuit (2*κ+2*κ+t+(b+tableBits κ)),
      H.length ≤ 2^b*perLabel κ ∧ ∀ α : Space b,
      ‖run H (start (2*κ+2*κ+t) (clean b (tableBits κ) α)) -
        loaded (fun j => clean (2*κ+2*κ) t (signedFamily κ b
        ((splitBits (flat b (tableBits κ)) j).2))) (clean b (tableBits κ) α)‖ ≤
        accuracy κ b * ‖α‖ := by sorry

end FourierSchur.LinearOccupationRetained
end

/-! # E.1. A retained label and clean scratch registers, including spectators -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.LinearOccupationRetained
open Model Control MPSControl OccupationSigned OccupationPreparation
open LinearOccupationOracle
open GridFlagAux (branch)
open ExactThree (ket zeroBits ket_norm)

theorem contractive (κ b : ℕ) (hκ : 2 ≤ κ) (i : Bits b) : ‖signedFamily κ b i‖ ≤ 1 := by sorry

theorem coherent (κ b : ℕ) (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    ∃ t, t ≤ workspace κ+tableBits κ ∧ ∃ c : Circuit (2*κ+2*κ+t+b),
      c.length ≤ 2^b*perLabel κ ∧
      ∀ α : Space b, ‖run c (start (2*κ+2*κ+t) α) -
        loaded (fun i => clean (2*κ+2*κ) t (signedFamily κ b i)) α‖ ≤ accuracy κ b*‖α‖ := by sorry

theorem basis (κ b : ℕ) (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    ∃ t, t ≤ workspace κ+tableBits κ ∧ ∃ c : Circuit (2*κ+2*κ+t+b),
      c.length ≤ 2^b*perLabel κ ∧ ∀ i : Bits b,
        ‖run c (branch i (ket (zeroBits (2*κ+2*κ+t)))) -
          branch i (clean (2*κ+2*κ) t (signedFamily κ b i))‖ ≤ accuracy κ b := by sorry

theorem cost (κ b : ℕ) :
    2^b*perLabel κ ≤ 2^b*(perLabel 1 * (κ+1)^21) := by sorry

theorem scratch (κ : ℕ) :
    workspace κ+tableBits κ ≤ (workspace 1+tableBits 1)*(κ+1)^5 := by sorry

end FourierSchur.LinearOccupationRetained
end

end

-- Small Reflection Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Amplification with a gate list on the main register. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace FourierSchur.SmallReflection
open Model SmallAmplify SmallBatch
variable {n b s d t p : ℕ} {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {X Y : E →ₗᵢ[ℂ] Space n} {f q : Bits n → Bool}

theorem direct (c : Circuit n) (hX : Range X f) (hY : Range Y q)
    (hf : Realizes f b d) (hq : Realizes q t s)
    (hd : 0 ≤ δ) (hp : 1 ≤ p) (hu : Accuracy (run c) X Y p δ) {G : ℕ} (hc : c.length ≤ G) :
    let r := 1 + max b t
    ∃ C : Circuit (n+r), C.length ≤ (2*p+1)*G + p*((2*s+1)+(2*d+1)) ∧
      (∀ x, ‖run C (clean _ r (X x)) - clean _ r (Y x)‖ ≤ 8*p*δ*‖x‖) ∧
      (∀ x, ‖run (dagger C) (clean _ r (Y x)) - clean _ r (X x)‖ ≤ 8*p*δ*‖x‖) := by sorry

end FourierSchur.SmallReflection

end
end

-- Schur Wiring Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. Rewriting the length and inactive records of the Fourier input -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open FisherParallel (Raw)
open Tableaux (Word)
open LabelConversion (Packed)
open CosetPad (perm perm_lt perm_ge)
open scoped Classical

variable {n d : ℕ}

abbrev FrameKey (n d : ℕ) := Σ k : Fin (n+1), Word n (d+n) × Coset.Perm k.val
abbrev Series (n : ℕ) := Fin (n*4+1) → Fin (n+1)
abbrev Payload (n : ℕ) := Packed (n*4+1) (Raw (bits (n+1)))
abbrev Port (n d : ℕ) := Fin (n+1) × Word n (d+n) × Payload n

def packet (u : Series n) : Payload n := ⟨fun i => field (u i)⟩

theorem packet_code (u : Series n) : code (packet u) = FourierCode.pack n _ u := by sorry

def entries (w : Images n) : Series n := FourierCode.fields (FourierCode.images w)

def expanded (v : FrameKey n d) : Images n :=
  ⟨Fin.last n,perm (Nat.le_of_lt_succ v.1.isLt) v.2.2⟩

def reduced (v : FrameKey n d) : Images n := ⟨v.1,v.2.2⟩

def port (F : FrameKey n d → Images n) (v : FrameKey n d) : Port n d :=
  (v.1,v.2.1,packet (entries (F v)))

theorem port_code (F : FrameKey n d → Images n) (v : FrameKey n d) :
    code (port F v) = join (code v.1) (join (code v.2.1) ((FourierCode.code n).input (F v))) := by sorry

def addr (i : Fin n) (q : Fin 4) : Fin (n*4+1) := (finProdFinEquiv (i,q)).succ

theorem same_entry (v : FrameKey n d) (i : Fin n) (q : Fin 4) (h : i.val < v.1.val) :
    (entries (expanded v) (addr i q)).val = (entries (reduced v) (addr i q)).val := by sorry

theorem fixed_entry (v : FrameKey n d) (i : Fin n) (q : Fin 4) (h : v.1.val ≤ i.val) :
    (entries (expanded v) (addr i q)).val = (if q = 0 then i.castSucc else (0 : Fin (n+1))).val := by sorry

theorem zero_entry (v : FrameKey n d) (i : Fin n) (q : Fin 4) (h : v.1.val ≤ i.val) :
    (entries (reduced v) (addr i q)).val = 0 := by sorry

theorem field_id (r : ℕ) : HasCost (fun x : Fin r => field x) 0 := by sorry

theorem read_entry (F : FrameKey n d → Images n) (j : Fin (n*4+1)) :
    From (port F) (fun v => field (entries (F v) j)) 0 := by sorry

def frameCost (n : ℕ) := (n*4+1)*recordCost n (bits (n+1))

theorem write_port (F G : FrameKey n d → Images n)
    (h0 : From (port F) (fun v => field (entries (G v) 0)) 2)
    (hl : ∀ (v : FrameKey n d) (i : Fin n) (q : Fin 4), i.val < v.1.val →
      (entries (F v) (addr i q)).val = (entries (G v) (addr i q)).val)
    (hh : ∀ (i : Fin n) (q : Fin 4), ∃ z : Fin (n+1), ∀ v : FrameKey n d, v.1.val ≤ i.val →
      z.val = (entries (G v) (addr i q)).val) :
    From (port F) (port G) (frameCost n) := by sorry

theorem reduce_port (n d : ℕ) :
    From (port (expanded (n:=n) (d:=d))) (port reduced) (frameCost n) := by sorry

theorem expand_port (n d : ℕ) :
    From (port (reduced (n:=n) (d:=d))) (port expanded) (frameCost n) := by sorry

theorem port_width (n d : ℕ) :
    width (Port n d) = bits (n+1) + (n*bits (d+n) + (n*4+1)*bits (n+1)) := by sorry

theorem port_bound (n d : ℕ) (hn : 2 ≤ n) :
    width (Port n d) ≤ 7*overhead n d ∧ frameCost n ≤ 45*overhead n d := by sorry

theorem reframe (n d : ℕ) (hn : 2 ≤ n) :
    Reach (fun v : FrameKey n d => ket (join (code v.1)
      (join (code v.2.1) ((FourierCode.code n).input (expanded v)))))
      (fun v => ket (variableFrame v.1 v.2.1 v.2.2)) (90000*overhead n d) := by sorry

end FourierSchur.SchurFront

end
end

-- Schur Wiring Setup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. Inserting and removing the distinct suffix letters -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler BitCircuit RoutingCircuit GateBounds
open FisherParallel (Raw)
open Tableaux (Word)
open CosetPad (pad pad_ge pad_lt)
open scoped Classical

variable {n d : ℕ}

def zerosRow (hd : 2 ≤ d) (v : VarWord n d) := row v.1 (zeroWord hd v.1 v.2)

def tailRow (v : VarWord n d) := row v.1 (pad (Nat.le_of_lt_succ v.1.isLt) v.2)

theorem before_cut (hd : 2 ≤ d) (v : VarWord n d) (i : Fin n) (hi : i.val < v.1.val) :
    (zeroWord hd v.1 v.2 i).val = (pad (Nat.le_of_lt_succ v.1.isLt) v.2 i).val := by sorry

theorem write_rows {X : Type} {e : ℕ} (k : X → Fin (n+1))
    (src : X → Word n d) (dst : X → Word n e) (z : Word n e)
    (hl : ∀ x (i : Fin n), i.val < (k x).val → (src x i).val = (dst x i).val)
    (hh : ∀ x (i : Fin n), (k x).val ≤ i.val → (z i).val = (dst x i).val) :
    From (fun x => row (k x) (src x)) (fun x => row (k x) (dst x))
      (n*recordCost n (bits e)) := by sorry

theorem insert_tail (n d : ℕ) (hd : 2 ≤ d) :
    From (zerosRow (n:=n) hd) tailRow (n*recordCost n (bits (d+n))) := by sorry

theorem erase_tail (n d : ℕ) (hd : 2 ≤ d) :
    From (tailRow (n:=n) (d:=d)) (zerosRow hd) (n*recordCost n (bits d)) := by sorry

theorem padded_reach (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reach (fun v : VarWord n d => ket (variableWord hd v.1 v.2))
      (fun v => ket (join (code v.1) (code (pad (Nat.le_of_lt_succ v.1.isLt) v.2))))
      (9000 * overhead n d) := by sorry

theorem setup (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reach (fun v : VarWord n d => ket (variableWord hd v.1 v.2))
      (fun v => ket (join (code v.1)
        ((SchurCode.code n (d+n)).input (pad (Nat.le_of_lt_succ v.1.isLt) v.2))))
      (10000 * overhead n d) := by sorry

end FourierSchur.SchurFront

end
end

-- Tensor Pair Wire
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Reversible conversion between paired and single symbols -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit NandCompiler
open GateBounds (bits)
variable {l a : ℕ}

theorem pair (l a : ℕ) (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun p : (Fin l → Fin (a+1)) × (Fin l → Fin a) => ket (code p))
      (fun p => ket (code (fun i => finProdFinEquiv (p.1 i,p.2 i))))
      (1000000000000 * a^2 * (Nat.clog 2 a + 1)^3) := by sorry

theorem unpair (l a : ℕ) (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun p : (Fin l → Fin (a+1)) × (Fin l → Fin a) =>
      ket (code (fun i => finProdFinEquiv (p.1 i,p.2 i)))) (fun p => ket (code p))
      (1000000000000 * a^2 * (Nat.clog 2 a + 1)^3) := by sorry

end FourierSchur.TensorPairWire

end
end

-- Row Recursion Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compose concrete circuits when a width projection is present only
in the proof. A single circuit and its adjoint are compared to the same
two reference states, with a common input-dependent error budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical
namespace FourierSchur.RowRecursion
open Model NandCompiler RectShift
variable {X : Type} {n m l k : ℕ} {G H δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space l} {weight : X → ℝ}

def Step (weight : X → ℝ) (x : X → Space n) (y : X → Space m) (G δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, (c.length : ℝ) ≤ G ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ * weight i

theorem Step.both (s : Step weight x y G δ) :
    ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, (c.length : ℝ) ≤ G ∧
      ((dagger c).length : ℝ) ≤ G ∧ ∀ i,
      ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ * weight i ∧
      ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ * weight i := by sorry

theorem Step.trans (s : Step weight x y G δ) (q : Step weight y z H ε) :
    Step weight x z (G+H) (δ+ε) := by sorry

theorem Step.of_reach (s : Reach x y k) : Step weight x y k 0 := by sorry

theorem Step.of_move (s : Move x y G δ) (hn : ∀ i, ‖x i‖ = weight i) :
    Step weight x y G δ := by sorry

theorem Step.of_norm {u : X → Space n} (he : ∀ i, ‖x i - u i‖ ≤ δ * weight i) :
    Step weight x u 0 δ := by sorry

end FourierSchur.RowRecursion

end
end

-- Tensor Call Sandwich
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Figure 4. Executing exactly the same encoding circuit backwards -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open Model

variable {n m N : ℕ} {B C δ ε : ℝ}

theorem sandwich_error (p q : Circuit N) (x x' y y' : Space N)
    (hx : ‖run p x - x'‖ ≤ δ) (hy : ‖run p y - y'‖ ≤ δ)
    (h : ‖run q x' - y'‖ ≤ ε) :
    ‖run (p ++ q ++ dagger p) x - y‖ ≤ 2*δ+ε := by sorry

theorem sandwich {J : Type} (c : Circuit N) (hx : n ≤ N) (hy : m ≤ N)
    (x y : J → Space n) (x' y' : J → Space m) (hc : (c.length:ℝ) ≤ B)
    (h : ∀ i, ‖run c (ReachPad hx (x i)) - ReachPad hy (x' i)‖ ≤ δ)
    (h' : ∀ i, ‖run c (ReachPad hx (y i)) - ReachPad hy (y' i)‖ ≤ δ)
    (mid : Routed x' y' C ε) : RoutedBoth x y (2*B+C) (2*δ+ε) := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Call Single
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. The inverse coherent Schur circuit on a single, unnormalized length -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler BitCircuit
open Tableaux (Word SchurLabel)
open SchurFront (VariableInput variableSource variableWord)
open SlotBlocks (S)
open scoped Classical
variable {l a N : ℕ} {δ : ℝ}

abbrev InputWidth (l a : ℕ) := width (Fin (l+1)) + CosetCode.n l a
abbrev LabelWidth (l a : ℕ) := width (SchurTrim.Layout l a)

def single (k : Fin (l+1)) (x : Word k.val a → ℂ) :
    ∀ j : Fin (l+1), Word j.val a → ℂ := Pi.single k x

def fixedSrc (ha : 2 ≤ a) (k : Fin (l+1)) (x : Word k.val a → ℂ) : Space (InputWidth l a) :=
  ∑ z, x z • ket (variableWord ha k z)

theorem single_norm (k : Fin (l+1)) (x : Word k.val a → ℂ) :
    (∑ j, ∑ z, ‖single k x j z‖^2) = ∑ z, ‖x z‖^2 := by sorry

theorem single_src (ha : 2 ≤ a) (k : Fin (l+1)) (x : Word k.val a → ℂ)
    (h : ∑ j, ∑ z, ‖single k x j z‖^2 = 1) :
    variableSource ha ⟨single k x,h⟩ = fixedSrc ha k x := by sorry

theorem fixed_src_smul (ha : 2 ≤ a) (k : Fin (l+1)) (x : Word k.val a → ℂ) (z : ℂ) :
    fixedSrc ha k (z • x) = z • fixedSrc ha k x := by sorry

variable [NeZero l] [NeZero a]

def fixedDst (k : Fin (l+1)) (x : Word k.val a → ℂ) : Space (LabelWidth l a) :=
  ∑ z : SchurLabel k.val a, S k.val a x z •
    ket (code (SchurTrim.out (n:=l) ⟨k,z⟩))

def tableauState (x : VariableInput l a) : Space (LabelWidth l a) :=
  ∑ k, fixedDst k (x.val k)

theorem single_dst (k : Fin (l+1)) (x : Word k.val a → ℂ)
    (h : ∑ j, ∑ z, ‖single k x j z‖^2 = 1) :
    tableauState (⟨single k x,h⟩ : VariableInput l a) = fixedDst k x := by sorry

theorem fixed_dst_smul (k : Fin (l+1)) (x : Word k.val a → ℂ) (z : ℂ) :
    fixedDst k (z • x) = z • fixedDst k x := by sorry

theorem inverse_fixed (ha : 2 ≤ a) (c : Circuit N) (hi : InputWidth l a ≤ N)
    (ho : LabelWidth l a ≤ N)
    (he : ∀ x : VariableInput l a,
      ‖run c (ReachPad ho (tableauState x)) - ReachPad hi (variableSource ha x)‖ ≤ δ)
    (k : Fin (l+1)) (x : Word k.val a → ℂ) :
    ‖run c (ReachPad ho (fixedDst k x)) - ReachPad hi (fixedSrc ha k x)‖ ≤
      δ*‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Word k.val a))‖ := by sorry

end FourierSchur.TensorCall

end
end

-- Count Array
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Coherent count erasure for an arbitrary finite set of occupation
arrays. Work and error are linear in the number of coordinates, apart
from the one-coordinate readout error. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace FourierSchur.CountArray
open Model Control GridFlagAux GridTensorCore BitCircuit
open OccupationSigned OccupationPreparation CountParallel
open ExactThree (ket zeroBits)
open Finset
open scoped Classical

variable {n b κ m : ℕ} {X : Type}

theorem branch_bound (S : Finset X) (f : X → Bits b) (hf : Function.Injective f)
    (v : X → Space n) (hv : ∀ x, ‖v x‖ ≤ 1) (α : X → ℂ) :
    ‖∑ x ∈ S, α x • branch (f x) (v x)‖ ≤ Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

theorem lower (hκ : 2 ≤ κ) (h : 40*step κ^2*(2:ℝ)^b ≤ 1/2) (i : Bits b) :
    1/2 ≤ ‖signedFamily κ b i‖ := by sorry

abbrev Labels (m b : ℕ) := Fin m → BitVec b
abbrev axis (κ : ℕ) := 2*κ+2*κ
abbrev dim (m κ : ℕ) := width (Labels m (axis κ))
abbrev controls (m b : ℕ) := width (Labels m b)

def output (κ : ℕ) (x : Labels m b) :=
  GridTensor.tensor (fun i => signedFamily κ b (code (x i)))

abbrev ancilla (m κ : ℕ) := ∑ _i : Fin m, CountReadout.scratch κ
def charge (m κ b : ℕ) := m*CountReadout.cost κ b
def error (m κ b : ℕ) := 2*(m:ℝ)*factor b (CountReadout.accuracy κ b)

abbrev aux (m t : ℕ) := ∑ _i : Fin m, t
abbrev span (m n : ℕ) := width (Labels m n)

def grid (ψ : Bits b → Space n) (x : Labels m b) :=
  GridTensor.tensor (fun i => ψ (code (x i)))

theorem array {t B : ℕ} {δ : ℝ} (ψ : Bits b → Space n)
    (hl : ∀ i, 1/2 ≤ ‖ψ i‖) (hu : ∀ i, ‖ψ i‖ ≤ 1)
    (c : Circuit (n+t+b)) (hc : c.length ≤ B)
    (h : ∀ i, ‖run c (branch i (clean n t (ψ i))) - branch (zeroBits b) (clean n t (ψ i))‖ ≤ δ)
    (hsmall : 2*(m:ℝ)*factor b δ ≤ 1) (S : Finset (Labels m b)) :
    ∃ D : Circuit (span m n+aux m t+controls m b), D.length ≤ m*B ∧
      ∀ α : Labels m b → ℂ, ‖run D (∑ x ∈ S, α x • branch (code x)
        (clean (span m n) (aux m t) (grid ψ x))) -
          ∑ x ∈ S, α x • branch (zeroBits (controls m b))
            (clean (span m n) (aux m t) (grid ψ x))‖ ≤
        2*(m:ℝ)*factor b δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

theorem erase (hκ : 2 ≤ κ) (h₀ : 40*step κ^2*(2:ℝ)^b ≤ 1/2)
    (hsmall : error m κ b ≤ 1) (S : Finset (Labels m b)) :
    ∃ D : Circuit (dim m κ+ancilla m κ+controls m b), D.length ≤ charge m κ b ∧
      ∀ α : Labels m b → ℂ, ‖run D (∑ x ∈ S, α x • branch (code x)
        (clean (dim m κ) (ancilla m κ) (output κ x))) -
          ∑ x ∈ S, α x • branch (zeroBits (controls m b))
            (clean (dim m κ) (ancilla m κ) (output κ x))‖ ≤
        error m κ b * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

end FourierSchur.CountArray

end
end

-- C Two Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm C.1 with the implemented fixed-point arithmetic

All statements here include the exact Boolean costs of the two sweeps.
The only input cost in the modular version is the cost of building the
five stored blocks at each site. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
noncomputable section
namespace FourierSchur.CTwoAssemble
open CTwoSystem CTwoBase CTwoComplexity COneLaw BitCircuit RoutingCircuit
open CBuildBase (Lane)
variable {m n L : ℕ} {I : Type} [Encoding I]

abbrev Kernel (L : ℕ) := CTwoRound.kernel (Lane L) (precision L)

theorem algorithm {input : Lists m n → I} (hN : 32*n ≤ 2^L)
    (T : Lists m n → Data m (Lane L) (precision L)) (a b : Lane L)
    {s : ℕ} (hT : From input T (m*s))
    (hc : ∀ x : Lists m n, Stable (band (T x)) L ∧
      ∀ p i, |output (band (T x)) p i a b - COneLaw.cond x (2^L) p i| ≤ 1/((2:ℝ)^L)^20) :
    CTwoResult input (fun x => COneLaw.cond x (2^L)) L (s+budget.eval L) := by sorry

end FourierSchur.CTwoAssemble

end
end

-- C Build Lists Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Signs, boundary flags and ticks for every occupied list. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildLists
open COneLaw CBuildBase CFourKernel CFourSlots CFourCoeff CBuildScan
variable {m n L : ℕ}

variable (s : Lists m n)

def sites (hN : 32*n ≤ 2^L) (k : Fin s.count) : Sites (s.len k) L :=
  from_int (s.mono k) (s.bound k)
    ((s.positive k).trans_le ((s.len_le k).trans s.le)) ((s.len_le k).trans s.le) hN

theorem sites_nodes (hN : 32*n ≤ 2^L) (k : Fin s.count) :
    (sites s hN k).x = s.nodes k := by sorry

def encoded (L : ℕ) : RawInput m L :=
  fun i =>
    (fun b => BitVec.ofNat _ (if b then ((n:ℤ)+s.coord i).toNat else ((n:ℤ)-s.coord i).toNat),
     fun b => decide (0 < rank b (s.ix.symm i).2))

theorem encoded_flag (L : ℕ) (k : Fin s.count) (i : Fin (s.len k)) (b : Bool) :
    (encoded s L (s.ix ⟨k,i⟩)).2 b = decide (0 < rank b i) := by sorry

theorem encoded_tick (hN : 32*n ≤ 2^L) (k : Fin s.count) (i : Fin (s.len k)) (b : Bool) :
    ((encoded s L (s.ix ⟨k,i⟩)).1 b).toNat = (sites s hN k).tick b i := by sorry

theorem encoded_powers (hN : 32*n ≤ 2^L) (k : Fin s.count) (i : Fin (s.len k))
    (b : Bool) (a : Deg L) :
    ((CBuildPower.site L ((encoded s L (s.ix ⟨k,i⟩)).1 b)).2 a).toNat =
      (sites s hN k).tick b i ^ a.val := by sorry

theorem rank_prev (b : Bool) (i : Fin m) (h : rank b i ≠ 0) :
    ∃ j : Fin m, rank b i = rank b j + 1 := by sorry

def previous (b : Bool) (i : Fin m) : Fin m :=
  if h : rank b i ≠ 0 then (rank_prev b i h).choose else i

theorem previous_of {b : Bool} {i j : Fin m} (h : rank b i = rank b j + 1) :
    previous b i = j := by sorry

theorem link (k : Fin s.count) (b : Bool) {i j : Fin (s.len k)}
    (h : rank b i = rank b j + 1) :
    rank b (s.ix ⟨k,i⟩) = rank b (s.ix ⟨k,j⟩) + 1 := by sorry

end FourierSchur.CBuildLists

end
end

-- C Build Power Args
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Identification of the arguments read from the live slots -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildPower

open FourierSchur.Interpolation FourierSchur.CBuildBase FourierSchur.CBuildFixed
open FourierSchur.CFourKernel FourierSchur.CFourNumeric FourierSchur.CFourCoeff
open FourierSchur.CFourSlots FourierSchur.CBuildScan
open FourierSchur.ElementaryFixed (val val_ofNatWord val_add val_sub ofNatWord)

variable {L m : ℕ} {A : Sites m L} {b : Bool} {i : Fin m}
  {q : SlotState L} {z : SiteInfo L} {s : Code L}

theorem bottom_eq (h : Good A b i q) (hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) :
    val (bottom L s (z,q)) = lower A b i (rep A b i s) := by sorry

theorem args_lower (c : Bool) (h : Good A b i q) (hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) :
    val (evalArgs L c b s (z,q)).1 = lower A b i (rep A b i s) := by sorry

theorem tick_bound (h : 1 ≤ L) (u : Tick L) :
    |val (ofNatWord (p L) u)| ≤ 2^(p L) := by sorry

theorem gap_eq (δ : Scalar L) (r : ℝ) (he : val δ = r * signed 1 b) (hr : |r| ≤ 1/2)
    (h : Good A b i q) (hz : z.1.toNat = A.tick b i) (hs : s ≠ none)
    (hl : (q s).1 = true) :
    val (args L δ s (z,q)).2.1 = gap A b i (rep A b i s) r := by sorry

theorem args_gap (c : Bool) (h : Good A b i q) (hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) :
    val (evalArgs L c b s (z,q)).2.1 = gap A b i (rep A b i s) (scale L c) := by sorry

theorem zero_gap (h : Good A b i q) (hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) :
    val (evalZero L b s (z,q)).2.1 = gap A b i (rep A b i s) 0 := by sorry

theorem args_unit (c : Bool) (h : Good A b i q) (_hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) (a : Deg L) :
    val ((evalArgs L c b s (z,q)).2.2 a) = CFourLog.unit A i (b,s) a.val := by sorry

theorem args_empty (c b : Bool) (s : Code L) (z : SiteInfo L) (q : SlotState L)
    (h : s = none ∨ (q s).1 = false) (a : Deg L) :
    val ((evalArgs L c b s (z,q)).2.2 a) = 0 := by sorry

end FourierSchur.CBuildPower

end
end

-- C Build Power Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Bit costs for providing the power, moment and geometry registers -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.CBuildPower
open FourierSchur.BitCircuit FourierSchur.CBuildBase FourierSchur.CBuildFixed
open FourierSchur.CFourNumeric FourierSchur.CFourCoeff
open FourierSchur.CFourSlots (Code)
open FourierSchur.ElementaryFixed (W cost ofNatWord add_cost sub_cost)

/-- Each power uses a chain of multiplications modulo the output word length. -/
theorem power_cost (n w a : ℕ) :
    HasCost (fun t : BitVec n => BitVec.ofNat w (t.toNat ^ a))
      (2+a*(w*2+16*(w+1)^3)) := by sorry

def siteCost (L : ℕ) :=
  let w := 500*L^2+2
  (degree L+1)*(2 + degree L*(w*2+16*(w+1)^3))

theorem site_raw (L : ℕ) : HasCost (site L) (siteCost L) := by sorry

theorem natural_cost (r n : ℕ) :
    HasCost (fun x : BitVec n => ofNatWord r x) (cost r) := by sorry

theorem tick_cost (L : ℕ) : HasCost (fun x : Input L => x.1.1) 0 := by sorry

theorem entry_cost (L : ℕ) (s : Code L) : HasCost (fun x : Input L => x.2 s) 0 := by sorry

theorem witness_cost (L : ℕ) (s : Code L) :
    HasCost (fun x : Input L => (x.2 s).2.1) 0 := by sorry

def bottomCost (L : ℕ) := CBuildCell.baseCost L + cost (p L)

theorem bottom_cost (L : ℕ) (s : Code L) : HasCost (bottom L s) (bottomCost L) := by sorry

def unitCost (L : ℕ) := cost (p L) + 2 + (2*p L+4)*3

theorem unit_cost (L : ℕ) (s : Code L) (a : Deg L) :
    HasCost (fun x : Input L => units L s x a) (unitCost L) := by sorry

def gapCost (L : ℕ) :=
  ((cost (p L)+2+cost (p L))+bottomCost L)+cost (p L)

theorem gap_cost (L : ℕ) (δ : Scalar L) (s : Code L) :
    HasCost (fun x : Input L => (args L δ s x).2.1) (gapCost L) := by sorry

def argsCost (L : ℕ) := bottomCost L+(gapCost L+(degree L+1)*unitCost L)

theorem args_cost (L : ℕ) (δ : Scalar L) (s : Code L) :
    HasCost (args L δ s) (argsCost L) := by sorry

end FourierSchur.CBuildPower

end
end

-- C Build Scan Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Circuit costs of selecting representatives and accumulating power sums -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourSlots CFourCoeff CFourNumeric BitCircuit Finset
open scoped Classical

variable {L c : ℕ}

theorem tile_cost (L : ℕ) : HasCost (tile L) (CBuildCell.budget.eval L) := by sorry

theorem site_cost (L : ℕ) : HasCost (fun x : Input L => x.2.1) 0 := by sorry

theorem old_cost (s : Code L) : HasCost (fun x : Input L => x.1 s) 0 := by sorry

theorem data_cost (s : Code L) : HasCost (fun x : Input L => (x.1 s).2) 0 := by sorry

theorem tick_cost (s : Code L) : HasCost (fun x : Input L => (x.1 s).2.1) 0 := by sorry

theorem old_power_cost (s : Code L) (a : Deg L) :
    HasCost (fun x : Input L => (x.1 s).2.2 a) 0 := by sorry

theorem route_slot_cost (h : HasCost (tile L) c) (s : Code L) :
    HasCost (fun x => route L x s) c := by sorry

theorem hit_cost (h : HasCost (tile L) c) (t s : Code L) :
    HasCost (fun x => hit L x t s) (c+1) := by sorry

theorem pick_cost (h : HasCost (tile L) c) (t : Code L) (l : List (Code L)) :
    HasCost (fun x => pick L x t l) (2 + l.length * (c+1+2+(1+(L+2))*3)) := by sorry

theorem term_cost (h : HasCost (tile L) c) (t : Code L) (a : Deg L) (s : Code L) :
    HasCost (fun x : Input L => if hit L x t s then (x.1 s).2.2 a else 0)
      (c+1+2+(500*L^2+2)*3) := by sorry

theorem sum_cost {I A : Type} [Encoding A] {w : ℕ} (f : I → A → BitVec w)
    (h : ∀ i, HasCost (f i) c) (S : Finset I) :
    HasCost (fun x => ∑ i ∈ S, f i x) (2+S.card*(c+8*(w+1)^2)) := by sorry

def sumPrice {R : Type*} [CommSemiring R] (L c : R) : R :=
  2 + ((L+1)*3+1) * (c+1+2+(500*L^2+2)*3+8*((500*L^2+2)+1)^2)

def pickPrice {R : Type*} [CommSemiring R] (L c : R) : R :=
  2 + ((L+1)*3+1) * (c+1+2+(1+(L+2))*3)

theorem code_card (L : ℕ) : Fintype.card (Code L) = (L+1)*3+1 := by sorry

theorem total_cost (h : HasCost (tile L) c) (t : Code L) (a : Deg L) :
    HasCost (fun x => total L x t a) (sumPrice L c) := by sorry

theorem pick_all_cost (h : HasCost (tile L) c) (t : Code L) :
    HasCost (fun x => pick L x t univ.toList) (pickPrice L c) := by sorry

end FourierSchur.CBuildScan

end
end

-- C Build Scan Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Merging directional cells and their moments in fixed-width registers -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff Finset
open scoped Classical

variable {m L : ℕ} {A : Sites m L} {b : Bool} {i j k : Fin m} {s t : Code L}
variable {q : SlotState L}

theorem prior (hij : rank b i = rank b j + 1) (ht : t ≠ none) :
    k ∈ bucket A b i t ↔ rank b k ≤ rank b j ∧ slot A b i k = t := by sorry

theorem reindex (z : SiteInfo L) (h : Good A b j q) (hij : rank b i = rank b j+1)
    (hz : z.1.toNat = A.tick b i) (ht : t ≠ none) (f : Fin m → ℕ) :
    (∑ s, if hit L (q,z) t s then ∑ k ∈ bucket A b j s, f k else 0) =
      ∑ k ∈ bucket A b i t, f k := by sorry

theorem total_eq (z : SiteInfo L) (h : Good A b j q) (hij : rank b i = rank b j+1)
    (hz : z.1.toNat = A.tick b i) (ht : t ≠ none) (a : Deg L) :
    (total L (q,z) t a).toNat = ∑ k ∈ bucket A b i t, A.tick b k ^ a.val := by sorry

theorem step_slot (z : SiteInfo L) (h : Good A b j q) (hij : rank b i = rank b j+1)
    (hz : z.1.toNat = A.tick b i) (t : Code L) :
    ((step L (q,z) t).1 = true ↔ (bucket A b i t).Nonempty) ∧
    ∃ k, rank b k ≤ rank b i ∧ A.tick b k = (step L (q,z) t).2.1.toNat ∧
      (if (step L (q,z) t).1 then slot A b i k = t else k = i) := by sorry

theorem step_good (z : SiteInfo L) (h : Good A b j q) (hij : rank b i = rank b j+1)
    (hz : z.1.toNat = A.tick b i) (hp : ∀ a, (z.2 a).toNat = A.tick b i ^ a.val) :
    Good A b i (step L (q,z)) := by sorry

end FourierSchur.CBuildScan

end
end

-- C Build Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. A grouped row of coefficients from its approximate logarithm

A single exponential is shared between the diagonal and all coefficients
of one bucket. Both the input and output fixed-point words have quadratic
width in the precision parameter L. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildFixed
open BitCircuit ElementaryFixed CFourKernel
open CFourNumeric (degree scale logSum)
open CFourCoeff (Deg)
open Interpolation (signed)

def row (L : ℕ) (x : rawInput L) : Word L × (Deg L → Word L) :=
  let y := diagonal L x.1
  (y, fun a => raw L a (y,x.2))

def rowBudget : Polynomial ℕ := (Polynomial.C 100 * Polynomial.X + 2) * budget

theorem row_cost (L : ℕ) : HasCost (row L) (rowBudget.eval L) := by sorry

theorem row_error {m L : ℕ} (A : Sites m L) (i : Fin m) (c b : Bool) {j : Fin m}
    (hj : rank b j < rank b i) (x : rawInput L)
    (hy : |val x.1 - logSum A i (scale L c)| ≤ ((2:ℝ)^(1000*L^2))⁻¹)
    (hs : val x.2.1 = scale L c * signed 1 b)
    (hl : val x.2.2.1 = lower A b i j)
    (hd : val x.2.2.2 = gap A b i j (scale L c)) :
    |val (row L x).1 - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ ∧
    ∀ a, |val ((row L x).2 a) - CFourCoeff.raw A i c b j a| ≤ ((2:ℝ)^(500*L^2))⁻¹ := by sorry

end FourierSchur.CBuildFixed

end
end
