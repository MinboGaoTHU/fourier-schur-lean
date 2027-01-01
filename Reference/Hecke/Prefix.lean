import Reference.RepresentationTheory.ExteriorRepresentation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Reference.RepresentationTheory.CharacterIsomorphism
import Reference.Foundations.RegisterBlocks
import Reference.RepresentationTheory.RowCut

-- Hecke Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! D.4. Weighted partial trace of the final occupied tensor factor.
The reversed generator order gives a normal form with at most one
interaction across the cut, allowing exact evaluation of this trace. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckePrefix
open Tableaux HeckeTensor Matrix Orthogonality.TypeA
variable {k d : ℕ} {t : ℝ}

def reduce (t : ℝ) (A : Mat (k+1) d) : Mat k d :=
  Matrix.of fun x y => ∑ i : Fin d, (((t⁻¹^2)^i.val:ℝ):ℂ) * A (Fin.snoc x i) (Fin.snoc y i)

def Extend (A : Mat (k+1) d) (P : Mat k d) : Prop :=
  ∀ (x y : Word k d) (i j : Fin d),
    A (Fin.snoc x i) (Fin.snoc y j) = if i = j then P x y else 0

theorem reduce_zero (t : ℝ) (k d : ℕ) : reduce t (0 : Mat (k+1) d) = 0 := by sorry

theorem reduce_add (t : ℝ) (A B : Mat (k+1) d) :
    reduce t (A + B) = reduce t A + reduce t B := by sorry

theorem reduce_smul (t : ℝ) (c : ℂ) (A : Mat (k+1) d) :
    reduce t (c • A) = c • reduce t A := by sorry

theorem product (A B : Mat (k+1) d) (x y : Word (k+1) d) :
    (A * B) x y = ∑ j : Fin d, ∑ z : Word k d, A x (Fin.snoc z j) * B (Fin.snoc z j) y := by sorry

theorem Extend.left {A : Mat (k+1) d} {P : Mat k d} (h : Extend A P)
    (B : Mat (k+1) d) (x y : Word k d) (i j : Fin d) :
    (A * B) (Fin.snoc x i) (Fin.snoc y j) =
      ∑ z, P x z * B (Fin.snoc z i) (Fin.snoc y j) := by sorry

theorem Extend.right {B : Mat (k+1) d} {Q : Mat k d} (h : Extend B Q)
    (A : Mat (k+1) d) (x y : Word k d) (i j : Fin d) :
    (A * B) (Fin.snoc x i) (Fin.snoc y j) =
      ∑ z, A (Fin.snoc x i) (Fin.snoc z j) * Q z y := by sorry

theorem extend_one (k d : ℕ) : Extend (1 : Mat (k+1) d) 1 := by sorry

theorem Extend.mul {A B : Mat (k+1) d} {P Q : Mat k d}
    (ha : Extend A P) (hb : Extend B Q) : Extend (A*B) (P*Q) := by sorry

theorem Extend.reduce_left {A : Mat (k+1) d} {P : Mat k d} (ha : Extend A P)
    (t : ℝ) (B : Mat (k+1) d) : reduce t (A * B) = P * reduce t B := by sorry

theorem Extend.reduce_right {B : Mat (k+1) d} {Q : Mat k d} (hb : Extend B Q)
    (t : ℝ) (A : Mat (k+1) d) : reduce t (A * B) = reduce t A * Q := by sorry

theorem exchange_snoc (x : Word k d) (i : Fin d) (a b : Fin k) :
    Hecke.exchange a.castSucc b.castSucc (Fin.snoc x i) =
      Fin.snoc (Hecke.exchange a b x) i := by sorry

theorem extend_family (t : ℝ) (k d u : ℕ) (hu : u+1 < k) :
    Extend (family t (k+1) d u) (family t k d u) := by sorry

theorem geometric (z : ℂ) (hz : z ≠ 0) (a : ℕ) :
    (z⁻¹^2)^a * z + (∑ i ∈ Finset.range a, (z⁻¹^2)^i * (z-z⁻¹)) = z := by sorry

theorem weighted_diagonal (z : ℂ) (hz : z ≠ 0) (a : Fin d) :
    (∑ i : Fin d, (z⁻¹^2)^i.val *
      ((if a = i then z else 0) + if i < a then z-z⁻¹ else 0)) = z := by sorry

theorem last_entry (t : ℝ) (a : Fin k) (ha : a.val + 1 = k)
    (x y : Word k d) (i : Fin d) :
    family t (k+1) d a.val (Fin.snoc x i) (Fin.snoc y i) =
      if x = y then
        (if x a = i then (t:ℂ) else 0) +
        (if i < x a then (t:ℂ)-(t:ℂ)⁻¹ else 0)
      else 0 := by sorry

theorem reduce_last (ht : 0 < t) (d : ℕ) (a : Fin k) (ha : a.val + 1 = k) :
    reduce t (family t (k+1) d a.val) = (t:ℂ) • (1 : Mat k d) := by sorry

def reverseGen (t : ℝ) (k d : ℕ) (i : ℕ) : Mat (k+1) d :=
  if i < k then family t (k+1) d (k-1-i) else 1

theorem reverse_relations (ht : 0 < t) (k d : ℕ) :
    HeckeReduction.Relations (k+1) ((t-t⁻¹:ℝ):ℂ) (reverseGen t k d) := by sorry

theorem lift_adjoin (ht : 0 < t) (d : ℕ) (A : Blocks (k+1)) :
    HeckeCharacter.lift (k+1) d t A ∈ Algebra.adjoin ℂ (Set.range (reverseGen t k d)) := by sorry

theorem extend_tail (ht : 0 < t) (d : ℕ) {w : List ℕ} (hw : Allowed (k+1) 1 w) :
    ∃ B : Blocks k, Extend (eval (reverseGen t k d) w) (HeckeCharacter.lift k d t B) := by sorry

theorem move_first {M : Type} [Monoid M] (s : ℕ → M) (n : ℕ) :
    move s 0 (n+1) = move s 1 (n+1) * s 0 := by sorry

theorem reduce_one (t : ℝ) (k d : ℕ) :
    reduce t (1 : Mat (k+1) d) =
      (∑ i : Fin d, (((t⁻¹^2)^i.val:ℝ):ℂ)) • (1 : Mat k d) := by sorry

theorem reduce_word (ht : 0 < t) (d : ℕ) {w : List ℕ} (hw : HeckeReduction.Reduced (k+1) 0 w) :
    ∃ B : Blocks k, reduce t (eval (reverseGen t k d) w) = HeckeCharacter.lift k d t B := by sorry

/-- Weighted partial trace of the last tensor factor preserves the represented
Hecke algebra, with no invertibility or height hypotheses on the input. -/
theorem reduce_mem (ht : 0 < t) (A : Blocks (k+1)) :
    ∃ B : Blocks k, reduce t (HeckeCharacter.lift (k+1) d t A) = HeckeCharacter.lift k d t B := by sorry

/-- The geometric alphabet weights, with letters indexed starting at zero. -/
def powers (t : ℝ) (i : Fin d) : ℂ := (((t⁻¹^2)^i.val:ℝ):ℂ)

/-- Ordinary partial trace, contracting the final tensor factor. -/
def traceLast (A : Mat (k+1) d) : Mat k d :=
  Matrix.of fun x y => ∑ i : Fin d, A (Fin.snoc x i) (Fin.snoc y i)

theorem traceLast_weight (t : ℝ) (A : Mat (k+1) d) :
    traceLast (D (k+1) (powers t) * A) = D k (powers t) * reduce t A := by sorry

/-- Trace out a suffix, retaining the first `k` positions. -/
def traceSuffix (k : ℕ) : (n : ℕ) → Mat (k+n) d → Mat k d
  | 0, A => A
  | n+1, A => traceSuffix k n (traceLast A)

/-- Prefix marginals of any operator in D^⊗m H_m again belong to the
weighted image of the Hecke algebra. -/
theorem traceSuffix_mem (ht : 0 < t) (k n : ℕ) (A : Blocks (k+n)) :
    ∃ B : Blocks k,
      traceSuffix k n (D (k+n) (powers t) * HeckeCharacter.lift (k+n) d t A) =
        D k (powers t) * HeckeCharacter.lift k d t B := by sorry

end FourierSchur.HeckePrefix

end
end

-- Hecke Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma D.3 and (5.6). The row type remembers both masks and retained
letters. The residual length is shared by the two words because all
amplitudes at unequal residual lengths vanish. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeSplit
open AlphabetMask HeckeEncoding HeckeExpansion Matrix
open HeckeTensor (Realization unit)
open HeckeCharacter (realization)

variable {k m a b d : ℕ} {t : ℝ}

theorem inject_single (C : Cut a b d) (u : Mask k a m) (y : Word m b) :
    Hecke.injectMask C.l C.r u.val (Pi.single y 1) =
      Pi.single (Hecke.fill C.l C.r u.val y) 1 := by sorry

theorem unsupported_zero (C : Cut a b d) (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (w : Pair k d) (hw : w ∉ Set.range (mergePair C)) (p : Labels k d) :
    W T t v w p = 0 := by sorry

def splitW (C : Cut a b d) (T : Realization k d) (t : ℝ) (v : Fin d → ℝ) :
    Matrix (Paired k a b) (Labels k d) ℂ :=
  (W T t v).submatrix (mergePair C) id

theorem split_iso (C : Cut a b d) (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) :
    (splitW C T t v)ᴴ * splitW C T t v = 1 := by sorry

theorem scaled_basis (T : Realization k b) (ht : 0 < t)
    (v : Fin b → ℝ) (hv : ∀ i, 0 < v i)
    (w : Fin b → ℂ) (u : ℂ) (hu : ∀ i, w i = u * (v i : ℂ))
    (F : (Word k b → ℂ) → Word k b → ℂ) (hF : Hecke.Span (t:ℂ) F) :
    ∃ c : Labels k b → ℂ, ∀ x : Pair k b,
      F (Hecke.weight w * Pi.single x.2 1) x.1 =
        ∑ p, W T t v x p * c p := by sorry

theorem column (C : Cut a b d) (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (w : Fin b → ℝ) (hw : ∀ i, 0 < w i)
    (u : ℂ) (hu : ∀ i, (v (C.r i):ℂ) = u * (w i:ℂ))
    (z : Tag k a) (R : Realization z.1.val b) (p : Labels k d) :
    ∃ c : Labels z.1.val b → ℂ, ∀ x : Pair z.1.val b,
      splitW C T t v ⟨z,x⟩ p = ∑ i, W R t w x i * c i := by sorry

abbrev Residual (k a b : ℕ) := Σ z : Tag k a, Labels z.1.val b

theorem factor (C : Cut a b d) (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (w : Fin b → ℝ) (hw : ∀ i, 0 < w i)
    (u : ℂ) (hu : ∀ i, (v (C.r i):ℂ) = u * (w i:ℂ))
    (R : ∀ n : ℕ, Realization n b) :
    ∃! U : Matrix (Residual k a b) (Labels k d) ℂ,
      blockDiagonal' (fun z : Tag k a => W (R z.1.val) t w) * U = splitW C T t v ∧
      Uᴴ * U = 1 := by sorry

end FourierSchur.HeckeSplit

end
end

-- Pieri Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Derived tensor action of the Schur block and the defining or dual letter. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PieriJoint
open Tableaux Casimir

variable {k d : ℕ} {s : Shape k}

def joint (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) (u : Fin d) :=
  Casimir.unit s i j (v u) +
    (if z = 1 then if u = i then v j else 0 else if u = j then -v i else 0)

end FourierSchur.PieriJoint

end
end

-- Residual Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Residual character traces

We compute traces against an arbitrary diagonal matrix of letter weights.
The coefficients in the Schur expansion isolate the residual central
projections, including off-diagonal input matrix units.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ResidualTrace
open Tableaux HeckeTensor HeckeCharacter Matrix
open AlphabetMask (Mask)
open HighestWeight (shapeWeight shapeWeight_antitone)
open Branching (schur)

variable {k m d : ℕ} {t : ℝ} {s : Shape k}

abbrev Good (k d : ℕ) := {s : Shape k // height s ≤ d}

theorem trace_unit (ht : 0 < t) (v : Fin d → ℂ) (P Q : SYT s) :
    (D k v * lift k d t (unit P Q)).trace = if P = Q then character s v else 0 := by sorry

theorem trace_all (ht : 0 < t) (v : Fin d → ℂ) (A : Blocks k) :
    (D k v * lift k d t A).trace =
      ∑ a : Good k d, (A a.val).trace * schur (shapeWeight a.val d) v := by sorry

/-- Central projection onto the residual partition with padded row lengths a. -/
def select (k : ℕ) (a : Fin d → ℕ) : Blocks k :=
  fun r => if shapeWeight r d = a then 1 else 0

theorem select_mul (a : Fin d → ℕ) (A : Blocks k) (r : Shape k) :
    (select k a * A) r = if shapeWeight r d = a then A r else 0 := by sorry

theorem select_idem (t : ℝ) (k : ℕ) (a : Fin d → ℕ) :
    IsIdempotentElem (lift k d t (select k a)) := by sorry

theorem select_star (ht : 0 < t) (k : ℕ) (a : Fin d → ℕ) :
    (lift k d t (select k a))ᴴ = lift k d t (select k a) := by sorry

theorem trace_select (ht : 0 < t) (v : Fin d → ℂ) (A : Blocks k) (a : Fin d → ℕ) :
    (D k v * (lift k d t (select k a) * lift k d t A)).trace =
      (∑ r : Good k d, if shapeWeight r.val d = a then (A r.val).trace else 0) * schur a v := by sorry

theorem schur_perm (s : Shape k) (hd : height s ≤ d) (v : Fin d → ℂ)
    (e : Equiv.Perm (Fin d)) :
    schur (shapeWeight s d) (v ∘ e) = schur (shapeWeight s d) v := by sorry

variable (C : AlphabetMask.Cut 1 d (d+1))

def order : Equiv.Perm (Fin (d+1)) :=
  Equiv.ofBijective (Fin.snoc C.r (C.l 0)) (Finite.surjective_iff_bijective.mp (by
    intro i
    rcases C.covers i with ⟨x,h⟩ | ⟨x,h⟩
    · exact ⟨Fin.last d, by simpa [Subsingleton.elim x 0] using h⟩
    · exact ⟨x.castSucc, by simpa using h⟩))

def placed (v : Fin d → ℂ) (z : ℂ) : Fin (d+1) → ℂ :=
  Fin.snoc v z ∘ (order C).symm

theorem placed_left (v : Fin d → ℂ) (z : ℂ) (i : Fin 1) : placed C v z (C.l i) = z := by sorry

theorem placed_right (v : Fin d → ℂ) (z : ℂ) : placed C v z ∘ C.r = v := by sorry

theorem placed_eq (v : Fin (d+1) → ℂ) : placed C (v ∘ C.r) (v (C.l 0)) = v := by sorry

theorem placed_schur (s : Shape k) (hd : height s ≤ d+1) (v : Fin d → ℂ) (z : ℂ) :
    schur (shapeWeight s (d+1)) (placed C v z) =
      ∑ a ∈ Branching.below (shapeWeight s (d+1)),
        Branching.stripWeight (shapeWeight s (d+1)) a z * schur a v := by sorry

abbrev Slot (k : ℕ) := Σ m : Fin (k+1), Mask k 1 m.val
abbrev Index (k d : ℕ) := Σ w : Slot k, Good w.1.val d

def compress (w : Slot k) (M : Mat k (d+1)) : Mat w.1.val d :=
  let f := Hecke.fill C.l C.r w.2.val
  M.submatrix f f

theorem compress_mem (ht : 0 < t) (A : Blocks k) (w : Slot k) :
    ∃ B : Blocks w.1.val, compress C w (lift k (d+1) t A) = lift w.1.val d t B := by sorry

def preimage (ht : 0 < t) (A : Blocks k) (w : Slot k) : Blocks w.1.val :=
  (compress_mem C ht A w).choose

theorem compress_eq (ht : 0 < t) (A : Blocks k) (w : Slot k) :
    compress C w (lift k (d+1) t A) = lift w.1.val d t (preimage C ht A w) := by sorry

theorem trace_decomposition (M : Mat k (d+1)) :
    M.trace = ∑ w : Slot k, (compress C w M).trace := by sorry

def retained (z : ℂ) (w : Slot k) : ℂ :=
  ∏ i, Sum.elim (fun _ => z) (fun _ => (1:ℂ)) (w.2.val i)

theorem compress_weight (v : Fin d → ℂ) (z : ℂ) (w : Slot k) (M : Mat k (d+1)) :
    compress C w (D k (placed C v z) * M) =
      retained z w • (D w.1.val v * compress C w M) := by sorry

def label (i : Index k d) : Fin d → ℕ := shapeWeight i.2.val d

def coeff (ht : 0 < t) (A : Blocks k) (z : ℂ) (i : Index k d) : ℂ :=
  retained z i.1 * (preimage C ht A i.1 i.2.val).trace

theorem trace_expand (ht : 0 < t) (A : Blocks k) (v : Fin d → ℂ) (z : ℂ) :
    (D k (placed C v z) * lift k (d+1) t A).trace =
      ∑ i : Index k d, coeff C ht A z i * schur (label i) v := by sorry

/-- Measure the residual central projection on a density or cross density.
The unobserved letter mask is traced out. -/
def measure (t : ℝ) (a : Fin d → ℕ) (M : Mat k (d+1)) : ℂ :=
  ∑ w : Slot k, (lift w.1.val d t (select w.1.val a) * compress C w M).trace

theorem measure_smul (t : ℝ) (a : Fin d → ℕ) (M : Mat k (d+1)) (z : ℂ) :
    measure C t a (z • M) = z * measure C t a M := by sorry

theorem measure_expand (ht : 0 < t) (A : Blocks k) (v : Fin d → ℂ) (z : ℂ) (a : Fin d → ℕ) :
    measure C t a (D k (placed C v z) * lift k (d+1) t A) =
      (∑ i : Index k d, if label i = a then coeff C ht A z i else 0) * schur a v := by sorry

end FourierSchur.ResidualTrace

end
end

-- Pieri Letter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One-letter Pieri decomposition with the external letter first. -/
set_option autoImplicit false
open scoped Classical Matrix Kronecker
open Matrix FourierSchur.Tableaux FourierSchur.Casimir FourierSchur.HighestWeight
open FourierSchur.IntegralWeight FourierSchur.UnitaryOperations FourierSchur.Pieri
open FourierSchur.LaurentCharacter FourierSchur.LetterAction
noncomputable section
namespace FourierSchur.PieriLetter
variable {d k : ℕ} {s : Shape k}

def standard (d : ℕ) : Rep (UGroup d) (Fin d) where
  toFun U := U.val.toLin'
  map_one' := Matrix.toLin'_one
  map_mul' U V := Matrix.toLin'_mul U.val V.val

def letter (d : ℕ) (z : ℤ) := if z = 1 then standard d else contra (standard d)

theorem standard_coeff (U : UGroup d) : coeff (standard d) U = U.val := by sorry

theorem letter_coeff (z : ℤ) (U : UGroup d) :
    coeff (letter d z) U = if z = 1 then U.val else U.valᴴᵀ := by sorry

theorem letter_unitary (d : ℕ) (z : ℤ) : IsUnitary (letter d z) := by sorry

theorem standard_trace (U V : UGroup d) (x : Fin d → ℂ)
    (h : U.val = V.val * diagonal x * V.valᴴ) :
    (standard d).character U = ∑ i, x i := by sorry

theorem letter_trace (z : ℤ) (hz : z = 1 ∨ z = -1) (U V : UGroup d)
    (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1)
    (h : U.val = V.val * diagonal x * V.valᴴ) :
    (letter d z).character U = Branching.exterior x z 1 := by sorry

theorem dominant (s : Shape k) (d : ℕ) : Antitone (shapeIntegral s d) := by sorry

theorem shape_character (s : Shape k) (hd : height s ≤ d) (U : UGroup d) :
    (unitaryRep s d).character U =
      (rep (shapeIntegral s d) (dominant s d)).character U := by sorry

theorem letter_equiv (s : Shape k) (hd : height s ≤ d) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    Nonempty ((productRep (letter d z) (unitaryRep s d)).Equiv
      (constituents (shapeIntegral s d) z 1)) := by sorry

def pack (s : Shape k) (d : ℕ) :
    (Fin d → Space s d) ≃ₗ[ℂ] (Fin d × SSYT s d → ℂ) where
  toFun v p := v p.1 p.2
  invFun x i G := x (i,G)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unpack (l : Fin d → ℤ) (z : ℤ) :
    (SumLabel l z 1 → ℂ) ≃ₗ[ℂ] ((a : Move l z 1) → Label (moved a) (admissible a) → ℂ) where
  toFun v a G := v ⟨a,G⟩
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mix (M : Mat d) (v : Fin d → Space s d) (u : Fin d) : Space s d :=
  ∑ j, M u j • v j

def rotate (M : Mat d) (v : Fin d → Space s d) (u : Fin d) : Space s d :=
  monoidRep s d M (v u)

theorem mix_mul (A B : Mat d) (v : Fin d → Space s d) :
    mix A (mix B v) = mix (A * B) v := by sorry

theorem mix_one (v : Fin d → Space s d) : mix 1 v = v := by sorry

theorem rotate_mix (A B : Mat d) (v : Fin d → Space s d) :
    rotate A (mix B v) = mix B (rotate A v) := by sorry

theorem product_apply (z : ℤ) (U : UGroup d) (v : Fin d → Space s d) :
    productRep (letter d z) (unitaryRep s d) U (pack s d v) =
      pack s d (mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v)) := by sorry

theorem sum_apply (l : Fin d → ℤ) (z : ℤ) (U : UGroup d)
    (v : SumLabel l z 1 → ℂ) (a : Move l z 1) :
    unpack l z (constituents l z 1 U v) a =
    rep (moved a) (admissible a) U (unpack l z v a) := by sorry

theorem unitary_coupling (s : Shape k) (hd : height s ≤ d) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    ∃ f : (Fin d → Space s d) ≃ₗ[ℂ] ((a : Move (shapeIntegral s d) z 1) →
      Label (moved a) (admissible a) → ℂ),
      ∀ (U : UGroup d) v a,
        f (mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v)) a =
          rep (moved a) (admissible a) U (f v a) := by sorry

end FourierSchur.PieriLetter

end
end

-- Prefix Contents
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The prefix support of a path state

Transport the Jucys–Murphy eigenvalue equations through a partial trace.
The resulting equations single out a single path in the prefix algebra.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PrefixContents
open Tableaux HeckeTensor HeckeCharacter HeckePrefix Matrix
open HeckeUnits (Path value)
open YoungIrrep (colVal)

variable {k d n : ℕ} {t : ℝ}

def J (d : ℕ) (t : ℝ) (i : Fin k) : Mat k d := lift k d t (HeckeUnits.D i t)

theorem extend_J (d : ℕ) (ht : 0 < t) (i : Fin k) :
    Extend (J d t i.castSucc) (J d t i) := by sorry

theorem traceLast_left {A : Mat (k+1) d} {B : Mat k d} (he : Extend A B)
    (M : Mat (k+1) d) : traceLast (A*M) = B * traceLast M := by sorry

theorem traceLast_smul (z : ℂ) (M : Mat (k+1) d) :
    traceLast (z • M) = z • traceLast M := by sorry

theorem traceLast_trace (M : Mat (k+1) d) : (traceLast M).trace = M.trace := by sorry

theorem traceSuffix_trace (k n : ℕ) (M : Mat (k+n) d) :
    (traceSuffix k n M).trace = M.trace := by sorry

theorem traceSuffix_eigen (ht : 0 < t) (k n : ℕ) (M : Mat (k+n) d)
    (i : Fin k) (z : ℂ) (h : J d t (Fin.castAdd n i) * M = z • M) :
    J d t i * traceSuffix k n M = z • traceSuffix k n M := by sorry

def projector (d : ℕ) (t : ℝ) (p : Path k) : Mat k d := lift k d t (unit p.2 p.2)

theorem J_unit (t : ℝ) (i : Fin k) {s : Shape k} (P Q : SYT s) :
    HeckeUnits.D i t * unit P Q = value i ⟨s,P⟩ t • unit P Q := by sorry

theorem projector_J (d : ℕ) (t : ℝ) (i : Fin k) (p : Path k) :
    projector d t p * J d t i = value i p t • projector d t p := by sorry

theorem resolution (d k : ℕ) (t : ℝ) :
    ∑ p : Path k, projector d t p = 1 := by sorry

def Owns (t : ℝ) (p : Path k) (M : Mat k d) : Prop :=
  ∀ i, J d t i * M = value i p t • M

theorem Owns.orthogonal (ht : 0 < t) {p : Path k} {M : Mat k d}
    (h : Owns t p M) (u : Path k) (hu : u ≠ p) : projector d t u * M = 0 := by sorry

theorem Owns.self (ht : 0 < t) {p : Path k} {M : Mat k d}
    (h : Owns t p M) : projector d t p * M = M := by sorry

theorem Owns.selected (ht : 0 < t) {p : Path k} {M : Mat k d}
    (h : Owns t p M) :
    lift k d t (ResidualTrace.select k (HighestWeight.shapeWeight p.1 d)) * M = M := by sorry

/-- Truncation of a path is the joint content label of the prefix. -/
def initial (k n : ℕ) (p : Path (k+n)) : Path k :=
  ⟨YoungPrefix.shape (Nat.le_add_right k n) p.2, YoungPrefix.path (Nat.le_add_right k n) p.2⟩

theorem height_initial (k n : ℕ) (p : Path (k+n)) : height (initial k n p).1 ≤ height p.1 := by sorry

theorem Owns.initial (ht : 0 < t) (k n : ℕ) {p : Path (k+n)} {M : Mat (k+n) d}
    (h : Owns t p M) :
    Owns t (initial k n p) (traceSuffix k n M) := by sorry

end FourierSchur.PrefixContents

end
end

-- Residual Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The interlacing law for a supported density

A residual projector is evaluated by comparing the Schur coefficients
of the split and unsplit traces. The argument applies unchanged to
cross terms of arbitrary input paths.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ResidualLaw
open Tableaux HeckeTensor HeckeCharacter ResidualTrace Matrix
open HighestWeight (shapeWeight shapeWeight_antitone)
open Branching (schur below stripWeight)
open AlphabetRestriction (lengths lengths_mono)

variable {k d : ℕ} {t : ℝ} {s : Shape k}
variable (C : AlphabetMask.Cut 1 d (d+1))

theorem compare_coeff (ht : 0 < t) (A : Blocks k) (z : ℂ)
    (l : Fin (d+1) → ℕ) (hl : Antitone l) (c : ℂ)
    (h : ∀ v : Fin d → ℂ, (D k (placed C v z) * lift k (d+1) t A).trace =
      c * ∑ a ∈ below l, stripWeight l a z * schur a v)
    (a : Fin d → ℕ) (ha : Antitone a) :
    (∑ i : Index k d, if label i = a then coeff C ht A z i else 0) =
      if a ∈ below l then c * stripWeight l a z else 0 := by sorry

/-- Membership in the weighted Hecke image with original shape fixed. -/
def Supported (t : ℝ) (l : Fin d → ℕ) (v : Fin d → ℂ) (M : Mat k d) : Prop :=
  ∃ A : Blocks k, M = D k v * lift k d t A ∧
    lift k d t (select k l) * lift k d t A = lift k d t A

theorem measure_supported (ht : 0 < t) (s : Shape k) (hd : height s ≤ d+1)
    (v : Fin (d+1) → ℂ) (M : Mat k (d+1))
    (hM : Supported t (shapeWeight s (d+1)) v M)
    (hn : schur (shapeWeight s (d+1)) v ≠ 0) (a : Fin d → ℕ) (ha : Antitone a) :
    measure C t a M =
    if a ∈ below (shapeWeight s (d+1)) then M.trace *
      (stripWeight (shapeWeight s (d+1)) a (v (C.l 0)) *
        schur a (v ∘ C.r) / schur (shapeWeight s (d+1)) v) else 0 := by sorry

def smallest (d : ℕ) : AlphabetMask.Cut 1 d (d+1) where
  l := fun _ => 0
  r := Fin.succ
  hl := fun _ _ _ => Subsingleton.elim _ _
  hr := fun _ _ h => Fin.succ_lt_succ_iff.mpr h
  sep := Or.inl (by intro i j; exact Fin.succ_pos _)
  covers := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inr ⟨j,rfl⟩

def largest (d : ℕ) : AlphabetMask.Cut 1 d (d+1) := AlphabetMask.high 1 d

def weights (q : ℝ) (d : ℕ) : Fin d → ℂ := fun i => (q ^ i.val : ℝ)

theorem schur_real (l : Fin d → ℕ) (v : Fin d → ℝ) :
    schur l (fun i => (v i : ℂ)) = (schur l v : ℝ) := by sorry

theorem schur_weight {q : ℝ} (hq : 0 < q) (hq' : q < 1) (l : RowCut.Shape)
    (hl : Antitone l) (d : ℕ) :
    schur (RowCut.trunc d l) (weights q d) = (RowCut.Z d q l : ℂ) := by sorry

theorem schur_weight_ne {q : ℝ} (hq : 0 < q) (hq' : q < 1) (s : Shape k) (d : ℕ) :
    schur (shapeWeight s d) (weights q d) ≠ 0 := by sorry

theorem schur_shift {q : ℝ} (hq : 0 < q) (hq' : q < 1) (a : Fin d → ℕ)
    (ha : Antitone a) :
    schur a (weights q (d+1) ∘ (smallest d).r) =
      ((q ^ (∑ i, a i) * RowCut.Z d q (RowCut.pad a) : ℝ) : ℂ) := by sorry

theorem smallest_measure (ht : 0 < t) (s : Shape k) (hs : height s ≤ d+1)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (M : Mat k (d+1))
    (hM : Supported t (shapeWeight s (d+1)) (weights q (d+1)) M)
    (a : Fin d → ℕ) (ha : Antitone a) :
    measure (smallest d) t a M = if a ∈ below (shapeWeight s (d+1)) then
      M.trace * (RowCut.prob d q (lengths s) (RowCut.pad a) : ℂ) else 0 := by sorry

theorem largest_measure (ht : 0 < t) (s : Shape k) (hs : height s ≤ d+1)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (M : Mat k (d+1))
    (hM : Supported t (shapeWeight s (d+1)) (weights q (d+1)) M)
    (a : Fin d → ℕ) (ha : Antitone a) :
    measure (largest d) t a M = if a ∈ below (shapeWeight s (d+1)) then
      M.trace * (RowCut.largeProb d q (lengths s) (RowCut.pad a) : ℂ) else 0 := by sorry

end FourierSchur.ResidualLaw

end
end
