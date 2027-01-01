import FourierSchur.RepresentationTheory.ExteriorRepresentation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import FourierSchur.RepresentationTheory.CharacterIsomorphism
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.RepresentationTheory.RowCut

-- Hecke Prefix
section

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

theorem reduce_zero (t : ℝ) (k d : ℕ) : reduce t (0 : Mat (k+1) d) = 0 := by
  ext; simp [reduce]

theorem reduce_add (t : ℝ) (A B : Mat (k+1) d) :
    reduce t (A + B) = reduce t A + reduce t B := by
  ext; simp [reduce, mul_add, Finset.sum_add_distrib]

theorem reduce_smul (t : ℝ) (c : ℂ) (A : Mat (k+1) d) :
    reduce t (c • A) = c • reduce t A := by
  ext x y
  simp only [reduce, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem product (A B : Mat (k+1) d) (x y : Word (k+1) d) :
    (A * B) x y = ∑ j : Fin d, ∑ z : Word k d, A x (Fin.snoc z j) * B (Fin.snoc z j) y := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1) => Fin d)),
    Fintype.sum_prod_type]
  rfl

theorem Extend.left {A : Mat (k+1) d} {P : Mat k d} (h : Extend A P)
    (B : Mat (k+1) d) (x y : Word k d) (i j : Fin d) :
    (A * B) (Fin.snoc x i) (Fin.snoc y j) =
      ∑ z, P x z * B (Fin.snoc z i) (Fin.snoc y j) := by
  rw [product, Finset.sum_eq_single i]
  · simp [h _ _ _ _]
  · intro a _ ha; simp [h _ _ _ _, Ne.symm ha]
  · simp

theorem Extend.right {B : Mat (k+1) d} {Q : Mat k d} (h : Extend B Q)
    (A : Mat (k+1) d) (x y : Word k d) (i j : Fin d) :
    (A * B) (Fin.snoc x i) (Fin.snoc y j) =
      ∑ z, A (Fin.snoc x i) (Fin.snoc z j) * Q z y := by
  rw [product, Finset.sum_eq_single j]
  · simp [h _ _ _ _]
  · intro a _ ha; simp [h _ _ _ _, ha]
  · simp

theorem extend_one (k d : ℕ) : Extend (1 : Mat (k+1) d) 1 := by
  intro x y i j
  simp only [Matrix.one_apply, Fin.snoc_inj]
  by_cases hi : i = j <;> simp [hi]

theorem Extend.mul {A B : Mat (k+1) d} {P Q : Mat k d}
    (ha : Extend A P) (hb : Extend B Q) : Extend (A*B) (P*Q) := by
  intro x y i j
  rw [ha.left]
  by_cases hi : i = j <;> simp [hb _ _ _ _, hi, Matrix.mul_apply]

theorem Extend.reduce_left {A : Mat (k+1) d} {P : Mat k d} (ha : Extend A P)
    (t : ℝ) (B : Mat (k+1) d) : reduce t (A * B) = P * reduce t B := by
  ext x y
  simp only [reduce, Matrix.of_apply, ha.left, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

theorem Extend.reduce_right {B : Mat (k+1) d} {Q : Mat k d} (hb : Extend B Q)
    (t : ℝ) (A : Mat (k+1) d) : reduce t (A * B) = reduce t A * Q := by
  ext x y
  simp only [reduce, Matrix.of_apply, hb.right, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

theorem exchange_snoc (x : Word k d) (i : Fin d) (a b : Fin k) :
    Hecke.exchange a.castSucc b.castSucc (Fin.snoc x i) =
      Fin.snoc (Hecke.exchange a b x) i := by
  funext z
  cases z using Fin.lastCases with
  | last =>
    simp only [Hecke.exchange, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (show Fin.last k ≠ a.castSucc by
        intro h; have e := congrArg Fin.val h; change k = a.val at e; omega)
        (show Fin.last k ≠ b.castSucc by
          intro h; have e := congrArg Fin.val h; change k = b.val at e; omega), Fin.snoc_last]
  | cast z =>
    by_cases ha : z = a
    · subst z; simp [Hecke.exchange]
    by_cases hb : z = b
    · subst z; simp [Hecke.exchange]
    simp [Hecke.exchange, Equiv.swap_apply_def, ha, hb]

theorem extend_family (t : ℝ) (k d u : ℕ) (hu : u+1 < k) :
    Extend (family t (k+1) d u) (family t k d u) := by
  let a : Fin k := ⟨u, by omega⟩
  let b : Fin k := ⟨u+1, hu⟩
  have h : a.val+1 = b.val := rfl
  have h' : a.castSucc.val + 1 = b.castSucc.val := rfl
  intro x y i j
  change family t (k+1) d a.castSucc.val _ _ =
    if i = j then family t k d a.val _ _ else 0
  rw [family_adj _ _ h',family_adj _ _ h]
  simp only [LinearMap.toMatrix'_apply, Hecke.tensor_apply, Pi.single_apply,
    Fin.snoc_castSucc, exchange_snoc, Fin.snoc_inj]
  by_cases he : i = j
  · simp [he]
  · simp [he]

theorem geometric (z : ℂ) (hz : z ≠ 0) (a : ℕ) :
    (z⁻¹^2)^a * z + (∑ i ∈ Finset.range a, (z⁻¹^2)^i * (z-z⁻¹)) = z := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have e : z⁻¹^2 * z = z⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ hz, mul_one]
    rw [mul_assoc, e]
    linear_combination ih

theorem weighted_diagonal (z : ℂ) (hz : z ≠ 0) (a : Fin d) :
    (∑ i : Fin d, (z⁻¹^2)^i.val *
      ((if a = i then z else 0) + if i < a then z-z⁻¹ else 0)) = z := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < a.val then (z⁻¹^2)^n * (z-z⁻¹) else 0)]
  have h : (Finset.range d).filter (fun n => n < a.val) = Finset.range a.val := by
    ext n
    simp
    omega
  rw [← Finset.sum_filter, h, geometric z hz]

theorem last_entry (t : ℝ) (a : Fin k) (ha : a.val + 1 = k)
    (x y : Word k d) (i : Fin d) :
    family t (k+1) d a.val (Fin.snoc x i) (Fin.snoc y i) =
      if x = y then
        (if x a = i then (t:ℂ) else 0) +
        (if i < x a then (t:ℂ)-(t:ℂ)⁻¹ else 0)
      else 0 := by
  have h : a.castSucc.val + 1 = (Fin.last k).val := ha
  change family t (k+1) d a.castSucc.val _ _ = _
  rw [family_adj _ _ h]
  simp only [LinearMap.toMatrix'_apply, Hecke.tensor_apply, Pi.single_apply,
    Fin.snoc_inj, Fin.snoc_castSucc, Fin.snoc_last]
  by_cases he : x a = i
  · have e : Hecke.exchange a.castSucc (Fin.last k) (Fin.snoc x i) = Fin.snoc x i :=
      Hecke.exchange_equal _ _ _ (by simp [he])
    rw [e]
    by_cases hxy : x = y
    · subst y; simp [he, Hecke.diagonal]
    · simp [Fin.snoc_inj, hxy]
  · have e : Hecke.exchange a.castSucc (Fin.last k) (Fin.snoc x i) ≠ Fin.snoc y i := by
      intro eq
      apply he
      simpa [Hecke.exchange] using congrFun eq (Fin.last k)
    by_cases hxy : x = y
    · subst y
      simp [e, he, Hecke.diagonal]
    · simp [e, hxy]

theorem reduce_last (ht : 0 < t) (d : ℕ) (a : Fin k) (ha : a.val + 1 = k) :
    reduce t (family t (k+1) d a.val) = (t:ℂ) • (1 : Mat k d) := by
  ext x y
  simp only [reduce, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, last_entry t a ha, Complex.ofReal_pow, Complex.ofReal_inv]
  by_cases h : x = y
  · simp only [if_pos h, mul_one]
    exact weighted_diagonal _ (Complex.ofReal_ne_zero.mpr ht.ne') (x a)
  · simp [h]

def reverseGen (t : ℝ) (k d : ℕ) (i : ℕ) : Mat (k+1) d :=
  if i < k then family t (k+1) d (k-1-i) else 1

theorem reverse_relations (ht : 0 < t) (k d : ℕ) :
    HeckeReduction.Relations (k+1) ((t-t⁻¹:ℝ):ℂ) (reverseGen t k d) := by
  have r := HeckeTensor.relations ht (k+1) d
  constructor
  · intro i hi
    rw [reverseGen, if_pos (show i < k by omega)]
    exact r.quad _ (by omega)
  · intro i j h hj
    simp only [reverseGen, if_pos (show i < k by omega), if_pos (show j < k by omega)]
    exact (r.far _ _ (by omega) (by omega)).symm
  · intro i hi
    have h : k-1-i = k-1-(i+1) + 1 := by omega
    simp only [reverseGen, if_pos (show i < k by omega),
      if_pos (show i+1 < k by omega), h]
    exact (r.braid _ (by omega)).symm
  · intro i hi
    exact if_neg (by omega)

theorem lift_adjoin (ht : 0 < t) (d : ℕ) (A : Blocks (k+1)) :
    HeckeCharacter.lift (k+1) d t A ∈ Algebra.adjoin ℂ (Set.range (reverseGen t k d)) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t (k+1))) :=
    HeckeUnits.generated ht (k+1) ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction with
  | mem X h =>
    obtain ⟨i,rfl⟩ := h
    rw [HeckeCharacter.lift_generator _ _ ht]
    by_cases hi : i < k
    · refine Algebra.subset_adjoin ⟨k-1-i, ?_⟩
      rw [reverseGen, if_pos (show k-1-i < k by omega), show k-1-(k-1-i) = i by omega]
    · rw [(HeckeTensor.relations ht (k+1) d).outside _ (by omega)]
      exact one_mem _
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ _
  | add X Y _ _ hX hY => rw [map_add]; exact add_mem hX hY
  | mul X Y _ _ hX hY => rw [map_mul]; exact mul_mem hX hY

theorem extend_tail (ht : 0 < t) (d : ℕ) {w : List ℕ} (hw : Allowed (k+1) 1 w) :
    ∃ B : Blocks k, Extend (eval (reverseGen t k d) w) (HeckeCharacter.lift k d t B) := by
  induction w with
  | nil =>
    refine ⟨1, ?_⟩
    rw [map_one]
    exact extend_one k d
  | cons i w ih =>
    obtain ⟨⟨h₁,h₂⟩, hw⟩ := allowed_cons.mp hw
    obtain ⟨B,hB⟩ := ih hw
    refine ⟨HeckeForm.family t k (k-1-i) * B, ?_⟩
    rw [eval_cons, map_mul, HeckeCharacter.lift_generator _ _ ht, reverseGen, if_pos (by omega)]
    exact (extend_family _ _ _ _ (by omega)).mul hB

theorem move_first {M : Type} [Monoid M] (s : ℕ → M) (n : ℕ) :
    move s 0 (n+1) = move s 1 (n+1) * s 0 := by
  induction n with
  | zero => rw [move_same, move_succ _ (Nat.zero_le _), move_same, mul_one, one_mul]
  | succ n ih =>
    rw [move_succ _ (Nat.zero_le _), move_succ _ (show 1 ≤ n+1 by omega), ih, mul_assoc]

theorem reduce_one (t : ℝ) (k d : ℕ) :
    reduce t (1 : Mat (k+1) d) =
      (∑ i : Fin d, (((t⁻¹^2)^i.val:ℝ):ℂ)) • (1 : Mat k d) := by
  ext x y
  simp only [reduce, Matrix.of_apply, (extend_one k d) _ _ _ _, if_true, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]

theorem reduce_word (ht : 0 < t) (d : ℕ) {w : List ℕ} (hw : HeckeReduction.Reduced (k+1) 0 w) :
    ∃ B : Blocks k, reduce t (eval (reverseGen t k d) w) = HeckeCharacter.lift k d t B := by
  obtain ⟨i,v,_,hi,hv,_,_,he⟩ :=
    HeckeReduction.split_reduced (reverse_relations ht k d) (Nat.succ_pos k) hw
  obtain ⟨V,hV⟩ := extend_tail ht d hv.1
  rw [he, hV.reduce_right]
  cases i with
  | zero =>
    refine ⟨(∑ i : Fin d, (((t⁻¹^2)^i.val:ℝ):ℂ)) • V, ?_⟩
    rw [move_same,reduce_one,smul_mul_assoc,one_mul,map_smul]
  | succ n =>
    obtain ⟨U,hU⟩ := extend_tail ht d (HeckeReduction.path_allowed 1 hi)
    rw [HeckeReduction.eval_path] at hU
    let a : Fin k := ⟨k-1,by omega⟩
    have ha : a.val + 1 = k := by change k-1+1 = k; omega
    have h0 : reverseGen t k d 0 = family t (k+1) d a.val := if_pos (by omega)
    refine ⟨(t:ℂ) • (U*V), ?_⟩
    rw [move_first, hU.reduce_left, h0, reduce_last ht d a ha, mul_smul_comm, mul_one,
      smul_mul_assoc, map_smul, map_mul]

/-- Weighted partial trace of the last tensor factor preserves the represented
Hecke algebra, with no invertibility or height hypotheses on the input. -/
theorem reduce_mem (ht : 0 < t) (A : Blocks (k+1)) :
    ∃ B : Blocks k, reduce t (HeckeCharacter.lift (k+1) d t A) = HeckeCharacter.lift k d t B := by
  have h : HeckeCharacter.lift (k+1) d t A ∈
      (Algebra.adjoin ℂ (Set.range (reverseGen t k d))).toSubmodule := lift_adjoin ht d A
  rw [HeckeReduction.adjoin_eq_span (reverse_relations ht k d)] at h
  generalize HeckeCharacter.lift (k+1) d t A = X at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact reduce_word ht d (HeckeReduction.word_spec g).1
  | zero => exact ⟨0,by rw [reduce_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨X,hX⟩ := ha
    obtain ⟨Y,hY⟩ := hb
    exact ⟨X+Y, by rw [reduce_add, hX, hY, map_add]⟩
  | smul c A _ ha =>
    obtain ⟨X,hX⟩ := ha
    exact ⟨c • X, by rw [reduce_smul, hX, map_smul]⟩

/-- The geometric alphabet weights, with letters indexed starting at zero. -/
def powers (t : ℝ) (i : Fin d) : ℂ := (((t⁻¹^2)^i.val:ℝ):ℂ)

/-- Ordinary partial trace, contracting the final tensor factor. -/
def traceLast (A : Mat (k+1) d) : Mat k d :=
  Matrix.of fun x y => ∑ i : Fin d, A (Fin.snoc x i) (Fin.snoc y i)

theorem traceLast_weight (t : ℝ) (A : Mat (k+1) d) :
    traceLast (D (k+1) (powers t) * A) = D k (powers t) * reduce t A := by
  ext x y
  simp only [traceLast, reduce, Matrix.of_apply, D, Matrix.diagonal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hw : Hecke.weight (powers t) (Fin.snoc x i) =
      Hecke.weight (powers t) x * powers t i := by
    unfold Hecke.weight
    rw [Fin.prod_univ_castSucc]
    simp
  rw [hw, mul_assoc]
  rfl

/-- Trace out a suffix, retaining the first `k` positions. -/
def traceSuffix (k : ℕ) : (n : ℕ) → Mat (k+n) d → Mat k d
  | 0, A => A
  | n+1, A => traceSuffix k n (traceLast A)

/-- Prefix marginals of any operator in D^⊗m H_m again belong to the
weighted image of the Hecke algebra. -/
theorem traceSuffix_mem (ht : 0 < t) (k n : ℕ) (A : Blocks (k+n)) :
    ∃ B : Blocks k,
      traceSuffix k n (D (k+n) (powers t) * HeckeCharacter.lift (k+n) d t A) =
        D k (powers t) * HeckeCharacter.lift k d t B := by
  induction n with
  | zero => exact ⟨A, rfl⟩
  | succ n ih =>
    obtain ⟨C,hC⟩ := reduce_mem (k := k+n) (d := d) ht A
    obtain ⟨B,hB⟩ := ih C
    have eq := traceLast_weight (k := k+n) t (HeckeCharacter.lift (k+n+1) d t A)
    rw [hC] at eq
    exact ⟨B, (congrArg (traceSuffix k n) eq).trans hB⟩

end FourierSchur.HeckePrefix

end
end

-- Hecke Split
section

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
      Pi.single (Hecke.fill C.l C.r u.val y) 1 := by
  funext w
  unfold Hecke.injectMask
  rw [Finset.sum_eq_single y]
  · simp [Pi.single_apply,eq_comm]
  · intro x _ hx
    simp [Pi.single_eq_of_ne hx]
  · simp

theorem unsupported_zero (C : Cut a b d) (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (w : Pair k d) (hw : w ∉ Set.range (mergePair C)) (p : Labels k d) :
    W T t v w p = 0 := by
  obtain ⟨x,y⟩ := w
  obtain ⟨⟨m,u,x⟩,rfl⟩ := merge_surjective C x
  obtain ⟨⟨n,z,y⟩,rfl⟩ := merge_surjective C y
  have hmn : n ≠ m := by
    intro e
    subst n
    exact hw ⟨⟨⟨m,u,z⟩,x,y⟩,rfl⟩
  have h := Hecke.split_different_lengths (t:ℂ) C.sep z.property u.property
    (by simpa using (fun h => hmn (Fin.ext h) : n.val ≠ m.val))
    (HeckeSpan.span_of_lift T ht (unit p.2.1 p.2.2)) (Pi.single y 1) x
  rw [inject_single C z, Matrix.mulVec_single_one] at h
  simp only [W,Matrix.of_apply,Hecke.vec,Hecke.weighted,Matrix.smul_apply,
    half, HeckeTensor.D, Matrix.mul_diagonal,merge]
  rw [show T.L t (unit p.2.1 p.2.2) (Hecke.fill C.l C.r u.val x)
    (Hecke.fill C.l C.r z.val y) = 0 from h]
  simp

def splitW (C : Cut a b d) (T : Realization k d) (t : ℝ) (v : Fin d → ℝ) :
    Matrix (Paired k a b) (Labels k d) ℂ :=
  (W T t v).submatrix (mergePair C) id

theorem split_iso (C : Cut a b d) (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) :
    (splitW C T t v)ᴴ * splitW C T t v = 1 := by
  refine Eq.trans ?_ (W_iso T ht v hv)
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_of_injective (mergePair C) (pair_injective C) _ _ ?_ (fun _ => rfl)
  intro w hw
  rw [unsupported_zero C T ht v w hw j,mul_zero]

theorem scaled_basis (T : Realization k b) (ht : 0 < t)
    (v : Fin b → ℝ) (hv : ∀ i, 0 < v i)
    (w : Fin b → ℂ) (u : ℂ) (hu : ∀ i, w i = u * (v i : ℂ))
    (F : (Word k b → ℂ) → Word k b → ℂ) (hF : Hecke.Span (t:ℂ) F) :
    ∃ c : Labels k b → ℂ, ∀ x : Pair k b,
      F (Hecke.weight w * Pi.single x.2 1) x.1 =
        ∑ p, W T t v x p * c p := by
  obtain ⟨A,hA⟩ := HeckeSpan.lift_of_span T ht hF
  obtain ⟨c,hc⟩ := weighted_basis T ht v hv A
  refine ⟨fun p => u^k * c p, ?_⟩
  intro x
  have hs : Hecke.weight w * Pi.single x.2 1 =
      u^k • (Hecke.weight (fun i => (v i:ℂ)) * Pi.single x.2 1) := by
    funext y
    simp [Hecke.weight, hu, Finset.prod_mul_distrib, mul_assoc]
  rw [hs,hF.scalar,Pi.smul_apply,smul_eq_mul,hA,hc x,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem column (C : Cut a b d) (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (w : Fin b → ℝ) (hw : ∀ i, 0 < w i)
    (u : ℂ) (hu : ∀ i, (v (C.r i):ℂ) = u * (w i:ℂ))
    (z : Tag k a) (R : Realization z.1.val b) (p : Labels k d) :
    ∃ c : Labels z.1.val b → ℂ, ∀ x : Pair z.1.val b,
      splitW C T t v ⟨z,x⟩ p = ∑ i, W R t w x i * c i := by
  obtain ⟨c,hc⟩ := Hecke.split_column (t:ℂ) C.hl C.hr C.sep z.2.2.property z.2.1.property
    (HeckeSpan.span_of_lift T ht (unit p.2.1 p.2.2)) (fun i => (v i:ℂ))
    (W R t w) (scaled_basis R ht w hw _ u hu)
  refine ⟨fun i => (Real.sqrt (Z p.1.val v) : ℂ)⁻¹ * c i, ?_⟩
  intro x
  have h := hc x
  rw [inject_single C z.2.2, weighted_entry] at h
  simp only [splitW,Matrix.submatrix_apply,id_eq, W,Matrix.of_apply,Hecke.vec,Hecke.weighted,
    Matrix.smul_apply,smul_eq_mul, mergePair] at h ⊢
  rw [h,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

abbrev Residual (k a b : ℕ) := Σ z : Tag k a, Labels z.1.val b

theorem factor (C : Cut a b d) (T : Realization k d) (ht : 0 < t)
    (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) (w : Fin b → ℝ) (hw : ∀ i, 0 < w i)
    (u : ℂ) (hu : ∀ i, (v (C.r i):ℂ) = u * (w i:ℂ))
    (R : ∀ n : ℕ, Realization n b) :
    ∃! U : Matrix (Residual k a b) (Labels k d) ℂ,
      blockDiagonal' (fun z : Tag k a => W (R z.1.val) t w) * U = splitW C T t v ∧
      Uᴴ * U = 1 := by
  exact Hecke.split_blocks (fun z : Tag k a => W (R z.1.val) t w) _
    (split_iso C T ht v hv) (fun _ => W_iso _ ht _ hw)
    (fun z => column C T ht v w hw u hu z _)

end FourierSchur.HeckeSplit

end
end

-- Pieri Joint
section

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
    (D k v * lift k d t (unit P Q)).trace = if P = Q then character s v else 0 := by
  by_cases h : P = Q
  · subst Q
    rw [if_pos rfl, trace_path ht]
  rw [if_neg h, Matrix.trace_mul_comm]
  exact (HeckeEncoding.block (realization k d) ht s).off_trace (D k v)
    (fun i j => (D_commute ht v (unit i j)).symm.eq) P Q h

theorem trace_all (ht : 0 < t) (v : Fin d → ℂ) (A : Blocks k) :
    (D k v * lift k d t A).trace =
      ∑ a : Good k d, (A a.val).trace * schur (shapeWeight a.val d) v := by
  have he : lift k d t A = ∑ p : HeckeEncoding.Labels k d,
      A p.1.val p.2.1 p.2.2 • lift k d t (unit p.2.1 p.2.2) :=
    HeckeExpansion.lift_expansion (realization k d) ht A
  rw [he, Finset.mul_sum, Matrix.trace_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type, Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro P _
  simp [Matrix.trace_smul, trace_unit ht, character_eq_schur a.val a.property]

/-- Central projection onto the residual partition with padded row lengths a. -/
def select (k : ℕ) (a : Fin d → ℕ) : Blocks k :=
  fun r => if shapeWeight r d = a then 1 else 0

theorem select_mul (a : Fin d → ℕ) (A : Blocks k) (r : Shape k) :
    (select k a * A) r = if shapeWeight r d = a then A r else 0 := by
  by_cases h : shapeWeight r d = a <;> simp [select,h]

theorem select_idem (t : ℝ) (k : ℕ) (a : Fin d → ℕ) :
    IsIdempotentElem (lift k d t (select k a)) := by
  change lift k d t (select k a) * lift k d t (select k a) = _
  rw [← map_mul]
  congr 1
  funext r
  by_cases h : shapeWeight r d = a <;> simp [select,h]

theorem select_star (ht : 0 < t) (k : ℕ) (a : Fin d → ℕ) :
    (lift k d t (select k a))ᴴ = lift k d t (select k a) := by
  have h : star (select k a) = select k a := by
    funext r
    by_cases hr : shapeWeight r d = a <;> simp [select,hr]
  exact ((realization k d).adjoint ht (select k a)).trans (congrArg (lift k d t) h)

theorem trace_select (ht : 0 < t) (v : Fin d → ℂ) (A : Blocks k) (a : Fin d → ℕ) :
    (D k v * (lift k d t (select k a) * lift k d t A)).trace =
      (∑ r : Good k d, if shapeWeight r.val d = a then (A r.val).trace else 0) * schur a v := by
  rw [← map_mul, trace_all ht, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [select_mul]
  by_cases h : shapeWeight r.val d = a <;> simp [h]

theorem schur_perm (s : Shape k) (hd : height s ≤ d) (v : Fin d → ℂ)
    (e : Equiv.Perm (Fin d)) :
    schur (shapeWeight s d) (v ∘ e) = schur (shapeWeight s d) v := by
  let X : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => if e i = j then 1 else 0
  let Y : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => if e j = i then v i else 0
  have hxy : X * Y = diagonal (v ∘ e) := by
    ext i j
    by_cases h : i = j <;> simp [X,Y,Matrix.mul_apply,h,eq_comm]
  have hyx : Y * X = diagonal v := by
    ext i j
    simp [X,Y, Matrix.mul_apply, diagonal_apply,← e.eq_symm_apply, eq_comm]
  rw [← Character.trace_diag s hd, ← Character.trace_diag s hd, ← hxy, ← hyx,
    HighestWeight.matrix_mul, HighestWeight.matrix_mul, Matrix.trace_mul_comm]

variable (C : AlphabetMask.Cut 1 d (d+1))

def order : Equiv.Perm (Fin (d+1)) :=
  Equiv.ofBijective (Fin.snoc C.r (C.l 0)) (Finite.surjective_iff_bijective.mp (by
    intro i
    rcases C.covers i with ⟨x,h⟩ | ⟨x,h⟩
    · exact ⟨Fin.last d, by simpa [Subsingleton.elim x 0] using h⟩
    · exact ⟨x.castSucc, by simpa using h⟩))

def placed (v : Fin d → ℂ) (z : ℂ) : Fin (d+1) → ℂ :=
  Fin.snoc v z ∘ (order C).symm

theorem placed_left (v : Fin d → ℂ) (z : ℂ) (i : Fin 1) : placed C v z (C.l i) = z := by
  have h : order C (Fin.last d) = C.l i := by
    change (Fin.snoc C.r (C.l 0) : Fin (d+1) → Fin (d+1)) (Fin.last d) = _
    simp [Subsingleton.elim i 0]
  rw [← h, placed, Function.comp_apply, Equiv.symm_apply_apply, Fin.snoc_last]

theorem placed_right (v : Fin d → ℂ) (z : ℂ) : placed C v z ∘ C.r = v := by
  funext i
  have h : order C (i.castSucc) = C.r i := by
    change (Fin.snoc C.r (C.l 0) : Fin (d+1) → Fin (d+1)) i.castSucc = _
    simp
  rw [Function.comp_apply, ← h, placed, Function.comp_apply, Equiv.symm_apply_apply,
    Fin.snoc_castSucc]

theorem placed_eq (v : Fin (d+1) → ℂ) : placed C (v ∘ C.r) (v (C.l 0)) = v := by
  funext i
  rcases C.covers i with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · rw [placed_left,Subsingleton.elim x 0]
  · exact congrFun (placed_right C _ _) x

theorem placed_schur (s : Shape k) (hd : height s ≤ d+1) (v : Fin d → ℂ) (z : ℂ) :
    schur (shapeWeight s (d+1)) (placed C v z) =
      ∑ a ∈ Branching.below (shapeWeight s (d+1)),
        Branching.stripWeight (shapeWeight s (d+1)) a z * schur a v := by
  rw [placed, schur_perm s hd]
  simp [schur]

abbrev Slot (k : ℕ) := Σ m : Fin (k+1), Mask k 1 m.val
abbrev Index (k d : ℕ) := Σ w : Slot k, Good w.1.val d

def compress (w : Slot k) (M : Mat k (d+1)) : Mat w.1.val d :=
  let f := Hecke.fill C.l C.r w.2.val
  M.submatrix f f

theorem compress_mem (ht : 0 < t) (A : Blocks k) (w : Slot k) :
    ∃ B : Blocks w.1.val, compress C w (lift k (d+1) t A) = lift w.1.val d t B := by
  have h := Hecke.split_block (t:ℂ) C.hl C.hr C.sep w.2.property w.2.property
    (HeckeSpan.span_of_lift (realization k (d+1)) ht A)
  obtain ⟨B,hB⟩ := HeckeSpan.lift_of_span (realization w.1.val d) ht h
  refine ⟨B, ?_⟩
  ext x y
  have he := congrFun (hB (Pi.single y 1)) x
  rw [HeckeSplit.inject_single C w.2, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he
  exact he

def preimage (ht : 0 < t) (A : Blocks k) (w : Slot k) : Blocks w.1.val :=
  (compress_mem C ht A w).choose

theorem compress_eq (ht : 0 < t) (A : Blocks k) (w : Slot k) :
    compress C w (lift k (d+1) t A) = lift w.1.val d t (preimage C ht A w) :=
  (compress_mem C ht A w).choose_spec

theorem trace_decomposition (M : Mat k (d+1)) :
    M.trace = ∑ w : Slot k, (compress C w M).trace := by
  rw [Matrix.trace, ← Equiv.sum_comp (AlphabetMask.unpack C k), Fintype.sum_sigma,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type]
  rfl

def retained (z : ℂ) (w : Slot k) : ℂ :=
  ∏ i, Sum.elim (fun _ => z) (fun _ => (1:ℂ)) (w.2.val i)

theorem compress_weight (v : Fin d → ℂ) (z : ℂ) (w : Slot k) (M : Mat k (d+1)) :
    compress C w (D k (placed C v z) * M) =
      retained z w • (D w.1.val v * compress C w M) := by
  have hr : Hecke.retainedWeight (placed C v z) C.l w.2.val = retained z w := by
    have he : placed C v z ∘ C.l = fun _ => z := funext (placed_left C v z)
    simp only [Hecke.retainedWeight, he, retained]
  ext x y
  simp only [D,compress,submatrix_apply,diagonal_mul,Matrix.smul_apply,
    smul_eq_mul,Hecke.weight_fill _ C.l C.r w.2.property,hr,placed_right,mul_assoc]

def label (i : Index k d) : Fin d → ℕ := shapeWeight i.2.val d

def coeff (ht : 0 < t) (A : Blocks k) (z : ℂ) (i : Index k d) : ℂ :=
  retained z i.1 * (preimage C ht A i.1 i.2.val).trace

theorem trace_expand (ht : 0 < t) (A : Blocks k) (v : Fin d → ℂ) (z : ℂ) :
    (D k (placed C v z) * lift k (d+1) t A).trace =
      ∑ i : Index k d, coeff C ht A z i * schur (label i) v := by
  rw [trace_decomposition C]
  conv_rhs => rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [compress_weight, Matrix.trace_smul, compress_eq C ht, trace_all ht, smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (mul_assoc _ _ _).symm

/-- Measure the residual central projection on a density or cross density.
The unobserved letter mask is traced out. -/
def measure (t : ℝ) (a : Fin d → ℕ) (M : Mat k (d+1)) : ℂ :=
  ∑ w : Slot k, (lift w.1.val d t (select w.1.val a) * compress C w M).trace

theorem measure_smul (t : ℝ) (a : Fin d → ℕ) (M : Mat k (d+1)) (z : ℂ) :
    measure C t a (z • M) = z * measure C t a M := by
  have h (w : Slot k) : compress C w (z • M) = z • compress C w M := rfl
  simp only [measure,h,Matrix.mul_smul,Matrix.trace_smul,Finset.mul_sum,smul_eq_mul]

theorem measure_expand (ht : 0 < t) (A : Blocks k) (v : Fin d → ℂ) (z : ℂ) (a : Fin d → ℕ) :
    measure C t a (D k (placed C v z) * lift k (d+1) t A) =
      (∑ i : Index k d, if label i = a then coeff C ht A z i else 0) * schur a v := by
  rw [measure]
  conv_rhs => rw [Fintype.sum_sigma, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [compress_weight, Matrix.mul_smul, Matrix.trace_smul, compress_eq C ht,
    ← Matrix.mul_assoc, (D_commute ht v _).symm.eq, Matrix.mul_assoc, trace_select ht,
    smul_eq_mul, ← mul_assoc, Finset.mul_sum]
  simp [label,coeff]
  exact Or.inl rfl

end FourierSchur.ResidualTrace

end
end

-- Pieri Letter
section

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

theorem standard_coeff (U : UGroup d) : coeff (standard d) U = U.val :=
  LinearMap.toMatrix'_toLin' _

theorem letter_coeff (z : ℤ) (U : UGroup d) :
    coeff (letter d z) U = if z = 1 then U.val else U.valᴴᵀ := by
  unfold letter
  split
  · exact standard_coeff U
  · rw [contra_coeff,standard_coeff]; rfl

theorem letter_unitary (d : ℕ) (z : ℤ) : IsUnitary (letter d z) := by
  have h : IsUnitary (standard d) := by
    intro U
    rw [standard_coeff]
    exact U.property
  unfold letter
  split
  · exact h
  · exact contra_unitary h

theorem standard_trace (U V : UGroup d) (x : Fin d → ℂ)
    (h : U.val = V.val * diagonal x * V.valᴴ) :
    (standard d).character U = ∑ i, x i := by
  rw [← coeff_trace, standard_coeff, h, Matrix.trace_mul_cycle,
    show V.valᴴ * V.val = 1 from V.property.1, Matrix.one_mul,Matrix.trace_diagonal]

theorem letter_trace (z : ℤ) (hz : z = 1 ∨ z = -1) (U V : UGroup d)
    (x : Fin d → ℂ) (hx : ∀ i, ‖x i‖ = 1)
    (h : U.val = V.val * diagonal x * V.valᴴ) :
    (letter d z).character U = Branching.exterior x z 1 := by
  rcases hz with rfl|rfl
  · rw [letter, if_pos rfl, standard_trace U V x h, Branching.exterior_one]
  · rw [letter, if_neg (by norm_num : (-1 : ℤ) ≠ 1), contra_character,
      standard_trace _ _ _ (diagonal_inverse U V x hx h), ← Branching.exterior_one]
    unfold Branching.exterior
    exact Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by
      by_cases ha : i ∈ a <;> simp [Branching.bump,ha]

theorem dominant (s : Shape k) (d : ℕ) : Antitone (shapeIntegral s d) :=
  fun _ _ h => Int.ofNat_le.mpr (shapeWeight_antitone s d h)

theorem shape_character (s : Shape k) (hd : height s ≤ d) (U : UGroup d) :
    (unitaryRep s d).character U =
      (rep (shapeIntegral s d) (dominant s d)).character U := by
  obtain ⟨V,x,hx,h⟩ := UnitarySpectral.diagonalize_norm U
  rw [Character.character_diag s hd U x V h,rep_character _ _ U V x h]
  refine extend_regular (diag_nonzero _ hx) (schur_continuous _).continuousAt
    (value_continuous _ _ (diag_nonzero _ hx)) ?_
  intro y hn hi
  rw [value_regular _ (dominant s d) y hn hi]
  exact Branching.schur_eq_weyl _ (shapeWeight_antitone s d) y
    (Branching.alternant_zero_ne_zero _ hi)

theorem letter_equiv (s : Shape k) (hd : height s ≤ d) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    Nonempty ((productRep (letter d z) (unitaryRep s d)).Equiv
      (constituents (shapeIntegral s d) z 1)) := by
  have hu : IsUnitary (unitaryRep s d) := by
    intro U
    change LinearMap.toMatrix' (matrix s U.val).toLin' ∈ _
    rw [LinearMap.toMatrix'_toLin']
    exact matrix_unitary _ U
  apply equivalent _ _ (product_unitary (letter_unitary _ _) hu) (constituents_unitary _ _ _)
  intro U
  obtain ⟨V,x,hx,h⟩ := UnitarySpectral.diagonalize_norm U
  rw [product_character,letter_trace z hz U V x hx h,shape_character s hd U,
    ← product_character_eq _ (dominant s d) z hz 1 U, product_character,
    ExteriorRepresentation.wedge_character 1 z hz U x V h, mul_comm]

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
    mix A (mix B v) = mix (A * B) v := by
  funext i
  simp only [mix,Matrix.mul_apply,Finset.sum_smul, Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

theorem mix_one (v : Fin d → Space s d) : mix 1 v = v := by
  funext i
  simp [mix, Matrix.one_apply, ite_smul]

theorem rotate_mix (A B : Mat d) (v : Fin d → Space s d) :
    rotate A (mix B v) = mix B (rotate A v) := by
  funext i
  simp [mix,rotate]

theorem product_apply (z : ℤ) (U : UGroup d) (v : Fin d → Space s d) :
    productRep (letter d z) (unitaryRep s d) U (pack s d v) =
      pack s d (mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v)) := by
  have hc : coeff (unitaryRep s d) U = matrix s U.val :=
    LinearMap.toMatrix'_toLin' _
  funext p
  change (coeff (letter d z) U ⊗ₖ coeff (unitaryRep s d) U).toLin' (pack s d v) p = mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v) p.1 p.2
  simp only [Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, letter_coeff, hc, mul_assoc, ← Finset.mul_sum]
  simp only [mix, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rotate,monoidRep]
  rfl

theorem sum_apply (l : Fin d → ℤ) (z : ℤ) (U : UGroup d)
    (v : SumLabel l z 1 → ℂ) (a : Move l z 1) :
    unpack l z (constituents l z 1 U v) a =
    rep (moved a) (admissible a) U (unpack l z v a) := by
  funext G
  let R := fun a : Move l z 1 => coeff (rep (moved a) (admissible a)) U
  change (blockDiagonal' R *ᵥ v) ⟨a,G⟩ = _
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sigma,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [Matrix.blockDiagonal'_apply_eq]
    change (R a *ᵥ unpack l z v a) G = _
    rw [show R a = LinearMap.toMatrix' _ from rfl,LinearMap.toMatrix'_mulVec]
  · intro b _ hb
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb)]

theorem unitary_coupling (s : Shape k) (hd : height s ≤ d) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    ∃ f : (Fin d → Space s d) ≃ₗ[ℂ] ((a : Move (shapeIntegral s d) z 1) →
      Label (moved a) (admissible a) → ℂ),
      ∀ (U : UGroup d) v a,
        f (mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v)) a =
          rep (moved a) (admissible a) U (f v a) := by
  obtain ⟨e⟩ := letter_equiv s hd z hz
  refine ⟨(pack s d).trans (e.toLinearEquiv.trans (unpack _ _)), ?_⟩
  intro U v a
  have h := Representation.IntertwiningMap.isIntertwining (productRep (letter d z) (unitaryRep s d)) (constituents (shapeIntegral s d) z 1) e.toIntertwiningMap U (pack s d v)
  rw [product_apply] at h
  exact (congrArg (fun w => unpack (shapeIntegral s d) z w a) h).trans
    (sum_apply _ _ U _ a)

end FourierSchur.PieriLetter

end
end

-- Prefix Contents
section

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
    Extend (J d t i.castSucc) (J d t i) := by
  refine YoungIrrep.D_induction (fun j : Fin k => Extend (J d t j.castSucc) (J d t j)) ?_ ?_ i
  · intro j hj x y a b
    simp [J, HeckeUnits.d_zero hj,
      HeckeUnits.d_zero (show j.castSucc.val = 0 from hj)]
  intro a b h ha
  have hf := extend_family t k d a.val (by omega)
  have hm := (hf.mul ha).mul hf
  have h' : a.castSucc.val + 1 = b.castSucc.val := h
  intro x y i j
  simp only [J,HeckeUnits.jucys_step ht h',HeckeUnits.jucys_step ht h,
    map_add,map_mul,lift_generator _ _ ht,Fin.val_castSucc,Matrix.add_apply]
  unfold J at hm
  rw [hm x y i j, hf x y i j]
  split <;> simp

theorem traceLast_left {A : Mat (k+1) d} {B : Mat k d} (he : Extend A B)
    (M : Mat (k+1) d) : traceLast (A*M) = B * traceLast M := by
  ext x y
  simp only [traceLast,Matrix.of_apply,he.left,Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem traceLast_smul (z : ℂ) (M : Mat (k+1) d) :
    traceLast (z • M) = z • traceLast M := by
  ext x y
  simp [traceLast, Finset.mul_sum]

theorem traceLast_trace (M : Mat (k+1) d) : (traceLast M).trace = M.trace := by
  rw [Matrix.trace,Matrix.trace, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1) => Fin d)),
    Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem traceSuffix_trace (k n : ℕ) (M : Mat (k+n) d) :
    (traceSuffix k n M).trace = M.trace := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ih (traceLast M)).trans (traceLast_trace M)

theorem traceSuffix_eigen (ht : 0 < t) (k n : ℕ) (M : Mat (k+n) d)
    (i : Fin k) (z : ℂ) (h : J d t (Fin.castAdd n i) * M = z • M) :
    J d t i * traceSuffix k n M = z • traceSuffix k n M := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih (traceLast M)
    rw [← traceLast_left (extend_J d ht _), ← traceLast_smul]
    exact congrArg traceLast h

def projector (d : ℕ) (t : ℝ) (p : Path k) : Mat k d := lift k d t (unit p.2 p.2)

theorem J_unit (t : ℝ) (i : Fin k) {s : Shape k} (P Q : SYT s) :
    HeckeUnits.D i t * unit P Q = value i ⟨s,P⟩ t • unit P Q := by
  funext r
  by_cases h : r = s
  · subst r
    ext U V
    by_cases hu : U = P
    · subst U
      simp [unit_self,HeckeUnits.D,HeckeUnits.diagFamily,value]
    · simp [unit_self,HeckeUnits.D,HeckeUnits.diagFamily,Ne.symm hu]
  · simp [unit_other P Q h]

theorem projector_J (d : ℕ) (t : ℝ) (i : Fin k) (p : Path k) :
    projector d t p * J d t i = value i p t • projector d t p := by
  have he : unit p.2 p.2 * HeckeUnits.D i t = value i p t • unit p.2 p.2 := by
    funext r
    by_cases h : r = p.1
    · subst r
      ext U V
      by_cases hv : V = p.2
      · subst V
        simp [unit_self,HeckeUnits.D,HeckeUnits.diagFamily,value,mul_comm]
      · simp [unit_self,HeckeUnits.D,HeckeUnits.diagFamily,Ne.symm hv]
    · simp [unit_other _ _ h]
  rw [projector,J,← map_mul,he,map_smul]

theorem resolution (d k : ℕ) (t : ℝ) :
    ∑ p : Path k, projector d t p = 1 := by
  have he : ∑ p : Path k, unit p.2 p.2 = 1 := by
    rw [Fintype.sum_sigma]
    funext r
    rw [Finset.sum_apply, Finset.sum_eq_single r]
    · ext i j
      simp [Finset.sum_apply, Matrix.sum_apply, unit_self, Matrix.single_apply, Matrix.one_apply,
        ite_and, eq_comm]
    · intro s _ hs
      simp [Finset.sum_apply,unit_other _ _ hs.symm]
    · simp
  unfold projector
  rw [← map_sum,he,map_one]

def Owns (t : ℝ) (p : Path k) (M : Mat k d) : Prop :=
  ∀ i, J d t i * M = value i p t • M

theorem Owns.orthogonal (ht : 0 < t) {p : Path k} {M : Mat k d}
    (h : Owns t p M) (u : Path k) (hu : u ≠ p) : projector d t u * M = 0 := by
  obtain ⟨i,hi⟩ := HeckeUnits.separate hu
  have hn : value i u t ≠ value i p t :=
    Complex.ofReal_injective.ne ((HeckeUnits.eigen_injective ht).ne hi)
  have he : (value i u t - value i p t) • (projector d t u * M) = 0 := by
    rw [sub_smul, ← Matrix.smul_mul, ← projector_J d t i u, Matrix.mul_assoc,
      h, Matrix.mul_smul,sub_self]
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)

theorem Owns.self (ht : 0 < t) {p : Path k} {M : Mat k d}
    (h : Owns t p M) : projector d t p * M = M := by
  conv_rhs => rw [← Matrix.one_mul M, ← resolution d k t, Finset.sum_mul]
  exact (Finset.sum_eq_single p (fun u _ hu => h.orthogonal ht u hu)
    (fun h' => (h' (Finset.mem_univ p)).elim)).symm

theorem Owns.selected (ht : 0 < t) {p : Path k} {M : Mat k d}
    (h : Owns t p M) :
    lift k d t (ResidualTrace.select k (HighestWeight.shapeWeight p.1 d)) * M = M := by
  have he : ResidualTrace.select k (HighestWeight.shapeWeight p.1 d) * unit p.2 p.2 =
      unit p.2 p.2 := by
    funext r
    rw [ResidualTrace.select_mul]
    split
    · rfl
    · rename_i hn
      exact (unit_other _ _ (fun e => hn (congrArg (fun a => HighestWeight.shapeWeight a d) e))).symm
  have h' := h.self ht
  unfold projector at h'
  conv_lhs => rw [← h', ← Matrix.mul_assoc, ← map_mul, he]
  exact h'

/-- Truncation of a path is the joint content label of the prefix. -/
def initial (k n : ℕ) (p : Path (k+n)) : Path k :=
  ⟨YoungPrefix.shape (Nat.le_add_right k n) p.2, YoungPrefix.path (Nat.le_add_right k n) p.2⟩

theorem height_initial (k n : ℕ) (p : Path (k+n)) : height (initial k n p).1 ≤ height p.1 := by
  apply Finset.sup_le
  intro x hx
  let c := YoungPrefix.embed (Nat.le_add_right k n) p.2 ⟨x,hx⟩
  have h : c.val.1.val + 1 ≤ height p.1 := Finset.le_sup
    (f := fun a : Fin (k+n) × Fin (k+n) => a.1.val + 1) c.property
  unfold c at h
  rw [YoungPrefix.embed_val] at h
  exact h

theorem Owns.initial (ht : 0 < t) (k n : ℕ) {p : Path (k+n)} {M : Mat (k+n) d}
    (h : Owns t p M) :
    Owns t (initial k n p) (traceSuffix k n M) := by
  intro i
  apply traceSuffix_eigen ht
  exact h (Fin.castAdd n i)

end FourierSchur.PrefixContents

end
end

-- Residual Law
section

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
      if a ∈ below l then c * stripWeight l a z else 0 := by
  have he (v : Fin d → ℂ) :
      (∑ i : Index k d, coeff C ht A z i * schur (label i) v) =
      ∑ j : ↥(below l), (c * stripWeight l j.val z) * schur j.val v := by
    rw [← trace_expand C ht A, h v, Finset.mul_sum, ← Finset.sum_attach]
    simp only [Finset.univ_eq_attach, mul_assoc]
  rw [SchurIndependent.compare label (fun j : ↥(below l) => j.val)
    (fun i => shapeWeight_antitone i.2.val _) (fun j => Branching.dominant_below hl j.property)
    _ _ he a ha]
  by_cases hmem : a ∈ below l
  · rw [if_pos hmem, Finset.sum_eq_single (⟨a,hmem⟩ : ↥(below l))]
    · simp
    · intro b _ hb
      exact if_neg (fun h => hb (Subtype.ext h))
    · simp
  rw [if_neg hmem]
  apply Finset.sum_eq_zero
  intro b _
  exact if_neg (fun hb : b.val = a => hmem (hb ▸ b.property))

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
        schur a (v ∘ C.r) / schur (shapeWeight s (d+1)) v) else 0 := by
  obtain ⟨A,rfl,hA⟩ := hM
  let c : ℂ := ∑ r : Good k (d+1),
    if shapeWeight r.val (d+1) = shapeWeight s (d+1) then (A r.val).trace else 0
  have hc (w : Fin (d+1) → ℂ) :
      (D k w * lift k (d+1) t A).trace = c * schur (shapeWeight s (d+1)) w := by
    have h := trace_select ht w A (shapeWeight s (d+1))
    rwa [hA] at h
  have h := compare_coeff C ht A (v (C.l 0)) _ (shapeWeight_antitone s (d+1)) c
    (by intro w; rw [hc, placed_schur C s hd]) a ha
  conv_lhs => rw [← placed_eq C v, measure_expand C ht A, h]
  rw [hc]
  split
  · field_simp
  · simp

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
    schur l (fun i => (v i : ℂ)) = (schur l v : ℝ) := by
  induction d with
  | zero => simp [schur]
  | succ d ih =>
    rw [schur, schur, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Branching.stripWeight_eq ha, Branching.stripWeight_eq ha, Complex.ofReal_mul,
      Complex.ofReal_pow, ih a (fun i => v i.castSucc)]

theorem schur_weight {q : ℝ} (hq : 0 < q) (hq' : q < 1) (l : RowCut.Shape)
    (hl : Antitone l) (d : ℕ) :
    schur (RowCut.trunc d l) (weights q d) = (RowCut.Z d q l : ℂ) := by
  rw [← RowCut.principal_specialization_asc d hq hq' hl]
  exact schur_real _ _

theorem schur_weight_ne {q : ℝ} (hq : 0 < q) (hq' : q < 1) (s : Shape k) (d : ℕ) :
    schur (shapeWeight s d) (weights q d) ≠ 0 := by
  change schur (RowCut.trunc d (lengths s)) _ ≠ _
  rw [schur_weight hq hq' _ (lengths_mono s)]
  exact Complex.ofReal_ne_zero.mpr (RowCut.Z_pos hq hq' (lengths_mono s) d).ne'

theorem schur_shift {q : ℝ} (hq : 0 < q) (hq' : q < 1) (a : Fin d → ℕ)
    (ha : Antitone a) :
    schur a (weights q (d+1) ∘ (smallest d).r) =
      ((q ^ (∑ i, a i) * RowCut.Z d q (RowCut.pad a) : ℝ) : ℂ) := by
  have hw : weights q (d+1) ∘ (smallest d).r =
      fun i => (↑(q * RowCut.ascVars d q i) : ℂ) := by
    funext i
    change ((q ^ (i.val+1) : ℝ):ℂ) = _
    rw [pow_succ']
    rfl
  rw [hw, schur_real a (fun i => q * RowCut.ascVars d q i), RowCut.schur_homogeneous,
    ← RowCut.principal_specialization_asc d hq hq' (RowCut.pad_antitone ha), RowCut.trunc_pad]

theorem smallest_measure (ht : 0 < t) (s : Shape k) (hs : height s ≤ d+1)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (M : Mat k (d+1))
    (hM : Supported t (shapeWeight s (d+1)) (weights q (d+1)) M)
    (a : Fin d → ℕ) (ha : Antitone a) :
    measure (smallest d) t a M = if a ∈ below (shapeWeight s (d+1)) then
      M.trace * (RowCut.prob d q (lengths s) (RowCut.pad a) : ℂ) else 0 := by
  rw [measure_supported (smallest d) ht s hs _ M hM (schur_weight_ne hq hq' s _) a ha]
  split
  · rename_i h
    have hw : weights q (d+1) ((smallest d).l 0) = 1 := by simp [weights, smallest]
    have hp : ∑ i ∈ Finset.range d, RowCut.pad a i = ∑ i, a i := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [RowCut.pad]
    have ht' : shapeWeight s (d+1) = RowCut.trunc (d+1) (lengths s) := rfl
    rw [hw, Branching.stripWeight_eq h, one_pow, one_mul, schur_shift hq hq' a ha,
      ht',schur_weight hq hq' _ (lengths_mono s), RowCut.prob, hp, Complex.ofReal_div]
  · rfl

theorem largest_measure (ht : 0 < t) (s : Shape k) (hs : height s ≤ d+1)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (M : Mat k (d+1))
    (hM : Supported t (shapeWeight s (d+1)) (weights q (d+1)) M)
    (a : Fin d → ℕ) (ha : Antitone a) :
    measure (largest d) t a M = if a ∈ below (shapeWeight s (d+1)) then
      M.trace * (RowCut.largeProb d q (lengths s) (RowCut.pad a) : ℂ) else 0 := by
  rw [measure_supported (largest d) ht s hs _ M hM (schur_weight_ne hq hq' s _) a ha]
  split
  · rename_i h
    have hw : weights q (d+1) ((largest d).l 0) = ((q^d : ℝ) : ℂ) := by
      simp [weights, largest, AlphabetMask.high]
    have hv : weights q (d+1) ∘ (largest d).r = weights q d := rfl
    have hp : ∑ i ∈ Finset.range d, RowCut.pad a i = ∑ i, a i := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp [RowCut.pad]
    have ht' : shapeWeight s (d+1) = RowCut.trunc (d+1) (lengths s) := rfl
    have he := schur_weight hq hq' _ (RowCut.pad_antitone ha) d
    rw [RowCut.trunc_pad] at he
    rw [hw, hv, Branching.stripWeight_eq h, he, ht', schur_weight hq hq' _ (lengths_mono s),
      RowCut.largeProb, hp, ← Fin.sum_univ_eq_sum_range, pow_mul, Complex.ofReal_div,
      Complex.ofReal_mul]
    simp only [Complex.ofReal_pow,RowCut.trunc]
  · rfl

end FourierSchur.ResidualLaw

end
end
