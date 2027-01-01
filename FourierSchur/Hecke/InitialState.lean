import FourierSchur.Hecke.Prefix
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Interactions.CommutatorIdentity
import Mathlib.Analysis.CStarAlgebra.Spectrum
import FourierSchur.SchurTransform.TrimmingCost
import Mathlib.Data.BitVec
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Interactions.PhaseLogBounds
import FourierSchur.CircuitPrimitives.CapacityInput

-- Hecke Initial
section

/-! D.5. The compression obtained by appending copies of the largest
letter is supported on the two prescribed prefix paths. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeInitial
open Tableaux HeckeTensor HeckeCharacter Matrix
open HeckeUnits (Path)
open AlphabetMask (high Mask)
variable {k n d : ℕ} {t : ℝ}

def mask (k n : ℕ) : Mask (k+n) 1 k :=
  ⟨fun i => if h : i.val < k then Sum.inr ⟨i.val,h⟩ else Sum.inl 0, by
    constructor
    · intro i j a b h ha hb
      split at ha <;> try contradiction
      split at hb <;> try contradiction
      rw [← Sum.inr.inj ha, ← Sum.inr.inj hb]
      exact h
    · intro a
      exact ⟨Fin.castAdd n a, dif_pos a.isLt⟩⟩

theorem mask_slot (n : ℕ) (i : Fin k) :
    (mask k n).val (Fin.castAdd n i) = Sum.inr i :=
  dif_pos i.isLt

/-- Append n copies of the largest letter. -/
def J (n : ℕ) (x : Word k d) : Word (k+n) (d+1) :=
  Hecke.fill (high 1 d).l (high 1 d).r (mask k n).val x

theorem J_slot (n : ℕ) (x : Word k d) (i : Fin k) :
    J n x (Fin.castAdd n i) = (x i).castSucc := by
  rw [J, Hecke.fill, mask_slot]
  rfl

theorem J_last (n : ℕ) (x : Word k d) (j : Fin n) :
    J n x (Fin.natAdd k j) = Fin.last d := by
  have h : (mask k n).val (Fin.natAdd k j) = Sum.inl 0 :=
    dif_neg (show ¬ k+j.val < k by omega)
  rw [J, Hecke.fill, h]
  rfl

theorem J_exchange (n : ℕ) (x : Word k d) (i j : Fin k) :
    Hecke.exchange (Fin.castAdd n i) (Fin.castAdd n j) (J n x) =
      J n (Hecke.exchange i j x) :=
  (mask k n).property.exchange_fill _ _ x (mask_slot n i) (mask_slot n j)

theorem compress_mem (ht : 0 < t) (k n d : ℕ) (A : Blocks (k+n)) :
    ∃ B : Blocks k, (lift (k+n) (d+1) t A).submatrix (J n) (J n) = lift k d t B := by
  let C := high 1 d
  let u := mask k n
  have h := Hecke.split_block (t:ℂ) C.hl C.hr C.sep u.property u.property
    (HeckeSpan.span_of_lift (realization (k+n) (d+1)) ht A)
  obtain ⟨B,hB⟩ := HeckeSpan.lift_of_span (realization k d) ht h
  refine ⟨B, ?_⟩
  ext x y
  have e := congrFun (hB (Pi.single y 1)) x
  rw [HeckeSplit.inject_single C u, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at e
  exact e

/-- The restriction of every row action to words ending in the fixed suffix. -/
def Acts (n : ℕ) (A : Mat (k+n) (d+1)) (B : Mat k d) : Prop :=
  ∀ f : Word (k+n) (d+1) → ℂ, (A *ᵥ f) ∘ J n = B *ᵥ (f ∘ J n)

theorem Acts.add {A B : Mat (k+n) (d+1)} {U V : Mat k d} (ha : Acts n A U)
    (hb : Acts n B V) : Acts n (A+B) (U+V) := by
  intro f
  rw [Matrix.add_mulVec, Matrix.add_mulVec, ← ha, ← hb]
  rfl

theorem Acts.mul {A B : Mat (k+n) (d+1)} {U V : Mat k d} (ha : Acts n A U)
    (hb : Acts n B V) : Acts n (A*B) (U*V) := by
  intro f
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, hb]

theorem Acts.compress {A : Mat (k+n) (d+1)} {U : Mat k d} (ha : Acts n A U)
    (M : Mat (k+n) (d+1)) :
    (A*M).submatrix (J n) (J n) = U * M.submatrix (J n) (J n) := by
  ext x y
  exact congrFun (ha (fun z => M z (J n y))) x

theorem acts_family (n d : ℕ) (t : ℝ) {i j : Fin k} (h : i.val+1 = j.val) :
    Acts n (family t (k+n) (d+1) i.val) (family t k d i.val) := by
  have h' : (Fin.castAdd n i).val + 1 = (Fin.castAdd n j).val := h
  intro f
  change (family t (k+n) (d+1) (Fin.castAdd n i).val *ᵥ f) ∘ J n = _
  rw [family_adj _ _ h',family_adj _ _ h,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  funext x
  simp [Hecke.tensor_apply, J_slot, J_exchange, Hecke.diagonal]

theorem acts_J (ht : 0 < t) (n d : ℕ) (i : Fin k) :
    Acts n (PrefixContents.J (d+1) t (Fin.castAdd n i)) (PrefixContents.J d t i) := by
  refine YoungIrrep.D_induction (fun i : Fin k =>
    Acts n (PrefixContents.J (d+1) t (Fin.castAdd n i)) (PrefixContents.J d t i)) ?_ ?_ i
  · intro j hj f
    simp [PrefixContents.J, HeckeUnits.d_zero hj,
      HeckeUnits.d_zero (show (Fin.castAdd n j).val = 0 from hj)]
  intro a b h ha
  have h' : (Fin.castAdd n a).val+1 = (Fin.castAdd n b).val := h
  have hf := acts_family n d t h
  simp only [PrefixContents.J, HeckeUnits.jucys_step ht h', HeckeUnits.jucys_step ht h,
    map_add,map_mul,lift_generator _ _ ht,Fin.val_castAdd]
  exact ((hf.mul ha).mul hf).add hf

theorem compress_left (ht : 0 < t) (k n d : ℕ) {s : Shape (k+n)} (P Q : SYT s) :
    PrefixContents.projector d t (PrefixContents.initial k n ⟨s,P⟩) *
      (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) =
      (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) := by
  apply PrefixContents.Owns.self ht
  intro i
  rw [← (acts_J ht n d i).compress, PrefixContents.J, ← map_mul,
    PrefixContents.J_unit, map_smul]
  rfl

theorem compress_right (ht : 0 < t) (k n d : ℕ) {s : Shape (k+n)} (P Q : SYT s) :
    (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) *
      PrefixContents.projector d t (PrefixContents.initial k n ⟨s,Q⟩) =
      (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) := by
  have e := congrArg Matrix.conjTranspose (compress_left ht k n d Q P)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_submatrix,
    PrefixContents.projector, HeckeCharacter.unit_star _ ht] at e
  exact e

theorem sandwich {r : Shape k} (P Q : SYT r) (B : Blocks k) :
    unit P P * B * unit Q Q = B r P Q • unit P Q := by
  funext s
  by_cases h : s = r
  · subst s
    rw [Pi.mul_apply, Pi.mul_apply, Pi.smul_apply, unit_self, unit_self,
      unit_self, Matrix.single_mul_mul_single]
    simp
  · simp [Pi.mul_apply, unit_other _ _ h]

theorem initial (ht : 0 < t) {s : Shape (k+n)} {r : Shape k}
    (P Q : SYT s) (P' Q' : SYT r)
    (hP : PrefixContents.initial k n ⟨s,P⟩ = ⟨r,P'⟩)
    (hQ : PrefixContents.initial k n ⟨s,Q⟩ = ⟨r,Q'⟩) :
    ∃ α : ℂ, (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) =
      α • lift k d t (unit P' Q') := by
  obtain ⟨B,hB⟩ := compress_mem ht k n d (unit P Q)
  have hl := compress_left ht k n d P Q
  have hr := compress_right ht k n d P Q
  rw [hP, hB] at hl
  rw [hQ, hB] at hr
  refine ⟨B r P' Q', ?_⟩
  rw [hB, ← map_smul, ← sandwich, map_mul, map_mul]
  exact ((congrArg (fun X => X * lift k d t (unit Q' Q')) hl).trans hr).symm

theorem initial_different (ht : 0 < t) (k n d : ℕ) {s : Shape (k+n)}
    (P Q : SYT s) (h : YoungPrefix.shape (Nat.le_add_right k n) P ≠
      YoungPrefix.shape (Nat.le_add_right k n) Q) :
    (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) = 0 := by
  obtain ⟨B,hB⟩ := compress_mem ht k n d (unit P Q)
  have hl := compress_left ht k n d P Q
  have hr := compress_right ht k n d P Q
  rw [hB] at hl hr ⊢
  let p := PrefixContents.initial k n ⟨s,P⟩
  let q := PrefixContents.initial k n ⟨s,Q⟩
  have hn : p.1 ≠ q.1 := h
  have he : unit p.2 p.2 * B * unit q.2 q.2 = 0 := by
    funext r
    by_cases e : r = p.1
    · subst r; simp [Pi.mul_apply, unit_other _ _ hn]
    · simp [Pi.mul_apply, unit_other _ _ e]
  calc
    _ = lift k d t (unit p.2 p.2 * B * unit q.2 q.2) := by
      rw [map_mul, map_mul]
      exact ((congrArg (fun X => X * lift k d t (unit q.2 q.2)) hl).trans hr).symm
    _ = 0 := by rw [he, map_zero]

end FourierSchur.HeckeInitial

end
end

-- Cut Width Cartan
section

/-! # The component of highest weight a + b

An alternant coefficient computes the highest summand in the product
of two Schur characters. This proof works directly at every deformation
parameter and also supplies the auxiliary joint support in Lemma 5.6. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthCartan
open Tableaux SchurIndependent Branching HeckeTensor HeckeCharacter ResidualTrace Matrix
open HighestWeight (shapeWeight shapeWeight_antitone weight highest)
variable {d k n : ℕ} {a : Fin d → ℕ} {b : Shape n} {t : ℝ}

theorem leading (ha : Antitone a) (hb : height b ≤ d)
    (σ : Equiv.Perm (Fin d)) (G : SSYT b d) :
    (shifted a ∘ σ.symm) + weight G = shifted (a + shapeWeight b d) ↔
      σ = 1 ∧ G = highest b hb := by
  constructor
  · intro h
    have h' (i : Fin d) : shifted a (σ.symm i) + weight G i =
        shifted a i + shapeWeight b d i := by
      have e := congrFun h i
      simp only [Pi.add_apply, Function.comp_apply, shifted] at e
      unfold shifted
      omega
    have he : ∀ i, σ.symm i = i := by
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        have hsum : ∑ j ∈ Finset.Iio i, weight G j = ∑ j ∈ Finset.Iio i, shapeWeight b d j := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hh := h' j
          rw [ih j (Finset.mem_Iio.mp hj)] at hh
          exact Nat.add_left_cancel hh
        have hdom := HighestWeight.weight_dominance G i
        rw [← Finset.Iio_insert, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          hsum] at hdom
        rcases lt_trichotomy (σ.symm i) i with hlt|heq|hgt
        · exact (hlt.ne (σ.symm.injective (ih _ hlt))).elim
        · exact heq
        · have hgap := shifted_strict ha hgt
          have := h' i
          omega
    have hw : weight G = shapeWeight b d := by
      funext i
      have hh := h' i
      rw [he] at hh
      exact Nat.add_left_cancel hh
    refine ⟨?_, HighestWeight.unique_highest G hb hw⟩
    apply Equiv.ext
    intro i
    simpa using (he (σ i)).symm
  · rintro ⟨rfl,rfl⟩
    rw [HighestWeight.highest_weight]
    funext i
    change shifted a i + shapeWeight b d i = _
    simp [shifted, add_right_comm]

def cartanPoly (a : Fin d → ℕ) (b : Shape n) : (Fin d → ℕ) →₀ ℂ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ G : SSYT b d,
    Finsupp.single ((shifted a ∘ σ.symm) + weight G) ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem cartan_coeff (ha : Antitone a) (hb : height b ≤ d) :
    (Finsupp.lapply (R := ℂ) (shifted (a + shapeWeight b d))) (cartanPoly a b) = 1 := by
  simp only [cartanPoly, map_sum, Finsupp.lapply_apply, Finsupp.single_apply, leading ha hb]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro σ _ h; simp [h]
  · simp

theorem cartan_eval (a : Fin d → ℕ) (b : Shape n) (x : Fin d → ℂ) :
    evalPoly d (cartanPoly a b) x = alternant a x * character b x := by
  rw [← eval_poly]
  simp only [evalPoly,cartanPoly,poly,map_sum,Finsupp.linearCombination_single,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul, character]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G _
  rw [mul_assoc]
  congr 1
  change (∏ i, x i ^ (((shifted a ∘ σ.symm) + weight G) i)) =
    (∏ i, x i ^ shifted a (σ.symm i)) * _
  simp [pow_add, Finset.prod_mul_distrib]

theorem cartan_sum (ht : 0 < t) (ha : Antitone a) (hb : height b ≤ d)
    (A : Blocks k)
    (hA : ∀ x : Fin d → ℂ, (D k x * lift k d t A).trace = schur a x * character b x) :
    (∑ r : Good k d, if shapeWeight r.val d = a + shapeWeight b d then
      (A r.val).trace else 0) = 1 := by
  have hh : (∑ r : Good k d, (A r.val).trace • poly (shapeWeight r.val d)) = cartanPoly a b := by
    apply eval_injective d
    funext x
    rw [weighted_eval (fun i : Good k d => shapeWeight i.val d)
      (fun i => shapeWeight_antitone i.val d), cartan_eval,
      schur_alternant a ha, mul_assoc, ← hA x, trace_all ht]
  rw [← weighted_coeff (fun i : Good k d => shapeWeight i.val d)
      (fun i => shapeWeight_antitone i.val d) _
      (a + shapeWeight b d) (fun _ _ h => Nat.add_le_add (ha h) (shapeWeight_antitone b d h)),
    hh, cartan_coeff ha hb]

end FourierSchur.CutWidthCartan

end
end

-- Small Fourier
section

/-! Lemma A.7. Normalization and the inverse-content moment without using
a hook-length formula. Take the same inverse Fourier row on two translated
copies of the subgroup. Their inner product is one for the identity and
zero for distinct cosets. Evaluate it again in the extended tableau basis. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset YoungForm
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

theorem rows (L M : FourierLabel k) :
    (∑ g, Tableaux.fourier (young k) L g * Tableaux.fourier (young k) M g) =
      if L = M then 1 else 0 := by
  have h := congrArg (fun A : Matrix (FourierLabel k) (FourierLabel k) ℝ => A L M)
    (YoungComplete.young_unitary (young k)).1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

theorem columns (g t : Perm k) :
    (∑ L, Tableaux.fourier (young k) L g * Tableaux.fourier (young k) L t) =
      if g = t then 1 else 0 := by
  have h := congrArg (fun A : Matrix (Perm k) (Perm k) ℝ => A g t)
    (YoungComplete.young_unitary (young k)).2
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

def slice (r : Perm (k+1)) (L : FourierLabel k) (M : FourierLabel (k+1)) : ℝ :=
  ∑ g, Tableaux.fourier (young (k+1)) M (r * lift g) * Tableaux.fourier (young k) L g

theorem slice_entry (h : Covers μ s) (r : Perm (k+1)) (L : FourierLabel k)
    (U : SYT s) (T : SYT μ) :
    slice r L ⟨s,U,grow h T⟩ =
      ∑ P : SYT μ, ((young (k+1)).rho s r U (grow h P) * coefficient μ s) *
        (if (⟨μ,P,T⟩ : FourierLabel k) = L then 1 else 0) := by
  simp only [slice, matrix_entry, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  rw [← rows, mul_sum]
  exact sum_congr rfl (fun g _ => by ring)

theorem slice_at (h : Covers μ s) (r : Perm (k+1)) (U : SYT s) (P Q : SYT μ) :
    slice r ⟨μ,P,Q⟩ ⟨s,U,grow h Q⟩ = (young (k+1)).rho s r U (grow h P) * coefficient μ s := by
  have he (T : SYT μ) : (⟨μ,T,Q⟩ : FourierLabel k) = ⟨μ,P,Q⟩ ↔ T = P := by
    constructor
    · intro e
      exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj e).2 : (T,Q) = (P,Q))
    · exact fun e => by rw [e]
  simp [slice_entry h, he]

theorem slice_support (L : FourierLabel k) (M : FourierLabel (k+1))
    (hoff : ∀ t : Up L.1, M ≠ pair ⟨L,t⟩) : slice 1 L M = 0 := by
  rcases M with ⟨s,U,V⟩
  rw [← grow_preceding V, slice_entry]
  apply sum_eq_zero
  intro P _
  split_ifs with he
  · subst L
    rw [map_one, Matrix.one_apply, if_neg, zero_mul, zero_mul]
    intro hU
    apply hoff ⟨s,pred_cover V⟩
    rw [hU]
    change _ = (⟨s,grow (pred_cover V) P,grow (pred_cover V)
      (YoungPrefix.path (Nat.le_succ k) V)⟩ : FourierLabel (k+1))
    rw [grow_preceding]
  · rw [mul_zero]

def overlap (r : Perm (k+1)) (L : FourierLabel k) : ℝ :=
  ∑ M, slice 1 L M * slice r L M

theorem overlap_tableaux (r : Perm (k+1)) (P Q : SYT μ) :
    overlap r ⟨μ,P,Q⟩ =
      ∑ t : Up μ, probability μ t.val *
        (young (k+1)).rho t.val r (grow t.property P) (grow t.property P) := by
  let f : Up μ → FourierLabel (k+1) := fun t => pair ⟨⟨μ,P,Q⟩,t⟩
  have hf : Function.Injective f := by
    intro t u e
    exact Subtype.ext (congrArg Sigma.fst e)
  rw [overlap, sum_along hf]
  · apply sum_congr rfl
    intro t _
    unfold f pair
    rw [slice_at, slice_at, map_one, Matrix.one_apply_eq, ← coefficient_sq]
    ring
  · intro M hM
    rw [slice_support _ _ hM, zero_mul]

theorem overlap_group (r : Perm (k+1)) (L : FourierLabel k) :
    overlap r L = ∑ g, Tableaux.fourier (young k) L g *
      ∑ t, (if lift g = r * lift t then 1 else 0) * Tableaux.fourier (young k) L t := by
  unfold overlap
  simp only [slice, one_mul, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← columns, sum_mul, mul_sum]
  exact sum_congr rfl (fun M _ => by ring)

theorem overlap_one (L : FourierLabel k) : overlap 1 L = 1 := by
  have hi : Function.Injective (lift (k := k)) := by
    intro a b e
    exact congrArg Prod.snd (Errors.insertDigit_bijective k |>.injective
      (show Errors.insertDigit (Fin.last k,a) = Errors.insertDigit (Fin.last k,b) from e))
  simpa [one_mul, hi.eq_iff, rows] using overlap_group 1 L

theorem overlap_off (r : Perm (k+1)) (hr : r (Fin.last k) ≠ Fin.last k)
    (L : FourierLabel k) : overlap r L = 0 := by
  have he (g t : Perm k) : lift g ≠ r * lift t := by
    intro e
    have hx := DFunLike.congr_fun e (Fin.last k)
    rw [Equiv.Perm.mul_apply, lift_last, lift_last] at hx
    exact hr hx.symm
  simp [overlap_group, he]

theorem total (μ : Shape k) : ∑ t : Up μ, probability μ t.val = 1 := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt μ
  simpa only [map_one, Matrix.one_apply_eq, mul_one, overlap_one] using
    (overlap_tableaux 1 P P).symm

theorem normalization (μ : Shape k) : ∑ t : Up μ, (coefficient μ t.val)^2 = 1 := by
  simp only [coefficient_sq, total]

theorem generation_diagonal (s : Shape k) (T : SYT s) (i j : Fin k) (h : i ≠ j) :
    generator s i j T T = (axial T i j : ℝ)⁻¹ := by
  have he : T.val ≠ T.val.trans (Equiv.swap i j) := by
    intro e
    have hi := DFunLike.congr_fun e (T.val.symm i)
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at hi
    exact h hi
  rw [generator, Matrix.of_apply, if_pos rfl, if_neg he, add_zero]

theorem moment {μ : Shape (k+1)} (P : SYT μ) :
    ∑ t : Up μ, probability μ t.val /
      ((content (extra t.property) - content (P.val.symm (Fin.last k)) : ℤ) : ℝ) = 0 := by
  let i := (Fin.last k).castSucc
  let j := Fin.last (k+1)
  have hij : i ≠ j := Fin.castSucc_ne_last _
  have hr : Equiv.swap i j (Fin.last (k+1)) ≠ Fin.last (k+1) := by
    change Equiv.swap i j j ≠ j
    rw [Equiv.swap_apply_right]
    exact hij
  rw [← overlap_off _ hr ⟨μ,P,P⟩, overlap_tableaux]
  apply sum_congr rfl
  intro t _
  rw [(young _).adjacent _ i j (show i.val+1 = j.val from rfl),
    generation_diagonal _ _ _ _ hij, div_eq_mul_inv, axial]
  unfold i j
  rw [grow_inv_last, grow_inv]
  rfl

end FourierSchur.SmallFourier

end
end

-- Small Fourier Layer
section

/-! Lemma A.7. The preceding Fourier transform is applied once, outside
the layer destined for amplitude amplification. Prove uniform overlap for
two independent vectors, not just the success probability on basis inputs. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset YoungForm WithLp
open scoped Classical Matrix
variable {k : ℕ}

theorem transform_eq (x : Perm k → ℂ) :
    transform x = Coherent.block (Fin.last k) *ᵥ x := by
  funext L
  rw [transform, Matrix.mulVec, dotProduct]
  exact sum_congr rfl (fun g _ => by rw [Coherent.block_entry]; rfl)

theorem transform_norm (x : Perm k → ℂ) :
    ∑ L, ‖transform x L‖^2 = ∑ g, ‖x g‖^2 := by
  rw [transform_eq]
  have h := congrArg (fun r : ℝ => r^2)
    (Orthogonality.norm_mulVec (Coherent.block (Fin.last k)) (YoungComplete.young_gram (young k)).2 x)
  simp only [EuclideanSpace.norm_sq_eq] at h
  exact h

theorem transform_surjective (k : ℕ) : Function.Surjective (transform (k := k)) := by
  intro z
  let F := Coherent.block (Fin.last k)
  have he : F * Fᴴ = 1 := (YoungComplete.young_gram (young k)).1
  refine ⟨Fᴴ *ᵥ z, ?_⟩
  rw [transform_eq, Matrix.mulVec_mulVec, he, Matrix.one_mulVec]

def source (x : Perm (k+1) → ℂ) (i : Fin (k+1)) : FourierLabel k → ℂ :=
  transform (fun g => x (cycle i * lift g))

def target (x : Perm (k+1) → ℂ) (_ : Fin (k+1)) (L : FourierLabel (k+1)) : ℂ :=
  (uniform k : ℂ) * transform x L

def layer (z : Fin (k+1) → FourierLabel k → ℂ) (i : Fin (k+1)) : FourierLabel (k+1) → ℂ :=
  action (cycle i) (branch (z i))

theorem layer_source (x : Perm (k+1) → ℂ) : layer (source x) = prepare x := rfl

theorem source_norm (x : Perm (k+1) → ℂ) :
    ∑ i, ∑ L, ‖source x i L‖^2 = ∑ g, ‖x g‖^2 := by
  simp only [source, transform_norm]
  exact (sum_digits (fun g => ‖x g‖^2)).symm

theorem uniform_sq (k : ℕ) : uniform k ^ 2 = (k+1:ℝ)⁻¹ := by
  rw [uniform, inv_pow, Real.sq_sqrt (by positivity)]

theorem uniform_mass (k : ℕ) : ∑ _ : Fin (k+1), uniform k ^ 2 = 1 := by
  rw [uniform_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

theorem target_norm (x : Perm (k+1) → ℂ) :
    ∑ i, ∑ L, ‖target x i L‖^2 = ∑ g, ‖x g‖^2 := by
  rw [sum_comm]
  simp only [target, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← sum_mul, uniform_mass, one_mul, transform_norm]

theorem layer_norm (z : Fin (k+1) → FourierLabel k → ℂ) :
    ∑ i, ∑ L, ‖layer z i L‖^2 = ∑ i, ∑ L, ‖z i L‖^2 := by
  apply sum_congr rfl
  intro i _
  obtain ⟨x,hx⟩ := transform_surjective k (z i)
  let v := fun g : Perm (k+1) => if (Errors.removeDigit k g).1 = i then x (Errors.removeDigit k g).2 else 0
  have hv (j : Fin (k+1)) (g : Perm k) : v (cycle j * lift g) = if j = i then x g else 0 := by
    rw [← insert_eq]
    have he : Errors.removeDigit k (Errors.insertDigit (j,g)) = (j,g) :=
      (Errors.removeDigit k).apply_symm_apply _
    simp only [v,he]
  have hL : layer z i = transform v := by
    funext L
    rw [layer, ← hx, one_digit]
    conv => rhs; rw [transform, sum_digits]
    simp only [hv, mul_ite, mul_zero]
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  rw [hL, transform_norm, ← hx, transform_norm, sum_digits]
  rw [sum_eq_single i]
  · simp [hv]
  · intro j _ hji
    simp [hv,hji]
  · simp

theorem prepare_norm (x : Perm (k+1) → ℂ) :
    ∑ i, ∑ L, ‖prepare x i L‖^2 = ∑ g, ‖x g‖^2 := by
  rw [← layer_source, layer_norm, source_norm]

theorem project_norm (x : Perm (k+1) → ℂ) :
    ∑ L, ‖project (prepare x) L‖^2 = (k+1:ℝ)⁻¹ * ∑ g, ‖x g‖^2 := by
  simp only [projected, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    uniform_sq, ← mul_sum, transform_norm]

theorem success (x y : Perm (k+1) → ℂ) :
    ∑ i, ∑ L, star (target x i L) * prepare y i L =
      (uniform k : ℂ) * ∑ i, ∑ L, star (target x i L) * target y i L := by
  have hu : ∑ _ : Fin (k+1), (uniform k : ℂ)^2 = 1 := by
    exact_mod_cast uniform_mass k
  simp only [target]
  rw [sum_comm]
  conv => rhs; arg 2; rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl
  intro L _
  rw [← mul_sum, induction_step]
  calc
    _ = (∑ _ : Fin (k+1), (uniform k : ℂ)^2) *
        (star ((uniform k : ℂ) * transform x L) * transform y L) := by rw [hu, one_mul]
    _ = _ := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      ring

end FourierSchur.SmallFourier

end
end

-- Grid Grover Pipeline
section

/-! # Lemma E.1, physical synthesis of the flagged amplitude-amplification procedure -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverPipeline
open Model Control ExactThree MPSControl BitCircuit ElementaryFixed

theorem compile {I : Type} [Encoding I] {n b d K p : ℕ}
    (hp : 1 ≤ p)
    (f : (BitVec n × BitVec n) × (BitVec b × I) → C d) (hf : HasCost f K)
    (aux : Bits b → I) (c : Circuit (n+n)) (ψ : Space (n+n))
    (hc : run c (ket (zeroBits (n+n))) = ψ)
    (v z : Bits b → Space (n+n)) (δ ε : ℝ) (hε : 0 ≤ ε)
    (hflag : ∀ i : Bits b, ∀ x : BitVec n × BitVec n,
      ‖cv (f (x,GridFlagAux.bitvec b i,aux i))‖ ≤ 1)
    (hs : ∀ i : Bits b, ∀ x : BitVec n × BitVec n,
      ψ (code x) * (cv (f (x,GridFlagAux.bitvec b i,aux i))/2) =
        (Real.sin (GridAmplification.angle p):ℂ) * v i (code x))
    (hd : ∀ i, ‖v i-z i‖ ≤ δ)
    (he : ∀ i, (4*Real.pi+1)*(δ+|1-‖z i‖|)+δ ≤ ε) :
    ∃ t, t ≤ GridFlag.cost (n+n) (b+width I) d K ∧
      ∃ A : Circuit (n+n+t+(b+width I)),
        A.length ≤ (2*p+1)*(c.length+GridFlag.cost (n+n) (b+width I) d K+9*(n+n+t)^4)
          + 2*(2^b*(18*(b+2)^4*width I)) ∧
        ∀ α : Space b, ‖run A (start (n+n+t) (clean b (width I) α)) -
          loaded (fun j => clean (n+n) t (z ((splitBits (flat b (width I)) j).2)))
            (clean b (width I) α)‖ ≤ ε*‖α‖ := by
  obtain ⟨t,ht,hcost,A,U,hB,hA,hU⟩ := GridFlag.prepare f hf
  exact ⟨t,hcost,GridGroverAssemble.assemble ht hp f aux c ψ hc v z δ ε hε hflag hs hd he
    A U hB hA hU⟩

end FourierSchur.GridGroverPipeline

end
end

-- Linear Occupation DAG
section

/-! # E.1. A fan-in two circuit for the sampled occupation wave -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.LinearOccupationDAG
open FourierSchur.BitCircuit FourierSchur.ElementaryFixed FourierSchur.ElementaryPower
open FourierSchur.LinearOccupationError FourierSchur.LinearOccupationEval
open FourierSchur.LinearOccupation (unit)

variable {n p b l : ℕ}

abbrev Point (n : ℕ) := BitVec n × BitVec n
abbrev Aux (p : ℕ) := W p × C p
abbrev Label (b p : ℕ) := BitVec b × Aux p
abbrev Input (n b p : ℕ) := Point n × Label b p

def digit (p : ℕ) (x : BitVec n) : W p :=
  ofNatWord p x + ofNatWord p x - ofNatWord p (BitVec.ofNat n (2^n-1))

def digits (p : ℕ) (x : Point n) : C p := (digit p x.1,digit p x.2)

def program (l : ℕ) (z : Input n b p) : C p :=
  evaluate l (cmul (digits p z.1) (z.2.2.1,0)) z.2.2.2 z.2.1

def budget (p b l : ℕ) := 200 * (cost p + powerCost p b + powerCost p (l+1) + 1)

theorem digit_cost (hn : n ≤ p) :
    HasCost (fun x : BitVec n => digit p x) (5*cost p + 2) := by
  have h := ofNatWord_cost p n hn
  have ha := (add_cost p).comp (h.pair h)
  exact ((sub_cost p).comp (ha.pair (HasCost.const _ (ofNatWord p (BitVec.ofNat n (2^n-1)))))).mono
    (by omega)

theorem digits_cost (hn : n ≤ p) : HasCost (digits (n := n) p) (10*cost p + 4) := by
  have h₁ := (digit_cost hn).comp (HasCost.fst (BitVec n) (BitVec n))
  have h₂ := (digit_cost hn).comp (HasCost.snd (BitVec n) (BitVec n))
  exact (h₁.pair h₂).mono (by omega)

theorem star_cost (p : ℕ) : HasCost (starWord (p := p)) (cost p + 2) := by
  have h := (sub_cost p).comp ((HasCost.const (C p) (0 : W p)).pair
    (HasCost.snd (W p) (W p)))
  exact ((HasCost.fst (W p) (W p)).pair h).mono (by omega)

theorem sub_cost_pair (p : ℕ) :
    HasCost (fun x : C p × C p => csub x.1 x.2) (2*cost p) := by
  have ha := HasCost.fst (C p) (C p)
  have hb := HasCost.snd (C p) (C p)
  have hx := HasCost.fst (W p) (W p)
  have hy := HasCost.snd (W p) (W p)
  exact (((sub_cost p).comp ((hx.comp ha).pair (hx.comp hb))).pair
    ((sub_cost p).comp ((hy.comp ha).pair (hy.comp hb)))).mono (by omega)

theorem seed_cost (p l : ℕ) :
    HasCost (seed (p := p) l) (5*cost p + 6) := by
  have h := (cmul_cost p).comp ((HasCost.id (C p)).pair (star_cost p))
  have h' := (cmul_cost p).comp
    (h.pair (HasCost.const (C p) (LinearOccupationError.round p (factor l))))
  exact ((sub_cost_pair p).comp ((HasCost.const _ (one p)).pair h')).mono (by omega)

theorem gaussian_cost (p l : ℕ) :
    HasCost (gaussian (p := p) l) (5*cost p + powerCost p (l+1) + 8) := by
  exact ((cpow_cost p (l+1)).comp
    ((seed_cost p l).pair (HasCost.const (C p) (rep l)))).mono (by omega)

theorem evaluate_cost (p b l : ℕ) :
    HasCost (fun z : C p × (C p × BitVec b) => evaluate l z.1 z.2.1 z.2.2)
      (14*cost p + 2*powerCost p (l+1) + powerCost p b + 18) := by
  have hx := HasCost.fst (C p) (C p × BitVec b)
  have hg := (HasCost.fst (C p) (BitVec b)).comp (HasCost.snd (C p) (C p × BitVec b))
  have hu := (HasCost.snd (C p) (BitVec b)).comp (HasCost.snd (C p) (C p × BitVec b))
  have he := (gaussian_cost p l).comp hx
  have h₁ := (cmul_cost p).comp (hg.pair he)
  have h₂ := (cmul_cost p).comp (hx.pair
    (HasCost.const _ (LinearOccupationError.round p unit)))
  have h₃ := (cmul_cost p).comp (h₂.pair he)
  have h₄ := (cpow_cost p b).comp (h₃.pair hu)
  exact ((cmul_cost p).comp (h₁.pair h₄)).mono (by omega)

theorem program_cost (b l : ℕ) (hn : n ≤ p) :
    HasCost (program (n := n) (p := p) (b := b) l) (budget p b l) := by
  have hx := (digits_cost hn).comp (HasCost.fst (Point n) (Label b p))
  have hi := HasCost.snd (Point n) (Label b p)
  have hu := (HasCost.fst (BitVec b) (Aux p)).comp hi
  have ha := (HasCost.snd (BitVec b) (Aux p)).comp hi
  have hw := (HasCost.fst (W p) (C p)).comp ha
  have hg := (HasCost.snd (W p) (C p)).comp ha
  have hq := (cmul_cost p).comp
    (hx.pair (hw.pair (HasCost.const (Input n b p) (0 : W p))))
  exact ((evaluate_cost p b l).comp (hq.pair (hg.pair hu))).mono (by unfold budget; omega)

end FourierSchur.LinearOccupationDAG

end
end

-- Small Amplify Walk
section

/-! A.7. Walk stability with error only on the projected block. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallAmplify
open Model Real GridAmplification
open scoped InnerProductSpace

variable {n p : ℕ} {δ : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {X Y : E →ₗᵢ[ℂ] Space n} {U S D : UnitaryOn n} [CompleteSpace E]

theorem Accuracy.evolve (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hs : Marks S Y) (hr : Reflects D X) (x : E) (a : ℝ) :
    let θ := angle p
    ‖step U S D ((cos a:ℂ) • U (X x) + (sin (a-θ):ℂ) • Y x) -
      ((cos (a+θ+θ):ℂ) • U (X x) + (sin (a+θ):ℂ) • Y x)‖ ≤ 4*δ*‖x‖ := by
  intro θ
  let t := (cos a:ℂ) • U (X x) - (sin (a+θ):ℂ) • Y x
  let u := (cos a:ℂ) • U (X x) + (sin (a-θ):ℂ) • Y x
  let v := (cos (a+θ+θ):ℂ) • U (X x) + (sin (a+θ):ℂ) • Y x
  have he : S u - t =
      (cos a:ℂ) • (S (U (X x)) - (U (X x) - (2*(sin θ:ℂ)) • Y x)) := by
    unfold u t
    rw [map_add,map_smul,map_smul,hs.1,sin_next]
    push_cast
    module
  have hb : ‖S u - t‖ ≤ 2*δ*‖x‖ := by
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans (h.mark hd hs x)
  let V : UnitaryOn n := U.symm.trans (D.trans U)
  have hg : V t - v = -(sin (a+θ):ℂ) • U
      (D (U.symm (Y x)) - ((2*(sin θ:ℂ)) • X x - U.symm (Y x))) := by
    simp only [V, t, v, LinearIsometryEquiv.trans_apply,map_sub,map_smul,
      LinearIsometryEquiv.symm_apply_apply,hr.1,LinearIsometryEquiv.apply_symm_apply]
    rw [cos_next (a+θ),add_sub_cancel_right]
    push_cast
    module
  have hf : ‖V t - v‖ ≤ 2*δ*‖x‖ := by
    rw [hg,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)).trans (h.reflect hd hr x)
  change ‖V (S u) - v‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V t) _).trans
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  linarith

theorem Accuracy.iterate (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hs : Marks S Y) (hr : Reflects D X) (x : E) (k : ℕ) :
    let θ := angle p
    ‖(cos θ:ℂ) • (step U S D)^[k] (U (X x)) -
      ((cos ((2*k+1)*θ):ℂ) • U (X x) + (sin ((2*k+1)*θ-θ):ℂ) • Y x)‖ ≤
      4*k*δ*‖x‖ := by
  intro θ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',← map_smul]
    simp only [Nat.cast_succ]
    rw [show (2*((k:ℝ)+1)+1)*θ = (2*k+1)*θ+θ+θ by ring,add_sub_cancel_right]
    have hb := h.evolve hd hs hr x ((2*k+1)*θ)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (step U S D
      ((cos ((2*k+1)*θ):ℂ) • U (X x) + (sin ((2*k+1)*θ-θ):ℂ) • Y x)) _).trans
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact (add_le_add ih hb).trans_eq (by ring)

theorem Accuracy.amplify (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hs : Marks S Y) (hr : Reflects D X) (hp : 1 ≤ p) (x : E) :
    ‖(step U S D)^[p] (U (X x)) - Y x‖ ≤ 8*p*δ*‖x‖ := by
  obtain ⟨ha,hb,hc⟩ := angle_bounds hp
  have hcos : 1/2 ≤ cos (angle p) := by
    rw [← cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi ha <;> linarith [pi_pos]
  have he := h.iterate hd hs hr x p
  dsimp only at he
  rw [hc,cos_pi_div_two,sin_pi_div_two_sub,Complex.ofReal_zero,zero_smul,zero_add,
    ← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at he
  linarith only [he,mul_le_mul_of_nonneg_right hcos
    (norm_nonneg ((step U S D)^[p] (U (X x)) - Y x))]

theorem Accuracy.circuit {a s d : Circuit n} (hd : 0 ≤ δ)
    (h : Accuracy (run a) X Y p δ) (hs : Marks (run s) Y) (hr : Reflects (run d) X)
    (hp : 1 ≤ p) :
    ∃ c : Circuit n, c.length = (2*p+1)*a.length+p*(s.length+d.length) ∧
      (∀ x, ‖run c (X x) - Y x‖ ≤ 8*p*δ*‖x‖) ∧
      (∀ x, ‖run (dagger c) (Y x) - X x‖ ≤ 8*p*δ*‖x‖) := by
  have H (x : E) : ‖run (program a s d p) (X x) - Y x‖ ≤ 8*p*δ*‖x‖ := by
    rw [run_program]
    exact h.amplify hd hs hr hp x
  refine ⟨program a s d p,cost _ _ _ _,H,fun x => ?_⟩
  rw [run_dagger,← (run (program a s d p)).norm_map (_ - X x),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact H x

end FourierSchur.SmallAmplify

end
end

-- Reach
section

/-! # Composition, inversion and coherent linear extension across register widths -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open Model NandCompiler Control
variable {X Y : Type} {n m l N M B C a : ℕ} {δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space l}

theorem ReachPad_self (v : Space n) : ReachPad (le_refl n) v = v := by
  rw [← expand v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,ReachPad_ket]
  simp

theorem ReachPad_comp (h : n ≤ m) (k : m ≤ N) (v : Space n) :
    ReachPad k (ReachPad h v) = ReachPad (h.trans k) v := by
  rw [← expand v,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,ReachPad_ket,ReachPad_ket,ReachPad_ket]
  congr 2
  funext j
  split_ifs <;> first | rfl | omega

theorem ReachPad_place (h : N ≤ M) (c : Circuit N) :
    ∃ d : Circuit M, d.length = c.length ∧ ∀ v, run d (ReachPad h v) = ReachPad h (run c v) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨place (flat N b) c,place_length _ _,fun v => by
    rw [ReachPad_add]; exact CountLayout.active (flat N b) c v⟩

namespace Close

theorem symm (h : Close x y B δ) : Close y x B δ := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := h
  refine ⟨N,hy,hx,h₂,h₁,dagger c,by rw [dagger_cost]; exact hc,fun i => ?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he i

theorem mono (h : Close x y B δ) (hb : B ≤ C) (he : δ ≤ ε) : Close x y C ε := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,h⟩ := h
  exact ⟨N,hx,hy,by omega,by omega,c,hc.trans hb,fun i => (h i).trans he⟩

theorem trans (h : Close x y B δ) (h' : Close y z C ε) : Close x z (B+C) (δ+ε) := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := h
  obtain ⟨M,hy',hz,h₃,h₄,d,hd,hf⟩ := h'
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨p,hp,ep⟩ := ReachPad_place hN c
  obtain ⟨q,hq,eq⟩ := ReachPad_place hM d
  refine ⟨max N M,hx.trans hN,hz.trans hM,by omega,by omega,p++q,
    by rw [append_cost,hp,hq]; omega,fun i => ?_⟩
  rw [run_append]
  have tri := dist_triangle (run q (run p (ReachPad (hx.trans hN) (x i))))
    (run q (ReachPad (hy.trans hN) (y i))) (ReachPad (hz.trans hM) (z i))
  simp only [dist_eq_norm] at tri
  refine tri.trans (add_le_add ?_ ?_)
  · rw [← map_sub,(run q).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub, LinearIsometry.norm_map]
    exact he i
  · rw [← ReachPad_comp hy' hM,eq,← ReachPad_comp hz hM,← map_sub,
      LinearIsometry.norm_map]
    exact hf i

theorem reindex (h : Close x y B δ) (f : Y → X) :
    Close (fun i => x (f i)) (fun i => y (f i)) B δ := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := h
  exact ⟨N,hx,hy,h₁,h₂,c,hc,fun i => he (f i)⟩

theorem of_norm {w : X → Space n} (h : ∀ i, ‖x i - w i‖ ≤ δ) :
    Close x w 0 δ :=
  ⟨n,le_rfl,le_rfl,le_rfl,le_rfl,[],le_rfl,fun i => by
    rw [ReachPad_self,ReachPad_self]; exact h i⟩

theorem extract {w : X → Space n} (h : Close x w B δ) :
    ∃ a, a ≤ B ∧ ∃ c : Circuit (n+a), c.length ≤ B ∧
      ∀ i, ‖run c (clean n a (x i)) - clean n a (w i)‖ ≤ δ := by
  obtain ⟨N,hx,_,h₁,_,c,hc,he⟩ := h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
  exact ⟨a,by omega,c,hc,by simpa only [ReachPad_add] using he⟩

theorem of_circuit {w : X → Space n} (c : Circuit (n+a)) (ha : a ≤ B)
    (hc : c.length ≤ B) (h : ∀ i, ‖run c (clean n a (x i)) - clean n a (w i)‖ ≤ δ) :
    Close x w B δ :=
  ⟨n+a,Nat.le_add_right ..,Nat.le_add_right ..,by omega,by omega,c,hc,by
    simpa only [ReachPad_add] using h⟩

theorem exact_iff : Close x y B 0 ↔ Reach x y B := by
  simp only [Close,Reach,norm_le_zero_iff,sub_eq_zero]

end Close

namespace Reach

theorem close (h : Reach x y B) : Close x y B 0 := Close.exact_iff.mpr h

theorem symm (h : Reach x y B) : Reach y x B := Close.exact_iff.mp h.close.symm

theorem mono (h : Reach x y B) (hb : B ≤ C) : Reach x y C :=
  Close.exact_iff.mp (h.close.mono hb le_rfl)

theorem trans (h : Reach x y B) (h' : Reach y z C) : Reach x z (B+C) :=
  Close.exact_iff.mp (by simpa only [zero_add] using h.close.trans h'.close)

theorem reindex (h : Reach x y B) (f : Y → X) :
    Reach (fun i => x (f i)) (fun i => y (f i)) B :=
  Close.exact_iff.mp (h.close.reindex f)

theorem refl (x : X → Space n) : Reach x x 0 :=
  Close.exact_iff.mp (Close.of_norm (by simp))

theorem of_circuit {w : X → Space n} (c : Circuit (n+a)) (ha : a ≤ B)
    (hc : c.length ≤ B) (h : ∀ i, run c (clean n a (x i)) = clean n a (w i)) :
    Reach x w B :=
  Close.exact_iff.mp (Close.of_circuit c ha hc (by simp [h]))

theorem extract {w : X → Space n} (h : Reach x w B) :
    ∃ a, a ≤ B ∧ ∃ c : Circuit (n+a), c.length ≤ B ∧
      ∀ i, run c (clean n a (x i)) = clean n a (w i) := by
  simpa only [norm_le_zero_iff,sub_eq_zero] using h.close.extract

theorem sum {J : X → Type} [∀ i, Fintype (J i)]
    {u : (Σ i, J i) → Space n} {v : (Σ i, J i) → Space m}
    (h : Reach u v B) (f : ∀ i, J i → ℂ) :
    Reach (fun i => ∑ j, f i j • u ⟨i,j⟩) (fun i => ∑ j, f i j • v ⟨i,j⟩) B := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := h
  exact ⟨N,hx,hy,h₁,h₂,c,hc,by simp only [map_sum,map_smul,he,implies_true]⟩

end Reach
end FourierSchur

end
end

-- Reach From
section

/-! Route a reversible embedding back to the leading physical wires.
All output, input and work registers are charged explicitly. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Reach
open Model NandCompiler BitCircuit RoutingCircuit

theorem swap (n m : ℕ) :
    ∃ C : Circuit (n+m), C.length ≤ n+m ∧ ∀ (x : Bits n) (y : Bits m),
      run C (ket (join x y)) = ReachPad (show m+n ≤ n+m by omega) (ket (join y x)) := by
  obtain ⟨C,hC,eC⟩ := wire_permutation (rotate n m)
  refine ⟨C,hC,?_⟩
  intro x y
  rw [eC,rotate_join,ReachPad_ket]
  rfl

theorem of_from {X A B : Type} [Encoding A] [Encoding B] {input : X → A} {output : X → B}
    {s t : ℕ} (f : From input output s) (g : From output input t) :
    Reach (fun i => ket (code (input i))) (fun i => ket (code (output i)))
      (192*(s+t)+3*(width A+width B)) := by
  obtain ⟨u,hu,c,hc,_,ec⟩ := PhysicalRouting.realize f g _ le_rfl
  obtain ⟨d,hd,ed⟩ := front_permutation (rotate (width A) (width B)) u
  refine ⟨width A+width B+u,by change width A ≤ _; omega,by change width B ≤ _; omega,
    by omega,by omega,c ++ d,
    by rw [List.length_append]; omega,?_⟩
  intro i
  have h := (ec Unit (fun _ => i) (fun _ => 1)).1
  simp only [Fintype.sum_unique,one_smul,PhysicalRouting.before,PhysicalRouting.after] at h
  rw [leading_join (code (input i)),leading_more _ (Nat.le_add_right _ _)] at h
  rw [run_append,ReachPad_ket,ReachPad_ket]
  change run d (run c (ket (leading _ (code (input i))))) = ket (leading _ (code (output i)))
  rw [h,ed,rotate_zeros,leading_more _ (Nat.le_add_left _ _)]

end FourierSchur.Reach

end
end

-- Reach Left
section

/-! # Passive bit registers for padded circuit witnesses
When a fixed register follows the active data, the circuit's extra wires
begin after the passive register. The layout accounts for this gap exactly.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Reach
open Model NandCompiler Control GridFlagAux ShuffleLift
variable {X : Type} {t n m N B : ℕ} {δ : ℝ}

def zeroFill (N : ℕ) (x : Bits n) : Bits N :=
  fun i => if hi : i.val < n then x ⟨i,hi⟩ else false

theorem zeroFill_front (N : ℕ) (z : Bits t) (x : Bits n) :
    zeroFill (t+N) (pack (turn (flat t n)) z x) =
      pack (turn (flat t N)) z (zeroFill N x) := by
  rw [pack_turn,pack_turn]
  change zeroFill (t+N) (join z x) = join z (zeroFill N x)
  apply bits_ext
  · intro i
    rw [join_left]
    have hi : (NandCompiler.left t N i).val < t+n := by
      change i.val < t+n
      omega
    rw [zeroFill,dif_pos hi]
    exact join_left z x i
  · intro i
    rw [join_right]
    by_cases hi : i.val < n
    · have hi' : (NandCompiler.right t N i).val < t+n := by
        change t+i.val < t+n
        omega
      rw [zeroFill,dif_pos hi',zeroFill,dif_pos hi]
      exact join_right z x ⟨i,hi⟩
    · have hi' : ¬ (NandCompiler.right t N i).val < t+n := by
        change ¬t+i.val < t+n
        omega
      rw [zeroFill,dif_neg hi',zeroFill,dif_neg hi]

def gapAddr (h : n ≤ N) (t : ℕ) : Fin N ⊕ Fin t → Fin (N+t)
  | .inl i => ⟨if i.val < n then i.val else i.val + t,by split <;> omega⟩
  | .inr i => ⟨n+i.val,by omega⟩

theorem gapAddr_injective (h : n ≤ N) (t : ℕ) : Function.Injective (gapAddr h t) := by
  rintro (i|i) (j|j) e
  all_goals have hv := congrArg Fin.val e
  all_goals simp only [gapAddr] at hv
  · exact congrArg Sum.inl (Fin.ext (by split_ifs at hv <;> omega))
  · split_ifs at hv <;> omega
  · split_ifs at hv <;> omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

def gapLayout (h : n ≤ N) (t : ℕ) : Layout (N+t) N t :=
  Equiv.ofBijective (gapAddr h t)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gapAddr_injective h t,by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
        Fintype.card_fin]⟩)

theorem zeroFill_back (h : n ≤ N) (z : Bits t) (x : Bits n) :
    zeroFill (N+t) (pack (flat n t) z x) =
      pack (gapLayout h t) z (zeroFill N x) := by
  funext i
  obtain ⟨i,rfl⟩ := (gapLayout h t).surjective i
  cases i with
  | inl i =>
    rw [pack_left]
    have he : (gapLayout h t (.inl i)).val = if i.val < n then i.val else i.val+t := rfl
    by_cases hi : i.val < n
    · rw [if_pos hi] at he
      have hi' : (gapLayout h t (.inl i)).val < n+t := by omega
      rw [zeroFill,dif_pos hi',zeroFill,dif_pos hi]
      have ha : (⟨(gapLayout h t (.inl i)).val,hi'⟩ : Fin (n+t)) =
          flat n t (.inl ⟨i,hi⟩) := Fin.ext he
      rw [ha,pack_left]
    · rw [if_neg hi] at he
      have hi' : ¬ (gapLayout h t (.inl i)).val < n+t := by omega
      rw [zeroFill,dif_neg hi',zeroFill,dif_neg hi]
  | inr i =>
    rw [pack_right]
    have hi' : (gapLayout h t (.inr i)).val < n+t := by
      change n+i.val < n+t
      omega
    rw [zeroFill,dif_pos hi']
    exact pack_right (flat n t) z x i

theorem pad_slot {a A : ℕ} (h : n ≤ N) (ha : a ≤ A)
    (e : Layout a n t) (f : Layout A N t) (z : Bits t)
    (hk : ∀ x : Bits n, zeroFill A (pack e z x) = pack f z (zeroFill N x)) (v : Space n) :
    ReachPad ha (slot e z v) = slot f z (ReachPad h v) := by
  have h0 (x : Bits n) : ReachPad ha (slot e z (ket x)) = slot f z (ReachPad h (ket x)) := by
    rw [slot_ket,ReachPad_ket,ReachPad_ket,slot_ket]
    exact congrArg ket (hk x)
  conv_lhs => rw [← expand v]
  conv_rhs => rw [← expand v]
  simp only [map_sum,map_smul,h0]

theorem pad_front (h : n ≤ N) (z : Bits t) (v : Space n) :
    ReachPad (Nat.add_le_add_left h t) (slot (turn (flat t n)) z v) =
      slot (turn (flat t N)) z (ReachPad h v) :=
  pad_slot h _ _ _ _ (zeroFill_front N z) v

theorem pad_back (h : n ≤ N) (z : Bits t) (v : Space n) :
    ReachPad (Nat.add_le_add_right h t) (slot (flat n t) z v) =
      slot (gapLayout h t) z (ReachPad h v) :=
  pad_slot h _ _ _ _ (zeroFill_back h z) v

theorem left {x : X → Space n} {y : X → Space m} (h : Reach x y B) (z : X → Bits t) :
    Reach (fun i => slot (turn (flat t n)) (z i) (x i))
      (fun i => slot (turn (flat t m)) (z i) (y i)) B := by
  obtain ⟨N,hn,hm,hn',hm',c,hc,h⟩ := h
  refine ⟨t+N,Nat.add_le_add_left hn t,Nat.add_le_add_left hm t,by omega,by omega,
    place (turn (flat t N)) c,by rw [place_length]; exact hc,?_⟩
  intro i
  rw [pad_front hn,pad_front hm,slot_run,h i]

theorem right {x y : X → Space n} (h : Reach x y B) (z : X → Bits t) :
    Reach (fun i => slot (flat n t) (z i) (x i))
      (fun i => slot (flat n t) (z i) (y i)) B := by
  obtain ⟨N,hn,_,hn',_,c,hc,h⟩ := h
  refine ⟨N+t,Nat.add_le_add_right hn t,Nat.add_le_add_right hn t,by omega,by omega,
    place (gapLayout hn t) c,by rw [place_length]; exact hc,?_⟩
  intro i
  rw [pad_back hn,pad_back hn,slot_run,h i]

end FourierSchur.Reach

namespace FourierSchur.Close
open Model NandCompiler Control GridFlagAux ShuffleLift Reach
variable {X : Type} {t n m B : ℕ} {δ : ℝ}

theorem left {x : X → Space n} {y : X → Space m} (h : Close x y B δ) (z : X → Bits t) :
    Close (fun i => slot (turn (flat t n)) (z i) (x i))
      (fun i => slot (turn (flat t m)) (z i) (y i)) B δ := by
  obtain ⟨N,hn,hm,hn',hm',c,hc,h⟩ := h
  refine ⟨t+N,Nat.add_le_add_left hn t,Nat.add_le_add_left hm t,by omega,by omega,
    place (turn (flat t N)) c,by rw [place_length]; exact hc,?_⟩
  intro i
  rw [pad_front hn,pad_front hm,slot_run,← map_sub,LinearIsometry.norm_map]
  exact h i

theorem right {x y : X → Space n} (h : Close x y B δ) (z : X → Bits t) :
    Close (fun i => slot (flat n t) (z i) (x i))
      (fun i => slot (flat n t) (z i) (y i)) B δ := by
  obtain ⟨N,hn,_,hn',_,c,hc,h⟩ := h
  refine ⟨N+t,Nat.add_le_add_right hn t,Nat.add_le_add_right hn t,by omega,by omega,
    place (gapLayout hn t) c,by rw [place_length]; exact hc,?_⟩
  intro i
  rw [pad_back hn,pad_back hn,slot_run,← map_sub,LinearIsometry.norm_map]
  exact h i

end FourierSchur.Close

end
end

-- Grid Domain
section

/-!
# Dependence on the physical time interval

The recurrence is solved using global smooth representatives. Only
values in the interval [−1,1] enter the schedule. The result is
independent of all choices made elsewhere.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol

open Pulse FreeWords DuhamelPower

variable {ι : Type} {S T : Seed ι} {Y Z U : ℝ → Series ι}
  {L k c D H : ℕ} {ν z ρ : ℝ}

def SameSeed (S T : Seed ι) : Prop := ∀ t ∈ Set.Icc (-1:ℝ) 1, S t = T t

theorem SameSeed.grid (h : SameSeed S T) (hν : 0 ≤ ν) (hz : 0 ≤ z)
    (L k : ℕ) {e : ℝ} (he : e ≤ 1) :
    table S L k ν z e = table T L k ν z e := by
  funext i j
  have hw : 0 ≤ scale L (i+1) z := by unfold scale; positivity
  have ht : max (-1:ℝ) (e-(j+1:ℝ)*scale L (i+1) z ^ k * (1/(1+ν)+scale L (i+1) z))
      ∈ Set.Icc (-1:ℝ) 1 := by
    exact ⟨le_max_left _ _,max_le (by norm_num) ((sub_le_self _ (by positivity)).trans he)⟩
  unfold table
  dsimp only
  rw [h _ ht]

theorem Dyson.replace {hρ : 0 < ρ} (h : Dyson L hρ Y U)
    (hz : Set.EqOn Y Z (Set.Ico 0 1)) : Dyson L hρ Z U := by
  refine ⟨h.initial,fun t ht => ?_,h.continuous⟩
  rw [← hz ht]
  exact h.derivative t ht

theorem Result.congr (h : Result L k c D H ν Y S) (hν : 0 ≤ ν)
    (hz : Set.EqOn Y Z (Set.Ico 0 1)) (hs : SameSeed S T) : Result L k c D H ν Z T := by
  obtain ⟨hρ,⟨U,hU⟩,h⟩ := h
  refine ⟨hρ, ⟨U,hU.replace hz⟩,?_⟩
  intro V hV
  obtain ⟨hg,hv⟩ := h V (hV.replace hz.symm)
  have hz' : 0 ≤ ((L:ℝ)^H)⁻¹ := by positivity
  have h₀ := hs.grid hν hz' L k (e := 0) zero_le_one
  have h₁ := hs.grid hν hz' L k (e := 1) le_rfl
  constructor
  · unfold GridConclusion at hg ⊢
    rwa [← h₀,← h₁]
  · rw [← jetMass_cut,map_sub,pulseWord_series,← h₀,← h₁,← pulseWord_series,← map_sub,jetMass_cut]
    exact hv

end FourierSchur.GridSymbol

end
end

-- Grid Seed
section

/-! # G.3. Actual seed bounds for both cases of (G.1) -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords Pulse PowerSeries
variable {ι : Type*} {L : ℕ} {a B M P : ℝ}

theorem linear_charge (l : List ι) : charge id (linear l) = (l.length:ℝ) := by
  induction l with
  | nil => simp [linear,charge]
  | cons i l ih =>
    simp only [charge,linear,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,id_eq,abs_one] at ih ⊢
    rw [ih,add_comm]

def seedBase (L : ℕ) (D P : ℝ) :=
  max (max ((L:ℝ)^4) P) (((4*L:ℕ)+1:ℝ)*D*budget (4*L) ((L:ℝ)^4) (3*P))

theorem linear_bound (hL : 4 ≤ L) (ha : |a| ≤ 1) (l : List ι)
    (hP : 1 ≤ P) (hB : seedBase L (8*l.length+1) P ≤ B)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f i m))
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv p (f i m) t‖ ≤ P^(p+1)) (n : ℕ) (hn : 0 < n) :
    Bound (4*L) B n True (B^n) (coeff n (linearA a (GridCutoff.g L) c l)) := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hB
  have h₃ := (le_max_right _ _).trans h₁
  have h₄ : 1 ≤ (L:ℝ)^4 := one_le_pow₀ (by exact_mod_cast show 1 ≤ L by omega)
  exact bound_amplitude _ c ha (by linarith) h₄ (by linarith)
    (marked_modes hL (by linarith) h₁ c f hs hc hb) 1 (linear l) (by positivity)
    (by rw [linear_charge]; linarith) h₂ n hn

theorem quartic_bound (hL : 4 ≤ L) (ha : |a| ≤ 1) (l : List (ℝ × Pulse.Tree ι))
    (hl : ∀ r ∈ l, leaves r.2 = 4) (hM : 1 ≤ M) (hb : ∀ r ∈ l, |r.1| ≤ M)
    (hB : seedBase L (512*l.length*M+1) 1 ≤ B) (n : ℕ) (hn : 0 < n) :
    Bound (4*L) B n True (B^n) (coeff n (quarticA a (GridCutoff.g L) l)) := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hB
  have h₃ := (le_max_left _ _).trans h₁
  have h₄ : 1 ≤ (L:ℝ)^4 := one_le_pow₀ (by exact_mod_cast show 1 ≤ L by omega)
  have h₀ : 0 ≤ B := by linarith
  have hm : 0 < M := by linarith
  have h : Bound (4*L) B 1 False (3*1) (fun _ _ _ => (↑(1:ℝ):ℂ) • (1:Poly ι)) := by
    have ht := (bound_power (4*L) h₀ 0 (1:Poly ι) mass_one.le).mono
      (show 0 ≤ 1 by decide) id (show (1:ℝ) ≤ 3*1 by norm_num)
    simpa using ht
  refine bound_amplitude _ (fun _ _ _ => 1) ha h₀ h₄ (by norm_num)
    (bound_marked _ _ h₀ (cutoff_bound hL h₃) (fun _ => h)) 4 (quartic l) (by positivity)
    ?_ h₂ n hn
  linarith [quartic_charge l hl hM hb]

end FourierSchur.GridSeed

end
end

-- Count Gate
section

/-! E.2. Specialization of the shear circuit to two complex coordinates.
The scalar is a compile-time constant and requires no input register.
Each coordinate has the same real and imaginary wire order as in E.1. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.CountGate
open Model BitCircuit ShearGatesWords ShearGatesNumbers ShearGatesCost ShearGatesPhysical
open FiniteShears
open scoped ShearGatesPhysical

variable {q p w s u b : ℕ}

abbrev Word (q : ℕ) := BitVec q × BitVec q
abbrev Data (q : ℕ) := Word q × Word q
abbrev size (q : ℕ) := q+q+(q+q)

def lift (q : ℕ) : Word q ≃ Block 1 q where
  toFun x := (fun _ _ => x.1, fun _ _ => x.2)
  invFun y := (y.1 0 0, y.2 0 0)
  left_inv _ := rfl
  right_inv x := by
    apply Prod.ext <;> funext i j <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
      first | rfl | exact Fin.elim0 (by assumption)

def expand (q : ℕ) : Data q ≃ Plane 1 q := Equiv.prodCongr (lift q) (lift q)

def labels (q : ℕ) := (expand q).trans (identify 1 q)

def action (A : Mat 1) (q : ℕ) : Equiv.Perm (Data q) :=
  ((labels q).trans (finitePermutation (2^q) A)).trans (labels q).symm

theorem lift_cost (q : ℕ) : HasCost (lift q) 0 := by
  have h {f : Word q → BitVec q} (hf : HasCost f 0) :
      HasCost (fun x (_ _ : Fin 1) => f x) 0 := by
    have h' := HasCost.tabulate (ι:=Fin 1) (f:=fun _ => f) (fun _ => hf)
    simpa using HasCost.tabulate (ι:=Fin 1) (f:=fun _ x (_ : Fin 1) => f x) (fun _ => h')
  exact (h (HasCost.fst _ _)).pair (h (HasCost.snd _ _))

theorem drop_cost (q : ℕ) : HasCost (lift q).symm 0 :=
  (((HasCost.fst _ _).get 0).get 0).pair (((HasCost.snd _ _).get 0).get 0)

theorem expand_cost (q : ℕ) : HasCost (expand q) 0 :=
  ((lift_cost q).comp (HasCost.fst _ _)).pair ((lift_cost q).comp (HasCost.snd _ _))

theorem contract_cost (q : ℕ) : HasCost (expand q).symm 0 :=
  ((drop_cost q).comp (HasCost.fst _ _)).pair ((drop_cost q).comp (HasCost.snd _ _))

theorem forward (y : Block 1 p) (q b : ℕ) :
    (action (decode b y) q : Data q → Data q) =
      fun z => (expand q).symm (relative (decode b) q (y,expand q z)).2 := by
  funext z
  simp only [action,labels,relative,Equiv.trans_apply,Equiv.symm_trans_apply,
    Equiv.coe_fn_mk]

theorem backward (y : Block 1 p) (q b : ℕ) :
    ((action (decode b y) q).symm : Data q → Data q) =
      fun z => (expand q).symm ((relative (decode b) q).symm (y,expand q z)).2 := by
  funext z
  simp only [action,labels,relative,Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_symm,
    Equiv.coe_fn_symm_mk]

theorem action_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (ModularProduct.product (n:=1) (p:=w)) s) (y : Block 1 p) :
    HasCost (action (decode b y) q) (2+57*unitCost 1 w s) ∧
    HasCost (action (decode b y) q).symm (2+57*unitCost 1 w s) := by
  obtain ⟨hf,hr⟩ := execute_cost hp hq hw hm
  rw [execute_eq hq hw] at hf hr
  have hi := (HasCost.const (Data q) y).pair (expand_cost q)
  have ho := (contract_cost q).comp (HasCost.snd (Block 1 p) (Plane 1 q))
  rw [forward,backward]
  exact ⟨ho.comp (hf.comp hi), ho.comp (hr.comp hi)⟩

def bits (q : ℕ) : Data q ≃ Bits (size q) :=
  Equiv.ofBijective code (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj, ?_⟩
    have h : Fintype.card (BitVec q) = 2^q := by
      simpa using Fintype.card_congr (BitVec.equivFin (m:=q)).toEquiv
    simp only [Data, Word, Bits, size, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, pow_add, h])

def index (q : ℕ) : Label 1 q ≃ Bits (size q) := (labels q).symm.trans (bits q)

def perm (A : Mat 1) (q : ℕ) : Equiv.Perm (Bits (size q)) :=
  ((bits q).symm.trans (action A q)).trans (bits q)

theorem inverse (A : Mat 1) (y : Label 1 q) :
    (perm A q).symm (index q y) = index q ((finitePermutation (2^q) A).symm y) := by
  change bits q ((action A q).symm ((bits q).symm (bits q ((labels q).symm y)))) = _
  rw [Equiv.symm_apply_apply]
  simp only [action, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

theorem compile {A : Mat 1} (hf : HasCost (action A q) u)
    (hr : HasCost (action A q).symm u) :
    ∃ a, a ≤ size q + 32*u ∧ ∃ c : Circuit (size q+a), c.length ≤ 384*u+4*size q ∧
      Bennett.BothWays c (perm A q) := by
  obtain ⟨r,hr,d,hd⟩ := hr
  obtain ⟨t,ht,e,he⟩ := hf
  have hd' : ∀ y, d.eval y = (perm A q).symm y := by
    intro y
    obtain ⟨x,rfl⟩ := (bits q).surjective y
    change d.eval (code x) = bits q ((action A q).symm ((bits q).symm (bits q x)))
    rw [hd,Equiv.symm_apply_apply]
    rfl
  have he' : ∀ y, e.eval y = perm A q y := by
    intro y
    obtain ⟨x,rfl⟩ := (bits q).surjective y
    change e.eval (code x) = bits q (action A q ((bits q).symm (bits q x)))
    rw [he,Equiv.symm_apply_apply]
    rfl
  obtain ⟨a,ha,c,hc,hb,_⟩ := FanInTwo.bijective (perm A q) e d he' hd'
  exact ⟨a,by omega,c,by omega,hb⟩

end FourierSchur.CountGate

end
end

-- Shear Gates Budget
section

/-! # The combined circuit budget

The retained control has a signed real and imaginary word of width p
per entry. The binary point is fixed, anywhere from zero to p. Each
grid index has 2κ bits. Constants depend only on τ.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.ShearGatesBudget

open BitCircuit ShearGatesNumbers ShearGatesWords ShearGatesTaylor ShearGatesCost
open ShearGatesPhysical ShearGatesBound ShearGatesHorner

variable {τ C B D : ℝ} {n w p κ d : ℕ}

def work (p κ d : ℕ) := p + precision κ d + 3 + 2*κ

def parameter (n p κ : ℕ) := p + κ + Nat.clog 2 n + 2

def budget (C τ : ℝ) (n p κ : ℕ) := C * (n:ℝ)^τ * (parameter n p κ:ℝ)^7

theorem enlarge {F : Block n p → Mat n} {q : ℕ} (h : Physical q F B) (hd : B ≤ D) :
    Physical q F D := by
  obtain ⟨a,ha,c,hc,hr,hb,hs⟩ := h
  exact ⟨a,ha.trans hd,c,hc.trans hd,hr.trans hd,hb,hs⟩

theorem work_bound (hd : d ≤ p) :
    work p κ d + 1 + Nat.clog 2 n ≤ 10 * parameter n p κ ^ 2 := by
  unfold work precision bitsNeeded fraction RoundedTaylor.precision depth parameter
  rw [Nat.clog_one_right]
  nlinarith [Nat.mul_le_mul_right (2*κ+1+2) hd]

theorem factor_bound (n p κ : ℕ) :
    384 * (1 + 11*depth κ) + 22000 ≤ 40000 * parameter n p κ := by
  unfold parameter depth
  omega

theorem estimate (hc : 0 < C) (hd : d ≤ p) :
    (384*((1+11*depth κ:ℕ):ℝ)+22000)*C * scale τ n (work p κ d) ≤
      budget (40000000*C) τ n p κ := by
  have hw : (work p κ d:ℝ) + 1 + (Nat.clog 2 n:ℝ) ≤ 10 * (parameter n p κ:ℝ)^2 := by
    exact_mod_cast work_bound (κ:=κ) (n:=n) hd
  have hf : 384*((1+11*depth κ:ℕ):ℝ)+22000 ≤ 40000 * (parameter n p κ:ℝ) := by
    exact_mod_cast factor_bound n p κ
  unfold scale budget
  calc
    _ ≤ (40000 * (parameter n p κ:ℝ)) * C *
         ((n:ℝ)^τ * (10 * (parameter n p κ:ℝ)^2)^3) := by gcongr
    _ = _ := by ring

theorem supplied_estimate (hc : 0 < C) (hd : d ≤ p) :
    C * scale τ n (p+d+1+2*κ) ≤ budget (8*C) τ n p κ := by
  have hw : ((p+d+1+2*κ:ℕ):ℝ) + 1 + (Nat.clog 2 n:ℝ) ≤ 2 * (parameter n p κ:ℝ) := by
    exact_mod_cast (show p+d+1+2*κ + 1 + Nat.clog 2 n ≤ 2 * parameter n p κ by
      unfold parameter; omega)
  have hp : 1 ≤ (parameter n p κ:ℝ) := by
    exact_mod_cast (show 1 ≤ parameter n p κ by unfold parameter; omega)
  unfold scale budget
  calc
    _ ≤ C * ((n:ℝ)^τ * (2 * (parameter n p κ:ℝ))^3) := by gcongr
    _ = 8*C*(n:ℝ)^τ*(parameter n p κ:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by decide)) (by positivity)

theorem with_exponential (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
      Physical (n:=n) (p:=p) (2*κ) (control κ d (work p κ d)) (budget C τ n p κ) := by
  obtain ⟨C,hC,h⟩ := unit_bound hτ
  refine ⟨40000000*C,by positivity,fun n p κ d hn hp hk hd => ?_⟩
  have hw : p ≤ work p κ d := by unfold work; omega
  have hw' : precision κ d + 1 + 2*κ ≤ work p κ d := by unfold work; omega
  obtain ⟨s,hm,hs⟩ := h n (work p κ d) hn (hp.trans hw)
  have ht := prepare_cost hp hm κ d
  have hr := with_control hw (hp.trans hw) (by omega) hw' hm ht hs
  exact enlarge hr (estimate hC hd)

theorem with_supplied (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
      Physical (n:=n) (p:=p) (2*κ) (decode d) (budget C τ n p κ) := by
  obtain ⟨C,hC,h⟩ := dyadic hτ
  refine ⟨8*C,by positivity,fun n p κ d hn hp hk hd => ?_⟩
  exact enlarge (h n p (2*κ) d hn hp (by omega)) (supplied_estimate hC hd)

end FourierSchur.ShearGatesBudget

end
end

-- Shear Gates Factors
section

/-! # Occupied and vacuum arrays in the finite grid

Both comparison states factor through the same cell-averaged vacuum.
Cell averaging of the vacuum is contractive.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.ShearGatesFactors

open Matrix MeasureTheory Shears ShearGradient ShearTranslation ShearCells FiniteShears
open ShearGatesWords ShearGatesNumbers ShearGatesReference CellPermutation

variable {n q : ℕ}

abbrev Coordinate (n : ℕ) := Fin n × Fin n
abbrev Field (n : ℕ) := Coordinate n → ℂ
abbrev ArrayState (n q : ℕ) := EuclideanSpace ℂ (GridCode n q)

def EmptyAux (s : Finset (Levels n)) := ∀ u ∈ s, ∀ i, u (Sum.inr i) = 0

def occupied (s : Finset (Levels n)) (x : Levels n → ℂ) (z : Field n) :=
  ∑ u ∈ s, x u * array (u ∘ Sum.inl) z

def average (q : ℕ) (f : Field n → ℂ) (k : GridCode n q) :=
  sample ((Grid.spacing (2^q))^Fintype.card (Coordinate n)) (boxC k) f

def empty (n q : ℕ) : ArrayState n q :=
  WithLp.toLp 2 (average q vacuum)

theorem input_factor {s : Finset (Levels n)} (hs : EmptyAux s) (x : Levels n → ℂ)
    (p : Pair (Coordinate n)) : input s x p = occupied s x p.1 * vacuum p.2 := by
  unfold input wave occupied
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [array, Fintype.prod_sum_type, mul_assoc]
  simp only [hs u hu]
  rfl

theorem ideal_factor {s : Finset (Levels n)} (hs : EmptyAux s) (x : Levels n → ℂ)
    {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (p : Pair (Coordinate n)) :
    ideal U s x p = occupied s x (rows Uᵀ p.1) * vacuum p.2 := by
  have h : vacuum (-(rows (U.map star) p.2)) = vacuum p.2 := by
    rw [vacuum_neg, vacuum_formula, vacuum_formula]
    have h' := rows_unitary (Matrix.map_star_mem_unitaryGroup_iff.mpr hu) p.2
    unfold ShearCells.size at h'
    rw [h']
  exact (input_factor hs x (rows Uᵀ p.1,-rows (U.map star) p.2)).trans
    (congrArg (fun v => occupied s x (rows Uᵀ p.1) * v) h)

theorem average_product (f g : Field n → ℂ) (j k : GridCode n q) :
    amplitude (j,k) (fun p => f p.1 * g p.2) = average q f j * average q g k := by
  unfold amplitude average sample tile
  rw [Measure.volume_eq_prod, setIntegral_prod_mul f g]
  rw [← pow_mul, mul_comm 2, pow_mul, Complex.ofReal_pow, ← inv_pow]
  ring

theorem input_average {s : Finset (Levels n)} (hs : EmptyAux s) (x : Levels n → ℂ)
    (j k : GridCode n q) :
    amplitude (j,k) (input s x) = average q (occupied s x) j * empty n q k := by
  rw [show input s x = fun p => occupied s x p.1 * vacuum p.2 from funext (input_factor hs x)]
  exact average_product _ _ _ _

theorem ideal_average {s : Finset (Levels n)} (hs : EmptyAux s) (x : Levels n → ℂ)
    {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (j k : GridCode n q) :
    amplitude (j,k) (ideal U s x) = average q (occupied s x ∘ rows Uᵀ) j * empty n q k := by
  rw [show ideal U s x = fun p => occupied s x (rows Uᵀ p.1) * vacuum p.2 from
    funext (ideal_factor hs x hu)]
  exact average_product (occupied s x ∘ rows Uᵀ) vacuum _ _

theorem contraction (q : ℕ) (f : Field n → ℂ) (hf : MemLp f 2 volume) :
    ∑ k, ‖average q f k‖^2 ≤ ∫ z, ‖f z‖^2 := by
  have hd : Pairwise (Function.onFun Disjoint (boxC (I:=Coordinate n) (N:=2^q))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (box_unique hi hj)
  have hv : 0 < Grid.spacing (2^q) := Grid.spacing_pos _
  have hz : MemLp (0 : Field n → ℂ) 2 volume := MemLp.zero
  refine le_trans ?_ (GridAverages.sum_cells (fun i => measurable_box i) hd
    (energy_integrable hf) (fun _ => sq_nonneg _))
  refine Finset.sum_le_sum fun k _ => ?_
  have ht : volume (boxC k) ≠ ⊤ := by
    rw [volume_box]
    exact ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hr : volume.real (boxC k) = ((Grid.spacing (2^q))^Fintype.card (Coordinate n))^2 := by
    rw [Measure.real, volume_box]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hv.le, ← pow_mul, Nat.mul_comm 2]
  have ha := sample_error (by positivity) (measurable_box k) ht hr hf hz
  simpa only [average, sub_zero, sample, Pi.zero_apply, integral_zero, mul_zero] using! ha

theorem empty_norm (n q : ℕ) : ‖empty n q‖ ≤ 1 := by
  have hm : MemLp (vacuum (I:=Coordinate n)) 2 volume := array_memLp _
  have hv : ∫ z : Field n, ‖vacuum z‖^2 = 1 := by
    have h := array_inner (fun _ : Coordinate n => 0) (fun _ => 0)
    simp only [if_true, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      integral_complex_ofReal] at h
    exact_mod_cast h
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  exact (contraction q vacuum hm).trans hv.le

end FourierSchur.ShearGatesFactors

end
end

-- Holomorphic Map
section

/-! # Lemma F.4. Moving regularized factors through star algebra equivalences -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicMap

open Set Filter Topology
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.HolomorphicConnection FourierSchur.HolomorphicProduct

variable {A B ι : Type*} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B)
  {H D N M : A} {F V : ℝ → A} {K t : ℝ}

theorem real_smul (x : ℝ) (X : A) : e (x • X) = x • e X := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem exp (X : A) : e (NormedSpace.exp X) = NormedSpace.exp (e X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  exact NormedSpace.map_exp e (StarAlgEquiv.isometry e).continuous X

theorem unit {X : A} (h : X ∈ unitary A) : e X ∈ unitary B := by
  rw [Unitary.mem_iff,← map_star,← map_mul,← map_mul,
    (Unitary.mem_iff.mp h).1,(Unitary.mem_iff.mp h).2,map_one]
  exact ⟨rfl,rfl⟩

theorem deriv {X : A} (h : HasDerivAt V X t) :
    HasDerivAt (fun r => e (V r)) (e X) t := by
  let L : A →L[ℝ] B :=
    ⟨e.toAlgEquiv.toLinearEquiv.toLinearMap.restrictScalars ℝ,(StarAlgEquiv.isometry e).continuous⟩
  exact L.hasFDerivAt.comp_hasDerivAt t h

theorem phi_map (hf : Phi H D F) : Phi (e H) (e D) (fun h => e (F h)) := by
  intro h hh
  obtain ⟨V,hv,ht⟩ := hf h hh
  refine ⟨fun t => e (V t),⟨by rw [hv.center,map_one],fun t ht => unit e (hv.unit t ht),
    fun t ht => ?_⟩,?_⟩
  · simpa only [phi,residue,map_mul,map_add,real_smul,map_smul] using deriv e (hv.equation t ht)
  · refine ((StarAlgEquiv.isometry e).continuous.continuousAt.tendsto.comp ht).congr ?_
    intro t
    simp only [Function.comp_apply,transport,stripped,residue,map_mul,map_star,exp,real_smul,
      map_smul]

theorem twist_map (hf : Twist H N M F) : Twist (e H) (e N) (e M) (fun h => e (F h)) := by
  intro h hh
  obtain ⟨V,hv,ht⟩ := hf h hh
  refine ⟨fun t => e (V t),⟨by rw [hv.center,map_one],fun t ht => unit e (hv.unit t ht),
    fun t ht => ?_⟩,?_⟩
  · simpa only [residue,ModeDecomposition.rotation,map_mul,real_smul,map_smul,exp] using deriv e (hv.equation t ht)
  · refine ((StarAlgEquiv.isometry e).continuous.continuousAt.tendsto.comp ht).congr ?_
    intro t
    simp only [Function.comp_apply,transport,framed,frame,stripped,residue,map_mul,map_star,
      exp,real_smul,map_smul]

theorem resolution [Fintype ι] {E : ι → A} (hE : Resolution E) :
    Resolution (fun i => e (E i)) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i j hij => ?_,?_⟩
  · rw [← map_star,hE.self]
  · rw [← map_mul,hE.idem]
  · rw [← map_mul,hE.orth _ _ hij,map_zero]
  · rw [← map_sum,hE.total,map_one]

theorem numbers [Fintype ι] (E : ι → A) (n : ι → ℤ) :
    e (number E n) = number (fun i => e (E i)) n := by
  simp only [number,map_sum,map_smul]

theorem modes [Fintype ι] (E : ι → A) (n : ι → ℤ) (X : A) (m : ℤ) :
    e (mode E n X m) = mode (fun i => e (E i)) n (e X) m := by
  simp only [mode,map_sum,apply_ite e,map_mul,map_zero]

theorem sa (hH : IsSelfAdjoint H) : IsSelfAdjoint (e H) := by
  rw [IsSelfAdjoint,← map_star,show star H = H from hH]

theorem bound (hH : ‖H‖ ≤ K) : ‖e H‖ ≤ K := by
  rwa [StarAlgEquiv.norm_map]

theorem factor (hf : Factor K F) : Factor K (fun h => e (F h)) := by
  induction hf with
  | phi hH hD hnH hnD hf =>
    exact .phi (sa e hH) (sa e hD) (bound e hnH) (bound e hnD) (phi_map e hf)
  | twist hE hlog hH hnH hnN hnB hf =>
    have hh := twist_map e hf
    have hN := bound e hnN
    have hB := bound e hnB
    rw [numbers,modes] at hh
    rw [numbers] at hN
    rw [modes] at hB
    exact .twist (resolution e hE) hlog (sa e hH) (bound e hnH) hN hB hh
  | adjoint hf ih =>
    simp only [map_star]
    exact .adjoint ih

end FourierSchur.HolomorphicMap

end
end

-- Holomorphic Phase
section

/-!
# Lemma 6.4 from real regularized products

Only the action on the Hecke lines from Lemma 6.3 and the numerical
parameters of Lemma F.4 are inputs.  All queries in the conclusion use the
prescribed real product.  The complex continuation is local to the proof.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HolomorphicPhase

open Set Matrix
open FourierSchur.HolomorphicProduct FourierSchur.HilbertConnection
open FourierSchur.HeckeEncoding FourierSchur.HeckeTensor FourierSchur.PhaseLogHecke
open FourierSchur.PhaseLogCalls FourierSchur.PhaseLogResult FourierSchur.PhaseLogRetained
open FourierSchur.PhaseLogComplete (Accurate)
open FourierSchur.Transport (cis)

abbrev Connections (k d : ℕ) := List (ℝ → Op (EuclideanSpace ℂ (Register k d)))

def matrix {k d : ℕ} (L : Connections k d) (h : ℝ) :
    Matrix (Register k d) (Register k d) ℂ :=
  (Matrix.toEuclideanCLM (n:=Register k d) (𝕜:=ℂ)).symm (product L h)

def Carries {k d : ℕ} (T : Realization k d) (L : Connections k d) : Prop :=
  ∀ h ∈ Icc (-1:ℝ) 0, ∀ x : Labels k d, ∃ r : ℝ,
    matrix L h *ᵥ (fun i => atParameter T 0 i x) = cis r • (fun i => atParameter T h i x)

theorem run_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : ℝ → Matrix ι ι ℂ}
    {h : ℝ} (hs : ∀ a ∈ Icc h 0, S a = T a) {l : List Query} (hl : Inside h l) :
    run S l = run T l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [run,run,ih (fun r hr => hl r (List.mem_cons_of_mem q hr))]
    simp only [gate,hs _ (hl q (by simp))]

theorem lemma_6_4 {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ K : ℝ, 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ n : ℕ, ∀ h ∈ Icc (-1:ℝ) 0,
          program n p h = (program n p (-1)).map (scale (-h)) ∧
          Inside h (program n p h) ∧ ((program n p h).length : ℝ) ≤ B*L^2 ∧
          ∀ (k d : ℕ) (T : Realization k d) (P : Connections k d),
            (P.length:ℝ) ≤ K → (∀ F ∈ P, Factor K F) → Carries T P →
            (run (matrix P) (program n p h))ᴴ * run (matrix P) (program n p h) = 1 ∧
            Accurate T (run (matrix P) (program n p h)) h (Real.exp (-A*L)) := by
  let D := 3000+C
  have hd : 0 ≤ D := by unfold D; linarith
  obtain ⟨B,hB,h⟩ := uniform ha (by positivity : 0 ≤ 3*D + (3:ℕ)*D)
  refine ⟨B,hB,fun L hL => ?_⟩
  obtain ⟨p,hp,hpl,h⟩ := h L hL
  refine ⟨p,hp,hpl,fun K hk hk' => ?_⟩
  have hkl : K ≤ Real.exp (D*L) := hk'.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold D; linarith) (by linarith)))
  obtain ⟨h₁,h₂⟩ := growth 3 hd hL hk hkl
  have hm : 6000*K^3 ≤ Real.exp ((3*D+(3:ℕ)*D)*L) := by
    apply le_trans _ h₂
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith) (by positivity)
  obtain ⟨n,hn⟩ := h K hk h₁
  refine ⟨n,fun t ht => ?_⟩
  obtain ⟨hin,hsize,he⟩ := hn t ht
  refine ⟨(retained t n p).symm,hin,hsize,?_⟩
  intro k d T P hl hf hg
  obtain ⟨S,hpath,hr⟩ := analytic_path hk P hl hf
  have eq (a : ℝ) (ha : a ∈ Icc (-1:ℝ) 0) : S a = matrix P a :=
    hr a ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hg' : CarriesLines T S := by
    intro a ha
    rw [eq a ha]
    exact hg a ha
  have hr' := run_eq (S:=fun a : ℝ => S a)
    (fun a ha => eq a ⟨ht.1.trans ha.1,ha.2⟩) hin
  rw [← hr']
  constructor
  · exact run_unitary (S:=fun a : ℝ => S a)
      (fun a ha => hpath.isometry a ⟨ht.1.trans ha.1,ha.2⟩) hin
  · exact all_columns hg' (he _ (by positivity) hm _ S hpath)

end FourierSchur.HolomorphicPhase

end
end

-- Two Groups Product
section

/-!
# Actual connection products for arbitrary site and alphabet trees

The leaf counts here are not asymptotic estimates. A bisection appears
once for each pair of internal nodes of the two trees.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsProduct
open Finset TwistTree MixedConnection SiteConnection TwistSites HilbertConnection
open Connection ConnectionCommute ModeDecomposition HolomorphicProduct
open TwoGroupsBounds

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {A B : Finset S} {I J : Finset α} {K : ℝ}

def letters {α : Type*} [DecidableEq α] {I : Finset α} : TwistTree.Tree I → ℕ
  | .leaf _ => 0
  | .branch _ l r => letters r + letters l + 1

def sites {S : Type*} : Site S → ℕ
  | .empty | .leaf _ => 0
  | .node l r => sites r + sites l + 1

def size (S α : Type*) [Fintype S] [Fintype α] : ℝ :=
  let m := (Fintype.card α:ℝ) * Fintype.card S
  2 + m + m^2

theorem lower (S α : Type*) [Fintype S] [Fintype α] : 2 ≤ size S α := by
  unfold size
  dsimp only
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem factor (hab : Disjoint A B) (hk : size S α ≤ K) {F : ℝ → Op (Space S α)}
    (hf : ∀ h, C o A B I J h (F h)) : Factor K F := by
  let m := (Fintype.card α:ℝ) * Fintype.card S
  have hm : 2 + m + m^2 ≤ K := hk
  have hm1 : m ≤ K := by nlinarith [sq_nonneg m]
  have hm2 : m^2 ≤ K := by linarith [show 0 ≤ m by unfold m; positivity]
  refine twist_words o hab I J ((log_dimension S α).trans hm1)
    ((coupling_le o A B I).trans hm2) ((number_le o B J).trans hm1) ?_
  intro h _
  obtain ⟨X,hx⟩ := models_exist o hab I J h
  have hs : Split X.b X.p X.q (F h) := hx.limit_iff.mpr (hf h)
  obtain ⟨hb,hp,_,Y,hy,hy',ht⟩ := hs
  have hsk (t : ℝ) (_ : t ∈ Set.Ioi (0:ℝ)) := twist_skew _ _ _ hb hp t
  have huy := propagator_unitary isOpen_Ioi isPreconnected_Ioi hsk hy'
    (by norm_num : (1:ℝ) ∈ Set.Ioi 0) hy
  refine ⟨Y,⟨hy,huy,?_⟩,?_⟩
  · intro t ht
    have hw : Infinity.field X.b X.p X.q t = turn (numberOp o B J) t (pole o A B I h) :=
      hx.rotated _
    have he := hy' t ht
    rw [twist,hw,smul_mul_assoc] at he
    exact he
  · have hx0 : X.b + X.p + X.q = pole o A B I h := hx.value
    rw [hx0,hx.constant] at ht
    simpa only [children,pole,coupling,left,right,residue,smul_add] using! ht

def Program {R : Type*} [CStarAlgebra R] (K : ℝ) (n : ℕ) (F : ℝ → R) : Prop :=
  ∃ L : List (ℝ → R), L.length = n ∧ (∀ f ∈ L, Factor K f) ∧ ∀ h, product L h = F h

theorem empty {R : Type*} [CStarAlgebra R] (K : ℝ) :
    Program K 0 (fun _ => (1:R)) := by
  exact ⟨[],rfl,by simp,by simp [product]⟩

theorem singleton {R : Type*} [CStarAlgebra R] {F : ℝ → R} (hf : Factor K F) :
    Program K 1 F := by
  exact ⟨[F],rfl,by simpa using hf,by simp [product]⟩

theorem Program.mul {R : Type*} [CStarAlgebra R] {n m : ℕ} {F G : ℝ → R}
    (hf : Program K n F) (hg : Program K m G) : Program K (n+m) (fun h => F h * G h) := by
  obtain ⟨L,hl,hl',hl''⟩ := hf
  obtain ⟨M,hm,hm',hm''⟩ := hg
  refine ⟨L++M,by simp [hl,hm],?_,?_⟩
  · intro f h
    exact (List.mem_append.mp h).elim (hl' f) (hm' f)
  · intro h
    dsimp only
    rw [← hl'' h,← hm'' h,product,List.map_append,List.prod_append]
    rfl

variable [Nonempty α]

theorem cut_program (o : S → Bool) (hk : size S α ≤ K) (hab : Disjoint A B)
    (t : TwistTree.Tree I) : Program K (letters t) (fun h => cut o h t A B) := by
  induction t with
  | leaf hI =>
    have he (h : ℝ) : cut o h (.leaf hI) A B = (1 : Op (Space S α)) :=
      cut_unique o h (.leaf hI) hab (by rw [Product])
    simp only [he,letters]
    exact empty _
  | @branch I J l r hl hr =>
    choose F hF using fun h => exists_C o hab I J h
    have he (h : ℝ) : cut o h (.branch J l r) A B =
        cut o h r A B * cut o h l A B * F h := by
      apply cut_unique o h _ hab
      rw [Product]
      exact ⟨_,_,_,cut_product _ _ _ hab,cut_product _ _ _ hab,hF h,rfl⟩
    simp only [he,letters]
    exact (hr.mul hl).mul (singleton (factor hab hk hF))

theorem eval_program (o : S → Bool) (hk : size S α ≤ K) (t : TwistTree.Tree I)
    {s : Site S} (hs : s.Valid) :
    Program K (sites s * letters t) (fun h => eval o h t s) := by
  induction s with
  | empty | leaf =>
    simp only [sites,zero_mul,eval]
    exact empty _
  | node l r hl hr =>
    rw [Site.valid_node] at hs
    simp only [sites,add_mul,one_mul,eval]
    exact ((hr hs.2.1).mul (hl hs.1)).mul (cut_program o hk hs.2.2 t)

end FourierSchur.TwoGroupsProduct

end
end

-- Twist Tree Alphabet
section

/-! # Lemma 6.3. Pushing an associator through a complete alphabet tree

The mixed-site identity F.2 supplies the two smaller associators.
Nested commutation groups corresponding child operations, so each
smaller associator disappears by induction down to singletons.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites ConnectionCommute

theorem zip {M : Type*} [Monoid M] {x y z u v w : M}
    (hzu : Commute z u) (hzv : Commute z v) (hyu : Commute y u) :
    x*y*z * (u*v*w) = x*u * (y*v) * (z*w) := by
  simp only [mul_assoc,hzu.left_comm,hzv.left_comm,hyu.left_comm]

theorem descend {M : Type*} [Monoid M] {a b c d f g h l r x y : M}
    (hx : a*b*f = g*h*c*d) (hl : l*g = x) (hr : r*h = y)
    (hgh : Commute g h) (hlh : Commute l h) :
    r*l*(a*b)*f = y*x*(c*d) := by
  rw [mul_assoc (r*l),hx,← hr,← hl]
  simp only [mul_assoc,hgh.left_comm,hlh.left_comm]

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B D A' B' : Finset S} {I J : Finset α} {h : ℝ}
  {F G H U V W T X Y : Op (Space S α)}

theorem zip_children {l : Tree (left I J)} {r : Tree (right I J)}
    (hab : Disjoint A B) (hab' : Disjoint A' B') (hs : A ∪ B ⊆ A' ∨ A ∪ B ⊆ B')
    (hl : Product d A B h l Y) (hz : C d A B I J h U)
    (hu : Product d A' B' h r V) (hv : Product d A' B' h l W) :
    X*Y*U * (V*W*T) = X*V * (Y*W) * (U*T) :=
  zip (product_nested hab hab' hz hu hs (.inr (Subset.refl _)))
    (product_nested hab hab' hz hv hs (.inl (Subset.refl _)))
    (product_disjoint hab hab' hl hu (.inl (disjoint_children I J)))

theorem child_phi_commute (hg : reassociate d A B D (left I J) h G)
    (hh : reassociate d A B D (right I J) h H) : Commute G H := by
  apply Phi.commute hg hh <;> exact pole_disjoint d (disjoint_children I J) _ _ _ _ h h

theorem alphabet [Nonempty α] (hab : Disjoint A B) (had : Disjoint A D)
    (hbd : Disjoint B D) {t : Tree I}
    (hf : reassociate d A B D I h F)
    (hu : Product d A B h t U) (hv : Product d B D h t V)
    (hw : Product d A (B ∪ D) h t W) (ht : Product d (A ∪ B) D h t T) :
    V * W * F = U * T := by
  induction t generalizing F U V W T with
  | leaf hi =>
    rw [Product] at hu hv hw ht
    rw [hu,hv,hw,ht,leaf_phi hab had hbd hi hf,mul_one]
  | @branch I J l r il ir =>
    rw [Product] at hu hv hw ht
    obtain ⟨ur,ul,u,hur,hul,hU,rfl⟩ := hu
    obtain ⟨vr,vl,v,hvr,hvl,hV,rfl⟩ := hv
    obtain ⟨wr,wl,w,hwr,hwl,hW,rfl⟩ := hw
    obtain ⟨tr,tl,t,htr,htl,hT,rfl⟩ := ht
    obtain ⟨G,hg⟩ := exists_reassociate d hab hbd (left I J) h
    obtain ⟨H,hh⟩ := exists_reassociate d hab hbd (right I J) h
    have hat := disjoint_union_left.mpr ⟨had,hbd⟩
    have haw := disjoint_union_right.mpr ⟨hab,had⟩
    rw [zip_children hbd haw (.inr (Subset.refl _)) hvl hV hwr hwl,
      zip_children hab hat (.inl (Subset.refl _)) hul hU htr htl]
    exact descend (TwistBinary.lemma_F_2 hab had hbd hf hg hh hU hV hW hT)
      (il hg hul hvl hwl htl) (ir hh hur hvr hwr htr) (child_phi_commute hg hh)
      ((product_phi hbd hvl hh (.inl (disjoint_children I J))).mul_left
       (product_phi haw hwl hh (.inl (disjoint_children I J))))

end FourierSchur.TwistTree

end
end

-- Twist Tree Widths
section

/-! # Lemma 6.1. At most two alphabet interval sizes per level -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Finset
variable {α : Type*} [LinearOrder α] {I : Finset α}

def widths {K : Finset α} : Tree K → ℕ → Finset ℕ
  | _, 0 => {K.card}
  | .leaf _, _+1 => ∅
  | .branch _ l r, n+1 => widths l n ∪ widths r n

theorem width_bounds {t : Tree I} (ht : Balanced t) {m n x : ℕ} (hm : m ≤ I.card)
    (hI : I.card ≤ m+1) (hx : x ∈ widths t n) : m / 2^n ≤ x ∧ x ≤ m / 2^n + 1 := by
  induction n generalizing I m with
  | zero =>
    rw [widths,mem_singleton] at hx
    rw [hx,pow_zero,Nat.div_one]
    exact ⟨hm,hI⟩
  | succ n ih =>
    cases t with
    | leaf => simp [widths] at hx
    | branch J l r =>
      rw [Balanced] at ht
      obtain ⟨_,hl,hr,hbl,hbr⟩ := ht
      rw [widths,mem_union] at hx
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      rcases hx with hx|hx
      · exact ih hbl (by omega) (by omega) hx
      · exact ih hbr (by omega) (by omega) hx

theorem two_sizes {t : Tree I} (ht : Balanced t) (n : ℕ) : (widths t n).card ≤ 2 := by
  let k := I.card / 2^n
  have hs : widths t n ⊆ ({k,k+1} : Finset ℕ) := by
    intro x hx
    have he := width_bounds ht le_rfl (Nat.le_succ _) hx
    rw [mem_insert,mem_singleton]
    unfold k
    omega
  exact (card_le_card hs).trans (by simp)

end FourierSchur.TwistTree

end
end

-- C Two Exact
section

/-! # Algorithm C.1 before rounding, including invertibility at every step -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoExact
open CTwoBase CTwoRow CTwoStability CTwoSystem Finset
open CTwoRound (decode)
open CTwoSweep (solved observed initial_diag missing_side point)
variable {m w L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (T : Data m ι w) (p : Fin m → Bool)

/-- The exact corrections in elimination order. -/
def correction (d : Bool) (i : Fin m) : Block ι :=
  if h : 0 < (pos d i).val then
    let j := prev d i h
    decode (side T d i) *
      (decode (diag T j (select d p j)) - correction d j)⁻¹ *
        decode (side T (!d) j)
  else 0
termination_by (pos d i).val
decreasing_by
  have he := prev_eq d i h
  omega

def pivot (d : Bool) (i : Fin m) : Block ι :=
  decode (diag T i (select d p i)) - correction T p d i

theorem step (d : Bool) {i j : Fin m} (h : (pos d j).val+1 = (pos d i).val) :
    correction T p d i = decode (side T d i) * (pivot T p d j)⁻¹ * decode (side T (!d) j) := by
  have hp : 0 < (pos d i).val := by omega
  have he : prev d i hp = j := pos_inj d (Fin.ext
    (Nat.add_right_cancel ((prev_eq d i hp).trans h.symm)))
  rw [correction,dif_pos hp,he]
  rfl

theorem propagate (d : Bool) (i : Fin m) (X : Fin m → Block ι)
    (hu : ∀ j, pos d j < pos d i → IsUnit (pivot T p d j).det)
    (hx : ∀ j, pos d j < pos d i →
      decode (diag T j (select d p j)) * X j + link T d j X + link T (!d) j X = 0) :
    link T d i X = -(correction T p d i * X i) := by
  by_cases h : 0 < (pos d i).val
  · let j := prev d i h
    have he : (pos d j).val + 1 = (pos d i).val := prev_eq d i h
    have hj : pos d j < pos d i := by omega
    have hr := propagate d j X (fun k hk => hu k (hk.trans hj))
      (fun k hk => hx k (hk.trans hj))
    have ht : pivot T p d j * X j = -(decode (side T (!d) j) * X i) := by
      apply eq_neg_of_add_eq_zero_left
      rw [pivot,Matrix.sub_mul,sub_eq_add_neg,← hr,← link_adj T (!d) ((rev_rel d i j).mpr he)]
      exact hx _ hj
    have hh := congrArg (fun Y => (pivot T p d j)⁻¹ * Y) ht
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu j hj), Matrix.one_mul,Matrix.mul_neg] at hh
    rw [link_adj T d he,step T p d he,hh,Matrix.mul_neg,Matrix.mul_assoc,Matrix.mul_assoc]
  · rw [link,dif_neg h,correction,dif_neg h,Matrix.zero_mul,neg_zero]
termination_by (pos d i).val
decreasing_by exact hj

omit [Fintype ι] [DecidableEq ι] in
theorem zero_error (U J : Finset (Fin m)) :
    perturbed (band T) p U J 0 = full (band T) p U J := by
  have he : adjust J (0 : Fin m → Block ι) = 0 := by
    ext
    simp [adjust]
  rw [perturbed,he,add_zero]

theorem unit (h : Stable (band T) L) (d : Bool) (i : Fin m) :
    IsUnit (pivot T p d i).det := by
  have hu : ∀ j, pos d j < pos d i → IsUnit (pivot T p d j).det := by
    intro j hj
    exact unit h d j
  have hv : IsUnit (perturbed (band T) p (observed d) (initial d i) 0).det := by
    rw [zero_error]
    exact (h.bound _ _ _ (initial_interval d i)).1
  let X := column T p (observed d) (initial d i) 0 (point d i)
  have heq (j : Fin m) (hj : pos d j ≤ pos d i) :
      decode (diag T j (select d p j)) * X j +
        link T d j X + link T (!d) j X = if j = i then 1 else 0 := by
    rw [← initial_diag]
    have he := column_equation T p _ _ _ hv (point d i) j ((initial_iff _ _ _).mpr hj)
    simp only [Pi.zero_apply,add_zero] at he
    cases d
    · exact he
    · rw [add_right_comm]
      exact he
  have he := propagate T p d i X hu (by
    intro j hj
    have hji : j ≠ i := fun e => hj.ne (congrArg (pos d) e)
    exact (heq j hj.le).trans (if_neg hji))
  have hz := missing_side T d i X (column_out T p _ _ _ _)
  have hp : pivot T p d i * X i = 1 := by
    have hr := heq i le_rfl
    rw [he,hz,add_zero,if_pos rfl] at hr
    rw [pivot,Matrix.sub_mul,sub_eq_add_neg]
    exact hr
  exact (solved hp).1
termination_by (pos d i).val
decreasing_by exact hj

def center (i : Fin m) : Block ι :=
  decode (diag T i none) - correction T p false i - correction T p true i

theorem inverse (h : Stable (band T) L) (i : Fin m) :
    IsUnit (center T p i).det ∧ ∀ a b, (center T p i)⁻¹ a b =
      (full (band T) p (Ici i) univ)⁻¹ (idx i a) (idx i b) := by
  have hu : IsUnit (perturbed (band T) p (Ici i) univ 0).det := by
    rw [zero_error]
    exact (h.bound p (Ici i) univ (fun _ _ _ _ _ _ _ => mem_univ _)).1
  let q : ↑(univ : Finset (Fin m)) := ⟨i,mem_univ _⟩
  let X := column T p (Ici i) univ 0 q
  have row (j : Fin m) :
      diagonal (band T) p (Ici i) j * X j +
        link T false j X + link T true j X = if j = i then 1 else 0 := by
    have hr := column_equation T p _ _ _ hu q j (mem_univ _)
    simp only [Pi.zero_apply,add_zero] at hr
    exact hr
  have hh (d : Bool) : link T d i X = -(correction T p d i * X i) := by
    refine propagate T p d i X (fun j _ => unit T p h d j) ?_
    intro j hj
    have hji : j ≠ i := fun e => hj.ne (congrArg (pos d) e)
    have ht := row j
    rw [if_neg hji] at ht
    cases d
    · have hl : j < i := hj
      simp only [diagonal,band,mem_Ici,if_neg hl.not_ge] at ht
      exact ht
    · have hl : i < j := Fin.rev_lt_rev.mp hj
      rw [add_right_comm]
      simp only [diagonal,band,mem_Ici,if_pos hl.le] at ht
      exact ht
  have hx : center T p i * X i = 1 := by
    have hr := row i
    rw [if_pos rfl,hh false,hh true] at hr
    rw [center,Matrix.sub_mul,Matrix.sub_mul,sub_eq_add_neg,sub_eq_add_neg]
    simp only [diagonal,band,mem_Ici,le_refl,if_true] at hr
    exact hr
  obtain ⟨hc,hv⟩ := solved hx
  refine ⟨hc,fun a b => ?_⟩
  have eqx : X i a b = (perturbed (band T) p (Ici i) univ 0)⁻¹ (idx i a) (idx i b) :=
    column_mem T p _ _ _ q q a b
  rw [hv,eqx,zero_error]

end FourierSchur.CTwoExact

end
end

-- C Two Precision
section

/-! # Every computed pivot is the corner of a perturbed interval inverse -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoPrecision
open CTwoBase CTwoRow CTwoStability CTwoSystem CTwoSweep
open CTwoRound (Kernel decode)
variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (K : Kernel ι (precision L)) (T : Data m ι (precision L)) (p : Fin m → Bool)

structure Good (d : Bool) (i : Fin m) : Prop where
  small : ∀ a b, |debt K T p d i a b| ≤ ((2:ℝ)^precision L)⁻¹
  unit : IsUnit (pivot K T p d i).det
  bound : ∀ a b, |(pivot K T p d i)⁻¹ a b| ≤ 2*(scale L)^2

theorem side_bound (h : Stable (band T) L) (d : Bool) {i j : Fin m}
    (he : (pos d j).val+1 = (pos d i).val) (a b : ι) :
    |decode (side T d i) a b| ≤ scale L := by
  obtain ⟨_,hb,_⟩ := h.bound (fun _ => false) ∅ Finset.univ
    (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
  have ht := hb (idx i a) (idx j b)
  change |entry (band T) (fun _ => false) ∅ i j a b| ≤ scale L at ht
  have hij : i ≠ j := by intro e; subst j; omega
  cases d
  · change j.val+1 = i.val at he
    rw [entry,if_neg hij,if_pos he] at ht
    exact ht
  · have he' : i.val+1 = j.val := (rev_rel false j i).mp he
    rw [entry,if_neg hij,if_neg (by omega : j.val + 1 ≠ i.val),if_pos he'] at ht
    exact ht

theorem step_small (h : Stable (band T) L) (hs : Size m ι L) (d : Bool) (i : Fin m)
    (ih : ∀ j, pos d j < pos d i → Good K T p d j) (a b : ι) :
    |debt K T p d i a b| ≤ ((2:ℝ)^precision L)⁻¹ := by
  by_cases h₀ : 0 < (pos d i).val
  · let j := prev d i h₀
    have e : (pos d j).val+1 = (pos d i).val := prev_eq d i h₀
    have e' := (rev_rel d i j).mpr e
    have hj := ih j (by omega)
    have ht := product_bound hs i (side_bound T h d e) hj.bound (side_bound T h (!d) e') a b
    have hr := K.product_error (diag T j (select d p j)) (corr K T p d j)
      (side T d i) (side T (!d) j) hj.unit a b ht
    rw [debt,Matrix.sub_apply,abs_sub_comm,exact_adj K T p d e,corr_step K T p d i j e]
    exact hr
  · rw [debt,exactAt,dif_neg h₀,corr_zero K T p d i (by omega),zero_decode,sub_self,
      Matrix.zero_apply,abs_zero]
    positivity

theorem good (h : Stable (band T) L) (hs : Size m ι L) (d : Bool) (i : Fin m) :
    Good K T p d i := by
  have ih : ∀ j, pos d j < pos d i → Good K T p d j := by
    intro j hj
    exact good h hs d j
  have hm := step_small K T p h hs d i ih
  have he : Small L (debt K T p d) (initial d i) := by
    intro j hj a b
    have hj' := (initial_iff _ _ _).mp hj
    have hh : |debt K T p d j a b| ≤ ((2:ℝ)^precision L)⁻¹ := by
      rcases hj'.lt_or_eq with e|e
      · exact (ih j e).small a b
      · rw [pos_inj d e]
        exact hm a b
    exact hh.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨hu,hb,_⟩ := invertible h hs p (observed d) (initial d i) (initial_interval d i) he
  obtain ⟨hp,hv⟩ := one_sided K T p d i (fun j hj => (ih j hj).unit) hu
  refine ⟨hm,hp,fun a b => ?_⟩
  rw [hv]
  exact hb _ _
termination_by (pos d i).val
decreasing_by exact hj

end FourierSchur.CTwoPrecision

end
end

-- C Build Model
section

/-! C.4. Interval systems on whole sites, with arbitrary auxiliary right
sides and a uniform bound 2^(7500 L²). -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildModel
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer
variable {m L : ℕ}

structure Weights (m L : ℕ) where
  diag : Fin m → Bool → ℝ
  tap : Fin m → Bool → Bool → Code L → Deg L → ℝ

structure Valid (A : Sites m L) (f : Weights m L) : Prop where
  exp : ∀ i c, |f.diag i c - Real.exp (logSum A i (scale L c))| ≤ 1 / budget L
  off : ∀ i c b j, rank b j < rank b i → ∀ a,
    |f.tap i c b (slot A b i j) a - raw A i c b j a| ≤ 1 / budget L
  empty : ∀ i c b s, (∀ j, rank b j < rank b i → slot A b i j ≠ s) → ∀ a, f.tap i c b s a = 0

variable (A : Sites m L) (f : Weights m L) (J : Finset (Fin m))

def output : Output m := of fun i j => if j = i.1 then f.diag i.1 i.2 else
  ∑ a, f.tap i.1 i.2 (dir i.1 j) (slot A (dir i.1 j) i.1 j) a * power A (dir i.1 j) j a

def diag : Matrix (Out J) J ℝ :=
  of fun i j => if j = i.1 then f.diag i.1.val i.2 else 0

def taps : Matrix (Out J) (Memory J L) ℝ :=
  of fun i t => if i.1 = t.1 then f.tap i.1.val i.2 t.2.1 t.2.2.1 t.2.2.2 else 0

theorem bound_perturb {q x y : ℝ} (h : 2 ≤ q) (he : |x-y| ≤ 1/q) (hy : |y| ≤ q/2) :
    |x| ≤ q := by
  have hh := (div_le_one (by linarith : 0 < q)).mpr (show (1:ℝ) ≤ q by linarith)
  linarith [(abs_sub_abs_le_abs_sub x y)]

theorem diag_bound (hf : Valid A f) : Bound (budget L) 1 (diag f J) := by
  intro i j
  simp only [diag,of_apply,pow_one]
  split
  · exact bound_perturb (budget_two A.large) (hf.exp _ _) (exp_budget A _ _)
  rw [abs_zero]
  linarith [budget_two A.large]

theorem tap_bound (hf : Valid A f) : Bound (budget L) 1 (taps f J) := by
  intro i t
  simp only [taps,of_apply,pow_one]
  split
  · by_cases h : ∀ j, rank t.2.1 j < rank t.2.1 i.1.val → slot A t.2.1 i.1.val j ≠ t.2.2.1
    · rw [hf.empty _ _ _ _ h,abs_zero]; linarith [budget_two A.large]
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    rw [← he]
    exact bound_perturb (budget_two A.large) (hf.off _ _ _ _ hj _) (raw_bound A _ _ _ hj _)
  rw [abs_zero]
  linarith [budget_two A.large]

theorem tap_own (hf : Valid A f) (i : Fin m) (c b : Bool) (a : Deg L) :
    f.tap i c b none a = 0 := by
  exact hf.empty _ _ _ _ (fun _ hj => (CFourSlots.before A hj.le).mpr hj) _

theorem approx (hf : Valid A f) (i : Fin m × Bool) (j : Fin m) :
    |output A f i j - ideal A i j| ≤ 1/size L^90 := by
  have h := A.large
  have hp : 0 < budget L := by linarith [budget_two h]
  rcases i with ⟨i,c⟩
  by_cases he : j = i
  · subst j
    simp only [output,of_apply,if_true,ideal,kernelRow,mul_one]
    have := L_pos h
    have le : size L ^ 90 ≤ budget L := pow_le_pow_right₀ (one_size _) (by omega)
    have hn := one_size L
    exact (hf.exp i c).trans (one_div_le_one_div_of_le (by positivity) le)
  rw [← raw_expansion A i c he]
  simp only [output,of_apply,if_neg he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (loss h)
  calc
    _ ≤ ∑ _ : Deg L, 1/budget L * size L^(degree L) := by
      apply sum_le_sum
      intro a _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (hf.off _ _ _ _ (rank_lt.mpr ⟨he,rfl⟩) a) (power_bound A _ _ _) (abs_nonneg _) (by positivity)
    _ = _ := by simp [Deg]

theorem contribution (hf : Valid A f) (i : J) (c : Bool) (j : J) (b : Bool) :
    (∑ s : Code L, ∑ a : Deg L, taps f J (i,c) (i,b,s,a) *
      (P (plan A (Deg L)) J * inject A J) (i,b,s,a) j) =
      if rank b j.val < rank b i.val then
        ∑ a, f.tap i.val c b (slot A b i.val j.val) a * power A b j.val a else 0 := by
  simp_rw [transported]
  rw [sum_eq_single (slot A b i.val j.val)]
  · rcases lt_trichotomy (rank b j.val) (rank b i.val) with h|h|h
    · simp [taps,h,h.le]
    · have e : i = j := Subtype.ext (rank_eq.mp h).symm
      subst i
      simp [taps,own,tap_own A f hf]
    · simp [h.not_ge,h.not_gt]
  · intro s _ hs
    simp [hs]
  · simp

theorem shortened (hf : Valid A f) (i : J) (c : Bool) (j : J) :
    (taps f J * P (plan A (Deg L)) J * inject A J) (i,c) j =
      if j = i then 0 else
        ∑ a, f.tap i.val c (dir i.val j.val) (slot A (dir i.val j.val) i.val j.val) a * power A (dir i.val j.val) j.val a := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single i]
  · simp_rw [Fintype.sum_prod_type,contribution A f J hf,rank_lt]
    by_cases he : j = i
    · subst j
      simp
    · have hn : j.val ≠ i.val := fun e => he (Subtype.ext e)
      simp [he,hn]
  · intro k _ hk
    simp [taps,Ne.symm hk]
  · simp

theorem response (hf : Valid A f) : diag f J + taps f J * P (plan A (Deg L)) J * inject A J =
    rowsOn J (output A f) := by
  ext ⟨i,c⟩ j
  rw [Matrix.add_apply,shortened A f J hf]
  by_cases h : j = i
  · subst i; simp [diag,rowsOn,output]
  · simp [diag,rowsOn,output,h]

def matrix (p : Bits m) (U : Finset (Fin m)) : Matrix (CFour.Vars J L) (CFour.Vars J L) ℝ :=
  system J (taps f J) (inject A J) (diag f J) (Z (plan A (Deg L)) J) p U

local instance (J : Finset (Fin m)) (L : ℕ) : DecidableEq (CFour.Vars J L) :=
  CFour.blockDecEq J (Memory J L)

set_option maxHeartbeats 800000 in
theorem interval_bound (hf : Valid A f) (h : Interval J) (p : Bits m) (U : Finset (Fin m)) :
    IsUnit (matrix A f J p U).det ∧
    EuclideanLE (matrix A f J p U) ((2:ℝ)^(7500*L^2)) ∧
    EuclideanLE (matrix A f J p U)⁻¹ ((2:ℝ)^(7500*L^2)) := by
  have hq := budget_two A.large
  have hi := CFourSystem.inverse_bound (Y := Memory J L) J
    (taps f J) (inject A J) (diag f J) (Z (plan A (Deg L)) J) (P (plan A (Deg L)) J)
    (Q := budget L) (N := size L) (F := output A f) (x := A.x)
    A.geom A.large (by linarith [A.count]) (entry_error A (approx A f hf)) p U
    (CFour.fixed_inverse A J h) (response A f J hf) hq (budget_big A.large)
    (CFour.card_bound J A.large A.count) (tap_bound A f J hf) (CFour.inject_bound A J) (diag_bound A f J hf)
    (CFour.Z_bound A J) (CFour.P_bound A J)
  rw [← budget_exp L]
  refine ⟨hi.1,hi.2.1,hi.2.2⟩

/-- With zero auxiliary right sides, the lower block equations hold for the exact
moment and output columns. The upper block picks or averages each pair of rows. -/
theorem column_equations (hf : Valid A f) (h : Interval J) (p : Bits m) (U : Finset (Fin m)) :
    matrix A f J p U *
      fromRows (1 : Matrix J J ℝ) (fromRows (rowsOn J (output A f))
        (P (plan A (Deg L)) J * inject A J)) =
      fromRows (restricted (selected p U (output A f)) J) 0 := by
  have he := realizes J (taps f J) (inject A J) (diag f J)
    (Z (plan A (Deg L)) J) (P (plan A (Deg L)) J) (CFour.fixed_inverse A J h)
  rw [response A f J hf] at he
  rw [matrix,system,H,fromBlocks_mul_fromRows,Matrix.zero_mul,zero_add,
    fromCols_mul_fromRows,Matrix.zero_mul,add_zero,choose_mul,Matrix.mul_one,he,neg_add_cancel]

end FourierSchur.CBuildModel

end
end

-- C Build Scan Defs
section

/-! # C.4. Directional moment and representative registers -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff CFourLog Finset
open scoped Classical

variable {m L : ℕ}

abbrev Input (L : ℕ) := SlotState L × SiteInfo L

def tile (L : ℕ) (p : Time L) : Code L → Bool
  | none => false
  | some (e,a) => decide (e.val = Interpolation.level L p.1.toNat p.2.toNat) &&
      decide (p.1.toNat / 2^e.val = p.2.toNat / 2^e.val + (a.val+1))

def route (L : ℕ) (x : Input L) (s : Code L) : Code L → Bool :=
  tile L (x.2.1,(x.1 s).2.1)

def hit (L : ℕ) (x : Input L) (t s : Code L) : Bool :=
  (x.1 s).1 && route L x s t

def pick (L : ℕ) (x : Input L) (t : Code L) : List (Code L) → Bool × Tick L
  | [] => (false,x.2.1)
  | s::l => if hit L x t s then (true,(x.1 s).2.1) else pick L x t l

def total (L : ℕ) (x : Input L) (t : Code L) (a : Deg L) : Power L :=
  ∑ s, if hit L x t s then (x.1 s).2.2 a else 0

def first (L : ℕ) (z : SiteInfo L) : SlotState L :=
  fun t => if t = none then (true,z) else (false,z.1,fun _ => 0)

def step (L : ℕ) (x : Input L) : SlotState L :=
  fun t => if t = none then (true,x.2) else
    let p := pick L x t univ.toList
    (p.1,p.2,total L x t)

def bucket (A : Sites m L) (b : Bool) (i : Fin m) (s : Code L) : Finset (Fin m) :=
  univ.filter fun j => rank b j ≤ rank b i ∧ slot A b i j = s

structure Good (A : Sites m L) (b : Bool) (i : Fin m) (q : SlotState L) : Prop where
  active : ∀ s, (q s).1 = true ↔ (bucket A b i s).Nonempty
  witness : ∀ s, ∃ j, rank b j ≤ rank b i ∧ A.tick b j = (q s).2.1.toNat ∧
    (if (q s).1 then slot A b i j = s else j = i)
  values : ∀ s a, ((q s).2.2 a).toNat = ∑ j ∈ bucket A b i s, A.tick b j ^ a.val

end FourierSchur.CBuildScan

end
end

-- C Two Pack
section

/-! # C.2 and C.4. Five blocks for each site

The inputs are the coefficients for unset, false, and true bits, in that
order. The two off-diagonal blocks come from the unset system.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.CTwoPack
open BitCircuit CBuildBase CTwoPackFixed RoutingCircuit
open CTwoSystem (precision)
open CTwoRound (M decode)
open Polynomial (X)
variable {m L : ℕ}

abbrev Input (m L : ℕ) := Band m L × Band m L × Band m L
abbrev Output (m L : ℕ) := CTwoBase.Data m (Lane L) (precision L)

def block (b : Band m L) (i : Fin m) (k : Fin 3) : M (Lane L) (precision L) :=
  fun a c => promote (precision L) (b i k a c)

def pack (z : Input m L) : Output m L :=
  fun i => (block z.1 i 1,block z.2.1 i 1,block z.2.2 i 1,block z.1 i 0,block z.1 i 2)

def choose (z : Input m L) : Option Bool → Band m L
  | none => z.1
  | some false => z.2.1
  | some true => z.2.2

theorem decode_block (b : Band m L) (i : Fin m) (k : Fin 3) :
    decode (block b i k) = decode (b i k) := by
  ext a c
  exact val_promote (p:=CBuildFixed.p L) (q:=precision L)
    (by unfold CBuildFixed.p precision; omega) (b i k a c)

theorem diag (z : Input m L) (i : Fin m) (q : Option Bool) :
    (CTwoBase.band (pack z)).diag i q = decode (choose z q i 1) := by
  cases q with
  | none => exact decode_block z.1 i 1
  | some b =>
    cases b
    · exact decode_block z.2.1 i 1
    · exact decode_block z.2.2 i 1

theorem lo (z : Input m L) (i : Fin m) :
    (CTwoBase.band (pack z)).lo i = decode (z.1 i 0) :=
  decode_block z.1 i 0

theorem hi (z : Input m L) (i : Fin m) :
    (CTwoBase.band (pack z)).hi i = decode (z.1 i 2) :=
  decode_block z.1 i 2

theorem card_lane (L : ℕ) : Fintype.card (Lane L) = CFour.width L := by
  simp [Lane,CFourSlots.Code,CFourCoeff.Deg,CFour.width]
  ring

def budget : Polynomial ℕ :=
  let r : Polynomial ℕ := 3 + 2*((X+1)*3+1)*(100*X+1)
  5 * (r*(r*((2*(200000*X^2)+4)*2)))

def blockCost (L : ℕ) := Fintype.card (Lane L) *
  (Fintype.card (Lane L) * ((2*precision L+4)*2))

theorem eval_budget (L : ℕ) : budget.eval L = 5 * blockCost L := by
  rw [blockCost,card_lane]
  simp [budget,CFour.width,CFourNumeric.degree,precision]

theorem block_cost {A : Type} [Encoding A] {b : A → Band m L}
    (hb : HasCost b 0) (i : Fin m) (k : Fin 3) :
    HasCost (fun x => block (b x) i k) (blockCost L) := by
  have h (a c : Lane L) := (promote_cost (CBuildFixed.p L) (precision L)).comp
    ((((hb.get i).get k).get a).get c)
  simp only [zero_add] at h
  exact HasCost.tabulate (fun a => HasCost.tabulate (h a))

theorem pack_cost (m L : ℕ) : HasCost (@pack m L) (m*budget.eval L) := by
  have h := HasCost.fst (Band m L) (Band m L × Band m L)
  have ht := HasCost.snd (Band m L) (Band m L × Band m L)
  have hf := (HasCost.fst (Band m L) (Band m L)).comp ht
  have hg := (HasCost.snd (Band m L) (Band m L)).comp ht
  have hs (i : Fin m) := (block_cost h i 1).pair ((block_cost hf i 1).pair
    ((block_cost hg i 1).pair ((block_cost h i 0).pair (block_cost h i 2))))
  exact (HasCost.tabulate hs).mono (by rw [Fintype.card_fin,eval_budget]; ring_nf; exact le_rfl)

theorem pack_from {A X : Type} [Encoding A] {a : X → A}
    {u v w : X → Band m L} {s t r : ℕ}
    (hu : From a u s) (hv : From a v t) (hw : From a w r) :
    From a (fun x => pack (u x,v x,w x)) (s+(t+r)+m*budget.eval L) :=
  (hu.pair (hv.pair hw)).map (pack_cost m L)

end FourierSchur.CTwoPack

end
end

-- C Two Size
section

/-! # C.2. The explicit C.4 lane count fits the rounded-sweep stability budget -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoSize
open CFourNumeric CBuildBase

theorem lane_count (L : ℕ) : Fintype.card (Lane L) = CFour.width L := by
  simp [Lane,CFourSlots.Code,CFourCoeff.Deg,CFour.width]
  ring

theorem size {m n L : ℕ} (hn : 0 < n) (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    CTwoStability.Size m (Lane L) L := by
  have h₁ : 32 ≤ CFourKernel.size L := by
    unfold CFourKernel.size
    exact_mod_cast (show 32 ≤ 2^L by omega)
  have h₂ : 2*(m:ℝ) ≤ CFourKernel.size L := by
    unfold CFourKernel.size
    exact_mod_cast (show 2*m ≤ 2^L by omega)
  have h := CFour.card_bound (Finset.univ : Finset (Fin m)) h₁ h₂
  rw [CFour.variable_count,Finset.card_univ,Fintype.card_fin] at h
  refine ⟨L_pos h₁,?_⟩
  rw [lane_count,CTwoSystem.scale,← budget_exp]
  exact h.trans (le_self_pow₀ (by linarith [budget_two h₁]) (by decide))

end FourierSchur.CTwoSize

end
end

-- C Build Fixed Cost
section

/-! # C.4. Polynomial Boolean cost of a grouped coefficient evaluation

A scalar charge is large enough for any one fixed-point operation.
An individual term uses a linear number of operations in the expansion
degree. A logarithmic bucket uses two finite summations of those terms. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace FourierSchur.CBuildFixedCost
open CBuildFixed ElementaryFixed BitCircuit ElementarySize
open CFourCoeff (Deg)
open CFourNumeric (degree)
open ElementaryFunctions (logNode boundedCost)
open ElementarySeries (expTerms)
open Finset hiding val

def inverse (L : ℕ) := 2 + ElementaryRatio.divCharge (w L) (p L) + w L*2
def logs (L : ℕ) := 2+w L*logNode (w L) (p L) (p L+1)
def exps (L : ℕ) := boundedCost (w L) (p L) (p L+1) (radius L)
  (expTerms (p L+1) (radius L)) (2*radius L)

def scalar (L : ℕ) := 2 + cost (p L) + IntegerGates.wordCost (w L) +
  inverse L + logs L + exps L

theorem scalar_poly : IsPolynomial scalar := by
  have hp : IsPolynomial p := (const 5000).mul (ElementarySize.index.pow 2)
  have hw : IsPolynomial w := ((const 2).mul hp).add (const 4)
  have hr : IsPolynomial radius := ((const 2).mul ElementarySize.index).add (const 4)
  have ha := (const 100000).mul ((hp.add (const 1)).pow 4)
  have hb := (const 16).mul ((hw.add (const 1)).pow 3)
  have hi := ((const 2).add (divide_size hw hp)).add (hw.mul (const 2))
  exact (((((const 2).add ha).add hb).add hi).add (log_size hw hp hp)).add
    (exp_trig_size hw hp hp hr).1

variable {L : ℕ} {α β γ : Type} [Encoding α] [Encoding β] [Encoding γ]
variable {s t : ℕ} {f : α → β} {g : α → γ}

def Charge (L : ℕ) (f : α → β) (s : ℕ) : Prop := HasCost f (s * scalar L)

theorem Charge.base (hf : HasCost f 0) : Charge L f 0 :=
  hf.mono (Nat.zero_le _)

theorem Charge.fix (x : β) : Charge L (fun _ : α => x) 1 :=
  (HasCost.const _ _).mono (by rw [one_mul]; unfold scalar; omega)

theorem Charge.raise (hf : Charge L f s) (h : s ≤ t) : Charge L f t :=
  HasCost.mono hf (Nat.mul_le_mul_right _ h)

theorem Charge.pair (hf : Charge L f s) (hg : Charge L g t) :
    Charge L (fun a => (f a,g a)) (s+t) :=
  (HasCost.pair hf hg).mono (by rw [Nat.add_mul])

theorem Charge.op {h : β → γ} (hf : Charge L f s) (hh : HasCost h (scalar L)) :
    Charge L (fun a => h (f a)) (s+1) :=
  (hh.comp hf).mono (by rw [Nat.succ_mul])

theorem Charge.mul {x y : α → Word L} (hx : Charge L x s) (hy : Charge L y t) :
    Charge L (fun a => ElementaryFixed.mul (x a) (y a)) (s+t+1) := by
  have ht := (hx.pair hy).op ((mul_cost (p L)).mono (by unfold scalar; omega))
  exact ht

theorem Charge.sub {x y : α → Word L} (hx : Charge L x s) (hy : Charge L y t) :
    Charge L (fun a => x a - y a) (s+t+1) := by
  have ht := (hx.pair hy).op ((sub_cost (p L)).mono (by unfold scalar; omega))
  exact ht

theorem Charge.sum {ι : Type} (S : Finset ι) (d : ℕ) (x : ι → α → Word L)
    (hd : S.card ≤ d) (hx : ∀ i ∈ S, Charge L (x i) s) :
    Charge L (fun a => ∑ i ∈ S, x i a) (1 + d*(s+1)) := by
  classical
  have h₂ : HasCost (fun a => ∑ i ∈ S, x i a)
      (2 + S.card*(s*scalar L+IntegerGates.wordCost (w L))) := by
    have hsum (T : Finset ι) (ht : T ⊆ S) :
        HasCost (fun a => ∑ i ∈ T, x i a)
          (2 + T.card*(s*scalar L+IntegerGates.wordCost (w L))) := by
      induction T using Finset.induction_on with
      | empty => simpa using HasCost.const α (0:Word L)
      | @insert i T hi ih =>
        simp only [sum_insert hi,card_insert_of_notMem hi]
        have h₃ : HasCost (x i) (s * scalar L) := hx i (ht (mem_insert_self _ _))
        have h₄ := ih (fun _ h => ht (mem_insert_of_mem h))
        have hh := (IntegerGates.arithmetic_gates (w L)).add.comp (h₃.pair h₄)
        exact hh.mono (by apply le_of_eq; ring)
    exact hsum S (Subset.refl _)
  apply h₂.mono
  rw [Nat.add_mul 1 (d*(s+1)),one_mul,Nat.mul_assoc d,Nat.succ_mul]
  exact Nat.add_le_add (by unfold scalar; omega)
    (Nat.mul_le_mul hd (Nat.add_le_add_left (by unfold scalar; omega) _))

theorem inv_cost (L : ℕ) : HasCost (invWord L) (scalar L) := by
  have hq := (ElementaryRatio.div_cost (w L) (p L) (by unfold w; omega)).comp
    ((HasCost.const (Word L) (quant (p L) 1)).pair (HasCost.id _))
  have hv := (HasCost.snd Bool (BitVec (w L+p L+1))).comp hq
  exact ((ElementaryBits.zero_extend _ (w L)).comp hv).mono (by unfold scalar inverse; omega)

theorem log_cost (L : ℕ) : HasCost (logWord L) (scalar L) := by
  have h := (Elementary.logarithm (w L) (p L) (p L) (by unfold w; omega)).choose_spec.1.1
  exact ((ElementaryArithmetic.shorten_cost _ (p L)).comp h).mono (by unfold scalar logs; omega)

theorem exp_cost (L : ℕ) : HasCost (diagonal L) (scalar L) := by
  have h := (Elementary.exponential (w L) (p L) (p L) (radius L)
    (by unfold w; omega)).choose_spec.1.1
  exact ((ElementaryArithmetic.shorten_cost _ (p L)).comp h).mono (by unfold scalar exps; omega)

theorem power_cost (L k : ℕ) :
    Charge L (fun x : Word L => powerWord L x k) (1+k) := by
  induction k with
  | zero => exact Charge.fix (L:=L) (quant (p L) 1)
  | succ k ih =>
    have hv := ih.mul (Charge.base (L:=L) (HasCost.id (Word L)))
    exact hv

theorem powered {x : α → Word L} (hx : Charge L x s) {k : ℕ} (hk : k ≤ degree L) :
    Charge L (fun a => powerWord L (x a) k) (s+(1+degree L)) := by
  have ht := (power_cost L k).raise (Nat.add_le_add_left hk 1)
  exact (HasCost.comp ht hx).mono (by rw [Nat.add_mul s])

def monoWeight (L : ℕ) := 2*degree L+8
def seriesWeight (L : ℕ) := 1+(degree L+1)*(monoWeight L+1)
def rowWeight (L : ℕ) := 1+(degree L+1)*(monoWeight L+4)
def evalWeight (L : ℕ) := 2+(1+degree L*(rowWeight L+1))+1
def rawWeight (L : ℕ) := 0+(2+seriesWeight L+1)+1

theorem mono_cost {x d : α → Word L} (hx : HasCost x 0) (hd : HasCost d 0)
    (k a : ℕ) (hk : k ≤ degree L) :
    Charge L (fun z => monomial L (x z) (d z) k a) (monoWeight L) := by
  have hl := (Charge.fix (α:=α) (L:=L) (0:Word L)).sub (Charge.base (L:=L) hx)
  have hr := (Charge.base (L:=L) hd).op (inv_cost L)
  have hv := powered hl (show k-a ≤ degree L by omega)
  have hq := hv.mul (Charge.fix (L:=L) (α:=α) (quant (p L) (k.choose a)))
  have hu := hq.mul (powered hr hk)
  exact hu.raise (by unfold monoWeight; omega)

theorem raw_cost (L : ℕ) (a : Deg L) : Charge L (raw L a) (rawWeight L) := by
  have he := HasCost.fst (Word L) (Word L × Word L × Word L)
  have hr := HasCost.snd (Word L) (Word L × Word L × Word L)
  have hs := (HasCost.fst (Word L) (Word L × Word L)).comp hr
  have hv := (HasCost.snd (Word L) (Word L × Word L)).comp hr
  have hx := (HasCost.fst (Word L) (Word L)).comp hv
  have hd := (HasCost.snd (Word L) (Word L)).comp hv
  have h := Charge.sum (s:=monoWeight L) (range (degree L+1)) (degree L+1)
    (fun k (z : rawInput L) => monomial L z.2.2.1 z.2.2.2 k a.val)
    (by rw [card_range]) (fun k hk => mono_cost hx hd k _ (Nat.le_of_lt_succ (mem_range.mp hk)))
  have ht := (Charge.base (L:=L) hs).mul ((Charge.base (L:=L) hd).op (inv_cost L))
  have hg := (Charge.base (L:=L) he).mul (ht.mul h)
  exact hg

theorem evaluate_cost (L : ℕ) : Charge L (evaluate L) (evalWeight L) := by
  have hx := HasCost.fst (Word L) (Word L × (Deg L → Word L))
  have hr := HasCost.snd (Word L) (Word L × (Deg L → Word L))
  have hd := (HasCost.fst (Word L) (Deg L → Word L)).comp hr
  have hu := (HasCost.snd (Word L) (Deg L → Word L)).comp hr
  have h₁ := ((Charge.base (L:=L) hd).op (log_cost L)).mul (Charge.base (hu.get (CBuildFixed.index L 0)))
  have h₂ : Charge L (fun z : evalInput L =>
      ∑ k ∈ range (degree L), ∑ a ∈ range (k+2), summand L z k a)
      (1+degree L*(rowWeight L+1)) := by
    refine Charge.sum (s:=rowWeight L) (range (degree L)) (degree L) (fun k z => ∑ a ∈ range (k+2), summand L z k a) (by rw [card_range]) ?_
    intro k hk
    have hk' := mem_range.mp hk
    refine Charge.sum (s:=monoWeight L+3) (range (k+2)) (degree L+1) (fun a z => summand L z k a)
      (by rw [card_range]; omega) ?_
    intro a _
    have hw := (Charge.base (L:=L) (hu.get (CBuildFixed.index L a))).mul
      (Charge.fix (quant (p L) (1/((k:ℝ)+1))))
    have hg := (mono_cost (L:=L) hx hd (k+1) a hk').mul hw
    exact hg
  have hg := h₁.sub h₂
  exact hg

def total (L : ℕ) := (evalWeight L+rawWeight L+1)*scalar L

theorem total_poly : IsPolynomial total := by
  have hD : IsPolynomial degree := (const 100).mul ElementarySize.index
  have hm : IsPolynomial monoWeight := ((const 2).mul hD).add (const 8)
  have hs : IsPolynomial seriesWeight :=
    (const 1).add ((hD.add (const 1)).mul (hm.add (const 1)))
  have hr : IsPolynomial rowWeight :=
    (const 1).add ((hD.add (const 1)).mul (hm.add (const 4)))
  have hev : IsPolynomial evalWeight :=
    ((const 2).add ((const 1).add (hD.mul (hr.add (const 1))))).add (const 1)
  have hra : IsPolynomial rawWeight :=
    ((const 0).add (((const 2).add hs).add (const 1))).add (const 1)
  exact ((hev.add hra).add (const 1)).mul scalar_poly

end FourierSchur.CBuildFixedCost

namespace FourierSchur.CBuildFixed
open CFourCoeff (Deg)
open BitCircuit

def budget : Polynomial ℕ := CBuildFixedCost.total_poly.choose

theorem budget_eval (L : ℕ) : budget.eval L = CBuildFixedCost.total L :=
  CBuildFixedCost.total_poly.choose_spec L

theorem evaluate_cost (L : ℕ) : HasCost (evaluate L) (budget.eval L) := by
  rw [budget_eval,CBuildFixedCost.total]
  exact (CBuildFixedCost.evaluate_cost L).raise (by omega)

theorem raw_cost (L : ℕ) (a : Deg L) : HasCost (raw L a) (budget.eval L) := by
  rw [budget_eval,CBuildFixedCost.total]
  exact (CBuildFixedCost.raw_cost L a).raise (by omega)

theorem diagonal_cost (L : ℕ) : HasCost (diagonal L) (budget.eval L) := by
  rw [budget_eval,CBuildFixedCost.total]
  exact (CBuildFixedCost.exp_cost L).mono (Nat.le_mul_of_pos_left _ (by omega))

end FourierSchur.CBuildFixed

end
end

-- C Build Fixed Power
section

/-! # C.4. Repeated products of the cell endpoints and inverse gaps -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildFixedPower
open CBuildFixed CBuildFixedBound ElementaryFixed CFourNumeric CFourKernel CFourPolynomial

variable {L k : ℕ} {x y : Word L} {a b : ℝ}

theorem degree_scale (L : ℕ) : size L ^ degree L = B L ^ 2 := by
  rw [B_eq,← pow_mul,show 50*L*2 = degree L by unfold degree; ring]

theorem degree_budget (L : ℕ) (hk : k ≤ degree L) : size L ^ k ≤ B L ^ 2 :=
  (pow_le_pow_right₀ (one_size L) hk).trans_eq (degree_scale L)

theorem product_step (h : 32 ≤ size L) {Z : ℝ} (hz : 1 ≤ Z) (ha : |a| ≤ Z)
    (hb : |b| ≤ size L) (hx : |val x-a| ≤ Z*ulp L) (hy : |val y-b| ≤ ulp L)
    (hu : Z*size L^2 ≤ 2^(p L)) :
    |val (mul x y)-a*b| ≤ (Z*size L^2)*ulp L := by
  have hp := ulp_pos L
  have h₀ : |val x| ≤ 2*Z := by
    have ht := mul_le_of_le_one_right (show 0 ≤ Z by linarith) (ulp_le L)
    linarith [abs_sub_abs_le_abs_sub (val x) a]
  have h₁ : |val y| ≤ size L + 1 := by
    linarith [abs_sub_abs_le_abs_sub (val y) b,ulp_le L]
  have h₂ : |val x*val y| ≤ 2^(p L) := by
    rw [abs_mul]
    refine (mul_le_mul h₀ h₁ (abs_nonneg _) (by positivity)).trans (le_trans ?_ hu)
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h₃ : |val x*val y-a*b| ≤ 2*Z*ulp L + Z*ulp L*size L := by
    rw [show val x*val y-a*b = val x*(val y-b)+(val x-a)*b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul h₀ hy (abs_nonneg _) (by positivity))
      (mul_le_mul hx hb (abs_nonneg _) (by positivity))
  refine (abs_sub_le _ (val x*val y) _).trans ((add_le_add (val_mul h₂) h₃).trans ?_)
  change ulp L + _ ≤ _
  linarith only [le_mul_of_one_le_left hp.le hz,
    mul_le_mul_of_nonneg_right (show size L+3 ≤ size L^2 by nlinarith)
      (show 0 ≤ Z*ulp L by positivity)]

theorem power_error (h : 32 ≤ size L) (ha : |a| ≤ size L) (hx : |val x-a| ≤ ulp L)
    (hk : k ≤ degree L) :
    |val (powerWord L x k) - a^k| ≤ size L^(2*k)*ulp L := by
  induction k with
  | zero =>
    simp only [powerWord, Nat.mul_zero,pow_zero,one_mul]
    exact val_quant _ (by rw [abs_one]; exact one_le_pow₀ (by norm_num))
  | succ k ih =>
    have hz := one_le_pow₀ (one_size L) (n:=2*k)
    have hm : |a^k| ≤ size L ^ (2*k) := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) ha k).trans
        (pow_le_pow_right₀ (one_size L) (by omega))
    rw [powerWord,pow_succ a,show 2*(k+1) = 2*k+2 by omega,pow_add]
    apply product_step h hz hm ha (ih (by omega)) hx
    rw [← pow_add,show 2*k+2 = (k+1)*2 by omega,pow_mul]
    exact (pow_le_pow_left₀ (by have := one_size L; positivity) (degree_budget L hk) 2).trans
      (by rw [← pow_mul]; exact range_bound _ (by decide))

theorem power_good (h : 32 ≤ size L) (ha : |a| ≤ size L) (hx : |val x-a| ≤ ulp L)
    (hk : k ≤ degree L) : Good L 4 (powerWord L x k) (a^k) := by
  constructor
  · rw [abs_pow]
    exact ((pow_le_pow_left₀ (abs_nonneg _) ha k).trans (degree_budget L hk)).trans
      (up _ (by decide))
  refine (power_error h ha hx hk).trans (mul_le_mul_of_nonneg_right ?_ (ulp_pos L).le)
  rw [Nat.mul_comm,pow_mul]
  exact (pow_le_pow_left₀ (by have := one_size L; positivity) (degree_budget L hk) 2).trans_eq
    (by rw [← pow_mul])

theorem inv_error (_h : 32 ≤ size L) (hx : 1/2 ≤ val x) :
    |val (invWord L x) - (val x)⁻¹| ≤ ulp L := by
  have h₀ : 0 < val x := by linarith
  have hq : val (quant (p L) 1) = 1 := by
    have he : ⌊(2:ℝ)^(p L)⌋ = (2:ℤ)^(p L) := by
      exact_mod_cast Int.floor_intCast ((2:ℤ)^(p L)) (R:=ℝ)
    rw [quant,one_mul,he,val_int] <;> push_cast <;> field_simp <;> norm_num
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=p L)]
  have hn : x.toInt ≠ 0 := by
    intro hh
    simp [val,hh] at h₀
  let z := (quant (p L) 1,x)
  let v := (ElementaryRatio.division (p L) z).2
  have hd := ElementaryRatio.quotient_magnitude (p L) z hn
  have hh : (z.1.toInt:ℝ)/z.2.toInt = (val x)⁻¹ := by
    change ((quant (p L) 1).toInt:ℝ)/x.toInt = _
    rw [← div_div_div_cancel_right₀ (by positivity : (2:ℝ)^(p L) ≠ 0)]
    change val (quant (p L) 1) / val x = _
    rw [hq,one_div]
  rw [hh,abs_of_pos (inv_pos.mpr h₀)] at hd
  have h₁ : (val x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h₀]; linarith
  have hv : |(v.toNat:ℝ)/2^(p L)| ≤ 4*2^(p L) := by
    rw [abs_of_nonneg (by positivity)]
    have hup := (abs_le.mp hd).2
    change (v.toNat:ℝ)/2^(p L) - (val x)⁻¹ ≤ ulp L at hup
    linarith [ulp_le L,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=p L)]
  have he : invWord L x = BitVec.ofInt _ v.toNat := by
    change v.setWidth (2*p L+4) = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.ofInt_natCast,BitVec.toNat_ofNat]
  have hv' : |((v.toNat:ℤ):ℝ)/2^(p L)| ≤ 4*2^(p L) := by simpa using hv
  rw [he,val_int hv',Int.cast_natCast]
  exact hd

end FourierSchur.CBuildFixedPower

end
end

-- C One Rotation Eval
section

/-! # A bounded-size Boolean computation of the clipped angle -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.COneRotation
open BitCircuit ElementaryFixed ElementarySize Real
open ElementaryFunctions (input boundedCost)
open ElementarySeries (arcLength)
variable {L : ℕ}

abbrev frac (L : ℕ) := 12*L+1
abbrev Word (L : ℕ) := BitVec (12*L+2)
abbrev digits (L : ℕ) := prec L+1+1
abbrev bitsOut (L : ℕ) := 2*digits L+4

def clip (x : Word L) := min 1 ((x.toNat:ℝ)/2^(12*L+1))

def ideal (x : Word L) (b : Bool) : ℂ := (√(if b then 1-clip x else clip x):ℂ)

def target (x : Word L) : ℝ := arctan (slope (clip x))

def angleFee (L : ℕ) :=
  let d := frac L
  let p := prec L
  ratioFee d p + boundedCost (ratioWidth d p) p (p+1) 4 (arcLength (p+1) 4*2+2) 1 +
    2 + bitsOut L*3

theorem prec_poly : IsPolynomial prec := ((const 6).mul index).add (const 4)
theorem frac_poly : IsPolynomial frac := ((const 12).mul index).add (const 1)
theorem bitsOut_poly : IsPolynomial bitsOut :=
  ((const 2).mul ((prec_poly.add (const 1)).add (const 1))).add (const 4)

theorem angleFee_poly : IsPolynomial angleFee := by
  have hr := ((((((frac_poly.add (const 2)).add (const 3)).add prec_poly).add
    (const 1)).add (const 1)).add (const 3))
  have hx := ((hr.add prec_poly).add (const 1)).add (const 1)
  exact (((ratio_fee_poly frac_poly prec_poly).add (arctan_size hx prec_poly prec_poly
    (const 4))).add (const 2)).add (bitsOut_poly.mul (const 3))

theorem clip_range (x : Word L) : clip x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (mag_nonneg (frac L) x),min_le_left _ _⟩

theorem clip_high (x : Word L) (h : 2^frac L ≤ x.toNat) : clip x = 1 := by
  apply min_eq_left
  rw [le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem upper (x : Word L) : x.msb = true ↔ 2^frac L ≤ x.toNat := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge]
  change 2*x.toNat ≥ 2^(frac L+1) ↔ _
  rw [pow_succ]
  omega

theorem half_angle (L : ℕ) :
    ∃ f : Word L → W (digits L), HasCost f (angleFee L) ∧
      ∀ x, |val (f x) - target x| ≤ 4*((2:ℝ)^prec L)⁻¹ ∧
        (2^frac L ≤ x.toNat → val (f x) = 0) := by
  let p := prec L
  let d := frac L
  obtain ⟨g,hg,he,_⟩ := Elementary.arctangent (ratioWidth d p) p p 4
    (by unfold ratioWidth; omega)
  let f (x : Word L) : W (digits L) := if x.msb then 0 else g (ratio p x)
  have hf := hg.1.comp (ratio_cost d p)
  have hm : HasCost (fun x : Word L => x.msb) 0 := by
    simp only [BitVec.msb_eq_getLsbD_last]
    exact (HasCost.id (Word L)).bit ⟨_,by omega⟩
  refine ⟨f,?_,fun x => ?_⟩
  · exact ((RoutingCircuit.select (W (digits L))).comp
      (hm.pair ((HasCost.const _ 0).pair hf))).mono (by
        change 0+(2+_)+bitsOut L*3 ≤ _
        unfold angleFee
        dsimp only [d,p]
        omega)
  · by_cases hx : 2^frac L ≤ x.toNat
    · have ht : target x = 0 := by simp [target,clip_high x hx,slope]
      have hz : val (f x) = 0 := by simp [f,(upper x).mpr hx,val]
      exact ⟨by rw [ht,hz,sub_self,abs_zero]; positivity,fun _ => hz⟩
    have hm' : x.msb ≠ true := fun h => hx ((upper x).mp h)
    have hc : clip x = mag d x := min_eq_right (mag_le (lt_of_not_ge hx))
    have hr := ratio_accuracy p (d:=d) x (lt_of_not_ge hx)
    rw [← hc] at hr
    have he₀ : ((2:ℝ)^p)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr
      (one_le_pow₀ (by norm_num))
    have hd : |input p (ratio p x)| ≤ (↑(4:ℕ):ℝ) := by
      obtain ⟨hl,hu⟩ := slope_range (clip_range x).1
      rw [abs_le] at hr ⊢
      push_cast
      constructor <;> linarith
    refine ⟨?_,fun h => (hx h).elim⟩
    rw [show f x = g (ratio p x) from if_neg hm']
    exact (abs_sub_le _ (arctan (input p (ratio p x))) _).trans
      ((add_le_add (he _ hd) ((arc_lip _ _).trans hr)).trans_eq (by unfold p; ring))

end FourierSchur.COneRotation

end
end

-- Capacity Payload
section

/-! A.5. Payloads may change between routing and its inverse. A strictly
increasing expansion of a payload-independent skeleton proves that the
stored comparison bits and keys are unaffected. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.CapacityOrder FourierSchur.CapacityCircuit
open FourierSchur.CapacityInput FourierSchur.RoutingRecord FourierSchur.StableRouting
open FourierSchur.Primitives
namespace FourierSchur.CapacityPayload

variable {A B : Type} [LinearOrder A] [LinearOrder B] {m b n : ℕ}

theorem map_run (t : Net n) (f : A → B) (hf : StrictMono f) (x : ℕ → A) :
    t.run (fun i => f (x i)) = fun i => f (t.run x i) := by
  induction t generalizing x with
  | one => rfl
  | cmp =>
    funext i
    simp only [Net.run]
    split
    · exact hf.monotone.map_min.symm
    · exact hf.monotone.map_max.symm
  | @halves n u v iu iv =>
    funext i
    simp only [Net.run,iu x,iv (fun j => x (n+j))]
    split <;> rfl
  | lanes u v iu iv =>
    funext i
    simp only [Net.run,iu (fun j => x (2*j)),iv (fun j => x (2*j+1))]
    split <;> rfl
  | last =>
    funext i
    simp only [Net.run,lastLayer]
    split
    · rfl
    · split
      · exact hf.monotone.map_min.symm
      · exact hf.monotone.map_max.symm
  | seq u v iu iv =>
    simp only [Net.run,iu x,iv (u.run x)]

theorem map_trace (t : Net n) (f : A → B) (hf : StrictMono f) (x : ℕ → A) :
    t.trace (fun i => f (x i)) = t.trace x := by
  induction t generalizing x with
  | one => rfl
  | cmp => simp only [Net.trace,hf.lt_iff_lt]
  | @halves n u v iu iv => simp only [Net.trace,iu x,iv (fun j => x (n+j))]; rfl
  | lanes u v iu iv => simp only [Net.trace,iu (fun j => x (2*j)),iv (fun j => x (2*j+1))]; rfl
  | last => simp only [Net.trace,hf.lt_iff_lt]
  | seq u v iu iv => simp only [Net.trace,iu x,map_run _ f hf,iv (u.run x)]; rfl

abbrev Shape (m : ℕ) := Bool ×ₗ (Index m ×ₗ Index m)

def key (z : Token m b) : Shape m :=
  toLex ((ofLex z).1,toLex ((ofLex (ofLex z).2).1,(ofLex (ofLex (ofLex z).2).2).1))

def payload (x : Layout m b) (dead : Bool) (i p : Index m) : Word b :=
  if hi : i.val < m then
    if dead = false ∧ p.val < x.len ⟨i.val,hi⟩ then x.value ⟨i.val,hi⟩ p.val else 0
  else 0

def inflate (x : Layout m b) (z : Shape m) : Token m b :=
  let d := (ofLex z).1
  let i := (ofLex (ofLex z).2).1
  let p := (ofLex (ofLex z).2).2
  toLex (d,toLex (i,toLex (p,payload x d i p)))

theorem inflate_strict (x : Layout m b) : StrictMono (inflate x) := by
  intro a c h
  simp only [inflate,Prod.Lex.toLex_lt_toLex]
  rcases Prod.Lex.lt_iff.mp h with h|⟨e,h⟩
  · exact Or.inl h
  rcases Prod.Lex.lt_iff.mp h with h|⟨e',h⟩
  · exact Or.inr ⟨e,Or.inl h⟩
  exact Or.inr ⟨e,Or.inr ⟨e',Or.inl h⟩⟩

theorem dead_zero (x : Layout m b) (i p : Index m) : payload x true i p = 0 := by
  simp [payload]

theorem value_at (x : Layout m b) (d : Bool) (i : Fin m) (p : ℕ) (hp : p ≤ 2*m) :
    payload x d (idx m i.val) (idx m p) =
      if d = false ∧ p < x.len i then x.value i p else 0 := by
  have hi : (idx m i.val).val = i.val := idx_val _ (by omega)
  have e : (idx m i.val).val < m := hi.trans_lt i.isLt
  unfold payload
  rw [dif_pos e,idx_val _ hp,show (⟨(idx m i.val).val,e⟩ : Fin m) = i from Fin.ext hi]

theorem reentry (x : Layout m b) (u : ℕ) (d : Bool) (i : Fin m) (p : Fin (x.len i)) :
    inflate x (key (token u d (entry x i p.val))) = token u d (entry x i p.val) := by
  have hn := length_le x i
  have hp := p.isLt
  cases d
  · simp only [inflate,key,token,entry,ofLex_toLex,Bool.false_eq_true,if_false]
    rw [value_at x _ i p.val (by omega)]
    simp [hp]
  · simp only [inflate,key,token,entry,ofLex_toLex,if_true]
    rw [value_at x _ i (x.len i+p.val) (by omega)]
    simp

theorem reblank (x : Layout m b) (u : ℕ) (d : Bool) :
    inflate x (key (token u d (blank m b))) = token u d (blank m b) := by
  simp [inflate,key,token,active_blank,dead_zero]

theorem unkey (x : Layout m b) (u : ℕ) (d : Bool) (i : Fin m) :
    inflate x (key (token u d (packed x i))) = token u d (packed x i) := by
  by_cases h : i ∈ Set.range x.addr
  · obtain ⟨⟨j,p⟩,he⟩ := h
    subst i
    rw [packed_entry,reentry]
  · rw [packed_blank _ _ h,reblank]

def skeleton (u : ℕ) (x : Layout m b) (r : ℕ) := key (stream u x r)

theorem as_expansion (x : Layout m b) (u : ℕ) :
    stream u x = (fun i => inflate x (skeleton u x i)) := by
  funext i
  simp only [skeleton,stream]
  split
  · exact (unkey ..).symm
  · split
    · exact (unkey ..).symm
    · exact (reblank ..).symm

def write (x : Layout m b) (v : Fin m → ℕ → Word b) : Layout m b :=
  { x with value := v }

theorem header_same (x : Layout m b) (v : Fin m → ℕ → Word b) (i : Fin m) :
    (packed (write x v) i).1 = (packed x i).1 := by
  by_cases h : i ∈ Set.range x.addr
  · obtain ⟨⟨j,p⟩,he⟩ := h
    subst i
    rw [packed_entry x]
    change (packed (write x v) ((write x v).addr ⟨j,p⟩)).1 = _
    have he := congrArg (fun y : Carrier m b => y.1) (packed_entry (write x v) j p)
    exact he
  · rw [packed_blank x i h,packed_blank (write x v) i h]

theorem skeleton_same (x : Layout m b) (v : Fin m → ℕ → Word b) (u : ℕ) :
    skeleton u (write x v) = skeleton u x := by
  funext i
  simp only [skeleton,stream]
  split
  · simp only [key,token,active,ofLex_toLex,header_same]
  · split
    · simp only [key,token,active,ofLex_toLex,header_same]
    · rfl

theorem unchanged_trace (x : Layout m b) (v : Fin m → ℕ → Word b) (u : ℕ) :
    (sorted u (write x v)).2 = (sorted u x).2 := by
  change (network (2*m)).trace (stream u (write x v)) =
    (network (2*m)).trace (stream u x)
  rw [as_expansion (write x v),as_expansion x,map_trace _ _ (inflate_strict _),
    map_trace _ _ (inflate_strict _),skeleton_same]

theorem rewritten (x : Layout m b) (v : Fin m → ℕ → Word b) (u r : ℕ) :
    output u (write x v) r = inflate (write x v) (key (output u x r)) := by
  unfold output
  rw [as_expansion (write x v),as_expansion x,map_run _ _ (inflate_strict _),
    map_run _ _ (inflate_strict _),skeleton_same]
  rfl

def replace (x : Layout m b) (v : Fin m → ℕ → Word b) :=
  ((routing x).1,fun k : Fin (scales m) =>
    ((fun i : Fin (N m) => inflate (write x v) (key (((routing x).2 k).1 i))),
      ((routing x).2 k).2))

/-- Replacing only the active payloads produces a valid output of the
same physical circuit. The adjoint can now return the modified values. -/
theorem routed_write (x : Layout m b) (v : Fin m → ℕ → Word b) :
    routing (write x v) = replace x v := by
  refine Prod.ext (funext (header_same x v)) ?_
  funext k
  exact Prod.ext (funext (fun i => rewritten x v (2^k.val) i.val)) (unchanged_trace x v _)

/-- The adjoint routes all modified words back, for arbitrary coherent
superpositions of layouts and replacement data at once. -/
theorem physical (m b : ℕ) (hm : 0 < m) :
    PhysicalRouting.Reversible
      (fun z : Layout m b × (Fin m → ℕ → Word b) => input (write z.1 z.2))
      (fun z => replace z.1 z.2)
      (1010000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3) := by
  obtain ⟨u,hu,c,hc,hd,e⟩ := CapacityInput.physical m b hm
  refine ⟨u,hu,c,hc,hd,?_⟩
  intro ι _ z a
  simpa only [routed_write] using e ι (fun i => write (z i).1 (z i).2) a

end FourierSchur.CapacityPayload

end
end
