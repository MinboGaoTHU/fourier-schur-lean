import FourierSchur.Hecke.Prefix
import FourierSchur.HarmonicAnalysis.HaarDesign
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.Spectrum
import FourierSchur.RepresentationTheory.PieriRule
import FourierSchur.HarmonicAnalysis.Oscillator
import Mathlib.Analysis.InnerProductSpace.PiL2
import FourierSchur.HarmonicAnalysis.FockUnitaryFlow

-- Pieri Spectrum
section

/-!
The two possible cross terms in the one-letter Pieri rule. The maps
diagonalizing the joint Casimir need only be injective intertwiners.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open Finset
namespace FourierSchur.PieriSpectrum
open Tableaux HighestWeight Casimir PieriJoint

variable {k d : ℕ} {s : Shape k}

abbrev W (s : Shape k) (d : ℕ) := Fin d → Space s d

def block (z : ℤ) (v : W s d) (u : Fin d) :=
  if z = 1 then ∑ j, Casimir.unit s j u (v j) else ∑ j, Casimir.unit s u j (v j)

def total (z : ℤ) (v : W s d) := ∑ i : Fin d, ∑ j : Fin d, joint z i j (joint z j i v)

theorem first_entry (v : W s d) (i j u : Fin d) :
    joint 1 i j (joint 1 j i v) u =
      Casimir.unit s i j (Casimir.unit s j i (v u)) +
        (if u = j then Casimir.unit s i j (v i) else 0) +
        (if u = i then Casimir.unit s j i (v j) else 0) +
        (if u = i then v u else 0) := by
  by_cases h : u = i
  · subst i
    by_cases hj : u = j <;> simp [joint,hj,add_assoc]
  · by_cases hj : u = j
    · subst j
      simp [joint,h,add_assoc]
    · simp [joint,hj,h,add_assoc]

theorem dual_entry (v : W s d) (i j u : Fin d) :
    joint (-1) i j (joint (-1) j i v) u =
      Casimir.unit s i j (Casimir.unit s j i (v u)) -
        (if u = i then Casimir.unit s i j (v j) else 0) -
        (if u = j then Casimir.unit s j i (v i) else 0) +
        (if u = j then v u else 0) := by
  have hn : (-1 : ℤ) ≠ 1 := by decide
  by_cases h : u = j
  · subst j
    by_cases hi : u = i <;> simp [joint,hn,hi] <;> abel
  · by_cases hi : u = i
    · subst i
      simp [joint,hn,h,sub_eq_add_neg]
    · simp [joint,hn,h,hi]

theorem total_eq (hd : height s ≤ d) (z : ℤ) (hz : z = 1 ∨ z = -1) (v : W s d) :
    total z v = (Branching.casimirScalar (shapeIntegral s d) + d) • v +
      (2 * (z : ℂ)) • block z v := by
  funext u
  have he := DFunLike.congr_fun (Casimir.quadratic s hd) (v u)
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply] at he
  simp only [total, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, add_smul]
  rcases hz with rfl | rfl
  · simp only [first_entry, sum_add_distrib, he]
    rw [sum_comm (f := fun i j => if u = i then Casimir.unit s j i (v j) else 0),
      sum_comm (f := fun i (_ : Fin d) => if u = i then v u else 0)]
    simp [block, two_smul]
    abel
  · simp only [dual_entry, sum_sub_distrib, sum_add_distrib, he]
    rw [sum_comm (f := fun i j => if u = i then Casimir.unit s i j (v j) else 0)]
    simp [block, two_smul]
    abel

abbrev Target (l : Fin d → ℤ) (z : ℤ) :=
  (a : Pieri.Move l z 1) → IntegralWeight.Label (Pieri.moved a) (Pieri.admissible a) → ℂ

def Coupling (s : Shape k) (d : ℕ) (z : ℤ) : Prop :=
  ∃ f : W s d ≃ₗ[ℂ] Target (shapeIntegral s d) z,
    ∀ i j v a, f (joint z i j v) a =
      CasimirTwist.unit (IntegralWeight.shape (Pieri.moved a) (Pieri.admissible a))
        (-LaurentCharacter.shift (Pieri.moved a)) i j (f v a)

theorem spectrum (hd : height s ≤ d) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (hc : Coupling s d z) (v : W s d) (hv : v ≠ 0) (x : ℂ) (hx : block z v = x • v) :
    ∃ i : Fin d, x = if z = 1 then (shapeWeight s d i : ℂ) - i.val else
      (shapeWeight s d i : ℂ) + d - (i.val + 1 : ℂ) := by
  obtain ⟨f,hf⟩ := hc
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (show f v ≠ 0 from (map_ne_zero_iff f f.injective).mpr hv)
  change f v a ≠ 0 at ha
  have he : f (total z v) a = Branching.casimirScalar (Pieri.moved a) • f v a := by
    have h := DFunLike.congr_fun (CasimirTwist.lemma_B_8 (Pieri.moved a) (Pieri.admissible a)) (f v a)
    simp only [total, map_sum, Finset.sum_apply, hf, LinearMap.sum_apply, Module.End.mul_apply] at h ⊢
    exact h
  rw [total_eq hd z hz v, hx, smul_smul, ← add_smul, map_smul, Pi.smul_apply] at he
  have hh := (smul_left_injective ℂ ha) he
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp
    ((mem_filter.mp (mem_filter.mp a.property).1).2 : a.val.card = 1)
  refine ⟨i,?_⟩
  rw [Pieri.moved, hi] at hh
  have hq := CasimirTwist.cross_eigenvalues (shapeIntegral s d) i
  rcases hz with rfl | rfl
  · have ht := hq.1
    rw [← hh] at ht
    simp only [shapeIntegral, Int.cast_one, Int.cast_natCast, if_true] at ht ⊢
    linear_combination ht / 2
  · have ht := hq.2
    rw [← hh] at ht
    simp only [shapeIntegral, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      if_neg (by decide : (-1 : ℤ) ≠ 1)] at ht ⊢
    linear_combination -ht / 2

end FourierSchur.PieriSpectrum

end
end

-- Site Restriction
section

/-! Compatibility of the word width cut with local and collective actions. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SiteRestriction
open Tableaux SlotBlocks HighestWeight Collective WordCasimir SiteWidth
open scoped Classical Matrix

variable {k d w : ℕ}

def point (y : Word k d) (a : Fin k) : Fin d → ℂ := Pi.single (y a) 1

theorem probe_point (v : V k d) (y : Word k d) : probe (point y) v = vec k d v y := by
  have he : point y = fun a => (1 : Mat d) (y a) := by
    funext a j
    simp [point,Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [he]
  exact congrFun (tensor_one k d (vec k d v)) y

theorem site_coeff (v : V k d) (a : Fin k) (i j : Fin d) (y : Word k d) :
    vec k d (site a i j v) y =
      if y a = i then vec k d v (Function.update y a j) else 0 := by
  have h : Function.update (point y) a (Pi.single j 1) = point (Function.update y a j) := by
    funext b
    by_cases he : b = a
    · simp [he,point]
    · simp [point,Function.update_of_ne he]
  rw [← probe_point,probe_site,h,probe_point]
  simp [point,Pi.single_apply,eq_comm]

variable (s : Finset (Fin k)) (v : V k d) (x : Outside s d)

theorem selected (z : Word s.card d) (a : Fin s.card) :
    (wordEquiv s).symm (x,z) (s.orderIsoOfFin rfl a).val = z a :=
  congrFun (congrArg Prod.snd ((wordEquiv s).apply_symm_apply (x,z))) a

theorem selected_update (z : Word s.card d) (a : Fin s.card) (i : Fin d) :
    Function.update ((wordEquiv s).symm (x,z)) (s.orderIsoOfFin rfl a).val i =
      (wordEquiv s).symm (x,Function.update z a i) := by
  apply (wordEquiv s).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext b
    have h : b.val ≠ (s.orderIsoOfFin rfl a).val := fun h =>
      Finset.mem_compl.mp b.property (h.symm ▸ (s.orderIsoOfFin rfl a).property)
    change Function.update ((wordEquiv s).symm (x,z)) (s.orderIsoOfFin rfl a).val i b.val = x b
    rw [Function.update_of_ne h]
    exact congrFun (congrArg Prod.fst ((wordEquiv s).apply_symm_apply (x,z))) b
  · funext b
    change Function.update ((wordEquiv s).symm (x,z)) (s.orderIsoOfFin rfl a).val i (s.orderIsoOfFin rfl b).val = Function.update z a i b
    by_cases h : b = a
    · simp [h]
    · have he : (s.orderIsoOfFin rfl b).val ≠ (s.orderIsoOfFin rfl a).val :=
        fun h' => h ((s.orderIsoOfFin rfl).injective (Subtype.ext h'))
      rw [Function.update_of_ne he,Function.update_of_ne h,selected]

theorem site_subword (a : Fin s.card) (i j : Fin d) :
    subword s (site (s.orderIsoOfFin rfl a).val i j v) x = site a i j (subword s v x) := by
  apply (vec _ _).injective
  funext z
  rw [subword_apply,site_coeff,selected,selected_update,site_coeff,subword_apply]

theorem units_subword (i j : Fin d) :
    subword s (units s i j v) x = E s.card i j (subword s v x) := by
  apply (vec _ _).injective
  funext z
  rw [subword_apply,units,LinearMap.sum_apply,map_sum,Finset.sum_apply,
    ← Finset.sum_coe_sort,← Equiv.sum_comp (s.orderIsoOfFin rfl).toEquiv,
    E, units,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [← site_subword, subword_apply]
  rfl

variable {v}

theorem slot_width (hv : Width w v) (g : Perm k) :
    Width w ((vec k d).symm (slots g (vec k d v))) := by
  rintro ⟨s,G,P⟩ hw
  rw [LinearEquiv.apply_symm_apply]
  have hh : readBlock G (S k d (vec k d v)) = 0 := funext fun Q => hv ⟨s,G,Q⟩ hw
  change readBlock G (S k d (slots g (vec k d v))) P = 0
  rw [slot_action,hh,map_zero]
  rfl

theorem collective_width (hv : Width w v) (i j : Fin d) : Width w (E k i j v) := by
  rintro ⟨s,G,P⟩ hw
  have hh : WordCasimir.component d P (vec k d v) = 0 := funext fun H => hv ⟨s,H,P⟩ hw
  change WordCasimir.component d P (vec k d (E k i j v)) G = 0
  rw [WordCasimir.intertwine,hh,map_zero]
  rfl

end FourierSchur.SiteRestriction

end
end

-- Pieri Norm
section

/-!
The Hermitian forms in (F.3). The Pieri intertwiner gives the possible
eigenvalues. The spectral theorem uses the standard orthonormal basis
on the letter and Schur block, and requires no condition on the norm of
the intertwiner.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix ComplexConjugate
open Matrix Finset
namespace FourierSchur.PieriNorm
open Tableaux HighestWeight Casimir PieriSpectrum

variable {k d : ℕ} {s : Shape k}

abbrev Idx (s : Shape k) (d : ℕ) := Fin d × SSYT s d

theorem dagger (s : Shape k) (i j : Fin d) (G H : SSYT s d) :
    conj (D s d (Matrix.single i j 1) H G) = D s d (Matrix.single j i 1) G H := by
  have h := (derived_entry s (Matrix.single i j 1) H G).conj_conj
  have he (t : ℂ) : conj (LetterAction.matrix s (curve (Matrix.single i j 1) (conj t)) H G) =
      LetterAction.matrix s (curve (Matrix.single j i 1) t) G H := by
    change (LetterAction.matrix s (curve (Matrix.single i j 1) (conj t)))ᴴ G H = _
    rw [← matrix_adjoint]
    simp [curve]
  simp only [Function.comp_def, he, map_zero] at h
  exact h.unique (derived_entry s _ G H)

def M (s : Shape k) (d : ℕ) (z : ℤ) : Matrix (Idx s d) (Idx s d) ℂ :=
  Matrix.of fun p q =>
    if z = 1 then D s d (Matrix.single q.1 p.1 1) p.2 q.2
    else D s d (Matrix.single p.1 q.1 1) p.2 q.2

theorem hermitian (s : Shape k) (d : ℕ) (z : ℤ) : (M s d z).IsHermitian := by
  ext p q
  by_cases h : z = 1 <;> simp [M, h, dagger]

theorem apply_M (z : ℤ) (v : Idx s d → ℂ) (i : Fin d) (G : SSYT s d) :
    (M s d z *ᵥ v) (i,G) = block z (Function.curry v) i G := by
  by_cases h : z = 1 <;>
    simp [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type, M, block, h, Finset.sum_apply,
      Casimir.unit, Function.curry]

theorem eigenvalue (hd : height s ≤ d) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (hc : Coupling s d z) (p : Idx s d) :
    ∃ i : Fin d, (hermitian s d z).eigenvalues p =
      if z = 1 then (shapeWeight s d i : ℝ) - i.val else
        (shapeWeight s d i : ℝ) + d - (i.val + 1 : ℝ) := by
  let H := hermitian s d z
  let v : Idx s d → ℂ := ⇑(H.eigenvectorBasis p)
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (H.eigenvectorBasis.orthonormal.ne_zero p)
  have hcurry : Function.curry v ≠ 0 := by
    intro h
    apply hv
    funext ⟨i,G⟩
    exact congrFun (congrFun h i) G
  have he : block z (Function.curry v) = (H.eigenvalues p : ℂ) • Function.curry v := by
    funext i G
    rw [← apply_M]
    have ht := congrFun (H.mulVec_eigenvectorBasis p) (i,G)
    simpa only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] using! ht
  obtain ⟨i,hi⟩ := PieriSpectrum.spectrum hd z hz hc _ hcurry _ he
  refine ⟨i,?_⟩
  by_cases h : z = 1 <;> simpa [h] using congrArg Complex.re hi

section Forms
variable {I : Type} [Fintype I] [DecidableEq I]

theorem isometry (U : unitary (Matrix I I ℂ)) (x y : I → ℂ) :
    Coset.ip (U.val *ᵥ x) (U.val *ᵥ y) = Coset.ip x y := by
  change star (U.val *ᵥ x) ⬝ᵥ (U.val *ᵥ y) = star x ⬝ᵥ y
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show U.valᴴ * U.val = 1 from U.property.1, one_mulVec]

theorem forms {A : Matrix I I ℂ} (hA : A.IsHermitian) (v : I → ℂ) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (Coset.ip v v).re = ∑ i, p i ∧
      (Coset.ip v (A *ᵥ v)).re = ∑ i, hA.eigenvalues i * p i ∧
      (Coset.ip (A *ᵥ v) (A *ᵥ v)).re = ∑ i, hA.eigenvalues i ^ 2 * p i := by
  let U := hA.eigenvectorUnitary
  let y := U.valᴴ *ᵥ v
  let t : I → ℂ := fun i => hA.eigenvalues i
  let w := Matrix.diagonal t *ᵥ y
  have hx : U.val *ᵥ y = v := by
    unfold y
    rw [mulVec_mulVec, show U.val * U.valᴴ = 1 from U.property.2, one_mulVec]
  have hw : U.val *ᵥ w = A *ᵥ v := by
    have he : A = U.val * Matrix.diagonal t * U.valᴴ := hA.spectral_theorem
    unfold w y
    rw [mulVec_mulVec, mulVec_mulVec, ← he]
  refine ⟨fun i => Complex.normSq (y i), fun _ => Complex.normSq_nonneg _, ?_, ?_, ?_⟩
  · rw [← hx, isometry]
    simp [Coset.ip, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum]
  · rw [← hw, ← hx, isometry]
    simp only [Coset.ip, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show w i = (hA.eigenvalues i : ℂ) * y i from Matrix.mulVec_diagonal _ _ _,
      mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [← hw, isometry]
    simp only [Coset.ip, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      show w i = (hA.eigenvalues i : ℂ) * y i from Matrix.mulVec_diagonal _ _ _,
      map_mul, Complex.normSq_ofReal, sq]

end Forms

theorem norm_transpose (hd : height s ≤ d) {w : ℕ} (hw : width s ≤ w)
    (hc : Coupling s d 1) (v : Idx s d → ℂ) :
    (Coset.ip (M s d 1 *ᵥ v) (M s d 1 *ᵥ v)).re ≤
      (max ((d : ℝ) - 1) (w : ℝ))^2 * (Coset.ip v v).re := by
  obtain ⟨p,hp,hv,_,hv'⟩ := forms (hermitian s d 1) v
  rw [hv,hv',mul_sum]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hp j)
  obtain ⟨i,hi⟩ := eigenvalue hd 1 (.inl rfl) hc j
  have h := (Collective.eigenvalue_bounds (b := (d : ℝ)) (i := (i.val : ℝ) + 1)
    (w := (w : ℝ)) (l := (shapeWeight s d i : ℝ))
    (by simp) (by exact_mod_cast i.isLt) (by positivity) (by exact_mod_cast (WordCasimir.row_width s i).trans hw)).1
  rw [hi,if_pos rfl]
  apply sq_le_sq.mpr
  simpa only [add_sub_add_right_eq_sub] using h.trans (le_abs_self _)

theorem positive (hd : height s ≤ d) {w : ℕ} (hw : width s ≤ w)
    (hc : Coupling s d (-1)) (v : Idx s d → ℂ) :
    0 ≤ (Coset.ip v (M s d (-1) *ᵥ v)).re ∧
    (Coset.ip v (M s d (-1) *ᵥ v)).re ≤ ((d : ℝ) + w - 1) * (Coset.ip v v).re := by
  obtain ⟨p,hp,hv,hv',_⟩ := forms (hermitian s d (-1)) v
  have h (j : Idx s d) : 0 ≤ (hermitian s d (-1)).eigenvalues j ∧
      (hermitian s d (-1)).eigenvalues j ≤ (d : ℝ) + w - 1 := by
    obtain ⟨i,hi⟩ := eigenvalue hd (-1) (.inr rfl) hc j
    rw [hi,if_neg (by decide : (-1 : ℤ) ≠ 1)]
    exact (Collective.eigenvalue_bounds (b := (d : ℝ)) (i := (i.val : ℝ) + 1)
      (w := (w : ℝ)) (l := (shapeWeight s d i : ℝ))
      (by simp) (by exact_mod_cast i.isLt) (by positivity)
      (by exact_mod_cast (WordCasimir.row_width s i).trans hw)).2
  rw [hv,hv',mul_sum]
  exact ⟨sum_nonneg fun j _ => mul_nonneg (h j).1 (hp j),
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j).2 (hp j)⟩

end FourierSchur.PieriNorm

end
end

-- Block Width
section

/-! Word width with arbitrary occupied parents. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.BlockWidth
open Tableaux SlotBlocks HighestWeight Collective WordCasimir SiteWidth SiteRestriction
open scoped Classical Matrix

variable {k d w : ℕ}
variable (s : Finset (Fin k)) (v : V k d) (x : Outside s d)

theorem outside (z : Word s.card d) (a : ↥(sᶜ : Finset (Fin k))) :
    (wordEquiv s).symm (x,z) a.val = x a :=
  congrFun (congrArg Prod.fst ((wordEquiv s).apply_symm_apply (x,z))) a

theorem outside_update (z : Word s.card d) (a : ↥(sᶜ : Finset (Fin k))) (i : Fin d) :
    Function.update ((wordEquiv s).symm (x,z)) a.val i =
      (wordEquiv s).symm (Function.update x a i,z) := by
  apply (wordEquiv s).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext b
    change Function.update ((wordEquiv s).symm (x,z)) a.val i b.val = Function.update x a i b
    by_cases h : b = a
    · simp [h]
    · have he : b.val ≠ a.val := fun e => h (Subtype.ext e)
      rw [Function.update_of_ne he,Function.update_of_ne h,outside]
  · funext b
    have h : (s.orderIsoOfFin rfl b).val ≠ a.val := fun h =>
      Finset.mem_compl.mp a.property (h ▸ (s.orderIsoOfFin rfl b).property)
    change Function.update ((wordEquiv s).symm (x,z)) a.val i (s.orderIsoOfFin rfl b).val = z b
    rw [Function.update_of_ne h,selected]

theorem outside_site_subword (a : ↥(sᶜ : Finset (Fin k))) (i j : Fin d) :
    subword s (site a.val i j v) x =
      if x a = i then subword s v (Function.update x a j) else 0 := by
  apply (vec _ _).injective
  funext z
  rw [subword_apply,site_coeff,outside,outside_update]
  split
  · rw [subword_apply]
  · rw [map_zero]; rfl

def slice (s : Finset (Fin k)) (x : Outside s d) : V k d →ₗ[ℂ] V s.card d where
  toFun v := subword s v x
  map_add' u v := by
    apply (vec _ _).injective
    funext z
    rw [subword_apply,map_add,map_add,Pi.add_apply,Pi.add_apply,subword_apply,subword_apply]
  map_smul' c v := by
    apply (vec _ _).injective
    funext z
    rw [subword_apply,map_smul,RingHom.id_apply,map_smul,Pi.smul_apply,Pi.smul_apply,subword_apply]

def Bound (s : Finset (Fin k)) (w : ℕ) (v : V k d) : Prop :=
  ∀ x, Width w (subword s v x)

theorem width_zero : Width w (0 : V k d) := by
  intro l _
  change S k d (vec k d 0) l = 0
  simp

theorem width_mono {u : V k d} {w' : ℕ} (h : Width w u) (h' : w ≤ w') : Width w' u :=
  fun l hl => h l (h'.trans_lt hl)

theorem width_sum {I : Type*} (A : Finset I) (p : I → ℂ) (u : I → V k d)
    (h : ∀ a ∈ A, Width w (u a)) : Width w (∑ a ∈ A, p a • u a) := by
  intro l hl
  change S k d (vec k d (∑ a ∈ A, p a • u a)) l = 0
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  exact (congrArg (p a • ·) (h a ha l hl)).trans (smul_zero _)

variable {s v}

theorem outside_width (hv : Bound s w v) {a : Fin k} (ha : a ∉ s) (i j : Fin d) :
    Bound s w (site a i j v) := by
  intro y
  rw [outside_site_subword s v y ⟨a,Finset.mem_compl.mpr ha⟩]
  split
  · exact hv _
  · exact width_zero

theorem block_site_width (hv : Bound s w v) (a : Fin k) (i j : Fin d) :
    Bound s (w+1) (site a i j v) := by
  by_cases ha : a ∈ s
  · obtain ⟨b,hb⟩ := (s.orderIsoOfFin rfl).surjective ⟨a,ha⟩
    intro y
    have hh := site_subword s v y b i j
    rw [hb] at hh
    rw [hh]
    exact site_width (hv _) b i j
  · exact fun y => width_mono (outside_width hv ha i j y) (Nat.le_succ _)

theorem block_masked_width (hv : Bound s w v) (p : Fin k → ℂ) (i j : Fin d) :
    Bound s (w+1) ((∑ a, p a • site a i j) v) := by
  intro y
  change Width _ (slice s y ((∑ a, p a • site a i j) v))
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,map_sum,map_smul]
  exact width_sum _ _ _ fun a _ => block_site_width hv a i j y

theorem block_collective_width (hv : Bound s w v) (i j : Fin d) :
    Bound s w (units s i j v) := by
  intro y
  rw [units_subword]
  exact collective_width (hv y) i j

theorem disjoint_collective_width (hv : Bound s w v) {t : Finset (Fin k)}
    (hst : Disjoint s t) (i j : Fin d) : Bound s w (units t i j v) := by
  intro y
  change Width _ (slice s y (units t i j v))
  rw [units,LinearMap.sum_apply,map_sum]
  simpa only [one_smul] using width_sum t (fun _ => (1:ℂ)) (fun a => slice s y (site a i j v))
    (fun a ha => outside_width hv (Finset.disjoint_right.mp hst ha) i j y)

theorem count_in (s : Finset (Fin k)) (y : Word k d) (i : Fin d) :
    count (wordEquiv s y).2 i = ∑ a ∈ s, if y a = i then (1 : ℕ) else 0 := by
  rw [count,Finset.card_filter,← Finset.sum_coe_sort s,← Equiv.sum_comp (s.orderIsoOfFin rfl).toEquiv]
  rfl

theorem count_partition (s : Finset (Fin k)) (y : Word k d) (i : Fin d) :
    count (wordEquiv s y).2 i + count (wordEquiv sᶜ y).2 i = count y i := by
  rw [count_in,count_in,Finset.sum_add_sum_compl,count,Finset.card_filter]

theorem tensor_slice (s : Finset (Fin k)) (v : V k d) (U : Mat d) (y : Word k d) :
    tensor k U (vec k d v) y = ∑ z : Outside s d,
      (∏ b : ↥(sᶜ : Finset (Fin k)), U (y b.val) (z b)) *
        tensor s.card U (vec s.card d (subword s v z)) (wordEquiv s y).2 := by
  simp only [tensor,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,
    Branching.tensorPower,Finset.mul_sum,subword_apply]
  rw [← Equiv.sum_comp (wordEquiv s).symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [← Finset.prod_compl_mul_prod s,← Finset.prod_coe_sort sᶜ,← Finset.prod_coe_sort s]
  congr 1
  · exact Finset.prod_congr rfl fun b _ => congrArg (U (y b.val)) (outside s z t b)
  · rw [← Equiv.prod_comp (s.orderIsoOfFin rfl).toEquiv]
    exact Finset.prod_congr rfl fun b _ =>
      congrArg (U (y (s.orderIsoOfFin rfl b).val)) (selected s z t b)

theorem slice_zero (hv : Bound s w v) (U : unitary (Mat d)) (y : Word k d) (i : Fin d)
    (hy : w < count (wordEquiv s y).2 i) : tensor k U.val (vec k d v) y = 0 := by
  rw [tensor_slice s]
  exact Finset.sum_eq_zero fun z _ => by
    rw [(width_iff _ _).mp (hv z) U _ i hy,mul_zero]

/-- Complementary words of widths a and b have joint width at most a+b,
without a product-state hypothesis. -/
theorem combined_width {a b : ℕ} (hs : Bound s a v) (ht : Bound sᶜ b v) :
    Width (a+b) v := by
  apply (width_iff _ _).mpr
  intro U y i h
  by_cases h' : a < count (wordEquiv s y).2 i
  · exact slice_zero hs U y i h'
  · rw [← count_partition s] at h
    exact slice_zero ht U y i (by omega)

end FourierSchur.BlockWidth

end
end

-- Pieri Derivative
section

/-!
# Derived one-letter Pieri coupling

Differentiate the polynomial intertwiner at the identity.  This yields a
single simultaneous change of basis for all Lie algebra matrix units,
including the negative-transpose action on a dual external letter.
-/
set_option autoImplicit false
open scoped Classical Matrix
open Matrix
noncomputable section
namespace FourierSchur.PieriDerivative
open Tableaux Casimir HighestWeight Pieri IntegralWeight LaurentCharacter PieriLetter
open PieriExtension PieriJoint

variable {k d m : ℕ} {s : Shape k} {t : Shape m}

def insertLetter (i j : Fin d) (v : Fin d → Space s d) (u : Fin d) :=
  if u = i then v j else 0

theorem mix_curve (i j : Fin d) (v : Fin d → Space s d) (x : ℂ) :
    mix (curve (Matrix.single i j 1) x) v = v + x • insertLetter i j v := by
  funext u
  simp only [mix,curve,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_smul,
    Finset.sum_add_distrib]
  change mix (1 : Mat d) v u + _ = _
  rw [mix_one]
  by_cases h : u = i
  · simp [Matrix.single_apply, h, insertLetter, ite_smul]
  · simp [h, Ne.symm h, insertLetter]

def tangent (i j : Fin d) (v : Fin d → Space s d) (u : Fin d) :=
  Casimir.unit s i j (v u)

def plus (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) :=
  if z = 1 then insertLetter i j v else 0

def minus (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) :=
  if z = 1 then 0 else insertLetter j i v

theorem joint_eq (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) :
    joint z i j v = tangent i j v + plus z i j v - minus z i j v := by
  funext u
  by_cases h : z = 1
  · simp [joint, tangent, plus, minus, insertLetter,h]
  · by_cases e : u = j <;>
      simp [joint, tangent, plus, minus, insertLetter,h,e,sub_eq_add_neg]

theorem domain_curve (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) (x : ℂ) :
    domain z (curve (Matrix.single i j 1) x) v =
      rotate (curve (Matrix.single i j 1) x) v +
        x • rotate (curve (Matrix.single i j 1) x) (plus z i j v) := by
  funext u
  by_cases h : z = 1 <;> simp [domain,plus,rotate,mix_curve,h]

theorem codomain_curve (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) (x : ℂ) :
    codomain z (curve (Matrix.single i j 1) x) v = v + x • minus z i j v := by
  have he : (curve (Matrix.single i j 1) x)ᵀ = curve (Matrix.single j i 1) x := by
    simp [curve]
  by_cases h : z = 1 <;> simp [codomain,minus,h,he,mix_curve]

theorem variation {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : ℂ → V} {a b : V} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) :
    HasDerivAt (fun x => f x + x • g x) (a + g 0) 0 := by
  simpa only [one_smul,zero_smul,zero_add,add_zero] using!
    hf.add ((hasDerivAt_id' (0 : ℂ)).smul hg)

theorem rotate_deriv (i j : Fin d) (v : Fin d → Space s d) :
    HasDerivAt (fun x => rotate (curve (Matrix.single i j 1) x) v) (tangent i j v) 0 := by
  exact hasDerivAt_pi.mpr fun u => CasimirTwist.vector_deriv _ (v u)

theorem domain_deriv (z : ℤ) (i j : Fin d) (v : Fin d → Space s d) :
    HasDerivAt (fun x => domain z (curve (Matrix.single i j 1) x) v)
      (tangent i j v + plus z i j v) 0 := by
  simp_rw [domain_curve]
  have h := variation (rotate_deriv i j v) (rotate_deriv i j (plus z i j v))
  have he (w : Fin d → Space s d) : rotate (curve (Matrix.single i j 1) 0) w = w := by
    funext u
    simp [rotate,curve]
  rw [he] at h
  exact h

theorem codomain_deriv (z : ℤ) (i j : Fin d) (v : Fin d → Space s d)
    (F : (Fin d → Space s d) →ₗ[ℂ] Space t d) :
    HasDerivAt (fun x => monoidRep t d (curve (Matrix.single i j 1) x)
        (F (codomain z (curve (Matrix.single i j 1) x) v)))
      (Casimir.unit t i j (F v) + F (minus z i j v)) 0 := by
  simp_rw [codomain_curve, map_add, map_smul]
  have h := variation (CasimirTwist.vector_deriv (Matrix.single i j 1) (F v))
    (CasimirTwist.vector_deriv (Matrix.single i j 1) (F (minus z i j v)))
  rw [show curve (Matrix.single i j 1) 0 = 1 by simp [curve], map_one, Module.End.one_apply] at h
  exact h

theorem derivative (z : ℤ) (n : ℕ) (F : (Fin d → Space s d) →ₗ[ℂ] Space t d)
    (hf : ∀ (U : UGroup d) v, F (mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v)) =
      U.val.det ^ (-(n : ℤ)) • monoidRep t d U.val (F v))
    (i j : Fin d) (v : Fin d → Space s d) :
    F (joint z i j v) = CasimirTwist.unit t (-(n : ℤ)) i j (F v) := by
  have hd : HasDerivAt (fun x => (curve (Matrix.single i j 1) x).det ^ n)
      (if i = j then (n : ℂ) else 0) 0 := by
    simpa only [zpow_natCast,Int.cast_natCast] using CasimirTwist.det_deriv n i j
  have hF : HasDerivAt (fun x => F (domain z (curve (Matrix.single i j 1) x) v))
      (F (tangent i j v + plus z i j v)) 0 :=
    F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (domain_deriv z i j v)
  have hL := hd.smul hF
  have he : curve (Matrix.single i j 1) 0 = 1 := by simp [curve]
  have ho : domain z 1 v = v := by
    funext u
    simp [domain,rotate,mix_one]
  rw [he,Matrix.det_one,one_pow,one_smul,ho] at hL
  have hR := codomain_deriv z i j v F
  simp_rw [← PieriExtension.extension z n F hf] at hR
  have heq := hL.unique hR
  rw [joint_eq, map_sub, CasimirTwist.unit,LinearMap.add_apply]
  by_cases h : i = j
  · simp only [if_pos h, Int.cast_neg, Int.cast_natCast, LinearMap.smul_apply,
      Module.End.one_apply,neg_smul] at heq ⊢
    rw [eq_sub_iff_add_eq'.mpr heq]
    abel
  · simp only [if_neg h,zero_smul,add_zero,LinearMap.zero_apply] at heq ⊢
    rw [heq,add_sub_cancel_right]

theorem coupling (s : Shape k) (hd : height s ≤ d) (z : ℤ) (hz : z = 1 ∨ z = -1) :
    ∃ f : (Fin d → Space s d) ≃ₗ[ℂ] ((a : Move (shapeIntegral s d) z 1) →
      Label (moved a) (admissible a) → ℂ),
      ∀ i j v a, f (joint z i j v) a =
        CasimirTwist.unit (shape (moved a) (admissible a)) (-shift (moved a)) i j (f v a) := by
  obtain ⟨f,hf⟩ := unitary_coupling s hd z hz
  refine ⟨f, ?_⟩
  intro i j v a
  let F : (Fin d → Space s d) →ₗ[ℂ] Space (shape (moved a) (admissible a)) d :=
    (LinearMap.proj a).comp f.toLinearMap
  exact derivative z (∑ i, (moved a i).natAbs) F (fun U w => hf U w a) i j v

end FourierSchur.PieriDerivative

end
end

-- Word Norm
section

/-! Collective matrix inequalities on occupied words with the width promise. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix ComplexConjugate
open Matrix Finset
namespace FourierSchur.WordNorm
open Tableaux WordCasimir PieriNorm PieriSpectrum

variable {k d : ℕ} {s : Shape k}

abbrev X (k d : ℕ) := Fin d → V k d

def op (z : ℤ) (v : X k d) (i : Fin d) : V k d :=
  if z = 1 then ∑ j, E k j i (v j) else ∑ j, E k i j (v j)

def inner (v w : X k d) : ℂ := ∑ i, Coset.ip (vec k d (v i)) (vec k d (w i))

def packed (P : SYT s) (v : X k d) (x : Idx s d) : ℂ :=
  component d P (vec k d (v x.1)) x.2

def Width (v : X k d) (w : ℕ) : Prop :=
  ∀ i (l : SchurLabel k d), w < width l.1 → Canonical.transform (vec k d (v i)) l = 0

theorem packed_op (P : SYT s) (z : ℤ) (v : X k d) :
    packed P (op z v) = M s d z *ᵥ packed P v := by
  funext ⟨i,G⟩
  rw [apply_M]
  by_cases h : z = 1 <;>
    simp [packed, op, block, h, map_sum, intertwine, Finset.sum_apply] <;> rfl

theorem packed_zero (P : SYT s) {w : ℕ} {v : X k d} (hv : Width v w)
    (h : w < width s) : packed P v = 0 :=
  funext fun ⟨i,G⟩ => hv i ⟨s,G,P⟩ h

theorem parseval_full (v w : X k d) :
    inner v w = ∑ a : Shape k, ∑ P : SYT a, Coset.ip (packed P v) (packed P w) := by
  unfold inner
  simp_rw [← Canonical.inner]
  simp only [Coset.ip, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (f := fun P i => ∑ G, (conj (packed (s := a) P v (i,G)) *
    packed P w (i,G)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  rfl

theorem parseval (v w : X k d) :
    (inner v w).re =
      ∑ a : Shape k, ∑ P : SYT a, (Coset.ip (packed P v) (packed P w)).re := by
  rw [parseval_full]
  simp only [Complex.re_sum]

theorem self_adjoint (z : ℤ) (v w : X k d) :
    inner (op z v) w = inner v (op z w) := by
  rw [parseval_full, parseval_full]
  refine sum_congr rfl fun a _ => sum_congr rfl fun P _ => ?_
  rw [packed_op,packed_op]
  change star (M a d z *ᵥ packed P v) ⬝ᵥ packed P w =
    star (packed P v) ⬝ᵥ (M a d z *ᵥ packed P w)
  rw [star_mulVec, ← dotProduct_mulVec, (hermitian a d z).eq]

theorem width_preserved (z : ℤ) {v : X k d} {w : ℕ} (hw : Width v w) : Width (op z v) w := by
  rintro i ⟨a,G,P⟩ h
  change packed P (op z v) (i,G) = 0
  rw [packed_op,packed_zero P hw h, Matrix.mulVec_zero]
  rfl

def Both (k d : ℕ) : Prop :=
  ∀ s : Shape k, height s ≤ d → Coupling s d 1 ∧ Coupling s d (-1)

theorem norm_transpose (hc : Both k d) (v : X k d) (w : ℕ) (hv : Width v w) :
    (inner (op 1 v) (op 1 v)).re ≤
      (max ((d : ℝ) - 1) (w : ℝ)) ^ 2 * (inner v v).re := by
  rw [parseval, parseval, Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun P _ => ?_
  rw [packed_op]
  by_cases h : width a ≤ w
  · by_cases hd : height a ≤ d
    · exact PieriNorm.norm_transpose hd h (hc a hd).1 _
    · have : IsEmpty (SSYT a d) := ⟨fun G => hd (height_le G)⟩
      simp [Coset.ip]
  · simp [packed_zero P hv (lt_of_not_ge h), Coset.ip]

theorem positive (hc : Both k d) (v : X k d) (w : ℕ) (hv : Width v w) :
    0 ≤ (inner v (op (-1) v)).re ∧
      (inner v (op (-1) v)).re ≤ ((d : ℝ) + w - 1) * (inner v v).re := by
  have hentry (a : Shape k) (P : SYT a) :
      0 ≤ (Coset.ip (packed P v) (packed P (op (-1) v))).re ∧
      (Coset.ip (packed P v) (packed P (op (-1) v))).re ≤ ((d : ℝ) + w - 1) *
        (Coset.ip (packed P v) (packed P v)).re := by
    rw [packed_op]
    by_cases h : width a ≤ w
    · by_cases hd : height a ≤ d
      · exact PieriNorm.positive hd h (hc a hd).2 _
      · have : IsEmpty (SSYT a d) := ⟨fun G => hd (height_le G)⟩
        simp [Coset.ip]
    · simp [packed_zero P hv (lt_of_not_ge h), Coset.ip]
  rw [parseval, parseval, Finset.mul_sum]
  refine ⟨sum_nonneg fun a _ => sum_nonneg fun P _ => (hentry a P).1, ?_⟩
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun P _ => (hentry a P).2

end FourierSchur.WordNorm

end
end

-- Collective Norm
section

/-!
Lemma F.5. Eᵀ uses op 1 and E uses op (−1), where the sign records the
defining or dual letter in the derivation of the spectrum. The letters of
the word representation are all occupied.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
namespace FourierSchur.CollectiveNorm
open Tableaux WordCasimir WordNorm

variable {k d : ℕ}

theorem both (k d : ℕ) : Both k d :=
  fun s hd => ⟨PieriDerivative.coupling s hd 1 (.inl rfl),
    PieriDerivative.coupling s hd (-1) (.inr rfl)⟩

def length (v : X k d) : ℝ := Real.sqrt (WordNorm.inner v v).re

theorem norm_transpose (v : X k d) (w : ℕ) (hv : Width v w) :
    length (op 1 v) ≤ max ((d : ℝ) - 1) (w : ℝ) * length v := by
  have h := Real.sqrt_le_sqrt (WordNorm.norm_transpose (both k d) v w hv)
  have hp : 0 ≤ max ((d : ℝ) - 1) (w : ℝ) :=
    (Nat.cast_nonneg _).trans (le_max_right _ _)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp] at h
  exact h

def WordWidth (v : V k d) (w : ℕ) : Prop :=
  ∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (vec k d v) l = 0

theorem trace_preserves_width {v : V k d} {w : ℕ} (h : WordWidth v w) :
    WordWidth (trSq k d v) w := by
  intro l hl
  rw [WordCasimir.action, h l hl, mul_zero]

theorem trace_self_adjoint (v u : V k d) :
    Coset.ip (vec k d (trSq k d v)) (vec k d u) =
    Coset.ip (vec k d v) (vec k d (trSq k d u)) := by
  rw [← Canonical.inner, ← Canonical.inner (vec k d v)]
  unfold Coset.ip
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [WordCasimir.action, WordCasimir.action, map_mul, Complex.conj_ofReal]
  ring

/-- All three estimates of (F.3), with no spectral or decomposition premises. -/
theorem lemma_F_5 (k d w : ℕ) :
    (∀ v : X k d, Width v w →
      length (op 1 v) ≤ max ((d : ℝ) - 1) (w : ℝ) * length v) ∧
    (∀ v : X k d, Width v w →
      0 ≤ (WordNorm.inner v (op (-1) v)).re ∧
      (WordNorm.inner v (op (-1) v)).re ≤ ((d : ℝ) + w - 1) * (WordNorm.inner v v).re) ∧
    (∀ v : V k d,
      (∀ l : SchurLabel k d, w < width l.1 → Canonical.transform (vec k d v) l = 0) →
      (Coset.ip (vec k d v) (vec k d (trSq k d v))).re ≤
        ((d : ℝ) + w) * k * (Coset.ip (vec k d v) (vec k d v)).re) :=
  ⟨fun v => norm_transpose v w, fun v => WordNorm.positive (both k d) v w,
    fun v => WordCasimir.trace_bound v w⟩

open scoped Matrix
open Finset PieriNorm

theorem direct_block {s : Shape k} (hd : height s ≤ d) {w : ℕ} (hw : width s ≤ w)
    (v : Idx s d → ℂ) :
    (Coset.ip (M s d (-1) *ᵥ v) (M s d (-1) *ᵥ v)).re ≤
      ((d : ℝ) + w)^2 * (Coset.ip v v).re := by
  obtain ⟨p,hp,hv,_,hv'⟩ := forms (hermitian s d (-1)) v
  rw [hv,hv',mul_sum]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hp j)
  obtain ⟨i,hi⟩ := eigenvalue hd (-1) (.inr rfl) ((both k d) s hd).2 j
  rw [hi,if_neg (by decide : (-1 : ℤ) ≠ 1)]
  have he := (Collective.eigenvalue_bounds (b := (d : ℝ)) (i := (i.val : ℝ) + 1)
    (w := (w : ℝ)) (l := (HighestWeight.shapeWeight s d i : ℝ))
    (by simp) (by exact_mod_cast i.isLt) (by positivity)
    (by exact_mod_cast (WordCasimir.row_width s i).trans hw)).2
  exact pow_le_pow_left₀ he.1 (he.2.trans (sub_le_self _ zero_le_one)) _

theorem norm_direct_sq (v : X k d) (w : ℕ) (hv : Width v w) :
    (WordNorm.inner (op (-1) v) (op (-1) v)).re ≤
      ((d : ℝ) + w)^2 * (WordNorm.inner v v).re := by
  rw [WordNorm.parseval, WordNorm.parseval, Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun P _ => ?_
  rw [packed_op]
  by_cases h : width a ≤ w
  · by_cases hd : height a ≤ d
    · exact direct_block hd h _
    · have : IsEmpty (SSYT a d) := ⟨fun G => hd (height_le G)⟩
      simp [Coset.ip]
  · simp [packed_zero P hv (lt_of_not_ge h), Coset.ip]

theorem norm_direct (v : X k d) (w : ℕ) (hv : Width v w) :
    length (op (-1) v) ≤ ((d : ℝ) + w) * length v := by
  have h := Real.sqrt_le_sqrt (norm_direct_sq v w hv)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (d : ℝ) + w)] at h
  exact h

end FourierSchur.CollectiveNorm

end
end

-- Site Norm
section

/-! The three collective matrix bounds for an arbitrary subset of the occupied sites. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SiteNorm
open Tableaux WordCasimir WordNorm SiteRestriction Finset
open SiteWidth (Outside subword subword_apply wordEquiv)
open CollectiveNorm (length)

variable {k d w : ℕ}

def op (s : Finset (Fin k)) (z : ℤ) (v : X k d) (i : Fin d) : V k d :=
  if z = 1 then ∑ j, Collective.units s j i (v j) else ∑ j, Collective.units s i j (v j)

def slice (s : Finset (Fin k)) (v : X k d) (x : Outside s d) : X s.card d :=
  fun i => subword s (v i) x

theorem subword_sum {I : Type} [Fintype I] (s : Finset (Fin k)) (v : I → V k d)
    (x : Outside s d) :
    subword s (∑ i, v i) x = ∑ i, subword s (v i) x := by
  apply (vec _ _).injective
  funext y
  simp only [subword_apply, map_sum, Finset.sum_apply]

theorem action (s : Finset (Fin k)) (z : ℤ) (v : X k d) (x : Outside s d) :
    slice s (op s z v) x = WordNorm.op z (slice s v x) := by
  funext i
  by_cases hz : z = 1 <;> simp [slice, op, WordNorm.op, hz, subword_sum, units_subword]

theorem slice_width (s : Finset (Fin k)) {v : X k d} (hv : Width v w) (x : Outside s d) :
    Width (slice s v x) w :=
  fun i => SiteWidth.subword_width (v := v i) (hv i) s x

theorem subword_inner (s : Finset (Fin k)) (v u : V k d) :
    Coset.ip (vec k d v) (vec k d u) =
      ∑ x : Outside s d, Coset.ip (vec _ _ (subword s v x)) (vec _ _ (subword s u x)) := by
  unfold Coset.ip
  rw [← Equiv.sum_comp (wordEquiv (d := d) s).symm, Fintype.sum_prod_type]
  simp_rw [subword_apply]

theorem slice_inner (s : Finset (Fin k)) (v u : X k d) :
    (WordNorm.inner v u).re =
      ∑ x : Outside s d, (WordNorm.inner (slice s v x) (slice s u x)).re := by
  unfold WordNorm.inner
  simp only [Complex.re_sum]
  rw [sum_comm (f := fun x i => (Coset.ip (vec _ _ (slice s v x i))
    (vec _ _ (slice s u x i))).re)]
  refine sum_congr rfl fun i _ => ?_
  rw [subword_inner s, Complex.re_sum]
  rfl

theorem local_width (s : Finset (Fin k)) {v : X k d}
    (hv : ∀ i, BlockWidth.Bound s w (v i)) (x : Outside s d) : Width (slice s v x) w :=
  fun i => hv i x

theorem local_direct_sq (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : ∀ i, BlockWidth.Bound s w (v i)) :
    (WordNorm.inner (op s (-1) v) (op s (-1) v)).re ≤
      ((d : ℝ) + w)^2 * (WordNorm.inner v v).re := by
  rw [slice_inner s, slice_inner s v v, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [action]
  exact CollectiveNorm.norm_direct_sq _ _ (local_width s hv x)

theorem local_direct (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : ∀ i, BlockWidth.Bound s w (v i)) :
    length (op s (-1) v) ≤ ((d : ℝ) + w) * length v := by
  have h := Real.sqrt_le_sqrt (local_direct_sq s v w hv)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (d : ℝ) + w)] at h
  exact h

theorem local_transpose_sq (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : ∀ i, BlockWidth.Bound s w (v i)) :
    (WordNorm.inner (op s 1 v) (op s 1 v)).re ≤
      (max ((d : ℝ) - 1) (w : ℝ))^2 * (WordNorm.inner v v).re := by
  rw [slice_inner s, slice_inner s v v, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [action]
  exact WordNorm.norm_transpose (CollectiveNorm.both _ _) _ _ (local_width s hv x)

theorem local_transpose (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : ∀ i, BlockWidth.Bound s w (v i)) :
    length (op s 1 v) ≤ max ((d : ℝ) - 1) (w : ℝ) * length v := by
  have h := Real.sqrt_le_sqrt (local_transpose_sq s v w hv)
  have hp : 0 ≤ max ((d : ℝ) - 1) (w : ℝ) :=
    (Nat.cast_nonneg _).trans (le_max_right _ _)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp] at h
  exact h

theorem norm_direct_sq (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    (WordNorm.inner (op s (-1) v) (op s (-1) v)).re ≤
      ((d : ℝ) + w)^2 * (WordNorm.inner v v).re :=
  local_direct_sq s v w (fun i x => SiteWidth.subword_width (v := v i) (hv i) s x)

theorem norm_direct (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    length (op s (-1) v) ≤ ((d : ℝ) + w) * length v :=
  local_direct s v w (fun i x => SiteWidth.subword_width (v := v i) (hv i) s x)

theorem norm_transpose_sq (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    (WordNorm.inner (op s 1 v) (op s 1 v)).re ≤
      (max ((d : ℝ) - 1) (w : ℝ))^2 * (WordNorm.inner v v).re :=
  local_transpose_sq s v w (fun i x => SiteWidth.subword_width (v := v i) (hv i) s x)

theorem norm_transpose (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    length (op s 1 v) ≤ max ((d : ℝ) - 1) (w : ℝ) * length v :=
  local_transpose s v w (fun i x => SiteWidth.subword_width (v := v i) (hv i) s x)

theorem positive (s : Finset (Fin k)) (v : X k d) (w : ℕ) (hv : Width v w) :
    0 ≤ (WordNorm.inner v (op s (-1) v)).re ∧
      (WordNorm.inner v (op s (-1) v)).re ≤ ((d : ℝ) + w - 1) * (WordNorm.inner v v).re := by
  rw [slice_inner s, slice_inner s v v, Finset.mul_sum]
  simp_rw [action]
  have h (x : Outside s d) := WordNorm.positive (CollectiveNorm.both _ _) _ _ (slice_width s hv x)
  exact ⟨sum_nonneg fun x _ => (h x).1, sum_le_sum fun x _ => (h x).2⟩

def traceSq (s : Finset (Fin k)) (d : ℕ) : Module.End ℂ (V k d) :=
  ∑ i : Fin d, ∑ j : Fin d, Collective.units s i j * Collective.units s j i

theorem trace_action (s : Finset (Fin k)) (v : V k d) (x : Outside s d) :
    subword s (traceSq s d v) x = trSq s.card d (subword s v x) := by
  simp only [traceSq, LinearMap.sum_apply, Module.End.mul_apply, subword_sum,
    units_subword, trSq]

theorem trace_bound (s : Finset (Fin k)) (v : V k d) (w : ℕ) (hv : SiteWidth.Width w v) :
    (Coset.ip (vec k d v) (vec k d (traceSq s d v))).re ≤
      ((d : ℝ) + w) * s.card * (Coset.ip (vec k d v) (vec k d v)).re := by
  rw [subword_inner s, subword_inner s v v, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [trace_action]
  exact WordCasimir.trace_bound _ w (SiteWidth.subword_width hv s x)

end FourierSchur.SiteNorm

end
end

-- Transport Words
section

/-! Concrete occupied word model for transport. Each site is either
defining or dual. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportWords
open Tableaux WordCasimir WordNorm Collective TransportBracket TransportNorm
open scoped ComplexConjugate Classical
variable {k d : ℕ}

def wordMap (k d : ℕ) : V k d →ₗ[ℂ] EuclideanSpace ℂ (Word k d) where
  toFun v := WithLp.toLp 2 (vec k d v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def blockMap (k d : ℕ) : X k d →ₗ[ℂ] EuclideanSpace ℂ (Fin d × Word k d) where
  toFun v := WithLp.toLp 2 fun x => vec k d (v x.1) x.2
  map_add' v w := by ext x; simp
  map_smul' a v := by ext x; simp

def word (k d : ℕ) : Seminorm ℂ (V k d) := (normSeminorm ℂ _).comp (wordMap k d)

def block (k d : ℕ) : Seminorm ℂ (X k d) := (normSeminorm ℂ _).comp (blockMap k d)

theorem word_sq (v : V k d) :
    word k d v ^ 2 = ∑ x, ‖vec k d v x‖ ^ 2 := EuclideanSpace.norm_sq_eq (wordMap k d v)

theorem block_sq (v : X k d) :
    block k d v ^ 2 = ∑ i, word k d (v i) ^ 2 := by
  simp only [word_sq]
  rw [← Fintype.sum_prod_type']
  exact EuclideanSpace.norm_sq_eq (blockMap k d v)

theorem block_eq (v : X k d) : block k d v = CollectiveNorm.length v := by
  change ‖blockMap k d v‖ = _
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp only [CollectiveNorm.length, WordNorm.inner, Coset.ip, Complex.re_sum,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rfl

theorem coordinates (k d : ℕ) : Coordinates (block k d) (word k d) := by
  constructor
  · intro i v
    apply (sq_eq_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
    rw [block_sq,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    intro j _ hji
    simp [hji]
  · intro i v
    apply (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
    rw [block_sq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (word k d (v j))) (Finset.mem_univ i)

theorem phase_bound (a : Fin d → ℂ) (ha : Small a) (v : X k d) :
    block k d (phase a v) ≤ block k d v := by
  apply (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp
  rw [block_sq,block_sq]
  exact Finset.sum_le_sum fun i _ => by
    rw [phase,map_smul_eq_mul]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (apply_nonneg _ _))
      (mul_le_of_le_one_left (apply_nonneg _ _) (ha i)) 2

def filtration (k d w n : ℕ) : Submodule ℂ (V k d) where
  carrier := {v | SiteWidth.Width (w+n) v}
  zero_mem' := by
    intro l _
    change SlotBlocks.S k d (vec k d 0) l = 0
    simp
  add_mem' := by
    intro u v hu hv l h
    change SlotBlocks.S k d (vec k d (u+v)) l = 0
    rw [map_add,map_add,Pi.add_apply]
    exact (congrArg₂ (· + ·) (hu l h) (hv l h)).trans (add_zero _)
  smul_mem' := by
    intro a u hu l h
    change SlotBlocks.S k d (vec k d (a • u)) l = 0
    rw [map_smul,map_smul,Pi.smul_apply]
    exact (congrArg (a • ·) (hu l h)).trans (smul_zero _)

def letters (b : Fin k → Bool) (a : Fin k) (i j : Fin d) : Op (V k d) :=
  if b a then -site a j i else site a i j

theorem opposite_left {R : Type} [Ring R] {x y : R} (h : Commute x y) : Commute (-x) y :=
  h.neg_left

theorem opposite_right {R : Type} [Ring R] {x y : R} (h : Commute x y) : Commute x (-y) :=
  h.neg_right

theorem laws (d : ℕ) (b : Fin k → Bool) : Laws (letters (d := d) b) := by
  have h (a : Fin k) : UnitsLaw (site (I := Fin d) a) := by
    intro i j u v
    rw [bracket,site_mul,site_mul]
  constructor
  · intro a
    by_cases hh : b a = true
    · rw [show letters (d := d) b a = dual (site a) by funext i j; simp [letters,hh,dual]]
      exact dual_law (h a)
    · rw [show letters (d := d) b a = site a by funext i j; simp [letters,hh]]
      exact h a
  · intro a c hac i j u v
    unfold letters
    split_ifs
    · exact opposite_left (R := WordOp (Fin k) (Fin d)) (opposite_right (R := WordOp (Fin k) (Fin d)) (site_commute hac j i v u))
    · exact opposite_left (R := WordOp (Fin k) (Fin d)) (site_commute hac j i u v)
    · exact opposite_right (R := WordOp (Fin k) (Fin d)) (site_commute hac i j v u)
    · exact site_commute hac i j u v

theorem grows (b : Fin k → Bool) (p : Fin k → ℂ) (δ : ℂ) (w n : ℕ) (v : X k d)
    (hv : InWidth (filtration k d w) n v) :
    InWidth (filtration k d w) (n+1) (act (factor (letters b) δ p) v) := by
  intro i
  apply Submodule.sum_mem
  intro j _
  rw [factor,Matrix.of_apply,LinearMap.smul_apply]
  apply Submodule.smul_mem
  rw [mask,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro a _
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  change SiteWidth.Width (w+n+1) _
  rw [letters]
  split
  · rw [LinearMap.neg_apply]
    exact (filtration k d w (n+1)).neg_mem (SiteWidth.site_width (hv j) a i j)
  · exact SiteWidth.site_width (hv j) a j i

end FourierSchur.TransportWords

end
end

-- Haar Pair
section

/-!
# Two occupied words with the width promise
The joint subspace includes entangled states, described by all one-word slices.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair

open Tableaux WordCasimir Collective Finset
open TransportWords (filtration)
variable {d k l w : ℕ}

abbrev Joint (k l d : ℕ) := EuclideanSpace ℂ (Word k d × Word l d)

def first (y : Word l d) : Joint k l d →ₗ[ℂ] V k d where
  toFun v := (vec k d).symm (fun x => v (x,y))
  map_add' u v := map_add (vec k d).symm (fun x => u (x,y)) (fun x => v (x,y))
  map_smul' c v := map_smul (vec k d).symm c (fun x => v (x,y))

def second (x : Word k d) : Joint k l d →ₗ[ℂ] V l d where
  toFun v := (vec l d).symm (fun y => v (x,y))
  map_add' u v := map_add (vec l d).symm (fun y => u (x,y)) (fun y => v (x,y))
  map_smul' c v := map_smul (vec l d).symm c (fun y => v (x,y))

theorem read_first (v : Joint k l d) (y : Word l d) :
    vec k d (first y v) = (fun x => v (x,y)) := (vec k d).apply_symm_apply _

theorem read_second (v : Joint k l d) (x : Word k d) :
    vec l d (second x v) = (fun y => v (x,y)) := (vec l d).apply_symm_apply _

def space (k l d w : ℕ) : Submodule ℂ (Joint k l d) where
  carrier := {v | (∀ y, first y v ∈ filtration k d w 0) ∧
    (∀ x, second x v ∈ filtration l d w 0)}
  zero_mem' := by
    constructor <;> intro i <;> rw [map_zero] <;> exact Submodule.zero_mem _
  add_mem' := by
    rintro u v ⟨h,g⟩ ⟨h',g'⟩
    constructor
    · intro y; rw [map_add]; exact Submodule.add_mem _ (h y) (h' y)
    · intro x; rw [map_add]; exact Submodule.add_mem _ (g x) (g' x)
  smul_mem' := by
    rintro c u ⟨h,g⟩
    constructor
    · intro y; rw [map_smul]; exact Submodule.smul_mem _ c (h y)
    · intro x; rw [map_smul]; exact Submodule.smul_mem _ c (g x)

theorem preserve (i j : Fin d) {v : V k d} (hv : v ∈ filtration k d w 0) :
    E k i j v ∈ filtration k d w 0 := by
  rintro ⟨s,G,P⟩ h
  change component d P (vec k d (E k i j v)) G = 0
  rw [intertwine]
  have hz : component d P (vec k d v) = 0 := funext fun C => hv ⟨s,C,P⟩ h
  rw [hz,map_zero]
  rfl

def entry (i j : Fin d) (x z : Word k d) := vec k d (E k i j (ket z)) x

theorem via_entry (i j : Fin d) (v : V k d) (x : Word k d) :
    vec k d (E k i j v) x = ∑ z, entry i j x z * vec k d v z := by
  have h : v = ∑ z, vec k d v z • ket z := by
    apply (vec k d).injective
    funext t
    simp [vec,ket,map_sum,Finset.sum_apply,Finsupp.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entry]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def left (i j : Fin d) : Module.End ℂ (Joint k l d) where
  toFun v := WithLp.toLp 2 (fun p => vec k d (E k i j (first p.2 v)) p.1)
  map_add' u v := by ext p; simp
  map_smul' c v := by ext p; simp

def right (i j : Fin d) : Module.End ℂ (Joint k l d) where
  toFun v := WithLp.toLp 2 (fun p => vec l d (E l i j (second p.1 v)) p.2)
  map_add' u v := by ext p; simp
  map_smul' c v := by ext p; simp

theorem first_left (i j : Fin d) (v : Joint k l d) (y : Word l d) :
    first y (left i j v) = E k i j (first y v) := by
  apply (vec k d).injective
  rw [read_first]
  rfl

theorem second_right (i j : Fin d) (v : Joint k l d) (x : Word k d) :
    second x (right i j v) = E l i j (second x v) := by
  apply (vec l d).injective
  rw [read_second]
  rfl

theorem second_left (i j : Fin d) (v : Joint k l d) (x : Word k d) :
    second x (left i j v) = ∑ z, entry i j x z • second z v := by
  apply (vec l d).injective
  funext y
  rw [read_second]
  change vec k d (E k i j (first y v)) x = _
  rw [via_entry,read_first]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read_second]

theorem first_right (i j : Fin d) (v : Joint k l d) (y : Word l d) :
    first y (right i j v) = ∑ z, entry i j y z • first z v := by
  apply (vec k d).injective
  funext x
  rw [read_first]
  change vec l d (E l i j (second x v)) y = _
  rw [via_entry,read_second]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read_first]

theorem left_closed (i j : Fin d) {v : Joint k l d} (hv : v ∈ space k l d w) :
    left i j v ∈ space k l d w := by
  constructor
  · intro y; rw [first_left]; exact preserve i j (hv.1 y)
  · intro x; rw [second_left]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv.2 z)

theorem right_closed (i j : Fin d) {v : Joint k l d} (hv : v ∈ space k l d w) :
    right i j v ∈ space k l d w := by
  constructor
  · intro y; rw [first_right]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv.1 z)
  · intro x; rw [second_right]; exact preserve i j (hv.2 x)

theorem commute (i j p q : Fin d) (v : Joint k l d) :
    left i j (right p q v) = right p q (left i j v) := by
  ext ⟨x,y⟩
  have h : first y (left i j (right p q v)) = first y (right p q (left i j v)) := by
    simp only [first_left,first_right,map_sum,map_smul]
  exact congrFun (by simpa only [read_first] using congrArg (vec k d) h :
    (fun x => left i j (right p q v) (x,y)) =
    (fun x => right p q (left i j v) (x,y))) x

abbrev Space (k l d w : ℕ) := ↥(space k l d w)

def leftOp (i j : Fin d) : Space k l d w →L[ℂ] Space k l d w :=
  ((left i j).restrict (p := space k l d w) fun _ h => left_closed i j h).toContinuousLinearMap

def rightOp (i j : Fin d) : Space k l d w →L[ℂ] Space k l d w :=
  ((right i j).restrict (p := space k l d w) fun _ h => right_closed i j h).toContinuousLinearMap

theorem independent : Independent (leftOp (d:=d) (k:=k) (l:=l) (w:=w)) rightOp := by
  intro i j p q
  apply ContinuousLinearMap.ext
  intro v
  exact Subtype.ext (commute i j p q v.val)

end FourierSchur.HaarPair

end
end

-- Transport Blocks
section

/-! Local alphabet rectangles. A parent can be split into a defining and
a dual part. Two parents therefore require at most four disjoint parts. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportBlocks
open WordCasimir WordNorm Collective TransportBracket TransportNorm TransportWords BlockWidth
open scoped Classical
variable {k d w : ℕ} {A : Type}

def localSpace (s : Finset (Fin k)) (d w : ℕ) : Submodule ℂ (V k d) where
  carrier := {v | Bound s w v}
  zero_mem' := by
    intro x
    change SiteWidth.Width w (slice s x (0 : V k d))
    rw [map_zero]
    exact width_zero
  add_mem' := by
    intro u v hu hv x
    change SiteWidth.Width w (slice s x (u+v))
    rw [map_add]
    exact (filtration s.card d w 0).add_mem (hu x) (hv x)
  smul_mem' := by
    intro a u hu x
    change SiteWidth.Width w (slice s x (a • u))
    rw [map_smul]
    exact (filtration s.card d w 0).smul_mem _ (hu x)

def familySpace (T : A → Finset (Fin k)) (d w : ℕ) : Submodule ℂ (V k d) :=
  ⨅ a, localSpace (T a) d w

theorem mem_family {T : A → Finset (Fin k)} {v : V k d} :
    v ∈ familySpace T d w ↔ ∀ a, Bound (T a) w v := Submodule.mem_iInf (fun a => localSpace (T a) d w)

def unit (s : Finset (Fin k)) (b : Bool) (i j : Fin d) : Op (V k d) :=
  if b then -units s j i else units s i j

def parts (T : A → Finset (Fin k)) (b : A → Bool) (a : A) (i j : Fin d) :=
  unit (T a) (b a) i j

def Separate (T : A → Finset (Fin k)) : Prop :=
  ∀ a c, a ≠ c → Disjoint (T a) (T c)

theorem independent {s t : Finset (Fin k)} (hst : Disjoint s t) (i j u v : Fin d) :
    Commute (units s i j) (units t u v) := by
  apply sub_eq_zero.mp
  change bracket (units s i j) (units t u v) = 0
  rw [units,units,bracket_sum_left]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [bracket_sum_right]
  refine Finset.sum_eq_zero fun c hc => ?_
  exact sub_eq_zero.mpr (site_commute (fun e : a = c => Finset.disjoint_left.mp hst ha (e.symm ▸ hc)) i j u v)

theorem laws (d : ℕ) {T : A → Finset (Fin k)} (hT : Separate T) (b : A → Bool) :
    Laws (parts (d := d) T b) := by
  constructor
  · intro a
    by_cases ha : b a = true
    · rw [show parts (d := d) T b a = dual (units (T a)) by funext i j; simp [parts,unit,dual,ha]]
      exact dual_law (units_law _)
    · rw [show parts (d := d) T b a = units (T a) by funext i j; simp [parts,unit,ha]]
      exact units_law _
  · intro a c h i j u v
    have hc := hT a c h
    unfold parts unit
    split_ifs
    · exact opposite_left (R := Op (V k d)) (opposite_right (R := Op (V k d)) (independent hc j i v u))
    · exact opposite_left (R := Op (V k d)) (independent hc j i u v)
    · exact opposite_right (R := Op (V k d)) (independent hc i j v u)
    · exact independent hc i j u v

variable {T : A → Finset (Fin k)} {b : A → Bool}

theorem preserve (hT : Separate T) {v : V k d} (hv : v ∈ familySpace T d w)
    (a : A) (i j : Fin d) : parts T b a i j v ∈ familySpace T d w := by
  have h (i j : Fin d) : units (T a) i j v ∈ familySpace T d w := by
    apply mem_family.mpr
    intro c
    have hc := mem_family.mp hv c
    by_cases e : c = a
    · subst c; exact block_collective_width hc i j
    · exact disjoint_collective_width hc (hT c a e) i j
  rw [parts,unit]
  split
  · rw [LinearMap.neg_apply]; exact (familySpace T d w).neg_mem (h j i)
  · exact h i j

theorem local_bound (s : Finset (Fin k)) (b : Bool) {v : X k d}
    (hv : ∀ i, Bound s w (v i)) :
    block k d (fun i => ∑ j, unit s b j i (v j)) ≤ ((d : ℝ)+w) * block k d v := by
  cases b
  · have he : (fun i => ∑ j, unit s false j i (v j)) = SiteNorm.op s 1 v := by
      funext i
      simp [unit,SiteNorm.op]
    rw [he,block_eq,block_eq]
    refine (SiteNorm.local_transpose s v w hv).trans ?_
    exact mul_le_mul_of_nonneg_right
      (max_le (by linarith [Nat.cast_nonneg (α := ℝ) w]) (by simp)) (Real.sqrt_nonneg _)
  · have he : (fun i => ∑ j, unit s true j i (v j)) = -SiteNorm.op s (-1) v := by
      funext i
      simp [unit,SiteNorm.op,Finset.sum_neg_distrib]
    rw [he,map_neg_eq_map,block_eq,block_eq]
    exact SiteNorm.local_direct s v w hv

variable [Fintype A]

theorem factor_sum (T : A → Finset (Fin k)) (b : A → Bool) (p : A → ℂ)
    (δ : ℂ) (v : X k d) :
    act (factor (parts T b) δ p) v =
      δ • ∑ a, p a • (fun i => ∑ j, unit (T a) (b a) j i (v j)) := by
  funext i
  simp only [act, factor, Matrix.of_apply, parts, mask, LinearMap.smul_apply, LinearMap.sum_apply,
    Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

theorem preserve_factor (hT : Separate T) (p : A → ℂ)
    (δ : ℂ) {v : X k d} (hv : ∀ i, v i ∈ familySpace T d w) (i : Fin d) :
    act (factor (parts T b) δ p) v i ∈ familySpace T d w := by
  rw [act]
  apply Submodule.sum_mem
  intro j _
  rw [factor,Matrix.of_apply,LinearMap.smul_apply]
  apply Submodule.smul_mem
  rw [mask,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro a _
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (preserve hT (hv j) _ _ _)

theorem norm_factor (P : Finset A) (hP : P.card ≤ 4) (hT : ∀ a ∉ P, T a = ∅)
    {p : A → ℂ} (hp : Signed p) (δ : ℂ) {v : X k d}
    (hv : ∀ i, v i ∈ familySpace T d w) :
    block k d (act (factor (parts T b) δ p) v) ≤
      ‖δ‖ * (4 * ((d : ℝ)+w)) * block k d v := by
  rw [factor_sum,map_smul_eq_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Finset.sum_subset (Finset.subset_univ P)]
  · refine (Finset.le_sum_of_subadditive _ (map_zero (block k d)).le
      (map_add_le_add (block k d)) _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ P, ((d : ℝ)+w) * block k d v := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [map_smul_eq_mul]
        have he : ‖p a‖ ≤ 1 := by rcases hp a with h|h|h <;> simp [h]
        refine (mul_le_of_le_one_left (apply_nonneg (block k d) _) he).trans ?_
        exact local_bound _ _ (fun i => mem_family.mp (hv i) a)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
        have h₀ := apply_nonneg (block k d) v
        gcongr
        exact_mod_cast hP
  · intro a _ ha
    have he : (fun i => ∑ j, unit (T a) (b a) j i (v j)) = 0 := by
      funext i
      cases b a <;> simp [unit,units,hT a ha]
    rw [he,smul_zero]

theorem controls (b : A → Bool) (hT : Separate T) (P : Finset A) (hP : P.card ≤ 4)
    (hs : ∀ a ∉ P, T a = ∅) (δ : ℂ) (d w K : ℕ) :
    Controls (parts T b) δ (fun _ => familySpace T d w) (block k d)
      (‖δ‖ * (4 * ((d : ℝ) + w))) K := by
  refine ⟨by positivity, phase_bound, ?_⟩
  intro p hp n hn v hv
  exact ⟨preserve_factor hT p δ hv,norm_factor P hP hs hp δ hv⟩

end FourierSchur.TransportBlocks

end
end

-- Transport Adjoint
section

/-!
# Adjoint identities on the physical word space, Lemma F.6

The adjoint relation is stated in coordinates, so no star structure on
a type of algebraic endomorphisms has to be chosen.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TransportAdjoint
open WordCasimir Collective TransportBracket TransportWords TransportBlocks Finset
open Tableaux (Word)
open scoped ComplexConjugate Classical

variable {k d : ℕ} {A J : Type}

def form (v u : V k d) := Coset.ip (vec k d v) (vec k d u)

def Adj (X Y : Module.End ℂ (V k d)) : Prop :=
  ∀ v u, form (X v) u = form v (Y u)

theorem form_add_left (v u t : V k d) : form (v + u) t = form v t + form u t := by
  simp only [form,Coset.ip,map_add,Pi.add_apply,add_mul,sum_add_distrib]

theorem form_add_right (v u t : V k d) : form t (v + u) = form t v + form t u := by
  simp only [form,Coset.ip,map_add,Pi.add_apply,mul_add,sum_add_distrib]

theorem form_smul_left (z : ℂ) (v u : V k d) : form (z • v) u = star z * form v u := by
  simp only [form,Coset.ip,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,Complex.star_def,
    mul_assoc,mul_sum]

theorem form_smul_right (z : ℂ) (v u : V k d) : form v (z • u) = z * form v u := by
  simp only [form,Coset.ip,map_smul,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem form_ket_left (x : Word k d) (u : V k d) : form (ket x) u = vec k d u x := by
  simp [form,Coset.ip,ket,vec,Finsupp.single_apply]

theorem form_ket_right (x : Word k d) (u : V k d) : form u (ket x) = conj (vec k d u x) := by
  simp [form,Coset.ip,ket,vec,Finsupp.single_apply]

theorem adj_of_ket (X Y : Module.End ℂ (V k d))
    (h : ∀ x y, conj (vec k d (X (ket x)) y) = vec k d (Y (ket y)) x) : Adj X Y := by
  intro v u
  induction v using Finsupp.induction_linear with
  | zero => simp [form,Coset.ip]
  | add v w hv hw => rw [map_add,form_add_left,form_add_left,hv,hw]
  | single x c =>
    have he : Finsupp.single x c = c • ket x := by simp [ket,Finsupp.smul_single]
    rw [he,map_smul,form_smul_left,form_smul_left]
    congr 1
    induction u using Finsupp.induction_linear with
    | zero => simp [form,Coset.ip]
    | add u w hu hw => rw [map_add,form_add_right,form_add_right,hu,hw]
    | single y b =>
      have hf : Finsupp.single y b = b • ket y := by simp [ket,Finsupp.smul_single]
      rw [hf,map_smul,form_smul_right,form_smul_right,form_ket_right,form_ket_left,h]

theorem site_adj (s : Fin k) (i j : Fin d) : Adj (site s i j) (site s j i) := by
  apply adj_of_ket
  intro x y
  rw [← site_entry,← site_entry]
  simp only [map_mul,map_prod,Matrix.one_apply,Matrix.single_apply,apply_ite conj,
    map_zero,map_one]
  congr 1
  · exact prod_congr rfl fun z _ => by simp only [eq_comm]
  · simp only [and_comm]

variable {X Y U W : Module.End ℂ (V k d)}

theorem Adj.neg (h : Adj X Y) : Adj (-X) (-Y) := by
  intro v u
  rw [LinearMap.neg_apply,LinearMap.neg_apply,← neg_one_smul ℂ (X v),← neg_one_smul ℂ (Y u),
    form_smul_left,form_smul_right,h,star_neg,star_one]

theorem Adj.scale (h : Adj X Y) (z : ℂ) : Adj (z • X) (star z • Y) := by
  intro v u
  rw [LinearMap.smul_apply,LinearMap.smul_apply,form_smul_left,form_smul_right,h]

theorem Adj.mul (h : Adj X Y) (g : Adj U W) : Adj (X * U) (W * Y) := by
  intro v u
  rw [Module.End.mul_apply,Module.End.mul_apply,h,g]

theorem adj_sum (s : Finset J) {P Q : J → Module.End ℂ (V k d)}
    (h : ∀ j ∈ s, Adj (P j) (Q j)) : Adj (∑ j ∈ s, P j) (∑ j ∈ s, Q j) := by
  intro v u
  simp only [LinearMap.sum_apply,form,Coset.ip,map_sum,Finset.sum_apply,sum_mul,mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Word k d)))]
  exact sum_congr rfl fun j hj => h j hj v u

theorem letters_adj (b : Fin k → Bool) (s : Fin k) (i j : Fin d) :
    Adj (letters b s i j) (letters b s j i) := by
  unfold letters
  split
  · exact (site_adj s j i).neg
  · exact site_adj s i j

theorem units_adj (s : Finset (Fin k)) (i j : Fin d) :
    Adj (units s i j) (units s j i) := by
  exact adj_sum s fun a _ => site_adj a i j

theorem parts_adj (T : A → Finset (Fin k)) (b : A → Bool) (s : A) (i j : Fin d) :
    Adj (parts T b s i j) (parts T b s j i) := by
  unfold parts TransportBlocks.unit
  split
  · exact (units_adj _ j i).neg
  · exact units_adj _ i j

variable [Fintype A] {E : A → Fin d → Fin d → Module.End ℂ (V k d)}

theorem mask_adj (he : ∀ s i j, Adj (E s i j) (E s j i)) {p : A → ℂ}
    (hp : Signed p) (i j : Fin d) : Adj (mask E univ p i j) (mask E univ p j i) := by
  refine adj_sum univ fun s _ => ?_
  have h : star (p s) = p s := by rcases hp s with h|h|h <;> simp [h]
  simpa only [h] using (he s j i).scale (p s)

theorem ham_adj (he : ∀ s i j, Adj (E s i j) (E s j i))
    (hi : ∀ s t, s ≠ t → Independent (E s) (E t)) {δ : ℂ} (hδ : star δ = δ)
    {p q : A → ℂ} (hp : Signed p) (hq : Signed q) (hd : ∀ s, p s * q s = 0)
    (a : Fin d → ℂ) :
    Adj (ham E δ p q a (star a)) (ham E δ p q a (star a)) := by
  let H := coupled (fun i j => a j * star (a i)) (mask E univ p) (mask E univ q)
  have h : Adj H H := by
    unfold H coupled
    conv_rhs => rw [sum_comm]
    refine adj_sum univ fun i _ => adj_sum univ fun j _ => ?_
    have h := ((mask_adj he hp i j).mul (mask_adj he hq j i)).scale (a j * star (a i))
    rw [star_mul,star_star,← (disjoint_masks hi univ p q (fun s _ => hd s) j i i j).eq] at h
    exact h
  change Adj (δ • H) (δ • H)
  simpa only [hδ] using h.scale δ

theorem parts_hermitian {T : A → Finset (Fin k)} (ht : Separate T) (b : A → Bool)
    {δ : ℂ} (hδ : star δ = δ) {p q : A → ℂ} (hp : Signed p) (hq : Signed q)
    (hd : ∀ s, p s * q s = 0) (a : Fin d → ℂ) :
    Adj (ham (parts T b) δ p q a (star a)) (ham (parts T b) δ p q a (star a)) := by
  exact ham_adj (parts_adj T b) (TransportBlocks.laws d ht b).independent hδ hp hq hd a

theorem letters_hermitian (b : Fin k → Bool) {δ : ℂ} (hδ : star δ = δ)
    {p q : Fin k → ℂ} (hp : Signed p) (hq : Signed q) (hd : ∀ s, p s * q s = 0)
    (a : Fin d → ℂ) :
    Adj (ham (letters b) δ p q a (star a)) (ham (letters b) δ p q a (star a)) := by
  exact ham_adj (letters_adj b) (TransportWords.laws d b).independent hδ hp hq hd a

theorem hermitian_sum [Fintype J] {P : J → Module.End ℂ (V k d)} (h : ∀ j, Adj (P j) (P j)) :
    Adj (∑ j, P j) (∑ j, P j) := by
  exact adj_sum univ fun j _ => h j

theorem skew (h : Adj X X) : Adj (Complex.I • X) (-(Complex.I • X)) := by
  have he := h.scale Complex.I
  rw [Complex.star_def,Complex.conj_I] at he
  have heq : (-Complex.I) • X = -(Complex.I • X) := by
    apply LinearMap.ext
    intro v
    exact neg_smul Complex.I (X v)
  rw [← heq]
  exact he

end FourierSchur.TransportAdjoint

end
end

-- Haar Sector
section

/-!
# Restriction of the collective entries to a promised word sector
The finite spectator coordinate includes any other words.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open FourierSchur.Collective FourierSchur.HaarTrace FourierSchur.WordCasimir Finset
open scoped Matrix ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {k d n w : ℕ}

def ip (x y : V k d) := Coset.ip (vec k d x) (vec k d y)

theorem site_ip (a : Fin k) (i j : Fin d) (x y : V k d) :
    ip x (site a i j y) = ip (site a j i x) y :=
  (TransportAdjoint.site_adj a j i x y).symm

theorem E_ip (i j : Fin d) (x y : V k d) :
    ip x (E k i j y) = ip (E k j i x) y :=
  (TransportAdjoint.units_adj univ j i x y).symm

/-- An isometric coordinate map into finitely many copies of a width-bounded
word representation, intertwining all collective matrix units. -/
structure Sector (k d n w : ℕ) (A : Fin d → Fin d → Op H) where
  embed : Fin n → H →ₗ[ℂ] V k d
  inner_eq : ∀ x y, inner ℂ x y = ∑ p, ip (embed p x) (embed p y)
  support : ∀ p x, CollectiveNorm.WordWidth (embed p x) w
  action : ∀ p i j x, embed p (A i j x) = E k i j (embed p x)

namespace Sector

variable {A : Fin d → Fin d → Op H} (S : Sector k d n w A)

theorem norm_sq (x : H) : ‖x‖ ^ 2 = ∑ p, (ip (S.embed p x) (S.embed p x)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), S.inner_eq]
  exact Complex.re_sum _ _

include S in
theorem faithful {x y : H} (h : ∀ p, S.embed p x = S.embed p y) : x = y := by
  have hq : ‖x-y‖ ^ 2 = 0 := by
    rw [S.norm_sq]
    simp [map_sub,h,ip,Coset.ip]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq))

include S in
theorem law : UnitsLaw A := by
  intro i j m l
  apply ContinuousLinearMap.ext
  intro x
  apply S.faithful
  intro p
  have he := DFunLike.congr_fun (units_law (I := Fin d) (univ : Finset (Fin k)) i j m l)
    (S.embed p x)
  by_cases hj : j = m <;> by_cases hl : l = i <;>
    simpa only [bracket,hj,hl,if_true,if_false,not_false_eq_true,ite_false,ite_true,
      _root_.sub_apply,mul_apply_eq_comp, _root_.zero_apply,
      map_zero,map_sub,S.action,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.zero_apply]
      using! he

include S in
theorem adjoint [CompleteSpace H] (i j : Fin d) : star (A i j) = A j i := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ ((ContinuousLinearMap.adjoint (A i j)) x) y = _
  rw [ContinuousLinearMap.adjoint_inner_left, S.inner_eq, S.inner_eq]
  simp only [S.action,E_ip]

def bundle (p : Fin n) (v : Fin d → H) : WordNorm.X k d := fun i => S.embed p (v i)

theorem energy_eq (v : Fin d → H) :
    energy v = ∑ p, (WordNorm.inner (S.bundle p v) (S.bundle p v)).re := by
  simp only [energy,S.norm_sq,WordNorm.inner,bundle,Complex.re_sum,ip]
  exact sum_comm

include S in
theorem direct : BlockBound (Matrix.of A) (d + (w:ℝ)) := by
  intro v
  rw [S.energy_eq,S.energy_eq,mul_sum]
  apply sum_le_sum
  intro p _
  have he : S.bundle p (run (Matrix.of A) v) = WordNorm.op (-1) (S.bundle p v) := by
    funext i
    simp [bundle,run,S.action,WordNorm.op]
  rw [he]
  exact CollectiveNorm.norm_direct_sq _ w (fun i => S.support p _)

include S in
theorem transposed : BlockBound (Matrix.of A)ᵀ (d + (w:ℝ)) := by
  intro v
  have he : (max ((d : ℝ) - 1) (w:ℝ))^2 ≤ ((d:ℝ) + w)^2 := by
    apply pow_le_pow_left₀ ((Nat.cast_nonneg _).trans (le_max_right _ _))
    exact max_le (by linarith [Nat.cast_nonneg (α:=ℝ) w]) (le_add_of_nonneg_left (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right he (energy_nonneg _))
  rw [S.energy_eq,S.energy_eq,mul_sum]
  apply sum_le_sum
  intro p _
  have hx : S.bundle p (run (Matrix.of A)ᵀ v) = WordNorm.op 1 (S.bundle p v) := by
    funext i
    simp [bundle,run,S.action,WordNorm.op]
  rw [hx]
  exact WordNorm.norm_transpose (CollectiveNorm.both k d) _ w (fun i => S.support p _)

include S in
theorem endpoint [CompleteSpace H] : EndBound (Matrix.of A) ((d + (w:ℝ))*k) := by
  intro v
  have he : (∑ i, ∑ j, ‖A i j v‖ ^ 2) =
      (inner ℂ v (∑ i, ∑ j, A i j (A j i v))).re := by
    rw [sum_comm]
    simp only [inner_sum,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left (A i j) (A j i v) v]
    rw [show (ContinuousLinearMap.adjoint (A i j)) = A j i from S.adjoint i j]
    rfl
  change (∑ i, ∑ j, ‖A i j v‖ ^ 2) ≤ _
  rw [he,S.inner_eq,Complex.re_sum,S.norm_sq,mul_sum]
  apply sum_le_sum
  intro p _
  have ht : S.embed p (∑ i, ∑ j, A i j (A j i v)) = trSq k d (S.embed p v) := by
    simp only [map_sum,S.action,trSq,LinearMap.sum_apply,Module.End.mul_apply]
  rw [ht]
  exact WordCasimir.trace_bound _ w (S.support p _)

end Sector
end FourierSchur.Haar

end
end

-- Haar Singleton
section

/-! # The singleton cost is at most the word length. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Haar
open FourierSchur.Collective FourierSchur.HaarTrace FourierSchur.WordCasimir Finset
open scoped Matrix ComplexConjugate

variable {s k d n w : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem IsContraction.conjugate {B : Mat s} (h : IsContraction B) :
    IsContraction (B.map star) := by
  intro v
  have hm : mix (B.map star) v = fun i => star (mix B (fun j => star (v j)) i) := by
    funext i
    simp [mix,smul_eq_mul,mul_comm]
  rw [hm]
  simpa [energy] using h (fun j => star (v j))

theorem TestBound.star [CompleteSpace H] {A : Matrix (Fin s) (Fin s) (Op H)} {R : ℝ}
    (h : TestBound A R) : TestBound (A.map star) R := by
  intro B hb
  rw [← norm_star]
  simpa only [star_sum,star_smul,Matrix.map_apply,star_star] using h _ hb.conjugate

theorem TestBound.neg {A : Matrix (Fin s) (Fin s) (Op H)} {R : ℝ}
    (h : TestBound A R) : TestBound (-A) R := by
  intro B hb
  simpa [sum_neg_distrib] using h B hb

namespace Sector
variable {A : Fin d → Fin d → Op H} (S : Sector k d n w A)

abbrev At (k d n : ℕ) := Fin n × Fin k × (Fin k → Fin d)

/-- Move a specified letter to slot value z and retain the site coordinate. -/
def slot (z i : Fin d) (v : H) (x : At k d n) :=
  vec k d (site x.2.1 z i (S.embed x.1 v)) x.2.2

theorem gram (z i j : Fin d) (v u : H) :
    inner ℂ v (A i j u) =
      ∑ x, inner ℂ (S.slot z i v x) (S.slot z j u x) := by
  rw [S.inner_eq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [S.action,Fintype.sum_prod_type]
  have he : ip (S.embed p v) (E k i j (S.embed p u)) =
      ∑ a : Fin k, ip (S.embed p v) (site a i j (S.embed p u)) := by
    simp only [ip,Coset.ip,E,units,LinearMap.sum_apply,map_sum,Finset.sum_apply,mul_sum]
    exact sum_comm
  rw [he]
  apply sum_congr rfl
  intro a _
  change ip _ _ = ∑ x, inner ℂ (vec k d (site a z i (S.embed p v)) x)
    (vec k d (site a z j (S.embed p u)) x)
  simp only [RCLike.inner_apply']
  change ip _ _ = ip (site a z i _) (site a z j _)
  rw [← site_ip,← Module.End.mul_apply,site_mul,if_pos rfl]

theorem slot_energy (z : Fin d) (v : H) :
    (∑ i, energy (S.slot z i v)) = (k:ℝ) * ‖v‖^2 := by
  have h (i : Fin d) : energy (S.slot z i v) = (inner ℂ v (A i i v)).re := by
    rw [S.gram z, Complex.re_sum]
    exact sum_congr rfl fun _ _ => norm_sq_eq_re_inner (𝕜:=ℂ) _
  simp_rw [h,← Complex.re_sum,← inner_sum]
  have ht : ∑ i, A i i v = (k:ℂ) • v := by
    apply S.faithful
    intro p
    rw [map_sum,map_smul]
    simp_rw [S.action]
    have ht := DFunLike.congr_fun
      (units_trace (I := Fin d) (univ : Finset (Fin k))) (S.embed p v)
    simpa only [LinearMap.sum_apply,card_univ,Fintype.card_fin,Module.End.natCast_apply,
      Nat.cast_smul_eq_nsmul] using! ht
  rw [ht,inner_smul_right,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

def family (z : Fin d) (e : Fin s ↪ Fin d) (v : H) (x : At k d n × Fin s) : ℂ :=
  S.slot z (e x.2) v x.1

theorem family_energy (z : Fin d) (e : Fin s ↪ Fin d) (v : H) :
    energy (S.family z e v) ≤ (k:ℝ) * ‖v‖^2 := by
  rw [← S.slot_energy z,energy,Fintype.sum_prod_type,sum_comm]
  exact embedded_sum (fun i => energy (S.slot z i v)) e (fun _ => energy_nonneg _)

def mixedFamily (z : Fin d) (e : Fin s ↪ Fin d) (v : H) (B : Mat s)
    (x : At k d n × Fin s) : ℂ := mix B (fun j => S.slot z (e j) v x.1) x.2

theorem mixed_energy (z : Fin d) (e : Fin s ↪ Fin d) (v : H) {B : Mat s}
    (hb : IsContraction B) :
    energy (S.mixedFamily z e v B) ≤ (k:ℝ) * ‖v‖^2 := by
  apply le_trans _ (S.family_energy z e v)
  conv_lhs => rw [energy,Fintype.sum_prod_type]
  conv_rhs => rw [energy,Fintype.sum_prod_type]
  exact sum_le_sum fun x _ => hb (fun j => S.slot z (e j) v x)

theorem test_inner (z : Fin d) (e f : Fin s ↪ Fin d) (u v : H) (B : Mat s) :
    inner ℂ u ((∑ i, ∑ j, B i j • A (e i) (f j)) v) =
      ∑ x, inner ℂ (S.family z e u x) (S.mixedFamily z f v B x) := by
  simp only [_root_.sum_apply, _root_.smul_apply, inner_sum, inner_smul_right]
  simp_rw [S.gram z, mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [family,mixedFamily,mix,inner_sum,inner_smul_right]

include S in
theorem test (e f : Fin s ↪ Fin d) [NeZero d] :
    TestBound ((Matrix.of A).submatrix e f) k := by
  intro B hb
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let u := (∑ i, ∑ j, B i j • A (e i) (f j)) v
  have h : ‖inner ℂ u u‖^2 ≤ (k * ‖u‖^2) * (k * ‖v‖^2) := by
    rw [show inner ℂ u u = _ from S.test_inner 0 e f u v B]
    apply (inner_sum_bound _ _).trans
    exact mul_le_mul (S.family_energy _ _ _) (S.mixed_energy _ _ _ hb)
      (energy_nonneg _) (by positivity)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  change ‖u‖ ≤ _
  by_cases hu : u = 0
  · rw [hu,norm_zero]; positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hu))
  calc
    _ = (‖u‖^2)^2 := by ring
    _ ≤ _ := h
    _ = _ := by ring

end Sector
end FourierSchur.Haar

namespace FourierSchur.Haar
open FourierSchur.Collective FourierSchur.HaarTrace FourierSchur.HaarOrder Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {s b k n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable [NeZero s] {r : ℝ} {A : Fin (2*s) → Fin (2*s) → Op H}

def wordMatrix (a : Bool) (A : Fin (2*s) → Fin (2*s) → Op H) :=
  (Matrix.of (oriented a A))ᵀ

theorem Sector.full (S : Sector k (2*s) n s A) (hr : 1 ≤ r) (hk : (k:ℝ) ≤ s*r)
    (a : Bool) :
    let M := wordMatrix a A
    Mᴴ = M ∧ BlockBound M (3*s) ∧ EndBound M (r*(3*s)^2) ∧
    ∀ (e f : Fin s ↪ Fin (2*s)), TestBound (M.submatrix e f) (3*s*r) := by
  have ht : ((2*s:ℕ):ℝ) + s = 3*s := by push_cast; ring
  have he : (((2*s:ℕ):ℝ)+s)*k ≤ r*(3*s)^2 := by
    rw [ht]
    calc
      _ ≤ (3*(s:ℝ))*(s*r) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ r*(s:ℝ)^2 by positivity]
  have hl : (k:ℝ) ≤ 3*s*r := hk.trans (by nlinarith [show 0 ≤ (s:ℝ)*r by positivity])
  cases a
  · change ((Matrix.of A)ᵀ)ᴴ = _ ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · apply Matrix.ext
      intro i j
      exact S.adjoint i j
    · rw [← ht]
      exact S.transposed
    · intro v
      apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
      rw [sum_comm]
      exact S.endpoint v
    · intro e f B hb
      have hm : ((Matrix.of A)ᵀ).submatrix e f =
          ((Matrix.of A).submatrix e f).map star := by
        apply Matrix.ext
        intro i j
        exact (S.adjoint _ _).symm
      change ‖∑ i, ∑ j, B i j • (((Matrix.of A)ᵀ).submatrix e f) i j‖ ≤ _
      rw [hm]
      exact ((S.test e f).star _ hb).trans hl
  · have hm : wordMatrix true A = -(Matrix.of A) := by
      apply Matrix.ext
      intro i j
      rfl
    dsimp only
    rw [hm]
    refine ⟨?_,?_,?_,?_⟩
    · rw [Matrix.conjTranspose_neg]
      congr 1
      apply Matrix.ext
      intro i j
      exact S.adjoint _ _
    · intro v
      rw [← ht]
      simpa [energy,run,sum_neg_distrib] using S.direct v
    · intro v
      apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
      simpa using S.endpoint v
    · intro e f B hb
      exact ((S.test e f).neg _ hb).trans hl

variable {W D : Type*} [DecidableEq W] [DecidableEq D]

def setEmbedding (ι : D × Fin s ↪ Fin (2*s)) (a : D) : Fin s ↪ Fin (2*s) :=
  ⟨fun i => ι (a,i), fun _ _ h => congrArg Prod.snd (ι.injective h)⟩

omit [DecidableEq W] [DecidableEq D] in
theorem sector_inputs (ι : D × Fin s ↪ Fin (2*s)) (t : W → Bool)
    {A : W → Fin (2*s) → Fin (2*s) → Op H} {K N : W → ℕ}
    (S : ∀ w, Sector (K w) (2*s) (N w) s (A w))
    (hr : 1 ≤ r) (hk : ∀ w, (K w:ℝ) ≤ s*r) :
    InputBounds (letters ι t A) r := by
  intro w a c
  obtain ⟨hm,hb,he,ht⟩ := (S w).full hr (hk w) (t w)
  have hd := hb
  have hf := he
  rw [← hm] at hd hf
  let e := setEmbedding ι a
  let f := setEmbedding ι c
  exact ⟨compress_block hb e f,compress_block hd f e,
    compress_end he e f,compress_end hf f e,ht e f⟩

/-- The data estimate of Appendix H.2 for collective units on isometric
width-bounded word sectors. The independent words carry the defining or
dual orientation, with any fixed set transitions. -/
theorem word_moment [Nontrivial H] (ι : D × Fin s ↪ Fin (2*s)) (t : W → Bool)
    {A : W → Fin (2*s) → Fin (2*s) → Op H} {K N : W → ℕ}
    (S : ∀ w, Sector (K w) (2*s) (N w) s (A w))
    (hc : ∀ u v, u ≠ v → Independent (A u) (A v))
    (hr : 1 ≤ r) (hk : ∀ w, (K w:ℝ) ≤ s*r) (hb : 0 < b) (hbs : b ≤ s)
    (w : Fin b → W) (l h : Fin b → D) :
    ∃ c : Perm b → Op H,
      (∀ i j, moment (fun a x y => (r:ℂ)⁻¹ •
          letters ι t A (w a) (l a) (h a) x y) i j = Moments.permutationExpansion c i j) ∧
      ∀ π, ‖c π‖ * r^(distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b :=
  data_moment hr (letters_law ι t A (fun u => (S u).law) hc)
    (sector_inputs ι t S hr hk) hb hbs w l h

end FourierSchur.Haar

end
end

-- Haar Joint
section

/-! # Appendix H.2 for the actual pair of occupied words. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair
open Tableaux WordCasimir Collective Finset HaarTrace
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {d k l w s b : ℕ}

def firstMap (p : Fin (Fintype.card (Word l d))) : Space k l d w →ₗ[ℂ] V k d :=
  (first ((Fintype.equivFin _).symm p)).comp (space k l d w).subtype

def secondMap (p : Fin (Fintype.card (Word k d))) : Space k l d w →ₗ[ℂ] V l d :=
  (second ((Fintype.equivFin _).symm p)).comp (space k l d w).subtype

theorem first_ip (u v : Space k l d w) :
    inner ℂ u v = ∑ p, Haar.ip (firstMap p u) (firstMap p v) := by
  have h := (Fintype.equivFin (Word l d)).symm.sum_comp
    (fun y => Haar.ip (first y u.val) (first y v.val))
  apply Eq.trans _ h.symm
  change inner ℂ u.val v.val = _
  simp only [PiLp.inner_apply,RCLike.inner_apply',Fintype.sum_prod_type,
    Haar.ip,Coset.ip,read_first]
  exact sum_comm

theorem second_ip (u v : Space k l d w) :
    inner ℂ u v = ∑ p, Haar.ip (secondMap p u) (secondMap p v) := by
  have h := (Fintype.equivFin (Word k d)).symm.sum_comp
    (fun x => Haar.ip (second x u.val) (second x v.val))
  apply Eq.trans _ h.symm
  change inner ℂ u.val v.val = _
  simp only [PiLp.inner_apply,RCLike.inner_apply',Fintype.sum_prod_type,
    Haar.ip,Coset.ip,read_second]

def firstSector (k l d w : ℕ) : Haar.Sector (H:=Space k l d w) k d (Fintype.card (Word l d)) w
    (leftOp (k:=k) (l:=l) (d:=d) (w:=w)) where
  embed := firstMap
  inner_eq := first_ip
  support p v := v.property.1 ((Fintype.equivFin _).symm p)
  action p i j v := first_left i j v.val ((Fintype.equivFin _).symm p)

def secondSector (k l d w : ℕ) : Haar.Sector (H:=Space k l d w) l d (Fintype.card (Word k d)) w
    (rightOp (k:=k) (l:=l) (d:=d) (w:=w)) where
  embed := secondMap
  inner_eq := second_ip
  support p v := v.property.2 ((Fintype.equivFin _).symm p)
  action p i j v := second_right i j v.val ((Fintype.equivFin _).symm p)

def ops (k l d w : ℕ) : Bool → Fin d → Fin d → Op (Space k l d w)
  | false => leftOp
  | true => rightOp

def length (k l : ℕ) : Bool → ℕ
  | false => k
  | true => l

def sectors (k l d w : ℕ) : ∀ a : Bool,
    Haar.Sector (length k l a) d (Fintype.card (Word (length l k a) d)) w (ops k l d w a)
  | false => firstSector k l d w
  | true => secondSector k l d w

theorem different (a c : Bool) (h : a ≠ c) :
    Independent (ops k l d w a) (ops k l d w c) := by
  cases a <;> cases c
  · exact False.elim (h rfl)
  · exact independent
  · exact fun i j p q => (independent p q i j).symm
  · exact False.elim (h rfl)

/-- False is the first word and true the second. The second may
have the contragredient orientation for a contraction interaction. -/
def scaled (k l s : ℕ) (r : ℝ) (dualSecond : Bool)
    (which : Fin b → Bool) (lo hi : Fin b → Fin 2) :
    Haar.Factors b s (Op (Space k l (2*s) s)) :=
  fun a x y => (r:ℂ)⁻¹ • Haar.letters finProdFinEquiv.toEmbedding
    (fun z => z && dualSecond) (ops k l (2*s) s) (which a) (lo a) (hi a) x y

/-- The complete Haar data estimate. The sole size restrictions are
1 ≤ b ≤ s, r ≥ 1 and both occupied lengths ≤ sr. Both word widths
are restricted in the definition of the Hilbert space. -/
theorem collective_moment [NeZero s] (r : ℝ) (hr : 1 ≤ r) (hk : (k:ℝ) ≤ s*r)
    (hl : (l:ℝ) ≤ s*r) (hb : 0 < b) (hbs : b ≤ s)
    (dualSecond : Bool) (which : Fin b → Bool) (lo hi : Fin b → Fin 2) :
    ∃ c : Haar.Perm b → Op (Space k l (2*s) s),
      (∀ i j, Haar.moment (scaled k l s r dualSecond which lo hi) i j =
        Moments.permutationExpansion c i j) ∧
      ∀ π, ‖c π‖ * r^(HaarOrder.distance π) ≤ (6*b*(1+2*(b:ℝ)^2))^b := by
  cases subsingleton_or_nontrivial (Space k l (2*s) s) with
  | inl h =>
    refine ⟨0, fun _ _ => Subsingleton.elim _ _, fun π => ?_⟩
    have hz : ‖(0 : Op (Space k l (2*s) s))‖ = 0 := by exact @norm_zero (Op (Space k l (2*s) s)) _
    rw [Pi.zero_apply,hz,zero_mul]
    positivity
  | inr h =>
    exact Haar.word_moment (finProdFinEquiv (m:=2) (n:=s)).toEmbedding
      (fun z => z && dualSecond) (sectors k l (2*s) s) different hr
      (fun a => by cases a; exact hk; exact hl) hb hbs which lo hi

attribute [local instance] Haar.compact_group Haar.groupMeasurable Haar.groupBorel Haar.probability

theorem empty_moment [NeZero s] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : Haar.Factors 0 s (Op H))
    (i j : Haar.Word 0 s) :
    Haar.moment T i j = Moments.permutationExpansion (fun _ => (1 : Op H)) i j := by
  rw [show j = i ∘ (1 : Haar.Perm 0).symm from Subsingleton.elim _ _]
  rw [Moments.isolate _ _ _ (Function.injective_of_subsingleton _)]
  simp [Haar.moment,Haar.ordered]

theorem prefactor (b : ℕ) (hb : 0 < b) :
    (6*b*(1+2*(b:ℝ)^2))^b ≤ (3*b:ℝ)^(3*b) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have h : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hb)
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0:ℝ) ≤ b)]

/-- Both equations in (H.2) with the same coefficients, including the
zero-factor convention, and C = 3 for the bound before adding auxiliaries. -/
theorem data_estimate [NeZero s] (r : ℝ) (hr : 1 ≤ r) (hk : (k:ℝ) ≤ s*r)
    (hl : (l:ℝ) ≤ s*r) (hbs : b ≤ s)
    (dualSecond : Bool) (which : Fin b → Bool) (lo hi : Fin b → Fin 2) :
    let M := Haar.moment (scaled k l s r dualSecond which lo hi)
    let u := Haar.testWord (Haar.testSets b s)
    ∃ c : Haar.Perm b → Op (Space k l (2*s) s),
      (∀ i j, M i j = Moments.permutationExpansion c i j) ∧
      (∀ π : Haar.Perm b, (∑ z, M (u z) (u z ∘ π.symm)) = ((s/b)^b) • c π) ∧
      ∀ π, ‖c π‖ * r^(HaarOrder.distance π) ≤ (3*b:ℝ)^(3*b) := by
  intro M u
  suffices h : ∃ c : Haar.Perm b → Op (Space k l (2*s) s),
      (∀ i j, M i j = Moments.permutationExpansion c i j) ∧
      ∀ π, ‖c π‖ * r^(HaarOrder.distance π) ≤ (3*b:ℝ)^(3*b) by
    obtain ⟨c,hm,hc⟩ := h
    refine ⟨c,hm,fun π => ?_,hc⟩
    simp_rw [hm]
    simpa only [Fintype.card_fin] using! Moments.isolate_average c π (Haar.testSets b s)
  by_cases hb : b = 0
  · subst b
    refine ⟨fun _ => 1, empty_moment _, fun π => ?_⟩
    simp only [HaarOrder.distance,Fintype.card_fin,Nat.zero_sub,mul_zero,pow_zero,mul_one]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  obtain ⟨c,hm,hc⟩ := collective_moment r hr hk hl (Nat.pos_of_ne_zero hb) hbs
    dualSecond which lo hi
  exact ⟨c,hm,fun π => (hc π).trans (prefactor b (Nat.pos_of_ne_zero hb))⟩

end FourierSchur.HaarPair

end
end

-- Haar Inputs
section

/-! # The two concrete moment kernels in the initial trace estimate. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarLoops
open Haar HaarOrder HaarQuadrature HaarPair Finset
open scoped Classical Matrix.Norms.L2Operator
variable {b c g r k l : ℕ}

abbrev States (k l g r : ℕ) := Space k l (2*(g*r)) (g*r)

def lettersOf (z : Labels b c g r) : Word b (g*r) :=
  fun i => finProdFinEquiv (z.1 (.inl i),z.2 (.inl i))

variable [NeZero g] [NeZero r]

def dataKernel (k l : ℕ) (dual : Bool) (which : Fin b → Bool)
    (lo hi : Fin b → Fin 2) (i o : Labels b c g r) : HaarTrace.Op (States k l g r) :=
  moment (scaled k l (g*r) r dual which lo hi) (lettersOf i) (lettersOf o)

/-- The disjoint alphabet coordinates of the data moment are exactly the
two scalar pairings of group and position. -/
theorem data_kernel (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r) (hb : b ≤ g*r)
    (dual : Bool) (which : Fin b → Bool) (lo hi : Fin b → Fin 2) :
    ∃ C : Perm b → HaarTrace.Op (States k l g r),
      (∀ π, ‖C π‖ * (r:ℝ)^(distance π) ≤ (3*b:ℝ)^(3*b)) ∧
      ∀ i o : Labels b c g r,
        dataKernel k l dual which lo hi i o = ∑ π, dataTerm π (C π) i o := by
  obtain ⟨C,hm,_,hc⟩ := data_estimate (r:ℝ) (by exact_mod_cast (NeZero.one_le : 1 ≤ r))
    (k:=k) (l:=l) (by exact_mod_cast hk) (by exact_mod_cast hl) hb dual which lo hi
  refine ⟨C,hc,fun i o => ?_⟩
  rw [dataKernel,hm,Moments.permutationExpansion]
  apply sum_congr rfl
  intro π _
  simp only [lettersOf,dataTerm,dataMatch,finProdFinEquiv.injective.eq_iff]
  congr 1

abbrev Mode (g r : ℕ) := Bool × Fin g × (Fin r × Fin r)
abbrev Joint (g r : ℕ) := FockFields.States Unit (Mode g r)

def ground (g r : ℕ) : Joint g r := ((),0)

def vacuum (g r : ℕ) : Fock.Op (Joint g r) :=
  Oscillator.vacuum (Mode g r × Bool) (fun _ => True)

def extract (U : Fock.Op (Joint g r)) : ℂ :=
  Fock.act U (Fock.basis (ground g r)) (ground g r)

omit [NeZero g] [NeZero r] in
theorem extract_vacuum (a : ℂ) : extract (a • vacuum g r) = a := by
  simp only [extract,vacuum,ground,Fock.act_smul,Oscillator.vacuum_basis]
  simp [Fock.basis]

def auxKernel (q t a idle : Fin c → Bool) (i o : Labels b c g r) : ℂ :=
  extract (vacuum g r * HaarQuadrature.padded r q t a idle
    (fun u => o.1 (.inr u)) (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u)) * vacuum g r)

def select (t a idle : Fin c → Bool) (ν : Perm c) (w : ℂ) : ℂ :=
  if ∀ i, idle i = false → a i = a (ν i) ∧ t i ≠ t (ν i) then w else 0

omit [NeZero g] [NeZero r] in
theorem select_entry (t a idle : Fin c → Bool) (ν : Perm c) (w : ℂ) (i o : Labels b c g r) :
    (if ∀ j, o.1 (.inr j) = o.1 (.inr (ν j)) ∧ i.2 (.inr j) = o.2 (.inr (ν j)) then
      if ∀ j, idle j = false → a j = a (ν j) ∧ t j ≠ t (ν j) then w else 0 else 0) =
    auxTerm ν (select t a idle ν w) i o := by
  simp only [auxTerm,auxMatch,select]
  congr 1

omit [NeZero g] in
theorem aux_kernel (q t a idle : Fin c → Bool) :
    ∃ j, j ≤ c.factorial ∧ ∃ ν : Fin j → Perm c, ∃ w : Fin j → ℂ,
      (∀ z, ‖w z‖ * (r:ℝ)^(distance (ν z)) ≤ 1) ∧
      ∀ i o : Labels b c g r, auxKernel q t a idle i o = ∑ z, auxTerm (ν z) (w z) i o := by
  obtain ⟨j,hj,ν,w,hw,hm⟩ := padded_matching (X:=Unit) (G:=Fin g) (P:=Fin r)
    (fun _ => True) (NeZero.pos r) q t a idle
  refine ⟨j,hj,ν,fun z => select t a idle (ν z) (w z),?_,?_⟩
  · intro z
    dsimp only [select]
    split
    · exact hw z
    · simp
  · intro i o
    have h := hm (fun u => o.1 (.inr u)) (fun u => i.2 (.inr u)) (fun u => o.2 (.inr u))
    dsimp only at h
    unfold auxKernel vacuum
    rw [h]
    rw [show ∀ s : ℂ, extract (s • Oscillator.vacuum (Mode g r × Bool) (fun _ : Unit => True)) = s
      from fun s => extract_vacuum (g:=g) (r:=r) s]
    exact sum_congr rfl fun z _ => select_entry t a idle (ν z) (w z) i o

end FourierSchur.HaarLoops

end
end

-- Haar Moving
section

/-! # Changing alphabet basis at each pulse without changing the generator -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPulse
open Haar HaarTrace Collective Finset
open scoped Matrix

variable {s : ℕ} {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

def moved (U : Group s) (A : Fin s → Fin s → E) (i j : Fin s) : E :=
  conjugateBlock U (fun x y => A y x) j i

theorem moved_law (U : Group s) {A : Fin s → Fin s → E} (h : UnitsLaw A) :
    UnitsLaw (moved U A) := by
  let S : Data Unit Unit s E := fun _ _ _ i j => A j i
  have hs : DataLaw S := by
    intro w v a b c d i j k l
    simp only [S,Subsingleton.elim w v,Subsingleton.elim c b,Subsingleton.elim a d,
      true_and]
    have hp := h j i l k
    rw [bracket] at hp
    rw [sub_eq_iff_eq_add.mp hp]
    abel
  intro i j k l
  have he := hs.rotate U () () () () () () j i l k
  simp only [rotateData,S,true_and] at he
  rw [bracket,moved,moved,moved,moved,he]
  abel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : Type*} [Ring R] [Algebra ℂ R]

def pullback (U : Group s) (Z : Fin s → Fin s → R) (i j : Fin s) : R :=
  ∑ x, ∑ y, (star (U.val x i) * U.val y j) • Z x y

theorem moving_generator (U : Group s) (A : Fin s → Fin s → Op H)
    (φ : Op H →ₐ[ℂ] R) (Z : Fin s → Fin s → R) :
    J (fun i j => φ (moved U A i j)) Z = J (fun i j => φ (A i j)) (pullback U Z) := by
  simp only [J,moved,conjugateBlock,pullback,map_sum,map_smul,smul_sum,sum_mul,mul_sum,
    smul_mul_assoc,mul_smul_comm]
  calc
    _ = ∑ x, ∑ y, ∑ j, ∑ i, (star (U.val x i) * U.val y j) • (φ (A i j) * Z x y) := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      rw [mul_smul,smul_comm]
    _ = _ := by
      conv_lhs =>
        enter [2,x,2,y]
        rw [sum_comm]
      conv_lhs =>
        enter [2,x]
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      conv_lhs =>
        enter [2,x]
        rw [sum_comm]
      rw [sum_comm]

end FourierSchur.HaarPulse

end
end

-- Haar Word Change
section

/-! # The physical letter-basis change and the collective generators -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HaarPair
open Tableaux WordCasimir SlotBlocks HighestWeight Finset Matrix
open scoped ComplexConjugate
variable {d k l w : ℕ}

def changeWord (k : ℕ) (U : Mat d) : Module.End ℂ (V k d) :=
  (vec k d).symm.toLinearMap.comp ((tensor k U).comp (vec k d).toLinearMap)

theorem read_change (U : Mat d) (v : V k d) :
    vec k d (changeWord k U v) = tensor k U (vec k d v) := by
  simp [changeWord]

theorem change_preserve (U : Mat d) {v : V k d} (h : v ∈ TransportWords.filtration k d w 0) :
    changeWord k U v ∈ TransportWords.filtration k d w 0 := by
  rintro ⟨s,G,P⟩ hs
  change component d P (vec k d (changeWord k U v)) G = 0
  have hv : component d P (vec k d v) = 0 := funext fun H => h ⟨s,H,P⟩ hs
  rw [read_change,components,hv,map_zero]
  rfl

theorem change_inner (U : Mat d) (u v : V k d) :
    Haar.ip (changeWord k U u) v = Haar.ip u (changeWord k Uᴴ v) := by
  simp only [Haar.ip,Coset.ip,read_change,tensor_eq,powerMatrix_adjoint,
    Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,
    starRingEnd_apply,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem change_unitary (U : Mat d) (h : Uᴴ * U = 1) (u v : V k d) :
    Haar.ip (changeWord k U u) (changeWord k U v) = Haar.ip u v := by
  rw [change_inner,Haar.ip,Haar.ip,read_change,read_change,← tensor_mul,h,tensor_one]

theorem change_collective (U : Mat d) (h : U * Uᴴ = 1) (i j : Fin d) (v : V k d) :
    E k i j (changeWord k U v) =
      ∑ a, ∑ b, (Uᴴ a i * U j b) • changeWord k U (E k a b v) := by
  apply (vec k d).injective
  apply Canonical.schur_bijective.1
  funext x
  obtain ⟨s,G,P⟩ := x
  change component d P (vec k d _) G = component d P (vec k d _) G
  rw [intertwine,read_change,components,← Module.End.mul_apply,Casimir.left_move s U Uᴴ h]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Module.End.mul_apply,map_sum,map_smul,
    read_change,components,intertwine]

def changeLeft (U : Mat d) : Module.End ℂ (Joint k l d) where
  toFun v := WithLp.toLp 2 (fun p => vec k d (changeWord k U (first p.2 v)) p.1)
  map_add' u v := by ext p; simp
  map_smul' a v := by ext p; simp

def changeRight (U : Mat d) : Module.End ℂ (Joint k l d) where
  toFun v := WithLp.toLp 2 (fun p => vec l d (changeWord l U (second p.1 v)) p.2)
  map_add' u v := by ext p; simp
  map_smul' a v := by ext p; simp

theorem first_changeLeft (U : Mat d) (v : Joint k l d) (y : Word l d) :
    first y (changeLeft U v) = changeWord k U (first y v) := by
  apply (vec k d).injective
  rw [read_first]
  rfl

theorem second_changeRight (U : Mat d) (v : Joint k l d) (x : Word k d) :
    second x (changeRight U v) = changeWord l U (second x v) := by
  apply (vec l d).injective
  rw [read_second]
  rfl

theorem first_changeRight (U : Mat d) (v : Joint k l d) (y : Word l d) :
    first y (changeRight U v) = ∑ z, powerMatrix l U y z • first z v := by
  apply (vec k d).injective
  funext x
  rw [read_first]
  change vec l d (changeWord l U (second x v)) y = _
  simp only [read_change,read_second,tensor_eq,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read_first]

theorem second_changeLeft (U : Mat d) (v : Joint k l d) (x : Word k d) :
    second x (changeLeft U v) = ∑ z, powerMatrix k U x z • second z v := by
  apply (vec l d).injective
  funext y
  rw [read_second]
  change vec k d (changeWord k U (first y v)) x = _
  simp only [read_change,read_first,tensor_eq,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,read_second]

theorem changeLeft_closed (U : Mat d) {v : Joint k l d} (hv : v ∈ space k l d w) :
    changeLeft U v ∈ space k l d w := by
  constructor
  · intro y; rw [first_changeLeft]; exact change_preserve U (hv.1 y)
  · intro x; rw [second_changeLeft]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv.2 z)

theorem changeRight_closed (U : Mat d) {v : Joint k l d} (hv : v ∈ space k l d w) :
    changeRight U v ∈ space k l d w := by
  constructor
  · intro y; rw [first_changeRight]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv.1 z)
  · intro x; rw [second_changeRight]; exact change_preserve U (hv.2 x)

end FourierSchur.HaarPair

end
end
