import FourierSchur.Hecke.Prefix

-- Pieri Extension
section

/-! Extension of the one-letter intertwining equation to the matrix monoid.
For the dual letter we move the transpose to the input, avoiding inverses.
Both sides become polynomial after clearing the determinant twist. -/
set_option autoImplicit false
open scoped Classical Matrix Matrix.Norms.L2Operator
open Matrix
noncomputable section
namespace FourierSchur.PieriExtension
open Tableaux Casimir HighestWeight IntegralWeight PieriLetter LetterAction
variable {d k m : ℕ} {s : Shape k} {t : Shape m}

theorem analytic_entry (G H : SSYT s d) (M : Mat d) :
    AnalyticAt ℂ (fun U : Mat d => matrix s U H G) M := by
  obtain ⟨P⟩ := YoungIrrep.nonempty_syt s
  simp_rw [← inner_entry _ G H P]
  simp only [Coset.ip, SlotBlocks.tensor, Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum,
    Matrix.of_apply, Branching.tensorPower]
  refine Finset.analyticAt_fun_sum _ fun x _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_sum _ fun y _ => AnalyticAt.mul ?_ analyticAt_const
  exact Finset.analyticAt_fun_prod _ fun i _ => UnitaryDensity.entry_analytic _ _ M

theorem analytic_det (n : ℕ) (M : Mat d) :
    AnalyticAt ℂ (fun U : Mat d => U.det ^ n) M := by
  refine AnalyticAt.pow (f := fun U : Mat d => U.det) ?_ n
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ => UnitaryDensity.entry_analytic _ _ M

theorem analytic_action {v : Mat d → Space s d} {M : Mat d} (hv : AnalyticAt ℂ v M) :
    AnalyticAt ℂ (fun U => monoidRep s d U (v U)) M := by
  apply analyticAt_pi_iff.mpr
  intro G
  change AnalyticAt ℂ (fun U => (matrix s U *ᵥ v U) G) M
  simp only [Matrix.mulVec_apply_eq_sum]
  exact Finset.analyticAt_fun_sum _ fun H _ =>
    (analytic_entry H G M).mul (analyticAt_pi_iff.mp hv H)

theorem analytic_rotate {v : Mat d → Fin d → Space s d} {M : Mat d} (hv : AnalyticAt ℂ v M) :
    AnalyticAt ℂ (fun U => rotate U (v U)) M := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact analytic_action (analyticAt_pi_iff.mp hv i)

theorem analytic_mix {A : Mat d → Mat d} (M : Mat d)
    (h : ∀ i j, AnalyticAt ℂ (fun U => A U i j) M) (v : Fin d → Space s d) :
    AnalyticAt ℂ (fun U => mix (A U) v) M := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact Finset.analyticAt_fun_sum _ fun j _ => (h i j).smul analyticAt_const

def domain (z : ℤ) (M : Mat d) (v : Fin d → Space s d) :=
  rotate M (if z = 1 then mix M v else v)

def codomain (z : ℤ) (M : Mat d) (v : Fin d → Space s d) :=
  if z = 1 then v else mix Mᵀ v

theorem domain_unitary (z : ℤ) (U : UGroup d) (v : Fin d → Space s d) :
    mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val (codomain z U.val v)) =
      domain z U.val v := by
  unfold domain codomain
  split
  · rw [rotate_mix]
  · rw [rotate_mix,mix_mul, ← transpose_mul, show U.val * U.valᴴ = 1 from U.property.2,
      transpose_one, mix_one]

theorem analytic_domain (z : ℤ) (M : Mat d) (v : Fin d → Space s d) :
    AnalyticAt ℂ (fun U => domain z U v) M := by
  unfold domain
  by_cases h : z = 1
  · simp only [if_pos h]
    exact analytic_rotate (analytic_mix (A := id) M
      (fun i j => UnitaryDensity.entry_analytic i j M) v)
  · simp only [if_neg h]
    exact analytic_rotate analyticAt_const

theorem analytic_codomain (z : ℤ) (M : Mat d) (v : Fin d → Space s d) :
    AnalyticAt ℂ (fun U => codomain z U v) M := by
  unfold codomain
  by_cases h : z = 1
  · simp only [if_pos h]
    exact analyticAt_const
  · simp only [if_neg h]
    exact analytic_mix (A := fun U => Uᵀ) M
      (fun i j => UnitaryDensity.entry_analytic j i M) v

theorem extension (z : ℤ) (n : ℕ) (F : (Fin d → Space s d) →ₗ[ℂ] Space t d)
    (hf : ∀ (U : UGroup d) v, F (mix (if z = 1 then U.val else U.valᴴᵀ) (rotate U.val v)) =
      U.val.det ^ (-(n : ℤ)) • monoidRep t d U.val (F v))
    (M : Mat d) (v : Fin d → Space s d) :
    M.det ^ n • F (domain z M v) = monoidRep t d M (F (codomain z M v)) := by
  let p := fun N : Mat d => N.det ^ n • F (domain z N v)
  let q := fun N : Mat d => monoidRep t d N (F (codomain z N v))
  have hp (N : Mat d) : AnalyticAt ℂ p N :=
    (analytic_det n N).smul ((F.toContinuousLinearMap.analyticAt _).comp (analytic_domain z N v))
  have hq (N : Mat d) : AnalyticAt ℂ q N :=
    analytic_action ((F.toContinuousLinearMap.analyticAt _).comp (analytic_codomain z N v))
  have hu (U : UGroup d) : p U.val = q U.val := by
    unfold p q
    rw [← domain_unitary, hf, zpow_neg, zpow_natCast, smul_inv_smul₀
      (pow_ne_zero n (IntegralWeight.det_ne_zero U))]
  funext G
  have he := UnitaryDensity.unitary_uniqueness (fun N : Mat d => p N G - q N G)
    (fun N _ => (analyticAt_pi_iff.mp (hp N) G).sub (analyticAt_pi_iff.mp (hq N) G))
    (fun U => sub_eq_zero.mpr (congrFun (hu U) G))
  exact sub_eq_zero.mp (congrFun he M)

end FourierSchur.PieriExtension

end
end

-- Path Marginals
section

/-! # Both prefix marginals of the paired-word encoding

The matrix entries of the pullback are computed as traces of cross
densities of encoded columns. The suffix is traced out before the
projection. The chosen word is specified by a Boolean.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PathMarginals
open Tableaux HeckeTensor HeckeCharacter HeckeEncoding HeckePrefix PrefixContents Matrix
open ResidualTrace (select)
open ResidualLaw (Supported weights)
open HighestWeight (shapeWeight)

variable {k d n : ℕ} {t : ℝ} {s : Shape k}

theorem transpose_tensor (t : ℝ) (k d u : ℕ) :
    (family t k d u)ᵀ = family t k d u := by
  apply Eq.trans _ (family_star t k d u)
  ext x y
  by_cases h : u+1 < k
  · simp [family,h,Hecke.tensor_apply,Hecke.diagonal,Pi.single_apply,apply_ite star]
  · simp [family,h, Matrix.one_apply, apply_ite star]

theorem transpose_blocks (t : ℝ) (k u : ℕ) :
    (fun r => (HeckeForm.family t k u r)ᵀ) = HeckeForm.family t k u := by
  funext r
  by_cases h : u+1 < k
  · ext i j
    simp only [HeckeForm.family,dif_pos h,Matrix.transpose_apply]
    exact congrArg Complex.ofReal (HeckeForm.symmetric _ _ _ _ _ _)
  · simp [HeckeForm.family,h]

theorem transpose_lift (d : ℕ) (ht : 0 < t) (A : Blocks k) :
    (lift k d t A)ᵀ = lift k d t (fun r => (A r)ᵀ) := by
  have hA : A ∈ Algebra.adjoin ℂ (Set.range (HeckeForm.family t k)) :=
    HeckeUnits.generated ht k ▸ Algebra.mem_top
  induction hA using Algebra.adjoin_induction with
  | mem B h =>
    obtain ⟨i,rfl⟩ := h
    rw [transpose_blocks,lift_generator _ _ ht,transpose_tensor]
  | algebraMap r =>
    have h : (fun s => ((algebraMap ℂ (Blocks k) r) s)ᵀ) =
        algebraMap ℂ (Blocks k) r := by
      funext s
      rw [Algebra.algebraMap_eq_smul_one]
      simp
    rw [h, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp
  | add a b _ _ ha hb =>
    rw [map_add,transpose_add,ha,hb,← map_add]
    congr 1
  | mul a b _ _ ha hb =>
    rw [map_mul,transpose_mul,ha,hb,← map_mul]
    congr 1
    funext s
    rw [Pi.mul_apply,Pi.mul_apply,transpose_mul]

theorem transpose_unit (d : ℕ) (ht : 0 < t) (P Q : SYT s) :
    (lift k d t (unit P Q))ᵀ = lift k d t (unit Q P) := by
  rw [transpose_lift d ht]
  congr 1
  funext r
  by_cases h : r = s
  · subst r
    rw [unit_self,unit_self,Matrix.transpose_single]
  · rw [unit_other P Q h,unit_other Q P h,transpose_zero]

/-- Reshape the actual isometry column as a matrix with one word per index. -/
def amplitude (t : ℝ) (p : Labels k d) : Mat k d :=
  Matrix.of fun x y => W (realization k d) t (principal t d) (x,y) p

def scale (t : ℝ) (p : Labels k d) : ℂ :=
  (Real.sqrt (Z p.1.val (principal t d)) : ℂ)⁻¹

theorem amplitude_eq (t : ℝ) (p : Labels k d) :
    amplitude t p = scale t p •
      (lift k d t (unit p.2.1 p.2.2) * half k (principal t d)) := rfl

def turn (b : Bool) (p : Labels k d) : Labels k d :=
  if b then ⟨p.1,p.2.2,p.2.1⟩ else p

theorem turn_injective (b : Bool) : Function.Injective (turn (k:=k) (d:=d) b) := by
  have hi : Function.Involutive (turn (k:=k) (d:=d) b) := by
    intro p
    cases b <;> rfl
  exact hi.injective

theorem transpose_amplitude (ht : 0 < t) (p : Labels k d) :
    (amplitude t p)ᵀ = amplitude t (turn true p) := by
  rw [amplitude_eq,amplitude_eq,transpose_smul,transpose_mul,
    transpose_unit d ht,half,D,diagonal_transpose]
  exact congrArg (scale t p • ·)
    (D_commute ht (fun i => (principal t d i:ℂ)) (unit p.2.2 p.2.1)).eq

def side (b : Bool) (M : Mat k d) : Mat k d := if b then Mᵀ else M

theorem side_amplitude (ht : 0 < t) (b : Bool) (p : Labels k d) :
    side b (amplitude t p) = amplitude t (turn b p) := by
  cases b
  · rfl
  · exact transpose_amplitude ht p

def cross (t : ℝ) (p r : Labels k d) : Mat k d := amplitude t p * (amplitude t r)ᴴ

theorem cross_trace (ht : 0 < t) (p r : Labels k d) :
    (cross t p r).trace = if p = r then 1 else 0 := by
  rw [cross, Matrix.trace_mul_comm, ← Hecke.vec_inner]
  have h := congrArg (fun M => M r p) (principal_iso (realization k d) ht)
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  simpa only [Matrix.conjTranspose_apply, Hecke.vec, amplitude,Matrix.of_apply,Prod.mk.eta,
    eq_comm] using h

theorem cross_mem (ht : 0 < t) (p r : Labels k d) :
    ∃ A : Blocks k, cross t p r = D k (powers t) * lift k d t A := by
  refine ⟨scale t p • star (scale t r) • (unit p.2.1 p.2.2 * unit r.2.2 r.2.1), ?_⟩
  have he : (fun i => (principal t d i:ℂ)^2) = (powers t : Fin d → ℂ) := by
    funext i
    simp only [principal,powers,Complex.ofReal_pow]
    exact pow_right_comm _ _ _
  rw [cross,amplitude_eq,amplitude_eq,conjTranspose_smul,conjTranspose_mul,unit_star d ht,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (half _ _),
    half_square,he, ← Matrix.mul_assoc,(D_commute ht _ _).symm.eq, Matrix.mul_assoc,
    map_smul,map_smul,map_mul,Matrix.mul_smul,Matrix.mul_smul]

def chosen (p : Labels k d) : HeckeUnits.Path k := ⟨p.1.val,p.2.1⟩

theorem cross_owns (_ht : 0 < t) (p r : Labels k d) :
    Owns t (chosen p) (cross t p r) := by
  intro i
  rw [cross,← Matrix.mul_assoc,amplitude_eq,Matrix.mul_smul,← Matrix.mul_assoc,
    J, ← map_mul, J_unit,map_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    smul_comm (scale t p), Matrix.smul_mul]
  rfl

def prefixPath (k n : ℕ) (b : Bool) (p : Labels (k+n) d) :=
  initial k n (chosen (turn b p))

theorem prefix_height (k n : ℕ) (b : Bool) (p : Labels (k+n) d) :
    height (prefixPath k n b p).1 ≤ d :=
  (height_initial _ _ _).trans (turn b p).1.property

def marginal (k n : ℕ) (t : ℝ) (b : Bool) (p r : Labels (k+n) d) : Mat k d :=
  traceSuffix k n (side b (amplitude t p) * (side b (amplitude t r))ᴴ)

theorem marginal_trace (ht : 0 < t) (k n : ℕ) (b : Bool) (p r : Labels (k+n) d) :
    (marginal k n t b p r).trace = if p = r then 1 else 0 := by
  rw [marginal, traceSuffix_trace,side_amplitude ht,side_amplitude ht,
    ← cross, cross_trace ht]
  simp only [(turn_injective b).eq_iff]

theorem marginal_supported (ht : 0 < t) (k n : ℕ) (b : Bool) (p r : Labels (k+n) d) :
    Supported t (shapeWeight (prefixPath k n b p).1 d) (weights (t⁻¹^2) d)
      (marginal k n t b p r) := by
  rw [marginal,side_amplitude ht,side_amplitude ht,← cross]
  let l := shapeWeight (prefixPath k n b p).1 d
  have h := ((cross_owns ht (turn b p) (turn b r)).initial ht k n).selected ht
  obtain ⟨A,hA⟩ := cross_mem ht (turn b p) (turn b r)
  obtain ⟨B,hB⟩ := traceSuffix_mem (d:=d) ht k n A
  rw [hA,hB] at h ⊢
  refine ⟨select k l * B, ?_, ?_⟩
  · rw [map_mul, ← Matrix.mul_assoc, (D_commute ht _ (select k l)).eq, Matrix.mul_assoc]
    exact h.symm
  · rw [map_mul, ← Matrix.mul_assoc, (ResidualTrace.select_idem t k l).eq]

end FourierSchur.PathMarginals

end
end
