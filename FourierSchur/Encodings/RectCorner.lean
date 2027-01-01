import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.Foundations.GateBounds
import Mathlib.Logic.Equiv.Fintype
import FourierSchur.Foundations.Encodings
import FourierSchur.RepresentationTheory.BottomSwap
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.Hecke.InitialState
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.SchurTransform.LabelConversion

-- Rect Corner
section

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
    (M * family 1 k d i.val) x y = M x (y ∘ Equiv.swap i j) := by
  apply star_injective
  rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul,family_star]
  exact congrFun (family_one d h (fun z => star (M x z))) y

theorem right (d : ℕ) (π : Perm k) :
    ∃ A : Blocks k, ∀ (M : Mat k d) (x y : Word k d),
      (M * lift k d 1 A) x y = M x (y ∘ π) := by
  refine Orthogonality.TypeA.adjacent_induction (fun π : Perm k =>
    ∃ A : Blocks k, ∀ (M : Mat k d) (x y : Word k d),
      (M * lift k d 1 A) x y = M x (y ∘ π)) ?_ ?_ π
  · refine ⟨1, fun M x y => ?_⟩
    rw [map_one,Matrix.mul_one]
    rfl
  · intro i j h g hg
    obtain ⟨A,hA⟩ := hg
    refine ⟨A * HeckeForm.family 1 k i.val, fun M x y => ?_⟩
    rw [map_mul,lift_generator _ _ one_pos,← Matrix.mul_assoc,swap _ h,hA]
    rfl

theorem ordinary (k d : ℕ) : D k (powers (d:=d) 1) = 1 := by
  ext x y
  simp [D,powers,Hecke.weight,Matrix.diagonal_apply,Matrix.one_apply]

theorem restrict_path (d : ℕ) (S T : SYT s) (P : SYT r) (hp : HeckeUniform.Starts S P)
    (A : Blocks (k+n)) :
    ∃ B : Blocks k,
      traceSuffix k n (lift (k+n) d 1 (unit S T * A)) =
        lift k d 1 (unit P P * B) := by
  have ho : PrefixContents.Owns 1 ⟨s,S⟩ (lift (k+n) d 1 (unit S T * A)) := by
    intro i
    rw [PrefixContents.J,← map_mul,← mul_assoc,PrefixContents.J_unit,smul_mul_assoc,map_smul]
  have he := (ho.initial one_pos k n).self one_pos
  unfold HeckeUniform.Starts at hp
  rw [hp] at he
  obtain ⟨B,hB⟩ := traceSuffix_mem (d:=d) one_pos k n (unit S T * A)
  rw [ordinary,ordinary,Matrix.one_mul,Matrix.one_mul] at hB
  refine ⟨B,?_⟩
  rw [map_mul (lift k d 1),← hB]
  exact he.symm

theorem faithful {A B : Blocks k} (he : lift k d 1 A = lift k d 1 B)
    (hd : height r ≤ d) (P Q : SYT r) : A r P Q = B r P Q := by
  have h := congrArg (fun M : Mat k d => lift k d 1 (unit P P) * M * lift k d 1 (unit Q Q)) he
  simp only [← map_mul,HeckeInitial.sandwich,map_smul] at h
  exact smul_left_injective ℂ (HeckeCharacter.unit_ne_zero one_pos P Q hd) h

def RightAlt (C : SYT r) (M : Mat k d) : Prop :=
  ∀ i j : Fin k, i.val+1 = j.val → col (C.val.symm i) = col (C.val.symm j) →
    ∀ x y, M x (y ∘ Equiv.swap i j) = -M x y

def Unique (C : SYT r) : Prop :=
  ∀ b : SYT r → ℂ, (∀ i j : Fin k, i.val+1 = j.val → col (C.val.symm i) = col (C.val.symm j) →
    ∀ U, (∑ T, b T * (generator r i j T U:ℂ)) = -b U) →
    ∀ U, U ≠ C → b U = 0

theorem select (hd : height r ≤ d) (P C : SYT r) (B : Blocks k)
    (hc : Unique C) (ha : RightAlt C (lift k d 1 (unit P P * B))) :
    lift k d 1 (unit P P * B) = B r P C • lift k d 1 (unit P C) := by
  have hrow : ∀ U, U ≠ C → (unit P P * B) r P U = 0 := by
    apply hc
    intro i j hij hm U
    have he : lift k d 1 ((unit P P * B) * HeckeForm.family 1 k i.val) =
        lift k d 1 (-(unit P P * B)) := by
      rw [map_mul,lift_generator _ _ one_pos,map_neg]
      ext x y
      rw [swap _ hij]
      exact ha i j hij hm x y
    have hf := faithful he hd P U
    rw [Pi.mul_apply,Matrix.mul_apply,Pi.neg_apply,Matrix.neg_apply] at hf
    simpa only [HeckeForm.family_entry 1 _ _ hij,HeckeForm.gen_at_one] using hf
  have he : unit P P * B = B r P C • unit P C := by
    funext a
    by_cases ha : a = r
    · subst a
      ext T U
      by_cases ht : T = P
      · subst T
        by_cases hu : U = C
        · subst U
          simp [unit_self]
        · rw [hrow U hu]
          simp [unit_self,Ne.symm hu]
      · simp [unit_self,Ne.symm ht,Matrix.mul_apply]
    · simp [unit_other _ _ ha]
  rw [he,map_smul]

theorem corner (hd : height r ≤ d) (S T : SYT s) (P C : SYT r)
    (hp : HeckeUniform.Starts S P) (hc : Unique C)
    (π : Perm (k+n)) (M : Mat k d) (a : ℂ)
    (he : ∀ x y, M x y = a * ∑ z : Word n d,
      lift (k+n) d 1 (unit S T) (Fin.append x z) ((Fin.append y z) ∘ π))
    (ha : RightAlt C M) :
    ∃ b : ℂ, M = b • lift k d 1 (unit P C) := by
  obtain ⟨A,hA⟩ := right d π
  obtain ⟨B,hB⟩ := restrict_path d S T P hp A
  have hm : M = lift k d 1 (unit P P * (a • B)) := by
    rw [mul_smul_comm, map_smul, ← hB, map_mul]
    ext x y
    rw [he, Matrix.smul_apply, smul_eq_mul, HeckeInitialTrace.traceSuffix_apply]
    simp only [hA]
  rw [hm] at ha ⊢
  exact ⟨_, select hd P C _ hc ha⟩

theorem only_highest (T : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (hf : full (cols T hv) (rows T hd)) (G : SSYT r d) :
    G = HighestWeight.highest r hd := by
  apply Subtype.ext
  funext c
  let i := T.val c
  choose u hu using (fun a : Fin d => hf.2 (cols T hv i,a))
  have h₁ (a : Fin d) : col (T.val.symm (u a)) = col (T.val.symm i) :=
    Fin.ext (congrArg (fun p : Fin v × Fin d => p.1.val) (hu a))
  have h₂ (a : Fin d) : (row (T.val.symm (u a))).val = a.val :=
    congrArg (fun p : Fin v × Fin d => p.2.val) (hu a)
  have hm : StrictMono (fun a => G.val (T.val.symm (u a))) := by
    intro a b hab
    apply G.property.2 _ _ ((h₁ a).trans (h₁ b).symm)
    rw [Fin.lt_def,h₂,h₂]
    exact hab
  have he : u (rows T hd i) = i := hf.1 (hu (rows T hd i))
  have h := congrFun hm.eq_id (rows T hd i)
  change G.val (T.val.symm (u (rows T hd i))) = rows T hd i at h
  rw [he] at h
  simp only [rows,Function.comp_apply,i,Equiv.symm_apply_apply] at h
  exact h

theorem rectangle_unit (T S : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (hf : full (cols T hv) (rows T hd)) (x y : Word k d) :
    lift k d 1 (unit S T) x y = schur S hd x * star (schur T hd y) := by
  rw [show lift k d 1 (unit S T) x y = _ from
    HeckeBase.lift_at_one (realization k d) S T x y]
  rw [Finset.sum_eq_single (HighestWeight.highest r hd)]
  · rfl
  · intro G _ hG
    exact (hG (only_highest T hd hv hf G)).elim
  · simp

end FourierSchur.RectCorner

/-! # Lemma 5.2. Reordering the rectangular signed word and fixing the phase -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped Classical
namespace FourierSchur.RectTrace
open Tableaux RectSpec HeckeTensor HeckeCharacter HeckeEncoding Matrix
variable {k n d v : ℕ} {r : Shape k}

theorem reorder {m : Word k v} {f : Word k d → ℂ} (π : Perm k)
    (ha : alt (m ∘ π) f) : alt m (fun z => f (z ∘ π)) := by
  intro g hg z
  let u := π⁻¹ * g * π
  have hu (x : Word k d) : (x ∘ π) ∘ u = (x ∘ g) ∘ π := by
    funext i
    simp [u]
  have hm : (m ∘ π) ∘ u = m ∘ π := by
    funext i
    simpa [u] using congrFun hg (π i)
  have hs : sign u = sign g := by
    unfold sign u
    rw [map_mul,map_mul,map_inv,mul_comm _ (Equiv.Perm.sign π),← mul_assoc,mul_inv_cancel,one_mul]
  change f ((z ∘ g) ∘ π) = sign g * f (z ∘ π)
  rw [← hu,ha _ hm,hs]

theorem real (m : Word k v) (a x : Word k d) : star (signed m a x) = signed m a x := by
  unfold signed
  rw [star_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  split <;> simp [sign]

theorem positive (m : Word k v) : 0 < Fintype.card (Stab m) :=
  Fintype.card_pos_iff.mpr ⟨⟨1,rfl⟩⟩

theorem factor_pos (m : Word k v) (u : Word n v) : 0 < factor m u := by
  have h := positive m
  have j := positive u
  unfold factor
  positivity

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
    ∑ x, ‖schur S hd x‖^2 = 1 := by
  apply Complex.ofReal_injective
  have h := Canonical.orthonormal (d:=d) ⟨r,HighestWeight.highest r hd,S⟩
    ⟨r,HighestWeight.highest r hd,S⟩
  simpa only [schur,Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_one,if_true] using h

def W1 (P Q : SYT r) (hd : height r ≤ d) : Mat k d :=
  Matrix.of fun x y => W (realization k d) 1 (principal 1 d) (x,y) ⟨⟨r,hd⟩,P,Q⟩

theorem W1_formula (P Q : SYT r) (hd : height r ≤ d) (x y : Word k d) :
    W1 P Q hd x y =
      (∑ G : SSYT r d, Canonical.basis ⟨r,G,P⟩ x * star (Canonical.basis ⟨r,G,Q⟩ y)) /
        (Real.sqrt (Fintype.card (SSYT r d)) : ℂ) :=
  HeckeBase.W_at_one (realization k d) ⟨⟨r,hd⟩,P,Q⟩ x y

theorem W1_unit (P Q : SYT r) (hd : height r ≤ d) (x y : Word k d) :
    W1 P Q hd x y = lift k d 1 (unit P Q) x y / (Real.sqrt (Fintype.card (SSYT r d)) : ℂ) := by
  rw [W1_formula, show lift k d 1 (unit P Q) x y = _ from
    HeckeBase.lift_at_one (realization k d) P Q x y]

theorem W1_norm (P Q : SYT r) (hd : height r ≤ d) :
    ∑ x, ∑ y, ‖W1 P Q hd x y‖^2 = 1 := by
  let p : Labels k d := ⟨⟨r,hd⟩,P,Q⟩
  have h := congrArg (fun M : Matrix (Labels k d) (Labels k d) ℂ => M p p)
    (principal_iso (realization k d) one_pos)
  apply Complex.ofReal_injective
  simpa only [p,W1,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply,if_true,Complex.star_def,Complex.conj_mul',Complex.ofReal_sum,
    Complex.ofReal_pow,Complex.ofReal_one,Fintype.sum_prod_type] using h

theorem dim_pos (r : Shape k) (hd : height r ≤ d) :
    0 < Real.sqrt (Fintype.card (SSYT r d)) := by
  have h : 0 < Fintype.card (SSYT r d) :=
    Fintype.card_pos_iff.mpr ⟨HighestWeight.highest r hd⟩
  positivity

theorem W1_pos (P Q : SYT r) (hd : height r ≤ d)
    (hp : ∃ a : ℝ, 0 < a ∧ schur P hd (rows P hd) = (a:ℂ))
    (hq : ∃ b : ℝ, 0 < b ∧ schur Q hd (rows Q hd) = (b:ℂ))
    (hz : ∀ G : SSYT r d, G ≠ HighestWeight.highest r hd →
      Canonical.basis ⟨r,G,P⟩ (rows P hd) = 0) :
    ∃ z : ℝ, 0 < z ∧ W1 P Q hd (rows P hd) (rows Q hd) = (z:ℂ) := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hq
  let t := Real.sqrt (Fintype.card (SSYT r d))
  refine ⟨a*b/t, div_pos (mul_pos ha hb) (dim_pos _ hd), ?_⟩
  rw [W1_formula,Finset.sum_eq_single (HighestWeight.highest r hd)]
  · unfold schur at ea eb
    rw [ea,eb]
    simp [t]
  · intro G _ hG
    rw [hz G hG,zero_mul]
  · simp

theorem fix_phase (P Q : SYT r) (hd : height r ≤ d) (M : Mat k d)
    (h : ∃ b : ℂ, M = b • lift k d 1 (unit P Q))
    (hn : ∑ x, ∑ y, ‖M x y‖^2 = 1)
    (hp : ∃ z : ℝ, 0 < z ∧ M (rows P hd) (rows Q hd) = (z:ℂ))
    (hq : ∃ z : ℝ, 0 < z ∧ W1 P Q hd (rows P hd) (rows Q hd) = (z:ℂ)) :
    M = W1 P Q hd := by
  obtain ⟨b,hb⟩ := h
  let t := Real.sqrt (Fintype.card (SSYT r d))
  let c := b*(t:ℂ)
  have ht : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dim_pos r hd).ne'
  have hc (x y) : M x y = c * W1 P Q hd x y := by
    rw [hb,W1_unit,Matrix.smul_apply,smul_eq_mul]
    change _ = b*(t:ℂ)*(_ / (t:ℂ))
    field_simp
  have hu : ‖c‖^2 = 1 := by
    simp only [hc,norm_mul,mul_pow,← Finset.mul_sum,W1_norm,mul_one] at hn
    exact hn
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨z,hz,ez⟩ := hq
  have ec : c = ((a/z:ℝ):ℂ) := by
    rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr hz.ne'),← ez,← hc,ea]
  rw [ec,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos ha hz)] at hu
  have hu' : a/z = 1 := by nlinarith [div_pos ha hz]
  ext x y
  rw [hc,ec,hu',Complex.ofReal_one,one_mul]

end FourierSchur.RectTrace

end
end

-- Rect Det
section

/-! Lemma 5.2. An adjacent pair in a column acts by minus one on
every Schur basis word with this standard-tableau index. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RectDet
open Tableaux SlotBlocks
variable {k d : ℕ} {r : Shape k} {i j : Fin k}

theorem basis_lift (G : SSYT r d) (P : SYT r) :
    Canonical.basis ⟨r,G,P⟩ = liftBlock G (YoungIrrep.e P) := by
  apply (S k d).injective
  rw [apply_lift]
  funext l
  rcases l with ⟨a,H,Q⟩
  change Canonical.transform (Canonical.basis ⟨r,G,P⟩) ⟨a,H,Q⟩ = _
  rw [Canonical.decode]
  by_cases ha : a = r
  · subst a
    by_cases hG : H = G <;> simp [injectBlock,oneBlock,hG,YoungIrrep.e]
  · have hn : (⟨a,H,Q⟩ : SchurLabel k d) ≠ ⟨r,G,P⟩ :=
      fun he => ha (congrArg Sigma.fst he)
    simp [injectBlock,oneBlock,hn,ha]

theorem vertical (T : SYT r) (h : i.val + 1 = j.val)
    (hc : col (T.val.symm i) = col (T.val.symm j)) :
    ¬ CanSwap T i j ∧ axial T i j = -1 := by
  have hr : row (T.val.symm i) < row (T.val.symm j) := by
    by_contra! hl
    have hj := T.property.monotone (show T.val.symm j ≤ T.val.symm i from ⟨hl,hc.ge⟩)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hj
    omega
  have hb : ¬ CanSwap T i j := by
    rw [canSwap_iff T h,not_not]
    exact ⟨hr.le,hc.le⟩
  exact ⟨hb,((blocked_axial T h hb).resolve_left (fun he => hr.ne he.1)).2⟩

theorem vertical_action (T : SYT r) (h : i.val + 1 = j.val)
    (hc : col (T.val.symm i) = col (T.val.symm j)) :
    Y r (Equiv.swap i j) (YoungIrrep.e T) = -YoungIrrep.e T := by
  obtain ⟨hb,ha⟩ := vertical T h hc
  funext U
  rw [YoungIrrep.adjacent_action _ h]
  by_cases hu : U = T <;> simp [YoungIrrep.e,generator_blocked T h hb,ha,hu]

theorem adjacent (G : SSYT r d) (T : SYT r) (h : i.val + 1 = j.val)
    (hc : col (T.val.symm i) = col (T.val.symm j)) (x : Word k d) :
    Canonical.basis ⟨r,G,T⟩ (x ∘ Equiv.swap i j) = -Canonical.basis ⟨r,G,T⟩ x := by
  have he := lift_slots G (Equiv.swap i j) (YoungIrrep.e T)
  rw [vertical_action T h hc,map_neg] at he
  rw [basis_lift]
  exact congrFun he.symm x

end FourierSchur.RectDet

namespace FourierSchur.RectDet
open Tableaux RectSpec
variable {k n d v : ℕ} {r : Shape k}

theorem promote (m : Word k v) (f : Word k d → ℂ) (hm : Monotone m)
    (ha : ∀ i j : Fin k, i.val+1 = j.val → m i = m j → ∀ z,
      f (z ∘ Equiv.swap i j) = -f z) :
    alt m f := by
  intro g hg
  have hi : m ∘ (g⁻¹ : Perm k) = m := by
    funext i
    exact (congrFun hg (g⁻¹ i)).symm.trans (congrArg m (g.apply_symm_apply i))
  refine Stabilizer.generated m hm (fun a => ∀ z, f (z ∘ a) = sign a * f z) ?_ ?_ g hi
  · intro z
    change f z = sign (1 : Perm k) * f z
    simp [sign]
  · intro i j hj he a h z
    have ne : i ≠ j := by omega
    change f ((z ∘ Equiv.swap i j) ∘ a) = _
    rw [h,ha i j hj he]
    simp [sign,Equiv.Perm.sign_swap ne]

theorem alternating (T : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (hm : Monotone (cols T hv)) : alt (cols T hv) (schur T hd) := by
  apply promote _ _ hm
  intro i j h he x
  exact adjacent (HighestWeight.highest r hd) T h (Fin.ext (congrArg (@Fin.val v) he)) x

theorem append_swap (x : Word k d) (z : Word n d) (i j : Fin n) :
    Fin.append x z ∘ Equiv.swap (Fin.natAdd k i) (Fin.natAdd k j) =
      Fin.append x (z ∘ Equiv.swap i j) := by
  funext a
  obtain ⟨b|b,rfl⟩ := finSumFinEquiv.surjective a
  · have h (p : Fin n) : Fin.castAdd n b ≠ Fin.natAdd k p := by
      intro hx
      have hh := congrArg Fin.val hx
      change b.val = k+p.val at hh
      omega
    change Fin.append x z (Equiv.swap _ _ (Fin.castAdd n b)) = Fin.append _ _ (Fin.castAdd n b)
    rw [Equiv.swap_apply_of_ne_of_ne (h i) (h j), Fin.append_left, Fin.append_left]
  · change Fin.append x z (Equiv.swap (Fin.natAdd k i) (Fin.natAdd k j) (Fin.natAdd k b)) =
      Fin.append _ _ (Fin.natAdd k b)
    have h (p q : Fin n) : Fin.natAdd k p = Fin.natAdd k q ↔ p = q :=
      ⟨fun hx => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (k+n)) hx)),congrArg _⟩
    rw [Fin.append_right]
    simp only [Function.comp_apply,Equiv.swap_apply_def,h]
    split_ifs <;> exact Fin.append_right _ _ _

theorem tail_alt (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (L : Layout n P hd hv) (x : Word k d) :
    alt (suffix (k:=k) (n:=n) (cols L.S L.wr))
      (fun z => schur L.S L.hr (Fin.append x z)) := by
  apply promote _ _ L.sm
  intro i j h he z
  rw [← append_swap]
  exact adjacent (HighestWeight.highest L.R L.hr) L.S
    (by simp; omega : (Fin.natAdd k i).val+1 = (Fin.natAdd k j).val)
    (Fin.ext (congrArg (@Fin.val v) he)) _

theorem injective {m : Word k v} {f : Word k d → ℂ} (h : alt m f)
    {x : Word k d} (hx : f x ≠ 0) : Function.Injective (fun i => (m i,x i)) := by
  intro i j he
  by_contra ne
  have hm : m i = m j := congrArg Prod.fst he
  have hw : x i = x j := congrArg Prod.snd he
  have hm' : m ∘ Equiv.swap i j = m := by simpa using stabilizes_swap hm
  have hw' : x ∘ Equiv.swap i j = x := by simpa using stabilizes_swap hw
  have hh := h (Equiv.swap i j) hm' x
  rw [hw'] at hh
  have hs : sign (Equiv.swap i j) = -1 := by simp [sign,Equiv.Perm.sign_swap ne]
  rw [hs,neg_one_mul] at hh
  exact hx (CharZero.neg_eq_self_iff.mp hh.symm)

theorem unique_perm {m : Word k v} {a : Word k d} (hf : full m a)
    {g h : Stab m} (he : a ∘ g.val = a ∘ h.val) : g = h := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact hf.1 (Prod.ext ((congrFun g.property i).trans (congrFun h.property i).symm)
    (congrFun he i))

theorem signed_on {m : Word k v} {a : Word k d} (hf : full m a) (g : Stab m) :
    signed m a (a ∘ g.val) = sign g.val := by
  rw [signed,Finset.sum_eq_single g]
  · exact if_pos rfl
  · intro h _ hn
    exact if_neg (fun he => hn (unique_perm hf he).symm)
  · simp

theorem source {m : Word k v} {a x : Word k d} (hf : full m a)
    (hx : Function.Injective (fun i => (m i,x i))) :
    ∃ g : Stab m, x = a ∘ g.val := by
  let e := Equiv.ofBijective (fun i => (m i,a i)) hf
  let p := fun i => e.symm (m i,x i)
  have hp : Function.Injective p := e.symm.injective.comp hx
  let g := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
  have he (i : Fin k) : (m (g i),a (g i)) = (m i,x i) := e.apply_symm_apply _
  exact ⟨⟨g,funext fun i => congrArg Prod.fst (he i)⟩,
    funext fun i => (congrArg Prod.snd (he i)).symm⟩

theorem formula {m : Word k v} {a : Word k d} (hf : full m a)
    {f : Word k d → ℂ} (ha : alt m f) (x : Word k d) :
    f x = f a * signed m a x := by
  by_cases h : ∃ g : Stab m, x = a ∘ g.val
  · obtain ⟨g,rfl⟩ := h
    rw [signed_on hf,ha g.val g.property,mul_comm]
  have hz : f x = 0 := by
    by_contra he
    exact h (source hf (injective ha he))
  have hs : signed m a x = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    exact if_neg (fun he => h ⟨g,he⟩)
  rw [hz,hs,mul_zero]

theorem determinant (T : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (hf : full (cols T hv) (rows T hd)) (hm : Monotone (cols T hv)) (x : Word k d) :
    schur T hd x = schur T hd (rows T hd) * signed (cols T hv) (rows T hd) x :=
  formula hf (alternating T hd hv hm) x

end FourierSchur.RectDet

end
end

-- Rect Hodge Fiber
section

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

theorem fills_iff : fills m u y z ↔ Function.Bijective (pairs m u y z) := by
  let e := (finSumFinEquiv : Fin k ⊕ Fin n ≃ Fin (k+n))
  have he : pairs m u y z =
      (fun i => (Fin.append m u i,Fin.append y z i)) ∘ e := by
    funext i
    cases i with
    | inl i =>
      change (m i,y i) = (Fin.append m u (Fin.castAdd n i),Fin.append y z (Fin.castAdd n i))
      rw [Fin.append_left,Fin.append_left]
    | inr j =>
      change (u j,z j) = (Fin.append m u (Fin.natAdd k j),Fin.append y z (Fin.natAdd k j))
      rw [Fin.append_right,Fin.append_right]
  rw [he]
  exact (Function.Bijective.of_comp_iff _ e.bijective).symm

theorem flip (h : fills m u y z) : fills u m z y := by
  rw [fills_iff]
  have he : pairs u m z y = pairs m u y z ∘ Equiv.sumComm (Fin n) (Fin k) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact (fills_iff.mp h).comp (Equiv.sumComm _ _).bijective

theorem collision_free (h : fills m u y z) :
    Function.Injective (fun i => (u i,z i)) := by
  intro i j he
  exact Sum.inr.inj ((fills_iff.mp h).1 (show pairs m u y z (.inr i) = pairs m u y z (.inr j)
    from he))

/-- Within each column the specified suffix occupies distinct rows.
Extend the prescribed bijection between occupied rows to a row permutation. -/
theorem complete (hf : fills m u a b) (hz : Function.Injective (fun j => (u j,z j))) :
    ∃ x, fills m u x z := by
  have restrict (g : Word n d) (hg : Function.Injective (fun j => (u j,g j))) (s : Fin v) :
      Function.Injective (fun j : {i // u i = s} => g j.val) := by
    intro i j e
    exact Subtype.ext (hg (Prod.ext (i.property.trans j.property.symm) e))
  have ex (s : Fin v) : ∃ φ : Perm d, ∀ j : {i // u i = s}, φ (b j.val) = z j.val :=
    Equiv.Perm.exists_extending_pair _ _ (restrict b (collision_free hf) s) (restrict z hz s)
  choose φ hφ using ex
  let x : Word k d := fun i => φ (m i) (a i)
  refine ⟨x, fills_iff.mpr ?_⟩
  have he : pairs m u x z = (Equiv.prodCongrRight φ) ∘ pairs m u a b := by
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact Prod.ext rfl (hφ (u j) ⟨j,rfl⟩).symm
  rw [he]
  exact (Equiv.prodCongrRight φ).bijective.comp (fills_iff.mp hf)

theorem orbit (h : fills m u y z) (h' : fills m u y z') :
    ∃ p : Stab u, z ∘ p.val = z' := by
  have ex (i : Fin n) : ∃ j, (u j,z j) = (u i,z' i) := by
    obtain ⟨j|j,hj⟩ := (fills_iff.mp h).2 (u i,z' i)
    · have e : (Sum.inl j : Fin k ⊕ Fin n) = .inr i := (fills_iff.mp h').1 hj
      cases e
    · exact ⟨j,hj⟩
  choose p hp using ex
  have hx : Function.Injective p := by
    intro i j e
    exact collision_free h' ((hp i).symm.trans ((congrArg (fun r => (u r,z r)) e).trans (hp j)))
  let q : Perm n := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hx)
  exact ⟨⟨q,funext fun i => congrArg Prod.fst (hp i)⟩,funext fun i => congrArg Prod.snd (hp i)⟩

theorem orbit_free (h : fills m u y z) : Function.Injective (fun p : Stab u => z ∘ p.val) := by
  intro p q e
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact collision_free h (Prod.ext ((congrFun p.property i).trans (congrFun q.property i).symm)
    (congrFun e i))

theorem shifted (h : fills m u y z) (p : Stab u) : fills m u y (z ∘ p.val) := by
  rw [fills_iff]
  have he : pairs m u y (z ∘ p.val) = pairs m u y z ∘
      (Equiv.sumCongr (Equiv.refl (Fin k)) p.val) := by
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact Prod.ext (congrFun p.property j).symm rfl
  rw [he]
  exact (fills_iff.mp h).comp (Equiv.sumCongr _ _).bijective

theorem sum_fiber (h : fills m u y z) {R : Type*} [AddCommMonoid R]
    (F : Word n d → R) (hF : ∀ w, ¬ fills m u y w → F w = 0) :
    ∑ w, F w = ∑ p : Stab u, F (z ∘ p.val) := by
  symm
  refine Fintype.sum_of_injective _ (orbit_free h) _ _ ?_ (fun _ => rfl)
  exact fun w hw => hF w fun h' => hw (orbit h h')

end FourierSchur.RectHodge

end
end

-- Rect Layout Base
section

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

theorem loc_inj (hd : height r ≤ d) (hv : width r ≤ v) : Function.Injective (loc hd hv) := by
  intro x y he
  exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun z => z.1.val) he))
    (Fin.ext (congrArg (fun z => z.2.val) he)))

theorem loc_mono (hd : height r ≤ d) (hv : width r ≤ v) : StrictMono (loc hd hv) := by
  intro x y h
  exact lt_of_le_not_ge ⟨h.le.1,h.le.2⟩ (fun he => h.not_ge ⟨he.1,he.2⟩)

theorem loc_strict (hd : height r ≤ d) (hv : width r ≤ v) {x y : Cell r}
    (h : loc hd hv x < loc hd hv y) : x < y := by
  exact lt_of_le_not_ge ⟨h.le.1,h.le.2⟩ (fun he => h.not_ge ⟨he.1,he.2⟩)

theorem card_cells (r : Shape k) : Fintype.card (Cell r) = k := by
  exact (Fintype.card_coe r.val).trans r.property.1

theorem fits (hd : height r ≤ d) (hv : width r ≤ v) : k ≤ d*v := by
  simpa only [card_cells,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective _ (loc_inj hd hv)

def included (hd : height r ≤ d) (hv : width r ≤ v) : Finset (Fin d × Fin v) :=
  univ.image (loc hd hv)

theorem included_card (hd : height r ≤ d) (hv : width r ≤ v) :
    (included hd hv).card = k := by
  rw [included,card_image_of_injective _ (loc_inj hd hv),card_univ,card_cells]

theorem included_mem (hd : height r ≤ d) (hv : width r ≤ v) (z : Fin d × Fin v) :
    z ∈ included hd hv ↔ ∃ x : Cell r, loc hd hv x = z := by simp [included]

theorem included_lower (hd : height r ≤ d) (hv : width r ≤ v) (x y : Fin d × Fin v)
    (h : x ≤ y) (hy : y ∈ included hd hv) : x ∈ included hd hv := by
  obtain ⟨z,rfl⟩ := (included_mem hd hv y).mp hy
  have hr : x.1.val ≤ (row z).val := h.1
  have hc : x.2.val ≤ (col z).val := h.2
  let y : Fin k × Fin k := (⟨x.1.val,hr.trans_lt (row z).isLt⟩,⟨x.2.val,hc.trans_lt (col z).isLt⟩)
  have he : y ≤ z.val := ⟨hr,hc⟩
  exact (included_mem hd hv _).mpr ⟨⟨y,r.property.2 he z.property⟩,rfl⟩

def frame (d v N : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter (fun z => z.1.val < d ∧ z.2.val < v)

theorem frame_mem (x : Fin N × Fin N) :
    x ∈ frame d v N ↔ x.1.val < d ∧ x.2.val < v := by simp [frame]

def frame_equiv (hd : d ≤ N) (hv : v ≤ N) : ↥(frame d v N) ≃ Fin d × Fin v where
  toFun z := (⟨z.val.1.val, (frame_mem z.val |>.mp z.property).1⟩,
    ⟨z.val.2.val, (frame_mem z.val |>.mp z.property).2⟩)
  invFun x := ⟨(x.1.castLE hd,x.2.castLE hv), (frame_mem _).mpr ⟨x.1.isLt,x.2.isLt⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem frame_card (hd : d ≤ N) (hv : v ≤ N) : (frame d v N).card = d*v := by
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_congr (frame_equiv hd hv)

theorem rectangle (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v) :
    ∃ R : Shape N, height R ≤ d ∧ width R ≤ v := by
  have h₁ := (Nat.le_mul_of_pos_right d hv).trans_eq he.symm
  have h₂ := (Nat.le_mul_of_pos_left v hd).trans_eq he.symm
  have h₃ : IsLowerSet (frame d v N : Set (Fin N × Fin N)) := by
    intro x y h hy
    obtain ⟨hr,hc⟩ := (frame_mem _).mp hy
    exact (frame_mem _).mpr ⟨lt_of_le_of_lt h.1 hr,lt_of_le_of_lt h.2 hc⟩
  refine ⟨⟨frame d v N,(frame_card h₁ h₂).trans he.symm,h₃⟩,?_,?_⟩
  · exact Finset.sup_le (fun _ h => ((frame_mem _).mp h).1)
  · exact Finset.sup_le (fun _ h => ((frame_mem _).mp h).2)

theorem loc_bijective (he : k = d*v) (hd : height r ≤ d) (hv : width r ≤ v) :
    Function.Bijective (loc hd hv) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨loc_inj hd hv,by rw [card_cells,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,he]⟩

theorem full_rect (he : k = d*v) (hd : height r ≤ d) (hv : width r ≤ v) (T : SYT r) :
    full (cols T hv) (rows T hd) := by
  exact (Equiv.prodComm (Fin d) (Fin v)).bijective.comp
    ((loc_bijective he hd hv).comp T.val.symm.bijective)

end FourierSchur.RectLayout

end
end

-- Bottom Route
section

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
    (a : Fin (k+n)) : rowAt R a = rowAt P (σ a) := by
  rw [rowAt, h.cell]
  rfl

theorem Sorts.positions {P R : SYT s} {σ : Perm (k+n)} (h : Sorts d P R σ)
    (hn : lengths s d = n) (a : Fin (k+n)) :
    rowAt P (σ a) = d ↔ k ≤ a.val := by
  change count d s = n at hn
  rw [← h.row, suffix d R h.last a, hn, Nat.add_sub_cancel]

theorem Sorts.matches {P R : SYT s} {σ : Perm (k+n)} (h : Sorts d P R σ)
    (hn : lengths s d = n) (x : Word k d) : Matches d P (word n σ x) := by
  intro i
  obtain ⟨a,rfl⟩ := σ.surjective i
  rw [h.positions hn,word,Function.comp_apply,Equiv.symm_apply_apply]
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective a
  · change J n x (Fin.castAdd n j) = Fin.last d ↔ k ≤ j.val
    rw [HeckeInitial.J_slot]
    simp [j.isLt]
  · change J n x (Fin.natAdd k j) = Fin.last d ↔ k ≤ k+j.val
    rw [HeckeInitial.J_last]
    simp

theorem Sorts.step {P U R : SYT s} {σ : Perm (k+n)} (h : Sorts d U R σ)
    (hn : lengths s d = n) {i j : Fin (k+n)} (hij : i.val+1 = j.val)
    (hi : rowAt P i = d) (hu : U.val = P.val.trans (Equiv.swap i j)) :
    Sorts d P R (σ.trans (Equiv.swap i j)) := by
  have hj : rowAt U j = d := by
    rw [BottomPrefix.row_swap P U hu,Equiv.swap_apply_right,hi]
  have he (a : Fin k) : slots k n σ a ≠ j := by
    intro ha
    have hk : k ≤ a.val := (h.positions hn (Fin.castAdd n a)).mp (by
      change rowAt U (slots k n σ a) = d
      rw [ha,hj])
    exact a.isLt.not_ge hk
  refine ⟨h.last,?_,?_⟩
  · intro a b hab
    have hl := h.mono hab
    change Equiv.swap i j (slots k n σ a) < Equiv.swap i j (slots k n σ b)
    simp only [Equiv.swap_apply_def,he,if_false]
    split_ifs <;> have := he a <;> have := he b <;> omega
  · intro a
    rw [h.cell,hu]
    simp

theorem sort_column (ht : 1 < t) (hs : height s ≤ d+1) (hn : lengths s d = n)
    (P : SYT s) :
    ∃ (R : SYT s) (σ : Perm (k+n)), Sorts d P R σ ∧
      ∀ (Q : SYT s) (x : Word k d) (y : Word (k+n) (d+1)),
        lift (k+n) (d+1) t (unit P Q) (word n σ x) y =
          (product t d P : ℂ) * lift (k+n) (d+1) t (unit R Q) (J n x) y := by
  induction P using sort_induction d hs with
  | base P hP =>
    refine ⟨P,Equiv.refl _,⟨hP, fun _ _ h => h,fun _ => rfl⟩,?_⟩
    intro Q x y
    rw [BottomFactors.product_last _ hs _ hP,Complex.ofReal_one,one_mul]
    rfl
  | cross P U i j hij hi hj hu ih =>
    obtain ⟨R,σ,hσ,hR⟩ := ih
    refine ⟨R,σ.trans (Equiv.swap i j),hσ.step hn hij hi hu,?_⟩
    intro Q x y
    have hz := BottomPrefix.matched_cross (zero_lt_one.trans ht) P U Q hij hi hj hu
      _ y (hσ.matches hn x)
    have hs' : word n (σ.trans (Equiv.swap i j)) x =
        Hecke.exchange i j (word n σ x) := rfl
    rw [hs',BottomSwap.left ht P U Q i j hij hu _ _ hz,hR,
      BottomFactors.product_step _ P U hij hi hj hu,Complex.ofReal_mul,mul_assoc]

end FourierSchur.BottomRoute

end
end

-- Mask Prefix
section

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
    a.val < size k n u ↔ early k n u a := by
  apply Fin.lt_card_filter_univ_iff_apply_of_imp
  intro p q hq hp
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := u.property.full q
  rcases lt_or_eq_of_le hq with h|h
  · have he := u.property.slot_lt hj hi h
    have hj' : j.val < k := (show j.val < i.val from he).trans i.isLt
    exact ⟨⟨j.val,hj'⟩,hj⟩
  · exact ⟨i,h ▸ hi⟩

theorem size_le (k n : ℕ) (u : Mask (k+n) r m) : size k n u ≤ m :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

def shorten (k n : ℕ) (u : Mask (k+n) r m) (i : Fin k) : Fin r ⊕ Fin (size k n u) :=
  match hi : u.val (Fin.castAdd n i) with
  | .inl l => .inl l
  | .inr a => .inr ⟨a.val,(early_iff k n u a).mpr ⟨i,hi⟩⟩

theorem shorten_iff (k n : ℕ) (u : Mask (k+n) r m) (i : Fin k) (a : Fin (size k n u)) :
    shorten k n u i = .inr a ↔ u.val (Fin.castAdd n i) = .inr (Fin.castLE (size_le k n u) a) := by
  unfold shorten
  split <;> rename_i t ht <;> simp [ht,Fin.ext_iff]

def take (k n : ℕ) (u : Mask (k+n) r m) : Mask k r (size k n u) :=
  ⟨shorten k n u,by
    constructor
    · intro i j p q hij hp hq
      exact u.property.ordered (show Fin.castAdd n i < Fin.castAdd n j from hij)
        ((shorten_iff _ _ _ _ _).mp hp) ((shorten_iff _ _ _ _ _).mp hq)
    · intro p
      obtain ⟨i,hi⟩ := (early_iff k n u (Fin.castLE (size_le k n u) p)).mp p.isLt
      exact ⟨i,(shorten_iff _ _ _ _ _).mpr hi⟩⟩

theorem size_bound (k n : ℕ) (u : Mask (k+n) r m) : size k n u ≤ k := by
  have h := (take k n u).property.full
  have he := Fintype.card_le_of_injective (fun i => (h i).choose) (by
    intro i j hij
    exact Sum.inr.inj ((h i).choose_spec.symm.trans
      ((congrArg (take k n u).val hij).trans (h j).choose_spec)))
  simpa using he

def front (k n : ℕ) (x : Word (k+n) d) : Word k d := x ∘ Fin.castAdd n

def project (k n : ℕ) (u : Mask (k+n) r m) (x : Word m d) : Word (size k n u) d :=
  x ∘ Fin.castLE (size_le k n u)

variable (C : Cut r d c)

theorem front_fill (k n : ℕ) (u : Mask (k+n) r m) (x : Word m d) :
    front k n (fill C.l C.r u.val x) =
      fill C.l C.r (take k n u).val (project k n u x) := by
  funext i
  simp only [front,Function.comp_apply,fill,take,shorten]
  split <;> rename_i t ht <;> exact congrArg (Sum.elim C.l (C.r ∘ x)) ht

theorem replace_fill (k n : ℕ) (u : Mask (k+n) r m) (x : Word m d)
    (y : Word (size k n u) d) :
    insert (fill C.l C.r u.val x) (fill C.l C.r (take k n u).val y) =
      fill C.l C.r u.val (insert x y) := by
  funext i
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective i
  · change insert _ _ (Fin.castAdd n j) = fill _ _ _ _ (Fin.castAdd n j)
    rw [show Fin.castAdd n j = Fin.castLE (Nat.le_add_right k n) j from rfl,
      BottomPrefix.insert_cast]
    change fill _ _ _ _ j = fill _ _ _ _ (Fin.castAdd n j)
    have he := congrFun (front_fill C k n u (insert x y)) j
    have hp : project k n u (insert x y) = y :=
      funext (fun i => BottomPrefix.insert_cast x y (size_le k n u) i)
    rw [hp] at he
    exact he.symm
  · change insert _ _ (Fin.natAdd k j) = fill _ _ _ _ (Fin.natAdd k j)
    have hn : ¬ (Fin.natAdd k j).val < k := by simp
    rw [BottomPrefix.insert,dif_neg hn,fill,fill]
    cases hi : u.val (Fin.natAdd k j) with
    | inl l => rfl
    | inr a =>
      have he : ¬ a.val < size k n u := by
        intro h
        obtain ⟨b,hb⟩ := (early_iff _ _ _ _).mp h
        have hh := congrArg Fin.val (u.property.slot_eq hi hb)
        change k+j.val = b.val at hh
        omega
      simp [BottomPrefix.insert,he]

end FourierSchur.MaskPrefix

end
end

-- Bottom Restriction
section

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
    x ∈ slots P i d ↔ rowAt P x = i ∨ rowAt P x = d := by
  simp [slots]

theorem slots_card (P : SYT s) (hi : i < d) :
    (slots P i d).card = count i s + count d s := by
  rw [count_positions i P,count_positions d P,slots,Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hy
  exact hi.ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

def rank (P : SYT s) (i d x : ℕ) : ℕ :=
  ((slots P i d).filter fun y => y.val < x).card

theorem rank_mono (P : SYT s) (i d : ℕ) : Monotone (rank P i d) := by
  intro a b hab
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 hab⟩

theorem rank_strict (P : SYT s) {x : Fin k} (hx : x ∈ slots P i d)
    {y : ℕ} (h : x.val < y) : rank P i d x.val < rank P i d y := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_trans (mem_filter.mp hz).2 h⟩
  intro h'
  exact lt_irrefl _ (mem_filter.mp (h' (mem_filter.mpr ⟨hx,h⟩))).2

theorem rank_lt (P : SYT s) {x : Fin k} (hx : x ∈ slots P i d) :
    rank P i d x.val < (slots P i d).card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h hx)).2

theorem ranks (P : SYT s) (hi : i < d) :
    (slots P i d).image (fun x => rank P i d x.val) = range (count i s + count d s) := by
  rw [← slots_card P hi]
  have hinj : Set.InjOn (fun x => rank P i d x.val) (slots P i d : Set (Fin k)) := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((rank_strict P hx (y := y.val) h).ne he).elim
    · exact h
    · exact ((rank_strict P hy (y := x.val) h).ne he.symm).elim
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (rank_lt P hy)
  · rw [card_image_iff.mpr hinj,card_range]

def compact (P : SYT s) (i d r a : ℕ) : ℕ :=
  rank P i d (time P r a)

theorem located (P : SYT s) (hr : r = i ∨ r = d) (a : ℕ) (ha : a < count r s) :
    ∃ x ∈ slots P i d, x.val = time P r a := by
  let c := cell s r a ha
  refine ⟨P.val c,?_,?_⟩
  · have he : rowAt P (P.val c) = r := by
      rw [rowAt,Equiv.symm_apply_apply]
      exact (cell_spec s r a ha).1
    rwa [mem_slots,he]
  · rw [time,dif_pos ha]

theorem compact_mono (P : SYT s) (i d r : ℕ) : Monotone (compact P i d r) :=
  (rank_mono P i d).comp (time_mono P r)

theorem compact_strict (P : SYT s) (hr : r = i ∨ r = d)
    {a b : ℕ} (hab : a < b) (hb : b < count r s) :
    compact P i d r a < compact P i d r b := by
  have ha := hab.trans hb
  obtain ⟨x,hx,ex⟩ := located P hr a ha
  rw [compact,compact,← ex]
  apply rank_strict P hx
  rw [ex,time,time,dif_pos ha,dif_pos hb]
  have h := cell_spec s r a ha
  have g := cell_spec s r b hb
  have hcol : col (cell s r a ha) < col (cell s r b hb) :=
    show (col (cell s r a ha)).val < (col (cell s r b hb)).val by rw [h.2,g.2]; exact hab
  have hrow := Fin.ext (h.1.trans g.1.symm)
  exact P.property (show cell s r a ha < cell s r b hb from
    lt_of_le_not_ge ⟨hrow.le,hcol.le⟩ (fun e => hcol.not_ge e.2))

theorem compact_all (P : SYT s) (hi : i < d) :
    (range (count i s)).image (compact P i d i) ∪
      (range (count d s)).image (compact P i d d) = range (count i s + count d s) := by
  rw [← ranks P hi]
  have hs (r : ℕ) (hr : r = i ∨ r = d) :
      (range (count r s)).image (compact P i d r) ⊆
        (slots P i d).image (fun x => rank P i d x.val) := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,ex⟩ := located P hr j (mem_range.mp hj)
    exact mem_image.mpr ⟨x,hx,congrArg (rank P i d) ex⟩
  apply Subset.antisymm (union_subset (hs i (Or.inl rfl)) (hs d (Or.inr rfl)))
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  have hm (r : ℕ) (hr : rowAt P x = r) :
      rank P i d x.val ∈ (range (count r s)).image (compact P i d r) := by
    let c := P.val.symm x
    have hc : (col c).val < count r s := (exists_cell _ _ _).mpr ⟨c,hr,rfl⟩
    refine mem_image.mpr ⟨(col c).val,mem_range.mpr hc,?_⟩
    rw [compact,time_cell P c hr]
    simp [c]
  exact mem_union.mpr ((mem_slots P _).mp hx |>.imp (hm i) (hm d))

theorem compact_iff (P : SYT s) {a b : ℕ} (hb : b < count d s) :
    compact P i d d b < compact P i d i a ↔ time P d b < time P i a := by
  constructor
  · exact fun h => lt_of_not_ge fun e => h.not_ge (rank_mono P i d e)
  · intro h
    obtain ⟨x,hx,ex⟩ := located P (d := d) (i := i) (Or.inr rfl) b hb
    rw [compact,compact,← ex]
    exact rank_strict P hx (ex.trans_lt h)

theorem preserved (P : SYT s) (i d : ℕ) :
    RowCut.inversions (count i s) (count d s) (compact P i d i) (compact P i d d) =
      RowCut.inversions (count i s) (count d s) (time P i) (time P d) := by
  ext x
  rw [RowCut.inversions,RowCut.inversions,mem_filter,mem_filter]
  exact and_congr_right fun h => compact_iff P (mem_range.mp (mem_product.mp h).2)

theorem pair_compact (P Q : SYT s) (q : ℝ) (i d : ℕ) :
    pair q d i P Q = RowCut.pairWeight q (d-i) (count i s) (count d s)
      (compact P i d i) (compact P i d d) (compact Q i d i) (compact Q i d d) := by
  simp only [pair,RowCut.pairWeight,RowCut.crossings,preserved]

theorem pair_pos (P Q : SYT s) (hq : 0 ≤ q) (hq' : q < 1) (hi : i < d) :
    0 < pair q d i P Q := by
  obtain ⟨n,_,f,g,hf,hg,e⟩ := pair_count q hi P Q
  rw [e]
  have hd := Nat.sub_pos_of_lt hi
  exact div_pos
    (prod_pos fun _ h => RowCut.factor_pos hq hq' (hd.trans_le (hf _ (mem_range.mp h))))
    (prod_pos fun _ h => RowCut.factor_pos hq hq' (hd.trans_le (hg _ (mem_range.mp h))))

end FourierSchur.BottomRestriction

end
end

-- Query Precision Words
section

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
    direct s u v (wordMap k d w) = wordMap k d (units s u v w) := by
  have he (a : Fin k) :
      oriented (fun _ => false) a u v (wordMap k d w) = wordMap k d (site a u v w) := by
    change letter a u v _ = _
    ext x
    rw [letter_apply]
    exact (SiteRestriction.site_coeff w a u v x).symm
  simp only [direct,MixedConnection.block,_root_.sum_apply,units,
    LinearMap.sum_apply,map_sum,he]

theorem interaction_apply (s t : Finset (Fin k)) (neg : Bool) (w : V k d) :
    interaction d s t neg (wordMap k d w) =
      wordMap k d ((if neg then contractSum (units s) (units t) else
        swapSum (units s) (units t)) w) := by
  rw [interaction]
  split <;> simp only [swapSum,contractSum,_root_.sum_apply,
    mul_apply_eq_comp,LinearMap.sum_apply,Module.End.mul_apply,map_sum,direct_apply]

theorem interaction_self (d : ℕ) {s t : Finset (Fin k)} (hst : Disjoint s t) (neg : Bool) :
    IsSelfAdjoint (interaction d s t neg) := by
  let o : Fin k → Bool := fun _ => false
  unfold IsSelfAdjoint interaction
  split <;> simp only [swapSum,contractSum,direct,star_sum,star_mul,block_star _ _ _ _] <;>
    rw [sum_comm] <;> refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  · exact (block_commute o hst j i j i).eq.symm
  · exact (block_commute o hst j i i j).eq.symm

theorem direct_norm {s : Finset (Fin k)} (hs : s.card ≤ K) (i j : Fin d) :
    ‖direct s i j‖ ≤ K := by
  calc
    _ ≤ ∑ a ∈ s, ‖letter a i j‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ s, (1:ℝ) := sum_le_sum fun a _ => TwoGroupsBounds.letter_le _ _ _
    _ ≤ K := by simpa using Nat.cast_le (α:=ℝ) |>.mpr hs

theorem interaction_norm (d : ℕ) {s t : Finset (Fin k)}
    (hs : s.card ≤ K) (ht : t.card ≤ K) (neg : Bool) :
    ‖interaction d s t neg‖ ≤ ((d:ℝ) * K)^2 := by
  have he (i j u v : Fin d) : ‖direct s i j * direct t u v‖ ≤ (K:ℝ) * K :=
    (norm_mul_le _ _).trans (mul_le_mul (direct_norm hs _ _) (direct_norm ht _ _)
      (norm_nonneg _) (by positivity))
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ((K:ℝ) * K) := by
      rw [interaction]
      split <;> exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => he _ _ _ _))
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem interaction_exp_norm {s t : Finset (Fin k)} (hs : s.card ≤ K) (ht : t.card ≤ K)
    (neg : Bool) {C : ℝ} {L : ℕ} (hd : (d:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L)) : ‖interaction d s t neg‖ ≤ Real.exp (4*C*L) := by
  refine (interaction_norm d hs ht neg).trans ?_
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hd hK (by positivity)
    (Real.exp_pos _).le) 2).trans_eq ?_
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem interaction_precision {s t : Finset (Fin k)} (hst : Disjoint s t)
    (hs : s.card ≤ K) (ht : t.card ≤ K) (neg : Bool) (B : ℝ) {C : ℝ} {L : ℕ}
    (hd : (d:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    {D : ℝ} (hD : 1 ≤ D) {x : ℝ} (hx : |x| ≤ 1) :
    ‖evolution (interaction d s t neg) D (time (bits (B+4*C) L) x) -
      evolution (interaction d s t neg) D x‖ ≤ Real.exp (-B*L) :=
  exp_precision (interaction_self _ hst neg) hD B (4*C) L
    (interaction_exp_norm hs ht neg hd hK) hx

end FourierSchur.QueryPrecision

end
end

-- Linear Occupation Retained
section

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

theorem slot_bound {κ b : ℕ} (hb : b ≤ κ+1) : slots κ b ≤ workspace κ := by
  unfold workspace slots budget ElementaryPower.powerCost
  gcongr

theorem bill {κ b L t : ℕ} (hb : b ≤ κ+1)
    (hL : L ≤ MPS.planeCost (2*κ) 0) (ht : t ≤ slots κ b) :
    (2*count κ b+1)*(L+slots κ b+9*(2*κ+2*κ+t)^4)
      + 2*(2^b*(18*(b+2)^4*tableBits κ))+2 ≤ 2^b*perLabel κ := by
  have hj : 1 ≤ 2^b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd : 2*count κ b+1 ≤ 2^b*(128*κ+1) := by
    unfold count
    nlinarith
  have hk : b+2 ≤ κ+3 := by omega
  have hs := slot_bound hb
  have hw := ht.trans hs
  have hlast : 2 ≤ 2*2^b := by omega
  calc
    _ ≤ (2^b*(128*κ+1))*
          (MPS.planeCost (2*κ) 0+workspace κ+9*(2*κ+2*κ+workspace κ)^4)
        + 2*(2^b*(18*(κ+3)^4*tableBits κ))+2*2^b := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hd (by gcongr))
        (by gcongr)) hlast
    _ = _ := by unfold perLabel; ring

structure Growth (f : ℕ → ℕ) (d : ℕ) : Prop where
  le : ∀ k, f k ≤ f 1 * (k+1)^d

variable {f g : ℕ → ℕ} {d e : ℕ}

theorem const_growth (n : ℕ) : Growth (fun _ => n) 0 := by
  constructor
  intro k
  simp

theorem var_growth : Growth (fun k => k) 1 := by
  constructor
  intro k
  simp

theorem add_growth (hf : Growth f d) (hg : Growth g e) :
    Growth (fun k => f k + g k) (max d e) := by
  constructor
  intro k
  rw [add_mul]
  have h : 1 ≤ k+1 := by omega
  exact Nat.add_le_add ((hf.le k).trans (Nat.mul_le_mul_left _
    (pow_le_pow_right₀ h (le_max_left d e)))) ((hg.le k).trans
    (Nat.mul_le_mul_left _ (pow_le_pow_right₀ h (le_max_right d e))))

theorem mul_growth (hf : Growth f d) (hg : Growth g e) :
    Growth (fun k => f k * g k) (d+e) := by
  constructor
  intro k
  rw [pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (hf.le k) (hg.le k)

theorem pow_growth (hf : Growth f d) (n : ℕ) :
    Growth (fun k => f k ^ n) (d*n) := by
  constructor
  intro k
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (hf.le k) n

theorem precision_growth : Growth precision 1 :=
  mul_growth (const_growth 1024) (add_growth var_growth (const_growth 1))

theorem table_growth : Growth tableBits 1 := by
  have hw := add_growth (mul_growth (const_growth 2) precision_growth) (const_growth 4)
  exact add_growth hw (add_growth hw hw)

theorem fixed_growth : Growth (fun k => ElementaryFixed.cost (precision k)) 4 :=
  mul_growth (const_growth 100000) (pow_growth (add_growth precision_growth (const_growth 1)) 4)

theorem power_growth (hf : Growth f 1) :
    Growth (fun k => ElementaryPower.powerCost (precision k) (f k)) 5 :=
  add_growth (const_growth 2) (mul_growth hf (add_growth
    (mul_growth (const_growth 3) fixed_growth)
    (mul_growth (const_growth 20) (add_growth (add_growth precision_growth hf) (const_growth 4)))))

theorem workspace_growth : Growth workspace 5 := by
  have hu := add_growth var_growth (const_growth 1)
  have hd : Growth depth 1 := mul_growth (const_growth 64) hu
  have hb := mul_growth (const_growth 200)
    (add_growth (add_growth (add_growth fixed_growth (power_growth hu))
      (power_growth (add_growth hd (const_growth 1)))) (const_growth 1))
  exact add_growth (add_growth (mul_growth (const_growth 2) (add_growth hu table_growth))
    (mul_growth (const_growth 500) hb)) (mul_growth (const_growth 1000020)
      (pow_growth (add_growth precision_growth (const_growth 1)) 3))

theorem cost_growth : Growth perLabel 21 := by
  have hw : Growth (fun k => 2*k) 1 := mul_growth (const_growth 2) var_growth
  have hd : Growth (fun k => 2*k+2*k) 1 := add_growth hw hw
  have hc : Growth (fun k => MPS.planeCost (2*k) 0) 1 :=
    mul_growth (add_growth hd (const_growth 1)) (const_growth ((4*(3*(0+1)^2+2))^8))
  have hh : Growth (fun k => MPS.planeCost (2*k) 0+workspace k+
      9*(2*k+2*k+workspace k)^4) 20 := add_growth (add_growth hc workspace_growth)
    (mul_growth (const_growth 9) (pow_growth (add_growth hd workspace_growth) 4))
  have ht : Growth (fun k => 2*(18*(k+3)^4*tableBits k)) 5 :=
    mul_growth (const_growth 2) (mul_growth
    (mul_growth (const_growth 18) (pow_growth (add_growth var_growth (const_growth 3)) 4))
    table_growth)
  exact add_growth (add_growth (mul_growth
    (add_growth (mul_growth (const_growth 128) var_growth) (const_growth 1)) hh) ht) (const_growth 2)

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
    pack (flip b a) r (pack (flat b a) z i) = pack (flat a b) i z := by
  funext j
  obtain ⟨v,rfl⟩ := (flat a b).surjective j
  cases v with
  | inl j =>
    have e : flat a b (.inl j) = flip b a (.inl (flat b a (.inr j))) := by
      simp [flip,turn]
    rw [pack_left (flat a b),e,pack_left,pack_right]
  | inr j =>
    have e : flat a b (.inr j) = flip b a (.inl (flat b a (.inl j))) := by
      simp [flip,turn]
    rw [pack_right (flat a b),e,pack_left,pack_left]

def layout (n t a b : ℕ) : Layout (n+(t+a)+b) (n+t+(b+a)) 0 :=
  promote (nest (flat (n+(t+a)) b) (promote (flat n (t+a)) (flat t a))) (flip b a)

theorem pack_layout (r : Bits 0) (x : Bits n) (y : Bits t) (i : Bits b) (z : Bits a) :
    pack (layout n t a b) r (pack (flat (n+t) (b+a)) (pack (flat b a) z i)
      (pack (flat n t) y x)) =
      pack (flat (n+(t+a)) b) i (pack (flat n (t+a)) (pack (flat t a) z y) x) := by
  rw [layout,pack_promote,pack_flip,pack_nest,pack_promote]

theorem clean_at (v : Space n) (y : Bits t) (x : Bits n) :
    clean n t v (pack (flat n t) y x) = if y = zeros t then v x else 0 := by
  rw [← split_pack]
  change split finSumFinEquiv (clean n t v) y x = _
  rw [clean_block]
  change (if y = zeros t then v else (0 : Space n)) x = _
  by_cases hy : y = zeros t
  · rw [if_pos hy,if_pos hy]
  · rw [if_neg hy,if_neg hy]
    rfl

theorem loaded_coord (v : Bits b → Space n) (α : Space b) (i : Bits b) (x : Bits n) :
    loaded v α (pack (flat n b) i x) = α i * v i x := by
  rw [← split_pack,loaded_at]
  rfl

theorem split_loaded (r : Bits 0) (v : Bits b → Space n) (α : Space b) :
    split (layout n t a b) (loaded (fun i => clean n (t+a) (v i)) α) r =
      loaded (fun j => clean n t (v ((splitBits (flat b a) j).2))) (clean b a α) := by
  apply PiLp.ext
  intro h
  obtain ⟨j,w,rfl⟩ := pack_surj (flat (n+t) (b+a)) h
  obtain ⟨z,i,rfl⟩ := pack_surj (flat b a) j
  obtain ⟨y,x,rfl⟩ := pack_surj (flat n t) w
  rw [split_pack,pack_layout,loaded_coord,loaded_coord,clean_at,clean_at,clean_at]
  have he : pack (flat t a) z y = zeros (t+a) ↔ z = zeros a ∧ y = zeros t := by
    rw [← pack_zero (flat t a),pack_eq]
  simp only [he]
  simp only [pack,Equiv.apply_symm_apply]
  by_cases hy : y = zeros t <;> by_cases hz : z = zeros a <;> simp [hy,hz]

theorem clean_zero (n t : ℕ) : clean n t (ket (zeros n)) = ket (zeros (n+t)) := by
  rw [clean_ket]
  exact congrArg ket (pack_zero (flat n t))

theorem split_start (r : Bits 0) (α : Space b) :
    split (layout n t a b) (start (n+(t+a)) α) r =
      start (n+t) (clean b a α) := by
  have h := split_loaded (a:=a) (t:=t) r (fun _ => ket (zeros n)) α
  simp only [clean_zero] at h
  exact h

theorem tidy (A : Circuit (n+t+(b+a))) (v : Bits b → Space n) (δ : ℝ)
    (h : ∀ α : Space b, ‖run A (start (n+t) (clean b a α)) -
      loaded (fun j => clean n t (v ((splitBits (flat b a) j).2))) (clean b a α)‖ ≤ δ*‖α‖) :
    ∃ c : Circuit (n+(t+a)+b), c.length = A.length ∧
      ∀ α : Space b, ‖run c (start (n+(t+a)) α) -
        loaded (fun i => clean n (t+a) (v i)) α‖ ≤ δ*‖α‖ := by
  let e := layout n t a b
  refine ⟨place e A,place_length _ _,?_⟩
  intro α
  have hδ := (norm_nonneg _).trans (h α)
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [← (split e).norm_map,map_sub,PiLp.norm_sq_eq_of_L2,Fintype.sum_unique,
    PiLp.sub_apply,place_run,split_start,split_loaded]
  exact pow_le_pow_left₀ (norm_nonneg _) (h α) 2

theorem loaded_ket (v : Bits b → Space n) (i : Bits b) :
    loaded v (ket i) = branch i (v i) := by
  apply (split (flat n b)).injective
  apply PiLp.ext
  intro j
  rw [loaded_at,branch_at]
  by_cases h : j = i <;> simp [ket,h]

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
    accuracy κ b = step κ * ((4*π+1)*(160+16*(κ:ℝ)*2^b*2^b)+80+16*κ*2^b*2^b) := by
  unfold accuracy error
  ring

theorem dyadic (κ b : ℕ) (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    ∃ t, t ≤ workspace κ ∧ ∃ H : Circuit (2*κ+2*κ+t+(b+tableBits κ)),
      H.length ≤ 2^b*perLabel κ ∧ ∀ α : Space b,
      ‖run H (start (2*κ+2*κ+t) (clean b (tableBits κ) α)) -
        loaded (fun j => clean (2*κ+2*κ) t (signedFamily κ b
        ((splitBits (flat b (tableBits κ)) j).2))) (clean b (tableBits κ) α)‖ ≤
        accuracy κ b * ‖α‖ := by
  obtain ⟨c,hc,h0⟩ := initialize_window hκ fit
  obtain ⟨t,ht,A,hA,hout⟩ := GridGroverPipeline.compile (count_pos hκ b)
    (evaluator κ b) (bound κ b) (constants κ b) c (initial κ b) h0 (image κ b)
    (family κ b) (error κ b) (accuracy κ b) (accuracy_nonneg κ b)
    (fun i x => (estimate hκ fit i x).2) (success hκ fit) (image_error hκ fit)
    (amplification_error hκ fit)
  obtain ⟨H,hH,he⟩ := GridFlagSigned.convert hκ A _ hout
  have hb := (scale_bound κ b hκ fit).2
  have ht' : t ≤ slots κ b := ht
  exact ⟨t,ht'.trans (slot_bound hb),H,hH.trans
    ((Nat.add_le_add_right hA 2).trans (bill hb hc ht')),he⟩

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

theorem contractive (κ b : ℕ) (hκ : 2 ≤ κ) (i : Bits b) : ‖signedFamily κ b i‖ ≤ 1 := by
  obtain ⟨d,_,hd⟩ := to_signed (2*κ) (BinaryQFT.number i) (by omega)
  rw [signedFamily,← hd,LinearIsometryEquiv.norm_map]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, MPSCoordinates.plane_norm_sq]
  exact GridDeficit.plane_contraction _ _ _ (positive_step κ)

theorem coherent (κ b : ℕ) (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    ∃ t, t ≤ workspace κ+tableBits κ ∧ ∃ c : Circuit (2*κ+2*κ+t+b),
      c.length ≤ 2^b*perLabel κ ∧
      ∀ α : Space b, ‖run c (start (2*κ+2*κ+t) α) -
        loaded (fun i => clean (2*κ+2*κ) t (signedFamily κ b i)) α‖ ≤ accuracy κ b*‖α‖ := by
  obtain ⟨t,ht,A,hA,h⟩ := dyadic κ b hκ fit
  obtain ⟨c,hc,he⟩ := tidy A (signedFamily κ b) _ h
  exact ⟨_,Nat.add_le_add_right ht _,c,hc.le.trans hA,he⟩

theorem basis (κ b : ℕ) (hκ : 2 ≤ κ) (fit : Fits κ (2^b)) :
    ∃ t, t ≤ workspace κ+tableBits κ ∧ ∃ c : Circuit (2*κ+2*κ+t+b),
      c.length ≤ 2^b*perLabel κ ∧ ∀ i : Bits b,
        ‖run c (branch i (ket (zeroBits (2*κ+2*κ+t)))) -
          branch i (clean (2*κ+2*κ) t (signedFamily κ b i))‖ ≤ accuracy κ b := by
  obtain ⟨t,ht,c,hc,h⟩ := coherent κ b hκ fit
  refine ⟨t,ht,c,hc,fun i => ?_⟩
  have hu := h (ket i)
  rw [ket_norm,mul_one,start] at hu
  rw [show ket i = NandCompiler.ket i from rfl] at hu
  rw [loaded_ket,loaded_ket] at hu
  exact hu

theorem cost (κ b : ℕ) :
    2^b*perLabel κ ≤ 2^b*(perLabel 1 * (κ+1)^21) :=
  Nat.mul_le_mul_left _ (cost_growth.le κ)

theorem scratch (κ : ℕ) :
    workspace κ+tableBits κ ≤ (workspace 1+tableBits 1)*(κ+1)^5 :=
  (add_growth workspace_growth table_growth).le κ

end FourierSchur.LinearOccupationRetained
end

end

-- Small Reflection Direct
section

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
      (∀ x, ‖run (dagger C) (clean _ r (Y x)) - clean _ r (X x)‖ ≤ 8*p*δ*‖x‖) := by
  have h := amplify (ImplementsOn.in_place (a:=0) c) hX hY hf hq hd hp hu
  dsimp only at h ⊢
  rw [max_eq_right (Nat.zero_le _)] at h
  obtain ⟨C,hC,e⟩ := h
  exact ⟨C,hC.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _),e⟩

end FourierSchur.SmallReflection

end
end

-- Schur Wiring Frame
section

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

theorem packet_code (u : Series n) : code (packet u) = FourierCode.pack n _ u := by
  funext j
  obtain ⟨⟨p,k⟩,rfl⟩ := (finProdFinEquiv (m:=n*4+1) (n:=bits (n+1))).surjective j
  refine (SchurCode.pack_bit (fun i => code (u i)) p k).trans ?_
  rw [LabelConversion.code_fin]
  symm
  apply FourierCode.at_bit
  change k.val + bits (n+1)*p.val = _
  rw [Nat.mul_comm]

def entries (w : Images n) : Series n := FourierCode.fields (FourierCode.images w)

def expanded (v : FrameKey n d) : Images n :=
  ⟨Fin.last n,perm (Nat.le_of_lt_succ v.1.isLt) v.2.2⟩

def reduced (v : FrameKey n d) : Images n := ⟨v.1,v.2.2⟩

def port (F : FrameKey n d → Images n) (v : FrameKey n d) : Port n d :=
  (v.1,v.2.1,packet (entries (F v)))

theorem port_code (F : FrameKey n d → Images n) (v : FrameKey n d) :
    code (port F v) = join (code v.1) (join (code v.2.1) ((FourierCode.code n).input (F v))) := by
  rw [port,GridFlagAux.code_pair,GridFlagAux.code_pair,packet_code]
  rfl

def addr (i : Fin n) (q : Fin 4) : Fin (n*4+1) := (finProdFinEquiv (i,q)).succ

theorem same_entry (v : FrameKey n d) (i : Fin n) (q : Fin 4) (h : i.val < v.1.val) :
    (entries (expanded v) (addr i q)).val = (entries (reduced v) (addr i q)).val := by
  unfold entries addr
  rw [FourierCode.record _ _ _ i.isLt,FourierCode.record _ _ _ h]
  by_cases hq : q = 0
  · simp only [FourierCode.images,if_pos hq,expanded,reduced]
    exact perm_lt _ _ _ h
  simp [FourierCode.images,hq]

theorem fixed_entry (v : FrameKey n d) (i : Fin n) (q : Fin 4) (h : v.1.val ≤ i.val) :
    (entries (expanded v) (addr i q)).val = (if q = 0 then i.castSucc else (0 : Fin (n+1))).val := by
  unfold entries addr
  rw [FourierCode.record _ _ _ i.isLt]
  by_cases hq : q = 0
  · simp only [FourierCode.images,if_pos hq,expanded]
    exact perm_ge _ _ _ h
  simp [FourierCode.images,hq]

theorem zero_entry (v : FrameKey n d) (i : Fin n) (q : Fin 4) (h : v.1.val ≤ i.val) :
    (entries (reduced v) (addr i q)).val = 0 := by
  unfold entries addr
  rw [FourierCode.padding _ _ _ h]
  rfl

theorem field_id (r : ℕ) : HasCost (fun x : Fin r => field x) 0 :=
  HasCost.rewire (fun i => i) (fun _ => rfl)

theorem read_entry (F : FrameKey n d → Images n) (j : Fin (n*4+1)) :
    From (port F) (fun v => field (entries (F v) j)) 0 :=
  (((From.self (port F)).snd.snd).map
    (LabelConversion.unpack_cost_zero (n*4+1) (Raw (bits (n+1))))).get j

def frameCost (n : ℕ) := (n*4+1)*recordCost n (bits (n+1))

theorem write_port (F G : FrameKey n d → Images n)
    (h0 : From (port F) (fun v => field (entries (G v) 0)) 2)
    (hl : ∀ (v : FrameKey n d) (i : Fin n) (q : Fin 4), i.val < v.1.val →
      (entries (F v) (addr i q)).val = (entries (G v) (addr i q)).val)
    (hh : ∀ (i : Fin n) (q : Fin 4), ∃ z : Fin (n+1), ∀ v : FrameKey n d, v.1.val ≤ i.val →
      z.val = (entries (G v) (addr i q)).val) :
    From (port F) (port G) (frameCost n) := by
  have h := From.self (port F)
  have hc : From (port F) (fun v j => field (entries (G v) j)) (frameCost n) := by
    apply From.tab
    intro j
    cases j using Fin.cases with
    | zero => exact h0.weaken (by unfold recordCost; omega)
    | succ j =>
      obtain ⟨⟨i,q⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=4)).surjective j
      obtain ⟨z,hz⟩ := hh i q
      exact choose_field (k := fun v => v.1)
        (r := fun v => entries (F v) (addr i q)) (v := fun v => entries (G v) (addr i q))
        h.fst (read_entry F _) i z (fun x => hl x i q) hz
  have hp := hc.map (LabelConversion.pack_cost_zero (n*4+1) (Raw (bits (n+1))))
  exact (h.fst.pair (h.snd.fst.pair hp)).weaken (by omega)

theorem reduce_port (n d : ℕ) :
    From (port (expanded (n:=n) (d:=d))) (port reduced) (frameCost n) := by
  apply write_port
  · exact ((From.self (port (expanded (n:=n) (d:=d)))).fst.map
      (field_id _)).weaken (by decide)
  · exact same_entry
  · exact fun i q => ⟨0,fun v h => (zero_entry v i q h).symm⟩

theorem expand_port (n d : ℕ) :
    From (port (reduced (n:=n) (d:=d))) (port expanded) (frameCost n) := by
  apply write_port
  · exact from_const _ (field (Fin.last n))
  · exact fun v i q h => (same_entry v i q h).symm
  · exact fun i q => ⟨_,fun v h => (fixed_entry v i q h).symm⟩

theorem port_width (n d : ℕ) :
    width (Port n d) = bits (n+1) + (n*bits (d+n) + (n*4+1)*bits (n+1)) := by
  rw [width_product,width_product,width_function,Fintype.card_fin]
  rfl

theorem port_bound (n d : ℕ) (hn : 2 ≤ n) :
    width (Port n d) ≤ 7*overhead n d ∧ frameCost n ≤ 45*overhead n d := by
  obtain ⟨h₁,_,h₂,h₃⟩ := overhead_le n d hn
  have ht : n*4+1 ≤ 5*n := by omega
  have hu := Nat.mul_le_mul_right (bits (n+1)) ht
  have hv := Nat.mul_le_mul_right (recordCost n (bits (n+1))) ht
  rw [Nat.mul_assoc 5] at hu hv
  have hw := record_le n d (Nat.le_add_left _ _)
  rw [port_width,frameCost]
  omega

theorem reframe (n d : ℕ) (hn : 2 ≤ n) :
    Reach (fun v : FrameKey n d => ket (join (code v.1)
      (join (code v.2.1) ((FourierCode.code n).input (expanded v)))))
      (fun v => ket (variableFrame v.1 v.2.1 v.2.2)) (90000*overhead n d) := by
  have h := Reach.of_from (reduce_port n d) (expand_port n d)
  simp only [port_code] at h
  apply h.mono
  obtain ⟨hw,hf⟩ := port_bound n d hn
  omega

end FourierSchur.SchurFront

end
end

-- Schur Wiring Setup
section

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
    (zeroWord hd v.1 v.2 i).val = (pad (Nat.le_of_lt_succ v.1.isLt) v.2 i).val := by
  rw [pad_lt _ _ _ hi,zeroWord,dif_pos hi]

theorem write_rows {X : Type} {e : ℕ} (k : X → Fin (n+1))
    (src : X → Word n d) (dst : X → Word n e) (z : Word n e)
    (hl : ∀ x (i : Fin n), i.val < (k x).val → (src x i).val = (dst x i).val)
    (hh : ∀ x (i : Fin n), (k x).val ≤ i.val → (z i).val = (dst x i).val) :
    From (fun x => row (k x) (src x)) (fun x => row (k x) (dst x))
      (n*recordCost n (bits e)) := by
  let f := fun x => row (k x) (src x)
  have h := From.self f
  have hc (i : Fin n) : From f (fun x => field (dst x i)) (recordCost n (bits e)) :=
    choose_field (u:=f) (k:=k) (r:=fun x => src x i) (v:=fun x => dst x i)
      h.fst (h.snd.get i) i (z i) (fun x => hl x i) (fun x => hh x i)
  have ht := h.fst.pair (From.tab (z := fun x i => field (dst x i)) hc)
  rw [Nat.zero_add] at ht
  exact ht

theorem insert_tail (n d : ℕ) (hd : 2 ≤ d) :
    From (zerosRow (n:=n) hd) tailRow (n*recordCost n (bits (d+n))) := by
  refine write_rows (fun v : VarWord n d => v.1)
    (fun v => zeroWord hd v.1 v.2) (fun v => pad (Nat.le_of_lt_succ v.1.isLt) v.2)
    (fun i => Fin.natAdd d i) (before_cut hd) ?_
  intro x i hi
  exact (pad_ge _ _ _ hi).symm

theorem erase_tail (n d : ℕ) (hd : 2 ≤ d) :
    From (tailRow (n:=n) (d:=d)) (zerosRow hd) (n*recordCost n (bits d)) := by
  refine write_rows (fun v : VarWord n d => v.1)
    (fun v => pad (Nat.le_of_lt_succ v.1.isLt) v.2) (fun v => zeroWord hd v.1 v.2)
    (fun _ => ⟨0,by omega⟩) (fun x i h => (before_cut hd x i h).symm) ?_
  intro x i hi
  rw [zeroWord,dif_neg (not_lt.mpr hi)]

theorem padded_reach (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reach (fun v : VarWord n d => ket (variableWord hd v.1 v.2))
      (fun v => ket (join (code v.1) (code (pad (Nat.le_of_lt_succ v.1.isLt) v.2))))
      (9000 * overhead n d) := by
  have h := Reach.of_from (insert_tail n d hd) (erase_tail n d hd)
  simp only [zerosRow,tailRow,row_code] at h
  apply h.mono
  rw [row_width,row_width]
  have ha := record_le n d (Nat.le_add_right _ _)
  have hb := record_le n d (b := bits d) ((Nat.clog_mono_right 2 (Nat.le_add_right d n)).trans
    (Nat.le_add_right _ _))
  obtain ⟨h₁,h₂,h₃,_⟩ := overhead_le n d hn
  omega

theorem setup (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reach (fun v : VarWord n d => ket (variableWord hd v.1 v.2))
      (fun v => ket (join (code v.1)
        ((SchurCode.code n (d+n)).input (pad (Nat.le_of_lt_succ v.1.isLt) v.2))))
      (10000 * overhead n d) := by
  have h := ((word n (d+n)).symm.reindex
    (fun v : VarWord n d => pad (Nat.le_of_lt_succ v.1.isLt) v.2)).left (fun v => code v.1)
  simp only [ShuffleLift.slot_ket,GridFlagAux.pack_turn] at h
  apply ((padded_reach n d hn hd).trans h).mono
  obtain ⟨_,_,h₃,h₄⟩ := overhead_le n d hn
  have h₅ : n*bits n ≤ n*bits (n+1) :=
    Nat.mul_le_mul_left n (Nat.clog_mono_right 2 (Nat.le_succ n))
  rw [Nat.mul_assoc 4,Nat.mul_assoc 6]
  omega

end FourierSchur.SchurFront

end
end

-- Tensor Pair Wire
section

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
      (1000000000000 * a^2 * (Nat.clog 2 a + 1)^3) :=
  (Reach.of_from (forward hl) (backward hl)).mono (bill ha hl)

theorem unpair (l a : ℕ) (ha : 2 ≤ a) (hl : l ≤ a^2) :
    Reach (fun p : (Fin l → Fin (a+1)) × (Fin l → Fin a) =>
      ket (code (fun i => finProdFinEquiv (p.1 i,p.2 i)))) (fun p => ket (code p))
      (1000000000000 * a^2 * (Nat.clog 2 a + 1)^3) :=
  (pair l a ha hl).symm

end FourierSchur.TensorPairWire

end
end

-- Row Recursion Step
section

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
      ‖run (dagger c) (ReachPad hm (y i)) - ReachPad hn (x i)‖ ≤ δ * weight i := by
  obtain ⟨N,hn,hm,c,hc,he⟩ := s
  refine ⟨N,hn,hm,c,hc,by rw [dagger_cost]; exact hc,fun i => ⟨he i,?_⟩⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact he i

theorem Step.trans (s : Step weight x y G δ) (q : Step weight y z H ε) :
    Step weight x z (G+H) (δ+ε) := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := s
  obtain ⟨K,hy',hz,d,hd,hf⟩ := q
  have hN : N ≤ max N K := le_max_left _ _
  have hK : K ≤ max N K := le_max_right _ _
  obtain ⟨p,hp,ep⟩ := ReachPad_place hN c
  obtain ⟨u,hu,eu⟩ := ReachPad_place hK d
  refine ⟨max N K,hx.trans hN,hz.trans hK,p++u,
    by rw [append_cost,hp,hu,Nat.cast_add]; exact add_le_add hc hd,?_⟩
  intro i
  rw [run_append,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run u (ReachPad (hy.trans hN) (y i))) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub,(run u).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub,LinearIsometry.norm_map]
    exact he i
  · rw [← ReachPad_comp hy' hK,eu,← ReachPad_comp hz hK,← map_sub,LinearIsometry.norm_map]
    exact hf i

theorem Step.of_reach (s : Reach x y k) : Step weight x y k 0 := by
  obtain ⟨N,hn,hm,_,_,c,hc,he⟩ := s
  exact ⟨N,hn,hm,c,by exact_mod_cast hc,fun i => by rw [he,sub_self,norm_zero,zero_mul]⟩

theorem Step.of_move (s : Move x y G δ) (hn : ∀ i, ‖x i‖ = weight i) :
    Step weight x y G δ := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := s.circuit
  refine ⟨N,hx,hy,c,hc,fun i => ?_⟩
  simpa only [Fintype.sum_unique,one_smul,hn] using
    he (fun _ : Unit => i) (fun _ => 1)

theorem Step.of_norm {u : X → Space n} (he : ∀ i, ‖x i - u i‖ ≤ δ * weight i) :
    Step weight x u 0 δ :=
  ⟨n,le_rfl,le_rfl,[],by simp,fun i => by rw [ReachPad_self,ReachPad_self]; exact he i⟩

end FourierSchur.RowRecursion

end
end

-- Tensor Call Sandwich
section

/-! # Figure 4. Executing exactly the same encoding circuit backwards -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open Model

variable {n m N : ℕ} {B C δ ε : ℝ}

theorem sandwich_error (p q : Circuit N) (x x' y y' : Space N)
    (hx : ‖run p x - x'‖ ≤ δ) (hy : ‖run p y - y'‖ ≤ δ)
    (h : ‖run q x' - y'‖ ≤ ε) :
    ‖run (p ++ q ++ dagger p) x - y‖ ≤ 2*δ+ε := by
  rw [run_append,run_dagger,← (run p).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,run_append]
  have h₁ := dist_triangle (run q (run p x)) (run q x') (run p y)
  have h₂ := dist_triangle (run q x') y' (run p y)
  rw [dist_eq_norm,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map] at h₁
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev y'] at h₂
  rw [dist_eq_norm] at h₁
  linarith

theorem sandwich {J : Type} (c : Circuit N) (hx : n ≤ N) (hy : m ≤ N)
    (x y : J → Space n) (x' y' : J → Space m) (hc : (c.length:ℝ) ≤ B)
    (h : ∀ i, ‖run c (ReachPad hx (x i)) - ReachPad hy (x' i)‖ ≤ δ)
    (h' : ∀ i, ‖run c (ReachPad hx (y i)) - ReachPad hy (y' i)‖ ≤ δ)
    (mid : Routed x' y' C ε) : RoutedBoth x y (2*B+C) (2*δ+ε) := by
  obtain ⟨M,hu,hv,d,hd,he⟩ := mid
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨p,hp,ep⟩ := ReachPad_place hN c
  obtain ⟨q,hq,eq⟩ := ReachPad_place hM d
  apply Routed.both
  refine ⟨max N M,hx.trans hN,hx.trans hN,p ++ q ++ dagger p,
    by rw [append_cost,append_cost,dagger_cost,hp,hq,Nat.cast_add,Nat.cast_add]
       linarith,fun i => ?_⟩
  refine sandwich_error p q _ (ReachPad (hy.trans hN) (x' i))
    _ (ReachPad (hy.trans hN) (y' i)) ?_ ?_ ?_
  · rw [← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,← map_sub,LinearIsometry.norm_map]
    exact h i
  · rw [← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,← map_sub,LinearIsometry.norm_map]
    exact h' i
  · rw [← ReachPad_comp hu hM,eq,← ReachPad_comp hv hM,← map_sub,LinearIsometry.norm_map]
    exact he i

end FourierSchur.TensorCall

end
end

-- Tensor Call Single
section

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
    (∑ j, ∑ z, ‖single k x j z‖^2) = ∑ z, ‖x z‖^2 := by
  rw [Finset.sum_eq_single k]
  · simp only [single,Pi.single_eq_same]
  · intro j _ hj; simp [single,Pi.single_eq_of_ne hj]
  · simp

theorem single_src (ha : 2 ≤ a) (k : Fin (l+1)) (x : Word k.val a → ℂ)
    (h : ∑ j, ∑ z, ‖single k x j z‖^2 = 1) :
    variableSource ha ⟨single k x,h⟩ = fixedSrc ha k x := by
  rw [variableSource,Finset.sum_eq_single k]
  · simp only [fixedSrc,single,Pi.single_eq_same]
  · intro j _ hj; simp [single,Pi.single_eq_of_ne hj]
  · simp

theorem fixed_src_smul (ha : 2 ≤ a) (k : Fin (l+1)) (x : Word k.val a → ℂ) (z : ℂ) :
    fixedSrc ha k (z • x) = z • fixedSrc ha k x := by
  simp only [fixedSrc,Finset.smul_sum,Pi.smul_apply,smul_eq_mul,smul_smul]

variable [NeZero l] [NeZero a]

def fixedDst (k : Fin (l+1)) (x : Word k.val a → ℂ) : Space (LabelWidth l a) :=
  ∑ z : SchurLabel k.val a, S k.val a x z •
    ket (code (SchurTrim.out (n:=l) ⟨k,z⟩))

def tableauState (x : VariableInput l a) : Space (LabelWidth l a) :=
  ∑ k, fixedDst k (x.val k)

theorem single_dst (k : Fin (l+1)) (x : Word k.val a → ℂ)
    (h : ∑ j, ∑ z, ‖single k x j z‖^2 = 1) :
    tableauState (⟨single k x,h⟩ : VariableInput l a) = fixedDst k x := by
  rw [tableauState,Finset.sum_eq_single k]
  · simp only [single,Pi.single_eq_same]
  · intro j _ hj; simp [fixedDst,single,Pi.single_eq_of_ne hj]
  · simp

theorem fixed_dst_smul (k : Fin (l+1)) (x : Word k.val a → ℂ) (z : ℂ) :
    fixedDst k (z • x) = z • fixedDst k x := by
  simp only [fixedDst,Finset.smul_sum,map_smul,Pi.smul_apply,smul_eq_mul,smul_smul]

theorem inverse_fixed (ha : 2 ≤ a) (c : Circuit N) (hi : InputWidth l a ≤ N)
    (ho : LabelWidth l a ≤ N)
    (he : ∀ x : VariableInput l a,
      ‖run c (ReachPad ho (tableauState x)) - ReachPad hi (variableSource ha x)‖ ≤ δ)
    (k : Fin (l+1)) (x : Word k.val a → ℂ) :
    ‖run c (ReachPad ho (fixedDst k x)) - ReachPad hi (fixedSrc ha k x)‖ ≤
      δ*‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Word k.val a))‖ := by
  let v : EuclideanSpace ℂ (Word k.val a) := WithLp.toLp 2 x
  by_cases hv : ‖v‖ = 0
  · have hx : x = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hv)
    subst x
    simp [fixedDst,fixedSrc]
  let z : ℂ := (‖v‖ : ℂ)⁻¹
  have hz : ‖z‖ = ‖v‖⁻¹ := by simp [z]
  have hn : ‖z • v‖ = 1 := by rw [norm_smul,hz,inv_mul_cancel₀ hv]
  have hx : ∑ j, ∑ y, ‖single k (z • x) j y‖^2 = 1 := by
    rw [single_norm]
    have h := congrArg (fun t : ℝ => t^2) hn
    rw [EuclideanSpace.norm_sq_eq,one_pow] at h
    exact h
  have ht := he ⟨single k (z • x),hx⟩
  rw [single_dst,single_src,fixed_dst_smul,fixed_src_smul,map_smul,map_smul,map_smul,
    ← smul_sub,norm_smul,hz] at ht
  rw [mul_comm]
  exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))).mp ht

end FourierSchur.TensorCall

end
end

-- Count Array
section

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
    ‖∑ x ∈ S, α x • branch (f x) (v x)‖ ≤ Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),← (split (flat n b)).norm_map,PiLp.norm_sq_eq_of_L2]
  let y := ∑ x ∈ S, α x • branch (f x) (v x)
  have hz (i : Bits b) : split (flat n b) y i =
      ∑ x ∈ S, α x • if i = f x then v x else 0 := by
    unfold y
    rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
    simp only [map_smul,PiLp.smul_apply,branch_at]
  rw [← sum_subset (subset_univ (S.image f)) ?_,sum_image hf.injOn]
  · refine sum_le_sum fun x hx => ?_
    rw [hz,sum_eq_single_of_mem x hx]
    · rw [if_pos rfl,norm_smul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg (α x)) (hv x)) 2
    · intro j _ hj
      rw [if_neg (hf.ne hj.symm),smul_zero]
  · intro i _ hi
    rw [hz,sum_eq_zero]
    · simp
    · intro x hx
      rw [if_neg (fun h => hi (mem_image.mpr ⟨x,hx,h.symm⟩)),smul_zero]

theorem lower (hκ : 2 ≤ κ) (h : 40*step κ^2*(2:ℝ)^b ≤ 1/2) (i : Bits b) :
    1/2 ≤ ‖signedFamily κ b i‖ := by
  obtain ⟨c,_,hc⟩ := GridFlagSigned.shared (2*κ) (by omega)
  rw [signedFamily,← hc,LinearIsometryEquiv.norm_map]
  have h₁ : (BinaryQFT.number i:ℝ)+1 ≤ 2^b := by exact_mod_cast BinaryQFT.number_lt i
  have h₂ := (deficit κ (BinaryQFT.number i) hκ).trans
    ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 40*step κ^2)).trans h)
  change 1/2 ≤ ‖GaussianPreparation.occupationState κ (BinaryQFT.number i)‖
  linarith [(abs_le.mp h₂).2]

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
        2*(m:ℝ)*factor b δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  let K := GridTensor.array (Fin m) n
  let A := GridTensor.scratch (fun _ : Fin m => t)
  let L := GridTensor.merge K A
  let R := GridTensor.array (Fin m) b
  let W := GridTensor.merge L R
  let v := fun i => clean n t (ψ i)
  let f := fun (x : Labels m b) i => (code (x i) : Bits b)
  have hv (i) : 1/2 ≤ ‖v i‖ := by
    unfold v
    rw [LinearIsometry.norm_map]
    exact hl i
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h (zeroBits b))
  obtain ⟨D,hD,he⟩ := synthesis (n:=n + t) (b:=b) W v c S f hv hδ h
    (by simpa using hsmall) univ
  refine ⟨D,?_,?_⟩
  · rw [hD,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hc
  intro α
  let out := fun x : Labels m b => clean (span m n) (aux m t) (grid ψ x)
  have h₁ (x : Labels m b) : state W (oneSlot v f ∅ x) = branch (code x) (out x) := by
    have hi := GridTensor.state_branch L R (code x) (fun i => v (f x i))
    rw [show read R (code x) = f x from GridTensor.read_code x] at hi
    have hs : oneSlot v f ∅ x = (fun i => branch (f x i) (v (f x i))) := by
      funext i
      simp [oneSlot,low]
    rw [hs]
    exact hi.trans <| congrArg (branch (code x)) (GridTensor.state_clean K A
      (fun i => ψ (code (x i))))
  have h₂ (x : Labels m b) :
      state W (oneSlot v f univ x) = branch (zeroBits (controls m b)) (out x) := by
    have hi := GridTensor.state_branch L R (zeroBits (controls m b)) (fun i => v (f x i))
    have hr : read R (zeroBits (controls m b)) = fun _ => zeroBits b := rfl
    rw [hr] at hi
    have hs : oneSlot v f univ x = (fun i => branch (zeroBits b) (v (f x i))) := by
      funext i
      simp [oneSlot,erased]
    rw [hs]
    exact hi.trans <| congrArg (branch (zeroBits (controls m b))) (GridTensor.state_clean K A
      (fun i => ψ (code (x i))))
  have hu (x : Labels m b) : ‖out x‖ ≤ 1 := by
    unfold out grid
    rw [LinearIsometry.norm_map,GridTensor.tensor_norm]
    refine prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ?_
    exact hu _
  have hh := he α
  simp only [partialState,h₁,h₂,card_univ,Fintype.card_fin] at hh
  have hp : 0 ≤ 2*(m:ℝ)*factor b δ := by unfold factor; positivity
  exact hh.trans (mul_le_mul_of_nonneg_left (branch_bound S code Encoding.inj out hu α) hp)

theorem erase (hκ : 2 ≤ κ) (h₀ : 40*step κ^2*(2:ℝ)^b ≤ 1/2)
    (hsmall : error m κ b ≤ 1) (S : Finset (Labels m b)) :
    ∃ D : Circuit (dim m κ+ancilla m κ+controls m b), D.length ≤ charge m κ b ∧
      ∀ α : Labels m b → ℂ, ‖run D (∑ x ∈ S, α x • branch (code x)
        (clean (dim m κ) (ancilla m κ) (output κ x))) -
          ∑ x ∈ S, α x • branch (zeroBits (controls m b))
            (clean (dim m κ) (ancilla m κ) (output κ x))‖ ≤
        error m κ b * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  obtain ⟨c,hc,h⟩ := CountReadout.erase κ b hκ
  exact array (signedFamily κ b) (lower hκ h₀)
    (fun _ => CountVacuum.signed_norm (2*κ) _ (by omega)) c hc h hsmall S

end FourierSchur.CountArray

end
end

-- C Two Assemble
section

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
    CTwoResult input (fun x => COneLaw.cond x (2^L)) L (s+budget.eval L) := by
  let K := Kernel L
  let g := fun x p => guess K (T x) p L a b
  refine ⟨CTwoFlow.Base m (Lane L) (precision L),CTwoRound.M (Lane L) (precision L),
    inferInstance,inferInstance,g,_,_,⟨CTwoFlow.plan K T L a b hT⟩,?_,?_,?_,?_,?_⟩
  · refine (init_le m L (m*s)).trans ?_
    rw [Nat.mul_add (m+1),Nat.add_mul m 1 s,one_mul]
    omega
  · exact (step_le L).trans (Nat.le_add_left _ _)
  · exact (base_le m L).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · exact (word_le L).trans (Nat.le_add_left _ _)
  · intro x p i
    have hn : 0 < n := (Nat.zero_lt_of_lt i.isLt).trans_le x.le
    obtain ⟨hx,he⟩ := hc x
    obtain ⟨h₀,h₁⟩ := conditional_bounds x hN p i
    exact CTwoAccuracy.accuracy K (T x) hx (CTwoSize.size hn x.le hN)
      p i a b h₀.le h₁.le (he p i)

end FourierSchur.CTwoAssemble

end
end

-- C Build Lists Input
section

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
    (sites s hN k).x = s.nodes k := rfl

def encoded (L : ℕ) : RawInput m L :=
  fun i =>
    (fun b => BitVec.ofNat _ (if b then ((n:ℤ)+s.coord i).toNat else ((n:ℤ)-s.coord i).toNat),
     fun b => decide (0 < rank b (s.ix.symm i).2))

theorem encoded_flag (L : ℕ) (k : Fin s.count) (i : Fin (s.len k)) (b : Bool) :
    (encoded s L (s.ix ⟨k,i⟩)).2 b = decide (0 < rank b i) :=
  congrArg (fun x : Σ k, Fin (s.len k) => decide (0 < rank b x.2))
    (s.ix.symm_apply_apply ⟨k,i⟩)

theorem encoded_tick (hN : 32*n ≤ 2^L) (k : Fin s.count) (i : Fin (s.len k)) (b : Bool) :
    ((encoded s L (s.ix ⟨k,i⟩)).1 b).toNat = (sites s hN k).tick b i := by
  have hb := (sites s hN k).cap b i
  have ht : (sites s hN k).tick b i < 2^(L+2) := hb.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  simp only [encoded,s.coord_ix,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ht

theorem encoded_powers (hN : 32*n ≤ 2^L) (k : Fin s.count) (i : Fin (s.len k))
    (b : Bool) (a : Deg L) :
    ((CBuildPower.site L ((encoded s L (s.ix ⟨k,i⟩)).1 b)).2 a).toNat =
      (sites s hN k).tick b i ^ a.val := by
  have ht := encoded_tick s hN k i b
  rw [CBuildPower.site_eq _ (ht.le.trans ((sites s hN k).cap b i)),ht]

theorem rank_prev (b : Bool) (i : Fin m) (h : rank b i ≠ 0) :
    ∃ j : Fin m, rank b i = rank b j + 1 := by
  cases b
  · simp only [rank,Bool.false_eq_true,if_false] at h
    exact ⟨⟨i.val+1,by omega⟩,by simp [rank]; omega⟩
  · simp only [rank,if_true] at h
    exact ⟨⟨i.val-1,by omega⟩,by simp [rank]; omega⟩

def previous (b : Bool) (i : Fin m) : Fin m :=
  if h : rank b i ≠ 0 then (rank_prev b i h).choose else i

theorem previous_of {b : Bool} {i j : Fin m} (h : rank b i = rank b j + 1) :
    previous b i = j := by
  have he : rank b i ≠ 0 := by omega
  rw [previous,dif_pos he]
  exact (rank_eq (b:=b)).mp (Nat.succ.inj ((rank_prev b i he).choose_spec.symm.trans h))

theorem link (k : Fin s.count) (b : Bool) {i j : Fin (s.len k)}
    (h : rank b i = rank b j + 1) :
    rank b (s.ix ⟨k,i⟩) = rank b (s.ix ⟨k,j⟩) + 1 := by
  have hi := (s.ix ⟨k,i⟩).isLt
  have hj := (s.ix ⟨k,j⟩).isLt
  rw [s.ix_order] at hi hj
  cases b <;> simp only [rank,Bool.false_eq_true,if_false,if_true,s.ix_order] at h ⊢ <;> omega

end FourierSchur.CBuildLists

end
end

-- C Build Power Args
section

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
    val (bottom L s (z,q)) = lower A b i (rep A b i s) := by
  obtain ⟨j,hj,he,ht⟩ := h.live hs hl
  have hr := rep_lower A hj
  rw [he] at hr
  rw [bottom,val_ofNatWord (tick_le (L_pos A.large)),CBuildCell.base_value,hr]
  change (left L z.1.toNat (q s).2.1.toNat : ℝ) = _
  rw [hz,← ht]
  rfl

theorem args_lower (c : Bool) (h : Good A b i q) (hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) :
    val (evalArgs L c b s (z,q)).1 = lower A b i (rep A b i s) :=
  bottom_eq h hz hs hl

theorem tick_bound (h : 1 ≤ L) (u : Tick L) :
    |val (ofNatWord (p L) u)| ≤ 2^(p L) := by
  rw [val_ofNatWord (tick_le h),abs_of_nonneg (by positivity)]
  exact_mod_cast u.isLt.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (tick_le h))

theorem gap_eq (δ : Scalar L) (r : ℝ) (he : val δ = r * signed 1 b) (hr : |r| ≤ 1/2)
    (h : Good A b i q) (hz : z.1.toNat = A.tick b i) (hs : s ≠ none)
    (hl : (q s).1 = true) :
    val (args L δ s (z,q)).2.1 = gap A b i (rep A b i s) r := by
  have hL := L_pos A.large
  let x := ofNatWord (p L) z.1
  let y := bottom L s (z,q)
  have hx : |val x| ≤ 2^(p L) := tick_bound hL z.1
  have hy : |val y| ≤ 2^(p L) := tick_bound hL (CBuildCell.base L (z.1,(q s).2.1))
  have hd : |val δ| ≤ 1/2 := by
    rw [he,abs_mul,show |signed 1 b| = 1 by cases b <;> norm_num [signed],mul_one]
    exact hr
  have hw : 1 ≤ (2:ℝ)^(p L) := one_le_pow₀ (by norm_num)
  have h₁ := abs_add_le (val x) (val δ)
  have h₂ : val (x + δ) = val x + val δ := val_add (by linarith)
  have h₃ : val (x + δ - y) = val (x + δ) - val y := by
    apply val_sub
    rw [h₂]
    linarith [abs_sub (val x + val δ) (val y)]
  change val (x + δ - y) = _
  rw [h₃,h₂,he,mul_comm r]
  unfold x y
  rw [bottom_eq h hz hs hl,val_ofNatWord (tick_le hL),hz]
  rfl

theorem args_gap (c : Bool) (h : Good A b i q) (hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) :
    val (evalArgs L c b s (z,q)).2.1 = gap A b i (rep A b i s) (scale L c) :=
  gap_eq _ _ (offset_eq (L_pos A.large) c b) (scale_bound A.geom.big c) h hz hs hl

theorem zero_gap (h : Good A b i q) (hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) :
    val (evalZero L b s (z,q)).2.1 = gap A b i (rep A b i s) 0 :=
  gap_eq 0 0 (by simp [val]) (by norm_num) h hz hs hl

theorem args_unit (c : Bool) (h : Good A b i q) (_hz : z.1.toNat = A.tick b i)
    (hs : s ≠ none) (hl : (q s).1 = true) (a : Deg L) :
    val ((evalArgs L c b s (z,q)).2.2 a) = CFourLog.unit A i (b,s) a.val := by
  change val (units L s (z,q) a) = _
  simp only [units,if_neg hs,hl,if_true,val_ofNatWord (power_le (L_pos A.large))]
  rw [h.members hs a]
  simp [CFourLog.unit,moment]

theorem args_empty (c b : Bool) (s : Code L) (z : SiteInfo L) (q : SlotState L)
    (h : s = none ∨ (q s).1 = false) (a : Deg L) :
    val ((evalArgs L c b s (z,q)).2.2 a) = 0 := by
  change val (units L s (z,q) a) = 0
  rcases h with h|h <;> simp [units,h,val]

end FourierSchur.CBuildPower

end
end

-- C Build Power Cost
section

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
      (2+a*(w*2+16*(w+1)^3)) := by
  have hz : HasCost (fun t : BitVec n => BitVec.ofNat w t.toNat) (w*2) := by
    have he : (fun t : BitVec n => BitVec.ofNat w t.toNat) = fun t => t.setWidth w := by
      funext t
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    rw [he]
    exact ElementaryBits.zero_extend n w
  induction a with
  | zero =>
    simp only [pow_zero,zero_mul,add_zero]
    exact HasCost.const _ _
  | succ a ih =>
    simp only [pow_succ _ a,BitVec.ofNat_mul]
    exact ((BitArithmetic.mul w).comp (ih.pair hz)).mono (by rw [Nat.succ_mul a]; omega)

def siteCost (L : ℕ) :=
  let w := 500*L^2+2
  (degree L+1)*(2 + degree L*(w*2+16*(w+1)^3))

theorem site_raw (L : ℕ) : HasCost (site L) (siteCost L) := by
  let w := 500*L^2+2
  have hm (a : Deg L) : HasCost (fun t : Tick L => BitVec.ofNat w (t.toNat ^ a.val))
      (2 + degree L*(w*2+16*(w+1)^3)) :=
    (power_cost (L+2) w a.val).mono (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ a.isLt)) _)
  have hp := HasCost.tabulate (f := fun a : Deg L =>
    fun t : Tick L => BitVec.ofNat w (t.toNat ^ a.val)) hm
  have h := (HasCost.id (Tick L)).pair hp
  rw [show Fintype.card (Deg L) = degree L + 1 from Fintype.card_fin _,zero_add] at h
  exact h

theorem natural_cost (r n : ℕ) :
    HasCost (fun x : BitVec n => ofNatWord r x) (cost r) := by
  unfold ofNatWord
  refine ((BitArithmetic.mul _).comp
    ((ElementaryBits.zero_extend n _).pair (HasCost.const _ _))).mono ?_
  unfold cost
  ring_nf
  omega

theorem tick_cost (L : ℕ) : HasCost (fun x : Input L => x.1.1) 0 :=
  (HasCost.fst (Tick L) (Powers L)).comp (HasCost.fst (SiteInfo L) (SlotState L))

theorem entry_cost (L : ℕ) (s : Code L) : HasCost (fun x : Input L => x.2 s) 0 :=
  (HasCost.snd (SiteInfo L) (SlotState L)).get s

theorem witness_cost (L : ℕ) (s : Code L) :
    HasCost (fun x : Input L => (x.2 s).2.1) 0 :=
  (HasCost.fst (Tick L) (Powers L)).comp
    ((HasCost.snd Bool (SiteInfo L)).comp (entry_cost L s))

def bottomCost (L : ℕ) := CBuildCell.baseCost L + cost (p L)

theorem bottom_cost (L : ℕ) (s : Code L) : HasCost (bottom L s) (bottomCost L) := by
  have ht := (CBuildCell.base_raw L).comp ((tick_cost L).pair (witness_cost L s))
  have hn := (natural_cost (p L) (L+2)).comp ht
  simp only [zero_add] at hn
  exact hn

def unitCost (L : ℕ) := cost (p L) + 2 + (2*p L+4)*3

theorem unit_cost (L : ℕ) (s : Code L) (a : Deg L) :
    HasCost (fun x : Input L => units L s x a) (unitCost L) := by
  have h := (HasCost.snd Bool (SiteInfo L)).comp (entry_cost L s)
  have hu := ((HasCost.snd (Tick L) (Powers L)).comp h).get a
  have ha := (HasCost.fst Bool (SiteInfo L)).comp (entry_cost L s)
  have hf := (natural_cost (p L) (500*L^2+2)).comp hu
  have hz := HasCost.const (Input L) (0 : Scalar L)
  by_cases hs : s = none
  · simp only [units,if_pos hs]
    exact hz.mono (by unfold unitCost; omega)
  · simp only [units,if_neg hs]
    have hk := (RoutingCircuit.select (Scalar L)).comp (ha.pair (hf.pair hz))
    simp only [zero_add] at hk
    exact hk

def gapCost (L : ℕ) :=
  ((cost (p L)+2+cost (p L))+bottomCost L)+cost (p L)

theorem gap_cost (L : ℕ) (δ : Scalar L) (s : Code L) :
    HasCost (fun x : Input L => (args L δ s x).2.1) (gapCost L) := by
  have ht := (natural_cost (p L) (L+2)).comp (tick_cost L)
  have ha := (add_cost (p L)).comp (ht.pair (HasCost.const _ δ))
  have hg := (sub_cost (p L)).comp (ha.pair (bottom_cost L s))
  simp only [zero_add] at hg
  exact hg

def argsCost (L : ℕ) := bottomCost L+(gapCost L+(degree L+1)*unitCost L)

theorem args_cost (L : ℕ) (δ : Scalar L) (s : Code L) :
    HasCost (args L δ s) (argsCost L) := by
  have hu := HasCost.tabulate (f := fun a x => units L s x a) (unit_cost L s)
  rw [show Fintype.card (Deg L) = degree L+1 from Fintype.card_fin _] at hu
  exact (bottom_cost L s).pair ((gap_cost L δ s).pair hu)

end FourierSchur.CBuildPower

end
end

-- C Build Scan Gate
section

/-! # C.4. Circuit costs of selecting representatives and accumulating power sums -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourSlots CFourCoeff CFourNumeric BitCircuit Finset
open scoped Classical

variable {L c : ℕ}

theorem tile_cost (L : ℕ) : HasCost (tile L) (CBuildCell.budget.eval L) := by
  have he : tile L = CBuildCell.hot L := by
    funext p s
    rcases s with _ | ⟨e,a⟩ <;> rfl
  rw [he]
  exact CBuildCell.hot_cost L

theorem site_cost (L : ℕ) : HasCost (fun x : Input L => x.2.1) 0 :=
  (HasCost.fst (Tick L) (Powers L)).comp (HasCost.snd (SlotState L) (SiteInfo L))

theorem old_cost (s : Code L) : HasCost (fun x : Input L => x.1 s) 0 :=
  (HasCost.fst (SlotState L) (SiteInfo L)).get s

theorem data_cost (s : Code L) : HasCost (fun x : Input L => (x.1 s).2) 0 :=
  (HasCost.snd Bool (SiteInfo L)).comp (old_cost s)

theorem tick_cost (s : Code L) : HasCost (fun x : Input L => (x.1 s).2.1) 0 :=
  (HasCost.fst (Tick L) (Powers L)).comp (data_cost s)

theorem old_power_cost (s : Code L) (a : Deg L) :
    HasCost (fun x : Input L => (x.1 s).2.2 a) 0 :=
  ((HasCost.snd (Tick L) (Powers L)).comp (data_cost s)).get a

theorem route_slot_cost (h : HasCost (tile L) c) (s : Code L) :
    HasCost (fun x => route L x s) c := by
  simpa only [route,zero_add] using h.comp ((site_cost L).pair (tick_cost s))

theorem hit_cost (h : HasCost (tile L) c) (t s : Code L) :
    HasCost (fun x => hit L x t s) (c+1) := by
  have h0 := (HasCost.fst Bool (SiteInfo L)).comp (old_cost s)
  simpa only [hit,zero_add] using BitArithmetic.gate (· && ·) h0 ((route_slot_cost h s).get t)

theorem pick_cost (h : HasCost (tile L) c) (t : Code L) (l : List (Code L)) :
    HasCost (fun x => pick L x t l) (2 + l.length * (c+1+2+(1+(L+2))*3)) := by
  induction l with
  | nil =>
    simp only [pick,List.length_nil,zero_mul,add_zero]
    exact (HasCost.const (Input L) false).pair (site_cost L)
  | cons s l ih =>
    have hw : width (Bool × Tick L) = 1+(L+2) := rfl
    have h1 := (HasCost.const (Input L) true).pair (tick_cost s)
    have h2 := (RoutingCircuit.select (Bool × Tick L)).comp
      ((hit_cost h t s).pair (h1.pair ih))
    rw [hw] at h2
    simp only [pick,List.length_cons,Nat.succ_mul]
    exact h2.mono (by omega)

theorem term_cost (h : HasCost (tile L) c) (t : Code L) (a : Deg L) (s : Code L) :
    HasCost (fun x : Input L => if hit L x t s then (x.1 s).2.2 a else 0)
      (c+1+2+(500*L^2+2)*3) :=
  (RoutingCircuit.select (Power L)).comp
    ((hit_cost h t s).pair ((old_power_cost s a).pair (HasCost.const _ (0 : Power L))))

theorem sum_cost {I A : Type} [Encoding A] {w : ℕ} (f : I → A → BitVec w)
    (h : ∀ i, HasCost (f i) c) (S : Finset I) :
    HasCost (fun x => ∑ i ∈ S, f i x) (2+S.card*(c+8*(w+1)^2)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,zero_mul,add_zero]
    exact HasCost.const A (0 : BitVec w)
  | @insert i S hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((BitArithmetic.add w).comp ((h i).pair ih)).mono (by omega)

def sumPrice {R : Type*} [CommSemiring R] (L c : R) : R :=
  2 + ((L+1)*3+1) * (c+1+2+(500*L^2+2)*3+8*((500*L^2+2)+1)^2)

def pickPrice {R : Type*} [CommSemiring R] (L c : R) : R :=
  2 + ((L+1)*3+1) * (c+1+2+(1+(L+2))*3)

theorem code_card (L : ℕ) : Fintype.card (Code L) = (L+1)*3+1 := by simp [Code]

theorem total_cost (h : HasCost (tile L) c) (t : Code L) (a : Deg L) :
    HasCost (fun x => total L x t a) (sumPrice L c) := by
  have hs := sum_cost (fun s (x : Input L) =>
    if hit L x t s then (x.1 s).2.2 a else 0) (term_cost h t a) univ
  rw [card_univ,code_card] at hs
  exact hs

theorem pick_all_cost (h : HasCost (tile L) c) (t : Code L) :
    HasCost (fun x => pick L x t univ.toList) (pickPrice L c) := by
  have hs := pick_cost h t univ.toList
  rw [length_toList,card_univ,code_card] at hs
  exact hs

end FourierSchur.CBuildScan

end
end

-- C Build Scan Step
section

/-! # C.4. Merging directional cells and their moments in fixed-width registers -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff Finset
open scoped Classical

variable {m L : ℕ} {A : Sites m L} {b : Bool} {i j k : Fin m} {s t : Code L}
variable {q : SlotState L}

theorem prior (hij : rank b i = rank b j + 1) (ht : t ≠ none) :
    k ∈ bucket A b i t ↔ rank b k ≤ rank b j ∧ slot A b i k = t := by
  constructor
  · intro hk
    have := strict ht hk
    exact ⟨by omega,(mem_bucket.mp hk).2⟩
  · rintro ⟨hk,h⟩
    exact mem_bucket.mpr ⟨by omega,h⟩

theorem reindex (z : SiteInfo L) (h : Good A b j q) (hij : rank b i = rank b j+1)
    (hz : z.1.toNat = A.tick b i) (ht : t ≠ none) (f : Fin m → ℕ) :
    (∑ s, if hit L (q,z) t s then ∑ k ∈ bucket A b j s, f k else 0) =
      ∑ k ∈ bucket A b i t, f k := by
  let S := univ.filter fun k : Fin m => rank b k ≤ rank b j
  have he : bucket A b i t = S.filter (fun k => slot A b i k = t) := by
    ext k
    rw [prior hij ht]
    simp [S]
  rw [he,sum_filter,← sum_fiberwise S (slot A b j)]
  refine sum_congr rfl fun s _ => ?_
  have hb : S.filter (fun k => slot A b j k = s) = bucket A b j s := by
    ext k
    simp [S,bucket]
  rw [hb]
  by_cases hs : hit L (q,z) t s = true
  · rw [if_pos hs]
    exact sum_congr rfl fun k hk => (if_pos ((hit_slot z h (by omega) hz t hk).mp hs)).symm
  rw [if_neg hs]
  exact (sum_eq_zero fun k hk => if_neg (fun he =>
    hs ((hit_slot z h (by omega) hz t hk).mpr he))).symm

theorem total_eq (z : SiteInfo L) (h : Good A b j q) (hij : rank b i = rank b j+1)
    (hz : z.1.toNat = A.tick b i) (ht : t ≠ none) (a : Deg L) :
    (total L (q,z) t a).toNat = ∑ k ∈ bucket A b i t, A.tick b k ^ a.val := by
  let f := fun k => A.tick b k ^ a.val
  have he : total L (q,z) t a = ((∑ k ∈ bucket A b i t, f k : ℕ) : Power L) := by
    rw [← reindex z h hij hz ht f,Nat.cast_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : hit L (q,z) t s = true
    · rw [if_pos hs,if_pos hs]
      change (q s).2.2 a = ((∑ k ∈ bucket A b j s, A.tick b k ^ a.val : ℕ) : Power L)
      rw [← h.values]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.natCast_eq_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (BitVec.isLt _)]
    rw [if_neg hs,if_neg hs,Nat.cast_zero]
  rw [he,BitVec.natCast_eq_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sum_bound A b _ a)]

theorem step_slot (z : SiteInfo L) (h : Good A b j q) (hij : rank b i = rank b j+1)
    (hz : z.1.toNat = A.tick b i) (t : Code L) :
    ((step L (q,z) t).1 = true ↔ (bucket A b i t).Nonempty) ∧
    ∃ k, rank b k ≤ rank b i ∧ A.tick b k = (step L (q,z) t).2.1.toNat ∧
      (if (step L (q,z) t).1 then slot A b i k = t else k = i) := by
  by_cases ht : t = none
  · subst t
    simp [step,bucket_none]
    exact ⟨i,le_rfl,hz.symm,own A b i⟩
  have hij' : rank b j < rank b i := by omega
  rcases pick_spec (q,z) t univ.toList with ⟨hall,he⟩ | ⟨s,_,hh,he⟩
  · have h0 : ¬ (bucket A b i t).Nonempty := by
      rintro ⟨k,hk⟩
      obtain ⟨hk,hk'⟩ := (prior hij ht).mp hk
      have h1 := (hit_iff z h hij' hz (slot A b j k) t).mpr ⟨k,mem_bucket.mpr ⟨hk,rfl⟩,hk'⟩
      rw [hall _ (by simp)] at h1
      contradiction
    simp only [step,if_neg ht,he,Bool.false_eq_true,if_false]
    exact ⟨iff_of_false id h0,i,le_rfl,hz.symm,rfl⟩
  obtain ⟨k,hk,he',hr⟩ := h.witness s
  have hs : (q s).1 = true := (Bool.and_eq_true _ _).mp hh |>.1
  rw [if_pos hs] at hr
  have hkt := (hit_slot z h hij' hz t (mem_bucket.mpr ⟨hk,hr⟩)).mp hh
  have hm := (prior (A := A) hij ht).mpr ⟨hk,hkt⟩
  simp only [step,if_neg ht,he,if_true]
  exact ⟨iff_of_true trivial ⟨k,hm⟩,k,hk.trans hij'.le,he',hkt⟩

theorem step_good (z : SiteInfo L) (h : Good A b j q) (hij : rank b i = rank b j+1)
    (hz : z.1.toNat = A.tick b i) (hp : ∀ a, (z.2 a).toNat = A.tick b i ^ a.val) :
    Good A b i (step L (q,z)) := by
  refine ⟨fun s => (step_slot z h hij hz s).1,fun s => (step_slot z h hij hz s).2,?_⟩
  intro s a
  by_cases hs : s = none
  · subst s
    simp [step,bucket_none,hp]
  rw [step,if_neg hs]
  exact total_eq z h hij hz hs a

end FourierSchur.CBuildScan

end
end

-- C Build Fixed
section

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

theorem row_cost (L : ℕ) : HasCost (row L) (rowBudget.eval L) := by
  have h₁ := HasCost.fst (Word L) (Word L × Word L × Word L)
  have h₂ := HasCost.snd (Word L) (Word L × Word L × Word L)
  have hs := ((diagonal_cost L).comp h₁).pair h₂
  have hv := HasCost.tabulate (f:=raw L) (raw_cost L)
  have ht := (h₁.pair hv).comp hs
  refine ht.mono ?_
  rw [show Fintype.card (Deg L) = degree L+1 from Fintype.card_fin _]
  simp only [rowBudget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_ofNat,degree]
  apply le_of_eq
  ring

theorem row_error {m L : ℕ} (A : Sites m L) (i : Fin m) (c b : Bool) {j : Fin m}
    (hj : rank b j < rank b i) (x : rawInput L)
    (hy : |val x.1 - logSum A i (scale L c)| ≤ ((2:ℝ)^(1000*L^2))⁻¹)
    (hs : val x.2.1 = scale L c * signed 1 b)
    (hl : val x.2.2.1 = lower A b i j)
    (hd : val x.2.2.2 = gap A b i j (scale L c)) :
    |val (row L x).1 - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ ∧
    ∀ a, |val ((row L x).2 a) - CFourCoeff.raw A i c b j a| ≤ ((2:ℝ)^(500*L^2))⁻¹ := by
  have he := diagonal_error A i c _ hy
  exact ⟨he,fun a => raw_error A i c b hj a (diagonal L x.1,x.2) he hs hl hd⟩

end FourierSchur.CBuildFixed

end
end
