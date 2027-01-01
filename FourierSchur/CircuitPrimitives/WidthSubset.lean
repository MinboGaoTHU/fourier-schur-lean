import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.CircuitPrimitives.CapacityInput
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import FourierSchur.Hecke.InitialState
import FourierSchur.RepresentationTheory.PieriRule
import FourierSchur.QueryCircuits.QueryKeyBase
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.CircuitPrimitives.ShearGatesDigits
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Foundations.GateBounds
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.Uniformity.ReversibleEvaluation

-- Width Subset
section

/-! Width of an occupied block passes to any smaller set of positions. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.WidthSubset
open Tableaux WordCasimir SiteWidth SiteRestriction BlockWidth
open scoped Classical

variable {k d w : ℕ} {s t : Finset (Fin k)} {v : V k d}

theorem probe_slice (s : Finset (Fin k)) (v : V k d) (r : Fin k → Fin d → ℂ) :
    probe r v = ∑ z : Outside s d,
      (∏ b : ↥(sᶜ : Finset (Fin k)), r b.val (z b)) *
        probe (fun a => r (s.orderIsoOfFin rfl a).val) (subword s v z) := by
  simp only [probe,Finset.mul_sum,subword_apply]
  rw [← Equiv.sum_comp (wordEquiv s).symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [← Finset.prod_compl_mul_prod s,← Finset.prod_coe_sort sᶜ,← Finset.prod_coe_sort s]
  congr 1
  · exact Finset.prod_congr rfl fun b _ => congrArg (r b.val) (outside s z u b)
  · rw [← Equiv.prod_comp (s.orderIsoOfFin rfl).toEquiv]
    exact Finset.prod_congr rfl fun b _ =>
      congrArg (r (s.orderIsoOfFin rfl b).val) (selected s z u b)

def index (h : t ⊆ s) (a : Fin t.card) : Fin s.card :=
  (s.orderIsoOfFin rfl).symm ⟨(t.orderIsoOfFin rfl a).val,h (t.orderIsoOfFin rfl a).property⟩

theorem index_val (h : t ⊆ s) (a : Fin t.card) :
    (s.orderIsoOfFin rfl (index h a)).val = (t.orderIsoOfFin rfl a).val := by
  rw [index,OrderIso.apply_symm_apply]

theorem index_injective (h : t ⊆ s) : Function.Injective (index h) := by
  intro a b he
  apply (t.orderIsoOfFin rfl).injective
  apply Subtype.ext
  rw [← index_val h,← index_val h,he]

theorem subset (hv : Bound s w v) (h : t ⊆ s) : Bound t w v := by
  intro x
  apply (width_iff _ _).mpr
  intro U y b hy
  let r (i : Fin t.card) := U.val (y i)
  change probe r (subword t v x) = 0
  rw [← probe_subword,probe_slice s]
  apply Finset.sum_eq_zero
  intro z _
  apply mul_eq_zero_of_right
  let A := Finset.univ.filter fun i => y i = b
  apply probe_zero (hv z) U _ (A.image (index h)) b
  · rw [Finset.card_image_of_injective _ (index_injective h)]
    exact hy
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [index_val,restricted_at]
    exact congrArg U.val (Finset.mem_filter.mp hi).2

end FourierSchur.WidthSubset

end
end

-- Init Flag
section

/-! # Algorithm 5.3. Initialization with the collision flag and retained permutation -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.InitFlag
open Tableaux Matrix InitSlots
open AlphabetMask (Pair)

variable {k d : ℕ}

abbrev Register (k d : ℕ) := Pair k d ⊕ (Perm k × Pair k d)

def label (g : Perm k) (x : Word k d) : Register k d :=
  if Function.Injective x then Sum.inl (move g x,x)
  else Sum.inr (g,move g x,x)

theorem label_eq (g h : Perm k) (x y : Word k d) :
    label g x = label h y ↔ g = h ∧ x = y := by
  constructor
  · intro e
    unfold label at e
    split at e <;> split at e
    · rename_i hx hy
      obtain ⟨ea,eb⟩ := Prod.mk.inj (Sum.inl.inj e)
      subst y
      refine ⟨((recover hx g h).mp ?_).symm,rfl⟩
      rw [ea]
      exact (recover hx h h).mpr rfl
    · contradiction
    · contradiction
    · have h1 := Prod.mk.inj (Sum.inr.inj e)
      exact ⟨h1.1,(Prod.mk.inj h1.2).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def amplitude (k d : ℕ) : ℂ := ((Real.sqrt ((d : ℝ)^k)) : ℂ)⁻¹

def J (k d : ℕ) : Matrix (Register k d) (Perm k) ℂ :=
  Matrix.of fun i g => ∑ x : Word k d, if label g x = i then amplitude k d else 0

theorem J_adjoint {I : Type} (A : Matrix (Register k d) I ℂ) (g : Perm k) (i : I) :
    ((J k d)ᴴ * A) g i = ∑ x : Word k d, amplitude k d * A (label g x) i := by
  have ha : star (amplitude k d) = amplitude k d := by
    simp [amplitude]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,J,Matrix.of_apply,star_sum,apply_ite star,ha,
    star_zero,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem J_valid (g h : Perm k) (x : Word k d) :
    J k d (label g x) h = if h = g then amplitude k d else 0 := by
  by_cases he : h = g <;> simp [J,label_eq,he]

theorem J_iso (k : ℕ) (hd : 0 < d) : (J k d)ᴴ * J k d = 1 := by
  ext g h
  rw [J_adjoint,Matrix.one_apply]
  by_cases e : g = h
  · subst h
    have hw : Fintype.card (Word k d) = d^k := by simp [Word]
    have ha : amplitude k d * amplitude k d = (((d:ℂ)^k))⁻¹ := by
      rw [amplitude,← mul_inv,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by positivity)]
      simp
    simp only [J_valid,if_true,ha,Finset.sum_const,Finset.card_univ,hw,nsmul_eq_mul,
      Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne'))
  · simp [J_valid,e,Ne.symm e]

def clean {I : Type} (A : Matrix (Pair k d) I ℂ) : Matrix (Register k d) I ℂ :=
  Matrix.of fun i l => Sum.elim (fun p => A p l) (fun _ => 0) i

theorem clean_gram {I : Type} (A : Matrix (Pair k d) I ℂ) :
    (clean A)ᴴ * clean A = Aᴴ * A := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.mul_apply]
  simp [clean]

theorem clean_mul {I K : Type} [Fintype I] (A : Matrix (Pair k d) I ℂ)
    (B : Matrix I K ℂ) : clean (A * B) = clean A * B := by
  ext (i|i) j <;> simp [clean,Matrix.mul_apply]

theorem clean_at {I : Type} (A : Matrix (Pair k d) I ℂ) (g : Perm k)
    (x : Word k d) (i : I) :
    clean A (label g x) i = if Function.Injective x then A (move g x,x) i else 0 := by
  by_cases h : Function.Injective x <;> simp [clean,label,h]

theorem count (k d : ℕ) (z : ℂ) :
    (∑ x : Word k d, if Function.Injective x then z else 0) =
      ((k.factorial : ℂ) * d.choose k) * z := by
  have h : (∑ _x : Fin k ↪ Fin d, z) = ∑ x : Word k d, if Function.Injective x then z else 0 := by
    refine Fintype.sum_of_injective (fun f : Fin k ↪ Fin d => f.toFun)
      (fun _ _ he => Function.Embedding.ext (congrFun he)) _ _ ?_ ?_
    · intro x hx
      exact if_neg fun h => hx ⟨⟨x,h⟩,rfl⟩
    · intro f
      exact (if_pos f.injective).symm
  rw [← h]
  simp [Fintype.card_embedding_eq,Nat.descFactorial_eq_factorial_mul_choose]

theorem constant_column {I : Type} (A : Matrix (Pair k d) I ℂ) (g : Perm k)
    (i : I) (z : ℂ) (h : ∀ x : Word k d, Function.Injective x → A (move g x,x) i = z) :
    ((J k d)ᴴ * clean A) g i =
      ((k.factorial : ℂ) * d.choose k) * (amplitude k d * z) := by
  rw [J_adjoint,← count]
  apply Finset.sum_congr rfl
  intro x _
  rw [clean_at]
  by_cases hx : Function.Injective x
  · rw [if_pos hx,if_pos hx,h x hx]
  · rw [if_neg hx,if_neg hx,mul_zero]

end FourierSchur.InitFlag

end
end

-- Hecke Uniform
section

/-! D.5. The compression coefficient depends only on the suffix paths.
Adjacent prefix exchanges can be lifted without changing their coefficients,
and such exchanges connect any two tableaux of the same prefix shape. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeUniform
open Tableaux HeckeTensor HeckeCharacter Matrix
open HeckeInitial (J)
open YoungIrrep (colVal)
variable {k n d : ℕ} {t : ℝ}
variable {s : Shape (k+n)} {r : Shape k}

/-- The prefix path is U. -/
def Starts (P : SYT s) (U : SYT r) : Prop :=
  PrefixContents.initial k n ⟨s,P⟩ = ⟨r,U⟩

/-- The suffixes have the same ordered sequence of cell contents. -/
def Tail (k n : ℕ) {s : Shape (k+n)} (P Q : SYT s) : Prop :=
  ∀ i : Fin n, colVal P (Fin.natAdd k i) = colVal Q (Fin.natAdd k i)

theorem starts_iff (P : SYT s) (U : SYT r) :
    Starts P U ↔ ∀ i : Fin k, colVal P (Fin.castAdd n i) = colVal U i := by
  constructor
  · intro h i
    exact congrArg (fun p : HeckeUnits.Path k => colVal p.2 i) h
  · intro h
    by_contra hn
    obtain ⟨i,hi⟩ := HeckeUnits.separate hn
    exact hi (h i)

theorem unique {P Q : SYT s} {U : SYT r}
    (hp : Starts P U) (hq : Starts Q U) (he : Tail k n P Q) : P = Q := by
  apply YoungIrrep.tableau_unique
  intro i
  obtain ⟨j|j,h⟩ := finSumFinEquiv.surjective i
  · rw [← h]
    exact ((starts_iff P U).mp hp j).trans ((starts_iff Q U).mp hq j).symm
  · rw [← h]
    exact he j

theorem axial_eq {P : SYT s} {T : SYT r} (h : Starts P T) (i j : Fin k) :
    axial P (Fin.castAdd n i) (Fin.castAdd n j) = axial T i j := by
  have hc := (starts_iff P T).mp h
  exact congrArg₂ (fun a b : ℤ => a-b) (hc j) (hc i)

theorem color_swap {m : ℕ} {a : Shape m} (T U : SYT a) (i j : Fin m)
    (he : U.val = T.val.trans (Equiv.swap i j)) (z : Fin m) :
    colVal U z = colVal T (Equiv.swap i j z) := by
  simp [colVal, he]

theorem cast_swap (n : ℕ) (i j z : Fin k) :
    Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j) (Fin.castAdd n z) =
      Fin.castAdd n (Equiv.swap i j z) := by
  have h (x y : Fin k) : Fin.castAdd n x = Fin.castAdd n y ↔ x = y :=
    ⟨fun e => Fin.ext (congrArg (@Fin.val (k+n)) e), congrArg _⟩
  simp only [Equiv.swap_apply_def,h]
  split_ifs <;> rfl

theorem lift_swap {P : SYT s} {T U : SYT r} {i j : Fin k} (hp : Starts P T)
    (h : i.val+1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j)) :
    ∃ R : SYT s, Starts R U ∧ Tail k n P R ∧
      R.val = P.val.trans (Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j)) := by
  have h' : (Fin.castAdd n i).val + 1 = (Fin.castAdd n j).val := h
  have hw : CanSwap T i j := by rw [CanSwap, ← he]; exact U.property
  have hw' : CanSwap P (Fin.castAdd n i) (Fin.castAdd n j) := by
    by_contra hno
    have ha := allowed_axial T h hw
    have hb := blocked_axial P h' hno
    rw [axial_eq hp] at hb
    omega
  let R : SYT s := ⟨P.val.trans (Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j)), hw'⟩
  have hc := color_swap P R (Fin.castAdd n i) (Fin.castAdd n j) rfl
  refine ⟨R, (starts_iff _ _).mpr ?_, ?_, rfl⟩
  · intro z
    rw [hc, cast_swap, color_swap T U i j he]
    exact (starts_iff _ _).mp hp _
  · intro z
    have hz (x : Fin k) : Fin.natAdd k z ≠ Fin.castAdd n x := by
      intro e
      have e' := congrArg Fin.val e
      change k+z.val = x.val at e'
      omega
    rw [hc, Equiv.swap_apply_of_ne_of_ne (hz i) (hz j)]

theorem generator_unit {m : ℕ} {a : Shape m} (T U V : SYT a) {i j : Fin m}
    (h : i.val+1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j)) (t : ℝ) :
    HeckeForm.family t m i.val * unit T V =
      (Hecke.p t (axial T i j) : ℂ) • unit T V +
      (Hecke.offDiag t (axial T i j) : ℂ) • unit U V := by
  funext b
  by_cases hb : b = a
  · subst b
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, unit_self]
    ext X Y
    by_cases hy : Y = V
    · subst Y
      rw [Matrix.mul_single_apply_same, HeckeForm.family_entry _ _ _ h]
      have hiff : ∀ A B : SYT a, A.val = B.val ↔ A = B := fun A B => Subtype.val_inj
      simp [HeckeForm.gen, ← he, hiff, Matrix.single_apply, eq_comm]
      split_ifs <;> simp
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hy]
      simp [Ne.symm hy]
  · simp [Pi.mul_apply, unit_other _ _ hb]

theorem generator_column (ht : 0 < t) {m : ℕ} {a : Shape m} (T U V : SYT a)
    {i j : Fin m} (h : i.val+1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j)) (d : ℕ) :
    family t m d i.val * lift m d t (unit T V) =
      (Hecke.p t (axial T i j) : ℂ) • lift m d t (unit T V) +
      (Hecke.offDiag t (axial T i j) : ℂ) • lift m d t (unit U V) := by
  rw [← lift_generator _ _ ht, ← map_mul, generator_unit T U V h he, map_add, map_smul, map_smul]

def Coefficient (d : ℕ) (t : ℝ) (P Q : SYT s) (T V : SYT r) (α : ℂ) : Prop :=
  (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) = α • lift k d t (unit T V)

theorem Coefficient.adjoint {P Q : SYT s} {T V : SYT r} {α : ℂ} (ht : 0 < t)
    (hc : Coefficient d t P Q T V α) : Coefficient d t Q P V T (star α) := by
  have e := congrArg Matrix.conjTranspose hc
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_submatrix,
    HeckeCharacter.unit_star _ ht] at e
  exact e

theorem Coefficient.step {P Q R : SYT s} {T U V : SYT r} {α : ℂ} (ht : 0 < t)
    (hc : Coefficient d t P Q T V α) (hp : Starts P T)
    {i j : Fin k} (h : i.val+1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j))
    (hf : R.val = P.val.trans (Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j))) :
    Coefficient d t R Q U V α := by
  have hw : CanSwap T i j := by rw [CanSwap, ← he]; exact U.property
  have hz : (Hecke.offDiag t (axial T i j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (HeckeForm.off_pos ht T h hw).ne'
  have h' : (Fin.castAdd n i).val+1 = (Fin.castAdd n j).val := h
  have hs := (HeckeInitial.acts_family n d t h).compress (lift (k+n) (d+1) t (unit P Q))
  have hg := generator_column ht P R Q h' hf (d+1)
  simp only [Fin.val_castAdd, axial_eq hp] at hg
  unfold Coefficient at hc ⊢
  rw [hg, Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_smul,
    Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    hc, Matrix.mul_smul, generator_column ht T U V h he, smul_add,
    smul_comm α (Hecke.p t (axial T i j) : ℂ),
    smul_comm α (Hecke.offDiag t (axial T i j) : ℂ)] at hs
  exact smul_right_injective _ hz (add_left_cancel hs)

theorem Coefficient.left {P Q R : SYT s} {T U V : SYT r} {α : ℂ} (ht : 0 < t)
    (hc : Coefficient d t P Q T V α) (hp : Starts P T) (hr : Starts R U)
    (he : Tail k n P R) : Coefficient d t R Q U V α := by
  have h : ∀ W : SYT r, ∃ A : SYT s, Starts A W ∧ Tail k n P A ∧
      Coefficient d t A Q W V α := by
    refine YoungIrrep.connected _ ⟨T,P,hp,fun _ => rfl,hc⟩ ?_
    rintro W X i j h₁ h₂ ⟨A,hA,hPA,hcA⟩
    obtain ⟨B,hB,hAB,hf⟩ := lift_swap hA h₁ h₂
    exact ⟨B,hB,fun a => (hPA a).trans (hAB a),hcA.step ht hA h₁ h₂ hf⟩
  obtain ⟨A,hA,hPA,hcA⟩ := h U
  have ha := unique hA hr (fun a => (hPA a).symm.trans (he a))
  exact ha ▸ hcA

theorem Coefficient.right {P Q R : SYT s} {T U V : SYT r} {α : ℂ} (ht : 0 < t)
    (hc : Coefficient d t P Q T V α) (hq : Starts Q V) (hr : Starts R U)
    (he : Tail k n Q R) : Coefficient d t P R T U α := by
  simpa using (((hc.adjoint ht).left ht hq hr he).adjoint ht)

/-- One scalar works simultaneously for all pairs of paths with fixed
suffixes and with the same shape at the cut. -/
theorem uniform (ht : 0 < t) (d : ℕ) (P Q : SYT s) (T V : SYT r)
    (hp : Starts P T) (hq : Starts Q V) :
    ∃ α : ℂ, ∀ (A B : SYT s) (U W : SYT r), Starts A U → Starts B W →
      Tail k n P A → Tail k n Q B →
      (lift (k+n) (d+1) t (unit A B)).submatrix (J n) (J n) =
        α • lift k d t (unit U W) := by
  obtain ⟨α,hα⟩ := HeckeInitial.initial (d := d) ht P Q T V hp hq
  have hc : Coefficient d t P Q T V α := hα
  exact ⟨α,fun _ _ _ _ hA hB hPA hQB => (hc.left ht hp hA hPA).right ht hq hB hQB⟩

/-- In particular a scalar evaluated from a diagonal trace determines
the cross term with the same suffix. -/
theorem from_diagonal (ht : 0 < t) (P Q : SYT s) (T V : SYT r)
    (hp : Starts P T) (hq : Starts Q V) (he : Tail k n P Q)
    {α : ℂ} (hα : (lift (k+n) (d+1) t (unit P P)).submatrix (J n) (J n) =
      α • lift k d t (unit T T)) :
    (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) =
      α • lift k d t (unit T V) :=
  Coefficient.right ht (show Coefficient d t P P T T α from hα) hp hq he

end FourierSchur.HeckeUniform

end
end

-- Bottom Support
section

/-! # Minimum number of largest letters

Extract the weight coefficients of a primitive projection. The missing
weights have zero trace and hence all associated rows vanish. Transport
this support condition to prefixes by the content equations.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomSupport
open Tableaux HeckeTensor HeckeCharacter SchurIndependent Matrix
open AlphabetRestriction (lengths)

variable {k d n : ℕ} {t : ℝ} {s : Shape k}

def count (x : Word k d) (i : Fin d) : ℕ := (Finset.univ.filter fun j => x j = i).card

theorem character_coeffs (ht : 0 < t) (P : SYT s) (d : ℕ) :
    (∑ x : Word k d, Finsupp.single (count x) (lift k d t (unit P P) x x)) =
      ∑ G : SSYT s d, Finsupp.single (HighestWeight.weight G) (1:ℂ) := by
  apply eval_injective d
  funext v
  simp only [evalPoly,map_sum,Finsupp.linearCombination_single,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,one_mul]
  refine Eq.trans ?_ (trace_path ht v P)
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,D,Matrix.diagonal_mul,mul_comm]
  exact congrArg (· * lift k d t (unit P P) x x) (by
    change (∏ i, v i ^ count x i) = ∏ j, v (x j)
    simpa [count] using (Finset.prod_fiberwise' Finset.univ x v))

theorem last_weight (G : SSYT s (d+1)) :
    lengths s d ≤ HighestWeight.weight G (Fin.last d) := by
  apply Finset.card_le_card
  intro c hc
  have hh := (Finset.mem_filter.mp hc).2
  have hi := row_le_letter G c
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext (by simp; omega)⟩

theorem missing (ht : 0 < t) (P : SYT s) (w : Fin (d+1) → ℕ)
    (hw : w (Fin.last d) < lengths s d) :
    ∑ x : Word k (d+1), (if count x = w then lift k (d+1) t (unit P P) x x else 0) = 0 := by
  have h := congrArg (Finsupp.lapply (R:=ℂ) w) (character_coeffs ht P (d+1))
  simp only [map_sum,Finsupp.lapply_apply,Finsupp.single_apply] at h
  refine h.trans (Finset.sum_eq_zero ?_)
  intro G _
  exact if_neg (fun he => (last_weight G).not_gt (by rwa [he]))

theorem diag_pos (ht : 0 < t) (P : SYT s) (x : Word k d) :
    0 ≤ (lift k d t (unit P P) x x).re := by
  have h : lift k d t (unit P P) = lift k d t (unit P P) * (lift k d t (unit P P))ᴴ := by
    rw [unit_star d ht,unit_product]
  rw [h,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_nonneg
  intro y _
  rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem missing_diag (ht : 0 < t) (P : SYT s) (x : Word k (d+1))
    (h : count x (Fin.last d) < lengths s d) :
    (lift k (d+1) t (unit P P) x x).re = 0 := by
  have he := congrArg Complex.re (missing ht P (count x) h)
  rw [Complex.re_sum, Complex.zero_re] at he
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
    split
    · exact diag_pos ht P i
    · exact le_rfl : ∀ i ∈ (Finset.univ : Finset (Word k (d+1))),
      0 ≤ (if count i = count x then lift k (d+1) t (unit P P) i i else 0).re)).mp he
  simpa using hh x (Finset.mem_univ x)

theorem minimum (ht : 0 < t) (P Q : SYT s) (x y : Word k (d+1))
    (h : (Finset.univ.filter fun i => x i = Fin.last d).card < lengths s d) :
    lift k (d+1) t (unit P Q) x y = 0 := by
  have e : lift k (d+1) t (unit P P) =
      lift k (d+1) t (unit P Q) * (lift k (d+1) t (unit P Q))ᴴ := by
    rw [unit_star _ ht,unit_product]
  have he := missing_diag ht P x h
  rw [e,Matrix.mul_apply,Complex.re_sum] at he
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re] at he
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp he y (Finset.mem_univ y))

theorem forced_suffix {s : Shape (k+n)} (ht : 0 < t) (P : SYT s) (hn : lengths s d = n)
    (x : Word (k+n) (d+1)) (hp : ∀ i : Fin k, x (Fin.castAdd n i) ≠ Fin.last d)
    (hy : ∃ j : Fin n, x (Fin.natAdd k j) ≠ Fin.last d) :
    lift (k+n) (d+1) t (unit P P) x x = 0 := by
  obtain ⟨j,hj⟩ := hy
  apply minimum ht
  rw [hn]
  have hs : Finset.univ.filter (fun i => x i = Fin.last d) ⊆
      (Finset.univ.erase j).image (Fin.natAdd k) := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    obtain ⟨a|a,rfl⟩ := finSumFinEquiv.surjective i
    · exact (hp a he).elim
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_erase.mpr
        ⟨by intro h; subst a; exact hj he,Finset.mem_univ _⟩,rfl⟩
  refine (Finset.card_le_card hs).trans_lt (Finset.card_image_le.trans_lt ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
  have := j.isLt
  omega

end FourierSchur.BottomSupport

end
end

-- Residual Prefixes
section

/-! # Lemma D.4

The residual-shape projector is measured after fixing the mask on a
prefix of either output word. The off-diagonal entries vanish on the
full paired-tableau input space. The diagonal is an interlacing law.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ResidualPrefixes
open Tableaux HeckeEncoding PathMarginals ResidualLaw Matrix
open ResidualTrace (measure)
open HighestWeight (shapeWeight)
open AlphabetRestriction (lengths lengths_mono lengths_zero)

variable {d : ℕ} {t : ℝ}

def pullback (C : AlphabetMask.Cut 1 d (d+1)) (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ) :
    Matrix (Labels (k+n) (d+1)) (Labels (k+n) (d+1)) ℂ :=
  Matrix.of fun p r => measure C t a (marginal k n t b r p)

def smallProb {k : ℕ} (q : ℝ) (s : Shape k) (a : Fin d → ℕ) : ℝ :=
  if a ∈ Branching.below (shapeWeight s (d+1)) then
    RowCut.prob d q (lengths s) (RowCut.pad a) else 0

def largeProb {k : ℕ} (q : ℝ) (s : Shape k) (a : Fin d → ℕ) : ℝ :=
  if a ∈ Branching.below (shapeWeight s (d+1)) then
    RowCut.largeProb d q (lengths s) (RowCut.pad a) else 0

theorem params (ht : 1 < t) : 0 < t ∧ 0 < t⁻¹^2 ∧ t⁻¹^2 < 1 := by
  have hp : 0 < t := zero_lt_one.trans ht
  have hi := inv_pos.mpr hp
  exact ⟨hp,pow_pos hi 2,pow_lt_one₀ hi.le (inv_lt_one_of_one_lt₀ ht) (by decide)⟩

theorem smallest_pullback (ht : 1 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (ha : Antitone a) :
    pullback (smallest d) k n t b a =
    diagonal (fun p => (smallProb (t⁻¹^2) (prefixPath k n b p).1 a : ℂ)) := by
  obtain ⟨hp,hq,hq'⟩ := params ht
  ext p r
  rw [pullback, Matrix.of_apply, smallest_measure hp _ (prefix_height k n b r)
    hq hq' _ (marginal_supported hp _ _ _ _ _) a ha, marginal_trace hp, diagonal_apply]
  by_cases h : p = r
  · subst r
    simp [smallProb,apply_ite Complex.ofReal]
  · simp [h, Ne.symm h]

theorem smallest_at (ht : 1 < t) (k n : ℕ) (b : Bool) (p : Labels (k+n) (d+1))
    {a : RowCut.Shape} (ha : a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1)) :
    pullback (smallest d) k n t b (RowCut.trunc d a) p p =
      (RowCut.prob d (t⁻¹^2) (lengths (prefixPath k n b p).1) a : ℂ) := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  change v ∈ Branching.below (shapeWeight (prefixPath k n b p).1 (d+1)) at hv
  have hm := Branching.dominant_below (HighestWeight.shapeWeight_antitone
    (prefixPath k n b p).1 (d+1)) hv
  rw [RowCut.trunc_pad,smallest_pullback ht k n b v hm,diagonal_apply_eq,
    smallProb,if_pos hv]

theorem largest_pullback (ht : 1 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (ha : Antitone a) :
    pullback (largest d) k n t b a =
    diagonal (fun p => (largeProb (t⁻¹^2) (prefixPath k n b p).1 a : ℂ)) := by
  obtain ⟨hp,hq,hq'⟩ := params ht
  ext p r
  rw [pullback, Matrix.of_apply, largest_measure hp _ (prefix_height k n b r)
    hq hq' _ (marginal_supported hp _ _ _ _ _) a ha, marginal_trace hp, diagonal_apply]
  by_cases h : p = r
  · subst r
    simp [largeProb,apply_ite Complex.ofReal]
  · simp [h, Ne.symm h]

theorem largest_at (ht : 1 < t) (k n : ℕ) (b : Bool) (p : Labels (k+n) (d+1))
    {a : RowCut.Shape} (ha : a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1)) :
    pullback (largest d) k n t b (RowCut.trunc d a) p p =
      (RowCut.largeProb d (t⁻¹^2) (lengths (prefixPath k n b p).1) a : ℂ) := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  change v ∈ Branching.below (shapeWeight (prefixPath k n b p).1 (d+1)) at hv
  have hm := Branching.dominant_below (HighestWeight.shapeWeight_antitone
    (prefixPath k n b p).1 (d+1)) hv
  rw [RowCut.trunc_pad,largest_pullback ht k n b v hm,diagonal_apply_eq,
    largeProb,if_pos hv]

theorem residual_tail (ht : 1 < t) (k n : ℕ) (b : Bool) (p : Labels (k+n) (d+1))
    (i : Fin d) :
    (∑ a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1) with
      lengths (prefixPath k n b p).1 (i.val+1) < a i.val,
      (pullback (smallest d) k n t b (RowCut.trunc d a) p p).re) ≤
      (t⁻¹^2) ^ (i.val+1) / (1 - t⁻¹^2) := by
  obtain ⟨_,hq,hq'⟩ := params ht
  have hz := fun j (hj : d+1 ≤ j) =>
    lengths_zero _ j ((prefix_height k n b p).trans hj)
  refine Eq.trans_le ?_ (RowCut.residual_tail hq hq' i.isLt (lengths_mono _) hz)
  apply Finset.sum_congr rfl
  intro a ha
  rw [smallest_at ht _ _ _ _ (Finset.mem_filter.mp ha).1, Complex.ofReal_re]

theorem normalized (ht : 1 < t) (k n : ℕ) (b : Bool) (p : Labels (k+n) (d+1)) :
    (∑ a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1),
      pullback (smallest d) k n t b (RowCut.trunc d a) p p) = 1 ∧
    (∑ a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1),
      pullback (largest d) k n t b (RowCut.trunc d a) p p) = 1 := by
  obtain ⟨_,hq,hq'⟩ := params ht
  constructor
  · have he := congrArg Complex.ofReal (RowCut.prob_sum d hq hq'
      (lengths_mono (prefixPath k n b p).1))
    rw [Complex.ofReal_sum,Complex.ofReal_one] at he
    exact Eq.trans (Finset.sum_congr rfl (fun _ ha => smallest_at ht k n b p ha)) he
  · have he := congrArg Complex.ofReal (RowCut.largeProb_sum d hq hq'
      (lengths_mono (prefixPath k n b p).1))
    rw [Complex.ofReal_sum,Complex.ofReal_one] at he
    exact Eq.trans (Finset.sum_congr rfl (fun _ ha => largest_at ht k n b p ha)) he

end FourierSchur.ResidualPrefixes

end
end

-- Threshold Trace
section

/-! # Residual projectors for an arbitrary alphabet threshold

The retained letters keep their original weights. Varying the residual
weights independently extracts each residual central projection, so
only the total trace and the original shape are relevant.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ThresholdTrace
open Tableaux HeckeTensor HeckeCharacter Matrix
open AlphabetMask (Mask)
open HighestWeight (shapeWeight shapeWeight_antitone)
open Branching (schur)
open ResidualTrace (Good select trace_all trace_select)
open ResidualLaw (Supported)

variable {k r d c : ℕ} {t : ℝ}
variable (C : AlphabetMask.Cut r d c)

def joinLetters : Fin r ⊕ Fin d ≃ Fin c :=
  Equiv.ofBijective (Sum.elim C.l C.r) (by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (C.hl h)
      · exact (C.sep.ne i j h).elim
      · exact (C.sep.ne j i h.symm).elim
      · exact congrArg Sum.inr (C.hr.injective h)
    · intro x
      rcases C.covers x with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩)

def placed (v : Fin d → ℂ) (z : Fin r → ℂ) : Fin c → ℂ :=
  Sum.elim z v ∘ (joinLetters C).symm

theorem placed_left (v : Fin d → ℂ) (z : Fin r → ℂ) : placed C v z ∘ C.l = z := by
  funext i
  change Sum.elim z v ((joinLetters C).symm (joinLetters C (Sum.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem placed_right (v : Fin d → ℂ) (z : Fin r → ℂ) : placed C v z ∘ C.r = v := by
  funext i
  change Sum.elim z v ((joinLetters C).symm (joinLetters C (Sum.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem placed_eq (w : Fin c → ℂ) : placed C (w ∘ C.r) (w ∘ C.l) = w := by
  funext i
  rcases C.covers i with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact congrFun (placed_left C _ _) x
  · exact congrFun (placed_right C _ _) x

abbrev Slot (k r : ℕ) := Σ m : Fin (k+1), Mask k r m.val
abbrev Index (k r d : ℕ) := Σ w : Slot k r, Good w.1.val d

def compress (w : Slot k r) (M : Mat k c) : Mat w.1.val d :=
  let f := Hecke.fill C.l C.r w.2.val
  M.submatrix f f

theorem compress_mem (ht : 0 < t) (A : Blocks k) (w : Slot k r) :
    ∃ B : Blocks w.1.val, compress C w (lift k c t A) = lift w.1.val d t B := by
  have h := Hecke.split_block (t:ℂ) C.hl C.hr C.sep w.2.property w.2.property
    (HeckeSpan.span_of_lift (realization k c) ht A)
  obtain ⟨B,hB⟩ := HeckeSpan.lift_of_span (realization w.1.val d) ht h
  refine ⟨B, ?_⟩
  ext x y
  have he := congrFun (hB (Pi.single y 1)) x
  rw [HeckeSplit.inject_single C w.2, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he
  exact he

def preimage (ht : 0 < t) (A : Blocks k) (w : Slot k r) : Blocks w.1.val :=
  (compress_mem C ht A w).choose

theorem compress_eq (ht : 0 < t) (A : Blocks k) (w : Slot k r) :
    compress C w (lift k c t A) = lift w.1.val d t (preimage C ht A w) :=
  (compress_mem C ht A w).choose_spec

theorem trace_decomposition (M : Mat k c) :
    M.trace = ∑ w : Slot k r, (compress C w M).trace := by
  rw [Matrix.trace, ← Equiv.sum_comp (AlphabetMask.unpack C k), Fintype.sum_sigma,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type]
  rfl

def retained (z : Fin r → ℂ) (w : Slot k r) : ℂ :=
  ∏ i, Sum.elim z (fun _ => (1:ℂ)) (w.2.val i)

theorem compress_weight (v : Fin d → ℂ) (z : Fin r → ℂ) (w : Slot k r) (M : Mat k c) :
    compress C w (D k (placed C v z) * M) =
      retained z w • (D w.1.val v * compress C w M) := by
  have hr : Hecke.retainedWeight (placed C v z) C.l w.2.val = retained z w := by
    simp only [Hecke.retainedWeight,placed_left,retained]
  ext x y
  simp only [D,compress,submatrix_apply,diagonal_mul,Matrix.smul_apply,
    smul_eq_mul,Hecke.weight_fill _ C.l C.r w.2.property,hr,placed_right,mul_assoc]

def label (i : Index k r d) : Fin d → ℕ := shapeWeight i.2.val d

def coeff (ht : 0 < t) (A : Blocks k) (z : Fin r → ℂ) (i : Index k r d) : ℂ :=
  retained z i.1 * (preimage C ht A i.1 i.2.val).trace

theorem trace_expand (ht : 0 < t) (A : Blocks k) (v : Fin d → ℂ) (z : Fin r → ℂ) :
    (D k (placed C v z) * lift k c t A).trace =
      ∑ i : Index k r d, coeff C ht A z i * schur (label i) v := by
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
def measure (t : ℝ) (a : Fin d → ℕ) (M : Mat k c) : ℂ :=
  ∑ w : Slot k r, (lift w.1.val d t (select w.1.val a) * compress C w M).trace

theorem measure_smul (t : ℝ) (a : Fin d → ℕ) (M : Mat k c) (z : ℂ) :
    measure C t a (z • M) = z * measure C t a M := by
  have h (w : Slot k r) : compress C w (z • M) = z • compress C w M := rfl
  simp only [measure,h,Matrix.mul_smul,Matrix.trace_smul,Finset.mul_sum,smul_eq_mul]

theorem measure_expand (ht : 0 < t) (A : Blocks k) (v : Fin d → ℂ) (z : Fin r → ℂ) (a : Fin d → ℕ) :
    measure C t a (D k (placed C v z) * lift k c t A) =
      (∑ i : Index k r d, if label i = a then coeff C ht A z i else 0) * schur a v := by
  rw [measure]
  conv_rhs => rw [Fintype.sum_sigma, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [compress_weight, Matrix.mul_smul, Matrix.trace_smul, compress_eq C ht,
    ← Matrix.mul_assoc, (D_commute ht v _).symm.eq, Matrix.mul_assoc, trace_select ht,
    smul_eq_mul, ← mul_assoc, Finset.mul_sum]
  simp [label,coeff]
  exact Or.inl rfl

theorem measure_congr (ht : 0 < t) (A B : Blocks k)
    (h : ∀ w : Fin c → ℂ, (D k w * lift k c t A).trace =
      (D k w * lift k c t B).trace) (w : Fin c → ℂ) (a : Fin d → ℕ) (ha : Antitone a) :
    measure C t a (D k w * lift k c t A) = measure C t a (D k w * lift k c t B) := by
  have he (v : Fin d → ℂ) :
      (∑ i : Index k r d, coeff C ht A (w ∘ C.l) i * schur (label i) v) =
      ∑ i : Index k r d, coeff C ht B (w ∘ C.l) i * schur (label i) v := by
    rw [← trace_expand C ht A,← trace_expand C ht B,h]
  have hc := SchurIndependent.compare label label
    (fun i => shapeWeight_antitone i.2.val _) (fun i => shapeWeight_antitone i.2.val _)
    _ _ he a ha
  rw [← placed_eq C w,measure_expand C ht A,measure_expand C ht B,hc]

/-- A shape-dependent scalar, independent of both paths and the other word. -/
def law (t : ℝ) (w : Fin c → ℂ) (a : Fin d → ℕ) (s : Shape k) : ℂ :=
  let P := Classical.choice (YoungIrrep.nonempty_syt s)
  measure C t a (D k w * lift k c t (unit P P)) / schur (shapeWeight s c) w

theorem measure_supported (ht : 0 < t) (s : Shape k) (hs : height s ≤ c)
    (w : Fin c → ℂ) (M : Mat k c) (hM : Supported t (shapeWeight s c) w M)
    (hn : schur (shapeWeight s c) w ≠ 0) (a : Fin d → ℕ) (ha : Antitone a) :
    measure C t a M = M.trace * law C t w a s := by
  obtain ⟨A,rfl,hA⟩ := hM
  let z : ℂ := ∑ u : Good k c,
    if shapeWeight u.val c = shapeWeight s c then (A u.val).trace else 0
  let P := Classical.choice (YoungIrrep.nonempty_syt s)
  have hz (v : Fin c → ℂ) :
      (D k v * lift k c t A).trace = z * schur (shapeWeight s c) v := by
    have he := trace_select ht v A (shapeWeight s c)
    rwa [hA] at he
  have he (v : Fin c → ℂ) : (D k v * lift k c t A).trace =
      (D k v * lift k c t (z • unit P P)).trace := by
    rw [hz,map_smul,Matrix.mul_smul,Matrix.trace_smul,trace_path ht,
      character_eq_schur s hs,smul_eq_mul]
  rw [measure_congr C ht _ _ he w a ha, map_smul,Matrix.mul_smul,measure_smul,hz,law]
  field_simp
  rfl

open HeckeEncoding (Labels)
open PathMarginals (prefixPath marginal marginal_supported marginal_trace prefix_height)

def pullback (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ) :
    Matrix (Labels (k+n) c) (Labels (k+n) c) ℂ :=
  Matrix.of fun p u => measure C t a (marginal k n t b u p)

theorem diagonal_pullback (ht : 1 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (ha : Antitone a) :
    pullback C k n t b a =
      diagonal (fun p => law C t (ResidualLaw.weights (t⁻¹^2) c) a (prefixPath k n b p).1) := by
  have hp := zero_lt_one.trans ht
  have hq := pow_pos (inv_pos.mpr hp) 2
  have hq' : t⁻¹^2 < 1 :=
    pow_lt_one₀ (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ ht) (by decide)
  ext p u
  rw [pullback,Matrix.of_apply,measure_supported C hp _ (prefix_height k n b u) _ _
    (marginal_supported hp _ _ _ _ _) (ResidualLaw.schur_weight_ne hq hq' _ _) a ha,
    marginal_trace hp,diagonal_apply]
  by_cases h : p = u
  · subst u
    simp
  · simp [h, Ne.symm h]

end FourierSchur.ThresholdTrace

end
end

-- Small Dimension
section

/-! # A.7. Explicit content-difference formula for the induction amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallDimension
open Finset Tableaux SmallFourier SmallCorner
open scoped Classical
variable {k : ℕ} {μ : Shape k}

theorem reciprocal (μ : Shape k) (j : Down μ) :
    ∑ i : Up μ, probability μ i.val / (x i - y j) = 0 := by
  cases k with
  | zero => exact Fin.elim0 j.val
  | succ k =>
    obtain ⟨P,hp⟩ := realize j
    have h := SmallFourier.moment P
    simp only [Int.cast_sub,extra_content] at h
    rw [← hp]
    exact h

theorem probability_eq (μ : Shape k) (i : Up μ) :
    probability μ i.val = (∏ j : Down μ, (x i - y j)) /
      ∏ t ∈ univ.erase i, (x i - x t) := by
  exact recover (x (μ:=μ)) (y (μ:=μ)) (fun s => probability μ s.val)
    (SmallCorner.card μ) (x_injective μ) (y_injective μ) separate
    (SmallFourier.total μ) (reciprocal μ) i

theorem number_bound (μ : Shape k) : Fintype.card (Down μ) ≤ Nat.sqrt (2*k) := by
  unfold SmallCorner.Down
  rw [Fintype.card_subtype]
  exact corners_sqrt μ

def top (i : Up μ) := numerator (xZ (μ:=μ)) (yZ (μ:=μ)) i
def bottom (i : Up μ) := denominator (xZ (μ:=μ)) i

theorem probability_nat (i : Up μ) :
    probability μ i.val = (top i : ℝ) / (bottom i : ℝ) := by
  apply as_nat _ _ _ (probability_nonneg μ i.val)
  simp only [x_int,y_int]
  exact probability_eq μ i

theorem coefficient_nat (i : Up μ) :
    coefficient μ i.val = Real.sqrt ((top i : ℝ) / (bottom i : ℝ)) := by
  rw [coefficient,probability_nat i]

theorem positive (i : Up μ) : 0 < top i ∧ 0 < bottom i := by
  constructor
  · apply numerator_pos
    intro j h
    apply separate i j
    rw [← x_int,← y_int,h]
  · apply denominator_pos
    intro s t h
    apply x_injective μ
    rw [← x_int,← x_int t,h]

theorem fits (i : Up μ) : top i < 2^precision k ∧ bottom i < 2^precision k :=
  exact_size _ _ i (SmallCorner.card μ) (number_bound μ) x_bound y_bound

theorem ratio_bounds (i : Up μ) :
    0 < top i ∧ top i ≤ bottom i ∧ bottom i < 2^precision k := by
  have hp := (positive i).1
  have hb := (positive i).2
  have hv : probability μ i.val ≤ 1 := by
    rw [← SmallFourier.total μ]
    exact single_le_sum (f:=fun s : Up μ => probability μ s.val)
      (fun s _ => probability_nonneg _ _) (mem_univ i)
  rw [probability_nat i,div_le_iff₀ (by positivity),one_mul] at hv
  exact ⟨hp,by exact_mod_cast hv,(fits i).2⟩

end FourierSchur.SmallDimension

end
end

-- Linear Occupation Input
section

/-! The binary midpoint and the two constants retained for all iterations. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Real
namespace FourierSchur.LinearOccupationInput
open FourierSchur.ElementaryFixed FourierSchur.LinearOccupationError
open FourierSchur.LinearOccupationEval FourierSchur.LinearOccupationDAG
open FourierSchur.LinearOccupation FourierSchur.GridGaussian FourierSchur.GridCenters
open FourierSchur.GridWindow

variable {n p b : ℕ}

def coord (x : BitVec n) := 2*(x.toNat:ℝ) - (2^n-1)
def point (x : Point n) := Complex.mk (coord x.1) (coord x.2)
def ratio (h : ℝ) (u : ℕ) := h / (2 * radius u)
def gridValue (h : ℝ) (u : ℕ) (x : Point n) :=
  wave u (mid h (GridWindow.index (2^n/2) x.1.toNat),
    mid h (GridWindow.index (2^n/2) x.2.toNat))

def aux (p : ℕ) (h r : ℝ) (u : ℕ) : Aux p :=
  (quant p (ratio h u), LinearOccupationError.round p ((r:ℂ)*coeff u))

theorem coord_bound (x : BitVec n) : |coord x| ≤ 2^n := by
  have hx : (x.toNat:ℝ) + 1 ≤ 2^n := by exact_mod_cast Nat.succ_le_of_lt x.isLt
  unfold coord
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) x.toNat],by linarith⟩

theorem point_bound (x : Point n) : ‖point x‖ ≤ 2^(n+1) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [pow_succ,mul_two]
  exact add_le_add (coord_bound _) (coord_bound _)

theorem digit_exact (hn : n ≤ p) (x : BitVec n) : val (digit p x) = coord x := by
  let k := BitVec.ofNat n (2^n-1)
  have h₂ : (0:ℕ) < 2^n := by positivity
  have hk : (k.toNat:ℝ) = 2^n-1 := by
    rw [show k.toNat = 2^n-1 by rw [show k = BitVec.ofNat n (2^n-1) from rfl,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)],Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hx : (x.toNat:ℝ) ≤ 2^n := by exact_mod_cast x.isLt.le
  have hb : (2:ℝ)^n ≤ 2^p := pow_le_pow_right₀ (by norm_num) hn
  have ha : val (ofNatWord p x + ofNatWord p x) = 2*x.toNat := by
    rw [val_add,val_ofNatWord hn,two_mul]
    rw [val_ofNatWord hn,abs_of_nonneg (by positivity)]
    linarith
  unfold digit
  rw [val_sub,ha,val_ofNatWord hn,hk]
  · rfl
  · rw [ha,val_ofNatWord hn,hk]
    exact (coord_bound x).trans (by linarith [show (0:ℝ) ≤ 2^p by positivity])

theorem digits_exact (hn : n ≤ p) (x : Point n) : cv (digits p x) = point x := by
  apply Complex.ext
  · exact digit_exact hn x.1
  · exact digit_exact hn x.2

theorem mid_eq (hn : 0 < n) (h : ℝ) (x : BitVec n) :
    mid h (GridWindow.index (2^n/2) x.toNat) = coord x * (h/2) := by
  have he : 2 * (((2^n/2:ℕ)):ℝ) = 2^n := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact_mod_cast (show 2*((2^(n+1))/2) = 2^(n+1) by rw [pow_succ]; omega)
  rw [mid,GridWindow.index,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,coord,← he]
  ring

theorem formula (hn : 0 < n) (h : ℝ) (u : ℕ) (x : Point n) :
    gridValue h u x = coeff u * radial (point x * ratio h u) * base (point x * ratio h u) ^ u := by
  have hr : radius u ≠ 0 := by linarith [radius_ge u]
  rw [← wave_factor,gridValue,wave,mid_eq hn,mid_eq hn]
  congr 1
  apply Complex.ext <;> simp [point] <;> unfold ratio <;> field_simp

theorem ratio_bound {h : ℝ} (u : ℕ) (hh : 0 ≤ h) (hh' : h ≤ 1) : |ratio h u| ≤ 1 := by
  have hu := radius_ge u
  have hp : 0 < 2 * radius u := by linarith
  unfold ratio
  rw [abs_of_nonneg (div_nonneg hh hp.le),div_le_one hp]
  linarith

theorem real_near {B : ℝ} (s : Sized B p) {r : ℝ} (hr : |r| ≤ 1) :
    Near B 255 (quant p r,0) (r:ℂ) := by
  have he : (quant p r, (0:W p)) = LinearOccupationError.round p (r:ℂ) := by
    simp [LinearOccupationError.round,quant]
  rw [he]
  apply s.round
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hr.trans (one_le_pow₀ s.one)

theorem near_input {B : ℝ} (s : Sized B p) (hn : n ≤ p) (hB : (2:ℝ)^(n+1) ≤ B)
    (x : Point n) {r : ℝ} (hr : |r| ≤ 1) :
    Near B 240 (cmul (digits p x) (quant p r,0)) (point x * r) := by
  have h₁ : Near B 243 (digits p x) (point x) := by
    unfold Near err
    rw [digits_exact hn,sub_self,norm_zero]
    exact inv_nonneg.mpr (pow_nonneg s.pos.le _)
  apply Near.mul s h₁ ((real_near s hr).weaken s (by decide)) _ _ (by decide)
  · exact (point_bound x).trans (hB.trans (by nlinarith [s.one]))
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact hr.trans (one_le_pow₀ s.one)

theorem program_error {B : ℝ} {l : ℕ} (s : Sized B p)
    (hl : B^16 = 2^l) (hb : (2:ℝ)^(4*b) ≤ B) (hn : n ≤ p) (hn' : 0 < n)
    (hB : (2:ℝ)^(n+1) ≤ B) (x : Point n) (u : BitVec b)
    {h r : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (hr : |r| ≤ 1/4) :
    ‖cv (program l (x,u,aux p h r u.toNat)) - (r:ℂ) * gridValue h u.toNat x‖ ≤ err B 3 ∧
      ‖cv (program l (x,u,aux p h r u.toNat))‖ ≤ 1 := by
  have hratio := ratio_bound u.toNat hh hh'
  have hx := near_input s hn hB x hratio
  have hq : ‖point x * ratio h u.toNat‖ ≤ B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) hratio).trans ((point_bound x).trans hB)
  have hc : ‖(r:ℂ)*coeff u.toNat‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hr (coeff_bound _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have he := evaluate_error s hl hb hq hx hc (s.round (hc.trans (one_le_pow₀ s.one))) u
  have ha : ‖cv (program l (x,u,aux p h r u.toNat)) - (r:ℂ) * gridValue h u.toNat x‖ ≤ err B 3 := by
    rw [formula hn',← mul_assoc,← mul_assoc]
    exact he
  refine ⟨ha,(norm_le_norm_sub_add _ _).trans (le_trans (add_le_add ha le_rfl) ?_)⟩
  have hg : ‖gridValue h u.toNat x‖ ≤ 1 := GridMoments.occupation_modulus _ _
  have ht : err B 3 ≤ 1/2 := by
    rw [err,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith [s.lower] : 2 ≤ B).trans (by simpa using s.pow 1 3 (by decide)))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith [mul_le_of_le_one_right (abs_nonneg r) hg]

end FourierSchur.LinearOccupationInput

end
end

-- Small Reflection
section

/-! A.7. Reflections about full code subspaces using a clean, reversible
validity test. The compiled reflection and its inverse restore the
predicate workspace on every input, including the rejected ones. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallReflection
open Model BitCircuit NandCompiler Control SmallBatch SmallAmplify
open scoped InnerProductSpace
variable {n t G : ℕ} {f : Bits n → Bool} {E : Type} {X : E → Space n}

def weight (b flag : Bool) : ℂ := if b = flag then -1 else 1

theorem weight_norm (b flag : Bool) : ‖weight b flag‖ = 1 := by
  unfold weight
  split <;> simp

def phase (f : Bits n → Bool) (flag : Bool) : UnitaryOn n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun x => scalar (weight (f x) flag) (weight_norm _ _)

theorem phase_apply (f : Bits n → Bool) (flag : Bool) (v : Space n) (x : Bits n) :
    phase f flag v x = weight (f x) flag * v x := rfl

theorem phase_ket (f : Bits n → Bool) (flag : Bool) (x : Bits n) :
    phase f flag (ket x) = weight (f x) flag • ket x := by
  apply PiLp.ext
  intro i
  rw [phase_apply,PiLp.smul_apply,ket,PiLp.single_apply]
  split <;> simp_all

structure Range (X : E → Space n) (f : Bits n → Bool) : Prop where
  support : ∀ v i, f i = false → X v i = 0
  basis : ∀ i, f i = true → ∃ v, X v = ket i

theorem Range.orthogonal (h : Range X f) (z : Space n)
    (hz : ∀ v, ⟪X v,z⟫_ℂ = 0) (i : Bits n) (hi : f i = true) : z i = 0 := by
  obtain ⟨v,hv⟩ := h.basis i hi
  rw [← ExactThree.ket_inner]
  change ⟪ket i, z⟫_ℂ = 0
  rw [← hv]
  exact hz v

theorem Range.positive (h : Range X f) : Reflects (phase f false) X := by
  constructor
  · intro v
    apply PiLp.ext
    intro i
    cases hi : f i with
    | false => simp [phase_apply,hi,h.support v i hi]
    | true => simp [phase_apply,hi,weight]
  · intro z hz
    apply PiLp.ext
    intro i
    cases hi : f i with
    | false => simp [phase_apply,hi,weight]
    | true => simp [phase_apply,hi,h.orthogonal z hz i hi]

theorem Range.negative (h : Range X f) : Marks (phase f true) X := by
  constructor
  · intro v
    apply PiLp.ext
    intro i
    cases hi : f i with
    | false => simp [phase_apply,hi,h.support v i hi]
    | true => simp [phase_apply,hi,weight]
  · intro z hz
    apply PiLp.ext
    intro i
    cases hi : f i with
    | false => simp [phase_apply,hi,weight]
    | true => simp [phase_apply,hi,h.orthogonal z hz i hi]

def ImplementsOn (U : UnitaryOn n) (a B : ℕ) : Prop :=
  ∃ c : Circuit (n+a), c.length ≤ B ∧ ∀ x, run c (clean n a x) = clean n a (U x)

theorem compile (flag : Bool) (h : Realizes f t G) :
    ImplementsOn (phase f flag) (1+t) (2*G+1) := by
  let dst := right n (1+t) ∘ left 1 t
  let tmp := right n (1+t) ∘ right 1 t
  let src := left n (1+t) ∘ SignPostPhase.readWire n
  have hd : Function.Injective dst := (right_inj _ _).comp (left_inj _ _)
  have ht : Function.Injective tmp := (right_inj _ _).comp (right_inj _ _)
  have hsd : Apart src dst := fun _ _ => separate _ _ _ _
  have hst : Apart src tmp := fun _ _ => separate _ _ _ _
  have hdt : Apart dst tmp := fun i j => (right_inj _ _).ne (separate _ _ i j)
  obtain ⟨c,hc,he⟩ := h src dst tmp hd ht hsd hst hdt
  let g := DyadicFlag.signGate (dst 0) flag (-1) (by simp)
  let C := c ++ [g] ++ dagger c
  have hC (x : Bits n) :
      run C (clean n (1+t) (ket x)) = clean n (1+t) (phase f flag (ket x)) := by
    let v := join x (zeros (1+t))
    have hv : v ∘ src = code x := by
      rw [← SignPostPhase.read_bits x]
      exact funext fun i => join_left _ _ _
    have hz : ZeroOn tmp v := fun _ => join_right _ _ _
    obtain ⟨y,hy,ey,_⟩ := he x v hv hz
    have e : y (dst 0) = f x := by
      rw [ey,show v (dst 0) = false from join_right _ _ _,Bool.false_xor]
      rfl
    have hg : run [g] (ket y) = weight (f x) flag • ket y := by
      change g.act _ = _
      rw [DyadicFlag.sign_on,e]
      rfl
    unfold C
    rw [phase_ket,map_smul,clean_ket,run_append,run_append,hy,hg,map_smul,← hy,
      run_dagger,LinearIsometryEquiv.symm_apply_apply]
  refine ⟨C,by simp only [C,List.length_append,List.length_singleton,dagger_cost];omega,?_⟩
  intro v
  rw [← expand v]
  simp only [map_sum,map_smul,hC]

end FourierSchur.SmallReflection

end
end

-- Krovi Compose
section

/-! A before-and-after pair of circuits. Their layouts, widths and gates
are chosen before the subroutine is given. The middle expression is a single
wire placement of that subroutine. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.Krovi
open Model Control
variable {I : Type} {n k m N M p q : ℕ} {δ : ℝ}

theorem put (h : m ≤ N) :
    ∃ r, ∃ e : Layout N m r, ∀ (c : Circuit m) (v : Space m),
      run (place e c) (ReachPad h v) = ReachPad h (run c v) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨r,flat _ _,fun c v => by
    rw [ReachPad_add]
    exact CountLayout.active (flat m r) c v⟩

theorem extend_error {c : Circuit M} {d : Circuit N} {u : Space n} {v : Space k}
    (hn : n ≤ M) (hk : k ≤ M) (h : M ≤ N)
    (hd : ∀ x, run d (ReachPad h x) = ReachPad h (run c x))
    (he : ‖run c (ReachPad hn u) - ReachPad hk v‖ ≤ δ) :
    ‖run d (ReachPad (hn.trans h) u) - ReachPad (hk.trans h) v‖ ≤ δ := by
  rw [← ReachPad_comp hn h,← ReachPad_comp hk h,hd,← map_sub,LinearIsometry.norm_map]
  exact he

theorem error_add {c d : Circuit N} {u v w : Space N} {η : ℝ}
    (hc : ‖run c u - v‖ ≤ δ) (hd : ‖run d v - w‖ ≤ η) :
    ‖run (c ++ d) u - w‖ ≤ δ + η := by
  rw [run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run d v) _).trans (add_le_add ?_ hd)
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact hc

theorem wrap {x w : I → Space n} {y z : I → Space k} (hk : k ≤ m)
    (h₁ : Close x y p δ) (h₃ : Close z w q δ) :
    ∃ b r, ∃ e : Layout (n+b) m r, ∃ u v : Circuit (n+b),
      u.length + v.length ≤ p+q ∧
      ∀ c : Circuit m,
        (∀ i, ‖run c (ReachPad hk (y i)) - ReachPad hk (z i)‖ ≤ δ) →
        ∀ i, ‖run (u ++ place e c ++ v) (clean n b (x i)) -
          clean n b (w i)‖ ≤ δ+δ+δ := by
  obtain ⟨P,hx,hy,_,_,p₁,hp,ep⟩ := h₁
  obtain ⟨Q,hz,hw,_,_,p₃,hq,eq⟩ := h₃
  let b := P+Q+m
  have hP : P ≤ n+b := by unfold b; omega
  have hQ : Q ≤ n+b := by unfold b; omega
  have hM : m ≤ n+b := by unfold b; omega
  obtain ⟨u,hu,eu⟩ := ReachPad_place hP p₁
  obtain ⟨v,hv,ev⟩ := ReachPad_place hQ p₃
  obtain ⟨r,e,em⟩ := put hM
  refine ⟨b,r,e,u,v,by omega,fun c ec i => ?_⟩
  have e₁ := extend_error hx hy hP eu (ep i)
  have e₂ := extend_error hk hk hM (em c) (ec i)
  have e₃ := extend_error hz hw hQ ev (eq i)
  have ht := error_add (error_add e₁ e₂) e₃
  simpa only [ReachPad_add] using ht

end FourierSchur.Krovi

end
end

-- Schur Slice
section

/-! # The physical length-n block of the coherent height-d transform -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SchurSlice
open scoped Classical
open Model Tableaux GateBounds NandCompiler
variable {n d t : ℕ}

def slice {A : Fin (n+1) → Type} (x : A (Fin.last n) → ℂ)
    (j : Σ i, A i) : ℂ := if h : j.1 = Fin.last n then x (h ▸ j.2) else 0

theorem slice_load {A : Fin (n+1) → Type} [∀ i, Fintype (A i)] (E : (Σ i, A i) ↪ Bits t)
    (x : A (Fin.last n) → ℂ) :
    load E (slice x) = ∑ i, x i • ket (E ⟨Fin.last n,i⟩) := by
  have single (i : Bits t) (v : ℂ) : (PiLp.single 2 i v : Space t) = v • ket i := by
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [ket,PiLp.smul_apply,h]
  rw [load,Fintype.sum_sigma,Finset.sum_eq_single (Fin.last n)]
  · simp only [slice,dite_true,single]
  · intro i _ hi
    simp [slice,hi,single]
  · simp

abbrev Sorted (n d : ℕ) := Coset.Sorted n (Fin d)
abbrev W (n : ℕ) := (FourierCode.code n).wires

def src (x : Word n d → ℂ) (μ : Sorted n d) : Space (W n) :=
  ∑ g : Perm n, Coset.fullJ x μ g • ket ((FourierCode.code n).input ⟨Fin.last n,g⟩)

def dst (x : Word n d → ℂ) (μ : Sorted n d) : Space (W n) :=
  ∑ L : FourierLabel n, CosetJoint.image x μ L.1 L.2.1 L.2.2 •
    ket ((FourierCode.code n).output ⟨Fin.last n,L⟩)

def block (x : Word n d → ℂ) (μ : Sorted n d) : Images n → ℂ :=
  slice (A := fun i : Fin (n+1) => Perm i.val) (Coset.fullJ x μ)

theorem block_qft (x : Word n d → ℂ) (μ : Sorted n d) :
    qft YoungForm.young (block x μ) =
    slice (A:=fun i : Fin (n+1) => FourierLabel i.val) (SchurBasis.pack (CosetJoint.image x μ)) := by
  funext j
  obtain ⟨i,L⟩ := j
  by_cases h : i = Fin.last n
  · subst i
    simp only [qft,block,slice,dite_true,SchurBasis.pack,CosetJoint.image,Coset.fourier,
      SchurBasis.action,Tableaux.fourier,Matrix.of_apply,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]
  · simp [qft,block,slice,h]

theorem valid (x : Word n d → ℂ) (μ : Sorted n d) :
    (short Main.data n d).valid (src x μ) (dst x μ) := by
  refine ⟨block x μ,?_,(slice_load (FourierCode.code n).input (Coset.fullJ x μ)).symm,?_⟩
  · change ∀ L : Pairs n, ¬ height L.2.1 ≤ d → qft YoungForm.young (block x μ) L = 0
    rw [block_qft]
    rintro ⟨i,L⟩ hL
    by_cases h : i = Fin.last n
    · subst i
      simp only [slice,dite_true]
      exact SchurAssembly.support (YoungForm.young n) x μ L.1 (lt_of_not_ge hL) L.2.1 L.2.2
    · simp [slice,h]
  · change dst x μ = load (FourierCode.code n).output (qft YoungForm.young (block x μ))
    rw [block_qft,slice_load]
    rfl

theorem block_norm (x : Word n d → ℂ) (μ : Sorted n d) :
    ‖src x μ‖^2 = ∑ g, ‖Coset.fullJ x μ g‖^2 := by
  have hv : src x μ = load (FourierCode.code n).input (block x μ) :=
    (slice_load (FourierCode.code n).input (Coset.fullJ x μ)).symm
  rw [hv,SchurCode.load_norm_sq,
    Fintype.sum_sigma,Finset.sum_eq_single (Fin.last n)]
  · simp [block,slice]
  · intro i _ hi
    simp [block,slice,hi]
  · simp

theorem norm_sq (x : Word n d → ℂ) :
    (∑ μ : Sorted n d, ‖src x μ‖^2) = ‖load (SchurCode.code n d).input x‖^2 := by
  simp only [block_norm,SchurCode.load_norm_sq]
  apply Complex.ofReal_injective
  have h := Coset.fullJ_inner x x
  simpa only [Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow] using h

end FourierSchur.SchurSlice

end
end

-- Schur Variable Slice
section

/-! # The physical variable-length blocks of the coherent height-d transform -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SchurVariableSlice
open scoped Classical
open Model Tableaux GateBounds NandCompiler
variable {n d t : ℕ} (k : Fin (n+1))

def slice {A : Fin (n+1) → Type} (x : A k → ℂ)
    (j : Σ i, A i) : ℂ := if h : j.1 = k then x (h ▸ j.2) else 0

theorem slice_load {A : Fin (n+1) → Type} [∀ i, Fintype (A i)] (E : (Σ i, A i) ↪ Bits t)
    (x : A k → ℂ) :
    load E (slice k x) = ∑ i, x i • ket (E ⟨k,i⟩) := by
  have single (i : Bits t) (v : ℂ) : (PiLp.single 2 i v : Space t) = v • ket i := by
    apply PiLp.ext
    intro j
    by_cases h : j = i <;> simp [ket,PiLp.smul_apply,h]
  rw [load,Fintype.sum_sigma,Finset.sum_eq_single k]
  · simp only [slice,dite_true,single]
  · intro i _ hi
    simp [slice,hi,single]
  · simp

abbrev Sorted (k : Fin (n+1)) (d : ℕ) := Coset.Sorted k.val (Fin d)
abbrev W (n : ℕ) := (FourierCode.code n).wires

def src (x : Word k.val d → ℂ) (μ : Sorted k d) : Space (W n) :=
  ∑ g : Perm k.val, Coset.fullJ x μ g • ket ((FourierCode.code n).input ⟨k,g⟩)

def dst (x : Word k.val d → ℂ) (μ : Sorted k d) : Space (W n) :=
  ∑ L : FourierLabel k.val, CosetJoint.image x μ L.1 L.2.1 L.2.2 •
    ket ((FourierCode.code n).output ⟨k,L⟩)

def block (x : Word k.val d → ℂ) (μ : Sorted k d) : Images n → ℂ :=
  slice k (A := fun i : Fin (n+1) => Perm i.val) (Coset.fullJ x μ)

theorem block_qft (x : Word k.val d → ℂ) (μ : Sorted k d) :
    qft YoungForm.young (block k x μ) =
    slice k (A:=fun i : Fin (n+1) => FourierLabel i.val) (SchurBasis.pack (CosetJoint.image x μ)) := by
  funext j
  obtain ⟨i,L⟩ := j
  by_cases h : i = k
  · subst i
    simp only [qft,block,slice,dite_true,SchurBasis.pack,CosetJoint.image,Coset.fourier,
      SchurBasis.action,Tableaux.fourier,Matrix.of_apply,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]
  · simp [qft,block,slice,h]

theorem valid (x : Word k.val d → ℂ) (μ : Sorted k d) :
    (short Main.data n d).valid (src k x μ) (dst k x μ) := by
  refine ⟨block k x μ,?_,(slice_load k (FourierCode.code n).input (Coset.fullJ x μ)).symm,?_⟩
  · change ∀ L : Pairs n, ¬ height L.2.1 ≤ d → qft YoungForm.young (block k x μ) L = 0
    rw [block_qft]
    rintro ⟨i,L⟩ hL
    by_cases h : i = k
    · subst i
      simp only [slice,dite_true]
      exact SchurAssembly.support (YoungForm.young k.val) x μ L.1 (lt_of_not_ge hL) L.2.1 L.2.2
    · simp [slice,h]
  · change dst k x μ = load (FourierCode.code n).output (qft YoungForm.young (block k x μ))
    rw [block_qft,slice_load]
    rfl

theorem block_norm (x : Word k.val d → ℂ) (μ : Sorted k d) :
    ‖src k x μ‖^2 = ∑ g, ‖Coset.fullJ x μ g‖^2 := by
  have hv : src k x μ = load (FourierCode.code n).input (block k x μ) :=
    (slice_load k (FourierCode.code n).input (Coset.fullJ x μ)).symm
  rw [hv,SchurCode.load_norm_sq,
    Fintype.sum_sigma,Finset.sum_eq_single k]
  · simp [block,slice]
  · intro i _ hi
    simp [block,slice,hi]
  · simp

theorem norm_sq (x : Word k.val d → ℂ) :
    (∑ μ : Sorted k d, ‖src k x μ‖^2) = ‖load (SchurCode.code k.val d).input x‖^2 := by
  simp only [block_norm,SchurCode.load_norm_sq]
  apply Complex.ofReal_injective
  have h := Coset.fullJ_inner x x
  simpa only [Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow] using h

end FourierSchur.SchurVariableSlice

end
end

-- Small Convert Bridge
section

/-! Enclose a norm-approximate circuit in two exact changes of encoding
without increasing its error. Circuit length is independent of padding. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.SmallConvert
open Model NandCompiler
variable {X : Type} {n m k N p q : ℕ}
variable {x y : X → Space n} {u : X → Space m} {v : X → Space k}

theorem enclose (s : Reach x u p) (t : Reach v y q)
    (a : m ≤ N) (b : k ≤ N) (c : Circuit N) (err : X → ℝ)
    (he : ∀ i, ‖run c (ReachPad a (u i))-ReachPad b (v i)‖ ≤ err i) :
    ∃ z, ∃ d : Circuit (n+z), d.length ≤ p+c.length+q ∧
      ∀ i, ‖run d (clean _ z (x i))-clean _ z (y i)‖ ≤ err i := by
  obtain ⟨l,hx,hu,_,_,f,hf,ef⟩ := s
  obtain ⟨r,hv,hy,_,_,g,hg,eg⟩ := t
  have hl : l ≤ max l (max N r) := le_max_left _ _
  have hr : r ≤ max l (max N r) := le_max_of_le_right (le_max_right _ _)
  have hc : N ≤ max l (max N r) := le_max_of_le_right (le_max_left _ _)
  obtain ⟨z,ez⟩ := Nat.exists_eq_add_of_le (hx.trans hl)
  rw [ez] at hl hr hc
  obtain ⟨f',hf',ef'⟩ := ReachPad_place hl f
  obtain ⟨g',hg',eg'⟩ := ReachPad_place hr g
  obtain ⟨c',hc',ec'⟩ := ReachPad_place hc c
  refine ⟨z,f'++c'++g',by rw [append_cost,append_cost,hf',hc',hg'];omega,fun i => ?_⟩
  have h : run g' (ReachPad (b.trans hc) (v i)) = clean n z (y i) := by
    rw [← ReachPad_comp hv hr,eg',eg,ReachPad_comp,ReachPad_add]
  rw [run_append,run_append,← h,← map_sub,(run g').norm_map,
    ← ReachPad_add,← ReachPad_comp hx hl,ef',ef,ReachPad_comp,
    ← ReachPad_comp a hc,ec',← ReachPad_comp b hc,← map_sub,LinearIsometry.norm_map]
  exact he i

end FourierSchur.SmallConvert

end
end

-- Small Digits Run
section

/-! Serial composition with independent gate and width accounting, and
an error proportional to the norm of the original input. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
namespace FourierSchur.SmallDigits
open Model
variable {n m t N M G H : ℕ} {δ ε : ℝ} {X : Type}
  {x : X → Space n} {y : X → Space m} {z : X → Space t} {r : X → ℝ}

def Runs (x : X → Space n) (y : X → Space m) (r : X → ℝ) (N G : ℕ) (δ : ℝ) : Prop :=
  ∃ hi : n ≤ N, ∃ ho : m ≤ N, ∃ c : Circuit N, c.length ≤ G ∧
    ∀ v, ‖run c (ReachPad hi (x v)) - ReachPad ho (y v)‖ ≤ δ * r v

theorem Runs.pad (h : Runs x y r N G δ) (hN : N ≤ M) : Runs x y r M G δ := by
  obtain ⟨hi,ho,c,hc,ec⟩ := h
  obtain ⟨d,hd,ed⟩ := ReachPad_place hN c
  refine ⟨hi.trans hN,ho.trans hN,d,hd.trans_le hc,fun v => ?_⟩
  have e := ec v
  rw [← ReachPad_comp hi hN,← ReachPad_comp ho hN,ed,← map_sub,LinearIsometry.norm_map]
  exact e

theorem Runs.thenRun (h : Runs x y r N G δ) (g : Runs y z r M H ε) :
    Runs x z r (max N M) (G+H) (δ+ε) := by
  obtain ⟨hi,hu,c,hc,ec⟩ := h.pad (le_max_left N M)
  obtain ⟨_,ho,d,hd,ed⟩ := g.pad (le_max_right N M)
  refine ⟨hi,ho,c++d,by rw [List.length_append]; exact Nat.add_le_add hc hd,fun v => ?_⟩
  rw [run_append,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run d (ReachPad hu (y v))) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add (ec v) (ed v)

theorem Runs.exactEnd (h : Runs x y r N G δ) (ht : t ≤ N)
    (d : Circuit N) (hd : d.length ≤ H)
    (ed : ∀ (hm : m ≤ N) v, run d (ReachPad hm (y v)) = ReachPad ht (z v)) :
    Runs x z r N (G+H) δ := by
  obtain ⟨hi,ho,c,hc,ec⟩ := h
  refine ⟨hi,ht,c++d,by rw [List.length_append]; exact Nat.add_le_add hc hd,fun v => ?_⟩
  rw [run_append,← ed ho,← map_sub,LinearIsometryEquiv.norm_map]
  exact ec v

theorem Runs.inverse (h : Runs x y r N G δ) : Runs y x r N G δ := by
  obtain ⟨hi,ho,c,hc,ec⟩ := h
  refine ⟨ho,hi,dagger c,(dagger_cost c).trans_le hc,fun v => ?_⟩
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact ec v

end FourierSchur.SmallDigits

end
end

-- Small Layer Compose
section

/-! Serial composition of two approximate circuits and a final exact
clean-up, sharing a common work register of prescribed width. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section
namespace FourierSchur.SmallLayer
open Model
variable {m n t : ℕ} {δ ε : ℝ} {I : Type}

theorem compose_layer (r : I → ℝ) (X : I → Space n)
    (Z Y : I → Space m) (hy : m ≤ n) (hc : m+t ≤ n)
    (b : Circuit n) (a : Circuit (m+t)) (e : Circuit m)
    (hb : ∀ x, ‖run b (X x) - ReachPad hy (Z x)‖ ≤ δ * r x)
    (ha : ∀ x, ‖run a (clean m t (Z x)) - clean m t (Y x)‖ ≤ ε * r x) :
    ∃ c : Circuit n, c.length = b.length + a.length + e.length ∧
      ∀ x, ‖run c (X x) - ReachPad hy (run e (Y x))‖ ≤ (δ + ε) * r x := by
  obtain ⟨A,hA,eA⟩ := ReachPad_place hc a
  obtain ⟨E,hE,eE⟩ := ReachPad_place hy e
  have hp (z : Space m) :
      ReachPad hc (clean m t z) = ReachPad hy z := by
    rw [← ReachPad_add,ReachPad_comp]
  have hh (x : I) :
      ‖run A (ReachPad hy (Z x)) - ReachPad hy (Y x)‖ ≤ ε * r x := by
    rw [← hp,← hp,eA,← map_sub,LinearIsometry.norm_map]
    exact ha x
  refine ⟨b ++ A ++ E,?_,fun x => ?_⟩
  · rw [List.length_append,List.length_append,hA,hE]
  rw [run_append,run_append,← eE,← map_sub,LinearIsometryEquiv.norm_map,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run A (ReachPad hy (Z x))) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact add_le_add (hb x) (hh x)

end FourierSchur.SmallLayer

end
end

-- Coset Frame
section

/-! # Section 3.1. Reversible conversion of permutation image lists

The coset circuit stores images up to the next power of two and fixes
every unused point. The Fourier input holds n genuine images in a frame
with a leading length register and three extra fields per record.
Both directions need only constant bits and static wiring.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.CosetFrame
open Model BitCircuit RoutingCircuit FisherParallel
open NandCompiler (ket)
open Coset (Perm)
open CosetCode (Addr address images w m)
open GateBounds (bits)

variable {n : ℕ}

def source (g : Perm n) : Bits (m n) := code (images g)

def target (g : Perm n) : Bits (FourierCode.code n).wires :=
  (FourierCode.code n).input ⟨Fin.last n,g⟩

theorem wire {X : Type} {a b : ℕ} (x : X → Bits a) (y : X → Bits b)
    (h : ∀ k, (∃ c, ∀ i, y i k = c) ∨ (∃ j, ∀ i, y i k = x i j)) :
    From (fun i => Raw.mk (x i)) (fun i => Raw.mk (y i)) (b*2) := by
  have hf : From (fun i => Raw.mk (x i)) y (b*2) := by
    apply From.tab
    intro k
    rcases h k with ⟨c,hc⟩ | ⟨j,hj⟩
    · exact ⟨_,HasCost.const _ c,fun i => (hc i).symm⟩
    · have he : (fun i => y i k) = fun i => x i j := funext hj
      rw [he]
      exact ((From.self (fun i => Raw.mk (x i))).bit j).weaken (by decide)
  exact hf.map (Fisher.raw_flags b)

theorem source_bit (g : Perm n) (i : Addr n) (j : Fin (width (Addr n))) :
    source g (loc (Addr n) (width (Addr n)) (i,j)) = (images g i).val.testBit j.val := by
  exact (code_loc (images g) i j).trans (SortedJoin.code_word _ _)

theorem target_bit (g : Perm n) (p : Fin (n*4+1)) (j : Fin (bits (n+1))) :
    target g (finProdFinEquiv (p,j)) =
      (FourierCode.fields (FourierCode.images (n:=n) ⟨Fin.last n,g⟩) p).val.testBit j.val := by
  apply FourierCode.at_bit
  change j.val + bits (n+1) * p.val = _
  rw [Nat.mul_comm]

theorem slot (g : Perm n) (i : Fin n) (z : Fin 4) (j : Fin (bits (n+1))) :
    target g (finProdFinEquiv ((finProdFinEquiv (i,z)).succ,j)) =
      (if z = 0 then (g i).val else 0).testBit j.val := by
  rw [target_bit,FourierCode.record _ _ _ i.isLt]
  by_cases hz : z = 0 <;> simp [FourierCode.images,hz]

theorem forward (n : ℕ) :
    From (fun g : Perm n => Raw.mk (source g)) (fun g => Raw.mk (target g))
      ((FourierCode.code n).wires * 2) := by
  apply wire
  intro k
  obtain ⟨⟨p,j⟩,rfl⟩ :=
    (finProdFinEquiv (m:=n*4+1) (n:=bits (n+1))).surjective k
  cases p using Fin.cases with
  | zero =>
    left
    exact ⟨n.testBit j.val,fun g => target_bit g 0 j⟩
  | succ p =>
    obtain ⟨⟨i,z⟩,rfl⟩ := (finProdFinEquiv (m:=n) (n:=4)).surjective p
    by_cases hz : z = 0
    · subst z
      by_cases hj : j.val < w n
      · let t : Fin (width (Addr n)) := ⟨j.val,hj.trans_eq (SortedJoin.width_word _).symm⟩
        right
        refine ⟨loc (Addr n) _ (address i,t), fun g => ?_⟩
        rw [slot,if_pos rfl,source_bit,CosetCode.images_address]
        rfl
      · left
        refine ⟨false,fun g => ?_⟩
        rw [slot,if_pos rfl]
        exact Nat.testBit_lt_two_pow ((g i).isLt.trans_le
          ((CosetCode.cap n).trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt hj))))
    · left
      refine ⟨false,fun g => ?_⟩
      rw [slot,if_neg hz,Nat.zero_testBit]

theorem backward (n : ℕ) :
    From (fun g : Perm n => Raw.mk (target g)) (fun g => Raw.mk (source g))
      (m n * 2) := by
  apply wire
  intro k
  obtain ⟨⟨i,j⟩,rfl⟩ := (loc (Addr n) (width (Addr n))).surjective k
  by_cases hi : i.val < n
  · right
    let r : Fin n := ⟨i.val,hi⟩
    let t : Fin (bits (n+1)) := ⟨j.val,(j.isLt.trans_eq (SortedJoin.width_word (w n))).trans_le
      (Nat.clog_mono_right 2 (Nat.le_succ n))⟩
    refine ⟨finProdFinEquiv ((finProdFinEquiv (r,(0:Fin 4))).succ,t), fun g => ?_⟩
    rw [source_bit,images,dif_pos hi,slot,if_pos rfl]
    rfl
  · left
    exact ⟨i.val.testBit j.val,fun g => by rw [source_bit,images,dif_neg hi]⟩

theorem source_width (n : ℕ) : m n ≤ 2*n*bits (n+1) := by
  change width (Addr n → Addr n) ≤ _
  rw [width_function,SortedJoin.width_word]
  change Fintype.card (Fin (2^w n)) * w n ≤ _
  rw [Fintype.card_fin]
  by_cases h : 1 < n
  · have he := Primitives.width_clog_lt n h
    rw [Primitives.width_pow] at he
    exact Nat.mul_le_mul he.le (Nat.clog_mono_right 2 (Nat.le_succ n))
  · have he : w n = 0 := Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by simpa using le_of_not_gt h))
    simp [he]

theorem target_width (n : ℕ) : (FourierCode.code n).wires ≤ 5*n*bits (n+1) := by
  by_cases h : 1 ≤ n
  · exact FourierCode.wires_le h
  · rw [show n = 0 by omega,FourierCode.wires]
    simp

theorem convert (n : ℕ) :
    Reach (fun g : Perm n => ket (code (images g)))
      (fun g => ket ((FourierCode.code n).input ⟨Fin.last n,g⟩))
      (2709*n*Nat.clog 2 (n+1)) := by
  have h : Reach (fun g : Perm n => ket (source g)) (fun g => ket (target g))
      (192*((FourierCode.code n).wires*2 + m n*2)+3*(m n+(FourierCode.code n).wires)) :=
    Reach.of_from (forward n) (backward n)
  have hcost : 192*((FourierCode.code n).wires*2 + m n*2)+3*(m n+(FourierCode.code n).wires) ≤
      2709*n*bits (n+1) := by
    have a := source_width n
    have b := target_width n
    rw [Nat.mul_assoc] at a b ⊢
    omega
  exact h.mono hcost

theorem inverse (n : ℕ) :
    Reach (fun g : Perm n => ket ((FourierCode.code n).input ⟨Fin.last n,g⟩))
      (fun g => ket (code (images g))) (2709*n*Nat.clog 2 (n+1)) :=
  (convert n).symm

end FourierSchur.CosetFrame

end
end

-- Interaction Layer Evolve Wires
section

/-! Static copies, projections and constant bits realized using a single
pair of shared constants in each direction. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Model BitCircuit RoutingCircuit
open NandCompiler (ket join left right join_left join_right)

variable {X : Type} {n m k : ℕ} {x : X → Bits n} {y : X → Bits m} {z : X → Bits k}

def Copies (x : X → Bits n) (y : X → Bits m) :=
  ∀ j, (∃ i, ∀ a, y a j = x a i) ∨ (∃ b, ∀ a, y a j = b)

namespace Copies

theorem refl (x : X → Bits n) : Copies x x := fun j => .inl ⟨j,fun _ => rfl⟩

theorem const (x : X → Bits n) (b : Bits m) : Copies x (fun _ => b) :=
  fun j => .inr ⟨b j,fun _ => rfl⟩

theorem trans (hy : Copies x y) (hz : Copies y z) : Copies x z := by
  intro j
  rcases hz j with ⟨i,hi⟩ | h
  · rcases hy i with ⟨k,hk⟩ | ⟨b,hb⟩
    · exact .inl ⟨k,fun a => (hi a).trans (hk a)⟩
    · exact .inr ⟨b,fun a => (hi a).trans (hb a)⟩
  · exact .inr h

theorem fst (x : X → Bits n) (y : X → Bits m) : Copies (fun a => join (x a) (y a)) x :=
  fun j => .inl ⟨left n m j,fun _ => (join_left _ _ _).symm⟩

theorem snd (x : X → Bits n) (y : X → Bits m) : Copies (fun a => join (x a) (y a)) y :=
  fun j => .inl ⟨right n m j,fun _ => (join_right _ _ _).symm⟩

theorem pair (hy : Copies x y) (hz : Copies x z) : Copies x (fun a => join (y a) (z a)) := by
  intro j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    rw [show finSumFinEquiv (.inl i : Fin m ⊕ Fin k) = left m k i from rfl]
    simp only [join_left]
    exact hy i
  | inr i =>
    rw [show finSumFinEquiv (.inr i : Fin m ⊕ Fin k) = right m k i from rfl]
    simp only [join_right]
    exact hz i

variable {ι A : Type} [Fintype ι] [Encoding A]

theorem get (f : X → ι → A) (i : ι) :
    Copies (fun a => code (f a)) (fun a => code (f a i)) :=
  fun j => .inl ⟨loc ι (width A) (i,j),fun a => (code_loc (f a) i j).symm⟩

theorem tab (f : X → ι → A) (h : ∀ i, Copies x (fun a => code (f a i))) :
    Copies x (fun a => code (f a)) := by
  intro j
  obtain ⟨⟨i,l⟩,rfl⟩ := (loc ι (width A)).surjective j
  simp only [code_loc]
  exact h i l

structure Reg (n : ℕ) where
  bits : Bits n

instance : Encoding (Reg n) where
  width := n
  code := Reg.bits
  inj := by rintro ⟨a⟩ ⟨b⟩ rfl; rfl

theorem assemble (h : Copies x y) :
    From (fun a => Reg.mk (x a)) (fun a => Reg.mk (y a)) 2 := by
  let src : X → Reg n × Bool × Bool := fun a => (⟨x a⟩,false,true)
  have prep : From (fun a => Reg.mk (x a)) src 2 :=
    (From.self _).pair ⟨_,HasCost.const _ (false,true),fun _ => rfl⟩
  have hv : ∀ j, From src (fun a => y a j) 0 := by
    intro j
    rcases h j with ⟨i,hi⟩ | ⟨b,hb⟩
    · simp_rw [hi]
      exact (From.self src).fst.bit i
    · simp_rw [hb]
      cases b
      · exact (From.self src).snd.fst
      · exact (From.self src).snd.snd
  unfold From at hv
  choose f hf he using hv
  refine prep.trans (t:=0) ⟨fun u => Reg.mk (fun j => f j u),?_,?_⟩
  · exact (RoutingCircuit.ofCode (f:=fun u => Reg.mk (fun j => f j u)) (s:=0) (fun j => hf j)).mono (by simp)
  · intro a
    exact congrArg Reg.mk (funext fun j => he j a)

theorem reach (h : Copies x y) (g : Copies y x) :
    Reach (fun a => ket (x a)) (fun a => ket (y a)) (768 + 3 * (n+m)) :=
  Reach.of_from h.assemble g.assemble

end Copies
end FourierSchur.InteractionLayerEvolve

end
end

-- Schur Front Input
section

/-! # Section 3.1. Converting the physical input to the packed coset data -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler GateBounds BitCircuit RoutingCircuit
open LabelConversion (Packed)
open Tableaux (Word)
open scoped Classical

variable {n d : ℕ}

abbrev UnitInput (n d : ℕ) :=
  {x : Word n d → ℂ // ‖load (SchurCode.code n d).input x‖ = 1}

def letters (a : Word n d → ℂ) : Space (CosetCode.n n d) :=
  ∑ x, a x • ket (code x)

theorem packed_input (x : Word n d) :
    (SchurCode.code n d).input x =
      Reach.leading (SchurCode.code n d).wires (code (Packed.mk x)) := by
  change SchurCode.input x = Reach.leading (SchurCode.wires n d)
    (SchurCode.pack (fun i => code (x i)))
  simp only [LabelConversion.code_fin]
  rfl

theorem trim (n d : ℕ) :
    Reach (fun x : Word n d => ket ((SchurCode.code n d).input x))
      (fun x => ket (code (Packed.mk x))) (4*n*bits n) := by
  have ha : width (Packed n (Fin d)) ≤ (SchurCode.code n d).wires :=
    SchurCode.word_fits _ _
  have he : (SchurCode.code n d).wires ≤ width (Packed n (Fin d)) + 4*n*bits n := by
    rw [SchurCode.wire_count]
    change n*(4*Nat.clog 2 n+Nat.clog 2 d) ≤ n*Nat.clog 2 d + 4*n*Nat.clog 2 n
    exact le_of_eq (by ring)
  refine ⟨_,le_rfl,ha,Nat.le_add_right _ _,he,[],Nat.zero_le _,fun x => ?_⟩
  rw [ReachPad_self,ReachPad_ket]
  exact congrArg ket (packed_input x)

theorem repack (n d : ℕ) :
    Reach (fun x : Word n d => ket (code (Packed.mk x)))
      (fun x => ket (code x)) (6*n*bits d) := by
  have hf : From (fun x : Word n d => Packed.mk x) (fun x => x) 0 :=
    ⟨_,LabelConversion.unpack_cost_zero _ _,fun _ => rfl⟩
  have hg : From (fun x : Word n d => x) (fun x => Packed.mk x) 0 :=
    ⟨_,LabelConversion.pack_cost_zero _ _,fun _ => rfl⟩
  apply (Reach.of_from hf hg).mono
  rw [LabelConversion.packed_width,width_function,Fintype.card_fin]
  change 192*(0+0)+3*(n*bits d+n*bits d) ≤ 6*n*bits d
  exact le_of_eq (by ring)

theorem word (n d : ℕ) :
    Reach (fun x : Word n d => ket ((SchurCode.code n d).input x))
      (fun x => ket (code x)) (4*n*bits n+6*n*bits d) :=
  (trim n d).trans (repack n d)

theorem input_expansion (a : Word n d → ℂ) :
    load (SchurCode.code n d).input a =
      ∑ i, a i • ket ((SchurCode.code n d).input i) := by
  apply Finset.sum_congr rfl
  intro i _
  apply PiLp.ext
  intro z
  by_cases h : z = (SchurCode.code n d).input i <;> simp [ket,h]

theorem input (n d : ℕ) :
    Reach (fun a : UnitInput n d => load (SchurCode.code n d).input a.val)
      (fun a => letters a.val) (4*n*bits n+6*n*bits d) := by
  obtain ⟨N,hx,hy,hn,hm,c,hc,h⟩ := word n d
  refine ⟨N,hx,hy,hn,hm,c,hc,fun i => ?_⟩
  simp only [input_expansion,letters,map_sum,map_smul,h]

theorem letters_norm (a : UnitInput n d) : ‖letters a.val‖ = 1 := by
  obtain ⟨N,hx,hy,_,_,c,_,h⟩ := input n d
  rw [← (ReachPad hy).norm_map,← h a,(run c).norm_map,(ReachPad hx).norm_map,a.property]

end FourierSchur.SchurFront

end
end

-- Schur Rewrite Wires
section

/-! # Section 8. A reversible rearrangement of variable-length Schur labels -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurRewrite
open BitCircuit RoutingCircuit
open LabelConversion (Packed pack_cost_zero unpack_cost_zero)
open SchurTrim (Layout)
open GateBounds (bits)
variable {l a : ℕ}

abbrev Cells (l : ℕ) := Packed l (Fin l × Fin l)
abbrev Header (l : ℕ) := Fin (l+1) × Cells l × Cells l

def first (x : Layout l a) : Cells l := ⟨fun i => (x.2.1.data i).1⟩

def save (x : Layout l a) : Header l × Layout l a :=
  ((x.1, first x, x.2.2), (x.1, x.2.1, first x))

theorem first_wires : From (fun x : Layout l a => x) first 0 := by
  have h := (From.self (fun x : Layout l a => x)).snd.fst.map (unpack_cost_zero _ _)
  have hf : From (fun x : Layout l a => x) (fun x i => (x.2.1.data i).1) 0 :=
    From.wires (fun i => (h.get i).fst)
  exact hf.map (pack_cost_zero _ _)

theorem save_wires : From (fun x : Layout l a => x) save 0 := by
  have h := From.self (fun x : Layout l a => x)
  exact (h.fst.pair (first_wires.pair h.snd.snd)).pair
    (h.fst.pair (h.snd.fst.pair first_wires))

theorem undo_wires : From (@save l a) (fun x => x) 0 := by
  have h := From.self (@save l a)
  exact h.fst.fst.pair (h.snd.snd.fst.pair h.fst.snd.snd)

theorem price (l a : ℕ) [NeZero l] :
    192*(0+0)+3*(width (Layout l a)+width (Header l × Layout l a)) ≤
      100*l*(bits (l+1)+bits a) := by
  have hl : 0 < l := NeZero.pos _
  have hp : bits (l+1) ≤ l*bits (l+1) := Nat.le_mul_of_pos_left _ hl
  have hm : l*bits l ≤ l*bits (l+1) :=
    Nat.mul_le_mul_left l (Nat.clog_mono_right 2 (Nat.le_succ l))
  let u := bits (l+1)+ (l*(bits l+bits l+bits a)+l*(bits l+bits l))
  let v := bits (l+1)+ (l*(bits l+bits l)+l*(bits l+bits l))
  change 192*(0+0)+3*(u+(v+u)) ≤ _
  unfold u v
  linarith only [hp,hm,Nat.zero_le (l*bits a),Nat.zero_le (l*bits l)]

theorem rearrange (l a : ℕ) [NeZero l] :
    Reach (fun x : Layout l a => NandCompiler.ket (code x))
      (fun x => NandCompiler.ket (code (save x))) (100*l*(bits (l+1)+bits a)) :=
  (Reach.of_from save_wires undo_wires).mono (price l a)

end FourierSchur.SchurRewrite

end
end

-- Schur Trim
section

/-! # Lemma 3.1. A single clean circuit removes capacity padding -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurTrim
open Model NandCompiler BitCircuit
variable {n d : ℕ}

theorem padded_code (x : Label n d) :
    code (padded x) = join (code x.1)
      ((SchurCode.code n (d+n)).output
        (SchurPadLabel.extend (Nat.le_of_lt_succ x.1.isLt) x.2)) := by
  rw [padded,GridFlagAux.code_pair,LabelConversion.full_input_bits]
  rfl

variable [NeZero n] [NeZero d]

theorem trim (hn : 2 ≤ n) (_hd : 2 ≤ d) :
    Reach (fun x : Label n d => ket (join (code x.1)
      ((SchurCode.code n (d+n)).output
        (SchurPadLabel.extend (Nat.le_of_lt_succ x.1.isLt) x.2))))
      (fun x => ket (code (out x))) (budget n d) := by
  have h := Reach.of_from (forward (d:=d) hn) (backward hn)
  simp only [padded_code] at h
  exact h.mono (by unfold budget; linarith [widths (d:=d) hn])

end FourierSchur.SchurTrim

end
end

-- Small Young Pair
section

/-! A.7. Resolve the two-cell support of a Young generator into an
unordered pair, a nonnegative axial distance and an orientation bit. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallYoung

open Model NandCompiler BitCircuit RoutingCircuit
open GateBounds (bits)
variable {k : ℕ}

abbrev Coord (k : ℕ) := Fin k × Fin k
abbrev Pair (k : ℕ) := Coord k × Coord k
abbrev w (k : ℕ) := bits k + 2

def ax (q : Pair k) : ℤ :=
  ((q.2.2.val : ℤ) - q.2.1.val) - ((q.1.2.val : ℤ) - q.1.1.val)

def wide (i : Fin k) : BitVec (w k) := (toBits i).setWidth (w k)
def plus (q : Pair k) := wide q.2.2 + wide q.1.1
def side (q : Pair k) := (plus q).ult (plus q.swap)
def mag (q : Pair k) :=
  if side q then plus q.swap - plus q else plus q - plus q.swap
def order (q : Pair k) := if side q then q.swap else q
def frame (q : Pair k) := (order q,mag q,side q)

theorem plus_val (q : Pair k) : (plus q).toNat = q.2.2.val + q.1.1.val := by
  have hk : k ≤ 2^bits k := Nat.le_pow_clog (by decide) k
  have hw : 2^(w k) = 2^bits k * 4 := by rw [w,pow_add]; rfl
  have hh (i : Fin k) : (wide i).toNat = i.val := by
    rw [wide, BitVec.toNat_setWidth, toBits_val, Nat.mod_eq_of_lt (by omega)]
  rw [plus,BitVec.toNat_add,hh,hh,Nat.mod_eq_of_lt (by omega)]

theorem negative (q : Pair k) : side q = true ↔ ax q < 0 := by
  rw [side, BitVec.ult_eq_decide, decide_eq_true_eq, plus_val, plus_val]
  simp only [ax,Prod.fst_swap,Prod.snd_swap]
  omega

theorem mag_val (q : Pair k) : (mag q).toNat = (ax q).natAbs := by
  have eq : ax q = ((plus q).toNat : ℤ) - (plus q.swap).toNat := by
    rw [plus_val,plus_val]
    simp only [ax,Prod.fst_swap,Prod.snd_swap]
    omega
  simp only [mag,negative,eq]
  split <;> rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)] <;> omega

theorem ax_swap (q : Pair k) : ax q.swap = -ax q := by
  simp [ax]

theorem frame_swap (q : Pair k) (h : ax q ≠ 0) :
    frame q.swap = (order q,mag q,!side q) := by
  have hm : mag q.swap = mag q := by
    apply BitVec.eq_of_toNat_eq
    rw [mag_val,mag_val,ax_swap,Int.natAbs_neg]
  have he : side q.swap = !side q := by
    have t := negative q
    have u := negative q.swap
    rw [ax_swap] at u
    cases a : side q <;> cases b : side q.swap <;> simp only [a,b] at t u <;>
      first | rfl | simp at t u; omega
  simp only [frame,order,hm,he,Prod.swap_swap]
  cases side q <;> rfl

theorem wide_cost (k : ℕ) : HasCost (@wide k) (w k*2) := by
  have h : HasCost (fun i : Fin k => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  exact ((ElementaryBits.zero_extend (bits k) (w k)).comp h).mono (by omega)

set_option maxHeartbeats 550000 in
theorem frame_cost (k : ℕ) :
    From (fun q : Pair k => q) frame (1000*(bits k+3)^3) := by
  have idp := From.self (fun q : Pair k => q)
  have p := ((idp.snd.snd.map (wide_cost k)).pair
    (idp.fst.fst.map (wide_cost k))).map (BitArithmetic.add (w k))
  have r := ((idp.fst.snd.map (wide_cost k)).pair
    (idp.snd.fst.map (wide_cost k))).map (BitArithmetic.add (w k))
  have s := (r.pair p).map (unsigned (w k))
  have o := s.select (idp.snd.pair idp.fst) idp
  have m := (s.pair (((r.pair p).map (ElementaryBits.subtract _)).pair
    ((p.pair r).map (ElementaryBits.subtract _)))).map (RoutingCircuit.select _)
  refine (o.pair (m.pair s)).weaken ?_
  have ew : width (Pair k) = bits k + bits k + (bits k + bits k) := rfl
  rw [ew,width_bitvec,w]
  ring_nf
  gcongr <;> omega

theorem unframe_cost (k : ℕ) :
    From frame (fun q : Pair k => q) (width (Pair k)*3) := by
  have f := From.self (@frame k)
  have r := f.snd.snd.select (f.fst.snd.pair f.fst.fst) f.fst
  have er : (fun q : Pair k => if (frame q).2.2 then
      ((frame q).1.2,(frame q).1.1) else (frame q).1) = fun q => q := by
    funext q
    simp only [frame,order]
    split <;> rfl
  rw [er] at r
  exact r.weaken (Nat.zero_add _).le

def preprocessing (k : ℕ) := 1000000*(bits k+3)^3

theorem prepare (k : ℕ) :
    Reach (fun q : Pair k => ket (code q))
      (fun q => ket (code (frame q))) (preprocessing k) := by
  refine (Reach.of_from (frame_cost k) (unframe_cost k)).mono ?_
  change 192*(1000*(bits k+3)^3 + (bits k + bits k + (bits k + bits k))*3) +
    3*((bits k + bits k + (bits k + bits k)) +
      (bits k + bits k + (bits k + bits k) + (w k+1))) ≤ _
  unfold preprocessing w
  ring_nf
  gcongr <;> omega

end FourierSchur.SmallYoung

end
end

-- Tensor Pair Wire Table
section

/-! # Section 8. Apply a fixed finite table to a whole register at once -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit
open RoutingRecord (Word)
open SortedJoin (width_word code_word)
variable {l m w : ℕ} {A B : Type} [Encoding A] [Encoding B]

def digits (w : ℕ) (x : A) : Model.Bits w :=
  fun i => if h : i.val < width A then code x ⟨i.val,h⟩ else false

def encode (w : ℕ) (x : A) : Word w := ((RefineSort.packed w).symm (digits w x)).toFin

theorem bit (x : A) (j : Fin (width (Word w))) :
    code (encode w x) j = if h : j.val < width A then code x ⟨j.val,h⟩ else false := by
  rw [code_word]
  change ((RefineSort.packed w).symm (digits w x)).toNat.testBit j.val = _
  rw [BitVec.testBit_toNat]
  exact congrFun ((RefineSort.packed w).apply_symm_apply (digits w x))
    ⟨j.val,j.isLt.trans_eq (width_word w)⟩

theorem small_bit (h : width A ≤ w) (x : A) (j : Fin (width A)) :
    code (encode w x) (Fin.castLE (h.trans_eq (width_word w).symm) j) = code x j := by
  rw [bit,Fin.val_castLE,dif_pos j.isLt]

theorem encode_inj (h : width A ≤ w) : Function.Injective (encode w (A:=A)) := by
  intro x y he
  apply Encoding.inj
  funext j
  change code x j = code y j
  rw [← small_bit h x j,← small_bit h y j,he]

theorem encode_cost (w : ℕ) (A : Type) [Encoding A] :
    HasCost (encode w (A:=A)) (w*2) := by
  refine (ofCode (s:=2) ?_).mono (by rw [width_word])
  intro j
  by_cases hj : j.val < width A
  · have ht : HasCost (fun x : A => code x ⟨j.val,hj⟩) 0 :=
      HasCost.rewire (fun _ => ⟨j.val,hj⟩) (fun _ => rfl)
    simp only [bit,dif_pos hj]
    exact ht.mono (by decide)
  · simp only [bit,dif_neg hj]
    exact HasCost.const _ _

def lookup (f : A → B) (v : Word w) :=
  if h : ∃ x : A, encode w x = v then encode w (f h.choose) else v

theorem hit (f : A → B) (ha : width A ≤ w) (x : A) :
    lookup f (encode w x) = encode w (f x) := by
  have h : ∃ y : A, encode w y = encode w x := ⟨x,rfl⟩
  rw [lookup,dif_pos h,encode_inj ha h.choose_spec]

def charge (m l w : ℕ) := 2 + l*(w*2) + (m+l)*SparseLookup.rate w

def rows (w : ℕ) (e : Fin m ≃ A) (f : A → B) : SparseLookup.Table w m :=
  fun i => (encode w (e i), encode w (f (e i)))

theorem table (e : Fin m ≃ A) (f : A → B) (ha : width A ≤ w) (hs : m+l ≤ 8*2^w) :
    HasCost (fun x : Fin l → A => fun i => encode w (f (x i))) (charge m l w) := by
  let T := rows w e f
  let u (x : Fin l → A) := (T, fun i => encode w (x i))
  have hc : HasCost u (2 + l*(w*2)) := by
    apply (HasCost.const _ T).pair
    simpa only [Fintype.card_fin,zero_add] using
      (HasCost.tabulate (f:=fun i (x : Fin l → A) => encode w (x i))
        (fun i => (encode_cost w A).comp ((HasCost.id _).get i)))
  have r := From.self u
  have hm (v : Word w) (h : ∀ j, (T j).1 ≠ v) : lookup f v = v := by
    rw [lookup,dif_neg]
    rintro ⟨x,hx⟩
    obtain ⟨j,rfl⟩ := e.surjective x
    exact h j hx
  have hv := SparseLookup.lookup (fun _ : Fin l → A => lookup (w:=w) f)
    hs r.fst r.snd (fun _ j => hit f ha (e j)) (fun _ => hm)
  obtain ⟨g,hg,h⟩ := hv
  have he (x : Fin l → A) : g (u x) = fun i => encode w (f (x i)) := by
    rw [h]
    exact funext (fun i => hit f ha (x i))
  rw [← funext he]
  exact hg.comp hc

theorem evaluate (e : Fin m ≃ A) (f : A → B)
    (ha : width A ≤ w) (hb : width B ≤ w) (hs : m+l ≤ 8*2^w) :
    HasCost (fun x : Fin l → A => fun i => f (x i)) (charge m l w) := by
  obtain ⟨k,hk,p,hp⟩ := table e f ha hs
  let adr : NandCompiler.Wires (width (Fin l → B)) (width (Fin l → Word w)) := fun i =>
    let t := (loc (Fin l) (width B)).symm i
    loc (Fin l) (width (Word w)) (t.1,Fin.castLE (hb.trans_eq (width_word w).symm) t.2)
  obtain ⟨q,hq⟩ := cascade p (FanInTwo.CircuitDAG.outputs adr)
  refine ⟨_,by simpa only [zero_add] using hk,q,fun x => ?_⟩
  rw [hq,hp]
  change code (fun i => encode w (f (x i))) ∘ adr = _
  funext j
  obtain ⟨⟨i,t⟩,rfl⟩ := (loc (Fin l) (width B)).surjective j
  simp only [Function.comp_apply,adr,Equiv.symm_apply_apply,code_loc]
  exact small_bit hb _ _

end FourierSchur.TensorPairWire

end
end

-- Query Physical Lift
section

/-! # A local query with charged tensor powers and entangled spectators
A tensor-power library is a predicate on the actual subcircuits, including
their embedding and inverse variants. Its physical cost may be charged
separately from that of the slot compiler. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPhysical
open Model Control GridFlagAux

variable {n a k t G R : ℕ} {δ : ℝ}

abbrev Library := ∀ n : ℕ, ℕ → Circuit n → Prop

def Priced (lib : Library) (R : ℕ) : Prop :=
  ∀ n b c, lib n b c → c.length ≤ b^2*R

/-- The transcript covers every gate. A library call is charged at its
own dimension, including uncomputation. -/
inductive Billed (lib : Library) {n : ℕ} : Circuit n → ℕ → List ℕ → Prop
  | gates (c : Circuit n) : Billed lib c c.length []
  | call {b : ℕ} {c : Circuit n} (hc : lib n b c) : Billed lib c 0 [b]
  | seq {c d : Circuit n} {g h : ℕ} {l m : List ℕ} (hc : Billed lib c g l)
      (hd : Billed lib d h m) : Billed lib (c++d) (g+h) (l++m)

def squares (l : List ℕ) := (l.map fun b => b^2).sum

theorem squares_append (l m : List ℕ) : squares (l++m) = squares l + squares m := by
  simp [squares]

theorem priced {lib : Library} (hr : Priced lib R) {c : Circuit n} {l : List ℕ}
    (hc : Billed lib c G l) : c.length ≤ G + squares l * R := by
  induction hc with
  | gates => exact Nat.le_add_right _ _
  | call hc => simpa [squares] using hr _ _ _ hc
  | seq _ _ ih ig => rw [List.length_append,squares_append,add_mul]; omega

def wires (e : Layout n k t) (a : ℕ) : Layout (n+a) (k+a) t :=
  promote (nest (flat n a) e) (turn (flat t a))

theorem split_wires (e : Layout n k t) (x : Space (n+a)) (u : Bits t) (v : Bits a) :
    split (flat k a) (split (wires e a) x u) v =
      split e (split (flat n a) x v) u := by
  rw [wires,split_promote,pack_turn,split_nest]

theorem split_clean (e : Layout n k t) (x : Space n) (u : Bits t) :
    split (wires e a) (clean n a x) u = clean k a (split e x u) := by
  apply (split (flat k a)).injective
  apply PiLp.ext
  intro v
  rw [split_wires]
  unfold flat
  rw [clean_block,clean_block]
  split_ifs <;> simp

theorem lift_bound (e : Layout n k t) (x y : Space n) (c : Circuit (k+a))
    (hδ : 0 ≤ δ)
    (h : ∀ z, ‖run c (clean k a (split e x z)) - clean k a (split e y z)‖ ≤
      δ * ‖split e x z‖) :
    ‖run (place (wires e a) c) (clean n a x) - clean n a y‖ ≤ δ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split (wires e a)).norm_map,map_sub,PiLp.norm_sq_eq_of_L2,mul_pow,
    ← (split e).norm_map x,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [PiLp.sub_apply,place_run,split_clean,split_clean,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h z) _

/-- A slot compiler is required only on the designated local vector pairs. -/
def Compiles (lib : Library) (spec : Space k → Space k → Prop)
    (B : ℕ) (D : ℝ) (δ : ℝ) : Prop :=
  ∃ a ≤ B, ∃ c : Circuit (k+a), ∃ g ≤ B, ∃ l : List ℕ, squares l ≤ B ∧
    (∀ b ∈ l, (b:ℝ) ≤ D) ∧ Billed lib c g l ∧
    ∀ x y, spec x y → ‖run c (clean k a x) - clean k a y‖ ≤ δ * ‖x‖

theorem lift {lib : Library} (hr : Priced lib R) (hδ : 0 ≤ δ)
    {spec : Space k → Space k → Prop} {D : ℝ} (hc : Compiles lib spec G D δ)
    (e : Layout n k t) {X : Type} {x y : X → Space n} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hp : ∀ i z, spec (split e (x i) z) (split e (y i) z)) :
    ∃ l : List ℕ, squares l ≤ G ∧ (∀ b ∈ l, (b:ℝ) ≤ D) ∧ Close x y (G + squares l*R) δ := by
  obtain ⟨a,ha,c,g,hg,l,hl,hm,hcost,he⟩ := hc
  refine ⟨l,hl,hm,Close.of_circuit (place (wires e a) c) (ha.trans (Nat.le_add_right _ _)) ?_ ?_⟩
  · rw [place_length]
    exact (priced hr hcost).trans (Nat.add_le_add_right hg _)
  · intro i
    exact (lift_bound e _ _ c hδ (fun z => he _ _ (hp i z))).trans
      (mul_le_of_le_one_right hδ (hx i))

end FourierSchur.QueryPhysical

end
end

-- Refine End Back
section

/-! # Algorithm 4.2, the sorted-key branch with a spectator tableau -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RefineEnd
open RefineCode Model BitCircuit RoutingCircuit NandCompiler Control
open FisherParallel (Raw)
open GridFlagAux (turn pack_turn code_pair)
open ShuffleLift (slot slot_ket)
open Tableaux (SYT)
open scoped Classical
variable {n d h b : ℕ} {X I J : Type} [Encoding I] [Encoding J]

theorem prefix_code (x : I) (y : J) :
    slot (turn (flat (width I) (width J))) (code x) (ket (code y)) = ket (code (x,y)) := by
  rw [slot_ket,pack_turn,code_pair]

theorem zero_end :
    Reach (source (n:=n) (d:=d)) (fun l => ket (code (data l)))
      (384 + 3*(width (Data n d)+width (Tab n)+width (Data n d))) := by
  let a := fun l : Label n d => (data l,Raw.mk (zeros (width (Tab n))))
  have h : From data a 2 :=
    (From.self data).pair ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have hs := Reach.of_from (From.self a).fst h
  simp only [a,code_pair] at hs
  exact hs

theorem cycle (l : X → Label n d) (T : X → Tab n) (K : X → Keys n h) :
    Reach (fun x => ket (code (T x,data (l x),K x)))
      (fun x => ket (code (data (l x),K x,T x)))
      (3*(width (Tab n)+(width (Data n d)+width (Keys n h))+
        (width (Data n d)+(width (Keys n h)+width (Tab n))))) := by
  let a := fun x => (T x,data (l x),K x)
  let c := fun x => (data (l x),K x,T x)
  have f := From.self a
  have g := From.self c
  have f' : From a c 0 := f.snd.fst.pair (f.snd.snd.pair f.fst)
  have g' : From c a 0 := g.snd.snd.pair (g.fst.pair g.snd.fst)
  exact (Reach.of_from f' g').mono (by simp only [width_product]; omega)

theorem flip (l : X → Label n d) (T : X → Tab n) :
    Reach (fun x => ket (join (code (data (l x))) (code (T x))))
      (fun x => ket (code (T x,data (l x))))
      (3*(width (Data n d)+width (Tab n)+(width (Tab n)+width (Data n d)))) := by
  have f := From.self (fun x => (data (l x),T x))
  have g := From.self (fun x => (T x,data (l x)))
  have h := Reach.of_from (f.snd.pair f.fst) (g.snd.pair g.fst)
  have h' := h.mono (show _ ≤
      3*(width (Data n d)+width (Tab n)+(width (Tab n)+width (Data n d))) by
    simp only [width_product]; omega)
  simp only [code_pair] at h'
  simp only [code_pair]
  exact h'

abbrev Entry (n d : ℕ) := Σ l : Label n d, SYT l.1

theorem backward (g : Label n d → Keys n h → ℂ)
    (hg : Reach (fun l => ket (code (data l))) (fun l => ∑ K, g l K • ket (code (data l,K))) b) :
    Reach target (fun l => ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) •
      ∑ K, g l K • ket (code (data l,K,tab T))) (b+fee n d h) := by
  let l := fun x : Entry n d => x.1
  let T := fun x : Entry n d => tab x.2
  have h₁ := flip l T
  have h₂ := (hg.reindex l).left (fun x => code (T x))
  simp only [map_sum,map_smul,prefix_code] at h₂
  have h₃ := Reach.sum (J := fun _ : Entry n d => Keys n h)
    (cycle (fun y => l y.1) (fun y => T y.1) (fun y => y.2)) (fun x => g (l x))
  have hz := ((h₁.trans h₂).trans h₃).mono (show _ ≤ b+fee n d h by unfold fee; omega)
  exact Reach.sum (J := fun l : Label n d => SYT l.1) hz
    (fun l T => ((Canonical.vectors l.1 l.2).coeff T:ℂ))

end FourierSchur.RefineEnd

end
end

-- Routed
section

/-! # Gate charges with unrestricted clean workspace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open Model NandCompiler Control GridFlagAux ShuffleLift
variable {X : Type} {n m l N t k : ℕ} {δ ε B C : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space l}

def Routed (x : X → Space n) (y : X → Space m) (B δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, (c.length : ℝ) ≤ B ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem Close.routed (h : Close x y k δ) : Routed x y k δ := by
  obtain ⟨N,hx,hy,_,_,c,hc,he⟩ := h
  exact ⟨N,hx,hy,c,by exact_mod_cast hc,he⟩

namespace Routed

theorem trans (h : Routed x y B δ) (h' : Routed y z C ε) : Routed x z (B+C) (δ+ε) := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  obtain ⟨M,hy',hz,d,hd,hf⟩ := h'
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  obtain ⟨p,hp,ep⟩ := ReachPad_place hN c
  obtain ⟨q,hq,eq⟩ := ReachPad_place hM d
  refine ⟨max N M,hx.trans hN,hz.trans hM,p++q,
    by rw [append_cost,hp,hq,Nat.cast_add]; exact add_le_add hc hd,fun i => ?_⟩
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

theorem extract {w : X → Space n} (h : Routed x w B δ) :
    ∃ a, ∃ c : Circuit (n+a), (c.length:ℝ) ≤ B ∧
      ∀ i, ‖run c (clean n a (x i)) - clean n a (w i)‖ ≤ δ := by
  obtain ⟨N,hx,_,c,hc,he⟩ := h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
  exact ⟨a,c,hc,by simpa only [ReachPad_add] using he⟩

end Routed
end FourierSchur

end
end

-- Small Young Place
section

/-! A.7. Lifting a local operation to noncontiguous wires without
permuting the inactive registers or allocating any extra copies. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallYoung
open Model Control GridFlagAux ShuffleLift NandCompiler
variable {N n t B : ℕ} {I : Type}

def grow (e : Layout N n t) (a : ℕ) : Layout (N+a) (n+a) t :=
  promote (nest (flat N a) e) (turn (flat t a))

theorem grow_pack (e : Layout N n t) (a : ℕ) (z : Bits t) (x : Bits n) (p : Bits a) :
    pack (grow e a) z (join x p) = join (pack e z x) p := by
  change pack (promote (nest (flat N a) e) (turn (flat t a))) z (pack (flat n a) p x) = pack (flat N a) p (pack e z x)
  rw [pack_promote,pack_turn,pack_nest]

theorem grow_pad (e : Layout N n t) (a : ℕ) (z : Bits t) (v : Space n) :
    clean N a (slot e z v) = slot (grow e a) z (clean n a v) := by
  rw [← expand v]
  simp only [map_sum,map_smul,slot_ket,clean_ket,grow_pack]

theorem place_local {x y : I → Space n} (h : Reach x y B)
    (e : Layout N n t) (z : I → Bits t) :
    Reach (fun i => slot e (z i) (x i)) (fun i => slot e (z i) (y i)) B := by
  obtain ⟨M,hx,_,hb,_,c,hc,he⟩ := h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx
  refine ⟨N+a,Nat.le_add_right _ _,Nat.le_add_right _ _,by omega,by omega,
    place (grow e a) c, by rw [place_length];exact hc, fun i => ?_⟩
  rw [ReachPad_add,grow_pad,grow_pad,slot_run]
  have eq := he i
  rw [ReachPad_add] at eq
  rw [eq]

end FourierSchur.SmallYoung

end
end

-- Count Coordinates
section

/-! E.2. The bit-level permutation acts on the two initialized modes
with the scalar phase and the shear error measured in the physical norm. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CountCoordinates
open Model Control BitCircuit CountGate CountScalar
open OccupationSigned GridFlagAux ShearGatesPhysical ShearGatesNumbers ShearGatesDigits
open BinaryQFT (label label_val)
open CountVacuum (at_pack)
open NandCompiler (quantum)
open scoped Matrix.Norms.L2Operator

variable {q : ℕ}

theorem binary (x : BitVec q) : label q (code x) = toMod q x := by
  apply ZMod.val_injective
  rw [label_val,mod_val]
  exact (bitvec_toNat (b:=q) (code x)).symm.trans (congrArg BitVec.toNat (bitvec_code x))

theorem scalar_at (u : ℕ) (x : Word q) :
    signedState q u (code x) =
      CountCells.one u (grid 1 q (lift q x) (0,0)) := by
  obtain ⟨x,y⟩ := x
  have h : code (x,y) = Control.pack (flat q q) (code y) (code x) := code_pack x y
  rw [h,signed_at,binary,binary]
  rfl

def state (q u : ℕ) := CountVacuum.tensor (signedState q u) (signedState q 0)

theorem state_at (u : ℕ) (k : Label 1 q) :
    state q u (CountGate.index q k) = pair u k := by
  obtain ⟨⟨x,y⟩,rfl⟩ := (labels q).surjective k
  rw [CountGate.index,Equiv.trans_apply,Equiv.symm_apply_apply]
  have h : bits q (x,y) = Control.pack (flat (q+q) (q+q)) (code y) (code x) := code_pack x y
  rw [state,h,at_pack,scalar_at,scalar_at]
  rfl

theorem phase (hq : 2 ≤ q) {z : ℂ} (hz : ‖z‖ = 1) {A : Mat 1}
    (ha : ‖A - op z‖ ≤ Grid.spacing (2^q) ^ 2) (u l : ℕ) (hu : u ≤ l) :
    ‖quantum (perm A q) (state q u) - z^u • state q u‖ ^ 2 ≤
      FiniteShears.squaredBound 1 l (Grid.spacing (2^q)) := by
  have he : Even (2^q:ℕ) := by
    rw [show q = (q-1)+1 by omega, pow_succ]
    exact ⟨_,mul_two _⟩
  have hn : 4 ≤ (2^q:ℕ) :=
    (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) hq)
  rw [EuclideanSpace.norm_sq_eq,← (CountGate.index q).sum_comp]
  refine le_trans (le_of_eq ?_) (estimate hn he hz ha u l hu)
  refine Finset.sum_congr rfl fun k _ => ?_
  change ‖state q u ((perm A q).symm (CountGate.index q k)) - z^u * state q u (CountGate.index q k)‖ ^ 2 = _
  rw [CountGate.inverse,state_at,state_at]

end FourierSchur.CountCoordinates

end
end

-- Shear Gates
section

/-! # Lemma E.3 at gate level

One circuit works for all strings. Correctness on promised inputs holds
for every finite reference, control superposition, cutoff and conditional
wave. The exact inverse is the reversed gate list with adjoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.ShearGates

open Model Matrix ShearGatesWords ShearGatesNumbers ShearGatesPhysical
open ShearGatesBudget ShearGatesAccuracy ShearGatesHorner ShearGatesReference
open scoped Matrix.Norms.L2Operator

variable {τ B : ℝ} {n p κ d : ℕ}

/-- A single physical gate list and its clean action. The promise applies
only to controls with nonzero weight. -/
def Certified (κ : ℕ) (F : Block n p → Mat n)
    (valid : Block n p → Mat n → Prop) (B : ℝ) : Prop :=
  ∃ a : ℕ, (a:ℝ) ≤ B ∧ ∃ c : Circuit (size n p (2*κ) + a),
    (c.length:ℝ) ≤ B ∧ ((dagger c).length:ℝ) ≤ B ∧
    Bennett.BothWays c (bitPerm F (2*κ)) ∧
    ∀ (R : Type) [Fintype R] (U : Block n p → Mat n)
      (s : Finset (Levels n)) (l : ℕ), (∀ u ∈ s, ∑ i, u i ≤ l) →
    ∀ (α : R → Block n p → ℂ), (∑ r, ∑ h, ‖α r h‖ ^ 2 = 1) →
    ∀ (x : R → Block n p → Levels n → ℂ),
      (∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖ ^ 2 = 1) →
      (∀ r h, α r h ≠ 0 → valid h (U h)) →
    ∑ r, ‖run c (clean _ a (prepared (2*κ) s α x r)) -
      clean _ a (transformed (2*κ) s α x U r)‖ ^ 2 ≤
        FiniteShears.squaredBound n l (Grid.spacing (2^(2*κ)))

def Supplied (κ d : ℕ) (x : Block n p) (U : Mat n) : Prop :=
  U ∈ unitaryGroup (Fin n) ℂ ∧ ‖decode d x - U‖ ≤ Grid.spacing (2^(2*κ)) ^ 2

def Hamiltonian (d : ℕ) (x : Block n p) (U : Mat n) : Prop :=
  IsSelfAdjoint (decode d x) ∧ ‖decode d x‖ ≤ 1 ∧ U = target d x

theorem certify (hk : 2 ≤ κ) {F : Block n p → Mat n} {valid : Block n p → Mat n → Prop}
    (h : Physical (2*κ) F B)
    (ha : ∀ x U, valid x U → U ∈ unitaryGroup (Fin n) ℂ ∧
      ‖F x - U‖ ≤ Grid.spacing (2^(2*κ)) ^ 2) :
    Certified κ F valid B := by
  obtain ⟨a,hw,c,hc,hr,hb,_⟩ := h
  refine ⟨a,hw,c,hc,hr,hb,?_⟩
  intro R _ U s l hl α hα x hx hu
  exact reference (by omega) F U hb s hl α hα x hx
    (fun r h hz => (ha h (U h) (hu r h hz)).1)
    (fun r h hz => (ha h (U h) (hu r h hz)).2)

theorem supplied (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
      Certified (n:=n) (p:=p) κ (decode d) (Supplied κ d) (budget C τ n p κ) := by
  obtain ⟨C,hC,h⟩ := with_supplied hτ
  refine ⟨C,hC,fun n p κ d hn hp hk hd => ?_⟩
  exact certify hk (h n p κ d hn hp hk hd) (fun _ _ hx => hx)

theorem lemma_E_3 (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
      Certified (n:=n) (p:=p) κ (control κ d (work p κ d)) (Hamiltonian d)
        (budget C τ n p κ) := by
  obtain ⟨C,hC,h⟩ := with_exponential hτ
  refine ⟨C,hC,fun n p κ d hn hp hk hd => ?_⟩
  apply certify hk (h n p κ d hn hp hk hd)
  intro x U hx
  obtain ⟨hh,hm,rfl⟩ := hx
  have : NeZero n := ⟨by omega⟩
  have hw : precision κ d + 3 ≤ work p κ d := by unfold work; omega
  obtain ⟨hu,ha⟩ := control_error hw x hh hm
  exact ⟨hu, ha.trans (ShearGatesTaylor.halfwidth κ)⟩

end FourierSchur.ShearGates

end
end

-- Shear End Action
section

/-! # E.3, occupation action on the finite degree cutoff

Closure is proved using the coordinate raising formula. The three
continuous shears give exact preservation of the coefficient norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearEndAction

open Finset Matrix MeasureTheory Shears ShearGradient ShearTranslation ShearCells
open ThreeModular FiniteShears ShearGatesReference ShearGatesNumbers ShearGatesFactors
open scoped Classical InnerProductSpace

variable {n l : ℕ}

abbrev Z (n : ℕ) := Signals (Fin n) → ℂ
abbrev Coeff (n : ℕ) := Levels n → ℂ

def cutoff (n l : ℕ) : Finset (Levels n) :=
  (Fintype.piFinset (fun _ => range (l+1))).filter
    (fun u => (∑ i, u i) ≤ l ∧ ∀ i, u (Sum.inr i) = 0)

theorem mem {u : Levels n} :
    u ∈ cutoff n l ↔ (∑ i, u i) ≤ l ∧ ∀ i, u (Sum.inr i) = 0 := by
  rw [cutoff, mem_filter]
  refine and_iff_right_of_imp fun h => Fintype.mem_piFinset.mpr fun i => ?_
  rw [mem_range]
  exact Nat.lt_succ_of_le ((single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.1)

theorem aux (n l : ℕ) : EmptyAux (cutoff n l) := by
  exact fun _ hu => (mem.mp hu).2

theorem degree (u : Levels n) (hu : u ∈ cutoff n l) : ∑ i, u i ≤ l := by
  exact (mem.mp hu).1

def space (n l : ℕ) : Submodule ℂ (Z n → ℂ) where
  carrier := {f | ∃ x : Coeff n, wave (cutoff n l) x = f}
  zero_mem' := by
    refine ⟨0, ?_⟩
    funext z
    simp [wave]
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨x+y, ?_⟩
    funext z
    simp only [wave, Pi.add_apply, add_mul, sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    refine ⟨c • x, ?_⟩
    funext z
    simp only [wave, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem basis (u : Levels n) (hu : u ∈ cutoff n l) : array u ∈ space n l := by
  refine ⟨fun v => if v = u then 1 else 0, ?_⟩
  funext z
  simp [wave, ite_mul, hu]

theorem linear_combination {s : Finset (Levels n)} (x : Coeff n) (T : Z n → Z n)
    (h : ∀ u ∈ s, (array u ∘ T) ∈ space n l) : wave s x ∘ T ∈ space n l := by
  have he : wave s x ∘ T = ∑ u ∈ s, x u • (array u ∘ T) := by
    funext z
    simp [wave, Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (h u hu)

theorem raised (i : Coordinate n) {u : Levels n} (hu : u ∈ cutoff n l) :
    raiseAt (Sum.inl i) u ∈ cutoff n (l+1) := by
  refine mem.mpr ⟨?_, fun j => by simp [raiseAt, aux n l u hu]⟩
  simp only [raiseAt, sum_add_distrib]
  simpa using Nat.add_le_add_right (degree u hu) 1

theorem multiplied (i : Coordinate n) {f : Z n → ℂ} (hf : f ∈ space n l) :
    (fun z : Z n => z (Sum.inl i) * f z) ∈ space n (l+1) := by
  obtain ⟨x,rfl⟩ := hf
  let g := fun u : Levels n => (x u * (Real.sqrt ((u (Sum.inl i):ℝ) + 1) : ℂ)) •
    array (raiseAt (Sum.inl i) u)
  have he : (fun z : Z n => z (Sum.inl i) * wave (cutoff n l) x z) =
      ∑ u ∈ cutoff n l, g u := by
    funext z
    rw [Finset.sum_apply, wave, Finset.mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_left_comm, coordinate_raise, ← mul_assoc]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (basis _ (raised i hu))

def exactMap (U : Mat n) : ThreeModular.Map (Signals (Fin n)) :=
  chain (rows (-(U.map star))) (rows Uᵀ)

theorem coordinates {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (z : Z n) (i : Coordinate n) :
    exactMap U z (Sum.inl i) = ∑ j, U j i.2 * z (Sum.inl (i.1,j)) := by
  exact congrFun (inverse_rows hu (ShearTranslation.split z)) (Sum.inl i)

theorem joined (z : Z n) : join (ShearTranslation.split z) = z := by
  exact (MeasurableEquiv.sumPiEquivProdPi (fun _ : Signals (Fin n) => ℂ)).symm_apply_apply z

theorem vacuum_fixed {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) :
    vacuum ∘ exactMap U = (vacuum : Z n → ℂ) := by
  funext z
  have hsize : ShearCells.size (exactMap U z) = ShearCells.size z := by
    let p := ShearTranslation.split z
    rw [← joined z]
    change ShearCells.size (exactMap U (join p)) = ShearCells.size (join p)
    rw [exactMap, inverse_rows hu, ModularShear.size_join, ModularShear.size_join]
    simp only [rows_unitary (transpose_mem_unitaryGroup_iff.mpr hu),
      show ∀ y : Coordinate n → ℂ, ShearCells.size (-y) = ShearCells.size y by
        intro y; simp [ShearCells.size], rows_unitary (Matrix.map_star_mem_unitaryGroup_iff.mpr hu)]
  rw [Function.comp_apply, vacuum_formula, vacuum_formula, show
    ∑ i, ‖exactMap U z i‖^2 = ∑ i, ‖z i‖^2 from hsize]

theorem decompose {u : Levels n} (hu : u ∈ cutoff n l) (hz : u ≠ 0) :
    ∃ i : Coordinate n, ∃ v : Levels n, u = raiseAt (Sum.inl i) v ∧
      v ∈ cutoff n (l-1) ∧ 0 < l := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  cases j with
  | inr i => exact (hj (aux n l u hu i)).elim
  | inl i =>
    let v := fun k => u k - if k = Sum.inl i then 1 else 0
    have he : u = raiseAt (Sum.inl i) v := by
      funext k
      by_cases hk : k = Sum.inl i
      · change u (Sum.inl i) ≠ 0 at hj
        simp [hk, v, raiseAt]
        omega
      · simp [raiseAt, v, hk]
    have ht : (∑ k, v k) + 1 ≤ l := by
      have hf := degree u hu
      rw [he] at hf
      simpa [raiseAt, sum_add_distrib] using hf
    refine ⟨i,v,he,mem.mpr ⟨by omega,?_⟩,by omega⟩
    exact fun j => by simp [v, aux n l u hu]

theorem raised_image {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ)
    (i : Coordinate n) (v : Levels n) (h : array v ∘ exactMap U ∈ space n l) :
    array (raiseAt (Sum.inl i) v) ∘ exactMap U ∈ space n (l+1) := by
  let t : ℂ := Real.sqrt ((v (Sum.inl i):ℝ) + 1)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have he : array (raiseAt (Sum.inl i) v) ∘ exactMap U =
      t⁻¹ • ∑ j, U j i.2 • (fun z : Z n => z (Sum.inl (i.1,j)) * array v (exactMap U z)) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Function.comp_apply]
    simp_rw [← mul_assoc (U _ _)]
    rw [← sum_mul, ← coordinates hu z i, coordinate_raise]
    exact (inv_mul_cancel_left₀ ht _).symm
  rw [he]
  apply Submodule.smul_mem
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (multiplied (i.1,j) h)

theorem image_basis {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ)
    (u : Levels n) (h : u ∈ cutoff n l) : array u ∘ exactMap U ∈ space n l := by
  have hz (k : ℕ) : array (0 : Levels n) ∘ exactMap U ∈ space n k := by
    change vacuum ∘ exactMap U ∈ _
    rw [vacuum_fixed hu]
    exact basis (0 : Levels n) (mem.mpr (by simp))
  induction l generalizing u with
  | zero =>
    by_cases he : u = 0
    · exact he.symm ▸ hz 0
    · obtain ⟨_,_,_,_,hf⟩ := decompose h he
      omega
  | succ l ih =>
    by_cases he : u = 0
    · exact he.symm ▸ hz (l+1)
    · obtain ⟨i,v,rfl,hv,_⟩ := decompose h he
      exact raised_image hu i v (ih v hv)

open CellPermutation

theorem wave_norm (s : Finset (Levels n)) (x : Coeff n) :
    MemLp (wave s x) 2 volume ∧ (∫ z, energy (wave s x) z) = ∑ u ∈ s, ‖x u‖ ^ 2 := by
  let f := fun u : Levels n => x u • basisWave u
  let F := ∑ u ∈ s, f u
  have h (u : Levels n) : ∀ᵐ z ∂volume, f u z = x u * array u z := by
    filter_upwards [Lp.coeFn_smul (x u) (basisWave u), (array_memLp u).coeFn_toLp] with z hz hb
    change (basisWave u) z = _ at hb
    change (x u • basisWave u) z = _
    rw [hz, Pi.smul_apply, smul_eq_mul, hb]
  have he : ⇑F =ᵐ[volume] wave s x := by
    filter_upwards [Lp.coeFn_fun_finsetSum s f, ae_all_iff.mpr h] with z hz h'
    change (∑ u ∈ s, f u) z = _
    rw [hz]
    exact sum_congr rfl fun u _ => h' u
  refine ⟨(Lp.memLp F).ae_eq he, ?_⟩
  have hsq : (∫ z, energy (wave s x) z) = ∫ z, ‖F z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
    rfl
  rw [hsq, integral_square]
  apply Complex.ofReal_injective
  have hs : ⟪F,F⟫_ℂ = (‖F‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← hs, Complex.ofReal_sum]
  unfold F f
  rw [array_orthonormal.inner_sum]
  exact sum_congr rfl fun u _ => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem preserving {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (exactMap U) volume volume := by
  have h₁ := turn_control (A:=rows (-(U.map star)))
    (fun z => (rows_unitary (neg_conjugate_unitary hu) z).le)
  have h₂ := turn_control (A:=rows Uᵀ)
    (fun z => (rows_unitary (transpose_mem_unitaryGroup_iff.mpr hu) z).le)
  exact (composed (composed (composed (identity _) h₁) h₂) h₁).1

theorem equality {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ)
    {s : Finset (Levels n)} {x y : Coeff n} (he : wave s y = wave s x ∘ exactMap U) :
    input s y = ideal U s x ∧ ∑ u ∈ s, ‖y u‖^2 = ∑ u ∈ s, ‖x u‖^2 := by
  constructor
  · funext p
    rw [input, he, Function.comp_apply, exactMap, inverse_rows hu]
    rfl
  · have hm := preserving hu
    have hi := (energy_integrable (wave_norm s x).1).aestronglyMeasurable
    rw [← (wave_norm s y).2, ← (wave_norm s x).2, he]
    have h := integral_map hm.measurable.aemeasurable
      (show AEStronglyMeasurable (energy (wave s x)) (Measure.map (exactMap U) volume) by
        rw [hm.map_eq]; exact hi)
    rw [hm.map_eq] at h
    exact h.symm

theorem action {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (l : ℕ) (x : Coeff n) :
    ∃ y : Coeff n, input (cutoff n l) y = ideal U (cutoff n l) x ∧
      ∑ u ∈ cutoff n l, ‖y u‖^2 = ∑ u ∈ cutoff n l, ‖x u‖^2 := by
  obtain ⟨y,hy⟩ := linear_combination (s:=cutoff n l) x (exactMap U) (image_basis hu)
  exact ⟨y,equality hu hy⟩

theorem unique {s : Finset (Levels n)} {x y : Coeff n} (h : input s x = input s y) :
    ∀ u ∈ s, x u = y u := by
  have he : wave s (x-y) = 0 := by
    funext z
    have ha : wave s x z = wave s y z := by
      rw [← joined z]
      exact congrFun h (ShearTranslation.split z)
    simp only [wave, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr ha
  have ht := (wave_norm s (x-y)).2
  rw [he] at ht
  simp only [energy, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero] at ht
  intro u hu
  have hh := ((single_le_sum (f:=fun v => ‖(x-y) v‖^2) (fun _ _ => sq_nonneg _) hu).trans ht.ge)
  have h0 : ‖(x-y) u‖ = 0 := by nlinarith [norm_nonneg ((x-y) u)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end FourierSchur.ShearEndAction

end
end

-- Shear Gates Tensor
section

/-! # Packing the two arrays with a reference

The reference and retained control are indexed together with the
occupied array. The vacuum is a separate factor. Tensoring and adding
clean arithmetic workspace preserves the product of the two norms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ShearGatesTensor

open Finset Model Matrix ShearGatesWords ShearGatesNumbers ShearGatesPhysical
open ShearGatesReference ShearGatesFactors

variable {R : Type} [Fintype R] {n p q a : ℕ}

abbrev Joint (R : Type) (b : ℕ) := PiLp 2 (fun _ : R => Space b)
abbrev Data (R : Type) (n p q : ℕ) := EuclideanSpace ℂ (R × Block n p × GridCode n q)

def tensor (a : ℕ) (y : Data R n p q) (v : ArrayState n q) :
    Joint R (size n p q + a) :=
  WithLp.toLp 2 (fun r => clean (size n p q) a (vector (p:=p) (q:=q)
    (fun h z => y (r,h,z.1) * v z.2)))

omit [Fintype R] in
theorem tensor_apply (y : Data R n p q) (v : ArrayState n q) (r : R) :
    tensor a y v r = clean (size n p q) a (vector (p:=p) (q:=q)
      (fun h z => y (r,h,z.1) * v z.2)) := by
  rfl

theorem tensor_norm (a : ℕ) (y : Data R n p q) (v : ArrayState n q) :
    ‖tensor a y v‖ = ‖y‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  change ‖clean (size n p q) a (vector (p:=p) (q:=q) (fun h z =>
    y (r,h,z.1) * v z.2))‖ ^ 2 = _
  rw [LinearIsometry.norm_map, EuclideanSpace.norm_sq_eq, ← (index n p q).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type (α₁:=Block n p) (α₂:=GridCode n q), sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by rw [at_index, norm_mul, mul_pow]

theorem tensor_difference (a : ℕ) (y z : Data R n p q) (v w : ArrayState n q) :
    tensor a z v - tensor a y w = tensor a z (v - w) + tensor a (z - y) w := by
  apply PiLp.ext
  intro r
  rw [PiLp.sub_apply, PiLp.add_apply, tensor_apply, tensor_apply, tensor_apply, tensor_apply,
    ← map_sub, ← map_add]
  apply congrArg (clean _ _)
  apply PiLp.ext
  intro i
  simp only [PiLp.sub_apply, PiLp.add_apply, vector]
  ring

theorem tensor_bound (a : ℕ) (y z : Data R n p q) (v w : ArrayState n q) {δ : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hy : ‖z - y‖ ≤ δ) (hv : ‖v - w‖ ≤ δ) :
    ‖tensor a z v - tensor a y w‖ ≤ 2*δ := by
  rw [tensor_difference]
  apply (norm_add_le _ _).trans
  rw [tensor_norm, tensor_norm, two_mul]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hv)
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hy)

def data (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) : Data R n p q :=
  WithLp.toLp 2 (fun z => α z.1 z.2.1 * average q (occupied s (x z.1 z.2.1)) z.2.2)

def desired (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (U : Block n p → Mat n) : Data R n p q :=
  WithLp.toLp 2 (fun z => α z.1 z.2.1 *
    average q (occupied s (x z.1 z.2.1) ∘ FiniteShears.rows (U z.2.1)ᵀ) z.2.2)

theorem pack_input {s : Finset (Levels n)} (hs : EmptyAux s) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (r : R) :
    tensor a (data q s α x) (empty n q) r = clean _ a (prepared q s α x r) := by
  unfold prepared
  rw [tensor_apply]
  apply congrArg (clean _ _)
  apply congrArg vector
  funext h z
  obtain ⟨j,k⟩ := z
  rw [input_average hs]
  exact mul_assoc _ _ _

theorem pack_output {s : Finset (Levels n)} (hs : EmptyAux s) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (U : Block n p → Mat n)
    (hu : ∀ r h, α r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ) (r : R) :
    tensor a (desired q s α x U) (empty n q) r = clean _ a (transformed q s α x U r) := by
  unfold transformed
  rw [tensor_apply]
  apply congrArg (clean _ _)
  apply congrArg vector
  funext h z
  obtain ⟨j,k⟩ := z
  by_cases hz : α r h = 0
  · simp [desired,hz]
  · rw [ideal_average hs _ (hu r h hz)]
    exact mul_assoc _ _ _

end FourierSchur.ShearGatesTensor

end
end

-- C Two Output
section

/-! # The inverse block read before using the current bit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoOutput
open CTwoBase CTwoRow CTwoStability CTwoSystem CTwoSweep CTwoPrecision Finset
open CTwoRound (Kernel decode)
variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (K : Kernel ι (precision L)) (T : Data m ι (precision L)) (p : Fin m → Bool)

/-- At the meeting site both roundings are charged. Other sites have only one. -/
def total (i j : Fin m) : Block ι :=
  (if j ≤ i then debt K T p false j else 0) + (if i ≤ j then debt K T p true j else 0)

def center (i : Fin m) : Block ι :=
  decode (diag T i none) - decode (corr K T p false i) - decode (corr K T p true i)

theorem total_small (h : Stable (band T) L) (hs : Size m ι L) (i : Fin m) :
    Small L (total K T p i) univ := by
  intro j _ a b
  have h₁ := (good K T p h hs false j).small a b
  have h₂ := (good K T p h hs true j).small a b
  rw [total,Matrix.add_apply,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split
    · exact h₁
    · rw [Matrix.zero_apply, abs_zero]
      positivity
  · split
    · exact h₂
    · rw [Matrix.zero_apply, abs_zero]
      positivity

theorem off_center (d : Bool) {i j : Fin m} (h : pos d j < pos d i) :
    diagonal (band T) p (Ici i) j + total K T p i j =
      decode (diag T j (select d p j)) + debt K T p d j := by
  cases d
  · have hj : j < i := h
    simp [diagonal,band,select,total,hj.le,hj.not_ge]
  · have hj : i < j := Fin.rev_lt_rev.mp h
    simp [diagonal,band,select,total,hj.le,hj.not_ge]

theorem solve (h : Stable (band T) L) (hs : Size m ι L) (i : Fin m) :
    IsUnit (center K T p i).det ∧
    ∀ a b, |(center K T p i)⁻¹ a b / 2 - output (band T) p i a b| ≤ 2/((scale L)^2)^4 := by
  have he := total_small K T p h hs i
  obtain ⟨hu,_,herr⟩ := invertible h hs p (Ici i) univ (fun _ _ _ _ _ _ _ => mem_univ _) he
  let q : ↑(univ : Finset (Fin m)) := ⟨i,mem_univ _⟩
  let X := column T p (Ici i) univ (total K T p i) q
  have row (j : Fin m) :
      (diagonal (band T) p (Ici i) j + total K T p i j) * X j +
        link T false j X + link T true j X = if j = i then 1 else 0 :=
    column_equation T p _ _ _ hu q j (mem_univ _)
  have hh (d : Bool) : link T d i X = -(exactAt K T p d i * X i) := by
    refine propagate K T p d i X (fun j _ => (good K T p h hs d j).unit) ?_
    intro j hj
    have hji : j ≠ i := fun e => hj.ne (congrArg (pos d) e)
    have ht := row j
    rw [off_center K T p d hj,if_neg hji] at ht
    cases d
    · exact ht
    · rw [add_right_comm]
      exact ht
  have hx : center K T p i * X i = 1 := by
    have hr := row i
    rw [if_pos rfl,hh false,hh true] at hr
    refine Eq.trans ?_ hr
    simp only [center,diagonal,band,mem_Ici,le_refl,if_true,total,debt,
      Matrix.add_mul,Matrix.sub_mul]
    abel
  obtain ⟨hc,hv⟩ := solved hx
  refine ⟨hc,fun a b => ?_⟩
  have eqx : X i a b =
      (perturbed (band T) p (Ici i) univ (total K T p i))⁻¹ (idx i a) (idx i b) :=
    column_mem T p _ _ _ q q a b
  rw [hv,eqx,output,← sub_div,abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right (herr (idx i a) (idx i b)) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_of_eq (by ring))

end FourierSchur.CTwoOutput

end
end

-- C Build Band
section

/-! C.4. Reorder the interval equations site by site. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBand
open Interpolation CFourKernel CFourPrincipal CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer CBuildBase CBuildModel
variable {m L : ℕ}

abbrev v : Lane L := .inl ()
abbrev u (c : Bool) : Lane L := .inr (.inl c)
abbrev w (b : Bool) (s : Code L) (a : Deg L) : Lane L := .inr (.inr (b,s,a))

def fiber (J : Finset (Fin m)) : (J × Lane L) ≃ CFour.Vars J L where
  toFun
    | (i,.inl _) => .inl i
    | (i,.inr (.inl c)) => .inr (.inl (i,c))
    | (i,.inr (.inr t)) => .inr (.inr (i,t))
  invFun
    | .inl i => (i,v)
    | .inr (.inl (i,c)) => (i,u c)
    | .inr (.inr (i,t)) => (i,.inr (.inr t))
  left_inv := by rintro ⟨i,(_|c|t)⟩ <;> rfl
  right_inv := by rintro (i|⟨i,c⟩|⟨i,t⟩) <;> rfl

variable (A : Sites m L) (f : Weights m L)

def localEntry (i : Fin m) (h : Option Bool) : Lane L → Lane L → ℝ
  | .inl _, .inr (.inl c) => if h = none then 1/2 else if h = some c then 1 else 0
  | .inr (.inl c), .inl _ => -f.diag i c
  | .inr (.inl c), .inr (.inl d) => if c = d then 1 else 0
  | .inr (.inl c), .inr (.inr (b,s,a)) => -f.tap i c b s a
  | .inr (.inr (b,s,a)), .inl _ => -(if s = none then power A b i a else 0)
  | .inr (.inr t), .inr (.inr t') => if t = t' then 1 else 0
  | _, _ => 0

def nearEntry (i j : Fin m) : Lane L → Lane L → ℝ
  | .inr (.inr (b,s,a)), .inr (.inr (c,t,d)) =>
    -(if (b = c ∧ (s = send A c i j t ∧ a = d)) ∧ rank c i = rank c j + 1 then 1 else 0)
  | _, _ => 0

def band : CTwoSystem.Band m (Lane L) where
  diag i h := of (localEntry A f i h)
  lo i := if h : 0 < i.val then of (nearEntry A i ⟨i.val-1,by omega⟩) else 0
  hi i := if h : i.val+1 < m then of (nearEntry A i ⟨i.val+1,h⟩) else 0

variable (J : Finset (Fin m)) (p : Bits m) (U : Finset (Fin m))

theorem same (i : J) (x y : Lane L) :
    CTwoSystem.diagonal (band A f) p U i.val x y =
    matrix A f J p U (fiber J (i,x)) (fiber J (i,y)) := by
  rcases x with (_|c|⟨b,s,a⟩) <;> rcases y with (_|d|⟨b',t,a'⟩) <;>
    simp [CTwoSystem.diagonal,band,localEntry,matrix,system,H,aux,fiber,CFourSystem.choose,
      CBuildModel.diag,taps,inject,Z,R,Step,Matrix.one_apply]
  split <;> simp_all

theorem distinct (i j : J) (hne : i ≠ j) (x y : Lane L) :
    nearEntry A i.val j.val x y =
    matrix A f J p U (fiber J (i,x)) (fiber J (j,y)) := by
  rcases x with (_|c|⟨b,s,a⟩) <;> rcases y with (_|d|⟨b',t,a'⟩) <;>
    simp [nearEntry,matrix,system,H,aux,fiber,CFourSystem.choose,CBuildModel.diag,taps,inject,
      Z,R,Step,CFourRoute.Path,plan,Prod.ext_iff,hne,Ne.symm hne]
  by_cases e : rank b' i.val = rank b' j.val + 1
  · simp [e]
  · simp [e]

theorem layout :
    CTwoSystem.full (band A f) p U J = (matrix A f J p U).submatrix (fiber J) (fiber J) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [CTwoSystem.full,of_apply,CTwoSystem.entry,submatrix_apply,Subtype.val_inj]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    exact same A f J p U i x y
  rw [if_neg e,← distinct A f J p U i j e]
  split
  · have hp : 0 < i.val.val := by omega
    have hj : (⟨i.val.val-1,by omega⟩ : Fin m) = j.val := Fin.ext (by simp; omega)
    simp only [band,dif_pos hp,hj,of_apply]
  split
  · have hp : i.val.val + 1 < m := by omega
    have hj : (⟨i.val.val+1,hp⟩ : Fin m) = j.val := Fin.ext (by simp; omega)
    simp only [band,dif_pos hp,hj,of_apply]
  have ne (c : Bool) : rank c i.val ≠ rank c j.val + 1 := by
    cases c <;> simp [CFourKernel.rank] <;> omega
  rcases x with (_|c|⟨b,s,a⟩) <;> rcases y with (_|d|⟨b',t,a'⟩) <;>
    simp [nearEntry,ne]

local instance (J : Finset (Fin m)) (L : ℕ) : DecidableEq (CFour.Vars J L) :=
  CFour.blockDecEq J (Memory J L)

theorem bounds (hf : Valid A f) (h : Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (band A f) p U J) (CTwoSystem.scale L) := by
  have hh := interval_bound A f J hf h p U
  have hi := CBuildBlank.rearrange_inv (fiber J) hh.1
  rw [layout]
  refine ⟨hi.1,CBuildBlank.rearrange _ hh.2.1,?_⟩
  rw [hi.2]
  exact CBuildBlank.rearrange _ hh.2.2

theorem stable (hf : Valid A f) : CTwoSystem.Stable (band A f) L := by
  constructor
  intro p U J h
  have hh := bounds A f J p U hf h
  exact ⟨hh.1,CBuildBlank.pointwise hh.2.1,CBuildBlank.pointwise hh.2.2⟩

end FourierSchur.CBuildBand

end
end
