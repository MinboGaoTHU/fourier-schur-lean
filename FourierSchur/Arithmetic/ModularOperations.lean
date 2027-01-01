import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.Foundations.Encodings
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.Interactions.TwistSites
import FourierSchur.Interactions.PhaseLogCalls
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Uniformity.ReversibleEvaluation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.MainResults.TransformDefinitions
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Order.Interval.Finset.Fin

-- Three Modular
section

/-! # Composition of the three modular shears in Appendix E.3 -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ThreeModular

open MeasureTheory Finset ShearGradient ShearTranslation ShearCells ModularShear

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]

abbrev Map (I : Type*) := (I → ℂ) →ₗ[ℝ] (I → ℂ)
abbrev Point (N : ℕ) (I : Type*) := Code N I × Code N I

def Transform (T : Phase I →ₗ[ℝ] Phase I) (C : ℝ) : Prop :=
  MeasurePreserving T volume volume ∧ 0 ≤ C ∧
  (∀ z, size (T z) ≤ C * size z) ∧ (∀ z, size z ≤ C * size (T z))

omit [DecidableEq I] in
theorem identity (I : Type*) [Fintype I] : Transform (I := I) LinearMap.id 1 := by
  refine ⟨MeasurePreserving.id _, zero_le_one, ?_, ?_⟩ <;> intro z <;> simp

omit [DecidableEq I] in
theorem composed {T U : Phase I →ₗ[ℝ] Phase I} {C D : ℝ}
    (ht : Transform T C) (hu : Transform U D) :
    Transform (T.comp U) (C*D) := by
  refine ⟨ht.1.comp hu.1, mul_nonneg ht.2.1 hu.2.1, ?_, ?_⟩
  · intro z
    rw [LinearMap.comp_apply, mul_assoc]
    exact (ht.2.2.1 _).trans (mul_le_mul_of_nonneg_left (hu.2.2.1 _) ht.2.1)
  · intro z
    rw [LinearMap.comp_apply, mul_comm C D, mul_assoc]
    exact (hu.2.2.2 _).trans (mul_le_mul_of_nonneg_left (ht.2.2.2 _) hu.2.1)

def turn (A : Map I) : Phase I →ₗ[ℝ] Phase I where
  toFun z := pushed A (ShearTranslation.split z).swap
  map_add' z w := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      let p := ShearTranslation.split z
      let q := ShearTranslation.split w
      change p.1 i + q.1 i + A (p.2 + q.2) i = p.1 i + A p.2 i + (q.1 i + A q.2 i)
      rw [map_add, Pi.add_apply]
      ring
  map_smul' c z := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      let p := ShearTranslation.split z
      change c • p.1 i + A (c • p.2) i = c • (p.1 i + A p.2 i)
      rw [map_smul, Pi.smul_apply, smul_add]

omit [Fintype I] [DecidableEq I] in
theorem turn_join (A : Map I) (p : Pair I) :
    turn A (join p) = join (p.2, p.1 + A p.2) := by rfl

omit [DecidableEq I] in
theorem turn_control {A : Map I} (hA : ∀ z, size (A z) ≤ size z) :
    Transform (turn A) 3 := by
  have hp : MeasurePreserving (ShearTranslation.split (I := I)) volume volume :=
    volume_measurePreserving_sumPiEquivProdPi _
  have hs : MeasurePreserving (@Prod.swap (I → ℂ) (I → ℂ)) volume volume :=
    Measure.measurePreserving_swap
  refine ⟨(pushed_volume A A.continuous_of_finiteDimensional.measurable).comp (hs.comp hp),
    by norm_num, ?_, ?_⟩
  · intro z
    let p := (ShearTranslation.split z).swap
    have hz : size z = size p.1 + size p.2 := by
      rw [add_comm]
      simpa [p, join, ShearTranslation.split] using size_join (ShearTranslation.split z)
    change size (pushed A p) ≤ _
    rw [pushed, size_join, hz]
    change size p.1 + size (p.2 + A p.1) ≤ _
    linarith [size_add p.2 (A p.1), hA p.1, size_nonneg p.2]
  · intro z
    have hz : size z = size (ShearTranslation.split z).2 + size (ShearTranslation.split z).1 := by
      rw [add_comm]
      simpa [join, ShearTranslation.split] using size_join (ShearTranslation.split z)
    rw [hz]
    exact size_pushed hA (ShearTranslation.split z).swap

def rotate (d : Code N I → Delta I) : Equiv.Perm (Point N I) :=
  (Equiv.prodComm _ _).trans (permute d)

omit [DecidableEq I] [NeZero N] in
theorem amplitude_swap (k : Point N I) (f : Pair I → ℂ) :
    amplitude k.swap f = amplitude k (f ∘ Prod.swap) := by
  have he : Prod.swap ⁻¹' tile k.swap = tile k := by
    ext p
    exact and_comm
  have hs : MeasurePreserving (@Prod.swap (I → ℂ) (I → ℂ)) volume volume :=
    Measure.measurePreserving_swap
  have hi := hs.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f (tile k.swap)
  rw [he] at hi
  unfold amplitude CellPermutation.sample
  rw [← hi]
  rfl

def Accurate (A : Map I) (d : Code N I → Delta I) (δ : ℝ) : Prop :=
  (∀ y, size (A y) ≤ size y) ∧
  ∀ k, ∀ y ∈ boxC k, size (liftDelta (Grid.spacing N) (d k) - A y) ≤ δ

theorem rotate_error (hn : 4 ≤ N) (he : Even N)
    (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {δ : ℝ} (hδ : 0 ≤ δ) {A : Map I} {d : Code N I → Delta I} (ha : Accurate A d δ)
    {T : Phase I →ₗ[ℝ] Phase I} {C : ℝ} (ht : Transform T C) :
    ∑ p, ‖amplitude (rotate d p) (state s x T) -
      amplitude p (state s x (T.comp (turn A)))‖ ^ 2 ≤
      error (Grid.spacing N) δ C ((Fintype.card (I ⊕ I) : ℝ) + l) := by
  let f := fun q => ‖amplitude (permute d q) (state s x T) -
    amplitude q (shifted s x T A)‖ ^ 2
  have h (p : Point N I) : ‖amplitude (rotate d p) (state s x T) -
      amplitude p (state s x (T.comp (turn A)))‖ ^ 2 = f (Equiv.prodComm _ _ p) := by
    change _ = ‖amplitude (rotate d p) (state s x T) - amplitude p.swap (shifted s x T A)‖ ^ 2
    rw [amplitude_swap]
    rfl
  simp_rw [h]
  rw [Equiv.sum_comp]
  exact one_step hn he s x hx l hl (A := A) A.continuous_of_finiteDimensional.measurable ha.1 d hδ
    ha.2 T ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

def chain (A B : Map I) : Phase I →ₗ[ℝ] Phase I :=
  ((LinearMap.id.comp (turn A)).comp (turn B)).comp (turn A)

def action (d e : Code N I → Delta I) : Equiv.Perm (Point N I) :=
  ((rotate d).trans (rotate e)).trans (rotate d)

def total (h δ m : ℝ) := 3 * (error h δ 1 m + error h δ 3 m + error h δ 9 m)

theorem compose_three {ι : Type*} [Fintype ι] (P Q : Equiv.Perm ι)
    (u v w y : ι → ℂ) {a b c : ℝ}
    (hu : ∑ i, ‖u (P i) - v i‖ ^ 2 ≤ a)
    (hv : ∑ i, ‖v (Q i) - w i‖ ^ 2 ≤ b)
    (hw : ∑ i, ‖w (P i) - y i‖ ^ 2 ≤ c) :
    ∑ i, ‖u (P (Q (P i))) - y i‖ ^ 2 ≤ 3 * (a + b + c) := by
  refine (sum_le_sum fun i _ =>
    ShearDisplacement.square_error _ (v (Q (P i))) (w (P i)) _).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) hw) (by norm_num)
  · exact (Equiv.sum_comp (P.trans Q) (fun i => ‖u (P i) - v i‖ ^ 2)).trans_le hu
  · exact (Equiv.sum_comp P (fun i => ‖v (Q i) - w i‖ ^ 2)).trans_le hv

theorem three_steps (hn : 4 ≤ N) (he : Even N)
    (s : Finset (I ⊕ I → ℕ)) (x : (I ⊕ I → ℕ) → ℂ)
    (hx : ∑ u ∈ s, ‖x u‖ ^ 2 = 1) (l : ℕ) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    {δ : ℝ} (hδ : 0 ≤ δ) {A B : Map I} {d e : Code N I → Delta I}
    (ha : Accurate A d δ) (hb : Accurate B e δ) :
    ∑ p, ‖amplitude (action d e p) (state s x LinearMap.id) -
      amplitude p (state s x (chain A B))‖ ^ 2 ≤
      total (Grid.spacing N) δ ((Fintype.card (I ⊕ I) : ℝ) + l) := by
  have h₀ := identity I
  have h₁ := composed h₀ (turn_control ha.1)
  have h₂ := composed h₁ (turn_control hb.1)
  rw [one_mul] at h₁
  rw [one_mul, show (3:ℝ)*3 = 9 by norm_num] at h₂
  exact compose_three (rotate d) (rotate e)
    (fun p => amplitude p (state s x LinearMap.id))
    (fun p => amplitude p (state s x (LinearMap.id.comp (turn A))))
    (fun p => amplitude p (state s x ((LinearMap.id.comp (turn A)).comp (turn B))))
    (fun p => amplitude p (state s x (chain A B)))
    (rotate_error hn he s x hx l hl hδ ha h₀)
    (rotate_error hn he s x hx l hl hδ hb h₁)
    (rotate_error hn he s x hx l hl hδ ha h₂)

omit [Fintype I] [DecidableEq I] in
theorem chain_apply (A B : Map I) (p : Pair I) :
    chain A B (join p) =
      join (p.2 + B (p.1 + A p.2), p.1 + A p.2 + A (p.2 + B (p.1 + A p.2))) := by rfl

omit [Fintype I] [DecidableEq I] [NeZero N] in
theorem action_apply (d e : Code N I → Delta I) (p : Point N I) :
    action d e p =
      (p.2 + encodeDelta N (e (p.1 + encodeDelta N (d p.2))),
      p.1 + encodeDelta N (d p.2) +
        encodeDelta N (d (p.2 + encodeDelta N (e (p.1 + encodeDelta N (d p.2)))))) := by rfl

end FourierSchur.ThreeModular

end
end

-- Design Fixed Slice
section

/-! # Lemma 7.3. The invariant subspace with untreated external registers -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.DesignInterval
open DesignWalk

variable {J R : Type} [Fintype J] {t d : ℕ}
  (q : J ≃ Ind t d × R)
  (ρ : Haar.Group d →* (EuclideanSpace ℂ J ≃ₗᵢ[ℂ] EuclideanSpace ℂ J))

def actsInside : Prop := ∀ U x r, slice q r (ρ U x) = rep t d U (slice q r x)

theorem fixed_iff (h : actsInside q ρ) (x : EuclideanSpace ℂ J) :
    x ∈ fixed ρ ↔ ∀ r, slice q r x ∈ fixed (rep t d) := by
  constructor
  · intro hx r U
    rw [← h U x r,show ρ U x = x from hx U]
  · intro hx U
    apply slice_injective q
    funext r
    change slice q r (ρ U x) = slice q r x
    rw [h U x r]
    exact hx r U

theorem fixed_eq (h : actsInside q ρ) :
    fixed ρ = slices q (fixed (rep t d)) := by
  ext x
  exact fixed_iff q ρ h x

theorem stable_slice (ht : t ≤ d) (h : actsInside q ρ) :
    fixed ρ = slices q (Submodule.span ℂ (Set.range (DesignGram.e d t))) := by
  rw [fixed_eq q ρ h,DesignFixed.stable ht]

theorem decompose_slice (ht : t ≤ d) (h : actsInside q ρ)
    {x : EuclideanSpace ℂ J} (hx : x ∈ fixed ρ) :
    ∃ c : R → Equiv.Perm (Fin t) → ℂ, ∀ r,
      slice q r x = ∑ π, c r π • DesignGram.e d t π := by
  choose c hc using fun r => DesignFixed.decompose ht ((fixed_iff q ρ h x).mp hx r)
  exact ⟨c,hc⟩

theorem expand_iff (ht : t ≤ d) (h : actsInside q ρ) (x : EuclideanSpace ℂ J) :
    x ∈ fixed ρ ↔ ∃ c : R → Equiv.Perm (Fin t) → ℂ, ∀ i r,
      x (q.symm (i,r)) = ∑ π, c r π * DesignGram.e d t π i := by
  constructor
  · intro hx
    obtain ⟨c,hc⟩ := decompose_slice q ρ ht h hx
    refine ⟨c,fun i r => ?_⟩
    change slice q r x i = _
    rw [hc,WithLp.ofLp_sum,Finset.sum_apply]
    rfl
  · rintro ⟨c,hc⟩
    apply (fixed_iff q ρ h x).mpr
    intro r
    have he : slice q r x = ∑ π, c r π • DesignGram.e d t π := by
      apply PiLp.ext
      intro i
      rw [slice_apply,hc,WithLp.ofLp_sum,Finset.sum_apply]
      rfl
    rw [he]
    exact Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ (DesignFixed.mem_fixed π)

end FourierSchur.DesignInterval

end
end

-- Design Interval Block
section

/-! # Lemma 7.3. Reindexing all positive and conjugate copies by a wire layout -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.DesignInterval
open Model Control
open MPSCoordinates (index)

abbrev Ix (t n : ℕ) := DesignWalk.Ind t (2^n)
abbrev Vec (t n : ℕ) := DesignWalk.Space t (2^n)

variable {t n k a b c : ℕ}

def bitBlock (e : Layout n k a) : Fin (2^n) ≃ Fin (2^k) × Fin (2^a) :=
  (index n).symm.trans ((splitBits e).trans ((Equiv.sigmaEquivProd _ _).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (index k) (index a)))))

theorem bitBlock_symm (e : Layout n k a) (p : Fin (2^k)) (r : Fin (2^a)) :
    (bitBlock e).symm (p,r) = index n (pack e ((index a).symm r) ((index k).symm p)) := rfl

theorem bitBlock_left (e : Layout n k a) (x : Fin (2^n)) (j : Fin k) :
    (index k).symm (bitBlock e x).1 j = (index n).symm x (e (.inl j)) := by
  change (index k).symm (index k (splitBits e ((index n).symm x)).2) j = _
  rw [Equiv.symm_apply_apply,splitBits_active]

theorem bitBlock_right (e : Layout n k a) (x : Fin (2^n)) (j : Fin a) :
    (index a).symm (bitBlock e x).2 j = (index n).symm x (e (.inr j)) := by
  change (index a).symm (index a (splitBits e ((index n).symm x)).1) j = _
  rw [Equiv.symm_apply_apply,splitBits_inactive]

def wordBlock (t : ℕ) (e : Layout n k a) :
    Haar.Word t (2^n) ≃ Haar.Word t (2^k) × Haar.Word t (2^a) where
  toFun x := (fun p => (bitBlock e (x p)).1,fun p => (bitBlock e (x p)).2)
  invFun y p := (bitBlock e).symm (y.1 p,y.2 p)
  left_inv x := by funext p; exact (bitBlock e).symm_apply_apply (x p)
  right_inv y := by
    apply Prod.ext <;> funext p <;> simp only [Equiv.apply_symm_apply]

def block (t : ℕ) (e : Layout n k a) : Ix t n ≃ Ix t k × Ix t a where
  toFun x := (((wordBlock t e x.1).1,(wordBlock t e x.2).1),
    ((wordBlock t e x.1).2,(wordBlock t e x.2).2))
  invFun y := ((wordBlock t e).symm (y.1.1,y.2.1),(wordBlock t e).symm (y.1.2,y.2.2))
  left_inv x := by simp only [Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv y := by simp only [Prod.mk.eta,Equiv.apply_symm_apply]

theorem bit_nest (e : Layout n k a) (f : Layout k b c) (r : Fin (2^a)) (z : Fin (2^c))
    (u : Fin (2^b)) : (bitBlock (nest e f)).symm (u,(bitBlock (flat c a)).symm (z,r)) =
    (bitBlock e).symm ((bitBlock f).symm (u,z),r) := by
  simp only [bitBlock_symm,Equiv.symm_apply_apply,pack_nest]

theorem block_nest (e : Layout n k a) (f : Layout k b c) (r : Ix t a) (z : Ix t c)
    (i : Ix t b) : (block t (nest e f)).symm (i,(block t (flat c a)).symm (z,r)) =
    (block t e).symm ((block t f).symm (i,z),r) := by
  apply Prod.ext
  · funext p; exact bit_nest e f (r.1 p) (z.1 p) (i.1 p)
  · funext p; exact bit_nest e f (r.2 p) (z.2 p) (i.2 p)

theorem nested_slice (e : Layout n k a) (f : Layout k b c)
    (u : Vec t n) (K : Submodule ℂ (Vec t b)) :
    (∀ r, slice (block t (nest e f)) r u ∈ K) ↔
    ∀ r z, slice (block t f) z (slice (block t e) r u) ∈ K := by
  have hs (r : Ix t a) (z : Ix t c) :
      slice (block t (nest e f)) ((block t (flat c a)).symm (z,r)) u =
      slice (block t f) z (slice (block t e) r u) := by
    apply PiLp.ext
    intro i
    rw [slice_apply,slice_apply,slice_apply,block_nest]
  constructor
  · intro h r z
    rw [← hs]
    exact h _
  intro h w
  obtain ⟨⟨z,r⟩,rfl⟩ := (block t (flat c a)).symm.surjective w
  rw [hs]
  exact h _ _

end FourierSchur.DesignInterval

end
end

-- Design Walk Distribution
section

/-! # Lemma 7.3. The uniform product distribution, including multiplicities -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignWalk
open Model (UnitaryOn)
open scoped InnerProductSpace Matrix.Norms.L2Operator Classical

abbrev qubit (t b : ℕ) := (rep t (2^b)).comp (asMatrix b).toMonoidHom

theorem fixed_qubit (t b : ℕ) : fixed (qubit t b) = fixed (rep t (2^b)) := by
  ext x
  constructor
  · intro h U
    obtain ⟨V,rfl⟩ := (asMatrix b).surjective U
    exact h V
  · intro h U
    exact h (asMatrix b U)

variable {I : Type} [Fintype I] [Nonempty I] {b t : ℕ}

def design (S : I → UnitaryOn b) (n : ℕ) : Haar.Design (2^b) where
  n := Fintype.card (Fin n → I)
  p _ := (Fintype.card (Fin n → I) : ℝ)⁻¹
  U j := asMatrix b (walk S ((Fintype.equivFin (Fin n → I)).symm j))
  nonneg _ := by positivity
  total := by
    have h : (Fintype.card (Fin n → I):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ h]

theorem design_coeff (S : I → UnitaryOn b) (n : ℕ) (i j : Ind t (2^b)) :
    (∑ k, ((design S n).p k : ℂ) *
      Haar.balanced i.1 i.2 j.1 j.2 ((design S n).U k)) =
      ⟪basis i,(step (qubit t b) S ^ n) (basis j)⟫_ℂ := by
  rw [← average,inner_smul_right,inner_sum,Finset.mul_sum]
  have h (w : Fin n → I) : ⟪basis i,qubit t b (walk S w) (basis j)⟫_ℂ =
      Haar.balanced i.1 i.2 j.1 j.2 (asMatrix b (walk S w)) := coeff _ _ _
  simp only [h,design,Complex.ofReal_inv,Complex.ofReal_natCast]
  apply Fintype.sum_equiv (Fintype.equivFin (Fin n → I)).symm
  intro k
  rfl

end FourierSchur.DesignWalk

end
end

-- Exterior Power Moment Recurrence
section

/-! The shortening recursion is uniform in the group names and the position
indices. Only the two set bits at each occurrence affect the coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
open scoped Classical
variable {V G : Type} [DecidableEq V] [DecidableEq G] {N r : ℕ}

def occ (I : Finset (Fin N)) (x : V → Fin N) : V → Bool := fun i => decide (x i ∈ I)

def coefficient (r : ℕ) (a b : V → Bool) (i j : V) (s : Bool) : ℂ :=
  if j = i then if s ∧ a i ∧ b i then 1 else 0
  else if ¬a i ∧ b i then if s then (r : ℂ)⁻¹ else -(r : ℂ)⁻¹ else 0

variable {A : Type} [Ring A] [Algebra ℂ A] {I : Finset (Fin N)}

def moment (R : Model G A r I) (g : V → G) (x y : V → Fin N) (L : List V) : ℂ :=
  R.ev (word R g x y L)

def step (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i j : V) (L : List V) (s : Bool) : ℂ :=
  if accept g x y i j s then coefficient r (occ I x) (occ I y) i j s *
    moment R g (changeX x i j s) (changeY y i j s) L else 0

theorem step_diagonal (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i : V) (L : List V) :
    (∑ s, step R g x y i i L s) = if x i = y i ∧ y i ∈ I then moment R g x y L else 0 := by
  by_cases h : x i = y i
  · simp [step,accept,coefficient,occ,h,changeX,changeY,Function.update_eq_self]
  · simp [step,accept,h]

theorem step_vanish (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i j : V) (L : List V) (h : y i ∉ I ∨ x i ∈ I) (hne : j ≠ i) :
    (∑ s, step R g x y i j L s) = 0 := by
  rcases h with h|h <;> simp [step,coefficient,hne,occ,h]

theorem step_merge (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i j : V) (L : List V) (hx : x i ∉ I) (hy : y i ∈ I) (hne : j ≠ i) :
    (∑ s, step R g x y i j L s) = R.ev (merge R g x y i j L) := by
  simp only [step,Fintype.sum_bool,coefficient,occ,decide_eq_true_eq,hne,if_false,
    hx,hy,not_false_eq_true,true_and,if_true,Bool.false_eq_true,accept,changeX,changeY,
    moment,merge,map_smul,smul_eq_mul,map_sub]
  split_ifs <;> simp
  ring

theorem recurrence (R : Model G A r I) (g : V → G) (x y : V → Fin N)
    (i : V) {L : List V} (hi : i ∉ L) (hl : L.Nodup) :
    moment R g x y (i::L) =
      ∑ j ∈ (i::L).toFinset, ∑ s, step R g x y i j L s := by
  rw [List.toFinset_cons,sum_insert (by simpa using hi),step_diagonal]
  have hn (j : V) (hj : j ∈ L.toFinset) : j ≠ i :=
    fun e => hi (e ▸ List.mem_toFinset.mp hj)
  by_cases h : y i ∉ I ∨ x i ∈ I
  · rw [sum_eq_zero (fun j hj => step_vanish R g x y i j L h (hn j hj)),add_zero]
    rw [moment,word_cons,R.left _ _ _ h]
    rfl
  · push Not at h
    have hxy : x i ≠ y i := fun e => h.2 (e.symm ▸ h.1)
    rw [if_neg (fun hh => hxy hh.1),zero_add]
    have ht := congrArg R.ev (commute_word R g x y i hl)
    rw [map_sub,R.right _ _ _ h.2,sub_zero,map_sum] at ht
    rw [moment,word_cons,ht]
    exact sum_congr rfl fun j hj => (step_merge R g x y i j L h.2 h.1 (hn j hj)).symm

end FourierSchur.ExteriorPowerMoment

end
end

-- Twist Commute
section

/-! # Lemma F.2. Flatness and the commuting endpoint frames -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistCommute

open Set Filter Topology
open FourierSchur.ConnectionCommute FourierSchur.Connection
open FourierSchur.Transport FourierSchur.TwistData FourierSchur.TwistSignal

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A} {U D : A}

def Balanced (X Y Z : Signal A) : Prop :=
  ∀ x y : ℝ, Commute (X.wave y) (Y.wave (x-y)+Z.wave x)

theorem exchange {P Q R : A} (hp : Commute P (Q+R)) (hr : Commute R (P+Q)) :
    Commute Q (P+R) := by
  have hh : Commute P (P+Q+R) := by rw [add_assoc]; exact (Commute.refl P).add_right hp
  have ht := (((Commute.refl (P+Q+R)).sub_left hh).sub_left
    (hr.add_right (Commute.refl R)))
  rw [show P+Q+R-P-R = Q by abel] at ht
  have hf := ht.sub_right (Commute.refl Q)
  rwa [show P+Q+R-Q = P+R by abel] at hf

theorem balanced_left (hr : Relations X Y Z) : Balanced X Y Z := hr.ab

theorem balanced_right (hr : Relations X Y Z) : Balanced Y X Z := by
  intro x y
  have h := exchange (hr.ab x (x-y)) (hr.ac x (x-y))
  rwa [sub_sub_cancel] at h

theorem flat (hr : Relations X Y Z) {x y : ℝ} (hy : 0 < y) (hx : y < x) :
    Commute (X.coeff y - Y.coeff (x-y)) (Z.coeff x + Y.coeff (x-y)) := by
  have h₁ := hr.ab x y
  rw [add_comm] at h₁
  have h₂ := hr.ac x y
  have hb := binary_twist_flatness 0 0 (X.wave y) (Z.wave x) (Y.wave (x-y))
    (by simp [bracket]) (by simp [bracket]) (by simp [bracket]) (by simp [bracket])
    (sub_eq_zero.mpr h₁.eq) (sub_eq_zero.mpr h₂.eq) hy hx
  rw [zero_add,zero_add,neg_smul,← sub_eq_add_neg,bracket] at hb
  exact sub_eq_zero.mp hb

theorem average (X : Signal A) (t : ℝ) : X.wave t + X.wave (t+Real.pi) = (2:ℝ) • X.b := by
  have hp : cis Real.pi = -1 := Complex.exp_pi_mul_I
  have hn : cis (-Real.pi) = -1 := by rw [← cis_star,hp,star_neg,star_one]
  simp only [Signal.wave,Infinity.field,neg_add,cis_add,hp,hn,mul_neg,mul_one,neg_smul,two_smul]
  abel

theorem halve {P Q R : A} (hp : Commute P D) (hq : Commute Q D)
    (he : P+Q = (2:ℝ) • R) : Commute R D := by
  have hh := (hp.add_left hq).smul_left (1/2:ℝ)
  rwa [he,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at hh

theorem Balanced.value (hr : Balanced X Y Z) (x : ℝ) :
    Commute X.value ((combine Y Z).wave x) := by
  have h := hr x 0
  rwa [sub_zero,wave_zero,← wave_add] at h

theorem Balanced.sum (hr : Balanced X Y Z) : Commute X.value (Y.value+Z.value) := by
  simpa only [wave_zero,value_add] using hr.value 0

theorem Balanced.coeff (hr : Balanced X Y Z) (x : ℝ) :
    Commute ((combine Y Z).coeff x) X.value :=
  (hr.value x).symm.smul_left _

theorem Balanced.constant (hr : Balanced X Y Z) (y : ℝ) :
    Commute (X.wave y) (Y.b+Z.b) := by
  apply Commute.symm
  apply halve (hr 0 y).symm (hr (0+Real.pi) y).symm
  rw [show (0:ℝ)+Real.pi-y = 0-y+Real.pi by ring,
    add_add_add_comm,average,average,smul_add]

theorem Balanced.zero (hr : Balanced X Y Z) : Commute X.b (Y.b+Z.b) :=
  halve (hr.constant 0) (hr.constant (0+Real.pi)) (average X 0)

theorem Balanced.invariant (hr : Balanced X Y Z) (hx : X.limit U) : Commute U (Y.b+Z.b) := by
  obtain ⟨hb,hp,_,V,h0,hd,ht⟩ := hx
  have hs (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) := twist_skew X.b X.p X.q hb hp t
  have hc (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) : Commute (X.coeff t) (Y.b+Z.b) :=
    (hr.constant t).smul_left _
  have hi : (1:ℝ) ∈ Ioi 0 := by norm_num
  have hV := ConnectionCommute.flow isOpen_Ioi isPreconnected_Ioi hs hd hi h0 hc
  apply limit_closed ht
  filter_upwards [self_mem_nhdsWithin] with t hmem
  have hu := propagator_unitary isOpen_Ioi isPreconnected_Ioi hs hd hi h0 t hmem
  have hx' := hr.constant 0
  rw [wave_zero] at hx'
  exact ((hr.zero.smul_left (Real.log t)).exp_left.mul_left (hV _ (inv_pos.mpr (show 0 < t from hmem)))).mul_left
    (commute_inverse ((hx'.smul_left (-Real.log t)).exp_left.mul_left (hV t hmem))
      (stripped_unitary _ _ (value_skew X) hu))

theorem total {P Q R : A} (hp : Commute P (Q+R)) (hq : Commute Q (P+R))
    (hf : Phi P Q U) : Commute U (P+Q+R) := by
  apply hf.invariant
  · rw [add_assoc]
    exact (Commute.refl _).add_right hp
  · rw [add_comm P Q,add_assoc]
    exact (Commute.refl _).add_right hq

end FourierSchur.TwistCommute

end
end

-- Twist Middle Bounds
section

/-! # F.2. Oscillatory correction on the large transverse segment -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistMiddle
open Set TwistFlow TwistData TwistSignal

variable {A : Type*} [CStarAlgebra A]
variable {S : Set ℝ} {F G U V P D : ℝ → A} {R T x : ℝ}

def modified (P U V : ℝ → A) (x : ℝ) :=
  star (V x) * U x - star (V x) * P x * U x

theorem derivative (hu : Flow S F U) (hv : Flow S G V) (hx : x ∈ S)
    (hp : HasDerivAt P (F x - G x - D x) x) :
    HasDerivAt (modified P U V)
      (star (V x) * (D x + G x * P x - P x * F x) * U x) x := by
  refine ((hu.gram hv x hx).sub (((hv.ode x hx).star.fun_mul hp).fun_mul
    (hu.ode x hx))).congr_deriv ?_
  simp only [star_mul,hv.skew x hx,mul_neg,neg_mul,mul_sub,sub_mul,mul_add,add_mul,mul_assoc]
  abel

theorem correction (hu : Flow S F U) (hv : Flow S G V) (hx : x ∈ S) :
    ‖star (V x) * U x - modified P U V x‖ = ‖P x‖ := by
  rw [modified,sub_sub_cancel]
  exact Infinity.sandwich_norm (Unitary.star_mem (hv.unit x hx)) (hu.unit x hx) _

def fixed (X : Signal A) (t : ℝ) := t⁻¹ • X.b

def anti (X : Signal A) (t : ℝ) := t⁻¹ • Infinity.primitive X.p X.q t

def tail (X : Signal A) (t : ℝ) := (t^2)⁻¹ • Infinity.primitive X.p X.q t

theorem anti_deriv (X : Signal A) (hx : 0 < x) :
    HasDerivAt (anti X) (X.coeff x - fixed X x - tail X x) x := by
  refine ((hasDerivAt_inv hx.ne').fun_smul (Infinity.primitive_deriv X.b X.p X.q x)).congr_deriv ?_
  rw [neg_smul,smul_sub,← sub_eq_add_neg]
  rfl

theorem primitive_le (X : Signal A) (x : ℝ) :
    ‖Infinity.primitive X.p X.q x‖ ≤ cost X := by
  refine (Infinity.primitive_bound _ _ _).trans ?_
  unfold cost
  linarith [norm_nonneg X.b]

theorem fixed_le (X : Signal A) (hx : 0 < x) : ‖fixed X x‖ ≤ x⁻¹ * cost X := by
  rw [fixed,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left (zerobound X) (by positivity)

theorem anti_le (X : Signal A) (hx : 0 < x) : ‖anti X x‖ ≤ x⁻¹ * cost X := by
  rw [anti,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left (primitive_le X x) (by positivity)

theorem tail_le (X : Signal A) (x : ℝ) : ‖tail X x‖ ≤ (x^2)⁻¹ * cost X := by
  rw [tail,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (primitive_le X x) (by positivity)

def full (X Y : Signal A) (R x : ℝ) := X.coeff x - Y.coeff (R-x)
def base (X Y : Signal A) (R x : ℝ) := fixed X x - fixed Y (R-x)
def shift (X Y : Signal A) (R x : ℝ) := anti X x + anti Y (R-x)
def rem (X Y : Signal A) (R x : ℝ) := tail X x - tail Y (R-x)

theorem shift_deriv (X Y : Signal A) (hx : 0 < x) (hr : 0 < R-x) :
    HasDerivAt (shift X Y R) (full X Y R x - base X Y R x - rem X Y R x) x := by
  have hy := (anti_deriv Y hr).scomp (h := fun t => R-t) x ((hasDerivAt_id' x).const_sub R)
  refine ((anti_deriv X hx).fun_add hy).congr_deriv ?_
  rw [neg_one_smul,full,base,rem]
  abel

def scale (R x : ℝ) := x⁻¹ + (R-x)⁻¹
def weight (R x : ℝ) := (x^2)⁻¹ + ((R-x)^2)⁻¹

theorem product_bound {a b m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    a*m + b*n ≤ (a+b)*(m+n) := by
  nlinarith only [mul_nonneg ha hn,mul_nonneg hb hm]

theorem bounds (X Y : Signal A) (hx : 0 < x) (hr : 0 < R-x) :
    ‖full X Y R x‖ ≤ scale R x * (cost X+cost Y) ∧
    ‖base X Y R x‖ ≤ scale R x * (cost X+cost Y) ∧
    ‖shift X Y R x‖ ≤ scale R x * (cost X+cost Y) ∧
    ‖rem X Y R x‖ ≤ weight R x * (cost X+cost Y) := by
  have h := product_bound (inv_pos.mpr hx).le (inv_pos.mpr hr).le (nonneg X) (nonneg Y)
  have h' := product_bound (inv_nonneg.mpr (sq_nonneg x)) (inv_nonneg.mpr (sq_nonneg (R-x)))
    (nonneg X) (nonneg Y)
  exact ⟨(norm_sub_le _ _).trans ((add_le_add (coeff_bound X hx) (coeff_bound Y hr)).trans h),
    (norm_sub_le _ _).trans ((add_le_add (fixed_le X hx) (fixed_le Y hr)).trans h),
    (norm_add_le _ _).trans ((add_le_add (anti_le X hx) (anti_le Y hr)).trans h),
    (norm_sub_le _ _).trans ((add_le_add (tail_le X x) (tail_le Y (R-x))).trans h')⟩

def rate (L : ℝ) := L + 4*L^2

theorem derivative_bound (X Y : Signal A) (hx : 0 < x) (hr : 0 < R-x) :
    ‖rem X Y R x + base X Y R x * shift X Y R x - shift X Y R x * full X Y R x‖ ≤
      rate (cost X+cost Y) * weight R x := by
  obtain ⟨hF,hG,hP,hD⟩ := bounds X Y hx hr
  have hp := (norm_nonneg _).trans hP
  have h1 := (norm_mul_le _ _).trans (mul_le_mul hG hP (norm_nonneg _) hp)
  have h2 := (norm_mul_le _ _).trans (mul_le_mul hP hF (norm_nonneg _) hp)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hD h1)) h2).trans ?_)
  have h3 : (scale R x)^2 ≤ 2*weight R x := by
    unfold scale weight
    rw [← inv_pow,← inv_pow]
    nlinarith only [sq_nonneg (x⁻¹ - (R-x)⁻¹)]
  unfold rate
  nlinarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (cost X+cost Y))]

end FourierSchur.TwistMiddle

end
end

-- Twist Scale
section

/-! # F.2. A single cofinal family of four cutoff scales -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistScale
open Set Filter Topology TwistSignal TwistData

def a (t : ℝ) := t⁻¹
def r (t : ℝ) := t^2
def b (t : ℝ) := (t^5)⁻¹

theorem bounds {t : ℝ} (ht : 4 ≤ t) :
    0 < b t ∧ 2*b t < a t ∧ a t ≤ r t ∧ b t ≤ t ∧ 2*t < r t := by
  have hp : 0 < t := by linarith
  have h4 : 2 < t^4 := lt_of_lt_of_le (by norm_num : (2:ℝ) < 4^4)
    (pow_le_pow_left₀ (by norm_num) ht 4)
  have h1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h5 : (t^5)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  unfold a r b
  refine ⟨by positivity,?_,by nlinarith,by linarith,by nlinarith⟩
  field_simp
  exact h4

theorem a_small : Tendsto a atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero

theorem r_large : Tendsto r atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)

theorem b_small : Tendsto b atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by decide : 5 ≠ 0))

theorem ba_small : Tendsto (fun t => b t / a t) atTop (𝓝[>] 0) := by
  have h : Tendsto (fun t : ℝ => (t^4)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by decide : 4 ≠ 0))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold a b
  field_simp

theorem tr_small : Tendsto (fun t => t / r t) atTop (𝓝[>] 0) := by
  refine a_small.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold a r
  field_simp

variable {A : Type*} [CStarAlgebra A] (X : Signal A)

theorem shift {t x : ℝ} (ht : 4 ≤ t) (hx : x ∈ Icc (a t) (r t)) :
    ‖X.coeff (x-b t)-X.coeff x‖ ≤ 4*cost X*(t^3)⁻¹ := by
  obtain ⟨hb,ha,_⟩ := bounds ht
  have hp : 0 < t := by linarith
  have hxa : t⁻¹ ≤ x := hx.1
  have hxb : (2*t)⁻¹ ≤ x-b t := by
    rw [show (2*t)⁻¹ = t⁻¹/2 by field_simp]
    unfold a at ha
    linarith
  have h1 := inv_anti₀ (by positivity) hxa
  have h2 := inv_anti₀ (by positivity) hxb
  rw [inv_inv] at h1 h2
  have h0 : 0 < x := lt_of_lt_of_le (by positivity) hxa
  have h3 : b t < x := by linarith [hx.1]
  refine (shift_bound X hb h3).trans ?_
  have hm := mul_le_mul h2 h1 (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right h2 hb.le) (mul_le_mul_of_nonneg_right hm hb.le))
    (nonneg X)).trans ?_
  calc
    _ ≤ (4*(t^3)⁻¹) * cost X := by
      apply mul_le_mul_of_nonneg_right _ (nonneg X)
      unfold b
      field_simp
      nlinarith
    _ = _ := by ring

theorem long {t : ℝ} (ht : 4 ≤ t) : 4*cost X*(t^3)⁻¹*(r t-a t) ≤ (4*cost X)*t⁻¹ := by
  have hp : 0 < t := by linarith
  have h := nonneg X
  unfold r a
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_pos.mpr hp).le)
    (by positivity : 0 ≤ 4*cost X*(t^3)⁻¹)).trans_eq ?_
  field_simp

theorem short {t : ℝ} (ht : 4 ≤ t) : (r t-t)⁻¹*cost X*(t-b t) ≤ (2*cost X)*t⁻¹ := by
  have hp : 0 < t := by linarith
  have h := nonneg X
  have hrt : 0 < r t-t := by unfold r; nlinarith
  have hb := (bounds ht).1
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ hb.le)
    (by positivity : 0 ≤ (r t-t)⁻¹*cost X)).trans ?_
  rw [mul_right_comm,mul_comm 2,mul_assoc (cost X),mul_comm _ (cost X)]
  apply mul_le_mul_of_nonneg_left _ h
  have hs : t^2 ≤ 2*(r t-t) := by unfold r; nlinarith
  field_simp
  nlinarith

end FourierSchur.TwistScale

end
end

-- Query Segments Signal
section

/-! # Scaling every piece to the hypotheses on the symbol in Theorem G.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set Transport QueryCoefficients

variable {R : Type*} [CStarAlgebra R] {H : ℝ → R} {X Y B P Q : R}
  {r : ℕ} {T b ε δ : ℝ}

theorem scale_bound {a : ℝ} (ha : |a| ≤ δ) (hδ : δ*|b| ≤ ε) : |a*b| ≤ ε := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans hδ

theorem FiniteOK.signal {Z : Fin (r+1) → R}
    (hX : X = b • ∑ i : Fin r, Z i.succ) (hY : Y = b • Z 0)
    (hs : δ ≤ 1/2) (hδ : δ*|b| ≤ ε) (h : FiniteOK X Y T δ H) : Signal Z ε H := by
  cases h with
  | @first a ha =>
    have hh := constant_signal (Z := Z) (fun i => if i=0 then 0 else 1)
      (fun i => by split <;> norm_num) (scale_bound ha hδ)
    simpa only [hX,Fin.sum_univ_succ,ite_true,Fin.succ_ne_zero,ite_false,zero_smul,
      zero_add,one_smul,smul_smul] using hh
  | @last a ha =>
    have hh := constant_signal (Z := Z) (fun i => if i=0 then 1 else 0)
      (fun i => by split <;> norm_num) (scale_bound ha hδ)
    simpa [hY,Fin.sum_univ_succ,smul_smul] using hh
  | @interior u d _ hd =>
    refine ⟨fun i => .finite (decide (i ≠ 0)) u d, fun _ => 1, 0, d*b, fun _ => hd.trans hs,
      fun _ => by norm_num,le_rfl,scale_bound hd hδ,fun t => ?_⟩
    simp only [logisticField,hX,hY,Fin.sum_univ_succ,value,ne_eq,not_true_eq_false,
      decide_false,Fin.succ_ne_zero,not_false_eq_true,decide_true,Bool.false_eq_true,
      ite_false,ite_true,one_mul,← Finset.smul_sum]
    rw [add_comm,smul_add,smul_add,smul_comm _ b,smul_comm (1-_) b,← smul_smul d b,← smul_smul d b]

theorem SplitOK.signal {Z : Fin 3 → R}
    (hZ : ∀ i, Infinity.field B P Q (sample i) = b • Z i)
    (hs : δ ≤ 1/2) (hδ : δ*|b| ≤ ε) (h : SplitOK B P Q T δ H) : Signal Z ε H := by
  cases h with
  | @first a ha =>
    have hh := constant_signal (Z := Z) (fun i => if i=0 then 1 else 0)
      (fun i => by split <;> norm_num) (scale_bound ha hδ)
    have he : B+P+Q = b • Z 0 := by simpa [sample,Infinity.field,cis] using hZ 0
    simpa [he,Fin.sum_univ_succ,smul_smul] using hh
  | @last a ha =>
    have hh := constant_signal (Z := Z) (fun _ => 1/3)
      (fun _ => by norm_num) (scale_bound ha hδ)
    have he : B = b • ∑ i, (1/3:ℝ) • Z i := by
      rw [average B P Q,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hZ,smul_comm]
    simpa only [he,smul_smul] using hh
  | @interior x d hx hd =>
    have hp : |d| ≤ δ := by rw [abs_of_nonneg hd.1]; exact hd.2
    refine ⟨fun i => .infinite x (sample i) d, fun _ => 1, x*d,d*b,
      fun _ => hp.trans hs,fun _ => by norm_num,mul_nonneg hx.1.le hd.1,
      scale_bound hp hδ, fun t => ?_⟩
    rw [oscillatory,interpolate,Finset.smul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hZ,infinite_value,one_mul,smul_smul]
    congr 1
    ring

end FourierSchur.QuerySegments

end
end

-- Holomorphic Modes
section

/-!
# Lemma F.4. Solving the off-diagonal commutator equation

The projection P keeps equal-charge blocks.  The multiplier J divides each
off-diagonal block by its nonzero integer gap times i.  Both are bounded
by the square of the number of projections, which suffices because the
logarithmic dimension is bounded.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicModes

open FourierSchur.ModeDecomposition FourierSchur.SiteConnection
open FourierSchur.HolomorphicResolvent

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι]

def multiplier (E : ι → A) (a : ι → ι → ℂ) : A →L[ℂ] A :=
  ∑ i, ∑ j, a i j • ((ContinuousLinearMap.mul ℂ A).flip (E j)).comp
    (ContinuousLinearMap.mul ℂ A (E i))

def P (E : ι → A) (n : ι → ℤ) : A →L[ℂ] A :=
  multiplier E (fun i j => if n i = n j then 1 else 0)

def J (E : ι → A) (n : ι → ℤ) : A →L[ℂ] A :=
  multiplier E (fun i j => (Complex.I * ((n i : ℂ) - n j))⁻¹)

theorem eval (E : ι → A) (a : ι → ι → ℂ) (X : A) :
    multiplier E a X = ∑ i, ∑ j, a i j • (E i * X * E j) := by
  simp only [multiplier,sum_apply,smul_apply]
  rfl

theorem P_mode (E : ι → A) (n : ι → ℤ) (X : A) : P E n X = mode E n X 0 := by
  simp only [P,eval,mode,sub_eq_zero,ite_smul,one_smul,zero_smul]

variable {E : ι → A} {n : ι → ℤ} {K : ℝ}

theorem proj_norm (hE : Resolution E) (i : ι) : ‖E i‖ ≤ 1 := by
  have h := CStarRing.norm_mul_self_le (E i)
  rw [hE.self,hE.idem] at h
  nlinarith [sq_nonneg (‖E i‖-1)]

theorem block_norm (hE : Resolution E) (X : A) (i j : ι) : ‖E i * X * E j‖ ≤ ‖X‖ := by
  calc
    _ ≤ ‖E i * X‖ * ‖E j‖ := norm_mul_le _ _
    _ ≤ (1 * ‖X‖) * 1 := mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (proj_norm hE i) (norm_nonneg _)))
      (proj_norm hE j) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem multiplier_norm (hE : Resolution E) (hc : (Fintype.card ι : ℝ) ≤ Real.exp K)
    (a : ι → ι → ℂ) (ha : ∀ i j, ‖a i j‖ ≤ 1) (X : A) :
    ‖multiplier E a X‖ ≤ Real.exp (2*K)*‖X‖ := by
  rw [eval]
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, ‖X‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact (mul_le_mul (ha i j) (block_norm hE X i j) (norm_nonneg _) one_pos.le).trans_eq
        (one_mul _)
    _ = ((Fintype.card ι:ℝ)*(Fintype.card ι:ℝ))*‖X‖ := by
      simp [mul_assoc]
    _ ≤ _ := by
      rw [two_mul,Real.exp_add]
      gcongr

theorem P_norm (hE : Resolution E) (hc : (Fintype.card ι : ℝ) ≤ Real.exp K)
    (n : ι → ℤ) (X : A) : ‖P E n X‖ ≤ Real.exp (2*K)*‖X‖ := by
  apply multiplier_norm hE hc
  intro i j
  split <;> simp

theorem J_norm (hE : Resolution E) (hc : (Fintype.card ι : ℝ) ≤ Real.exp K)
    (n : ι → ℤ) (X : A) : ‖J E n X‖ ≤ Real.exp (2*K)*‖X‖ := by
  apply multiplier_norm hE hc
  intro i j
  by_cases h : n i = n j
  · simp [h]
  have ha : (1:ℤ) ≤ |n i - n j| := by
    have := abs_pos.mpr (sub_ne_zero.mpr h)
    omega
  rw [norm_inv,norm_mul,Complex.norm_I,one_mul,← Int.cast_sub,Complex.norm_intCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast ha)

theorem ad_block (hE : Resolution E) (n : ι → ℤ) (X : A) (i j : ι) :
    ad (number E n) (E i * X * E j) = ((n i : ℂ) - n j) • (E i*X*E j) := by
  rw [ad_apply,← mul_assoc,← mul_assoc,number_mul hE,mul_assoc (E i*X),mul_number hE,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,sub_smul]

theorem block_ad (hE : Resolution E) (n : ι → ℤ) (X : A) (i j : ι) :
    E i * ad (number E n) X * E j = ((n i : ℂ) - n j) • (E i*X*E j) := by
  rw [ad_apply,mul_sub,sub_mul,← mul_assoc,mul_number hE,smul_mul_assoc,smul_mul_assoc,
    ← mul_assoc (E i) X,mul_assoc (E i*X),number_mul hE,mul_smul_comm,sub_smul]

theorem P_comm (hE : Resolution E) (n : ι → ℤ) (X : A) :
    number E n * P E n X = P E n X * number E n := by
  apply sub_eq_zero.mp
  change ad (number E n) (P E n X) = 0
  simp only [P,eval,map_sum,map_smul,ad_block hE]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    by_cases h : n i = n j <;> simp [h]

theorem P_ad (hE : Resolution E) (n : ι → ℤ) (X : A) :
    P E n (ad (number E n) X) = 0 := by
  simp only [P,eval,block_ad hE]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    by_cases h : n i = n j <;> simp [h]

theorem ad_J (hE : Resolution E) (n : ι → ℤ) (X : A) :
    Complex.I • ad (number E n) (J E n X) = X - P E n X := by
  have hh : ∑ i, ∑ j, E i * X * E j = X := by
    simp only [← Finset.mul_sum,hE.total,mul_one,← Finset.sum_mul,one_mul]
  simp only [P,J,eval,map_sum,map_smul,ad_block hE,Finset.smul_sum]
  conv_rhs => lhs; rw [← hh]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : n i = n j
  · simp [h]
  rw [if_neg h,zero_smul,sub_zero,smul_smul,smul_smul,
    show Complex.I * (Complex.I * ((n i : ℂ) - n j))⁻¹ * ((n i:ℂ)-n j) = 1 by
      have he : (n i : ℂ) - n j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      field_simp,one_smul]

theorem P_fixed (hE : Resolution E) {X : A} (hX : number E n * X = X * number E n) :
    P E n X = X := by
  have ha : FourierSchur.Collective.bracket (number E n) X = ((0:ℤ):ℂ) • X := by
    simp [FourierSchur.Collective.bracket,hX]
  rw [P_mode,mode_project hE n ha,if_pos rfl]

theorem P_mul_left (hE : Resolution E) {X : A} (hX : number E n * X = X * number E n)
    (Y : A) : P E n (X*Y) = X * P E n Y := by
  have hh : number E n * (X*P E n Y) = X*P E n Y * number E n := by
    rw [← mul_assoc,hX,mul_assoc,P_comm hE,mul_assoc]
  have he : X * (Y-P E n Y) = Complex.I • ad (number E n) (X * J E n Y) := by
    rw [← ad_J hE,mul_smul_comm,ad_apply,ad_apply,mul_sub,← mul_assoc (number E n),hX,
      mul_assoc,mul_assoc]
  rw [← sub_add_cancel Y (P E n Y),mul_add,he,map_add,map_smul,P_ad hE,smul_zero,zero_add,
    P_fixed hE hh,sub_add_cancel]

theorem P_mul_right (hE : Resolution E) {Y : A} (hY : number E n * Y = Y * number E n)
    (X : A) : P E n (X*Y) = P E n X * Y := by
  have hh : number E n * (P E n X*Y) = P E n X*Y * number E n := by
    rw [← mul_assoc,P_comm hE,mul_assoc,hY,mul_assoc]
  have he : (X-P E n X)*Y = Complex.I • ad (number E n) (J E n X * Y) := by
    rw [← ad_J hE,smul_mul_assoc,ad_apply,ad_apply,sub_mul,mul_assoc,mul_assoc,hY,mul_assoc]
  rw [← sub_add_cancel X (P E n X),add_mul,he,map_add,map_smul,P_ad hE,smul_zero,zero_add,
    P_fixed hE hh,sub_add_cancel]

theorem P_star (hE : Resolution E) (n : ι → ℤ) (X : A) :
    star (P E n X) = P E n (star X) := by
  rw [P_mode,P_mode,mode,mode,star_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : n i = n j
  · simp [h,star_mul,hE.self,mul_assoc]
  · simp [sub_eq_zero,h,Ne.symm h]

end FourierSchur.HolomorphicModes

end
end

-- Exterior Power Moment Pulse
section

/-! I.1 propagator on actual mixed word registers. Each exterior copy
occupies r physical sites and each group uses r copies. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Flow
open MixedConnection HilbertConnection Finset
open scoped Matrix.Norms.Operator Classical
variable {S I G W : Type} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]

def units (I : Type) [Fintype I] [DecidableEq I] (d : S → Bool) (A : Finset S) :
    Matrix I I (Op (Space S I)) := Matrix.of fun i j => block d A j i

theorem units_law (d : S → Bool) (A : Finset S) : Law (units I d A) :=
  fun i j a b => block_law d A j i b a

theorem units_separate (d : S → Bool) {A B : Finset S} (h : Disjoint A B) :
    Separate (units I d A) (units I d B) :=
  fun i j a b => block_commute d h j i b a

abbrev Addresses (W G : Type) (r : ℕ) := W ⊕ (G × Fin (r*r))
abbrev Letters (G : Type) (r : ℕ) := G × Fin (r+r)

def polarity (G : Type) (r : ℕ) (d : W → Bool) : Addresses W G r → Bool :=
  Sum.elim d (fun _ => false)

def data (G : Type) [DecidableEq G] (r : ℕ) (A : Finset W) : Finset (Addresses W G r) := A.image Sum.inl

def group (W : Type) [DecidableEq W] (r : ℕ) (g : G) : Finset (Addresses W G r) :=
  univ.image fun p => Sum.inr (g,p)

omit [Fintype G] [Fintype W] in
theorem group_disjoint (r : ℕ) (g h : G) (he : g ≠ h) :
    Disjoint (group W r g) (group W r h) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  obtain ⟨q,_,hq⟩ := mem_image.mp hy
  exact he (congrArg Prod.fst (Sum.inr.inj hq.symm))

omit [Fintype G] [Fintype W] in
theorem data_disjoint (r : ℕ) (g : G) (A : Finset W) :
    Disjoint (data G r A) (group W r g) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  obtain ⟨q,_,hq⟩ := mem_image.mp hy
  cases hq

/-- Exact conservation and both propagated observables, for every pulse
time and every unitary mixing M, including the four set phases. -/
theorem physical_propagation (r : ℕ) (d : W → Bool) (A : Finset W)
    (M : unitary (Matrix (Letters G r) (Letters G r) ℂ)) (t : ℝ)
    (i j : Letters G r) :
    let f : Letters G r → G := Prod.fst
    let U := units (Letters G r) (polarity G r d)
    let D := rotate M.val (U (data G r A))
    let E := blocks f (fun g => U (group W r g))
    let X := (r : ℂ)⁻¹ • coupling D E
    let T := (r : ℂ)⁻¹ • D
    let C := (r : ℂ)⁻¹ • E
    let P := pinch f T
    let K := P + C
    let z := Complex.I * t
    turn z X (K i j) = K i j ∧ turn z X (C i j) = turn (-z) K C i j ∧
    turn z X (T i j) = turn (-z) K (turn z P T) i j := by
  exact rotated_propagation (r : ℂ)⁻¹ (Complex.I * t) Prod.fst
    (units_law (polarity G r d) (data G r A))
    (fun g => units_law (polarity G r d) (group W r g))
    (fun g h e => units_separate _ (group_disjoint _ g h e))
    (fun g => units_separate _ (data_disjoint _ g A)) M.val M.property.2 i j

/-- The actual pulse is the coefficientwise controlled limit. Each
finite order has no open data entry for C, one for T, and growth
at most exp(6 ‖i t‖ v) even before degree truncation. -/
theorem physical_expansion (r : ℕ) (d : W → Bool) (A : Finset W)
    (M : unitary (Matrix (Letters G r) (Letters G r) ℂ)) (t : ℝ)
    (i j : Letters G r) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    let f : Letters G r → G := Prod.fst
    let U := units (Letters G r) (polarity G r d)
    let D := rotate M.val (U (data G r A))
    let E := blocks f (fun g => U (group W r g))
    let X := (r : ℂ)⁻¹ • coupling D E
    let T := (r : ℂ)⁻¹ • D
    let C := (r : ℂ)⁻¹ • E
    let P := pinch f T
    let K := P + C
    let z := Complex.I * t
    turn z X (K i j) = K i j ∧
    Packet.controlled v w z P C T ∧
    Packet.realizes z P C T i j (turn z X (C i j)) (turn z X (T i j)) := by
  have h := physical_propagation r d A M t i j
  exact ⟨h.1, Packet.control _ _ _ _ hv hw, by
    rw [h.2.1,h.2.2]
    exact Packet.limit _ _ _ _ _ _⟩

end FourierSchur.ExteriorPowerMoment.Flow

end
end

-- Twist Split
section

/-! # Independent endpoint cutoffs for the three-frequency equation -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistSplit

open Set Filter Topology
open FourierSchur.Connection FourierSchur.ConnectionCommute FourierSchur.Infinity
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear
open FourierSchur.TwistData FourierSchur.TwistSignal

variable {A : Type*} [CStarAlgebra A] {X : Signal A} {U : ℝ → A} {F : A}
  {s r : ℝ → ℝ}

theorem long_limit (h : Flow (Ioi 0) X.coeff U)
    (hl : Tendsto (transport (stripped X.value U) (framed X.b U)) (𝓝[>] 0) (𝓝 F))
    (hs : Tendsto s atTop (𝓝[>] 0)) (hr : Tendsto r atTop atTop) :
    Tendsto (fun t => star (frame X.b (r t)) * seg U (s t) (r t) * frame X.value (s t))
      atTop (𝓝 F) := by
  have hx := value_skew X
  have hc (t : ℝ) (ht : 0 < t) : HasDerivAt U
      (t⁻¹ • (field X.b X.p X.q t * U t)) t := by
    simpa only [Signal.coeff,twist,smul_mul_assoc] using h.ode t ht
  obtain ⟨v,_,hV,_⟩ := infinite_endpoint X.b X.p X.q U X.hb (fun t ht => h.unit t ht) hc
  have ha (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : ∃ D : A, ‖D‖ ≤ cost X ∧
      HasDerivAt U ((t⁻¹ • X.value + D) * U t) t := by
    refine ⟨_,TwistSignal.remainder_bound X ht.1,?_⟩
    rw [show t⁻¹ • X.value + (X.coeff t - t⁻¹ • X.value) = X.coeff t by abel]
    exact h.ode _ ht.1
  obtain ⟨w,_,hW,_⟩ := stripped_limit X.value U hx one_pos (nonneg X)
    (fun t ht => h.unit t ht.1) ha
  have he : v * star w = F := tendsto_nhds_unique (hV.mul hW.star) hl
  have hi : Tendsto (fun t => (r t)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hr
  rw [← he]
  refine ((hV.comp hi).mul (hW.comp hs).star).congr ?_
  intro t
  simp only [Function.comp_apply,framed,frame_inv X.hb,inv_inv,stripped,← frame_star hx,
    star_mul,star_star,seg,mul_assoc]

theorem split (hf : X.limit F) (hs : Tendsto s atTop (𝓝[>] 0))
    (hr : Tendsto r atTop atTop) :
    ∃ U, Flow (Ioi 0) X.coeff U ∧
      Near (fun t => seg U (s t) (r t))
        (fun t => frame X.b (r t) * F * star (frame X.value (s t))) := by
  obtain ⟨hb,hp,hf,U,hc,hd,hl⟩ := hf
  have hu : Flow (Ioi 0) X.coeff U :=
    ⟨propagator_unitary isOpen_Ioi isPreconnected_Ioi (fun t _ => coeff_skew X t) hd
      (by norm_num : (1:ℝ) ∈ Ioi 0) hc,hd,fun t _ => coeff_skew X t⟩
  have ht : UnitPath (fun t => seg U (s t) (r t)) := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp hs).2,hr.eventually (eventually_gt_atTop 0)]
      with t h₁ h₂
    exact hu.seg h₁ h₂
  have hrs := frame_units X.hb r
  have hss := frame_units (value_skew X) s
  have hv := Near.limit ((hrs.star.mul ht).mul hss) hf (long_limit hu hl hs hr)
  refine ⟨U,hu,(((Near.refl hrs).mul hv).mul (Near.refl hss.star)).congr ?_ .rfl⟩
  filter_upwards [hrs,hss] with t ha hb
  simp only [mul_assoc,← mul_assoc (frame X.b _) (star (frame X.b _)),
    (Unitary.mem_iff.mp ha).2,(Unitary.mem_iff.mp hb).2,one_mul,mul_one]

end FourierSchur.TwistSplit

end
end

-- Twist Transverse
section

/-! # Scaling the two-pole model in Lemma F.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTransverse

open Set Filter Topology
open FourierSchur.Connection FourierSchur.ConnectionCommute FourierSchur.Infinity
open FourierSchur.TwistFrame FourierSchur.TwistFlow FourierSchur.TwistNear

variable {A : Type*} [CStarAlgebra A] {X Y F : A} {U : ℝ → A}
  {s r : ℝ → ℝ} {a : ℝ}

def model (X Y : A) (a y : ℝ) : A := y⁻¹ • X - (a-y)⁻¹ • Y

def rescale (U : ℝ → A) (a y : ℝ) : A := U (y/a)

theorem scaled (hu : Flow (Ioo (0:ℝ) 1) (phi X Y) U) (ha : 0 < a) :
    Flow (Ioo 0 a) (model X Y a) (rescale U a) := by
  have hm (y : ℝ) (hy : y ∈ Ioo 0 a) : y/a ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hy.1 ha,(div_lt_one ha).mpr hy.2⟩
  have he (y : ℝ) (hy : y ∈ Ioo 0 a) : (1/a) • phi X Y (y/a) = model X Y a y := by
    have h := sub_pos.mpr hy.2
    rw [phi,smul_add,smul_smul,smul_smul,model,sub_eq_add_neg (y⁻¹ • X),← neg_smul]
    congr 2
    · rw [inv_div]; field_simp
    · rw [div_sub_one ha.ne',inv_div,show y-a = -(a-y) by ring]; field_simp
  refine ⟨fun y hy => hu.unit _ (hm y hy),fun y hy => ?_,fun y hy => ?_⟩
  · refine ((hu.ode _ (hm y hy)).scomp (h:=fun y => y/a) y
      ((hasDerivAt_id' y).div_const a)).congr_deriv ?_
    rw [← smul_mul_assoc,he y hy]
    rfl
  · rw [← he y hy,star_smul,star_trivial,hu.skew _ (hm y hy),smul_neg]

theorem normalize (hx : star X = -X) (hy : star Y = -Y) (U : ℝ → A)
    {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    trim X Y (seg (rescale U a) b (a-b)) b =
      trim X Y (transport (stripped X U) (stripped Y (fun v => U (1-v))) (b/a)) a := by
  rw [trim_coord hx hy _ hb ha]
  congr 1
  rw [trim,seg,transport,stripped,stripped,frame_star hy,← frame_star hx,star_mul,star_star]
  simp only [rescale,sub_div,div_self ha.ne',mul_assoc]

theorem transverse (hf : Phi X Y F)
    (hp : ∀ᶠ t in atTop, 0 < s t ∧ 2*s t < r t)
    (ht : Tendsto (fun t => s t/r t) atTop (𝓝[>] 0)) :
    ∃ V : ℝ → ℝ → A,
      (∀ᶠ t in atTop, Flow (Icc (s t) (r t - s t)) (model X Y (r t)) (V t)) ∧
      Near (fun t => trim X Y (seg (V t) (s t) (r t-s t)) (s t))
        (fun t => trim X Y F (r t)) := by
  obtain ⟨hx,hy,hf,U,hc,hd,hl⟩ := hf
  have hs (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) : star (phi X Y t) = -phi X Y t := by
    simp [phi,star_smul,hx,hy,add_comm]
  have hu : Flow (Ioo (0:ℝ) 1) (phi X Y) U :=
    ⟨propagator_unitary isOpen_Ioo isPreconnected_Ioo hs hd
      (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1) hc,hd,hs⟩
  let V := fun t => rescale U (r t)
  have hv : ∀ᶠ t in atTop, Flow (Icc (s t) (r t - s t)) (model X Y (r t)) (V t) := by
    filter_upwards [hp] with t ht'
    apply (scaled hu (by linarith [ht'.1,ht'.2] : 0 < r t)).restrict
    intro y hm
    exact ⟨by linarith [ht'.1,hm.1],by linarith [ht'.1,hm.2]⟩
  refine ⟨V,hv,⟨?_,Eventually.of_forall (fun t => trim_unit hx hy hf _),?_⟩⟩
  · filter_upwards [hp,hv] with t ht' h
    have hh : s t ≤ r t - s t := by linarith [ht'.2]
    exact trim_unit hx hy (h.seg (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh)) _
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_iff_norm_sub_tendsto_zero.mp (hl.comp ht)).congr' ?_
    filter_upwards [hp] with t h
    simp only [V,normalize hx hy U h.1 (by linarith [h.1,h.2] : 0 < r t),
      trim_dist hx hy,Function.comp_apply]

end FourierSchur.TwistTransverse

end
end

-- C One Tree
section

/-! C.1. Conditional probabilities, prefix masses and branch coefficients. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneTree
open Model NandCompiler Finset

variable {m k : ℕ}

def extend (x : Bits k) : Bits m := fun i => if h : i.val < k then x ⟨i.val,h⟩ else false

def snoc (k : ℕ) : Bits k × Bool ≃ Bits (k+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Bool))

theorem init_snoc (x : Bits k) (b : Bool) : Fin.init (snoc k (x,b)) = x :=
  Fin.init_snoc _ _

theorem last_snoc (x : Bits k) (b : Bool) : snoc k (x,b) (Fin.last k) = b :=
  by simp [snoc]

theorem extend_last (x : Bits k) (hk : k < m) : extend x (⟨k,hk⟩ : Fin m) = false := by
  simp [extend]

theorem extend_full (x : Bits m) : extend x = x := by
  funext i
  simp [extend]

theorem extend_empty (x : Bits 0) : extend x = zeros m := by
  funext i
  simp [extend,zeros]

theorem extend_snoc (x : Bits k) (b : Bool) (hk : k < m) :
    extend (snoc k (x,b)) = Function.update (extend x) (⟨k,hk⟩ : Fin m) b := by
  funext j
  by_cases h : j = ⟨k,hk⟩
  · subst j
    rw [Function.update_self,extend,dif_pos (Nat.lt_succ_self k)]
    exact last_snoc _ _
  rw [Function.update_of_ne h]
  by_cases hl : j.val < k
  · rw [extend,extend,dif_pos hl,dif_pos (Nat.lt_succ_of_lt hl)]
    exact congrFun (init_snoc x b) ⟨j.val,hl⟩
  · have hne : j.val ≠ k := fun e => h (Fin.ext e)
    rw [extend,extend,dif_neg hl,dif_neg (show ¬ j.val < k+1 by omega)]

def branch (f : Bits m → Fin m → Bool → ℂ) : (k : ℕ) → Bits k → ℂ
  | 0, _ => 1
  | k+1, x => if h : k < m then branch f k (Fin.init x) *
      f (extend (Fin.init x)) ⟨k,h⟩ (x (Fin.last k)) else 0

theorem branch_snoc (f : Bits m → Fin m → Bool → ℂ) (x : Bits k) (b : Bool) (hk : k < m) :
    branch f (k+1) (snoc k (x,b)) = branch f k x * f (extend x) ⟨k,hk⟩ b := by
  rw [branch,dif_pos hk,init_snoc,last_snoc]

def mass (q : Bits m → ℝ) (x : Bits k) : ℝ :=
  ∑ y : Bits m with ∀ j : Fin m, j.val < k → y j = extend x j, q y

def chance (q : Bits m → ℝ) (z : Bits m) (i : Fin m) : ℝ :=
  (∑ y : Bits m with (∀ j < i, y j = z j) ∧ y i = false, q y) /
  (∑ y : Bits m with ∀ j < i, y j = z j, q y)

theorem mass_nonneg {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (x : Bits k) :
    0 ≤ mass q x := sum_nonneg fun i _ => hq i

theorem mass_empty {q : Bits m → ℝ} (hq : ∑ y, q y = 1) (x : Bits 0) :
    mass q x = 1 := by simp [mass,hq]

theorem mass_full (q : Bits m → ℝ) (x : Bits m) : mass q x = q x := by
  have h (y : Bits m) : (∀ j : Fin m, j.val < m → y j = extend x j) ↔ y = x :=
    ⟨fun hh => funext fun j => (hh j j.isLt).trans (congrFun (extend_full x) j),
      by rintro rfl j _; rw [extend_full]⟩
  simp only [mass,h,sum_filter,sum_ite_eq',mem_univ,if_true]

theorem mass_snoc (q : Bits m → ℝ) (x : Bits k) (b : Bool) (hk : k < m) :
    mass q (snoc k (x,b)) = ∑ y : Bits m with
      (∀ j : Fin m, j.val < k → y j = extend x j) ∧ y ⟨k,hk⟩ = b, q y := by
  unfold mass
  rw [extend_snoc x b hk]
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    exact ⟨fun j hj => (h j (Nat.lt_succ_of_lt hj)).trans
      (Function.update_of_ne (by intro e; subst j; exact lt_irrefl k hj) _ _),
      (h ⟨k,hk⟩ (Nat.lt_succ_self k)).trans (Function.update_self _ _ _)⟩
  · rintro ⟨h,hb⟩ j hj
    by_cases he : j = ⟨k,hk⟩
    · subst j; rw [Function.update_self,hb]
    · have hne : j.val ≠ k := fun e => he (Fin.ext e)
      rw [Function.update_of_ne he,h _ (by omega)]

theorem mass_split (q : Bits m → ℝ) (x : Bits k) (hk : k < m) :
    mass q (snoc k (x,false)) + mass q (snoc k (x,true)) = mass q x := by
  rw [mass_snoc q x false hk,mass_snoc q x true hk,mass,sum_filter,sum_filter,sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  cases y ⟨k,hk⟩ <;> simp

theorem mass_sum {q : Bits m → ℝ} (hq : ∑ y, q y = 1) (hk : k ≤ m) :
    ∑ x : Bits k, mass q x = 1 := by
  induction k with
  | zero => simp [mass_empty hq]
  | succ k ih =>
    rw [← Equiv.sum_comp (snoc k),Fintype.sum_prod_type]
    refine Eq.trans ?_ (ih (by omega))
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_bool,add_comm,mass_split q x hk]

theorem chance_eq (q : Bits m → ℝ) (x : Bits k) (hk : k < m) :
    chance q (extend x) ⟨k,hk⟩ = mass q (snoc k (x,false)) / mass q x := by
  rw [mass_snoc q x false hk]
  rfl

theorem chance_bounds {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (x : Bits k) (hk : k < m) :
    0 ≤ chance q (extend x) ⟨k,hk⟩ ∧ chance q (extend x) ⟨k,hk⟩ ≤ 1 := by
  rw [chance_eq]
  refine ⟨div_nonneg (mass_nonneg hq _) (mass_nonneg hq _),?_⟩
  apply div_le_one_of_le₀ _ (mass_nonneg hq _)
  rw [← mass_split q x hk]
  exact le_add_of_nonneg_right (mass_nonneg hq _)

theorem mass_child {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (x : Bits k) (hk : k < m) (b : Bool) :
    mass q (snoc k (x,b)) =
      mass q x * (if b then 1-chance q (extend x) ⟨k,hk⟩ else chance q (extend x) ⟨k,hk⟩) := by
  have hs := mass_split q x hk
  have he : mass q x * chance q (extend x) ⟨k,hk⟩ = mass q (snoc k (x,false)) := by
    by_cases h : mass q x = 0
    · rw [h,zero_mul]
      linarith [mass_nonneg hq (snoc k (x,false)),mass_nonneg hq (snoc k (x,true))]
    rw [chance_eq,mul_div_cancel₀ _ h]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith

end FourierSchur.COneTree

end
end

-- C Two Result
section

/-! # C.2. Specification of a sequential conditional-probability algorithm -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open BitCircuit COneFlow Model

def CTwoResult {X I : Type} [Encoding I] {m : ℕ} (input : X → I)
    (cond : X → Bits m → Fin m → ℝ) (L G : ℕ) : Prop :=
  ∃ (B S : Type) (_ : Encoding B) (_ : Encoding S)
    (out : X → Bits m → Fin m → Prob L) (s t : ℕ),
    Nonempty (Plan input out s t B S) ∧ s ≤ (m+1)*G ∧ t ≤ G ∧
      width B ≤ (m+1)*G ∧ width S ≤ G ∧
      ∀ x z i, |val (out x z i) - cond x z i| ≤ ((2:ℝ)^L)⁻¹ ^ 12

end FourierSchur

end
end

-- C Build Cell Level
section

/-! # C.4. Selecting a scale from binary coordinates
Shifts at fixed scales use static bit addresses. Two additional bits in
the comparison registers prevent overflow for every input word.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildCell

open FourierSchur.BitCircuit FourierSchur.Interpolation

abbrev Input (L : ℕ) := BitVec (L+2) × BitVec (L+2)

theorem shift (n k : ℕ) : HasCost (fun x : BitVec n => x >>> k) (n*2) := by
  apply HasCost.ofBits
  intro i
  simp only [BitVec.getLsbD_ushiftRight]
  by_cases h : k+i.val < n
  · exact ((HasCost.id (BitVec n)).bit ⟨_,h⟩).mono (by omega)
  · simp only [BitVec.getLsbD_of_ge _ _ (le_of_not_gt h)]
    exact HasCost.const _ false

def offset (L k c : ℕ) (x : BitVec (L+2)) : BitVec (L+4) :=
  (x >>> k).setWidth (L+4) + BitVec.ofNat (L+4) c

theorem offset_val (L k : ℕ) {c : ℕ} (hc : c ≤ 3) (x : BitVec (L+2)) :
    (offset L k c x).toNat = x.toNat / 2^k + c := by
  have h := (Nat.div_le_self x.toNat (2^k)).trans_lt x.isLt
  have hd : 4 ≤ 2^(L+2) := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (show 2 ≤ L+2 by omega)
  have hn : 0 ≤ x.toNat / 2^k := Nat.zero_le _
  have hm : x.toNat / 2^k + c < 2^(L+4) := by
    rw [show L+4 = L+2+2 by omega,pow_add]
    omega
  rw [offset,BitVec.toNat_add,BitVec.toNat_setWidth_of_le (by omega),
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show c < 2^(L+4) by omega),Nat.mod_eq_of_lt hm]

def offsetCost (L : ℕ) : ℕ :=
  ((L+2)*2+(L+4)*2)+2+8*((L+4)+1)^2

def testCost (L : ℕ) : ℕ :=
  offsetCost L + offsetCost L + (4*(L+4)+5)

theorem addition_cost (n w k : ℕ) (c : BitVec w) :
    HasCost (fun x : BitVec n => (x >>> k).setWidth w + c)
      ((n*2+w*2)+2+8*(w+1)^2) := by
  have h := (ElementaryBits.zero_extend n w).comp (shift n k)
  have hc := HasCost.const (BitVec n) c
  have hs := (BitArithmetic.add w).comp (h.pair hc)
  exact hs

theorem offset_cost (L k c : ℕ) : HasCost (offset L k c) (offsetCost L) :=
  addition_cost (L+2) (L+4) k (BitVec.ofNat (L+4) c)

theorem less {A : Type} [Encoding A] (L k : ℕ) {c d : ℕ} (hc : c ≤ 3) (hd : d ≤ 3)
    {f g : A → BitVec (L+2)} (hf : HasCost f 0) (hg : HasCost g 0) :
    HasCost (fun a => decide ((f a).toNat / 2^k + c < (g a).toNat / 2^k + d)) (testCost L) := by
  have hu : HasCost (fun z : BitVec (L+4) × BitVec (L+4) =>
      decide (z.2.toNat < z.1.toNat)) (4*(L+4)+5) := by
    simpa only [BitVec.ult_eq_decide] using RoutingCircuit.unsigned (L+4)
  have h := hu.comp (((offset_cost L k d).comp hg).pair ((offset_cost L k c).comp hf))
  simpa only [offset_val L k hc,offset_val L k hd,zero_add,testCost] using h

theorem test_cost (L k : ℕ) :
    HasCost (fun p : Input L => decide (eligible p.1.toNat p.2.toNat (k+1))) (testCost L) := by
  have ht := less L (k+1) (by decide : 1 ≤ 3) (by decide : 0 ≤ 3)
    (HasCost.snd (BitVec (L+2)) (BitVec (L+2))) (HasCost.fst _ _)
  have he : (fun p : Input L => decide (eligible p.1.toNat p.2.toNat (k+1))) =
      (fun p : Input L => decide (p.2.toNat / 2^(k+1)+1 < p.1.toNat / 2^(k+1)+0)) := by
    funext p
    congr 1
    exact propext (by unfold eligible; omega)
  rw [he]
  exact ht

/-- A scan over all possible levels, returning the last eligible result.
Only the fixed index k is used by the subcircuits. -/
theorem scan {B : Type} [Encoding B] (L n : ℕ) (f : ℕ → Input L → B)
    {s : ℕ} (hf : ∀ k, HasCost (f k) s) :
    HasCost (fun p : Input L => f (level n p.1.toNat p.2.toNat) p)
      (s + n*(testCost L + s + width B * 3)) := by
  induction n with
  | zero => simpa only [level,Nat.findGreatest_zero,zero_mul,add_zero] using hf 0
  | succ n ih =>
    have h := (RoutingCircuit.select B).comp ((test_cost L n).pair ((hf (n+1)).pair ih))
    have he : (fun p : Input L => f (level (n+1) p.1.toNat p.2.toNat) p) =
        (fun p => if decide (eligible p.1.toNat p.2.toNat (n+1))
          then f (n+1) p else f (level n p.1.toNat p.2.toNat) p) := by
      funext p
      simp only [level,Nat.findGreatest_succ,decide_eq_true_eq]
      split <;> rfl
    rw [he]
    exact h.mono (by rw [Nat.succ_mul]; omega)

end FourierSchur.CBuildCell

end
end

-- C Two Det Core
section

/-! C.2. Division-free simultaneous determinant and adjugate,
with a common positive factorial scaling. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoDet

abbrev Words (ι : Type) (w : ℕ) := ι → ι → BitVec w

def digits (r w : ℕ) := (r+1)*(w+2*r+5)+2

def fee (r w : ℕ) := 100000*(r+1)^8*(digits r w+1)^3

variable {ι : Type} {w : ℕ}

def decode (M : Words ι w) : Matrix ι ι ℤ := Matrix.of (fun i j => (M i j).toInt)

def encode (p : ℕ) (M : Matrix ι ι ℤ) : Words ι p := fun i j => (M i j : BitVec p)

variable [Fintype ι] [DecidableEq ι]

def recur (M : Matrix ι ι ℤ) : ℕ → Matrix ι ι ℤ
  | 0 => 1
  | k+1 =>
    let X := recur M k * M
    X.trace • (1 : Matrix ι ι ℤ) - ((k:ℤ)+1) • X

def numerator (M : Matrix ι ι ℤ) :=
  (Fintype.card ι : ℤ) • recur M (Fintype.card ι - 1)

def denominator (M : Matrix ι ι ℤ) :=
  if Fintype.card ι = 0 then (1 : ℤ) else (recur M (Fintype.card ι - 1) * M).trace

def compute (M : Words ι w) :
    Words ι (digits (Fintype.card ι) w) × BitVec (digits (Fintype.card ι) w) :=
  (encode _ (numerator (decode M)), (denominator (decode M) : BitVec _))

end FourierSchur.CTwoDet

end
end

-- Elementary Fixed
section

/-! # Lemma A.2. Signed fixed-point arithmetic over Boolean circuits

A word has p fractional bits, p integer bits and four guard/sign bits. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.ElementaryFixed
open FourierSchur.BitCircuit FourierSchur.ElementaryBits

abbrev W (p : ℕ) := BitVec (2*p+4)
abbrev C (p : ℕ) := W p × W p

variable {p : ℕ}

def val (x : W p) : ℝ := (x.toInt:ℝ) / 2^p
def cv (z : C p) : ℂ := Complex.mk (val z.1) (val z.2)
def quant (p : ℕ) (x : ℝ) : W p := BitVec.ofInt (2*p+4) ⌊x*2^p⌋

def ofNatWord (p : ℕ) {n : ℕ} (x : BitVec n) : W p :=
  x.setWidth (2*p+4) * BitVec.ofInt _ (2^p)

def mul (x y : W p) : W p :=
  BitVec.ofInt _ ((x.toInt * y.toInt) >>> p)

def cmul (x y : C p) : C p :=
  (mul x.1 y.1 - mul x.2 y.2, mul x.1 y.2 + mul x.2 y.1)

def cost (p : ℕ) : ℕ := 100000 * (p+1)^4

theorem scale (p : ℕ) : (2:ℝ)^(2*p+4-1) = 8 * 2^p * 2^p := by
  rw [show 2*p+4-1 = 3+p+p by omega, pow_add, pow_add]
  norm_num

theorem val_int {x : ℤ} (hx : |(x:ℝ)/2^p| ≤ 4*2^p) :
    val (p:=p) (BitVec.ofInt _ x) = (x:ℝ)/2^p := by
  rw [val, exact_real (by omega)]
  rw [scale]
  rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^p), div_le_iff₀ (by positivity)] at hx
  exact hx.trans_lt (by nlinarith [show 0 < (2:ℝ)^p*2^p by positivity])

theorem val_quant' (p : ℕ) {x : ℝ} (hx : |x| ≤ 2*2^p) :
    |val (quant p x)-x| ≤ ((2:ℝ)^p)⁻¹ := by
  let y := ⌊x*2^p⌋
  have hy : |(y:ℝ)/2^p-x| ≤ ((2:ℝ)^p)⁻¹ := by
    have hl : (y:ℝ)/2^p ≤ x := (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub, sub_le_iff_le_add,
      ← one_div, ← add_div, le_div_iff₀ (by positivity)]
    unfold y
    linarith [Int.lt_floor_add_one (x*2^p)]
  have h₁ : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
  have h₂ := inv_le_one_of_one_le₀ h₁
  rw [quant, val_int]
  · exact hy
  · change |(y:ℝ)/2^p| ≤ _
    linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, (abs_le.mp hy).1, (abs_le.mp hy).2,
      abs_sub_abs_le_abs_sub ((y:ℝ)/2^p) x]

theorem val_quant (p : ℕ) {x : ℝ} (hx : |x| ≤ (2:ℝ)^p) :
    |val (quant p x)-x| ≤ ((2:ℝ)^p)⁻¹ :=
  val_quant' p (hx.trans (by linarith [show 0 < (2:ℝ)^p by positivity]))

theorem val_add {x y : W p} (h : |val x + val y| ≤ 4*2^p) :
    val (x+y) = val x + val y := by
  have he : val x + val y = ((x.toInt+y.toInt:ℤ):ℝ)/2^p := by
    rw [val, val, ← add_div, Int.cast_add]
  rw [he] at h ⊢
  rw [← val_int h, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem val_sub {x y : W p} (h : |val x - val y| ≤ 4*2^p) :
    val (x-y) = val x - val y := by
  have he : val x - val y = ((x.toInt + -y.toInt:ℤ):ℝ)/2^p := by
    rw [val, val, ← sub_div, Int.cast_add, Int.cast_neg, sub_eq_add_neg]
  rw [he] at h ⊢
  rw [← val_int h, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.ofInt_toInt,
    sub_eq_add_neg]

theorem mul_eq (x y : W p) : mul x y = quant p (val x * val y) := by
  rw [mul, quant, ← floor_shift]
  congr 2
  unfold val
  push_cast
  field_simp

theorem val_mul {x y : W p} (h : |val x * val y| ≤ 2^p) :
    |val (mul x y) - val x * val y| ≤ ((2:ℝ)^p)⁻¹ := by
  rw [mul_eq]
  exact val_quant p h

theorem val_ofNatWord {n : ℕ} (hn : n ≤ p) (x : BitVec n) :
    val (ofNatWord p x) = (x.toNat:ℝ) := by
  have he : x.setWidth (2*p+4) = BitVec.ofInt (2*p+4) (x.toNat:ℤ) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have h₁ : (x.toNat:ℝ) ≤ 2^p := by
    exact_mod_cast x.isLt.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have h₂ : (((x.toNat:ℤ)*2^p:ℤ):ℝ)/2^p = x.toNat := by
    push_cast
    field_simp
  rw [ofNatWord, he, ← BitVec.ofInt_mul, val_int, h₂]
  rw [h₂, abs_of_nonneg (by positivity)]
  linarith [show 0 < (2:ℝ)^p by positivity]

theorem cv_re (x : C p) : (cv x).re = val x.1 := rfl

theorem cv_im (x : C p) : (cv x).im = val x.2 := rfl

theorem cv_cmul {x y : C p} (h : ‖cv x‖ * ‖cv y‖ ≤ 2^p) :
    ‖cv (cmul x y) - cv x * cv y‖ ≤ 4*((2:ℝ)^p)⁻¹ := by
  have q (a b : W p) (ha : |val a| ≤ ‖cv x‖) (hb : |val b| ≤ ‖cv y‖) :
      |val (mul a b) - val a * val b| ≤ ((2:ℝ)^p)⁻¹ ∧ |val (mul a b)| ≤ 2*2^p := by
    have ht : |val a * val b| ≤ 2^p := by
      rw [abs_mul]
      exact (mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)).trans h
    have he := val_mul ht
    have hp : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
    exact ⟨he, by linarith [abs_sub_abs_le_abs_sub (val (mul a b)) (val a * val b),
      inv_le_one_of_one_le₀ hp]⟩
  have h₁ := q x.1 y.1 (Complex.abs_re_le_norm (cv x)) (Complex.abs_re_le_norm (cv y))
  have h₂ := q x.2 y.2 (Complex.abs_im_le_norm (cv x)) (Complex.abs_im_le_norm (cv y))
  have h₃ := q x.1 y.2 (Complex.abs_re_le_norm (cv x)) (Complex.abs_im_le_norm (cv y))
  have h₄ := q x.2 y.1 (Complex.abs_im_le_norm (cv x)) (Complex.abs_re_le_norm (cv y))
  have h₅ : |val (mul x.1 y.1) - val (mul x.2 y.2)| ≤ 4*2^p := by
    linarith [h₁.2,h₂.2,abs_sub (val (mul x.1 y.1)) (val (mul x.2 y.2))]
  have h₆ : |val (mul x.1 y.2) + val (mul x.2 y.1)| ≤ 4*2^p := by
    linarith [h₃.2,h₄.2,abs_add_le (val (mul x.1 y.2)) (val (mul x.2 y.1))]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, cv_re, cv_im,
    cmul, val_sub h₅, val_add h₆]
  have hr := abs_le.mp h₁.1
  have hi := abs_le.mp h₂.1
  have hj := abs_le.mp h₃.1
  have hk := abs_le.mp h₄.1
  refine (add_le_add (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩)).trans_eq
    (show 2*((2:ℝ)^p)⁻¹ + 2*((2:ℝ)^p)⁻¹ = _ by ring) <;> linarith

theorem add_cost (p : ℕ) :
    HasCost (fun z : W p × W p => z.1 + z.2) (cost p) := by
  exact (BitArithmetic.add _).mono (by unfold cost; ring_nf; omega)

theorem sub_cost (p : ℕ) :
    HasCost (fun z : W p × W p => z.1 - z.2) (cost p) := by
  exact (subtract _).mono (by unfold cost; ring_nf; omega)

theorem lt_cost (p : ℕ) :
    HasCost (fun z : W p × W p => decide (val z.1 < val z.2)) (cost p) := by
  have he (x y : W p) : (val x < val y) ↔ x.toInt < y.toInt := by
    rw [val, val, div_lt_div_iff_of_pos_right (by positivity), Int.cast_lt]
  simp only [he]
  exact (ElementaryBits.compare _ (by omega)).mono (by unfold cost; ring_nf; omega)

theorem ofNatWord_cost (p n : ℕ) (_hn : n ≤ p) :
    HasCost (fun x : BitVec n => ofNatWord p x) (cost p) := by
  unfold ofNatWord
  refine ((BitArithmetic.mul _).comp ((zero_extend n _).pair (HasCost.const _ _))).mono ?_
  unfold cost
  ring_nf
  omega

theorem mul_charge (p : ℕ) :
    HasCost (fun z : W p × W p => mul z.1 z.2) (16*(4*p+11)^3) := by
  have hx := (HasCost.fst (W p) (W p)).signExtend (w:=2*(2*p+4)+2) (by omega)
  have hy := (HasCost.snd (W p) (W p)).signExtend (w:=2*(2*p+4)+2) (by omega)
  have he := (shave_cost _ p (2*p+4) (by omega : 1 ≤ 2*(2*p+4)+2)).comp
    ((BitArithmetic.mul _).comp (hx.pair hy))
  simp only [signed_mul, floor_shift] at he
  exact he.mono (by ring_nf; omega)

theorem mul_cost (p : ℕ) :
    HasCost (fun z : W p × W p => mul z.1 z.2) (cost p) := by
  exact (mul_charge p).mono (by unfold cost; ring_nf; omega)

theorem cmul_cost (p : ℕ) :
    HasCost (fun z : C p × C p => cmul z.1 z.2) (cost p) := by
  have hx := HasCost.fst (C p) (C p)
  have hy := HasCost.snd (C p) (C p)
  have h₁ := (HasCost.fst (W p) (W p)).comp hx
  have h₂ := (HasCost.snd (W p) (W p)).comp hx
  have h₃ := (HasCost.fst (W p) (W p)).comp hy
  have h₄ := (HasCost.snd (W p) (W p)).comp hy
  have hr := (subtract _).comp (((mul_charge p).comp (h₁.pair h₃)).pair
    ((mul_charge p).comp (h₂.pair h₄)))
  have hi := (BitArithmetic.add _).comp (((mul_charge p).comp (h₁.pair h₄)).pair
    ((mul_charge p).comp (h₂.pair h₃)))
  exact (hr.pair hi).mono (by unfold cost; ring_nf; omega)

end FourierSchur.ElementaryFixed

end
end

-- SK Evaluate
section

/-! # A.6. Evaluation of an allowed gate word to dyadic precision

Only local gate numerators and the locations of active wires are used.
The entrywise error estimate applies to the full complex matrix.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEvaluate
open Model Model.Generation SKEvaluateCore

variable {n : ℕ}

def precision (p m : ℕ) : ℕ := p + 6*m + 2

/-- The scaled identity contributes one extra factor of the common scale. -/
def shift (p m : ℕ) : ℕ := (precision p m + 6)*m + 2

theorem scale (p m : ℕ) : precision p m * (m+1) = p + shift p m := by
  unfold shift precision
  ring

/-- Add half the denominator before arithmetic right shift. -/
def nearest (s : ℕ) (z : ℤ) : ℤ := (z + 2^s) >>> (s+1)

theorem nearest_accurate (p s : ℕ) (x : ℝ) (z : ℤ)
    (h : |(z:ℝ) - x*2^(p+(s+1))| ≤ 2^s) : AccurateReal x (nearest s z) p := by
  have hlo := Int.floor_le (((z + 2^s : ℤ) : ℝ)/2^(s+1))
  have hhi := Int.lt_floor_add_one (((z + 2^s : ℤ) : ℝ)/2^(s+1))
  rw [ElementaryBits.floor_shift, le_div_iff₀ (by positivity)] at hlo
  rw [ElementaryBits.floor_shift, div_lt_iff₀ (by positivity)] at hhi
  rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat] at hlo hhi
  rw [pow_add] at h
  rw [AccurateReal, nearest, abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(s+1)) <;>
    linarith [(abs_le.mp h).1,(abs_le.mp h).2,pow_succ (2:ℝ) s]

def rounded (s : ℕ) (x : Gaussian) : Gaussian :=
  (nearest s x.1, nearest s x.2)

def eval (num : ∀ g : Gate n, ℕ → Numerators g.active) (C : Circuit n) (p : ℕ) :
    Numerators n :=
  let q := precision p C.length
  let A := raw num q C
  cache fun i j => rounded ((q+6)*C.length+1) (A i j)

theorem accurate (hn : n ≤ 3) (num : ∀ g : Gate n, ℕ → Numerators g.active)
    (C : Circuit n) (p : ℕ)
    (h : ∀ g ∈ C, Accurate g.U (num g (precision p C.length)) (precision p C.length)) :
    Accurate (run C) (eval num C p) p := by
  intro i j
  have ht := raw_error hn num C (precision p C.length) h i j
  rw [scale, show (2:ℂ)^(p + shift p C.length) =
    ((2:ℝ)^(p + shift p C.length) : ℝ) from by norm_cast] at ht
  have hr := (Complex.abs_re_le_norm _).trans ht
  have hi := (Complex.abs_im_le_norm _).trans ht
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, value_re,
    value_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hr hi
  have hb : (2:ℝ)^((precision p C.length+6)*C.length) ≤
      2^((precision p C.length+6)*C.length+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [eval, cache_eq, rounded]
  exact ⟨nearest_accurate _ _ _ _ (hr.trans hb), nearest_accurate _ _ _ _ (hi.trans hb)⟩

end FourierSchur.SKEvaluate

end
end

-- Refine Denominator
section

/-! # Algorithm 4.2. Normalization on consecutive equal-letter positions -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineDenominator

open Finset Tableaux RefineCode
variable {n d : ℕ}

abbrev group (l : Label n d) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, letters l.2 (σ i) = letters l.2 i}

theorem factorial (S : Finset (Fin n)) :
    (∏ i ∈ S, (S.filter (i ≤ ·)).card) = S.card.factorial := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    have he : (insert a S).filter (a ≤ ·) = insert a S := by
      refine filter_true_of_mem ?_
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact le_rfl
      · exact (ha _ h).le
    rw [prod_insert hn,he,card_insert_of_notMem hn,Nat.factorial_succ,← ih]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [filter_insert,if_neg (not_le.mpr (ha i hi))]

theorem card_nat (l : Label n d) :
    Fintype.card (group l) = ∏ i, (StripLaw.tails l.2 i).card := by
  let f := letters l.2
  have e : group l ≃ {σ : Equiv.Perm (Fin n) // f ∘ σ = f} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => funext_iff.symm)
  rw [Fintype.card_congr e,DomMulAct.stabilizer_card,← Finset.prod_fiberwise univ f]
  refine prod_congr rfl fun a _ => ?_
  rw [Fintype.card_subtype,← factorial]
  refine prod_congr rfl fun i hi => ?_
  have hi' : f i = a := (mem_filter.mp hi).2
  have he : (univ.filter fun j => f j = a).filter (i ≤ ·) = StripLaw.tails l.2 i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,StripLaw.tails]
    change f j = a ∧ i ≤ j ↔ i ≤ j ∧ f i = f j
    rw [hi',eq_comm (a:=a),and_comm]
  rw [he]

theorem card (l : Label n d) : (Fintype.card (group l):ℝ) = StripLaw.denominator l.2 := by
  rw [card_nat,Nat.cast_prod]
  rfl

theorem interval (i : Fin n) (S : Finset (Fin n))
    (h : ∀ j ∈ S, i < j ∧ ∀ k, i < k → k < j → k ∈ S) :
    (∏ j ∈ S, (1 + ((j.val:ℝ)-i.val)⁻¹)) = (S.card : ℝ)+1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    obtain ⟨hia,hfull⟩ := h a (mem_insert_self _ _)
    have hs : S = Ioo i a := by
      ext j
      rw [mem_Ioo]
      constructor
      · intro hj
        exact ⟨(h j (mem_insert_of_mem hj)).1,ha j hj⟩
      · rintro ⟨hij,hja⟩
        exact (mem_insert.mp (hfull j hij hja)).resolve_left hja.ne
    have hi : ∀ j ∈ S, i < j ∧ ∀ k, i < k → k < j → k ∈ S := by
      rw [hs]
      exact fun _ hj => ⟨(mem_Ioo.mp hj).1,fun _ hk hkj =>
        mem_Ioo.mpr ⟨hk,hkj.trans (mem_Ioo.mp hj).2⟩⟩
    have hc : S.card+1+i.val = a.val := by rw [hs,Fin.card_Ioo]; omega
    have he : (S.card:ℝ)+1+i.val = a.val := by exact_mod_cast hc
    have hp : (a.val:ℝ)-i.val ≠ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
    rw [prod_insert hn,ih hi,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    rw [show (S.card:ℝ)+1 = a.val-i.val by linarith]
    field_simp

theorem prod (l : Label n d) :
    (∏ i, ∏ j ∈ Ioi i, if letters l.2 i = letters l.2 j then
      1 + ((j.val:ℝ)-i.val)⁻¹ else 1) = StripLaw.denominator l.2 := by
  refine prod_congr rfl fun i _ => ?_
  let S := (Ioi i).filter fun j => letters l.2 i = letters l.2 j
  have he : StripLaw.tails l.2 i = insert i S := by
    ext j
    simp only [StripLaw.tails,S,mem_filter,mem_univ,true_and,mem_insert,mem_Ioi]
    constructor
    · rintro ⟨h,h'⟩
      exact h.eq_or_lt.elim (fun e => Or.inl e.symm) (fun t => Or.inr ⟨t,h'⟩)
    · rintro (rfl|⟨h,h'⟩)
      · exact ⟨le_rfl,rfl⟩
      · exact ⟨h.le,h'⟩
  have hn : i ∉ S := by simp [S]
  rw [← prod_filter,he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
  apply interval
  intro j hj
  obtain ⟨hij,hij'⟩ := mem_filter.mp hj
  refine ⟨mem_Ioi.mp hij,fun k hik hkj => mem_filter.mpr ⟨mem_Ioi.mpr hik,?_⟩⟩
  have hm : Monotone (letters l.2) := Tuple.monotone_sort _
  exact le_antisymm (hm hik.le) ((hm hkj.le).trans_eq hij'.symm)

end FourierSchur.RefineDenominator

end
end

-- Refine Injective
section

/-! # Injectivity of the retained and prepared records in Algorithm 4.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineCode
open Tableaux SchurCode

variable {n : ℕ}

theorem tab_injective (s : Shape n) : Function.Injective (tab (s:=s)) := by
  intro T U e
  have h : T.val.symm = U.val.symm := Equiv.ext fun i => Subtype.ext (congrFun e i)
  exact Subtype.ext (by simpa using congrArg Equiv.symm h)

theorem records_shape {d : ℕ} (l : Label n d) (p : Fin n × Fin n) :
    p ∈ l.1.val ↔ ∃ i, (data l i).1 = p := by
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := (rowMajor l.1).surjective ⟨p,hp⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (rowMajor l.1 i).property

theorem data_injective (n d : ℕ) : Function.Injective (data (n:=n) (d:=d)) := by
  rintro ⟨s,G⟩ ⟨t,H⟩ h
  have he : s = t := by
    apply Subtype.ext
    apply Finset.ext
    intro p
    rw [records_shape (d:=d) ⟨s,G⟩,records_shape (d:=d) ⟨t,H⟩,h]
  subst t
  have hg : G = H := by
    apply Subtype.ext
    funext c
    obtain ⟨i,rfl⟩ := (rowMajor s).surjective c
    exact congrArg Prod.snd (congrFun h i)
  rw [hg]

end FourierSchur.RefineCode

end
end

-- Refine Keys
section

/-! # The probability of a complete binary key assignment

The pair contribution depends on the first strict bit difference.
A tied pair contributes one throughout the entire process.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefineKeys
open RefineCode Model Finset Tableaux
variable {n d h : ℕ}

def good (l : Label n d) (K : Keys n h) : Prop :=
  ∀ i j, i < j → letters l.2 i = letters l.2 j → K i < K j

def pair (A : Sites n d) (K : Keys n h) (i j : Fin n) : ℝ :=
  if A.letter i = A.letter j then
    if K i < K j then 1 + ((A.pos j:ℝ) - A.pos i)⁻¹
    else if K j < K i then 1 + ((A.pos i:ℝ) - A.pos j)⁻¹
    else 1
  else 1

def weight (A : Sites n d) (K : Keys n h) : ℝ :=
  Refinement.uniform K * ∏ i, ∏ j ∈ Ioi i, pair A K i j

def append (K : Keys n h) (z : Bits n) : Keys n (h+1) :=
  fun i => ⟨2*(K i).val + (z i).toNat,by
    rw [pow_succ]
    have := (K i).isLt
    cases z i <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩

theorem append_val (K : Keys n h) (z : Bits n) (i : Fin n) :
    (append K z i).val = 2*(K i).val + (z i).toNat := rfl

theorem append_inj : Function.Injective
    (fun x : Keys n h × Bits n => append x.1 x.2) := by
  rintro ⟨K,z⟩ ⟨U,w⟩ he
  have hh (i : Fin n) : K i = U i ∧ z i = w i := by
    have hi : 2*(K i).val + (z i).toNat = 2*(U i).val + (w i).toNat :=
      congrArg Fin.val (congrFun he i)
    cases hz : z i <;> cases hw : w i <;>
      simp only [hz,hw,Bool.toNat_false,Bool.toNat_true] at hi <;>
      simp only [Fin.ext_iff,Bool.false_eq_true,Bool.true_eq_false,eq_self,
        and_true,and_false] <;> omega
  exact Prod.ext (funext fun i => (hh i).1) (funext fun i => (hh i).2)

def extend (n h : ℕ) : Keys n h × Bits n ≃ Keys n (h+1) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨append_inj,by
    simp [Keys,Bits,pow_succ,mul_pow]⟩)

theorem pair_swap (A : Sites n d) (K : Keys n h) (i j : Fin n) :
    pair A K i j = pair A K j i := by
  by_cases h : A.letter i = A.letter j
  · rcases lt_trichotomy (K i) (K j) with h'|h'|h'
    · simp [pair,h,h',h'.not_gt]
    · simp [pair,h,h']
    · simp [pair,h,h',h'.not_gt]
  · simp [pair,h,Ne.symm h]

theorem sorted_weight (A : Sites n d) (K : Keys n h) (σ : Equiv.Perm (Fin n))
    (hs : ∀ i j, i < j → A.letter (σ i) = A.letter (σ j) → K (σ i) < K (σ j)) :
    weight A K = Refinement.uniform K * ∏ i, ∏ j ∈ Ioi i,
      if A.letter (σ i) = A.letter (σ j) then 1 + ((A.pos (σ j):ℝ) - A.pos (σ i))⁻¹
      else 1 := by
  rw [weight,← RefineLists.prod_reorder σ _ (pair_swap A K)]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
  by_cases he : A.letter (σ i) = A.letter (σ j)
  · rw [pair,if_pos he,if_pos (hs i j (mem_Ioi.mp hj) he),if_pos he]
  · rw [pair,if_neg he,if_neg he]

end FourierSchur.RefineKeys

end
end

-- Refine Lists
section

/-! # Algorithm 4.2. A single key bit on the entire tableau

Each prefix class is one consecutive list after sorting by letter, prefix
and column. The layer law is stated in the original cell order. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.RefineLists
open RefineCode
variable {n d h : ℕ}

def group (A : Sites n d) (K : Keys n h) (i : Fin n) :=
  toLex (A.letter (order A K i),K (order A K i))

theorem group_eq (A : Sites n d) (K : Keys n h) (i j : Fin n) :
    group A K i = group A K j ↔
      A.letter (order A K i) = A.letter (order A K j) ∧
      K (order A K i) = K (order A K j) := by
  rw [group,group,toLex.injective.eq_iff,Prod.mk.injEq]

theorem group_mono (A : Sites n d) (K : Keys n h) : Monotone (group A K) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  have ho := priority_mono A K h
  simp only [Function.comp_apply,priority,Prod.Lex.toLex_lt_toLex] at ho
  rcases ho with h|⟨e,h|⟨f,_⟩⟩
  · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)).le
  · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨e,h⟩)).le
  · exact ((group_eq A K i j).mpr ⟨e,f⟩).le

theorem group_strict (A : Sites n d) (K : Keys n h) (i j : Fin n)
    (h : i < j) (he : group A K i = group A K j) :
    A.pos (order A K i) < A.pos (order A K j) := by
  obtain ⟨e,f⟩ := (group_eq A K i j).mp he
  have ho := priority_mono A K h
  simp only [Function.comp_apply,priority,Prod.Lex.toLex_lt_toLex] at ho
  exact A.strict _ _ e ((ho.resolve_left e.not_lt).2.resolve_left f.not_lt).2

def lists (A : Sites n d) (K : Keys n h) : COneLaw.Lists n n :=
  grouped (group A K) (group_mono A K) (A.pos ∘ order A K) (group_strict A K)
    (fun i => A.bound (order A K i))

theorem coord (A : Sites n d) (K : Keys n h) (i : Fin n) :
    (lists A K).coord i = A.pos (order A K i) :=
  grouped_coord _ _ _ _ _ i

theorem block (A : Sites n d) (K : Keys n h) (i j : Fin n) :
    (lists A K).block i = (lists A K).block j ↔
      A.letter (order A K i) = A.letter (order A K j) ∧
      K (order A K i) = K (order A K j) :=
  (grouped_block _ _ _ _ _ i j).trans (group_eq A K i j)

theorem ratio_symm (a b x y : ℝ) : (b-a)/(y-x) = (a-b)/(x-y) := by
  rw [← neg_sub a b,← neg_sub x y,neg_div_neg_eq]

theorem factor_symm (A : Sites n d) (K : Keys n h) (z : Model.Bits n) (i j : Fin n) :
    factor A K z i j = factor A K z j i := by
  unfold factor
  by_cases h : A.letter i = A.letter j ∧ K i = K j
  · rw [if_pos h,if_pos (And.intro h.1.symm h.2.symm)]
    exact ratio_symm _ _ _ _
  · rw [if_neg h,if_neg (fun e => h ⟨e.1.symm,e.2.symm⟩)]

theorem layer_formula (A : Sites n d) (K : Keys n h) (z : Model.Bits n) :
    COneLaw.P (lists A K) (z ∘ order A K) = RefineCode.layer A K z := by
  rw [probability,layer,← prod_reorder (order A K) (factor A K z) (factor_symm A K z)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [ratio,coord,Function.comp_apply,block,factor]

theorem layer_nonneg (A : Sites n d) (K : Keys n h) (z : Model.Bits n) :
    0 ≤ layer A K z := by
  rw [← layer_formula]
  exact COneLaw.P_nonneg _ _

theorem layer_sum (A : Sites n d) (K : Keys n h) : ∑ z, layer A K z = 1 := by
  let e : Model.Bits n ≃ Model.Bits n :=
    Equiv.arrowCongr (order A K).symm (Equiv.refl Bool)
  simp_rw [← layer_formula]
  exact (Equiv.sum_comp e (COneLaw.P (lists A K))).trans (COneLaw.P_sum _)

end FourierSchur.RefineLists

end
end

-- Refine Match Order
section

/-! # Theorem 4.2. Matching a sorted key record with a standard refinement

The permutation sends each position of the standard tableau to its
row-major input address. Its inverse assigns the prescribed sorted keys to
the input cells, even when different letters use the same key. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RefineMatch
open RefineCode Tableaux Finset

variable {n d h : ℕ}

def route (l : Label n d) (T : SYT l.1) : Equiv.Perm (Fin n) :=
  T.val.symm.trans (SchurCode.rowMajor l.1).symm

def unsort (l : Label n d) (T : SYT l.1) (K : Keys n h) : Keys n h :=
  K ∘ (route l T).symm

theorem route_cell (l : Label n d) (T : SYT l.1) (i : Fin n) :
    SchurCode.rowMajor l.1 (route l T i) = T.val.symm i := by
  rw [route,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem route_key (l : Label n d) (T : SYT l.1) (K : Keys n h) (i : Fin n) :
    unsort l T K (route l T i) = K i := by
  rw [unsort,Function.comp_apply,Equiv.symm_apply_apply]

theorem route_letter (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (i : Fin n) :
    (sites l).letter (route l T i) = letters l.2 i := by
  change l.2.val (SchurCode.rowMajor l.1 (route l T i)) = _
  rw [route_cell,← ht,Equiv.apply_symm_apply]

theorem route_pos (l : Label n d) (T : SYT l.1) (i : Fin n) :
    (sites l).pos (route l T i) = content (T.val.symm i) := by
  change content (SchurCode.rowMajor l.1 (route l T i)) = _
  rw [route_cell]

theorem route_tab (l : Label n d) (T : SYT l.1) :
    Prod.fst ∘ data l ∘ route l T = tab T := by
  funext i
  exact congrArg Subtype.val (route_cell l T i)

theorem order_of_sorted (A : Sites n d) (K : Keys n h) (σ : Equiv.Perm (Fin n))
    (hm : Monotone (A.letter ∘ σ))
    (hs : ∀ i j, i < j → A.letter (σ i) = A.letter (σ j) → K (σ i) < K (σ j)) :
    order A K = σ := by
  have hp : StrictMono (priority A K ∘ σ) := by
    intro i j hij
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases (hm hij.le).eq_or_lt with he | hl
    · exact Or.inr ⟨he,Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hs i j hij he))⟩
    · exact Or.inl hl
  exact (Tuple.eq_sort_iff.mpr ⟨hp.monotone,fun i j hij he => ((hp hij).ne he).elim⟩).symm

theorem sorted_route (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : ∀ i j, i < j → letters l.2 i = letters l.2 j → K i < K j) :
    ∀ i j, i < j → (sites l).letter (route l T i) = (sites l).letter (route l T j) →
      unsort l T K (route l T i) < unsort l T K (route l T j) := by
  intro i j hij
  rw [route_key,route_key,route_letter l T ht,route_letter l T ht]
  exact hk i j hij

theorem sorted_order (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) (K : Keys n h)
    (hk : ∀ i j, i < j → letters l.2 i = letters l.2 j → K i < K j) :
    order (sites l) (unsort l T K) = route l T := by
  refine order_of_sorted _ _ _ ?_ (sorted_route l T ht K hk)
  rw [show (sites l).letter ∘ route l T = letters l.2 from funext (route_letter l T ht)]
  exact Tuple.monotone_sort _

theorem route_mass (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) :
    (∏ i, ∏ j ∈ Ioi i,
      if (sites l).letter (route l T i) = (sites l).letter (route l T j)
      then 1 + (((sites l).pos (route l T j):ℝ) - (sites l).pos (route l T i))⁻¹
      else 1) = Strip.mass l.2 T := by
  rw [Strip.mass,Strip.pairs,prod_filter,Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  rw [show Ioi i = univ.filter (fun j => i < j) by ext; simp,prod_filter]
  refine prod_congr rfl fun j _ => ?_
  rw [route_letter l T ht,route_letter l T ht,route_pos,route_pos]
  simp only [Strip.factor,axial,Int.cast_sub]
  split_ifs <;> simp_all

theorem mass_coefficient (l : Label n d) (T : SYT l.1) (ht : Refines l.2 T) :
    Strip.mass l.2 T = (Canonical.vectors l.1 l.2).coeff T ^ 2 * StripLaw.denominator l.2 := by
  rw [StripLaw.coefficient_sq,StripLaw.law_product _ _ ht,
    div_mul_cancel₀ _ (StripLaw.denominator_pos _).ne']

end FourierSchur.RefineMatch

end
end

-- Refine Match Overlap
section

/-! # Algorithm 4.2. From matching basis records to a distance bound

Two injectively encoded unit vectors with nonnegative real amplitudes
have squared distance at most twice the missing matched probability.
This allows all unmatched records to have arbitrary overlaps. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace FourierSchur.RefineMatch
open Model NandCompiler Finset
variable {α β : Type} [Fintype α] [Fintype β] {w : ℕ}

def vec (x : α → Bits w) (a : α → ℝ) : Space w :=
  ∑ i, (a i : ℂ) • ket (x i)

theorem re_vec (x : α → Bits w) (a : α → ℝ) (y : β → Bits w) (b : β → ℝ) :
    (⟪vec x a,vec y b⟫_ℂ).re =
      ∑ j, ∑ i, if x i = y j then a i * b j else 0 := by
  rw [vec,vec,inner_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_inner,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_smul_right,ket,ket,EuclideanSpace.inner_single_left]
  by_cases e : x i = y j <;> simp [e]

theorem vec_norm (x : α → Bits w) (a : α → ℝ) (hx : Function.Injective x) :
    ‖vec x a‖^2 = ∑ i, a i^2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),RCLike.re_to_complex,re_vec]
  simp [hx.eq_iff,sq]

theorem matched_inner (x : α → Bits w) (a : α → ℝ) (y : β → Bits w) (b : β → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (P : β → Prop) [DecidablePred P]
    (hm : ∀ j, P j → b j ≠ 0 → ∃ i, x i = y j ∧ a i = b j) :
    ∑ j with P j, b j^2 ≤ (⟪vec x a,vec y b⟫_ℂ).re := by
  rw [re_vec,sum_filter]
  refine sum_le_sum fun j _ => ?_
  have h (i : α) (_ : i ∈ (univ : Finset α)) :
      0 ≤ if x i = y j then a i * b j else 0 :=
    ite_nonneg (mul_nonneg (ha i) (hb j)) le_rfl
  split_ifs with hp
  · by_cases hj : b j = 0
    · rw [show b j^2 = 0 by simp [hj]]
      exact sum_nonneg h
    obtain ⟨i,hi,he⟩ := hm j hp hj
    apply le_trans _ (single_le_sum h (mem_univ i))
    rw [if_pos hi,he,sq]
  · exact sum_nonneg h

theorem matched_distance (x : α → Bits w) (a : α → ℝ) (y : β → Bits w) (b : β → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hA : ∑ i, a i^2 = 1)
    (hB : ∑ j, b j^2 = 1) (P : β → Prop) [DecidablePred P]
    (hm : ∀ j, P j → b j ≠ 0 → ∃ i, x i = y j ∧ a i = b j)
    (δ : ℝ) (hδ : 0 ≤ δ) (he : 1 - δ^2/2 ≤ ∑ j with P j, b j^2) :
    ‖vec x a - vec y b‖ ≤ δ := by
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  rw [norm_sub_sq (𝕜 := ℂ),vec_norm x a hx,vec_norm y b hy,RCLike.re_to_complex,hA,hB]
  linarith [matched_inner x a y b ha hb P hm]

end FourierSchur.RefineMatch

end
end

-- Physical Routing
section

/-! A.5. Clean physical circuits for reversible embeddings. There need not
be a total bijection onto the output type, which permits unequal register
widths and redundant output such as a sorting trace. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.RoutingCircuit
open FourierSchur.BitCircuit
namespace FourierSchur.PhysicalRouting

variable {A B X : Type} [Encoding A] [Encoding B] {n m s t u : ℕ}

def before (x : Bits n) (m t : ℕ) := ket (join (join x (zeros m)) (zeros t))
def after (y : Bits m) (n t : ℕ) := ket (join (join (zeros n) y) (zeros t))

/-- Compute the output by XOR and use the reverse DAG on that output
to clear the original register. No wire containing the input is retained. -/
theorem transfer (p : Program n m t) (q : Program m n u)
    (input : X → Bits n) (output : X → Bits m)
    (hp : ∀ z, p.eval (input z) = output z) (hq : ∀ z, q.eval (output z) = input z) :
    ∃ c : Circuit (n+m+(t+u)), c.length ≤ 12*(t+u) + n + m ∧
      ∀ z, run c (before (input z) m (t+u)) = after (output z) n (t+u) := by
  let a := left (n+m) (t+u) ∘ left n m
  let b := left (n+m) (t+u) ∘ right n m
  let aux := right (n+m) (t+u)
  let h := aux ∘ left t u
  let l := aux ∘ right t u
  have ha : Function.Injective a := (left_inj _ _).comp (left_inj _ _)
  have hb : Function.Injective b := (left_inj _ _).comp (right_inj _ _)
  have hh : Function.Injective h := (right_inj _ _).comp (left_inj _ _)
  have hl : Function.Injective l := (right_inj _ _).comp (right_inj _ _)
  have hab : Apart a b := fun i j => (left_inj _ _).ne (separate _ _ i j)
  have hah : Apart a aux := fun _ _ => separate _ _ _ _
  have hbh : Apart b aux := fun _ _ => separate _ _ _ _
  obtain ⟨c,hc,ec⟩ := Bennett.compile_at p a b h hb hh hab (fun i _ => hah i _)
    (fun i _ => hbh i _)
  obtain ⟨d,hd,ed⟩ := Bennett.compile_at q b a l ha hl hab.symm (fun i _ => hbh i _)
    (fun i _ => hah i _)
  refine ⟨c ++ d, by rw [List.length_append]; omega, ?_⟩
  intro z
  let x := join (join (input z) (zeros m)) (zeros (t+u))
  have hx : x ∘ a = input z := funext (fun i => by
    simp only [x,a,Function.comp_apply,join_left])
  have hb₀ : ZeroOn b x := fun i => by
    simp only [x,b,Function.comp_apply,join_left,join_right,zeros]
  have hx₀ : ZeroOn aux x := fun i => join_right _ _ _
  obtain ⟨y,hy,vy,fy⟩ := ec x (fun i => hx₀ (left t u i))
  have hy₀ := fy.zero hbh.symm hx₀
  obtain ⟨r,hr,vr,fr⟩ := ed y (fun i => hy₀ (right t u i))
  have hyb : y ∘ b = output z := by
    funext i
    simp only [Function.comp_apply,vy,hb₀ i,hx,hp,Bool.false_xor]
  have hrb := (fr.read hab.symm).trans hyb
  have hra : ZeroOn a r := by
    intro i
    rw [vr,hyb,hq,fy _ (hab.symm · i),← hx]
    exact Bool.xor_self _
  change run (c ++ d) (ket x) = ket _
  rw [run_append,hy,hr]
  apply congrArg ket
  apply bits_ext
  · intro i
    rw [join_left]
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m)).surjective i
    cases j with
    | inl j =>
      change r (a j) = join _ (output z) (left n m j)
      rw [hra,join_left]
      rfl
    | inr j =>
      change r (b j) = join _ (output z) (right n m j)
      rw [join_right]
      exact congrFun hrb j
  · intro i
    rw [join_right]
    exact fr.zero hah.symm hy₀ i

/-- Specifications for both the circuit and its adjoint on arbitrary
superpositions, including all comparison wires in the output. -/
def Reversible (input : X → A) (output : X → B) (G : ℕ) : Prop :=
  ∃ u, u ≤ G ∧ ∃ c : Circuit (width A+width B+u), c.length ≤ G ∧ (dagger c).length ≤ G ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → X) (v : ι → ℂ),
      let src := ∑ i, v i • before (code (input (x i))) (width B) u
      let dst := ∑ i, v i • after (code (output (x i))) (width A) u
      run c src = dst ∧ run (dagger c) dst = src

theorem realize {input : X → A} {output : X → B} (f : From input output s)
    (g : From output input t) (G : ℕ) (hG : 192*(s+t)+width A+width B ≤ G) :
    Reversible input output G := by
  obtain ⟨f,⟨r,hr,d,hd⟩,hf⟩ := f
  obtain ⟨g,⟨r',hr',d',hd'⟩,hg⟩ := g
  obtain ⟨u,hu,p,hp⟩ := FanInTwo.lower d
  obtain ⟨v,hv,q,hq⟩ := FanInTwo.lower d'
  obtain ⟨c,hc,ec⟩ := transfer p q (fun x => code (input x)) (fun x => code (output x))
    (fun x => by rw [hp,hd,hf]) (fun x => by rw [hq,hd',hg])
  refine ⟨u+v,by omega,c,by omega,by rw [dagger_cost]; omega,?_⟩
  intro ι _ x w src dst
  have h : run c src = dst := by
    simp only [src,dst,map_sum,map_smul,ec]
  exact ⟨h, by rw [run_dagger,← h,LinearIsometryEquiv.symm_apply_apply]⟩

theorem compiler [LinearOrder B] (net : Primitives.Net n) (h : Compare B s) :
    Reversible (fun x : ℕ → B => RoutingNetwork.take n x)
      (fun x => (RoutingNetwork.take n (net.run x),net.trace x))
      (192 * net.cost * (5*s+27*width B) + 2*n*width B + net.cost) := by
  obtain ⟨f,g⟩ := RoutingNetwork.both net h
  refine realize f g _ ?_
  simp only [width_product,width_function,Fintype.card_fin]
  change _ + (_ + net.cost * 1) ≤ _
  exact le_of_eq (by ring)

end FourierSchur.PhysicalRouting

end
end

-- Routing Record
section

/-! Records carrying a key, a stable tie-breaking position, and a payload.
The highest sentinel is distinguished from every occupied value, including
a record whose key and payload consist entirely of one-bits. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit
namespace FourierSchur.RoutingRecord

variable {A B X : Type} [Encoding A] [Encoding B] {k l m n a b : ℕ}

instance : Encoding (A ×ₗ B) where
  width := width (A × B)
  code x := code (ofLex x)
  inj := by
    intro x y h
    exact ofLex.injective (Encoding.inj h)

theorem asLex (A B : Type) [Encoding A] [Encoding B] :
    HasCost (fun x : A × B => toLex x) 0 :=
  HasCost.rewire (fun i => i) (fun _ => rfl)

theorem asPair (A B : Type) [Encoding A] [Encoding B] :
    HasCost (fun x : A ×ₗ B => ofLex x) 0 :=
  HasCost.rewire (fun i => i) (fun _ => rfl)

omit [Encoding A] [Encoding B] in
theorem lex_order [LinearOrder A] [LinearOrder B] (x y : A ×ₗ B) :
    decide (x < y) =
    (decide ((ofLex x).1 < (ofLex y).1) ||
      (!decide ((ofLex y).1 < (ofLex x).1) && decide ((ofLex x).2 < (ofLex y).2))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,Prod.Lex.lt_iff]
  rcases lt_trichotomy (ofLex x).1 (ofLex y).1 with h | h | h
  · exact iff_of_true (Or.inl h) (Or.inl h)
  · simp [h]
  · simp [h,h.ne',not_lt.mpr h.le]

theorem lex_compare [LinearOrder A] [LinearOrder B] (h : Compare A k) (g : Compare B l) :
    Compare (A ×ₗ B) (2*k+l+2) := by
  have h₁ := (asPair A B).comp (HasCost.fst (A ×ₗ B) (A ×ₗ B))
  have h₂ := (asPair A B).comp (HasCost.snd (A ×ₗ B) (A ×ₗ B))
  have x := (HasCost.fst A B).comp h₁
  have y := (HasCost.fst A B).comp h₂
  have a := (HasCost.snd A B).comp h₁
  have b := (HasCost.snd A B).comp h₂
  unfold Compare at h g ⊢
  simp only [lex_order]
  exact (BitArithmetic.gate (· || ·) (h.comp (x.pair y))
    (BitArithmetic.gate (fun p q => !p && q) (h.comp (y.pair x))
      (g.comp (a.pair b)))).mono (by omega)

section Sentinel
variable [Inhabited A]

def unpack (x : WithTop A) : Bool ×ₗ A :=
  WithTop.recTopCoe (toLex (true,default)) (fun a => toLex (false,a)) x

omit [Encoding A] in
theorem unpack_inj : Function.Injective (unpack (A := A)) := by
  intro x y h
  induction x <;> induction y <;> simp [unpack] at *
  exact h

instance : Encoding (WithTop A) where
  width := width (Bool ×ₗ A)
  code x := code (unpack x)
  inj := fun _ _ h => unpack_inj (Encoding.inj h)

omit [Encoding A] in
theorem unpack_lt [LinearOrder A] (x y : WithTop A) :
    unpack x < unpack y ↔ x < y := by
  induction x <;> induction y <;> simp [unpack, Prod.Lex.toLex_lt_toLex]

theorem unpack_cost (A : Type) [Encoding A] [Inhabited A] :
    HasCost (fun x : WithTop A => unpack x) 0 :=
  HasCost.rewire (fun i => i) (fun _ => rfl)

theorem top_compare [LinearOrder A] (h : Compare A k) :
    Compare (WithTop A) (2*1+k+2) := by
  have b : Compare Bool 1 := HasCost.binary (fun x y => decide (y < x))
  have r := lex_compare b h
  unfold Compare at r ⊢
  have u := unpack_cost A
  have hc := r.comp ((u.comp (HasCost.fst _ _)).pair (u.comp (HasCost.snd _ _)))
  simpa only [unpack_lt, Nat.zero_add] using hc

theorem withTop_cost (A : Type) [Encoding A] [Inhabited A] :
    HasCost (fun x : A => (x : WithTop A)) 2 := by
  obtain ⟨u,hu,p,hp⟩ := (HasCost.const A false).pair (HasCost.id A)
  exact ⟨u,hu,p,hp⟩

end Sentinel

abbrev Word (a : ℕ) := Fin (2^a)
abbrev Cell (a b m : ℕ) := Word a ×ₗ (Fin (m+1) ×ₗ Word b)
abbrev Data (a b m : ℕ) := Fin m → Word a × Word b

def tag (x : Data a b m) (i : ℕ) : Cell a b m :=
  if hi : i < m then
    toLex ((x ⟨i,hi⟩).1, toLex (⟨i,by omega⟩,(x ⟨i,hi⟩).2))
  else default

def padded (x : Data a b m) := Primitives.pad m (tag x)

theorem cell_compare (a b m : ℕ) :
    Compare (WithTop (Cell a b m)) (2*1+(2*(4*a+5)+(2*(4*Nat.clog 2 (m+1)+5)+(4*b+5)+2)+2)+2) := by
  have h := top_compare (lex_compare (fin_compare (2^a))
    (lex_compare (fin_compare (m+1)) (fin_compare (2^b))))
  rw [Nat.clog_pow 2 a (by decide),Nat.clog_pow 2 b (by decide)] at h
  exact h

theorem cell_width (a b m : ℕ) :
    width (WithTop (Cell a b m)) = 1+(a+(Nat.clog 2 (m+1)+b)) := by
  change 1+(Nat.clog 2 (2^a)+(Nat.clog 2 (m+1)+Nat.clog 2 (2^b))) = _
  rw [Nat.clog_pow 2 a (by decide),Nat.clog_pow 2 b (by decide)]

theorem input_width (a b m : ℕ) : width (Data a b m) = m*(a+b) := by
  rw [width_function,Fintype.card_fin]
  change m*(Nat.clog 2 (2^a) + Nat.clog 2 (2^b)) = _
  rw [Nat.clog_pow 2 a (by decide),Nat.clog_pow 2 b (by decide)]

theorem tag_cost (i : Fin m) : HasCost (fun x : Data a b m => padded x i.val) 4 := by
  have h := (HasCost.id (Data a b m)).get i
  have key := (HasCost.fst _ _).comp h
  have pay := (HasCost.snd _ _).comp h
  have pos := HasCost.const (Data a b m) (⟨i.val,by omega⟩ : Fin (m+1))
  have t := (asLex _ _).comp (key.pair ((asLex _ _).comp (pos.pair pay)))
  simp only [padded,Primitives.pad,if_pos i.isLt,tag,dif_pos i.isLt]
  exact (withTop_cost _).comp t

theorem pad_cost (a b m n : ℕ) :
    From (fun x : Data a b m => x) (fun x => RoutingNetwork.take n (padded x)) (n*4) := by
  apply From.tab
  intro i
  by_cases hi : i.val < m
  · exact ⟨_,tag_cost (a := a) (b := b) ⟨i.val,hi⟩,fun _ => rfl⟩
  · refine ⟨_,(HasCost.const (Data a b m) (⊤ : WithTop (Cell a b m))).mono (by decide),?_⟩
    intro x
    simp only [RoutingNetwork.take,padded,Primitives.pad,if_neg hi]

theorem untag_cost (a b m : ℕ) :
    HasCost (fun z : WithTop (Cell a b m) =>
      ((ofLex (ofLex (unpack z)).2).1,(ofLex (ofLex (ofLex (unpack z)).2).2).2)) 0 := by
  have h := (asPair _ _).comp (unpack_cost (Cell a b m))
  have c := (asPair _ _).comp ((HasCost.snd _ _).comp h)
  have p := (asPair _ _).comp ((HasCost.snd _ _).comp c)
  exact ((HasCost.fst _ _).comp c).pair ((HasCost.snd _ _).comp p)

theorem unpad_cost (a b m n : ℕ) (hn : m ≤ n) :
    From (fun x : Data a b m => RoutingNetwork.take n (padded x)) (fun x => x) 0 := by
  apply From.wires
  intro i
  have h := (untag_cost a b m).comp ((HasCost.id (Fin n → WithTop (Cell a b m))).get
    ⟨i.val,i.isLt.trans_le hn⟩)
  refine ⟨_,h,fun x => ?_⟩
  simp only [RoutingNetwork.take,padded,Primitives.pad,if_pos i.isLt,tag,dif_pos i.isLt]
  rfl

end FourierSchur.RoutingRecord

end
end
