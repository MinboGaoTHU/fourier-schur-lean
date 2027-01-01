import FourierSchur.Encodings.RectCorner
import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.HarmonicAnalysis.PieriSpectrum
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.Synthesis.EffectiveLibrary
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.Arithmetic.FisherSampling
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Interactions.PhaseLogarithm
import FourierSchur.Hecke.InitialState
import FourierSchur.CircuitPrimitives.TwistFlatChart
import FourierSchur.Uniformity.ReversibleEvaluation
import FourierSchur.Hecke.SuccessiveMeasurements
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.SchurTransform.TrimmingCircuit

-- Last Row
section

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
    Deletes d P T σ := by
  refine ⟨h.mono,h.positions hn,?_⟩
  intro i
  have he := congrArg (fun p : HeckeUnits.Path k => (p.2.val.symm i).val) hp
  change (YoungPrefix.pos (Nat.le_add_right k n) R i) = (T.val.symm i).val at he
  rw [← he,YoungPrefix.lift_pos,h.cell]
  rfl

theorem word_slot (n : ℕ) (σ : BottomRoute.Perm (k+n)) (x : Word k d) (i : Fin k) :
    word n σ x (slots k n σ i) = (x i).castSucc := by
  rw [word, slots, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply,
    HeckeInitial.J_slot]

theorem word_last (n : ℕ) (σ : BottomRoute.Perm (k+n)) (x : Word k d) (j : Fin n) :
    word n σ x (σ (Fin.natAdd k j)) = Fin.last d := by
  rw [word,Function.comp_apply,Equiv.symm_apply_apply,HeckeInitial.J_last]

theorem word_injective (d k n : ℕ) (σ : BottomRoute.Perm (k+n)) :
    Function.Injective (word (k:=k) (d:=d) n σ) := by
  intro x y h
  funext i
  exact Fin.castSucc_injective _ ((word_slot n σ x i).symm.trans
    ((congrFun h _).trans (word_slot n σ y i)))

theorem Deletes.word_iff {P : SYT s} {T : SYT r} {σ : BottomRoute.Perm (k+n)}
    (h : Deletes d P T σ) (x : Word (k+n) (d+1)) :
    x ∈ Set.range (word (k:=k) (d:=d) n σ) ↔ Matches d P x := by
  constructor
  · rintro ⟨z,rfl⟩ i
    obtain ⟨a,rfl⟩ := σ.surjective i
    rw [h.steps]
    obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective a
    · change word n σ z (slots k n σ j) = Fin.last d ↔ k ≤ j.val
      rw [word_slot]
      simp [j.isLt]
    · change word n σ z (σ (Fin.natAdd k j)) = Fin.last d ↔ k ≤ k+j.val
      rw [word_last]
      simp
  intro hx
  have ht (i : Fin k) : (x (slots k n σ i)).val < d := by
    have hn : x (slots k n σ i) ≠ Fin.last d :=
      fun he => i.isLt.not_ge ((h.steps (Fin.castAdd n i)).mp ((hx _).mp he))
    exact Fin.val_lt_last hn
  refine ⟨fun i => ⟨_,ht i⟩,?_⟩
  funext i
  obtain ⟨a,rfl⟩ := σ.surjective i
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective a
  · exact word_slot n σ _ j
  · exact (word_last n σ _ j).trans ((hx _).mpr
      ((h.steps _).mpr (Nat.le_add_right _ _))).symm

theorem sort_pair (ht : 1 < t) (hs : height s ≤ d+1) (hn : lengths s d = n)
    (P Q : SYT s) :
    ∃ (R S : SYT s) (σ τ : BottomRoute.Perm (k+n)), Sorts d P R σ ∧ Sorts d Q S τ ∧
      ∀ x y : Word k d,
      column t (principal t (d+1)) hs P Q (word n σ x) (word n τ y) =
        (product t d P : ℂ) * (product t d Q : ℂ) *
          column t (principal t (d+1)) hs R S (J n x) (J n y) := by
  obtain ⟨R,σ,hσ,hR⟩ := sort_column ht hs hn P
  obtain ⟨S,τ,hτ,hS⟩ := sort_column ht hs hn Q
  refine ⟨R,S,σ,τ,hσ,hτ,?_⟩
  intro x y
  have hw : (∏ i, (principal t (d+1) (word n τ y i) : ℂ)) =
      ∏ i, (principal t (d+1) (J n y i) : ℂ) :=
    Equiv.prod_comp τ.symm (fun i => (principal t (d+1) (J n y i) : ℂ))
  rw [column_apply,column_apply,hR,BottomSwap.flip ht R Q,hS,
    BottomSwap.flip ht S R,hw]
  ring

def Factors (q : ℝ) (d : ℕ) (P Q : SYT s) : Prop :=
  ∀ i < d, 0 < BottomProducts.pair q d i P Q ∧
    BottomProducts.pair q d i P Q = RowCut.pairWeight q (d-i) (lengths s i) (lengths s d)
      (BottomRestriction.compact P i d i) (BottomRestriction.compact P i d d)
      (BottomRestriction.compact Q i d i) (BottomRestriction.compact Q i d d) ∧
    ∃ m ≤ 2 + 4 * lengths s i * lengths s d,
      RowCut.Ratio q (d-i) m (BottomProducts.pair q d i P Q)

theorem factors (ht : 1 < t) (d : ℕ) (P Q : SYT s) : Factors (t⁻¹^2) d P Q := by
  intro i hi
  have hp : 0 < t⁻¹ := inv_pos.mpr (zero_lt_one.trans ht)
  have hq : t⁻¹^2 < 1 := pow_lt_one₀ hp.le (inv_lt_one_of_one_lt₀ ht) (by decide)
  exact ⟨BottomRestriction.pair_pos P Q (sq_nonneg _) hq hi,
    BottomRestriction.pair_compact P Q _ _ _,BottomProducts.pair_count _ hi P Q⟩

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
          (g : ℂ) * column t (principal t d) hr T V x y := by
  obtain ⟨R,S,σ,τ,hσ,hτ,hpair⟩ := sort_pair ht hs hn P Q
  obtain ⟨r,hr,T,V,hT,hV⟩ := HeckeBottom.prefix_equal hs hn hσ.last hτ.last
  obtain ⟨hg,hg2,hcol⟩ := HeckeBottom.sorted ht hs hr hn hT hV hσ.last hτ.last
  have hd₁ := deletes_of_sorted hn hσ hT
  have hd₂ := deletes_of_sorted hn hτ hV
  refine ⟨r,hr,T,V,σ,τ,gamma d n t s r * product t d P * product t d Q,
    hd₁,hd₂,hd₁.word_iff,hd₂.word_iff,?_,BottomProducts.squared P Q d ht _ hg2,
    factors ht d P Q,?_⟩
  · have ht' := zero_lt_one.trans ht
    exact mul_pos (mul_pos hg (BottomFactors.product_pos ht' d P)) (BottomFactors.product_pos ht' d Q)
  intro x y
  rw [hpair,hcol,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

end FourierSchur.LastRow

end
end

-- Pulse Compact
section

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
    insert e s x z i = x ⟨i,mem_compl.mpr hi⟩ :=
  BlockWidth.outside s x _ ⟨i,mem_compl.mpr hi⟩

theorem inside (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (z : Word s.card u) (i : Fin s.card) :
    insert e s x z (s.orderIsoOfFin rfl i).val = e (z i) :=
  selected s x _ i

theorem ins_update (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (z : Word s.card u) (a : Fin s.card) (j : Fin u) :
    Function.update (insert e s x z) (s.orderIsoOfFin rfl a).val (e j) =
      insert e s x (Function.update z a j) := by
  rw [insert,selected_update,insert]
  have he : Function.update (e ∘ z) a (e j) = e ∘ Function.update z a j := by
    funext i
    by_cases h : i = a <;> simp [h]
  rw [he]

theorem mask_insert (e : Fin u ↪ Fin d) (s : Finset (Fin k)) (x : Outside s d)
    (hx : OutsideOnly e s x) (z : Word s.card u) : mask e (insert e s x z) = s := by
  ext i
  simp only [mask,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    by_contra hi
    rw [outside _ _ _ _ _ hi] at h
    exact hx _ h
  · intro hi
    obtain ⟨a,ha⟩ := (s.orderIsoOfFin rfl).surjective ⟨i,hi⟩
    refine ⟨z a,?_⟩
    simpa only [ha] using (inside e s x z a).symm

def unpack (e : Fin u ↪ Fin d) (x : Packed k e) : Word k d := insert e x.1 x.2.1.val x.2.2

theorem unpack_injective (e : Fin u ↪ Fin d) : Function.Injective (unpack (k:=k) e) := by
  rintro ⟨s,⟨x,hx⟩,z⟩ ⟨t,⟨y,hy⟩,w⟩ h
  change insert e s x z = insert e t y w at h
  have he := congrArg (mask e) h
  rw [mask_insert e s x hx,mask_insert e t y hy] at he
  subst t
  have hh := (wordEquiv s).symm.injective h
  have h₁ : x = y := congrArg Prod.fst hh
  have h₂ : z = w := funext fun i => e.injective (congrFun (congrArg Prod.snd hh) i)
  subst y w
  rfl

theorem unpack_surjective (e : Fin u ↪ Fin d) : Function.Surjective (unpack (k:=k) e) := by
  intro v
  let s := mask e v
  let y := wordEquiv s v
  have h : OutsideOnly e s y.1 := by
    intro i hi
    exact mem_compl.mp i.property (mem_filter.mpr ⟨mem_univ _,hi⟩)
  have ha (i : Fin s.card) : y.2 i ∈ Set.range e :=
    (mem_filter.mp (s.orderIsoOfFin rfl i).property).2
  refine ⟨⟨s,⟨y.1,h⟩,fun i => (ha i).choose⟩,?_⟩
  apply (wordEquiv s).injective
  rw [unpack,insert,Equiv.apply_symm_apply]
  exact Prod.ext rfl (funext fun i => (ha i).choose_spec)

def order (k : ℕ) (e : Fin u ↪ Fin d) : Packed k e ≃ Word k d :=
  Equiv.ofBijective (unpack e) ⟨unpack_injective e,unpack_surjective e⟩

end FourierSchur.PulseCompact

end
end

-- Query Physical Slot
section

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
    Disjoint (left c) (right c) ∧ (left c).card ≤ K ∧ (right c).card ≤ K := by
  refine ⟨?_,Finset.card_image_le.trans (le_trans (Finset.card_le_univ _) (le_of_eq (Fintype.card_fin K))),
    Finset.card_image_le.trans (le_trans (Finset.card_le_univ _) (le_of_eq (Fintype.card_fin K)))⟩
  rw [Finset.disjoint_left]
  intro i hi h
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp h
  have := congrArg Fin.val hb
  change K+b.val = a.val at this
  omega

def fits (D : ℕ) (s : Finset (Fin k)) (v : EuclideanSpace ℂ (Word k j)) : Prop :=
  ∀ z : SiteWidth.Outside s j, SiteWidth.Width D
    (SiteWidth.subword s ((WordCasimir.vec k j).symm (fun w => v w)) z)

def Supported (D : ℕ) (v : Sections p K j) : Prop :=
  ∀ c, v c ≠ 0 → |val c.1| ≤ 1 ∧ fits D (left c) (v c) ∧ fits D (right c) (v c)

def pulse (D : ℕ) (t : Controls p K → ℝ) (v : Sections p K j) : Sections p K j :=
  fun c => evolution (interaction j (left c) (right c) c.2.1) D (t c) (v c)

def state (v : Sections p K j) : Space (wiresCount p K j) :=
  ∑ z : Controls p K × Word (K+K) j, v z.1 z.2 • ket (BitCircuit.code z)

theorem state_norm (v : Sections p K j) : ‖state v‖^2 = ∑ c, ‖v c‖^2 := by
  rw [state,ShuffleLift.norm_basis _ BitCircuit.Encoding.inj,EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type]
  simp only [EuclideanSpace.norm_sq_eq]

theorem state_sub (v w : Sections p K j) : state v - state w = state (v-w) := by
  simp only [state,Pi.sub_apply,PiLp.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem state_pulse (D : ℕ) (t : Controls p K → ℝ) (v : Sections p K j) :
    ‖state (pulse D t v)‖ = ‖state v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [state_norm,state_norm]
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg (fun x : ℝ => x^2) (ContinuousLinearMap.norm_map_of_mem_unitary
    (evolution_unitary (interaction_self j (masks c).1 c.2.1) D (t c)) (v c))

def digital (c : Controls p K) := val c.1

def roundoff (p K j D : ℕ) : ℝ := ((2:ℝ)^p)⁻¹ * ((j:ℝ)*K)^2 / D

theorem rounding (hD : 0 < D) (t : Controls p K → ℝ) (v : Sections p K j)
    (ht : ∀ c, v c ≠ 0 → |t c| ≤ 1 ∧ quant p (t c) = c.1) :
    ‖state (pulse D digital v) - state (pulse D t v)‖ ≤ roundoff p K j D * ‖state v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold roundoff; positivity)).mp
  rw [state_sub,state_norm,mul_pow,state_norm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  rw [Pi.sub_apply,← mul_pow]
  by_cases hc : v c = 0
  · simp [pulse,hc]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold pulse
  rw [← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h : digital c = time p (t c) := by rw [digital,time,(ht c hc).2]
  rw [h]
  refine (digital_error (interaction_self j (masks c).1 c.2.1)
    (by exact_mod_cast hD : (0:ℝ) < D) p (ht c hc).1).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (interaction_norm j (masks c).2.1 (masks c).2.2 c.2.1) (by positivity)) (by positivity)

def digitalStep (p K j D : ℕ) (x y : Space (wiresCount p K j)) : Prop :=
  ∃ v : Sections p K j, Supported D v ∧ x = state v ∧ y = state (pulse D digital v)

def idealStep (p K j D : ℕ) (x y : Space (wiresCount p K j)) : Prop :=
  ∃ (v : Sections p K j) (t : Controls p K → ℝ), Supported D v ∧
    (∀ c, v c ≠ 0 → |t c| ≤ 1 ∧ quant p (t c) = c.1) ∧
    x = state v ∧ y = state (pulse D t v)

theorem real_times {lib : Library} {B : ℕ} {H δ : ℝ} (hD : 0 < D)
    (hc : Compiles lib (digitalStep p K j D) B H δ) :
    Compiles lib (idealStep p K j D) B H (δ + roundoff p K j D) := by
  obtain ⟨a,ha,c,g,hg,l,hl,hm,hcost,he⟩ := hc
  refine ⟨a,ha,c,g,hg,l,hl,hm,hcost,?_⟩
  rintro _ _ ⟨v,t,hv,ht,rfl,rfl⟩
  have h := he _ _ ⟨v,hv,rfl,rfl⟩
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (clean _ a (state (pulse D digital v))) _).trans
    (add_le_add h ?_)
  rw [← map_sub,LinearIsometry.norm_map]
  exact rounding hD t v ht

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
    ‖y i‖ = ‖x i‖ := by
  obtain ⟨t,e,h⟩ := h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (split e).norm_map,← (split e).norm_map (x i),PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨v,s,_,_,hx,hy⟩ := h i z
  rw [hx,hy,state_pulse]

theorem roundoff_mono (p D : ℕ) (hK : K ≤ M) (hj : j ≤ r) :
    roundoff p K j D ≤ roundoff p M r D := by
  unfold roundoff
  gcongr

def work (q : List (ℕ × ℕ)) := (q.map Prod.fst).sum

def Suitable (M r : ℕ) (q : List (ℕ × ℕ)) : Prop :=
  ∀ K j, (K,j) ∈ q → 0 < K ∧ K ≤ M ∧ 0 < j ∧ j ≤ r

theorem assemble (h71 : Proposition71 lib p M r D G δ) (hp : Priced lib R)
    (hδ : 0 ≤ δ) (hr : 0 < r) (hrD : r ≤ D) {q : List (ℕ × ℕ)}
    (hq : Suitable M r q) {x y : X → Space n} (hs : Schedule p D q x y)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ l : List ℕ, squares l ≤ work q * G ∧ (∀ b ∈ l, (b:ℝ) ≤ max 1 ((M:ℝ)/r)*G) ∧
      Close x y (work q*G + squares l*R) (q.length * (δ + roundoff p M r D)) := by
  have hD := hr.trans_le hrD
  induction q generalizing x with
  | nil =>
    change x = y at hs
    subst y
    refine ⟨[],by simp [squares],by simp,?_⟩
    simpa [work,squares] using (Reach.refl x).close
  | cons a q ih =>
    obtain ⟨K,j⟩ := a
    obtain ⟨hk,hK,hj,hJ⟩ := hq K j List.mem_cons_self
    obtain ⟨z,hz,hqz⟩ := hs
    have hn (i : X) : ‖z i‖ ≤ 1 := (hz.norm i).trans_le (hx i)
    obtain ⟨l,hl,bl,cl⟩ := ih (fun u v h => hq u v (List.mem_cons_of_mem _ h)) hqz hn
    obtain ⟨t,e,he⟩ := hz
    obtain ⟨m,hm,bm,cm⟩ := lift hp (by unfold roundoff; positivity)
      (real_times hD (h71 K j hk hK hj hJ)) e hx he
    have ew : work ((K,j)::q) = K + work q := by simp [work]
    refine ⟨m++l,?_,?_,?_⟩
    · rw [ew,add_mul,squares_append]
      exact Nat.add_le_add hm hl
    · intro b hb
      rcases List.mem_append.mp hb with h|h
      · refine (bm b h).trans ?_
        have hd : (0:ℝ) < r := by positivity
        gcongr
      exact bl b h
    · refine (cm.trans cl).mono ?_ ?_
      · rw [ew,squares_append]
        exact le_of_eq (by ring)
      · rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (δ+_)]
        exact add_le_add (add_le_add le_rfl (roundoff_mono p D hK hJ)) le_rfl

def capBill (M : ℕ) := 2*((Nat.clog 2 M+1)*(4*M))

theorem count_le (q : List (ℕ × ℕ)) (h : Suitable M r q) : q.length ≤ work q := by
  induction q with
  | nil => simp
  | cons z q ih =>
    obtain ⟨K,j⟩ := z
    have := (h K j List.mem_cons_self).1
    have := ih (fun u v h' => h u v (List.mem_cons_of_mem _ h'))
    have e : work ((K,j)::q) = K + work q := by simp [work]
    rw [List.length_cons,e]
    omega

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
      work (requests M sizes) ≤ capBill M := by
  have hq : Suitable M r (requests M sizes) := by
    intro K j h
    obtain ⟨hK,hj'⟩ := requests_mem h
    exact ⟨bucket_pos hM hK,(bucket_spec hK).1,hj j hj'⟩
  obtain ⟨l,hl,bl,cl⟩ := assemble h71 hp hδ hr hrD hq hs hx
  exact ⟨l,hl,bl,cl,count_le _ hq,requests_bill _ hsz⟩

end FourierSchur.QueryPhysical

end
end

-- Query Segments Parents
section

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

theorem member (a : Parent A B) : ∃ i, a.val = A i ∨ a.val = B i := by
  rcases mem_union.mp a.property with h|h
  · obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ⟨i,.inl hi.symm⟩
  · obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ⟨i,.inr hi.symm⟩

theorem tone_eq (o : S → Bool) (ha : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, o x = o y)
    (hb : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, o x = o y) (a : Parent A B)
    (x : S) (hx : x ∈ a.val) : o x = tone A B o a := by
  have he : ∀ z ∈ a.val, o z = o x := by
    obtain ⟨i,hi|hi⟩ := member A B a
    · rw [hi] at hx ⊢
      exact fun z hz => ha i z hz x hx
    · rw [hi] at hx ⊢
      exact fun z hz => hb i z hz x hx
  apply Bool.eq_iff_iff.mpr
  rw [tone,decide_eq_true_eq]
  exact ⟨fun h => ⟨x,hx,h⟩,fun ⟨z,hz,h⟩ => (he z hz).symm.trans h⟩

theorem different (hd : ∀ i, Disjoint (A i) (B i)) (ha : ∀ i, (A i).Nonempty)
    (i : ι) : left A B i ≠ right A B i := by
  intro h
  have he : A i = B i := congrArg Subtype.val h
  obtain ⟨x,hx⟩ := ha i
  exact disjoint_left.mp (hd i) hx (he ▸ hx)

theorem unique (e : Fin k ≃ S) (hd : ∀ i, Disjoint (A i) (B i))
    (hs : ∀ i j, Disjoint (A i ∪ B i) (A j ∪ B j) ∨ A i = A j ∧ B i = B j) :
    Separate (blocks A B e) := by
  intro a b hab
  have hn : a.val ≠ b.val := fun h => hab (Subtype.ext h)
  apply (Finset.disjoint_map e.symm.toEmbedding).mpr
  obtain ⟨i,hi⟩ := member A B a
  obtain ⟨j,hj⟩ := member A B b
  rcases hs i j with h|⟨h₁,h₂⟩
  · exact h.mono (hi.elim (fun e => e.symm ▸ subset_union_left)
      (fun e => e.symm ▸ subset_union_right))
      (hj.elim (fun e => e.symm ▸ subset_union_left) (fun e => e.symm ▸ subset_union_right))
  · rw [← h₁,← h₂] at hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact False.elim (hn (hi.trans hj.symm))
    · rw [hi,hj]; exact hd i
    · rw [hi,hj]; exact (hd i).symm
    · exact False.elim (hn (hi.trans hj.symm))

theorem small (i : ι) : (pair A B i).card ≤ 4 := by
  unfold pair
  exact (card_insert_le _ _).trans (by simp)

theorem cover (i : ι) (a : Parent A B) (ha : a ∈ pair A B i) :
    a.val ⊆ A i ∪ B i := by
  rcases mem_insert.mp ha with rfl|h
  · exact subset_union_left
  · obtain rfl := mem_singleton.mp h
    exact subset_union_right

theorem partition (I : ι → Finset (Fin d)) (ha : ∀ i, (A i).Nonempty)
    (hb : ∀ i, (B i).Nonempty) (hc : Pairwise fun i j =>
      Disjoint (A i ∪ B i) (A j ∪ B j) ∨ Disjoint (I i) (I j)) :
    partitioned (pair A B) (fun i => (I i : Set (Fin d))) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro z hi hj
  rcases hc hij with h|h
  · have hn : z.1.val.Nonempty := by
      obtain ⟨u,hu|hu⟩ := member A B z.1
      · rw [hu]; exact ha u
      · rw [hu]; exact hb u
    obtain ⟨x,hx⟩ := hn
    exact disjoint_left.mp h (cover A B i z.1 hi.1 hx) (cover A B j z.1 hj.1 hx)
  · exact disjoint_left.mp h hi.2 hj.2

theorem live (e : Fin k ≃ S) (I : ι → Finset (Fin d)) (ha : ∀ i, (A i).Nonempty)
    (hi : ∀ i, (I i).Nonempty) (i : ι) :
    ∃ a ∈ pair A B i, (blocks A B e a).Nonempty ∧ (I i : Set (Fin d)).Nonempty :=
  ⟨left A B i,mem_insert_self _ _,(ha i).map,hi i⟩

end FourierSchur.QuerySegmentsParents

end
end

-- Count Budget
section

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

theorem step_le (κ : ℕ) : step κ ≤ 3 * tolerance κ := by
  apply (sq_le_sq₀ (positive_step _).le (by unfold tolerance; positivity)).mp
  rw [step,Grid.spacing,Real.sq_sqrt (by positivity),Nat.cast_pow,Nat.cast_ofNat,
    mul_pow,tolerance,inv_pow,← pow_mul,Nat.mul_comm κ,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) (by positivity)

theorem small (hκ : 2 ≤ κ) (hr : 1 ≤ r) (h : budget κ r ≤ 1) :
    Fits κ ⌊r⌋₊ ∧ 40*step κ^2*r ≤ 1/2 := by
  have hs : step κ ≤ 1 := (GaussianDeficit.spacing_parameters κ hκ).2
  have hp := positive_step κ
  have ht := tolerance_pos κ
  have h₁ : 1 ≤ (κ:ℝ)+1 := by simp
  have h₂ : r ≤ r^6 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 6 by decide)
  have hz : 1000000*((κ:ℝ)+1)*r*tolerance κ ≤ 1 := by
    refine le_trans ?_ h
    unfold budget
    gcongr
  constructor
  · unfold Fits
    rw [le_div_iff₀ hp]
    calc
      _ ≤ ((κ:ℝ)*r + r)*(3*tolerance κ) :=
        mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith))
          (by positivity)) (hs.trans hr)) (step_le κ) hp.le (by positivity)
      _ ≤ π := by linarith [Real.two_le_pi]
  · have hs' : step κ^2 ≤ 3*tolerance κ := by
      exact (show step κ^2 ≤ step κ by nlinarith).trans (step_le κ)
    have hz' : 1000000*1*r*tolerance κ ≤ 1 := by
      refine le_trans ?_ hz
      gcongr
    linarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ r by linarith)]

theorem small_binary (hκ : 2 ≤ κ) (h : budget κ (2^b) ≤ 1) :
    Fits κ (2^b) ∧ 40*step κ^2*(2:ℝ)^b ≤ 1/2 := by
  have he : ⌊(2:ℝ)^b⌋₊ = 2^b := by simpa using (Nat.floor_natCast (R:=ℝ) (2^b))
  simpa only [he] using small hκ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) h

theorem preparation (κ b : ℕ) :
    LinearOccupationOracle.accuracy κ b ≤
      20000*((κ:ℝ)+1)*((2:ℝ)^b)^2*tolerance κ := by
  rw [LinearOccupationRetained.accuracy_eq]
  have h₀ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=b)
  have h₁ : 1 ≤ ((2:ℝ)^b)^2 := one_le_pow₀ h₀
  have hp := positive_step κ
  have ht := tolerance_pos κ
  calc
    _ ≤ (3*tolerance κ) * ((4*4+1)*(160+16*(κ:ℝ)*2^b*2^b)+80+16*κ*2^b*2^b) := by
      gcongr
      · exact step_le κ
      · exact pi_le_four
    _ ≤ _ := by
      rw [mul_comm (3*tolerance κ),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ ht.le
      linarith [show 0 ≤ (κ:ℝ) * ((2:ℝ)^b)^2 by positivity]

theorem linear_power (κ : ℕ) :
    ((κ:ℝ)+1) * tolerance κ ≤ 2 * ((4:ℝ)/3)⁻¹ ^ κ := by
  have h (n : ℕ) : (n:ℝ)+1 ≤ 2 * ((3:ℝ)/2)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2) (n:=n)]
  refine (mul_le_mul_of_nonneg_right (h κ) (tolerance_pos _).le).trans ?_
  rw [mul_assoc,tolerance,← inv_pow,← mul_pow]
  norm_num

def slope (A c : ℝ) := (A + 12*c + log (2000000*4^6)) / log (4/3)

theorem exponential {A c L : ℝ} (hL : 1 ≤ L) (hr : 0 ≤ r)
    (h : r ≤ 4 * Real.exp (2*c*L)) (hk : slope A c * L ≤ (κ:ℝ)) :
    budget κ r ≤ exp (-A*L) := by
  have ht : 0 < log (4/3) := log_pos (by norm_num)
  have hs : (A+12*c+log (2000000*4^6))*L ≤ (κ:ℝ)*log (4/3) := by
    unfold slope at hk
    rw [div_mul_eq_mul_div] at hk
    exact (div_le_iff₀ ht).mp hk
  have hh : log (2000000*4^6) + (6:ℕ)*(2*c*L) ≤ -A*L + (κ:ℝ)*log (4/3) := by
    push_cast
    let z := log (2000000*4^6)
    have hz : 0 ≤ z := log_nonneg (by norm_num)
    change z + _ ≤ _
    calc
      _ ≤ z * L + 6*(2*c*L) := add_le_add (le_mul_of_one_le_right hz hL) le_rfl
      _ = -A*L + (A+12*c+z)*L := by ring
      _ ≤ _ := add_le_add le_rfl hs
  have he := exp_le_exp.mpr hh
  rw [exp_add,exp_add,exp_log (by positivity),exp_nat_mul,exp_nat_mul,
    exp_log (by norm_num)] at he
  unfold budget
  calc
    _ = 1000000 * (((κ:ℝ)+1)*tolerance κ)*r^6 := by ring
    _ ≤ 1000000*(2*((4:ℝ)/3)⁻¹^κ)*(4*exp (2*c*L))^6 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (linear_power κ) (by norm_num))
        (pow_le_pow_left₀ hr h 6) (by positivity) (by positivity)
    _ = (2000000 * 4^6 * exp (2*c*L)^6) / (4/3)^κ := by rw [inv_pow]; ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr he

end FourierSchur.CountBudget

end
end

-- Linear Occupation Array
section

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
      if z = y then branch i v else 0 := by
  apply (split (flat n b)).injective
  apply PiLp.ext
  intro j
  rw [split_promote,branch_at]
  by_cases h : z = y
  · rw [if_pos h,branch_at]
    simp [h,pack_eq]
  · rw [if_neg h,map_zero]
    simp [h,pack_eq]

theorem branch_error (e : Layout q b r) (i : Bits b) (y : Bits r) (c : Circuit (n+b))
    (v w : Space n) :
    ‖run (place (promote (flat n q) e) c) (branch (pack e y i) v) -
       branch (pack e y i) w‖ = ‖run c (branch i v) - branch i w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (split (promote (flat n q) e)).norm_map,map_sub,PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_eq_single y]
  · rw [PiLp.sub_apply,place_run,branch_split,branch_split,if_pos rfl,if_pos rfl]
  · intro z _ hz
    simp only [PiLp.sub_apply,place_run,branch_split,if_neg hz,map_zero,sub_zero,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  · exact fun h => False.elim (h (Finset.mem_univ y))

def low (hb : b ≤ q) : Fin b ↪ Fin q :=
  ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (@Fin.val q) h)⟩

theorem cut (hb : b ≤ q) (x : BitVec q) :
    (splitBits (BinaryQFT.localLayout (low hb)) (code x)).2 = code (x.setWidth b) := by
  funext i
  rw [splitBits_active,BinaryQFT.layout_active]
  change x.getLsbD i.val = (x.setWidth b).getLsbD i.val
  simp [i.isLt]

theorem gate (hκ : 2 ≤ κ) (hb : b ≤ q) (fit : Fits κ (2^q)) :
    ∃ t, t ≤ workspace κ+tableBits κ ∧ ∃ c : Circuit (2*κ+2*κ+t+q),
      c.length ≤ 2^b*perLabel κ ∧ ∀ u : BitVec q, u.toNat < 2^b →
      ‖run c (branch (code u) (ket (zeroBits (2*κ+2*κ+t)))) -
        branch (code u) (clean (2*κ+2*κ) t (signedFamily κ q (code u)))‖ ≤ accuracy κ b := by
  have hs := positive_step κ
  have hf : Fits κ (2^b) := by
    unfold Fits at *
    push_cast at *
    refine le_trans ?_ fit
    gcongr
    norm_num
  obtain ⟨t,ht,c,hc,h⟩ := basis κ b hκ hf
  let L := BinaryQFT.localLayout (low hb)
  refine ⟨t,ht,place (promote (flat _ _) L) c,by rw [place_length]; exact hc,?_⟩
  intro u hu
  have e : signedFamily κ q (code u) = signedFamily κ b (code (u.setWidth b)) := by
    unfold signedFamily
    rw [number_code,number_code,BitVec.toNat_setWidth,Nat.mod_eq_of_lt hu]
  have hj : code u = pack L ((splitBits L (code u)).1) (code (u.setWidth b)) := by
    rw [← cut hb]
    exact ((splitBits L).symm_apply_apply _).symm
  rw [e,hj,branch_error]
  exact h _

abbrev Labels (m : ℕ) := Fin m → BitVec (bits m)
abbrev States (m κ : ℕ) := Fin m → BitVec (2*κ+2*κ)
def valid (x : Labels m) : Prop := (∑ i, (x i).toNat) ≤ m
def sorted (x : Labels m) : Labels m := x ∘ Tuple.sort x
def target (κ : ℕ) (x : Labels m) (i : Fin m) := signedFamily κ (bits m) (code (x i))
def cost (m κ : ℕ) := (bits m+1)*(8*m)*perLabel κ
def scratch (m κ : ℕ) := m * (workspace κ+tableBits κ)
def error (m κ : ℕ) := ∑ i : Fin m, accuracy κ (localBits i)

theorem sorted_bound (x : Labels m) (hx : valid x) (i : Fin m) :
    (sorted x i).toNat < 2^localBits i := by
  have h : Monotone (fun i => (sorted x i).toNat) := by
    intro i j hij
    exact (Tuple.monotone_sort x) hij
  have hd : (∑ i, (sorted x i).toNat) ≤ m :=
    (Equiv.sum_comp (Tuple.sort x) (fun i => (x i).toNat)).le.trans hx
  exact fits _ h hd i

theorem prepare (hm : 0 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    ∃ T, T ≤ scratch m κ ∧
      ∃ D : Circuit (width (States m κ)+T+width (Labels m)),
        D.length ≤ cost m κ ∧ ∀ x : Labels m, valid x →
        ‖run D (branch (code (sorted x)) (ket (zeroBits (width (States m κ)+T)))) -
          branch (code (sorted x))
            (clean (width (States m κ)) T (GridTensor.tensor (target κ (sorted x))))‖ ≤
          error m κ := by
  choose t ht c hc h using fun i : Fin m => gate hκ (local_le i) fit
  obtain ⟨T,hT,D,hD,he⟩ := GridTensor.parallel t c
    (fun x : {x : Labels m // valid x} => target κ (sorted x.val))
    (fun x => sorted x.val) (fun i => accuracy κ (localBits i))
    (fun i x => h i _ (sorted_bound _ x.property i))
    (fun _ _ => contractive _ _ hκ _)
  refine ⟨T,hT.trans ?_,D,hD.trans ?_,fun x hx => he ⟨x,hx⟩⟩
  · refine (Finset.sum_le_sum (fun i _ => ht i)).trans ?_
    simp [scratch]
  · refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (budget_pos hm)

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
    split L (sector L r v) j = if j = r then v else 0 := by
  change split _ ((split _).symm (PiLp.single 2 r v)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  by_cases h : j = r <;> simp [h]

theorem sector_ket (L : Layout N d k) (r : Bits k) (x : Bits d) :
    sector L r (ket x) = ket (pack L r x) := by
  apply (split L).injective
  apply PiLp.ext
  intro j
  rw [sector_at,split_ket]

theorem sector_run (L : Layout N d k) (r : Bits k) (c : Circuit d) (v : Space d) :
    run (place L c) (sector L r v) = sector L r (run c v) := by
  apply (split L).injective
  apply PiLp.ext
  intro j
  rw [place_run,sector_at,sector_at]
  split_ifs <;> simp

theorem sector_norm (L : Layout N d k) (s : X → Bits k) (hs : Function.Injective s)
    (S : Finset X) (w : X → Space d) :
    ‖∑ i ∈ S, sector L (s i) (w i)‖^2 = ∑ i ∈ S, ‖w i‖^2 := by
  rw [← (split L).norm_map,map_sum,PiLp.norm_sq_eq_of_L2]
  have hu (j : Bits k) :
      ‖(∑ i ∈ S, split L (sector L (s i) (w i))) j‖^2 =
        ∑ i ∈ S, if j = s i then ‖w i‖^2 else 0 := by
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simp only [sector_at]
    by_cases h : ∃ i ∈ S, j = s i
    · obtain ⟨i,hi,rfl⟩ := h
      rw [Finset.sum_eq_single i,Finset.sum_eq_single i,if_pos rfl,if_pos rfl]
      · exact fun z _ hn => if_neg (hs.ne hn.symm)
      · exact fun hn => (hn hi).elim
      · exact fun z _ hn => if_neg (hs.ne hn.symm)
      · exact fun hn => (hn hi).elim
    push Not at h
    rw [Finset.sum_eq_zero (fun i hi => if_neg (h i hi)),
      Finset.sum_eq_zero (fun i hi => if_neg (h i hi))]
    simp
  simp_rw [hu]
  rw [Finset.sum_comm]
  simp

theorem sector_bound (L : Layout N d k) (s : X → Bits k) (hs : Function.Injective s)
    (S : Finset X) (w : X → Space d) (α : X → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i ∈ S, ‖w i‖ ≤ δ) :
    ‖∑ i ∈ S, sector L (s i) (α i • w i)‖ ≤ δ * Real.sqrt (∑ i ∈ S, ‖α i‖^2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [sector_norm L s hs,mul_pow,Real.sq_sqrt (by positivity),mul_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h i hi) _) (sq_nonneg _)

def layout (n b t u : ℕ) : Layout (n+(t+u)+b) (n+b+t+u) 0 :=
  promote (promote
    (promote (nest (flat (n+(t+u)) b) (flat n (t+u))) (turn (flat (t+u) b))) (flat t u))
    (Equiv.sumEmpty _ _)

theorem pack_layout (r : Bits 0) (x : Bits n) (i : Bits b) (z : Bits t) (w : Bits u) :
    pack (layout n b t u) r (pack (flat (n+b+t) u) w
      (pack (flat (n+b) t) z (pack (flat n b) i x))) =
      pack (flat (n+(t+u)) b) i (pack (flat n (t+u)) (pack (flat t u) w z) x) := by
  have he : pack (Equiv.sumEmpty (Fin u) (Fin 0)) r w = w := by
    funext j
    exact pack_left (Equiv.sumEmpty _ _) r w j
  rw [layout,pack_promote,he,pack_promote,pack_promote,pack_turn,pack_nest]

theorem branch_pack (i j : Bits b) (v : Space n) (x : Bits n) :
    branch i v (pack (flat n b) j x) = if j = i then v x else 0 := by
  rw [← split_pack,branch_at]
  split_ifs <;> rfl

def src (t u : ℕ) (i : Bits b) (v : Space n) : Space (n+b+t+u) :=
  clean (n+b+t) u (clean (n+b) t (branch i v))

theorem source_split (r : Bits 0) (i : Bits b) (v : Space n) :
    split (layout n b t u) (branch i (clean n (t+u) v)) r = src t u i v := by
  apply PiLp.ext
  intro a
  obtain ⟨w,a',rfl⟩ := pack_surj (flat (n+b+t) u) a
  obtain ⟨z,a'',rfl⟩ := pack_surj (flat (n+b) t) a'
  obtain ⟨j,x,rfl⟩ := pack_surj (flat n b) a''
  rw [split_pack,pack_layout,branch_pack,clean_at,src,clean_at,clean_at,branch_pack]
  have he : pack (flat t u) w z = zeros (t+u) ↔ w = zeros u ∧ z = zeros t := by
    rw [← pack_zero (flat t u),pack_eq]
  simp only [he]
  split_ifs <;> simp_all

theorem conjugate (L : Layout (n+b+t+u) d k) (s : X → Bits k) (hs : Function.Injective s)
    (S : Finset X) (i : X → Bits b) (v : X → Space n) (α : X → ℂ)
    (C : Circuit (n+b+t+u)) (D : Circuit d) (a z : X → Space d)
    (hc : ∀ x, run C (src t u (i x) (ket (zeros n))) = sector L (s x) (a x))
    (hv : ∀ x, run C (src t u (i x) (v x)) = sector L (s x) (z x))
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ x ∈ S, ‖run D (a x)-z x‖ ≤ δ) :
    ‖run (C ++ place L D ++ dagger C) (∑ x ∈ S, α x • src t u (i x) (ket (zeros n))) -
      ∑ x ∈ S, α x • src t u (i x) (v x)‖ ≤ δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  rw [run_append,run_dagger,← (run C).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,run_append]
  simp only [map_sum,map_smul,hc,hv,sector_run]
  rw [← Finset.sum_sub_distrib]
  have h := sector_bound L s hs S (fun x => run D (a x)-z x) α hδ hd
  simpa only [map_smul,map_sub,smul_sub] using h

theorem transfer (c : Circuit (n+b+t+u)) (S : Finset X) (i : X → Bits b) (v : X → Space n)
    (α : X → ℂ) {δ : ℝ}
    (h : ‖run c (∑ x ∈ S, α x • src t u (i x) (ket (zeros n))) -
      ∑ x ∈ S, α x • src t u (i x) (v x)‖ ≤ δ) :
    ‖run (place (layout n b t u) c)
      (∑ x ∈ S, α x • branch (i x) (ket (zeros (n+(t+u))))) -
      ∑ x ∈ S, α x • branch (i x) (clean n (t+u) (v x))‖ ≤ δ := by
  let e := layout n b t u
  apply (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mp
  rw [← (split e).norm_map,map_sub,PiLp.norm_sq_eq_of_L2,Fintype.sum_unique,
    PiLp.sub_apply,place_run,← clean_zero n (t+u)]
  simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,e,source_split]
  simp only [map_sum,map_smul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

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

theorem key_injective (κ u : ℕ) : Function.Injective (key (m:=m) κ u) := by
  intro x y he
  unfold key at he
  have h := (pack_eq _ _ _ _ _).mp ((pack_eq _ _ _ _ _).mp he).2
  exact congrArg Prod.fst (show metadata x = metadata y from Encoding.inj h.2)

theorem code_zero (t : ℕ) : code (0 : BitVec t) = zeros t := by
  funext i
  change (0 : BitVec t).getLsbD i.val = false
  simp

theorem basis_after (x : Labels m) (y : States m κ) :
    sector (wires m κ t u) (key κ u x)
      (branch (code (LinearOccupationParallel.sorted x))
        (clean (N m κ) t (ket (code (y ∘ Tuple.sort x))))) =
      PhysicalRouting.after (code (sortedData t (y,x))) (P m κ) u := by
  rw [clean_ket,branch_ket,sector_ket,wires,key,pack_nest,pack_nest,pack_turn]
  change ket _ = ket (join (join (zeros (P m κ))
    (code ((((y ∘ Tuple.sort x),(0 : BitVec t)),LinearOccupationParallel.sorted x),
      metadata x))) (zeros u))
  rw [code_pack _ (metadata x),code_pack _ (LinearOccupationParallel.sorted x),
    code_pack _ (0 : BitVec t),code_zero]
  rfl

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
    v = ∑ y : States m κ, v (code (σ y)) • ket (code (σ y)) := by
  apply PiLp.ext
  intro w
  obtain ⟨y,hy⟩ := (σ.trans (payload m κ)).surjective w
  change code (σ y) = w at hy
  subst w
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single y]
  · simp [ket]
  · intro z _ hz
    have hn : code (σ y) ≠ code (σ z) := fun h => hz (σ.injective (Encoding.inj h.symm))
    simp [ket,hn]
  · simp

def reindex (x : Labels m) (κ : ℕ) : Equiv.Perm (States m κ) :=
  Equiv.arrowCongr (Tuple.sort x).symm (Equiv.refl _)

theorem probability (x : Labels m) (y : States m κ) :
    GridTensor.tensor (target κ (LinearOccupationParallel.sorted x)) (code (reindex x κ y)) =
    GridTensor.tensor (target κ x) (code y) := by
  rw [GridTensor.tensor_code,GridTensor.tensor_code]
  exact Equiv.prod_comp (Tuple.sort x) (fun i => target κ x i (code (y i)))

def blank (m κ : ℕ) : States m κ := fun _ => 0

theorem empty (m κ : ℕ) : code (blank m κ) = zeros (N m κ) := by
  apply (GridTensorCore.read (GridTensor.array (Fin m) (planeBits κ))).injective
  rw [GridTensor.read_code]
  funext i
  exact code_zero _

def Action (C : Circuit (K m κ t u)) : Prop :=
  ∀ x : Labels m, ∀ y : States m κ,
    run C (src (T m κ t) u (code x) (ket (code y))) =
      sector (wires m κ t u) (key κ u x)
        (branch (code (LinearOccupationParallel.sorted x))
          (clean (N m κ) t (ket (code (reindex x κ y)))))

def sortCost (m κ t : ℕ) := LinearOccupationSort.cost m (bits m) (planeBits κ) t

theorem compile (hm : 0 < m) (κ t : ℕ) :
    ∃ u, u ≤ sortCost m κ t ∧ ∃ C : Circuit (K m κ t u),
      C.length ≤ sortCost m κ t ∧ Action C := by
  obtain ⟨u,hu,C,hC,_,h⟩ := physical_pos hm (bits m) (planeBits κ) t
  refine ⟨u,hu,C,hC,?_⟩
  intro x y
  have e := (h Unit (fun _ => (y,x)) (fun _ => 1)).1
  simp only [Fintype.sum_unique,one_smul] at e
  rw [src,branch_ket,clean_ket,clean_ket]
  refine Eq.trans ?_ (basis_after x y).symm
  rw [PhysicalRouting.before,code_pack y x] at e
  exact e

variable {C : Circuit (K m κ t u)}

theorem start (h : Action C) (x : Labels m) :
    run C (src (T m κ t) u (code x) (ket (zeros (N m κ)))) =
      sector (wires m κ t u) (key κ u x)
        (branch (code (LinearOccupationParallel.sorted x)) (ket (zeros (N m κ+t)))) := by
  have e := h x (blank m κ)
  rw [show reindex x κ (blank m κ) = blank m κ from rfl,
    empty,LinearOccupationRetained.clean_zero] at e
  exact e

theorem finish (h : Action C) (x : Labels m) :
    run C (src (T m κ t) u (code x) (GridTensor.tensor (target κ x))) =
      sector (wires m κ t u) (key κ u x)
        (branch (code (LinearOccupationParallel.sorted x))
          (clean (N m κ) t (GridTensor.tensor (target κ (LinearOccupationParallel.sorted x))))) := by
  rw [expansion (GridTensor.tensor (target κ x)) (Equiv.refl _),
    expansion (GridTensor.tensor (target κ (LinearOccupationParallel.sorted x))) (reindex x κ)]
  simp only [src,map_sum,map_smul,Equiv.refl_apply,probability]
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (fun w => GridTensor.tensor (target κ x) (code y) • w) (h x y)

def cost (m κ : ℕ) :=
  T m κ (scratch m κ) + 2*sortCost m κ (scratch m κ)+LinearOccupationParallel.cost m κ

theorem sort_mono (m κ : ℕ) {t v : ℕ} (h : t ≤ v) : sortCost m κ t ≤ sortCost m κ v := by
  unfold sortCost LinearOccupationSort.cost Target
  simp only [width_product,width_bitvec]
  gcongr

theorem scratch_mono (m κ : ℕ) {t v : ℕ} (h : t ≤ v) : T m κ t ≤ T m κ v := by
  unfold T A
  gcongr

theorem prepare_pos (hm : 0 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ cost m κ ∧ ∃ G : Circuit (N m κ+t+B m), G.length ≤ cost m κ ∧
      ∀ α : Labels m → ℂ, ‖run G
        (∑ x ∈ S, α x • branch (code x) (ket (zeros (N m κ+t)))) -
        ∑ x ∈ S, α x • branch (code x) (clean (N m κ) t (GridTensor.tensor (target κ x)))‖ ≤
          error m κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by
  obtain ⟨t,ht,D,hD,h⟩ := LinearOccupationParallel.prepare hm hκ fit
  obtain ⟨u,hu,C,hC,e⟩ := compile hm κ t
  let L := wires m κ t u
  let F := C ++ place L D ++ dagger C
  have hw := scratch_mono m κ ht
  have hr := sort_mono m κ ht
  refine ⟨T m κ t + u,?_,place (LinearOccupationTransport.layout (N m κ) (B m) _ _) F,?_,?_⟩
  · unfold cost
    omega
  · unfold F
    rw [place_length,List.length_append,List.length_append,place_length,dagger_cost]
    unfold cost
    omega
  intro α
  apply LinearOccupationTransport.transfer
  have hd : 0 ≤ error m κ :=
    Finset.sum_nonneg fun _ _ => LinearOccupationOracle.accuracy_nonneg _ _
  exact conjugate L (key κ u) (key_injective κ u) S code
    (fun x => GridTensor.tensor (target κ x)) α C D _ _ (start e) (finish e) hd
    (fun x hx => h x (hv x hx))

theorem prepare (hm : 1 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m))
    (S : Finset (Labels m)) (hv : ∀ x ∈ S, valid x) :
    ∃ t, t ≤ cost m κ ∧ ∃ G : Circuit (N m κ+t+B m), G.length ≤ cost m κ ∧
      ∀ α : Labels m → ℂ, ‖run G
        (∑ x ∈ S, α x • branch (code x) (ket (zeros (N m κ+t)))) -
        ∑ x ∈ S, α x • branch (code x) (clean (N m κ) t (GridTensor.tensor (target κ x)))‖ ≤
          error m κ * Real.sqrt (∑ x ∈ S, ‖α x‖^2) :=
  prepare_pos (by omega : 0 < m) hκ fit S hv

theorem prepare_zero (κ : ℕ) (S : Finset (Labels 0)) :
    ∃ G : Circuit (N 0 κ+0+B 0), G.length = 0 ∧ ∀ α : Labels 0 → ℂ,
      run G (∑ x ∈ S, α x • branch (code x) (ket (zeros (N 0 κ+0)))) =
        ∑ x ∈ S, α x • branch (code x) (clean (N 0 κ) 0 (GridTensor.tensor (target κ x))) := by
  refine ⟨[],rfl,fun α => ?_⟩
  have he (x : Labels 0) :
      GridTensor.tensor (target κ x) = ket (zeros (N 0 κ)) := by
    have h : target κ x = fun _ => ExactThree.ket (ExactThree.zeroBits (planeBits κ)) :=
      funext fun i => Fin.elim0 i
    rw [h]
    exact GridTensor.state_zero (GridTensor.array (Fin 0) (planeBits κ))
  change (∑ x ∈ S, α x • branch (code x) (ket (zeros (N 0 κ+0)))) = _
  simp only [he,LinearOccupationRetained.clean_zero]

theorem reference {X : Type} {N n a : ℕ} (S : Finset X)
    (f g : (X → ℂ) → Space n) (c : Circuit n) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ α, ‖run c (f α)-g α‖ ≤ δ * Real.sqrt (∑ i ∈ S, ‖α i‖^2))
    (e : Layout N n a) (A : Bits a → X → ℂ) :
    ‖run (place e c) ((split e).symm (WithLp.toLp 2 (fun j => f (A j)))) -
      (split e).symm (WithLp.toLp 2 (fun j => g (A j)))‖ ≤
      δ * Real.sqrt (∑ j, ∑ i ∈ S, ‖A j i‖^2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split e).norm_map,map_sub,PiLp.norm_sq_eq_of_L2,mul_pow,
    Real.sq_sqrt (by positivity),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [PiLp.sub_apply,place_run,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h (A j)) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at ht
  exact ht

theorem reverse {n : ℕ} (c : Circuit n) (f g : Space n) :
    ‖run (dagger c) g - f‖ = ‖run c f - g‖ := by
  rw [run_dagger,← (run c).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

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
    sortBill m (4*q+5) (4*n+5) q n ≤ m*comparisons b n := by
  have hc : Nat.clog 2 (m+1) ≤ b :=
    (Nat.clog_mono_right 2 (show m+1 ≤ 2*m by omega)).trans hb
  have hl : Nat.clog 2 m ≤ b := (Nat.clog_mono_right 2 (show m ≤ m+1 by omega)).trans hc
  have hw : StableRouting.count m ≤ 2*m := by
    by_cases hm' : 1 < m
    · exact (Primitives.width_clog_lt m hm').le
    have h : m = 1 := by omega
    subst m
    rw [StableRouting.count,Nat.clog_one_right]
    exact (by decide : 1 ≤ 2*1)
  have hk : (StableRouting.network m).cost ≤ 2*m*b^2 := by
    by_cases hm' : 1 < m
    · exact (Primitives.sorting_network (α:=ℕ) m hm').1.trans (by gcongr)
    have h : m = 1 := by omega
    subst m
    have h₀ (k : ℕ) (hk : k = 0) : (Primitives.sorter k).cost = 0 := by
      subst k
      rfl
    exact (h₀ _ (Nat.clog_one_right 2)).le.trans (Nat.zero_le _)
  unfold sortBill comparisons
  calc
    _ ≤ 2*m*4 + (2*m*b^2) * (5*((2*1+(2*(4*b+5)+(2*(4*b+5)+(4*n+5)+2)+2)+2)
        +(1+(b+(b+n)))*3)) := by gcongr
    _ = _ := by ring

def fee (κ : ℕ) :=
  let n := planeBits κ
  let b := κ + 1
  let z := n + (workspace κ + tableBits κ) + b + (b + b)
  z + 2*(192*(comparisons b n + 2 + comparisons b n) + (n+b) + z) + (b+1)*8*perLabel κ

theorem cost_le_pos {m κ : ℕ} (hm : 0 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    cost m κ ≤ m * fee κ := by
  have hb := (scale_bound κ (bits m) hκ fit).2
  have hc : Nat.clog 2 (m+1) ≤ κ+1 :=
    (Nat.clog_mono_right 2 (show m+1 ≤ 2*m by omega)).trans hb
  have hf : front m (bits m) (planeBits κ) ≤ m*comparisons (κ+1) (planeBits κ) :=
    cmp_le hm hb hb _
  have hd : back m (planeBits κ) ≤ m*comparisons (κ+1) (planeBits κ) :=
    cmp_le hm hb hc _
  let b := κ+1
  let n := planeBits κ
  let z := m*n+scratch m κ+m*b+(m*b+m*b)
  have ht : T m κ (scratch m κ) ≤ z := by
    unfold T A N B R States Labels z
    simp only [width_function,Fintype.card_fin,width_product,width_bitvec]
    change m*n + scratch m κ + m*bits m + (m*bits m+m*Nat.clog 2 (m+1)) ≤ _
    exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hb))
      (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ hc))
  have hp : P m κ ≤ m*n+m*b := by
    unfold P N B States Labels
    simp only [width_function,Fintype.card_fin,width_bitvec]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hb)
  have hh : 2 ≤ m*2 := by omega
  have hs : sortCost m κ (scratch m κ) ≤
      192*(m*comparisons b n+m*2+m*comparisons b n)+(m*n+m*b)+z :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 192
      (Nat.add_le_add (Nat.add_le_add hf hh) hd)) hp) ht
  have hG : LinearOccupationParallel.cost m κ ≤ (b+1)*(8*m)*perLabel κ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hb 1))
  refine (Nat.add_le_add (Nat.add_le_add ht (Nat.mul_le_mul_left 2 hs)) hG).trans ?_
  unfold fee z b n scratch
  dsimp only
  exact le_of_eq (by ring)

theorem error_le_pos {m : ℕ} (hm : 0 < m) (κ : ℕ) :
    error m κ ≤ (m:ℝ)*step κ*((4*Real.pi+1)*(160+16*κ*(4*m)*(4*m))+80+16*κ*(4*m)*(4*m)) := by
  have hp := positive_step κ
  rw [mul_assoc (m:ℝ)]
  unfold error
  have he (i : Fin m) : (2:ℝ)^localBits i ≤ 4*m := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (local_le i)).trans (bits_upper_pos hm)
  calc
    _ ≤ ∑ _i : Fin m, step κ*((4*Real.pi+1)*(160+16*κ*(4*m)*(4*m))+80+16*κ*(4*m)*(4*m)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [LinearOccupationRetained.accuracy_eq]
      have hi := he i
      gcongr
    _ = _ := by simp

open LinearOccupationRetained (Growth const_growth var_growth add_growth mul_growth
  pow_growth workspace_growth table_growth cost_growth)

theorem plane_growth : Growth planeBits 1 := by
  have h := mul_growth (const_growth 2) var_growth
  exact add_growth h h

theorem comparisons_growth :
    Growth (fun κ => comparisons (κ+1) (planeBits κ)) 3 := by
  have hb : Growth (fun k => k+1) 1 := add_growth var_growth (const_growth 1)
  have h₁ := add_growth (mul_growth (const_growth 4) hb) (const_growth 5)
  have h₂ := add_growth (mul_growth (const_growth 4) plane_growth) (const_growth 5)
  have h₃ := add_growth (add_growth (mul_growth (const_growth 2) h₁) h₂)
    (const_growth 2)
  have h₄ := add_growth (add_growth (mul_growth (const_growth 2) h₁) h₃)
    (const_growth 2)
  have hc := add_growth (add_growth (const_growth (2*1)) h₄) (const_growth 2)
  have hd := mul_growth (add_growth (const_growth 1)
    (add_growth hb (add_growth hb plane_growth))) (const_growth 3)
  exact add_growth (const_growth 8) (mul_growth
    (mul_growth (const_growth 2) (pow_growth hb 2))
    (mul_growth (const_growth 5) (add_growth hc hd)))

theorem fee_growth : Growth fee 22 := by
  have h := comparisons_growth
  have b := add_growth var_growth (const_growth 1)
  have z := add_growth (add_growth (add_growth plane_growth
    (add_growth workspace_growth table_growth)) b) (add_growth b b)
  have hc := mul_growth (const_growth 192) (add_growth (add_growth h (const_growth 2)) h)
  have hr := mul_growth (const_growth 2)
    (add_growth (add_growth hc (add_growth plane_growth b)) z)
  have ht := mul_growth (mul_growth (add_growth b (const_growth 1))
    (const_growth 8)) cost_growth
  exact add_growth (add_growth z hr) ht

theorem gate_bound_pos {m κ : ℕ} (hm : 0 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    cost m κ ≤ m*(fee 1 * (κ+1)^22) :=
  (cost_le_pos hm hκ fit).trans (Nat.mul_le_mul_left m (fee_growth.le κ))

theorem cost_le {m κ : ℕ} (hm : 1 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    cost m κ ≤ m * fee κ :=
  cost_le_pos (by omega : 0 < m) hκ fit

theorem error_le {m : ℕ} (hm : 1 < m) (κ : ℕ) :
    error m κ ≤ (m:ℝ)*step κ*((4*Real.pi+1)*(160+16*κ*(4*m)*(4*m))+80+16*κ*(4*m)*(4*m)) :=
  error_le_pos (by omega : 0 < m) κ

theorem gate_bound {m κ : ℕ} (hm : 1 < m) (hκ : 2 ≤ κ) (fit : Fits κ (2^bits m)) :
    cost m κ ≤ m*(fee 1 * (κ+1)^22) :=
  gate_bound_pos (by omega : 0 < m) hκ fit

end FourierSchur.LinearOccupationArray

end
end

-- Init Convert
section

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
    From (fun i => Raw.mk (code (x i))) (fun i => Raw.mk (code (y i))) s := by
  obtain ⟨f,⟨n,hn,p,hp⟩,hf⟩ := h
  refine ⟨fun x => Raw.mk (p.eval x.val),⟨n,hn,p,fun _ => rfl⟩,fun i => ?_⟩
  exact congrArg Raw.mk ((hp (x i)).trans (congrArg code (hf i)))

theorem combine {u : X → A} {x : X → Bits a} {y : X → Bits b}
    (h : From u (fun i => Raw.mk (x i)) s) (g : From u (fun i => Raw.mk (y i)) t) :
    From u (fun i => Raw.mk (join (x i) (y i))) (s+t) :=
  (h.pair g).map (Fisher.raw_join a b)

theorem discard {u : X → A} {x : X → Bits a} {y : X → Bits b}
    (h : From u (fun i => Raw.mk (join (x i) (y i))) s) :
    From u (fun i => Raw.mk (y i)) s := by
  have hc : HasCost (fun r : Raw (a+b) => Raw.mk (r.val ∘ right a b)) 0 :=
    HasCost.rewire (right a b) (fun _ => rfl)
  refine from_congr (h.map hc) ?_
  exact fun i => congrArg Raw.mk (funext fun j => join_right (x i) (y i) j)

def frame (z : Index M) : FrameKey M 1 := ⟨z.1,(fun _ => 0),z.2⟩

def full (z : Index M) := CosetPad.perm (Nat.le_of_lt_succ z.1.isLt) z.2

def src (z : Index M) := Raw.mk ((FourierCode.code M).input z)

def dst (z : Index M) := Raw.mk (code (data z))

theorem length_from (M : ℕ) :
    From (@src M) (fun i => Raw.mk (code i.1)) 0 := by
  let ix := fun j : Fin (bits (M+1)) => finProdFinEquiv ((0:Fin (M*4+1)),j)
  have hc : HasCost (fun r : Raw (FourierCode.code M).wires => Raw.mk (r.val ∘ ix)) 0 :=
    HasCost.rewire ix (fun _ => rfl)
  refine ⟨_,hc,?_⟩
  intro z
  apply congrArg Raw.mk
  funext j
  rw [LabelConversion.code_fin]
  exact FourierCode.at_bit (entries z) 0 j (ix j) (by
    change j.val + bits (M+1)*0 = _
    simp)

theorem translate {u : Index M → A} {F G : FrameKey M 1 → GateBounds.Images M}
    (h : From (port F) (port G) (frameCost M))
    (hk : From u (fun i => Raw.mk (code i.1)) 0)
    (hx : From u (fun i => Raw.mk ((FourierCode.code M).input (F (frame i)))) s) :
    From u (fun i => Raw.mk ((FourierCode.code M).input (G (frame i)))) (2+s+frameCost M) := by
  have ht := raw (h.restrict frame)
  simp only [port_code] at ht
  have hw := combine hk (combine (from_const u
    (Raw.mk (code (fun _ : Fin M => (0:Fin (1+M)))))) hx)
  rw [zero_add] at hw
  exact discard (discard (hw.trans ht))

theorem forward (M : ℕ) :
    From (@src M) dst (2+0+frameCost M+CosetCode.m M*2) := by
  have h := translate (expand_port M 1) (length_from M) (From.self (@src M))
  have ht := h.trans ((CosetFrame.backward M).restrict full)
  have hc := combine (length_from M) ht
  rw [zero_add] at hc
  refine from_congr hc ?_
  intro z
  rw [dst,data,GridFlagAux.code_pair]
  rfl

theorem backward (M : ℕ) :
    From (@dst M) src (2+(FourierCode.code M).wires*2+frameCost M) := by
  have hd := From.self (@data M)
  have hx := (raw hd.snd).trans ((CosetFrame.forward M).restrict full)
  rw [zero_add] at hx
  exact translate (reduce_port M 1) (raw hd.fst) hx

def budget (M : ℕ) := 30000 * M * (Nat.clog 2 (M+1) + 1)

theorem convert (M : ℕ) (hm : 2 ≤ M) :
    Reach (fun z : Index M => ket ((FourierCode.code M).input z))
      (fun z => ket (code (data z))) (budget M) := by
  refine (Reach.of_from (forward M) (backward M)).mono ?_
  change 192*((2+0+frameCost M+CosetCode.m M*2) +
    (2+(FourierCode.code M).wires*2+frameCost M)) +
    3*((FourierCode.code M).wires + (bits (M+1)+CosetCode.m M)) ≤
      30000*M*(bits (M+1)+1)
  have hp : frameCost M ≤ 5*M*(4*bits (M+1)+9+5*bits (M+1)) :=
    Nat.mul_le_mul_right _ (show M*4+1 ≤ 5*M by omega)
  have ht := CosetFrame.target_width M
  have hs := CosetFrame.source_width M
  have hw : bits (M+1) ≤ M*bits (M+1) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith only [hm,hp,ht,hs,hw,Nat.zero_le (bits (M+1)),Nat.zero_le (M*bits (M+1))]

theorem bounded (M : ℕ) (hm : 2 ≤ M) :
    budget M ≤ 100000 * M * (Nat.clog 2 (M+1) + 1)^2 := by
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.le_self_pow (by decide) _)

end FourierSchur.InitConvert

end
end

-- Tensor Call Split
section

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

theorem tag_injective : Function.Injective (@tag l _) :=
  Encoding.inj.comp header_injective

def store (r : Key l) : Space n →ₗᵢ[ℂ] Space (width (Header l) + n) :=
  slot (turn (flat (width (Header l)) n)) (tag r)

theorem store_ket (r : Key l) (z : Bits n) :
    store r (ket z) = ket (join (code (header r)) z) := by
  rw [store,slot_ket,pack_turn]
  rfl

theorem norm_store (v : Key l → Space n) :
    ‖∑ r, store r (v r)‖^2 = ∑ r, ‖v r‖^2 := by
  rw [UniformDigit.pythagoras]
  · simp only [LinearIsometry.norm_map]
  intro i j hij
  let e := turn (flat (width (Header l)) n)
  rw [← (split e).inner_map_map,PiLp.inner_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  change ⟪split e (slot e (tag i) (v i)) k,split e (slot e (tag j) (v j)) k⟫_ℂ = _
  rw [slot_block,slot_block]
  by_cases hk : k = tag i
  · simp [hk,tag_injective.ne hij]
  simp [hk]

theorem encoded_sum (ha : 2 ≤ a) (x : VariableInput l a) :
    encoded ha x = ∑ r : Key l, store r (fixedSrc ha r.1 (block x r)) := by
  simp only [encoded,fixedSrc,map_sum,map_smul,store_ket]

variable [NeZero a]

def staged (x : VariableInput l a) :=
  ∑ r : Key l, store r (fixedDst r.1 (block x r))

def targetKet (x : SchurTrim.Label l a) :=
  ket (join (code (header (key x))) (code (SchurTrim.out (rowLabel x))))

theorem branch (x : VariableInput l a) (r : Key l) :
    store r (fixedDst r.1 (block x r)) = ∑ G : SSYT r.2.1 a,
      S r.1.val a (x.val r.1) ⟨r.2.1,G,r.2.2⟩ •
        targetKet (l:=l) ⟨r.1,r.2.1,G,r.2.2⟩ := by
  rw [fixedDst,Fintype.sum_sigma,Finset.sum_eq_single r.2.1]
  · rw [Fintype.sum_prod_type,map_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.sum_eq_single (Bypass.rowTableau r.2.1)]
    · rw [block,Bypass.retained,if_pos rfl,map_smul,store_ket]
      rfl
    · intro Q _ hq
      rw [block,Bypass.retained,if_neg hq,zero_smul]
    · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases y with ⟨G,Q⟩
    rw [block,Bypass.other _ _ _ _ ht,zero_smul]
  · simp

theorem staged_sum (x : VariableInput l a) :
    staged x = ∑ k : Fin (l+1), ∑ y : SchurLabel k.val a,
      S k.val a (x.val k) y • targetKet (l:=l) ⟨k,y⟩ := by
  rw [staged,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun P _ => branch x ⟨k,s,P⟩

end FourierSchur.TensorCall

end
end

-- Grid Cutoff Modes
section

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
      ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a (-m) t := by
  refine Eq.trans ?_ (swap_modes (fun m => phase m θ * a (-m) t))
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [phase,neg_mul,mul_neg]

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
        ‖iteratedDeriv p (f' i m) t‖ ≤ (P*(L:ℝ)^8)^(p+1)) := by
  let σ := fun m : ℤ => if ν < 0 then -m else m
  let b := fun i m => globalExt L P (f i m)
  let d := fun i t θ => signal (b i) t (if ν < 0 then -θ else θ)
  have hσ : ∀ m ∈ Finset.Icc (-1:ℤ) 1, σ m ∈ Finset.Icc (-1:ℤ) 1 := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    unfold σ
    split <;> omega
  refine ⟨d,fun i m => b i (σ m),?_,fun i m hm => global_smooth hP (hs i _ (hσ m hm)),?_,?_⟩
  · intro i t ht
    have he : signal (b i) t = c i t := (signal_extend hP (hs i) (hc i)).1 ht
    unfold d
    rw [he]
    split
    · rename_i h
      rw [abs_of_neg h,neg_mul,neg_neg]
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h)]
  · intro i t θ
    have he : ∀ θ, (signal (b i) t θ : ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * b i m t :=
      (signal_extend hP (hs i) (hc i)).2 t
    unfold d σ
    by_cases h : ν < 0
    · simp only [if_pos h,he,reflect_modes]
    simp only [if_neg h,he]
  · intro i m hm p hp t ht
    exact global_bound hL hp hP ht (hs i _ (hσ m hm)) (hb i _ (hσ m hm))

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
      Result L 1 (2*(p+8)+25) D H |ν| (linearGenerator l c ν) (linearSeed (g L) c' l) := by
  obtain ⟨c',f',he,hs',hc',hb'⟩ := normalize_modes hL (by linarith : 0 < P) ν c f hs hc hb
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hl' := hl.trans (pow_le_pow_right₀ h (show p ≤ p+8 by omega))
  have hP' : 1 ≤ P*(L:ℝ)^8 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ h)
  have hp' : P*(L:ℝ)^8 ≤ (L:ℝ)^(p+8) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  refine ⟨c',he,?_⟩
  apply (linear_expansion hL (abs_nonneg ν) hD hH hH' l hl' hP' hp' c' f' hs' hc' hb').congr
    (abs_nonneg ν)
  · intro t ht
    simp only [linearGenerator,he _ _ (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩)]
  · exact fun _ _ => rfl

end FourierSchur.GridCutoff

end
end
end

-- C Two High
section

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
    (fun L => CTwoFlow.step (CFour.width L) (precision L) (CTwoHigh.digits L)) := by
    have hr := lanes
    have hw := CTwoComplexity.digits
    have h := hr.mul (hr.mul (((const 2).mul hw).add (const 4)))
    have ht := (const 7500).mul (index.pow 2)
    exact (((kernel hr hw (const 0)).add (kernel hr hw ht)).add
      ((const 3).mul h)).add (const 2)

variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (K : Kernel ι (precision L)) (T : Data m ι (precision L))

theorem rounding (h : Stable (band T) L) (hs : Size m ι L) (p : Fin m → Bool)
    (i : Fin m) (a b : ι) :
    |val (guess K T p (digits L) a b i) - min 1 (max 0 ((center K T p i)⁻¹ a b/2))| ≤
      1/(scale L^2)^6 := by
  have hu := (solve K T p h hs i).1
  have he := K.finish_error (diag T i none) (corr K T p false i) (corr K T p true i)
    hu (digits L) a b
  refine he.trans ?_
  rw [one_div]
  refine (inv_le_inv₀ (by positivity) (by unfold scale; positivity)).mpr ?_
  unfold scale digits
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem correct (h : Stable (band T) L) (hs : Size m ι L) (p : Fin m → Bool)
    (i : Fin m) (a b : ι) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ho : |output (band T) p i a b - q| ≤ 1/((2:ℝ)^L)^20) :
    |val (guess K T p (digits L) a b i) - q| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by
  have hc := (solve K T p h hs i).2
  let r := (center K T p i)⁻¹ a b / 2
  have ht : 1/(scale L^2)^6 ≤ ((2:ℝ)^(12*L+1))⁻¹ := by
    rw [one_div]
    refine (inv_le_inv₀ (by unfold scale; positivity) (by positivity)).mpr ?_
    unfold scale
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith [hs.pos])
  have he := (rounding K T h hs p i a b).trans ht
  refine (abs_sub_le _ (min 1 (max 0 r)) _).trans ((add_le_add he ?_).trans (loss hs.pos))
  refine (clip hq hq').trans ?_
  exact (abs_sub_le _ (output (band T) p i a b) _).trans (add_le_add (hc a b) ho)

end FourierSchur.CTwoHigh

end
end

-- Refine Input Tick
section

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
    (h : ∀ b, From f (fun x => g x b) s) : From f g (2*s) := by
  unfold From at h
  choose a ha h' using h
  exact ⟨_,(HasCost.tabulate ha).mono (by simp),fun x => funext fun i => h' i x⟩

theorem cast_fin (n w : ℕ) :
    HasCost (fun i : Fin n => BitVec.ofNat w i.val) (w*2) := by
  have h : HasCost (fun i : Fin n => toBits i) 0 :=
    HasCost.rewire (fun i => i) (fun _ => rfl)
  have he : (fun i : Fin n => (toBits i).setWidth w) = fun i => BitVec.ofNat w i.val := by
    funext i
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,toBits_val,BitVec.toNat_ofNat]
  rw [← he]
  exact ((ElementaryBits.zero_extend _ w).comp h).mono (by omega)

theorem shifted {f : X → I} {i j : X → Fin n}
    (hN : 32*n ≤ 2^L) (hi : From f i 0) (hj : From f j 0) :
    From f (fun x => BitVec.ofNat (L+2) (n+(i x).val-(j x).val)) (oneTick L) := by
  have hv := hi.map (cast_fin _ (L+2))
  have hw := hj.map (cast_fin _ (L+2))
  have hx := (From.self f).map (HasCost.const _ (BitVec.ofNat (L+2) n))
  have ha := (hx.pair hv).map (BitArithmetic.add (L+2))
  have hs := (ha.pair hw).map (ElementaryBits.subtract (L+2))
  have he (x : X) :
      BitVec.ofNat (L+2) n + BitVec.ofNat (L+2) (i x).val - BitVec.ofNat (L+2) (j x).val =
      BitVec.ofNat (L+2) (n+(i x).val-(j x).val) := by
    rw [← BitVec.ofNat_add,BitVec.ofNat_sub_ofNat_of_le _ _ _ (by omega)]
    exact (j x).isLt.trans_le ((show n ≤ 2^L by omega).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [he] at hs
  exact hs.weaken (by unfold oneTick; omega)

theorem site_ticks (hN : 32*n ≤ 2^L) :
    From (fun l : Label n d => data l)
      (fun l i => tick n L ((sites l).pos i)) (n*(2*oneTick L)) := by
  apply From.tab
  intro i
  apply both
  intro b
  have x := ((From.self (fun l : Label n d => data l)).get i).fst
  cases b
  · have he (l : Label n d) : tick n L ((sites l).pos i) false =
        BitVec.ofNat (L+2) (n+(data l i).1.1.val-(data l i).1.2.val) := by
      change BitVec.ofNat _ ((n:ℤ)-((↑(data l i).1.2.val:ℤ) - (data l i).1.1.val)).toNat = _
      congr 1; omega
    simp only [he]
    exact shifted hN x.fst x.snd
  · have he (l : Label n d) : tick n L ((sites l).pos i) true =
        BitVec.ofNat (L+2) (n+(data l i).1.2.val-(data l i).1.1.val) := by
      change BitVec.ofNat _ ((n:ℤ)+((↑(data l i).1.2.val:ℤ) - (data l i).1.1.val)).toNat = _
      congr 1; omega
    simp only [he]
    exact shifted hN x.snd x.fst

theorem consecutive_ticks (n d L : ℕ) :
    From (fun l : Label n d => data l)
      (fun l i => tick n L ((consecutive l).pos i)) 2 :=
  (From.self (fun l : Label n d => data l)).map
    (HasCost.const _ (fun i : Fin n => tick n L i.val))

theorem sites_key (n d : ℕ) :
    From (fun l : Label n d => data l)
      (fun l => ((sites l).letter,(sites l).col)) 0 := by
  have h := From.self (fun l : Label n d => data l)
  exact (From.wires (z:=fun l => (sites l).letter) (fun i => (h.get i).snd)).pair
    (From.wires (z:=fun l => (sites l).col) (fun i => (h.get i).fst.snd))

theorem sorted_letters (l : Label n d) {h : ℕ} (K : Keys n h) :
    (sites l).letter ∘ order (sites l) K = (consecutive l).letter := by
  let σ := ((order (sites l) K).trans (SchurCode.rowMajor l.1)).trans (Tableaux.enumerate l.1)
  let f := l.2.val ∘ (Tableaux.enumerate l.1).symm
  have he : (sites l).letter ∘ order (sites l) K = f ∘ σ := by
    funext i
    simp only [f,σ,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  have hm : Monotone ((sites l).letter ∘ order (sites l) K) := by
    intro i j hij
    exact (Prod.Lex.toLex_le_toLex'.mp ((priority_mono (sites l) K).monotone hij)).1
  rw [he] at hm ⊢
  exact Tuple.unique_monotone (f:=f) (σ:=σ) hm (Tuple.monotone_sort f)

end FourierSchur.RefineInput

end
end

-- C Build Sum
section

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
    BitVec.ofInt k (∑ i ∈ S, x i) = ∑ i ∈ S, BitVec.ofInt k (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [sum_insert ha,sum_insert ha,BitVec.ofInt_add,ih]

theorem modular {α : Type} [Fintype α] {k : ℕ} (x y : α → W k)
    (h : |∑ i, (val (x i) - val (y i))| ≤ 4*2^k) :
    val (∑ i, (x i - y i)) = ∑ i, (val (x i) - val (y i)) := by
  let z := fun i => (x i).toInt + -(y i).toInt
  have he : ((∑ i, z i : ℤ):ℝ)/2^k = ∑ i, (val (x i) - val (y i)) := by
    simp only [Int.cast_sum,sum_div,z,Int.cast_add,Int.cast_neg,add_div,neg_div,val,sub_eq_add_neg]
  rw [← he] at h ⊢
  rw [← val_int h,code_sum]
  simp [z,BitVec.ofInt_add,BitVec.ofInt_neg,sub_eq_add_neg]

theorem count (h : 32 ≤ size L) :
    (Fintype.card (Bool × Code L) : ℝ) ≤ size L ^ 2 := by
  have ha : (L:ℝ)+1 ≤ size L := by
    unfold size
    exact_mod_cast (show L+1 ≤ 2^L from Nat.lt_two_pow_self)
  simp [Code]
  nlinarith

theorem loss (h : 32 ≤ size L) :
    (Fintype.card (Bool × Code L) : ℝ) * (((2:ℝ)^(2000*L^2))⁻¹ + ((2:ℝ)^(2000*L^2))⁻¹) ≤
      ((2:ℝ)^(1000*L^2))⁻¹ := by
  have hp := L_pos h
  refine (mul_le_mul_of_nonneg_right (count h) (by positivity)).trans ?_
  rw [← two_mul,← mul_assoc,← one_div,← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity),one_mul]
  unfold size
  rw [← pow_mul,← pow_succ,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

theorem aggregated (A : Sites m L) (i : Fin m) (c : Bool) (x y : Bool × Code L → Word L)
    (hx : ∀ t, |val (x t) - CFourLog.evaluate A i (scale L c) t| ≤ ((2:ℝ)^(2000*L^2))⁻¹)
    (hy : ∀ t, |val (y t) - CFourLog.evaluate A i 0 t| ≤ ((2:ℝ)^(2000*L^2))⁻¹) :
    |val (∑ t, (x t - y t)) - logSum A i (scale L c)| ≤ ((2:ℝ)^(1000*L^2))⁻¹ := by
  have H : |(∑ t, (val (x t) - val (y t))) - logSum A i (scale L c)| ≤
      ((2:ℝ)^(1000*L^2))⁻¹ := by
    rw [← CFourLog.grouped,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (loss A.large))
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro t _
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (hx t) (hy t))
  rw [modular]
  · exact H
  have h₁ := CFourExponent.argument_range A i (scale_bound A.geom.big c)
  have h₂ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 1000*L^2)
  have h₃ : (2*L+3:ℕ) ≤ (2:ℝ)^(p L) := by
    have ht : 2*L+3 ≤ p L := by unfold p; nlinarith [L_pos A.large]
    exact_mod_cast ht.trans (Nat.lt_two_pow_self (n := p L)).le
  linarith [abs_sub_abs_le_abs_sub (∑ t, (val (x t) - val (y t))) (logSum A i (scale L c)),
    inv_le_one_of_one_le₀ h₂,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p L)]

end FourierSchur.CBuildSum

end
end

-- C Build Values
section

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

theorem bound (L : ℕ) : siteCost L + argsCost L ≤ budget.eval L := by
  simp [budget,siteCost,argsCost,unitCost,gapCost,bottomCost,CBuildFixed.p,
    ElementaryFixed.cost,CFourNumeric.degree,CBuildCell.budget_eval]
  omega

theorem site_cost (L : ℕ) : HasCost (site L) (budget.eval L) :=
  (site_raw L).mono ((Nat.le_add_right _ _).trans (bound L))

theorem evalArgs_cost (L : ℕ) (c b : Bool) (s : Code L) :
    HasCost (evalArgs L c b s) (budget.eval L) :=
  (args_cost L (offset L c b) s).mono ((Nat.le_add_left _ _).trans (bound L))

theorem evalZero_cost (L : ℕ) (b : Bool) (s : Code L) :
    HasCost (evalZero L b s) (budget.eval L) :=
  (args_cost L 0 s).mono ((Nat.le_add_left _ _).trans (bound L))

end FourierSchur.CBuildPower

end
end

-- C Build Scan
section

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
      if route L (q,z) s t = true ∧ d = a then 1 else 0 := by
  have he : rank b j.val < rank b i.val := by omega
  rw [route_good z h he hz]
  simp [CFourRoute.R,CFourRoute.Step,CFourRoute.Path,plan,hij]

def slotPrice {R : Type*} [CommSemiring R] (L c : R) : R :=
  4 + (pickPrice L c + (pickPrice L c + (100*L+1)*sumPrice L c))

theorem slotPrice_ge (L c : ℕ) : 4 ≤ slotPrice L c := Nat.le_add_right _ _

theorem initial_cost (t : Code L) : HasCost (fun z => first L z t) 4 := by
  by_cases ht : t = none
  · simp only [first,if_pos ht]
    exact ((HasCost.const (SiteInfo L) true).pair (HasCost.id _)).mono (by decide)
  simp only [first,if_neg ht]
  exact (HasCost.const (SiteInfo L) false).pair ((HasCost.fst (Tick L) (Powers L)).pair
    (HasCost.const _ (fun _ : Deg L => (0 : Power L))))

theorem next_cost (h : HasCost (tile L) c) (t : Code L) :
    HasCost (fun x => step L x t) (slotPrice L c) := by
  by_cases ht : t = none
  · simp only [step,if_pos ht]
    exact ((HasCost.const (Input L) true).pair (HasCost.snd _ _)).mono
      ((show 2+0 ≤ 4 by decide).trans (slotPrice_ge L c))
  simp only [step,if_neg ht]
  have hp := pick_all_cost h t
  have hx := (HasCost.fst Bool (Tick L)).comp hp
  have hy := (HasCost.snd Bool (Tick L)).comp hp
  have hz := HasCost.tabulate (f := fun a x => total L x t a) (total_cost h t)
  have hd : Fintype.card (Deg L) = 100*L+1 := Fintype.card_fin _
  rw [hd] at hz
  exact (hx.pair (hy.pair hz)).mono (Nat.le_add_left _ _)

open Polynomial

def budget : Polynomial ℕ :=
  ((X+1)*3+1)*CBuildCell.budget + ((X+1)*3+1)*slotPrice X CBuildCell.budget

theorem budget_eval (L : ℕ) :
    budget.eval L = ((L+1)*3+1)*CBuildCell.budget.eval L +
      ((L+1)*3+1)*slotPrice L (CBuildCell.budget.eval L) := by
  simp [budget,slotPrice,pickPrice,sumPrice]

theorem first_cost (L : ℕ) : HasCost (first L) (budget.eval L) := by
  have hs := HasCost.tabulate (f := fun t z => first L z t) initial_cost
  rw [code_card] at hs
  rw [budget_eval]
  exact hs.mono ((Nat.mul_le_mul_left _ (slotPrice_ge L _)).trans (Nat.le_add_left _ _))

theorem step_cost (L : ℕ) : HasCost (step L) (budget.eval L) := by
  have hs := HasCost.tabulate (f := fun t x => step L x t) (next_cost (tile_cost L))
  rw [code_card] at hs
  rw [budget_eval]
  exact hs.mono (Nat.le_add_left _ _)

theorem route_cost (L : ℕ) : HasCost (route L) (budget.eval L) := by
  have hs := HasCost.tabulate (f := fun s x => route L x s) (route_slot_cost (tile_cost L))
  rw [code_card] at hs
  rw [budget_eval]
  exact hs.mono (Nat.le_add_right _ _)

end FourierSchur.CBuildScan

end
end

-- C One Apply
section

/-! C.1. Composition with the Boolean conditional-probability theorem,
including zero-length inputs and disabled blocks. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COne
open Model BitCircuit COneFlow COneLaw COneCost COneError COneMasked ElementarySize

variable {m n L G : ℕ} {I : Type} [Encoding I] {input : Lists m n → I}

def overhead (G L : ℕ) := 2 * per (bound G L) L

theorem overhead_poly {g : ℕ → ℕ} (hg : IsPolynomial g) :
    IsPolynomial (fun L => overhead (g L) L) :=
  (const 2).mul (per_poly (bound_poly hg))

theorem cost_cap (hm : m ≤ n) (hn : n ≠ 0) (G L : ℕ) :
    (m+1)*per (bound G L) L ≤ n * overhead G L := by
  rw [overhead,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem scale_cast (L n : ℕ) :
    (n:ℝ) * scale L = (n:ℝ) / ((↑(2^L : ℕ) : ℝ)^6) := by
  simp only [scale,Nat.cast_pow,Nat.cast_ofNat,inv_pow,div_eq_mul_inv]

theorem from_CTwo (hm : m ≤ n) (hN : 32*n ≤ 2^L)
    (h : CTwoResult input (fun x => COneLaw.cond x (2^L)) L G) :
    Prepared input P (fun _ _ => true) (epsilon n L) (n*overhead G L) := by
  by_cases hn : n = 0
  · have hz : m = 0 := by omega
    subst m
    exact no_bits _ _ _ P_sum (epsilon_nonneg _ _)
  obtain ⟨B,S,eB,eS,out,s,t,⟨p⟩,hs,ht,hb,hw,hout⟩ := h
  have he : G ≤ bound G L := by unfold bound; omega
  have hv := Nat.mul_le_mul_left (m+1) he
  have hp : 0 < 2^L := by positivity
  obtain ⟨a,ha,c,hc,f,hf,hd,_⟩ := perform p (hs.trans hv) (ht.trans he)
    (hb.trans hv) (hw.trans he) (fun x => Q x (2^L)) P hm
    (fun x => Q_nonneg x hp) (fun x => Q_sum x _) (fun x z i _ => hout x z i)
    (fun x => by rw [scale_cast]; exact distance x hN hp)
  exact conclude (epsilon_nonneg _ _) (ha.trans (cost_cap hm hn G L))
    (hc.trans (cost_cap hm hn G L)) hf hd (fun _ _ h => Bool.noConfusion h)

theorem from_CTwo_masked (hm : m ≤ n) (hN : 32*n ≤ 2^L)
    (h : CTwoResult input (fun x => COneLaw.cond x (2^L)) L G) :
    Prepared (fun x : Packed m n => (input x.1,sites x)) (fun x => COneMaskLaw.P x.1 x.2)
      sites (epsilon n L) (n*overhead G L) := by
  by_cases hn : n = 0
  · have hz : m = 0 := by omega
    subst m
    exact no_bits _ _ _ (fun x => COneMaskLaw.P_sum x.1 x.2) (epsilon_nonneg _ _)
  obtain ⟨B,S,eB,eS,out,s,t,⟨p⟩,hs,ht,hb,hw,hout⟩ := h
  let key : Packed m n → Lists m n := fun x => x.1
  have he (x : Packed m n) :
      Accurate (COneMaskLaw.Q x.1 x.2 (2^L)) (applyMask key sites out x) := by
    intro z i hpos
    rw [COneMaskLaw.conditional x.1 x.2 hN z i hpos,applyMask,sites]
    split
    · exact hout x.1 z i
    · rw [sure_val,sub_self,abs_zero]
      positivity
  have hp : 0 < 2^L := by positivity
  obtain ⟨hs',ht',hb',hw'⟩ := estimates (L:=L) hs ht hb hw
  obtain ⟨a,ha,c,hc,f,hf,hd,hz⟩ := perform (masked p key sites) hs' ht' hb' hw'
    (fun x => COneMaskLaw.Q x.1 x.2 (2^L)) (fun x => COneMaskLaw.P x.1 x.2) hm
    (fun x => COneMaskLaw.Q_nonneg x.1 x.2 hp) (fun x => COneMaskLaw.Q_sum x.1 x.2 _) he
    (fun x => by rw [scale_cast]; exact COneMaskLaw.distance x.1 x.2 hp)
  refine conclude (epsilon_nonneg _ _) (ha.trans (cost_cap hm hn G L))
    (hc.trans (cost_cap hm hn G L)) hf hd ?_
  intro x i hi
  exact hz x i (fun z => by simp [applyMask,hi,sure_toNat])

end FourierSchur.COne

end
end

-- C One Control
section

/-! C.1. Recover the full list data from the retained physical controls. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COne
open COneLaw Finset
open CBuildLists (encoded)
variable {m n L : ℕ}

def beginAt (s : Lists m n) (b : Fin s.count) : Fin m :=
  s.ix ⟨b,⟨0,s.positive b⟩⟩

theorem beginAt_mono (s : Lists m n) : StrictMono (beginAt s) :=
  fun _ _ h => s.before h _ _

theorem beginAt_iff (s : Lists m n) (b : Fin s.count) (i : Fin m) :
    beginAt s b ≤ i ↔ b ≤ s.block i := by
  obtain ⟨⟨k,j⟩,rfl⟩ := s.ix.surjective i
  rw [s.block_ix]
  constructor
  · intro h
    exact le_of_not_gt fun h' => (s.before h' j ⟨0,s.positive b⟩).not_ge h
  · intro h
    rcases h.eq_or_lt with rfl|h
    · exact (s.ix_mono b).monotone (Nat.zero_le j.val)
    · exact (s.before h _ _).le

def breaks (s : Lists m n) : Finset (Fin m) := univ.image (beginAt s)

theorem breaks_iff (s : Lists m n) (i : Fin m) :
    i ∈ breaks s ↔ (s.ix.symm i).2.val = 0 := by
  constructor
  · intro h
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact congrArg (fun a : Σ b, Fin (s.len b) => a.2.val)
      (s.ix.symm_apply_apply ⟨b,⟨0,s.positive b⟩⟩)
  · obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
    rw [Equiv.symm_apply_apply]
    intro h
    exact mem_image.mpr ⟨b,mem_univ _,congrArg (fun l => s.ix ⟨b,l⟩) (Fin.ext h.symm)⟩

theorem breaks_count (s : Lists m n) : (breaks s).card = s.count := by
  rw [breaks,card_image_of_injective _ (beginAt_mono s).injective,card_univ,Fintype.card_fin]

theorem breaks_rank (s : Lists m n) (i : Fin m) :
    ((breaks s).filter (· ≤ i)).card = (s.block i).val+1 := by
  have h : univ.filter (fun b => beginAt s b ≤ i) = Iic (s.block i) := by
    ext b; simp [beginAt_iff]
  rw [breaks,filter_image,h,card_image_of_injective _ (beginAt_mono s).injective,Fin.card_Iic]

theorem len_from_block (s : Lists m n) (b : Fin s.count) :
    (univ.filter (fun i => (s.block i).val = b.val)).card = s.len b := by
  let f := fun j : Fin (s.len b) => s.ix ⟨b,j⟩
  have he : univ.filter (fun i => (s.block i).val = b.val) = univ.image f := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · obtain ⟨⟨k,j⟩,rfl⟩ := s.ix.surjective i
      rw [s.block_ix]
      intro h
      have hk : k = b := Fin.ext h
      subst k
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact congrArg Fin.val (s.block_ix _ _)
  rw [he,card_image_of_injective _ (s.ix_mono b).injective,card_univ,Fintype.card_fin]

theorem by_breaks_coord {s t : Lists m n} (hb : breaks s = breaks t) (hc : s.coord = t.coord) :
    s = t := by
  have hk : s.count = t.count := by rw [← breaks_count s,← breaks_count t,hb]
  have hr (i : Fin m) : (s.block i).val = (t.block i).val := by
    have he : (s.block i).val+1 = (t.block i).val+1 := by rw [← breaks_rank,← breaks_rank,hb]
    exact Nat.add_right_cancel he
  have hl (b : Fin s.count) (c : Fin t.count) (e : b.val = c.val) : s.len b = t.len c := by
    rw [← len_from_block s,← len_from_block t]
    simp only [hr,e]
  have hx (b : Fin s.count) (j : Fin (s.len b)) : t.coord (s.ix ⟨b,j⟩) = s.x b j := by
    rw [← hc,s.coord_ix]
  have hy := t.coord_ix
  rcases s with ⟨k,u,_,e,he,x,_⟩
  rcases t with ⟨l,v,_,f,hf,y,_⟩
  change k = l at hk
  subst l
  have hu : u = v := funext fun b => hl b b rfl
  subst v
  have he' : e = f := by
    apply Equiv.ext
    rintro ⟨b,j⟩
    exact Fin.ext ((he b j).trans (hf b j).symm)
  subst f
  have hxy : x = y := by
    funext b j
    exact (hx b j).symm.trans (hy b j)
  subst y
  rfl

theorem encoded_injective (hN : 32*n ≤ 2^L) :
    Function.Injective (fun s : Lists m n => encoded s L) := by
  intro s t h
  apply by_breaks_coord
  · ext i
    rw [breaks_iff,breaks_iff]
    have he := congrArg (fun v : CBuildBase.RawInput m L => (v i).2 true) h
    change decide (0 < (s.ix.symm i).2.val) = decide (0 < (t.ix.symm i).2.val) at he
    simp only [decide_eq_decide] at he
    omega
  · funext i
    have tick (u : Lists m n) :
        ((encoded u L i).1 true).toNat = ((n:ℤ) + u.coord i).toNat := by
      change (BitVec.ofNat (L+2) ((n:ℤ) + u.coord i).toNat).toNat = _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      have := u.coord_bound i
      have he : ((n:ℤ)+u.coord i).toNat ≤ 2^L := by omega
      exact he.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have he := congrArg (fun v : CBuildBase.RawInput m L => ((v i).1 true).toNat) h
    change ((encoded s L i).1 true).toNat = ((encoded t L i).1 true).toNat at he
    rw [tick,tick] at he
    have hs := s.coord_bound i
    have ht := t.coord_bound i
    omega

theorem packed_injective (hN : 32*n ≤ 2^L) :
    Function.Injective (fun x : Packed m n => (encoded x.1 L,sites x)) := by
  rintro ⟨s,p⟩ ⟨t,q⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have he : s = t := encoded_injective hN h₁
  subst t
  have hp : p = q := by
    funext b
    have hh := congrFun h₂ (beginAt s b)
    change p (s.block (beginAt s b)) = q (s.block (beginAt s b)) at hh
    rwa [beginAt,s.block_ix] at hh
  subst q
  rfl

end FourierSchur.COne

end
end

-- Refine Bit Step
section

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
      ∑ z, f z • ket (join (join p z) (zeros a))) : ∑ z, ‖f z‖^2 = 1 := by
  have h₁ := congrArg (fun v => ‖v‖^2) h
  have hi : Function.Injective (fun z : Bits n => join (join p z) (zeros a)) :=
    fun _ _ e => (COneCoherent.join_inj (COneCoherent.join_inj e).1).2
  rw [LinearIsometryEquiv.norm_map,norm_basis _ hi] at h₁
  have hn : ‖WithLp.toLp 2 f‖^2 = 1 := by simpa [ket] using h₁.symm
  rw [PiLp.norm_sq_eq_of_L2] at hn
  exact hn

def castBits (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) :=
  Equiv.arrowCongr σ.symm (Equiv.refl Bool)

theorem slot_code (x : B) (y : I) :
    slot (turn (flat (width B) (width I))) (code x) (ket (code y)) = ket (code (x,y)) := by
  rw [slot_ket,pack_turn,code_pair]

theorem raw_reach (base : X → B) (input : J → I) (j : X → J)
    (σ : X → Equiv.Perm (Fin n)) (p : J → Bits n → ℝ) (active : J → Bits n)
    (hc : COne.Prepared input p active δ b) :
    ∃ g : X → Bits n → ℂ,
      Reach (fun x => ket (code (base x,input (j x),Raw.mk (zeros n))))
        (fun x => ∑ z, g x z • ket (code (base x,input (j x),Raw.mk (z ∘ σ x)))) b ∧
      (∀ x, ∑ z, ‖g x z‖^2 = 1) ∧
      ∀ x, ∑ z, ‖g x z - (Real.sqrt (p (j x) (z ∘ σ x)):ℂ)‖^2 ≤ δ^2 := by
  obtain ⟨a,ha,c,hc,f,hf,he,_⟩ := hc
  refine ⟨fun x z => f (j x) (z ∘ σ x),?_,?_,?_⟩
  · have h : Reach (fun x => ket (code (input (j x),Raw.mk (zeros n))))
        (fun x => ∑ z : Bits n, f (j x) z • ket (code (input (j x),Raw.mk z))) b := by
      refine Reach.of_circuit (a:=a) c ha hc (fun x => ?_)
      simp only [map_sum,map_smul,clean_ket,code_pair]
      exact hf (j x)
    have hh := h.left (fun x => code (base x))
    simp only [map_sum,map_smul,slot_code] at hh
    have hEq (x : X) :
        (∑ z : Bits n, f (j x) (z ∘ σ x) • ket (code (base x,input (j x),Raw.mk (z ∘ σ x)))) =
        ∑ z, f (j x) z • ket (code (base x,input (j x),Raw.mk z)) :=
      Equiv.sum_comp (castBits (σ x))
        (fun z => f (j x) z • ket (code (base x,input (j x),Raw.mk z)))
    simp_rw [hEq]
    exact hh
  · intro x
    exact (Equiv.sum_comp (castBits (σ x)) (fun z => ‖f (j x) z‖^2)).trans (raw_unit (hf _))
  · intro x
    exact (Equiv.sum_comp (castBits (σ x))
      (fun z => ‖f (j x) z - (Real.sqrt (p (j x) z):ℂ)‖^2)).trans_le (he _)

theorem sum_reach {v : X × J → Space n} {w : X × J → Space h} [Fintype J]
    (hv : Reach v w b) (f : X → J → ℂ) :
    Reach (fun x => ∑ j, f x j • v (x,j)) (fun x => ∑ j, f x j • w (x,j)) b := by
  obtain ⟨N,hx,hy,h₁,h₂,c,hc,he⟩ := hv
  exact ⟨N,hx,hy,h₁,h₂,c,hc,by simp only [map_sum,map_smul,he,implies_true]⟩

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
    Step A h (stepPrice n d h b r (width I)) δ := by
  let s := (saved (n:=n) (d:=d) (h:=h))
  let u (x : Slice n d h) := (saved x,input (blocks A x),Raw.mk (zeros n))
  have hu : From s u (r+2) :=
    (From.self s).pair (hin.pair ((From.self s).map (HasCost.const _ _))) |>.weaken (by omega)
  have hv : From u s 0 := (From.self u).fst
  obtain ⟨g,hg,hunit,he⟩ := raw_reach s input (blocks A) (route A) _ _ hc
  refine ⟨g,((Reach.of_from hu hv).trans hg).trans
    (sum_reach (Reach.of_from hout hback) g),hunit,?_⟩
  intro x
  simpa only [blocks,route,layer_formula] using he x

end FourierSchur.RefineBitStep

end
end

-- Small Prepare Ratio
section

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
    amount x z i b < 2^(wide L-1) := by
  have h : amount x z i b ≤ ∑ _ : Fin N, 2^(precision L+1) := by
    refine sum_le_sum (fun j _ => ?_)
    split
    · exact (x j).isLt.le
    · exact Nat.zero_le _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  refine (h.trans (Nat.mul_le_mul_right _ hN)).trans_lt ?_
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold wide; omega)

theorem word_exact (hN : N ≤ 2^L) (x : Scores N L)
    (z : Addr N) (i : Fin (digits N)) (b : Bool) :
    (word x z i b).toInt = amount x z i b := by
  refine ElementaryBits.exact_cast (by unfold wide; omega) ?_
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast amount_bound hN x z i b

theorem part (x : Scores N L) (z : Addr N) (i : Fin (digits N)) (b : Bool) :
    (∑ y with test z i b y, law x y) =
      ((amount x z i b : ℕ) : ℝ) / 2^precision L / mass x := by
  unfold law
  rw [← sum_div, spread_filter, amount, Nat.cast_sum]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  split <;> simp [weight]

theorem parts (x : Scores N L) (z : Addr N) (i : Fin (digits N)) :
    (∑ y : Addr N with ∀ j < i, y j = z j, law x y) =
      ((amount x z i false:ℕ):ℝ) / 2^precision L / mass x ∧
    (∑ y : Addr N with (∀ j < i, y j = z j) ∧ y i = false, law x y) =
      ((amount x z i true:ℕ):ℝ) / 2^precision L / mass x :=
  ⟨by simpa [test] using part x z i false, by simpa [test] using part x z i true⟩

theorem accurate (hN : N ≤ 2^L) (x : Scores N L) (hm : 0 < mass x) :
    Accurate (law x) (reading x) := by
  intro z i hden
  obtain ⟨hd,hn⟩ := parts x z i
  rw [hd] at hden
  have hy : amount x z i false ≠ 0 := by
    intro he
    rw [he] at hden
    simp at hden
  have hrat : chance (law x) z i =
      ((word x z i true).toInt:ℝ) / (word x z i false).toInt := by
    rw [chance,hd,hn,word_exact hN,word_exact hN]
    push_cast
    rw [div_div_div_cancel_right₀ hm.ne', div_div_div_cancel_right₀ (by positivity)]
  have h₁ := clip_error (12*L+1) (word x z i true,word x z i false)
    (by dsimp; rw [word_exact hN]; exact_mod_cast hy)
  change |val (reading x z i) - min 1 (max 0
    (((word x z i true).toInt:ℝ) / (word x z i false).toInt))| ≤ _ at h₁
  have hb : chance (law x) z i ∈ Set.Icc (0:ℝ) 1 := by
    unfold chance
    constructor
    · exact div_nonneg (sum_nonneg fun y _ => law_nonneg _ _) (by rw [hd]; exact hden.le)
    · rw [div_le_iff₀ (by rw [hd]; exact hden),one_mul]
      exact sum_le_sum_of_subset_of_nonneg (fun y hy =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩) (fun y _ _ => law_nonneg x y)
  rw [← hrat, max_eq_right hb.1, min_eq_right hb.2] at h₁
  refine h₁.trans ?_
  rw [inv_pow,← pow_mul,Nat.mul_comm L 12]
  exact inv_anti₀ (by positivity : (0 : ℝ) < 2^(12*L))
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

end FourierSchur.SmallPrepare

end
end

-- Small Young Error
section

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
      δ * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ I)‖ := by
  simp only [← Finset.sum_sub_distrib,← sub_smul,smul_smul,← mul_sub]
  rw [norm_basis f hf]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖z i * ((a i : ℂ) - (a' i : ℂ))‖^2 ≤ δ^2 * ‖z i‖^2
  rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) _) (sq_nonneg _)

theorem input_norm (z : FourierLabel k → ℂ) :
    ‖input z‖ = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (FourierLabel k))‖ :=
  norm_basis (fun L => code (label L)) (Encoding.inj.comp label_injective) z

theorem error (h : i.val+1 = j.val) (z : FourierLabel k → ℂ)
    (c s : BitVec (w k) → ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ x, |c x - cosine x| ≤ δ) (hs : ∀ x, |s x - sine x| ≤ δ) :
    ‖image i j c s z - input (SmallFourier.action (Equiv.swap i j) z)‖ ≤
      (2*δ) * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (FourierLabel k))‖ := by
  rw [action_eq h]
  simp only [image,column,smul_add,Finset.sum_add_distrib]
  rw [add_sub_add_comm,two_mul,add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply diagonal_error _ (Encoding.inj.comp label_injective) z _ _ hδ
    intro L
    unfold diag
    split
    · rw [neg_sub_neg,abs_sub_comm]
      apply hc
    · apply hc
  · apply diagonal_error _ (Encoding.inj.comp ((flip_injective i j).comp label_injective)) z _ _ hδ
    exact fun _ => hs _

end FourierSchur.SmallYoung

end
end

-- Young Rotation
section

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

theorem price : IsPolynomial (fun m => cost (m+1)) := by
  have h : IsPolynomial cost := by
    have hs := word_poly.add angleFee_poly
    exact (((const 16).mul hs).add (const 1)).add ((const 1).add
      ((bitsOut_poly.add (const 1)).mul (((const 384).mul hs).add (const 3))))
  obtain ⟨P,hP⟩ := h
  exact ⟨P.comp (Polynomial.X + 1),fun m => by simp [Polynomial.eval_comp,hP]⟩

def B : Polynomial ℕ := price.choose

theorem budget (m : ℕ) : B.eval m = cost (m+1) := price.choose_spec m

theorem action {w p s u : ℕ} (f : BitVec w → W p) (hf : HasCost f s) (hu : 16*s+1 ≤ u) :
    Reach (fun q : BitVec w × Bool => ket (code q))
      (fun q => ((if q.2 then -Real.cos (2*val (f q.1)) else Real.cos (2*val (f q.1)) : ℝ) : ℂ)
        • ket (code q) + (Real.sin (2*val (f q.1)) : ℂ) • ket (code (q.1,!q.2)))
      (u + (1+(2*p+4+1)*(384*s+3))) := by
  obtain ⟨c,hc,he⟩ := COneRotation.reflect f hf hu
  refine Reach.of_circuit (a:=u) c (Nat.le_add_right ..) (hc.trans (Nat.le_add_left ..)) ?_
  rintro ⟨x,b⟩
  simp only [map_add,map_smul,clean_ket,DyadicFlag.code_pair]
  change run c (ket (plain u x b)) =
    ((if b then -Real.cos (2*val (f x)) else Real.cos (2*val (f x)) : ℝ) : ℂ)
      • ket (plain u x b) + (Real.sin (2*val (f x)) : ℂ) • ket (plain u x (!b))
  rw [he,Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · simp [entry,amplitude]

theorem rotate (w p : ℕ) :
    ∃ c s : BitVec w → ℝ,
      (∀ x, |c x - cosine x| ≤ ((2:ℝ)^p)⁻¹) ∧
      (∀ x, |s x - sine x| ≤ ((2:ℝ)^p)⁻¹) ∧
      Reach (fun q : BitVec w × Bool => ket (code q))
        (fun q => ((if q.2 then -c q.1 else c q.1 : ℝ) : ℂ) • ket (code q) +
          (s q.1 : ℂ) • ket (code (q.1,!q.2))) (B.eval (w+p)) := by
  let L := w+p+1
  obtain ⟨f,hf,he⟩ := half_angle L
  have h (x : BitVec w) := accuracy (by unfold L; omega : w ≤ L)
    (by unfold L; omega : p+1 ≤ L) x _ (he (probability L x)).1
  refine ⟨fun x => Real.cos (2*val (f (probability L x))),
    fun x => Real.sin (2*val (f (probability L x))),
    fun x => (h x).1,fun x => (h x).2,?_⟩
  have hh : HasCost (fun x : BitVec w => f (probability L x)) (wordCost L + angleFee L) :=
    hf.comp (word_cost w L)
  have hc := action (w:=w) (p:=digits L) (s:=wordCost L + angleFee L)
    (u:=16*(wordCost L + angleFee L)+1) (fun x => f (probability L x)) hh le_rfl
  exact hc.mono (le_of_eq (budget (w+p)).symm)

end FourierSchur.YoungRotation

end
end

-- Schur Pad Field
section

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
      (FourierCode.coords L j z).val := by
  fin_cases z
  · change (row ((syt h L.2.1).val.symm (Fin.castLE h j))).val = _
    rw [syt_symm_old,old_row]
    rfl
  · change (col ((syt h L.2.1).val.symm (Fin.castLE h j))).val = _
    rw [syt_symm_old,old_col]
    rfl
  · change (row ((syt h L.2.2).val.symm (Fin.castLE h j))).val = _
    rw [syt_symm_old,old_row]
    rfl
  · change (col ((syt h L.2.2).val.symm (Fin.castLE h j))).val = _
    rw [syt_symm_old,old_col]
    rfl

theorem extra_coord (h : k ≤ n) (L : FourierLabel k) (i : Fin n) (hi : k ≤ i.val)
    (z : Fin 4) :
    (FourierCode.coords (SchurPadLabel.pair h L) i z).val =
      if z = 1 ∨ z = 3 then Tableaux.width L.1 + (i.val-k) else 0 := by
  fin_cases z
  · change (row ((syt h L.2.1).val.symm i)).val = _
    rw [syt_symm_extra h _ i hi,extra_row]
    rfl
  · change (col ((syt h L.2.1).val.symm i)).val = _
    rw [syt_symm_extra h _ i hi,extra_col]
    rfl
  · change (row ((syt h L.2.2).val.symm i)).val = _
    rw [syt_symm_extra h _ i hi,extra_row]
    rfl
  · change (col ((syt h L.2.2).val.symm i)).val = _
    rw [syt_symm_extra h _ i hi,extra_col]
    rfl

theorem raw_full (p : Pairs n) (i : Fin n) (z : Fin 4) :
    (raw (full p) (slot i z)).toNat =
      (FourierCode.coords (SchurPadLabel.pair (Nat.le_of_lt_succ p.1.isLt) p.2) i z).val :=
  raw_live (full p) i z i.isLt

theorem raw_eq (p : Pairs n) (i : Fin n) (z : Fin 4) (hi : i.val < p.1.val) :
    raw (full p) (slot i z) = raw p (slot i z) := by
  apply BitVec.eq_of_toNat_eq
  rw [raw_full,raw_live p i z hi]
  exact live_coord (Nat.le_of_lt_succ p.1.isLt) p.2 ⟨i.val,hi⟩ z

theorem fill_eq (p : Pairs n) (i : Fin n) (z : Fin 4) :
    raw (full p) (slot i z) = if i.val < p.1.val then raw p (slot i z)
    else if z = 1 ∨ z = 3 then state p i.val else 0 := by
  by_cases hi : i.val < p.1.val
  · rw [if_pos hi,raw_eq p i z hi]
  rw [if_neg hi]
  apply BitVec.eq_of_toNat_eq
  rw [raw_full,extra_coord _ _ i (not_lt.mp hi)]
  split
  · rw [state_val,running_tail _ _ (not_lt.mp hi)]
  · rfl

theorem clear_eq (p : Pairs n) (i : Fin n) (z : Fin 4) :
    raw p (slot i z) = if i.val < p.1.val then raw (full p) (slot i z) else 0 := by
  by_cases hi : i.val < p.1.val
  · rw [if_pos hi,raw_eq p i z hi]
  rw [if_neg hi,raw,slot,FourierCode.padding _ i z (not_lt.mp hi)]
  rfl

end FourierSchur.SchurPad

end
end

-- Schur Pad Scan Cost
section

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
    From a (fun x => raw (p x) i) 0 :=
  (h.map (unpack_cost_zero _ _)).get i

theorem active_cost (h : From a b 0) (i : Fin n) :
    From a (fun x => decide (i.val < (b x).val)) (4*digits n+7) := by
  have hc : From a (fun _ => i.castSucc) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have he := (h.pair hc).map (show HasCost _ _ from fin_compare (n+1))
  exact he.weaken (by unfold digits; omega)

def update (x : Bool × Digit n × Digit n) : Digit n :=
  let t := x.2.2 + BitVec.ofNat _ 1
  if x.1 then if x.2.1.ult t then t else x.2.1 else x.2.1 + BitVec.ofNat _ 1

theorem update_cost (n : ℕ) :
    HasCost (@update n) (30*digits n+20) := by
  have ha := HasCost.fst Bool (Digit n × Digit n)
  have hr := HasCost.snd Bool (Digit n × Digit n)
  have hp := (HasCost.fst (Digit n) (Digit n)).comp hr
  have hc := (HasCost.snd (Digit n) (Digit n)).comp hr
  have h₁ := HasCost.const (Bool × Digit n × Digit n) (BitVec.ofNat (digits n) 1)
  have ht := (PrefixCircuit.ripple _).comp (hc.pair h₁)
  have hu := (PrefixCircuit.ripple _).comp (hp.pair h₁)
  have h := (unsigned _).comp (ht.pair hp)
  have hm := (RoutingCircuit.select (Digit n)).comp (h.pair (ht.pair hp))
  have hz := (RoutingCircuit.select (Digit n)).comp (ha.pair (hm.pair hu))
  exact hz.mono (by rw [show width (Digit n) = digits n from rfl]; omega)

theorem update_eq (p : Pairs n) (i : Fin n) :
    update (n:=n) (decide (i.val < p.1.val),state p i.val,raw p (slot i 1)) =
      state p (i.val+1) := by
  unfold update
  dsimp only
  by_cases hi : i.val < p.1.val
  · let c := (col (p.2.2.1.val.symm ⟨i.val,hi⟩)).val
    have hcol : raw p (slot i 1) = BitVec.ofNat (digits n) c := by
      apply BitVec.eq_of_toNat_eq
      rw [raw_live p i 1 hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      · rfl
      · have := (col (p.2.2.1.val.symm ⟨i.val,hi⟩)).isLt
        unfold c
        exact this.trans_le (by have := digit_bound n; omega)
    have hc : c+1 < 2^digits n :=
      (show c+1 ≤ p.1.val from (col (p.2.2.1.val.symm ⟨i.val,hi⟩)).isLt).trans_lt
        (by have := digit_bound n; omega)
    rw [if_pos (decide_eq_true hi),hcol,← BitVec.ofNat_add,BitVec.ult_eq_decide,
      state_val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hc,state,state,running,dif_pos hi]
    by_cases hm : running p i.val < c+1
    · rw [if_pos (decide_eq_true hm),max_eq_right hm.le]
    · rw [if_neg (by simpa using hm),max_eq_left (le_of_not_gt hm)]
  · rw [if_neg (by simpa using hi),state,state,← BitVec.ofNat_add,running,dif_neg hi]

def start (p : Pairs n) := (p.1,frame p)

def trace (p : Pairs n) : Fin (n+1) → Digit n := fun j => state p j.val

def scanPrice (n : ℕ) := 2 + n * (34*digits n+27)

theorem trace_cost (n : ℕ) :
    From (@start n) trace (scanPrice n) := by
  have h₀ : From (@start n) (fun p => state p 0) 2 :=
    ⟨_,HasCost.const _ (0 : Digit n),fun _ => rfl⟩
  apply PrefixCircuit.scan (n:=n) (t:=34*digits n+27) state h₀
  intro i hi
  have hx := From.self (fun p : Pairs n => (start p,state p i))
  have h₁ := active_cost (b:=fun p : Pairs n => p.1) hx.fst.fst ⟨i,hi⟩
  have h₂ := field_cost (p:=fun p : Pairs n => p) hx.fst.snd (slot ⟨i,hi⟩ 1)
  have h := (h₁.pair (hx.snd.pair h₂)).map (update_cost n)
  apply SparseLookup.from_eq (h.weaken (by omega))
  exact fun p => update_eq p ⟨i,hi⟩

end FourierSchur.SchurPad

end
end

-- Hodge Route
section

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
    Reach (fun i => ket (code (u i))) (fun i => ket (code (v i))) (fee A B) := by
  exact (Reach.of_from hu hv).mono (by simp [fee])

theorem sign_perm (hk : k ≤ N) (p : Tableaux.Perm k) :
    sign (perm hk p) = sign p := by
  have he : perm hk p = SignSort.extend hk p := by
    ext i
    by_cases hi : i.val < k
    · rw [CosetPad.perm_lt hk p i hi, SignSort.extend_live hk p i hi]
    · rw [CosetPad.perm_ge hk p i (by omega), SignSort.extend_other hk p i (by omega)]
  rw [he,sign,SignSort.extend,Equiv.Perm.sign_extendDomain]
  rfl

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
      (firstFee T N d v) := by
  have hf := From.self (fun i => (c i,x i))
  exact wires (hf.pair (hf.fst.trans hc)) (From.self (fun i => ((c i,x i),m i))).fst

theorem carry {A B : Type} [Encoding A] [Encoding B] (c : I → T)
    {u : I → A} {v : I → B} {g : ℕ}
    (h : Reach (fun i => ket (code (u i))) (fun i => ket (code (v i))) g) :
    Reach (fun i => ket (code (c i,u i))) (fun i => ket (code (c i,v i))) g := by
  have hh := h.left (fun i => code (c i))
  simpa only [ShuffleLift.slot_ket,GridFlagAux.pack_turn,GridFlagAux.code_pair] using hh

theorem last (hN : 2 ≤ N) (c : I → T) (k : I → ℕ) (hk : ∀ i, k i ≤ N)
    (m : ∀ i, Word (k i) v) (x : ∀ i, Word (k i) d) (p : ∀ i, Stab (m i))
    (hm : ∀ i, Monotone (m i)) (hx : ∀ i, HodgeCode.ordered (m i) (x i))
    (hc : From c (fun i => pad (hk i) (m i)) 0) :
    Reach (fun i => ket (code ((c i,pad (hk i) (x i)),pad (hk i) (m i),
      images (perm (hk i) (p i).val))))
      (fun i => ket (code (c i,pad (hk i) (x i ∘ (p i).val)))) (lastFee T N d v) := by
  let r := fun i => pad (hk i) (x i)
  let s := fun i => pad (hk i) (m i)
  let q := fun i => images (perm (hk i) (p i).val)
  let t := fun i => pad (hk i) (x i ∘ (p i).val)
  have a := From.self (fun i => ((c i,r i),s i,q i))
  have b := From.self (fun i => (c i,s i,r i,q i))
  have e := From.self (fun i => (c i,s i,t i))
  have f := From.self (fun i => (c i,t i))
  have h₁ := wires (a.fst.fst.pair (a.snd.fst.pair (a.fst.snd.pair a.snd.snd)))
    ((b.fst.pair b.snd.snd.fst).pair (b.snd.fst.pair b.snd.snd.snd))
  have h₂ := carry (u := fun i => (s i,r i,q i)) (v := fun i => (s i,t i)) c
    (HodgePermute.reach hN k hk m x p hm hx)
  have h₃ := wires (e.fst.pair e.snd.snd) (f.fst.pair ((f.fst.trans hc).pair f.snd))
  exact (h₁.trans h₂).trans h₃

end FourierSchur.HodgeRoute

end
end
