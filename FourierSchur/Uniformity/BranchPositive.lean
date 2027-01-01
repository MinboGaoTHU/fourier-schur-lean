import FourierSchur.Uniformity.GridOffset

-- Small Uniform Chronology Branch Positive
section

/-! # Sorted-input amplitudes in terms of the horizontal-strip mass without uncomputed stabilizer sums -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

theorem growth_stabilizer (G : SSYT μ d) :
    (Fintype.card (stabilizer (letters G)):ℝ) = StripLaw.denominator G := by
  let e : stabilizer (letters G) ≃ RefineDenominator.group ⟨μ,G⟩ :=
    Equiv.subtypeEquiv (Equiv.inv _) (fun _ => funext_iff)
  rw [Fintype.card_congr e]
  exact RefineDenominator.card ⟨μ,G⟩

def growthScale (μ : Shape k) := Real.sqrt (Fintype.card (SYT μ) / (Nat.factorial k : ℝ))

theorem growth_sorted (G : SSYT μ d) (P : SYT μ) :
    amplitude G P (letters G) = growthScale μ * (Canonical.vectors _ G).coeff P *
      Real.sqrt (Fintype.card (stabilizer (letters G))) := by
  let R := young k
  let v := Canonical.vectors _ G
  let N := growthScale μ
  let c := (Fintype.card (stabilizer (letters G)):ℝ)
  have hc : 0<c := (growth_stabilizer G).trans_gt (StripLaw.denominator_pos G)
  have he (g : Perm k) (hg : letters G ∘ (g⁻¹ : Perm k) = letters G) :
      (∑ T : SYT μ, v.coeff T * (fourier R ⟨μ,T,P⟩ g * coset k d (letters G,g) (letters G))) =
        N * v.coeff P * (Real.sqrt c)⁻¹ := by
    have hi : letters G ∘ ((g⁻¹ : Perm k)⁻¹ : Perm k) = letters G := by
      funext i
      rw [inv_inv]
      simpa using (congrFun hg (g i)).symm
    have hs : sorted (letters G) = letters G :=
      congrArg Subtype.val (Coset.sort_id (SchurBasis.μ G))
    rw [← v.fixed g⁻¹ hi P, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun T _ => by
      simp only [Tableaux.fourier,coset,Matrix.of_apply,if_pos (show sorted (letters G) = letters G ∧
        letters G ∘ (g⁻¹ : Perm k) = letters G from ⟨hs,hg⟩),R,(young k).inverse,N,growthScale,c]
      ring
  change (∑ T : SYT μ, v.coeff T * ∑ g : Perm k,
    fourier R ⟨μ,T,P⟩ g * coset k d (letters G,g) (letters G)) = N*v.coeff P*Real.sqrt c
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ _ : stabilizer (letters G), N * v.coeff P * (Real.sqrt c)⁻¹
  · symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro g hg
      have hz : coset k d (letters G,g) (letters G) = 0 :=
        if_neg (fun h => hg ⟨⟨g,h.2⟩,rfl⟩)
      simp [hz]
    · exact fun i => (he i.val i.property).symm
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change c * (N*v.coeff P*(Real.sqrt c)⁻¹) = _
    have hh := Real.sq_sqrt hc.le
    have hr := Real.sqrt_pos.mpr hc
    field_simp
    ring_nf
    all_goals rw [hh] <;> ring

theorem growth_sorted_sq (G : SSYT μ d) (P : SYT μ) (hp : Refines G P) :
    amplitude G P (letters G)^2 = growthScale μ^2 * Strip.mass G P := by
  rw [growth_sorted,mul_pow,mul_pow,Real.sq_sqrt (by positivity),growth_stabilizer,
    StripLaw.coefficient_sq,StripLaw.law_product G P hp,mul_assoc,
    div_mul_cancel₀ _ (StripLaw.denominator_pos G).ne']

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Support
section

/-! # Alphabet-level locality and exact support for insertion of the current maximal letter -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

def letterExtends (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :=
  (∀ c, H.val (old h c) = G.val c) ∧ H.val (extra h) = a

theorem growth_top_mono (a : Fin d) (G : SSYT μ d) {q : Fin d → Fin m} (hq : Monotone q)
    (ht : ∀ i, q (letters G i) ≤ q a) :
    Monotone (q ∘ withLetter a (letters G)) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact (congrArg _ (le_antisymm hij (Fin.le_last _))).le
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa only [Function.comp_apply,withLetter,Fin.snoc_castSucc,Fin.snoc_last] using ht i
    | cast j =>
      simp only [Function.comp_apply,withLetter,Fin.snoc_castSucc]
      exact hq (Tuple.monotone_sort _ (show i≤j from hij))

theorem growth_support (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    {q : Fin d → Fin m} (hq : Monotone q) (ht : ∀ i, q (letters G i) ≤ q a)
    (hp : growthRatio h a G H ≠ 0) :
    (∀ c, q (H.val (old h c)) = q (G.val c)) ∧ q (H.val (extra h)) = q a := by
  have hu := CanonicalGT.amplitude_support H (grow h (standardize G)) (withLetter a (letters G))
    q hq (growth_top_mono a G hq ht) (left_ne_zero_of_mul
      (show amplitude H (grow h (standardize G)) (withLetter a (letters G)) *
          (amplitude G (standardize G) (letters G))⁻¹ ≠ 0 by
        rw [← div_eq_mul_inv];exact hp))
  constructor
  · intro c
    simpa only [grow_old,withLetter,Fin.snoc_castSucc,standardize_refines G c] using hu (old h c)
  · simpa only [grow_extra,withLetter,Fin.snoc_last] using hu (extra h)

theorem ordered_refinement (H : SSYT s d) (Q : SYT s) (x : Word (k+1) d) (hm : Monotone x)
    (hx : ∀ c, x (Q.val c) = H.val c) :
    x = letters H ∧ Refines H Q := by
  let σ := Q.val.symm.trans (standardize H).val
  have he : x = letters H ∘ σ := by
    funext i
    obtain ⟨c,rfl⟩ := Q.val.surjective i
    simp only [Function.comp_apply,σ,Equiv.trans_apply,Equiv.symm_apply_apply,
      standardize_refines H c,hx c]
  have hi : x = letters H := he.trans (Tuple.unique_monotone (f:=letters H) (σ:=σ)
    (τ:=Equiv.refl _) (he ▸ hm) (Tuple.monotone_sort _))
  exact ⟨hi,fun c => (congrFun hi _).symm.trans (hx c)⟩

theorem growth_refinement (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (ht : ∀ i, letters G i ≤ a) (he : letterExtends h a G H) :
    withLetter a (letters G) = letters H ∧ Refines H (grow h (standardize G)) := by
  apply ordered_refinement H _ (withLetter a (letters G)) (growth_top_mono a G (q:=id) monotone_id ht)
  intro c
  rcases SmallFourier.cell_cases h c with ⟨b,rfl⟩|rfl
  · rw [grow_old,withLetter,Fin.snoc_castSucc,standardize_refines G b,he.1]
  · rw [grow_extra,withLetter,Fin.snoc_last,he.2]

theorem growth_top_iff (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (ht : ∀ i, letters G i ≤ a) :
    growthRatio h a G H ≠ 0 ↔ letterExtends h a G H := by
  refine ⟨growth_support h a G H (q:=id) monotone_id ht,?_⟩
  intro he
  obtain ⟨hu,hv⟩ := growth_refinement h a G H ht he
  rw [growthRatio,hu]
  exact (div_pos (amplitude_pos H _ hv) (amplitude_pos G _ (standardize_refines G))).ne'

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Top
section

/-! # Positive maximal-letter coefficient from the full strip product and one Plancherel transition -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

def topGrowthProduct (h : Covers μ s) (G : SSYT μ d) (a : Fin d) : ℝ :=
  ∏ i : Fin k, if letters G i = a then
    1 + (Tableaux.axial (grow h (standardize G)) i.castSucc (Fin.last k) : ℝ)⁻¹ else 1

theorem growth_mass (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (he : withLetter a (letters G) = letters H) :
    Strip.mass H (grow h (standardize G)) =
      Strip.mass G (standardize G) * topGrowthProduct h G a := by
  have hl (j : Fin (k+1)) : ¬(Fin.last k < j) := not_lt.mpr (Fin.le_last _)
  unfold Strip.mass Strip.pairs
  rw [Finset.prod_filter,Fintype.prod_prod_type,Finset.prod_filter,Fintype.prod_prod_type,
    Fin.prod_univ_castSucc]
  simp only [hl,false_and,if_false,Finset.prod_const_one,mul_one]
  rw [topGrowthProduct,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc]
  simp only [← he,withLetter,Fin.snoc_castSucc,Fin.snoc_last,Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last,true_and,Strip.factor,SmallFourier.axial_grow]

theorem growth_square_top (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (ht : ∀ i, letters G i ≤ a) (he : letterExtends h a G H) :
    growthRatio h a G H ^ 2 = SmallFourier.probability μ s * topGrowthProduct h G a := by
  obtain ⟨hu,hv⟩ := growth_refinement h a G H ht he
  have hc : SmallFourier.coefficient μ s * growthScale μ = growthScale s :=
    SmallFourier.coefficient_scale μ s
  have hp := (amplitude_pos G _ (standardize_refines G)).ne'
  rw [growthRatio,hu,div_pow,div_eq_iff (pow_ne_zero _ hp),
    growth_sorted_sq H _ hv,growth_sorted_sq G _ (standardize_refines G),growth_mass h a G H hu,
    ← hc,mul_pow,SmallFourier.coefficient_sq]
  ring

theorem growth_top_formula (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d)
    (ht : ∀ i, letters G i ≤ a) :
    growthRatio h a G H = if letterExtends h a G H then
        Real.sqrt (SmallFourier.probability μ s * topGrowthProduct h G a) else 0 := by
  split
  next he =>
    obtain ⟨hu,hv⟩ := growth_refinement h a G H ht he
    rw [← growth_square_top h a G H ht he,Real.sqrt_sq]
    rw [growthRatio,hu]
    exact (div_pos (amplitude_pos H _ hv) (amplitude_pos G _ (standardize_refines G))).le
  next he =>
    exact not_ne_iff.mp (fun hp => he ((growth_top_iff h a G H ht).mp hp))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Swap
section

/-! # Adjacent word swaps in the canonical real Schur matrix -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

theorem delta_swapped (x : Word k d) (i j : Fin k) :
    slots (Equiv.swap i j) (delta x) = delta (x ∘ Equiv.swap i j) := by
  funext y
  have he : y ∘ Equiv.swap i j = x ↔ y = x ∘ Equiv.swap i j := by
    constructor <;> intro h
    · rw [← h]
      funext l
      simp
    · rw [h]
      funext l
      simp
  simp [slots,delta,Pi.single_apply,he]

theorem amplitude_swap (G : SSYT μ d) (P : SYT μ) (hij : i.val+1=j.val) (x : Word k d) :
    amplitude G P (x ∘ Equiv.swap i j) = ∑ T, amplitude G T x * generator μ i j T P := by
  have ht := congrFun (SlotBlocks.slot_action (Equiv.swap i j) (delta x) G) P
  rw [delta_swapped] at ht
  change Canonical.transform (delta (x ∘ Equiv.swap i j)) ⟨μ,G,P⟩ = ∑ T,
    ((young k).rho μ (Equiv.swap i j) P T : ℂ) * Canonical.transform (delta x) ⟨μ,G,T⟩ at ht
  simp only [(young k).adjacent μ i j hij,delta_amplitude] at ht
  apply Complex.ofReal_injective
  rw [ht,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [Tableaux.generator_symmetric,Complex.ofReal_mul,mul_comm]

theorem growth_swap_diag (P : SYT μ) (hij : i.val+1=j.val) :
    generator μ i j P P = (axial P i j : ℝ)⁻¹ := by
  have hn : P.val ≠ P.val.trans (Equiv.swap i j) := by
    intro hE
    have h₁ := Equiv.congr_fun hE (P.val.symm i)
    rw [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.swap_apply_left] at h₁
    omega
  simp [generator,hn]

theorem growth_swap_off (hne : Q ≠ P) (h : Q.val ≠ P.val.trans (Equiv.swap i j)) :
    generator μ i j Q P = 0 := by simp [generator,hne,h]

theorem growth_swap_zero (hij : i.val+1=j.val)
    (ho : ∀ Q : SYT μ, Q.val = P.val.trans (Equiv.swap i j) → amplitude G Q x = 0) :
    (axial P i j : ℝ) * amplitude G P (x ∘ Equiv.swap i j) = amplitude G P x := by
  rw [amplitude_swap G P hij x,Finset.sum_eq_single P]
  · rw [growth_swap_diag P hij]
    have hn : (axial P i j : ℝ) ≠ 0 := by exact_mod_cast Tableaux.axial_ne_zero P hij
    field_simp
  · intro Q _ hn
    by_cases hQ : Q.val = P.val.trans (Equiv.swap i j)
    · rw [ho Q hQ,zero_mul]
    · rw [growth_swap_off hn hQ,mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Exchange
section

/-! # Cancellation of the two Young paths inside an equal-letter block -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

theorem branch_exchange {R S c u : ℝ} (hij : i.val+1=j.val)
    (he : u-c = (axial P i j : ℝ)) (hy : y ∘ Equiv.swap i j = y)
    (hp : R*c*amplitude G P x = S*amplitude G P y)
    (hq : ∀ Q : SYT μ, Q.val = P.val.trans (Equiv.swap i j) →
      R*u*amplitude G Q x = S*amplitude G Q y) :
    R*c*u*amplitude G P (x ∘ Equiv.swap i j) = S*(c+1)*amplitude G P y := by
  have hs (Q : SYT μ) :
      R*c*u*(amplitude G Q x*generator μ i j Q P) =
        c*S*(amplitude G Q y*generator μ i j Q P) +
          if Q=P then S*amplitude G P y else 0 := by
    by_cases ht : Q=P
    · subst Q
      have hn : (axial P i j : ℝ) ≠ 0 := by exact_mod_cast Tableaux.axial_ne_zero P hij
      rw [if_pos rfl,growth_swap_diag P hij]
      calc
        _ = u*(R*c*amplitude G P x)*(axial P i j : ℝ)⁻¹ := by ring
        _ = _ := by rw [hp,show u=c+(axial P i j:ℝ) by linarith];field_simp
    · rw [if_neg ht,add_zero]
      by_cases hw : Q.val=P.val.trans (Equiv.swap i j)
      · calc
          _ = c*(R*u*amplitude G Q x)*generator μ i j Q P := by ring
          _ = _ := by rw [hq Q hw];ring
      · simp [growth_swap_off ht hw]
  have ht := amplitude_swap G P hij y
  rw [hy] at ht
  rw [amplitude_swap G P hij,Finset.mul_sum]
  simp_rw [hs]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← ht]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

def atCell (G : SSYT μ d) (P : SYT μ) (r : Fin k) := G.val (P.val.symm r)
def atContent (P : SYT μ) (r : Fin k) : ℝ := (content (P.val.symm r):ℝ)
def contentGap (P : SYT μ) (r t : Fin k) := atContent P t - atContent P r

theorem contentGap_axial (P : SYT μ) (i j : Fin k) :
    contentGap P i j = (axial P i j : ℝ) := by
  simp [contentGap,atContent,axial]

theorem contentGap_diff (P : SYT μ) (r i j : Fin k) :
    contentGap P r j - contentGap P r i = (axial P i j : ℝ) := by
  rw [← contentGap_axial]
  unfold contentGap
  ring

theorem atCell_swap (h : Q.val = P.val.trans (Equiv.swap i j)) (G : SSYT μ d) (r : Fin k) :
    atCell G Q r = atCell G P (Equiv.swap i j r) := by simp [atCell,h]

theorem contentGap_swap (h : Q.val = P.val.trans (Equiv.swap i j)) (r t : Fin k) :
    contentGap Q r t = contentGap P (Equiv.swap i j r) (Equiv.swap i j t) := by
  simp [contentGap,atContent,h]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Block
section

/-! # Moving one letter through a constant block while preserving the other alphabet levels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

def blockShift (y : Word k d) (i j : Fin k) (b : Fin d) : Word k d :=
  fun t => if t=j then y i else if i≤t ∧ t<j then b else y t

def beforeCut (y : Word k d) (i : Fin k) (b : Fin d) :=
  ∀ t, y t < b ↔ t ≤ i

def constantBlock (y : Word k d) (i j : Fin k) (b : Fin d) :=
  ∀ t, i<t → t≤j → y t=b

theorem blockShift_single (y : Word k d) (i : Fin k) (b : Fin d) : blockShift y i i b = y := by
  funext t
  unfold blockShift
  split_ifs <;> first | subst t;rfl | omega

theorem blockShift_next (y : Word k d) (hip : i≤p) (hpj : p.val+1=j.val) (hy : y j=b) :
    blockShift y i j b = blockShift y i p b ∘ Equiv.swap p j := by
  funext t
  by_cases h₁ : t=p
  · subst t
    rw [Function.comp_apply,Equiv.swap_apply_left,blockShift,blockShift,
      if_neg (by omega : p≠j),if_neg (by omega : j≠p),if_pos (by omega : i≤p ∧ p<j),
      if_neg (by omega : ¬ (i≤j ∧ j<p)),hy]
  by_cases h₂ : t=j
  · subst t
    rw [Function.comp_apply,Equiv.swap_apply_right,blockShift,blockShift,if_pos rfl,if_pos rfl]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₂,blockShift,blockShift,
    if_neg h₁,if_neg h₂]
  split_ifs <;> omega

theorem equal_letter_swap (y : Word k d) (h : y i=y j) :
    y ∘ Equiv.swap i j = y := by
  funext t
  simp only [Function.comp_apply,Equiv.swap_apply_def]
  split_ifs <;> grind

def markCut (b a : Fin d) : Fin 2 := if a<b then 0 else 1

theorem beforeCut_support (hb : beforeCut y i b) (ha : amplitude G P y ≠ 0) (r : Fin k) :
    atCell G P r < b ↔ r ≤ i := by
  unfold beforeCut at hb
  have hm : Monotone (markCut b) := by
    intro a c hac
    unfold markCut
    split_ifs <;> omega
  have hn : Monotone (markCut b ∘ y) := by
    intro a c hac
    simp only [Function.comp_apply,markCut,hb]
    split_ifs <;> omega
  have he := CanonicalGT.amplitude_support G P y (markCut b) hm hn ha (P.val.symm r)
  rw [Equiv.apply_symm_apply] at he
  change markCut b (atCell G P r) = _ at he
  unfold markCut at he
  simp only [hb] at he
  split_ifs at he <;> omega

theorem blockShift_one (hij : i.val+1=j.val) (hb : beforeCut y i b)
    (hy : y j=b) (hg : atCell G P j=b) :
    contentGap P i j * amplitude G P (blockShift y i j b) = amplitude G P y := by
  rw [blockShift_next y le_rfl hij hy,blockShift_single,contentGap_axial]
  apply growth_swap_zero hij
  intro Q hQ
  by_contra hn
  have ht := (beforeCut_support hb hn i).mpr le_rfl
  rw [atCell_swap hQ,Equiv.swap_apply_left,hg] at ht
  exact lt_irrefl _ ht

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Transfer
section

/-! # Closed rational change of row when a letter crosses a horizontal strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

def crossingWeight (P : SYT μ) (i j : Fin k) (z : ℝ) :=
  ∏ r ∈ Finset.Ioo i j, (contentGap P i r + z)

theorem crossingWeight_one (hij : i.val+1=j.val) (P : SYT μ) (z : ℝ) :
    crossingWeight P i j z = 1 := by
  have he : Finset.Ioo i j = ∅ := by
    ext t
    simp only [Finset.mem_Ioo,Finset.notMem_empty,iff_false]
    omega
  rw [crossingWeight,he,Finset.prod_empty]

theorem crossingWeight_succ (hip : i<p) (hpj : p.val+1=j.val) (P : SYT μ) (z : ℝ) :
    crossingWeight P i j z = crossingWeight P i p z * (contentGap P i p + z) := by
  have he : Finset.Ioo i j = insert p (Finset.Ioo i p) := by
    ext t
    simp only [Finset.mem_Ioo,Finset.mem_insert]
    omega
  rw [crossingWeight,he,Finset.prod_insert (by simp),mul_comm]
  rfl

theorem crossingWeight_local (hip : i<p) (hpj : p.val+1=j.val)
    (ht : Q.val = P.val.trans (Equiv.swap p j)) (z : ℝ) :
    crossingWeight Q i p z = crossingWeight P i p z := by
  apply Finset.prod_congr rfl
  intro t ht'
  obtain ⟨_,hlt⟩ := Finset.mem_Ioo.mp ht'
  rw [contentGap_swap ht,Equiv.swap_apply_of_ne_of_ne hip.ne (by omega),
    Equiv.swap_apply_of_ne_of_ne hlt.ne (by omega)]

theorem constantBlock_swap (hip : i<p) (hpj : p.val+1=j.val)
    (ht : Q.val = P.val.trans (Equiv.swap p j)) (hg : constantBlock (atCell G P) i j b) :
    constantBlock (atCell G Q) i p b := by
  intro t hit htp
  rw [atCell_swap ht]
  apply hg <;> simp only [Equiv.swap_apply_def] <;> split_ifs <;> omega

theorem crossing_product {j : Fin k} {P : SYT μ} (hij : i<j) (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (hg : constantBlock (atCell G P) i j b) :
    crossingWeight P i j 0 * contentGap P i j * amplitude G P (blockShift y i j b) =
      crossingWeight P i j 1 * amplitude G P y := by
  by_cases h₁ : i.val+1=j.val
  · rw [crossingWeight_one h₁,crossingWeight_one h₁,one_mul,one_mul]
    exact blockShift_one h₁ hb (hy j hij le_rfl) (hg j hij le_rfl)
  let p : Fin k := ⟨j.val-1,by omega⟩
  have hip : i<p := by change i.val<j.val-1;omega
  have hpj : p.val+1=j.val := by dsimp [p];omega
  have ht : constantBlock y i p b := fun t hi hp => hy t hi (by omega)
  have hu : constantBlock (atCell G P) i p b := fun t hi hp => hg t hi (by omega)
  rw [blockShift_next y hip.le hpj (hy j hij le_rfl),
    crossingWeight_succ hip hpj,crossingWeight_succ hip hpj,add_zero]
  apply branch_exchange hpj (contentGap_diff P i p j)
    (equal_letter_swap y ((hy p hip (by omega)).trans (hy j hij le_rfl).symm))
    (crossing_product hip hb ht hu)
  intro Q hQ
  have hr := crossing_product hip hb ht (constantBlock_swap hip hpj hQ hg)
  rw [crossingWeight_local hip hpj hQ,crossingWeight_local hip hpj hQ,
    contentGap_swap hQ,Equiv.swap_apply_of_ne_of_ne hip.ne hij.ne,Equiv.swap_apply_left] at hr
  exact hr
termination_by j.val
decreasing_by all_goals omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Outside
section

/-! # Projecting out forbidden rows and isolating the off-diagonal Young rotation -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

theorem amplitude_swap_zero (hij : i.val+1=j.val) (hd : amplitude G P x=0)
    (ho : ∀ Q : SYT μ, Q.val=P.val.trans (Equiv.swap i j) → amplitude G Q x=0) :
    amplitude G P (x ∘ Equiv.swap i j)=0 := by
  rw [amplitude_swap G P hij]
  apply Finset.sum_eq_zero
  intro Q _
  by_cases hh : Q=P
  · rw [hh,hd,zero_mul]
  by_cases hw : Q.val=P.val.trans (Equiv.swap i j)
  · rw [ho Q hw,zero_mul]
  · rw [growth_swap_off hh hw,mul_zero]

theorem crossing_outside {j : Fin k} {P : SYT μ} {r : Fin k}
    (hij : i≤j) (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (hr : j<r) (hg : atCell G P r<b) :
    amplitude G P (blockShift y i j b) = 0 := by
  rcases hij.eq_or_lt with he|hl
  · subst j
    rw [blockShift_single]
    by_contra hn
    exact hr.not_ge ((beforeCut_support hb hn r).mp hg)
  let p : Fin k := ⟨j.val-1,by omega⟩
  have hip : i≤p := by change i.val≤j.val-1;omega
  have hpj : p.val+1=j.val := by dsimp [p];omega
  have ht : constantBlock y i p b := fun t hi hp => hy t hi (by omega)
  rw [blockShift_next y hip hpj (hy j hl le_rfl)]
  apply amplitude_swap_zero hpj (crossing_outside hip hb ht (by omega) hg)
  intro Q hQ
  apply crossing_outside hip hb ht (show p<r by omega)
  rwa [atCell_swap hQ,Equiv.swap_apply_of_ne_of_ne (by omega : r≠p) hr.ne']
termination_by j.val
decreasing_by all_goals omega

theorem lower_can_swap (hij : p.val+1=j.val) (hg : atCell G P j<b) (hp : atCell G P p=b) :
    CanSwap P p j := by
  apply (Tableaux.canSwap_iff P hij).mpr
  intro he
  exact hg.not_ge (hp.symm.trans_le (G.property.1 he))

def gapCosine (r : ℝ) := Real.sqrt (1 - (r⁻¹)^2)

theorem crossing_off (hip : i≤p) (hpj : p.val+1=j.val)
    (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (hg : atCell G P j<b) (hQ : Q.val=P.val.trans (Equiv.swap p j)) :
    amplitude G P (blockShift y i j b) =
      amplitude G Q (blockShift y i p b) * gapCosine (contentGap P p j) := by
  have ht : constantBlock y i p b := fun t hi hp => hy t hi (by omega)
  have hz := crossing_outside hip hb ht (show p<j by omega) hg
  rw [blockShift_next y hip hpj (hy j (by omega) le_rfl),amplitude_swap G P hpj,
    Tableaux.generator_apply_swappable P Q p j hQ, hz,zero_mul,zero_add,contentGap_axial]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Slide
section

/-! # The unique legal tableau when the arriving lower letter passes an unchanged strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

def slides (P Q : SYT μ) (i j : Fin k) : Prop :=
  Q.val.symm i=P.val.symm j ∧
    (∀ t, t < i ∨ j<t → Q.val.symm t=P.val.symm t) ∧
    ∀ r t : Fin k, i≤r → t≤j → r.val+1=t.val → Q.val.symm t=P.val.symm r

theorem slides_refl (P : SYT μ) (i : Fin k) : slides P P i i :=
  ⟨rfl,fun _ _ => rfl,by intro r t h₁ h₂ h₃;omega⟩

theorem slides_extend {T : SYT μ} (hip : i≤p) (hpj : p.val+1=j.val)
    (hQ : Q.val=P.val.trans (Equiv.swap p j)) (hT : slides Q T i p) :
    slides P T i j := by
  have he (t : Fin k) : Q.val.symm t = P.val.symm (Equiv.swap p j t) := by simp [hQ]
  refine ⟨?_,?_,?_⟩
  · rw [hT.1,he,Equiv.swap_apply_left]
  · intro t ht
    rw [hT.2.1 t (by omega),he,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · intro r t hr ht hrt
    by_cases h : t=j
    · subst t
      have hp : r=p := by omega
      rw [hT.2.1 j (by omega),he,Equiv.swap_apply_right,hp]
    · rw [hT.2.2 r t hr (by omega) hrt,he,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

def slideFactor (P : SYT μ) (i j : Fin k) :=
  ∏ r ∈ Finset.Ico i j, gapCosine (contentGap P r j)

theorem slideFactor_step (hip : i≤p) (hpj : p.val+1=j.val)
    (hQ : Q.val=P.val.trans (Equiv.swap p j)) :
    slideFactor P i j = slideFactor Q i p * gapCosine (contentGap P p j) := by
  have he : Finset.Ico i j = insert p (Finset.Ico i p) := by
    ext t
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  rw [slideFactor,he,Finset.prod_insert (by simp),mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  have h := (Finset.mem_Ico.mp ht).2
  rw [contentGap_swap hQ,Equiv.swap_apply_of_ne_of_ne h.ne (by omega),Equiv.swap_apply_left]

theorem crossing_slide {j : Fin k} {P : SYT μ}
    (hij : i≤j) (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (hg : atCell G P j<b) (ha : ∀ r, i≤r → r<j → atCell G P r=b) :
    ∃ T : SYT μ, slides P T i j ∧
      amplitude G P (blockShift y i j b) = amplitude G T y * slideFactor P i j := by
  rcases hij.eq_or_lt with he|hl
  · subst j
    exact ⟨P,slides_refl P i,by simp [blockShift_single,slideFactor]⟩
  let p : Fin k := ⟨j.val-1,by omega⟩
  have hip : i≤p := by change i.val≤j.val-1;omega
  have hpj : p.val+1=j.val := by dsimp [p];omega
  let Q : SYT μ := ⟨P.val.trans (Equiv.swap p j),lower_can_swap hpj hg (ha p hip (by omega))⟩
  have hQ : Q.val=P.val.trans (Equiv.swap p j) := rfl
  have ht : constantBlock y i p b := fun t hi hp => hy t hi (by omega)
  have he : atCell G Q p<b := by rwa [atCell_swap hQ,Equiv.swap_apply_left]
  have hu (r : Fin k) (hi : i≤r) (hr : r<p) : atCell G Q r=b := by
    rw [atCell_swap hQ,Equiv.swap_apply_of_ne_of_ne hr.ne (by omega)]
    exact ha r hi (by omega)
  obtain ⟨T,hT,hw⟩ := crossing_slide hip hb ht he hu
  refine ⟨T,slides_extend hip hpj hQ hT,?_⟩
  rw [crossing_off hip hpj hb hy hg hQ,hw,slideFactor_step hip hpj hQ,mul_assoc]
termination_by j.val
decreasing_by omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Gap
section

/-! # Separation of an addable cell from every cell in a maximal-letter strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

theorem top_gap_geometry (h : Covers μ s) (G : SSYT μ d) (c : Cell μ)
    (ht : ∀ v, G.val v ≤ G.val c) :
    content (extra h) ≠ content c := by
  intro he
  unfold content at he
  have hr : (row c).val < (row (extra h)).val := by
    by_contra hn
    exact extra_not_le h c ⟨show (row (extra h)).val ≤ (row c).val by omega,
      show (col (extra h)).val ≤ (col c).val by omega⟩
  have hc : (col c).val < (col (extra h)).val := by omega
  let w : Cell s := ⟨(row (extra h),(col c).castSucc),s.property.2
    (show (row (extra h),(col c).castSucc) ≤ (extra h).val from ⟨le_rfl,hc.le⟩) (extra h).property⟩
  rcases cell_cases h w with ⟨v,hv⟩|hw
  · have hv₁ : (row v).val = (row (extra h)).val := congrArg (fun a => (row a).val) hv
    have hv₂ : (col v).val = (col c).val := congrArg (fun a : Cell s => (col a).val) hv
    exact (ht v).not_gt (G.property.2 c v (Fin.ext hv₂.symm) (show (row c).val < (row v).val by omega))
  · exact hc.ne (congrArg (fun a : Cell s => (col a).val) hw)

theorem top_gap (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (hp : Refines G P)
    (i : Fin k) (ht : ∀ v, letters G v ≤ letters G i) :
    contentGap (grow h P) i.castSucc (Fin.last k) ≠ 0 := by
  rw [contentGap,atContent,atContent,grow_inv,grow_inv_last]
  have hm (c : Cell μ) : G.val c ≤ G.val (P.val.symm i) := by
    rw [← hp,← hp,Equiv.apply_symm_apply]
    exact ht _
  apply sub_ne_zero.mpr
  exact_mod_cast (show content (extra h) ≠ content (old h (P.val.symm i)) from
    top_gap_geometry h G _ hm)

theorem crossing_nonzero (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (hp : Refines G P)
    (i : Fin k) (ht : ∀ v, letters G v ≤ letters G i) :
    crossingWeight (grow h P) i.castSucc (Fin.last k) 0 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro u hu
  have hi := (Finset.mem_Ioo.mp hu).1
  cases u using Fin.lastCases with
  | last => exact (lt_irrefl _ ((Finset.mem_Ioo.mp hu).2)).elim
  | cast j =>
    rw [add_zero,contentGap_axial,SmallFourier.axial_grow]
    have hij : i<j := hi
    have heq : letters G i = letters G j :=
      le_antisymm (Tuple.monotone_sort _ hij.le) (ht j)
    have hh := Strip.strip_separation G P hp i j hij heq
    exact_mod_cast (show axial P i j ≠ 0 by omega)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Insertion
section

/-! # Restricting a sorted reference word at its first maximal letter -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

theorem ratio_on_refinement (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (hp : Refines G P)
    (H : SSYT s d) (a : Fin d) :
    amplitude H (grow h P) (withLetter a (letters G)) =
      growthRatio h a G H * amplitude G P (letters G) := by
  rw [growth_matrix_real,Finset.sum_eq_single G]
  · intro F _ hf
    suffices ht : amplitude F P (letters G)=0 by rw [ht,mul_zero]
    by_contra hn
    have hu := CanonicalGT.amplitude_support F P (letters G) id monotone_id (Tuple.monotone_sort _) hn
    exact hf (Subtype.ext (funext fun c => (hu c).trans (hp c)))
  · exact fun h => (h (Finset.mem_univ _)).elim

def startsTop (G : SSYT μ d) (i : Fin k) :=
  (∀ t, letters G t ≤ letters G i) ∧ (∀ t, t < i → letters G t < letters G i)

def entering (G : SSYT μ d) (a : Fin d) (i : Fin k) : Word (k+1) d :=
  fun t => if t=i.castSucc then a else if t < i.castSucc then withLetter a (letters G) t else letters G i

theorem entering_cut (ht : startsTop G i) (ha : b<letters G i) :
    beforeCut (entering G b i) i.castSucc (letters G i) := by
  intro t
  cases t using Fin.lastCases with
  | last =>
    have he : i.castSucc < Fin.last k := Fin.castSucc_lt_last _
    rw [entering,if_neg he.ne',if_neg he.not_gt]
    exact iff_of_false (lt_irrefl _) he.not_ge
  | cast t =>
    simp only [entering,Fin.castSucc_inj,Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_le_castSucc_iff,withLetter,Fin.snoc_castSucc]
    split_ifs <;> first | exact iff_of_true (ht.2 _ (by omega)) (by omega) | omega

theorem entering_const (G : SSYT μ d) (a : Fin d) (i : Fin k) :
    constantBlock (entering G a i) i.castSucc (Fin.last k) (letters G i) := by
  intro t hit _
  rw [entering,if_neg hit.ne',if_neg hit.not_gt]

theorem entering_shift (ht : startsTop G i) (a : Fin d) :
    blockShift (entering G a i) i.castSucc (Fin.last k) (letters G i) = withLetter a (letters G) := by
  funext t
  cases t using Fin.lastCases with
  | last => rw [blockShift,if_pos rfl,entering,if_pos rfl,withLetter,Fin.snoc_last]
  | cast t =>
    rw [blockShift,if_neg (Fin.castSucc_ne_last _)]
    by_cases h : i≤t
    · rw [if_pos ⟨h,Fin.castSucc_lt_last _⟩,withLetter,Fin.snoc_castSucc]
      exact le_antisymm (Tuple.monotone_sort _ h) (ht.1 _)
    · have he : t.castSucc < i.castSucc := lt_of_not_ge h
      rw [if_neg (fun h₁ => he.not_ge h₁.1),entering,if_neg he.ne,if_pos he]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Highest
section

/-! # Two reduced branch amplitudes across the highest occupied alphabet level -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

def crossingRatio (P : SYT μ) (i j : Fin k) :=
  crossingWeight P i j 1 / (crossingWeight P i j 0 * contentGap P i j)

theorem top_replaced (h : Covers μ s) (hp : Refines G P) (H : SSYT s d)
    (ht : startsTop G i) (ha : b<letters G i)
    (hh : constantBlock (atCell H (grow h P)) i.castSucc (Fin.last k) (letters G i)) :
    growthRatio h b G H = crossingRatio (grow h P) i.castSucc (Fin.last k) *
      (amplitude H (grow h P) (entering G b i) / amplitude G P (letters G)) := by
  have hc := crossing_product (Fin.castSucc_lt_last i) (entering_cut ht ha) (entering_const _ _ _) hh
  rw [entering_shift ht,ratio_on_refinement h G P hp] at hc
  have hu := mul_ne_zero (crossing_nonzero h G P hp i ht.1) (top_gap h G P hp i ht.1)
  have hv := (amplitude_pos G P hp).ne'
  rw [crossingRatio,div_mul_div_comm,eq_div_iff (mul_ne_zero hu hv)]
  exact Eq.trans (by ring) hc

theorem top_retained (h : Covers μ s) (hp : Refines G P) (H : SSYT s d)
    (ht : startsTop G i) (ha : b<letters G i) (hex : H.val (extra h) < letters G i)
    (hh : ∀ t, i≤t → H.val (old h (P.val.symm t))=letters G i) :
    ∃ T : SYT s, slides (grow h P) T i.castSucc (Fin.last k) ∧
      growthRatio h b G H = slideFactor (grow h P) i.castSucc (Fin.last k) *
        (amplitude H T (entering G b i) / amplitude G P (letters G)) := by
  have h₁ : atCell H (grow h P) (Fin.last k)<letters G i := by
    rwa [atCell,grow_inv_last]
  have h₂ (r : Fin (k+1)) (hr : i.castSucc ≤ r) (hu : r<Fin.last k) :
      atCell H (grow h P) r=letters G i := by
    cases r using Fin.lastCases with
    | last => exact (lt_irrefl _ hu).elim
    | cast t => rw [atCell,grow_inv];exact hh t hr
  obtain ⟨T,hT,hw⟩ := crossing_slide (Fin.castSucc_lt_last i).le (entering_cut ht ha)
    (entering_const _ _ _) h₁ h₂
  rw [entering_shift ht,ratio_on_refinement h G P hp] at hw
  refine ⟨T,hT,?_⟩
  rw [← mul_div_assoc,eq_div_iff (amplitude_pos G P hp).ne',hw,mul_comm]

theorem crossingRatio_product (P : SYT μ) (i j : Fin k) :
    crossingRatio P i j =
      (∏ t ∈ Finset.Ioo i j, (contentGap P i t+1)/contentGap P i t) / contentGap P i j := by
  simp only [crossingRatio,crossingWeight,add_zero,Finset.prod_div_distrib,div_div]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Location
section

/-! # Locating the unique lower-level cell in the shifted block from amplitude support alone -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

theorem crossing_location {j : Fin k} {P : SYT μ}
    (hij : i≤j) (hb : beforeCut y i b) (hy : constantBlock y i j b)
    (ha : amplitude G P (blockShift y i j b) ≠ 0) :
    ∃ v : Fin k, i≤v ∧ v≤j ∧ ∀ r : Fin k, atCell G P r < b ↔ r < i ∨ r=v := by
  rcases hij.eq_or_lt with he|hl
  · subst j
    rw [blockShift_single] at ha
    exact ⟨i,le_rfl,le_rfl,fun r => (beforeCut_support hb ha r).trans le_iff_lt_or_eq⟩
  let p : Fin k := ⟨j.val-1,by omega⟩
  have hip : i≤p := by change i.val≤j.val-1;omega
  have hpj : p.val+1=j.val := by dsimp [p];omega
  have ht : constantBlock y i p b := fun t hi hp => hy t hi (by omega)
  rw [blockShift_next y hip hpj (hy j hl le_rfl)] at ha
  by_cases hd : amplitude G P (blockShift y i p b) ≠ 0
  · obtain ⟨v,hv,hp,he⟩ := crossing_location hip hb ht hd
    exact ⟨v,hv,by omega,he⟩
  have hw : ∃ Q : SYT μ, Q.val=P.val.trans (Equiv.swap p j) ∧
      amplitude G Q (blockShift y i p b) ≠ 0 := by
    by_contra! hn
    exact ha (amplitude_swap_zero hpj (not_ne_iff.mp hd) hn)
  obtain ⟨Q,hQ,hx⟩ := hw
  obtain ⟨v,hv,hp,he⟩ := crossing_location hip hb ht hx
  refine ⟨Equiv.swap p j v,?_,?_,?_⟩
  · simp only [Equiv.swap_apply_def];split_ifs <;> omega
  · simp only [Equiv.swap_apply_def];split_ifs <;> omega
  · intro r
    have hu := he (Equiv.swap p j r)
    rw [atCell_swap hQ,Equiv.swap_apply_self] at hu
    rw [hu]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
termination_by j.val
decreasing_by all_goals omega

def overCut (b a : Fin d) : Fin 2 := if a≤b then 0 else 1

theorem amplitude_bounded (hb : ∀ i, x i≤b) (ha : amplitude G P x ≠ 0) (r : Fin k) :
    atCell G P r ≤ b := by
  have hm : Monotone (overCut b) := by
    intro a c hac
    unfold overCut
    split_ifs <;> omega
  have hn : Monotone (overCut b ∘ x) := by
    intro a c _
    simp only [Function.comp_apply,overCut,if_pos (hb _),le_refl]
  have he := CanonicalGT.amplitude_support G P x (overCut b) hm hn ha (P.val.symm r)
  rw [Equiv.apply_symm_apply] at he
  change overCut b (atCell G P r) = _ at he
  unfold overCut at he
  rw [if_pos (hb _)] at he
  split_ifs at he <;> omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Order
section

/-! # An admissible joint refinement placing the replaced cell first within its old strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

def growthKey (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (c : Cell μ) :
    Fin d ×ₗ (Fin d ×ₗ (Fin k ×ₗ Fin k)) :=
  toLex (G.val c,toLex (H.val (old h c),toLex c.val))

theorem growthKey_strict (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) :
    StrictMono (growthKey h G H) := by
  intro a b hab
  exact Prod.Lex.toLex_lt_toLex'.mpr ⟨G.property.1 hab.le,fun _ =>
    Prod.Lex.toLex_lt_toLex'.mpr ⟨H.property.1 ((SmallFourier.old_lt h).mpr hab).le,
      fun _ => Prod.Lex.toLex_strictMono (show a.val < b.val from hab)⟩⟩

def growthOrder (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) : Cell μ ≃ Fin k :=
  (Tableaux.enumerate μ).trans (Tuple.sort (growthKey h G H ∘ (Tableaux.enumerate μ).symm)).symm

theorem growthOrder_mono (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) :
    Monotone (growthKey h G H ∘ (growthOrder h G H).symm) :=
  Tuple.monotone_sort (growthKey h G H ∘ (Tableaux.enumerate μ).symm)

def growthPath (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) : SYT μ :=
  ⟨growthOrder h G H,by
    intro a b hab
    by_contra! h'
    have hn := growthOrder_mono h G H h'
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hn
    exact (growthKey_strict h G H hab).not_ge hn⟩

theorem growthPath_refines (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) :
    Refines G (growthPath h G H) := by
  have hf : Monotone (G.val ∘ (growthOrder h G H).symm) := by
    intro i j hij
    exact (Prod.Lex.toLex_le_toLex'.mp (growthOrder_mono h G H hij)).1
  have hu : G.val ∘ (growthOrder h G H).symm = letters G :=
    Tuple.unique_monotone (f:=G.val ∘ (Tableaux.enumerate μ).symm)
      (σ:=Tuple.sort (growthKey h G H ∘ (Tableaux.enumerate μ).symm)) hf (Tuple.monotone_sort _)
  intro c
  rw [← hu]
  exact congrArg G.val ((growthOrder h G H).symm_apply_apply c)

theorem growthPath_second (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d)
    (hij : i≤j) (he : letters G i = letters G j) :
    atCell H (grow h (growthPath h G H)) i.castSucc ≤
      atCell H (grow h (growthPath h G H)) j.castSucc := by
  have hs : G.val ((growthOrder h G H).symm i) = G.val ((growthOrder h G H).symm j) := by
    change atCell G (growthPath h G H) i = atCell G (growthPath h G H) j
    rw [atCell,atCell,← growthPath_refines h G H,← growthPath_refines h G H,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply,he]
  rw [atCell,atCell,grow_inv,grow_inv]
  exact (Prod.Lex.toLex_le_toLex'.mp
    ((Prod.Lex.toLex_le_toLex'.mp (growthOrder_mono h G H hij)).2 hs)).1

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Dichotomy
section

/-! # Exhaustive support dichotomy at the highest level of a one-letter insertion -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

theorem top_active (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (hp : Refines G P)
    (hr : growthRatio h b G H ≠ 0) :
    amplitude H (grow h P) (withLetter b (letters G)) ≠ 0 := by
  rw [ratio_on_refinement h G P hp]
  exact mul_ne_zero hr (amplitude_pos G P hp).ne'

theorem top_choice (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d)
    (ht : startsTop G i) (ha : b<letters G i) (hr : growthRatio h b G H ≠ 0) :
    let P := growthPath h G H
    (H.val (extra h) < letters G i ∧ ∀ t, i≤t → H.val (old h (P.val.symm t))=letters G i) ∨
      (H.val (extra h) = letters G i ∧
        H.val (old h (P.val.symm i)) < letters G i ∧
        constantBlock (atCell H (grow h P)) i.castSucc (Fin.last k) (letters G i)) := by
  intro P
  have hx := top_active h G H (growthPath_refines h G H) hr
  have hu (q : Fin (k+1)) : withLetter b (letters G) q ≤ letters G i := by
    cases q using Fin.lastCases with
    | last => rw [withLetter,Fin.snoc_last];exact ha.le
    | cast j => rw [withLetter,Fin.snoc_castSucc];exact ht.1 j
  have hw := amplitude_bounded hu hx
  rw [← entering_shift ht] at hx
  obtain ⟨v,hv,_,he⟩ := crossing_location (Fin.castSucc_lt_last i).le (entering_cut ht ha)
    (entering_const _ _ _) hx
  have hh (t : Fin (k+1)) (hit : i.castSucc≤t) (hne : t≠v) :
      atCell H (grow h P) t = letters G i := by
    apply le_antisymm (hw t)
    exact le_of_not_gt (fun hn => ((he t).mp hn).elim hit.not_gt hne)
  have hlow : atCell H (grow h P) v < letters G i := (he v).mpr (.inr rfl)
  cases v using Fin.lastCases with
  | last =>
    left
    rw [atCell,grow_inv_last] at hlow
    refine ⟨hlow,?_⟩
    intro t hit
    have ht' := hh t.castSucc hit (Fin.castSucc_ne_last _)
    rwa [atCell,grow_inv] at ht'
  | cast j =>
    right
    have hj : i≤j := hv
    have hs := growthPath_second h G H hj
      (le_antisymm (Tuple.monotone_sort _ hj) (ht.1 j))
    have hf : atCell H (grow h P) i.castSucc < letters G i := hs.trans_lt hlow
    have hm := (he i.castSucc).mp hf
    obtain rfl : i=j := Fin.castSucc_inj.mp (hm.resolve_left (lt_irrefl _))
    have hn := hh _ (Fin.castSucc_lt_last i).le (Fin.castSucc_ne_last _).symm
    rw [atCell,grow_inv_last] at hn
    rw [atCell,grow_inv] at hf
    exact ⟨hn,hf,fun t hit _ => hh _ hit.le hit.ne'⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Formula
section

/-! # One level of the real reduced Clebsch–Gordan recursion, with explicit cyclic path transport -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

def rolledPath (P : SYT s) (i : Fin k) : SYT s :=
  let u := P.val.trans (SmallFourier.cycle i.castSucc)
  if h : StrictMono u then ⟨u,h⟩ else P

theorem rolls_eq {P Q : SYT s} (hs : slides P Q i.castSucc (Fin.last k)) :
    rolledPath P i = Q := by
  have he : P.val.trans (SmallFourier.cycle i.castSucc) = Q.val := by
    apply Equiv.ext
    intro c
    obtain ⟨t,rfl⟩ := P.val.symm.surjective c
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
    apply Q.val.symm.injective
    rw [Equiv.symm_apply_apply]
    cases t using Fin.lastCases with
    | last => rw [SmallFourier.cycle_last];exact hs.1
    | cast r =>
      rw [SmallFourier.cycle_cast]
      rcases lt_or_ge r.castSucc i.castSucc with hr|hr
      · rw [Fin.succAbove_of_castSucc_lt _ _ hr]
        exact hs.2.1 _ (.inl hr)
      · rw [Fin.succAbove_of_le_castSucc _ _ hr]
        exact hs.2.2 r.castSucc r.succ hr (Fin.le_last _) rfl
  simp only [rolledPath,he,dif_pos Q.property]

def topKept (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (i : Fin k) :=
  H.val (extra h) < letters G i ∧
    ∀ t, i≤t → H.val (old h ((growthPath h G H).val.symm t)) = letters G i

def topMoved (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (i : Fin k) :=
  constantBlock (atCell H (grow h (growthPath h G H))) i.castSucc (Fin.last k) (letters G i)

def lowerBranch (h : Covers μ s) (b : Fin d) (G : SSYT μ d) (H : SSYT s d) (i : Fin k) :=
  let P := growthPath h G H
  let T := grow h P
  let y := entering G b i
  let z := amplitude G P (letters G)
  if topKept h G H i then
    slideFactor T i.castSucc (Fin.last k) * (amplitude H (rolledPath T i) y / z)
  else if topMoved h G H i then
    crossingRatio T i.castSucc (Fin.last k) * (amplitude H T y / z)
  else 0

theorem growth_lower_formula (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d)
    (ht : startsTop G i) (ha : b<letters G i) :
    growthRatio h b G H = lowerBranch h b G H i := by
  unfold lowerBranch
  dsimp only
  have hp := growthPath_refines h G H
  split
  next hk =>
    obtain ⟨T,hT,he⟩ := top_retained h hp H ht ha hk.1 hk.2
    rw [rolls_eq hT]
    exact he
  next hk =>
    split
    next hm => exact top_replaced h hp H ht ha hm
    next hm =>
      by_contra hn
      rcases top_choice h G H ht ha hn with he|he
      · exact hk he
      · exact hm he.2.2

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Terminal
section

/-! # Sorted leaves and the threshold test immediately above an active strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

def ratioTerminal (G : SSYT μ d) (P : SYT μ) (x : Word k d) : ℝ :=
  if atCell G P = x then growthScale μ * Real.sqrt (Strip.mass G P) else 0

theorem amplitude_terminal (G : SSYT μ d) (P : SYT μ) (x : Word k d) (hx : Monotone x) :
    amplitude G P x = ratioTerminal G P x := by
  rw [ratioTerminal]
  split
  next he =>
    have hr (c : Cell μ) : x (P.val c) = G.val c := by
      rw [← he,atCell,Equiv.symm_apply_apply]
    have hs : x = letters G := by
      let σ := P.val.symm.trans (standardize G).val
      have h₁ : x = letters G ∘ σ := by
        funext t
        obtain ⟨c,rfl⟩ := P.val.surjective t
        simp only [Function.comp_apply,σ,Equiv.trans_apply,Equiv.symm_apply_apply,
          standardize_refines G c,hr c]
      exact h₁.trans (Tuple.unique_monotone (f:=letters G) (σ:=σ)
        (τ:=Equiv.refl _) (h₁ ▸ hx) (Tuple.monotone_sort _))
    rw [hs] at hr ⊢
    have hu := growth_sorted_sq G P hr
    have h₀ : 0≤growthScale μ := Real.sqrt_nonneg _
    rw [← Real.sqrt_sq (amplitude_pos G P hr).le,hu,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h₀]
  next he =>
    by_contra hn
    have hh := CanonicalGT.amplitude_support G P x id monotone_id hx hn
    exact he (funext fun t => (hh (P.val.symm t)).trans (congrArg x (Equiv.apply_symm_apply _ _)))

theorem amplitude_before (hb : ∀ t, x t≤b ↔ t≤j) (ha : amplitude G P x ≠ 0) (r : Fin k) :
    atCell G P r ≤ b ↔ r≤j := by
  have hm : Monotone (overCut b) := by
    intro a c hac
    unfold overCut
    split_ifs <;> omega
  have hn : Monotone (overCut b ∘ x) := by
    intro a c hac
    simp only [Function.comp_apply,overCut,hb]
    split_ifs <;> omega
  have he := CanonicalGT.amplitude_support G P x (overCut b) hm hn ha (P.val.symm r)
  rw [Equiv.apply_symm_apply] at he
  change overCut b (atCell G P r) = _ at he
  simp only [overCut,hb] at he
  split_ifs at he <;> omega

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Pivot
section

/-! # Selecting the next lower strip by its first equal-letter position -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def insertionWord (x : Word k d) (j : Fin k) : Prop :=
  (∀ r t, r≤t → t≠j → x r ≤ x t) ∧ (∀ r t, r<j → j<t → x r < x t)

def beforePeak (x : Word k d) (i j : Fin k) : Prop :=
  i<j ∧ x j < x i ∧ (∀ t, t < i → x t < x i) ∧ (∀ t, i≤t → t<j → x t=x i)

theorem peak_exists (hx : insertionWord x j) (hm : ¬ Monotone x) : ∃ i, beforePeak x i j := by
  have hh : ∃ r, r<j ∧ x j < x r := by
    by_contra! hn
    apply hm
    intro a c hac
    by_cases he : c=j
    · subst c
      rcases hac.eq_or_lt with rfl|hl
      · exact le_rfl
      · exact hn _ hl
    exact hx.1 a c hac he
  obtain ⟨r,hr,hy⟩ := hh
  let p : Fin k := ⟨j.val-1,by omega⟩
  have hp : p<j := by change j.val-1<j.val;omega
  have hq (t : Fin k) (ht : t<j) : x t ≤ x p :=
    hx.1 t p (show t.val≤j.val-1 by omega) hp.ne
  let U := Finset.univ.filter (fun t => t<j ∧ x t=x p)
  have hu : U.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,rfl⟩⟩
  let i := U.min' hu
  obtain ⟨hi,he⟩ := (Finset.mem_filter.mp (U.min'_mem hu)).2
  refine ⟨i,hi,hy.trans_le ((hq r hr).trans_eq he.symm),?_,?_⟩
  · intro t ht
    refine lt_of_le_of_ne (hx.1 t i ht.le hi.ne) ?_
    intro ht'
    exact ht.not_ge (U.min'_le t (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ht.trans hi,ht'.trans he⟩))
  · intro t ht ht'
    exact le_antisymm ((hq _ ht').trans_eq he.symm) (hx.1 _ _ ht ht'.ne)

theorem single_peak (hx : beforePeak x i j) (hy : beforePeak x t j) : i=t := by
  rcases lt_trichotomy i t with h|h|h
  · exact ((hy.2.2.1 i h).ne (hx.2.2.2 t h.le hy.1).symm).elim
  · exact h
  · exact ((hx.2.2.1 t h).ne (hy.2.2.2 i h.le hx.1).symm).elim

def insertShift (x : Word k d) (i j : Fin k) : Word k d :=
  fun t => if t=i then x j else if t=j then x i else x t

theorem insertShift_restore (hp : beforePeak x i j) :
    blockShift (insertShift x i j) i j (x i) = x := by
  funext t
  unfold blockShift insertShift
  by_cases ht : t=j
  · subst t
    simp
  rw [if_neg ht]
  split
  next hm => exact (hp.2.2.2 _ hm.1 hm.2).symm
  next hm => rw [if_neg (by have := hp.1;omega)]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Shift
section

/-! # Invariants for descending through successively lower alphabet levels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

theorem peak_top (hx : insertionWord x j) (hp : beforePeak x i j) (t : Fin k) :
    x t ≤ x i ↔ t≤j := by
  rcases lt_trichotomy t j with h|h|h
  · obtain ⟨_,_,h₁,h₂⟩ := hp
    rcases lt_or_ge t i with ht|ht
    · exact iff_of_true (h₁ t ht).le h.le
    · exact iff_of_true (h₂ t ht h).le h.le
  · subst t
    exact iff_of_true hp.2.1.le le_rfl
  · exact iff_of_false (hx.2 i t hp.1 h).not_ge h.not_ge

theorem insertShift_left (hp : beforePeak x i j) (ht : t < i) :
    insertShift x i j t = x t := by
  rw [insertShift,if_neg ht.ne,if_neg (ht.trans hp.1).ne]

theorem insertShift_above (hp : beforePeak x i j) (ht : j<t) :
    insertShift x i j t = x t := by
  rw [insertShift,if_neg (hp.1.trans ht).ne',if_neg ht.ne']

theorem insertShift_const (hp : beforePeak x i j) :
    constantBlock (insertShift x i j) i j (x i) := by
  intro r hr ht
  rw [insertShift,if_neg hr.ne']
  split
  · rfl
  next h => exact hp.2.2.2 r hr.le (lt_of_le_of_ne ht h)

theorem insertShift_cut (hx : insertionWord x j) (hp : beforePeak x i j) :
    beforeCut (insertShift x i j) i (x i) := by
  intro r
  rcases lt_trichotomy r i with h|h|h
  · rw [insertShift_left hp h]
    exact iff_of_true (hp.2.2.1 r h) h.le
  · subst r
    rw [insertShift,if_pos rfl]
    exact iff_of_true hp.2.1 le_rfl
  · rcases le_or_gt r j with hr|hr
    · rw [insertShift_const hp r h hr]
      exact iff_of_false (lt_irrefl _) h.not_ge
    · rw [insertShift_above hp hr]
      exact iff_of_false (hx.2 i r hp.1 hr).not_gt h.not_ge

theorem insertShift_word (hx : insertionWord x j) (hp : beforePeak x i j) :
    insertionWord (insertShift x i j) i := by
  have le (r : Fin k) (hr : r≤j) : insertShift x i j r ≤ x i := by
    rcases le_or_gt r i with h|h
    · exact ((insertShift_cut hx hp r).mpr h).le
    · exact (insertShift_const hp _ h hr).le
  constructor
  · intro r t hrt ht
    rcases lt_or_gt_of_ne ht with hti|hti
    · rw [insertShift_left hp hti,insertShift_left hp (hrt.trans_lt hti)]
      exact hx.1 r t hrt (hti.trans hp.1).ne
    rcases le_or_gt t j with htj|htj
    · rw [insertShift_const hp _ hti htj]
      exact le r (hrt.trans htj)
    rw [insertShift_above hp htj]
    rcases le_or_gt r j with hr|hr
    · exact (le r hr).trans (hx.2 _ _ hp.1 htj).le
    · rw [insertShift_above hp hr]
      exact hx.1 _ _ hrt htj.ne'
  · intro r t hr ht
    exact ((insertShift_cut hx hp r).mpr hr.le).trans_le
      (le_of_not_gt (fun h => ht.not_ge ((insertShift_cut hx hp t).mp h)))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Invariant
section

/-! # The old path is column-strict and resolves equal letters by the destination tableau -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def insertionPath (x : Word k d) (G : SSYT μ d) (P : SYT μ) (j : Fin k) :=
  (∀ r t : Fin k, r<t → t<j → x r = x t →
    col (P.val.symm r) ≠ col (P.val.symm t)) ∧
  ∀ r t : Fin k, r<t → t<j → x r = x t → atCell G P r ≤ atCell G P t

theorem insertionPath_move (hp : beforePeak x i j) (hu : insertionPath x G P j)
    (he : ∀ t, t < i → Q.val.symm t = P.val.symm t) :
    insertionPath (insertShift x i j) G Q i := by
  constructor
  · intro r t hr ht h
    rw [insertShift_left hp ht,insertShift_left hp (hr.trans ht)] at h
    rw [he _ ht,he _ (hr.trans ht)]
    exact hu.1 r t hr (ht.trans hp.1) h
  · intro r t hr ht h
    rw [insertShift_left hp ht,insertShift_left hp (hr.trans ht)] at h
    rw [atCell,atCell,he _ ht,he _ (hr.trans ht)]
    exact hu.2 r t hr (ht.trans hp.1) h

theorem insertionPath_initial (h : Covers μ s) (G : SSYT μ d) (H : SSYT s d) (a : Fin d) :
    insertionPath (withLetter a (letters G)) H (grow h (growthPath h G H)) (Fin.last k) := by
  let P := growthPath h G H
  have hp := growthPath_refines h G H
  constructor
  · intro r t hr ht he
    cases t using Fin.lastCases with
    | last => exact (lt_irrefl _ ht).elim
    | cast t =>
      cases r using Fin.lastCases with
      | last => exact ((Fin.le_last _).not_gt hr).elim
      | cast r =>
        rw [withLetter,Fin.snoc_castSucc,Fin.snoc_castSucc] at he
        rw [grow_inv,grow_inv]
        intro hc
        have hcol : col (P.val.symm r) = col (P.val.symm t) :=
          Fin.ext (congrArg (fun z : Fin (k+1) => z.val) hc)
        have hh : G.val (P.val.symm r) = G.val (P.val.symm t) := by
          rw [← hp,← hp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,he]
        exact (show r<t from hr).ne
          (P.val.symm.injective (Tableaux.equal_letter_strip G _ _ hh hcol))
  · intro r t hr ht he
    cases t using Fin.lastCases with
    | last => exact (lt_irrefl _ ht).elim
    | cast t =>
      cases r using Fin.lastCases with
      | last => exact ((Fin.le_last _).not_gt hr).elim
      | cast r =>
        rw [withLetter,Fin.snoc_castSucc,Fin.snoc_castSucc] at he
        exact growthPath_second h G H (show r≤t from hr.le) he

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Strip Gap
section

/-! # No zero denominators on any recursively encountered strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

theorem active_gap (hp : beforePeak x i j) (hu : insertionPath x G P j)
    (hit : i<t) (htj : t≤j) : contentGap P i t ≠ 0 := by
  rw [contentGap,atContent,atContent]
  apply sub_ne_zero.mpr
  suffices hc : content (P.val.symm t) ≠ content (P.val.symm i) by exact_mod_cast hc
  intro he
  unfold content at he
  have hn : ¬ P.val.symm t ≤ P.val.symm i := by
    intro hle
    have ht := P.property.monotone hle
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ht
    exact hit.not_ge ht
  have hr : row (P.val.symm i) < row (P.val.symm t) := by
    by_contra h
    exact hn ⟨le_of_not_gt h,
      show col (P.val.symm t) ≤ col (P.val.symm i) by omega⟩
  have hc : col (P.val.symm i) < col (P.val.symm t) := by omega
  let u : Cell μ := ⟨(row (P.val.symm t),col (P.val.symm i)), μ.property.2
    (show (row (P.val.symm t),col (P.val.symm i)) ≤ (P.val.symm t).val from ⟨le_rfl,hc.le⟩)
      (P.val.symm t).property⟩
  have hu₁ : P.val.symm i < u :=
    lt_of_le_not_ge ⟨hr.le,le_rfl⟩ (fun h => hr.not_ge h.1)
  have hu₂ : u < P.val.symm t :=
    lt_of_le_not_ge ⟨le_rfl,hc.le⟩ (fun h => hc.not_ge h.2)
  have h₁ := P.property hu₁
  have h₂ := P.property hu₂
  rw [Equiv.apply_symm_apply] at h₁ h₂
  have h₃ := h₂.trans_le htj
  have heq := hu.1 i (P.val u) h₁ h₃ (hp.2.2.2 _ h₁.le h₃).symm
  rw [Equiv.symm_apply_apply] at heq
  exact heq rfl

theorem active_crossing (hp : beforePeak x i j) (hu : insertionPath x G P j) :
    crossingWeight P i j 0 * contentGap P i j ≠ 0 := by
  apply mul_ne_zero _ (active_gap hp hu hp.1 le_rfl)
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  obtain ⟨hi,hj⟩ := Finset.mem_Ioo.mp ht
  rw [add_zero]
  exact active_gap hp hu hi hj.le

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Rotate
section

/-! # Explicit interior cycle used by the insertion recurrence -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def turnIndex (i j t : Fin k) : Fin k :=
  if t=j then i else if h : i≤t ∧ t<j then ⟨t.val+1,Nat.lt_of_le_of_lt (show t.val+1≤j.val from h.2) j.isLt⟩ else t

theorem turnIndex_injective (hij : i≤j) : Function.Injective (turnIndex i j) := by
  intro r t h
  have ht := congrArg Fin.val h
  clear h
  unfold turnIndex at ht
  simp only [apply_ite Fin.val,apply_dite Fin.val] at ht
  split_ifs at ht <;> omega

def turnSegment (i j : Fin k) : Perm k :=
  if h : i≤j then Equiv.ofBijective (turnIndex i j)
    (Finite.injective_iff_bijective.mp (turnIndex_injective h)) else 1

def rotated (P : SYT μ) (i j : Fin k) : SYT μ :=
  let Q := P.val.trans (turnSegment i j)
  if h : StrictMono Q then ⟨Q,h⟩ else P

theorem slide_rotate (hij : i≤j) (hs : slides P Q i j) : rotated P i j = Q := by
  have he : P.val.trans (turnSegment i j) = Q.val := by
    apply Equiv.ext
    intro c
    obtain ⟨t,rfl⟩ := P.val.symm.surjective c
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
    apply Q.val.symm.injective
    rw [Equiv.symm_apply_apply,turnSegment,dif_pos hij]
    change Q.val.symm (turnIndex i j t) = P.val.symm t
    unfold turnIndex
    split
    next ht => rw [ht,hs.1]
    next ht =>
      split
      next ha => exact hs.2.2 t _ ha.1 (show t.val+1≤j.val from ha.2) rfl
      next ha => exact hs.2.1 _ (by omega)
  simp only [rotated,he,dif_pos Q.property]

theorem rotated_before (hij : i≤j) (P : SYT μ) (ht : t < i) :
    (rotated P i j).val.symm t = P.val.symm t := by
  have he : turnSegment i j t=t := by
    rw [turnSegment,dif_pos hij]
    change turnIndex i j t = t
    rw [turnIndex,if_neg (ht.trans_le hij).ne,dif_neg (fun h => ht.not_ge h.1)]
  unfold rotated
  dsimp only
  split
  · change P.val.symm ((turnSegment i j).symm t) = _
    rw [(turnSegment i j).symm_apply_eq.mpr he.symm]
  · rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Kernel
section

/-! # A single arithmetic transition applies at every letter level -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def keepStrip (x : Word k d) (G : SSYT μ d) (P : SYT μ) (i j : Fin k) :=
  atCell G P j < x i ∧ ∀ t, i≤t → t<j → atCell G P t = x i

def stripMultiplier (x : Word k d) (G : SSYT μ d) (P : SYT μ) (i j : Fin k) : ℝ :=
  if keepStrip x G P i j then slideFactor P i j
  else if constantBlock (atCell G P) i j (x i) then crossingRatio P i j else 0

def stripPath (x : Word k d) (G : SSYT μ d) (P : SYT μ) (i j : Fin k) :=
  if keepStrip x G P i j then rotated P i j else P

theorem active_choice (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) (ha : amplitude G P x ≠ 0) :
    keepStrip x G P i j ∨ constantBlock (atCell G P) i j (x i) := by
  have hw := amplitude_before (peak_top hx hp) ha
  rw [← insertShift_restore hp] at ha
  obtain ⟨v,hv,hj,he⟩ := crossing_location hp.1.le (insertShift_cut hx hp) (insertShift_const hp) ha
  have hh (t : Fin k) (hit : i≤t) (htj : t≤j) (hne : t≠v) : atCell G P t=x i := by
    apply le_antisymm ((hw t).mpr htj)
    exact le_of_not_gt (fun h => ((he t).mp h).elim hit.not_gt hne)
  have hlow : atCell G P v < x i := (he v).mpr (.inr rfl)
  rcases hj.eq_or_lt with h|h
  · subst v
    exact .inl ⟨hlow,fun t hi ht => hh t hi ht.le ht.ne⟩
  have heq : i=v := by
    rcases hv.eq_or_lt with h₀|h₀
    · exact h₀
    · have hl := hu.2 i v h₀ h (hp.2.2.2 v hv h).symm
      exact ((he i).mp (hl.trans_lt hlow)).resolve_left (lt_irrefl _)
  subst v
  exact .inr (fun t hi ht => hh t hi.le ht hi.ne')

theorem stripPath_valid (hp : beforePeak x i j) (hu : insertionPath x G P j) :
    insertionPath (insertShift x i j) G (stripPath x G P i j) i := by
  apply insertionPath_move hp hu
  intro t ht
  unfold stripPath
  split
  · exact rotated_before hp.1.le P ht
  · rfl

theorem strip_transition (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) :
    amplitude G P x =
      stripMultiplier x G P i j * amplitude G (stripPath x G P i j) (insertShift x i j) := by
  have hb := insertShift_cut hx hp
  have hy := insertShift_const hp
  by_cases ht : keepStrip x G P i j
  · obtain ⟨T,hT,he⟩ := crossing_slide hp.1.le hb hy ht.1 ht.2
    rw [insertShift_restore hp] at he
    rw [stripMultiplier,if_pos ht,stripPath,if_pos ht,slide_rotate hp.1.le hT,mul_comm]
    exact he
  rw [stripMultiplier,if_neg ht,stripPath,if_neg ht]
  split
  next hc =>
    have hh := crossing_product hp.1 hb hy hc
    rw [insertShift_restore hp] at hh
    rw [crossingRatio,div_mul_eq_mul_div,eq_div_iff (active_crossing hp hu),mul_comm]
    exact hh
  next hc =>
    rw [zero_mul]
    exact not_ne_iff.mp (fun h => hc ((active_choice hx hp hu h).resolve_left ht))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Arithmetic
section

/-! # Eliminating the word amplitudes by a finite strip descent of depth at most the alphabet size -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def peakSet (x : Word k d) (j : Fin k) := Finset.univ.filter (fun i => beforePeak x i j)

theorem peakSet_mem (h : (peakSet x j).Nonempty) :
    beforePeak x ((peakSet x j).min' h) j := (Finset.mem_filter.mp ((peakSet x j).min'_mem h)).2

theorem peakSet_empty (hx : insertionWord x j) (h : ¬ (peakSet x j).Nonempty) :
    Monotone x := by
  by_contra hm
  obtain ⟨i,hi⟩ := peak_exists hx hm
  exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

def stripBase (G : SSYT μ d) (P : SYT μ) (x : Word k d) : ℝ :=
  if atCell G P = x then Real.sqrt (Strip.mass G P) else 0

noncomputable def stripDescent (G : SSYT μ d) : ℕ → SYT μ → Word k d → Fin k → ℝ
  | 0, P, x, _ => stripBase G P x
  | m+1, P, x, j =>
    if h : (peakSet x j).Nonempty then
      let i := (peakSet x j).min' h
      stripMultiplier x G P i j * stripDescent G m (stripPath x G P i j) (insertShift x i j) i
    else stripBase G P x

theorem strip_terminal (G : SSYT μ d) (P : SYT μ) (x : Word k d) (hx : Monotone x) :
    amplitude G P x = growthScale μ * stripBase G P x := by
  rw [amplitude_terminal G P x hx,ratioTerminal,stripBase]
  split <;> simp

theorem strip_descent_exact (m : ℕ) (hx : insertionWord x j) (hu : insertionPath x G P j)
    (hm : ∀ t, t<j → (x t).val<m) :
    amplitude G P x = growthScale μ * stripDescent G m P x j := by
  induction m generalizing x P j with
  | zero =>
    rw [stripDescent]
    apply strip_terminal
    apply peakSet_empty hx
    intro h
    exact (Nat.not_lt_zero _) (hm _ (peakSet_mem h).1)
  | succ m ih =>
    rw [stripDescent]
    split
    next h =>
      let i := (peakSet x j).min' h
      have hp : beforePeak x i j := peakSet_mem h
      have hh : ∀ t, t < i → ((insertShift x i j) t).val < m := by
        intro t ht
        rw [insertShift_left hp ht]
        have h₁ := hp.2.2.1 t ht
        have h₂ := hm _ hp.1
        omega
      rw [strip_transition hx hp hu,
        ih (insertShift_word hx hp) (stripPath_valid hp hu) hh,mul_left_comm]
    next h => exact strip_terminal _ _ _ (peakSet_empty hx h)

theorem insertionWord_last (G : SSYT μ d) (a : Fin d) :
    insertionWord (withLetter a (letters G)) (Fin.last k) := by
  constructor
  · intro r t hr ht
    cases t using Fin.lastCases with
    | last => exact (ht rfl).elim
    | cast t =>
      cases r using Fin.lastCases with
      | last => exact ((Fin.castSucc_lt_last _).not_ge hr).elim
      | cast r =>
        rw [withLetter,Fin.snoc_castSucc,Fin.snoc_castSucc]
        exact Tuple.monotone_sort _ (show r≤t from hr)
  · intro _ t _ ht
    exact ((Fin.le_last t).not_gt ht).elim

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Evaluation
section

/-! # A canonical real orthogonal CG matrix evaluated without symmetric-group Fourier sums -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

variable {t : Fin k}

def evaluatedGrowth (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) : ℝ :=
  let P := growthPath h G H
  SmallFourier.coefficient μ s *
    stripDescent H d (grow h P) (withLetter a (letters G)) (Fin.last k) / Real.sqrt (Strip.mass G P)

theorem growth_evaluated (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    growthRatio h a G H = evaluatedGrowth h a G H := by
  let P := growthPath h G H
  have hp : Refines G P := growthPath_refines h G H
  have he := ratio_on_refinement h G P hp H a
  have hx := strip_descent_exact d (insertionWord_last G a) (insertionPath_initial h G H a)
    (fun t _ => Fin.isLt _)
  have hs : atCell G P = letters G := by
    funext r
    rw [atCell,← hp,Equiv.apply_symm_apply]
  have hw := strip_terminal G P (letters G) (Tuple.monotone_sort _)
  rw [stripBase,if_pos hs] at hw
  have hz : 0<growthScale μ := by
    have := SmallFourier.dim_pos μ
    unfold growthScale
    positivity
  have hc : SmallFourier.coefficient μ s * growthScale μ = growthScale s :=
    SmallFourier.coefficient_scale μ s
  have hu := (Real.sqrt_pos.mpr (Strip.mass_positive G P hp)).ne'
  rw [hw] at he
  rw [← hc] at hx
  unfold evaluatedGrowth
  dsimp only
  rw [eq_div_iff hu]
  apply mul_left_cancel₀ hz.ne'
  calc
    _ = growthRatio h a G H * (growthScale μ * Real.sqrt (Strip.mass G P)) := by ring
    _ = _ := by rw [← he,hx];ring

def evaluatedCG (μ : Shape k) (d : ℕ) : Matrix (LetterResults μ d) (LetterChoices μ d) ℝ :=
  Matrix.of fun r j => evaluatedGrowth r.1.property j.2 j.1 r.2

theorem evaluatedCG_apply (r : LetterResults μ d) (j : LetterChoices μ d) :
    evaluatedCG μ d r j = letterBranch r j :=
  (growth_evaluated _ _ _ _).symm

theorem evaluatedCG_orthogonal (μ : Shape k) (d : ℕ) :
    (evaluatedCG μ d).transpose * evaluatedCG μ d = 1 ∧
      evaluatedCG μ d * (evaluatedCG μ d).transpose = 1 := by
  constructor
  · ext r t
    simp only [Matrix.mul_apply,Matrix.transpose_apply,evaluatedCG_apply,Matrix.one_apply]
    exact letter_branch_columns _ _
  · ext r t
    simp only [Matrix.mul_apply,Matrix.transpose_apply,evaluatedCG_apply,Matrix.one_apply]
    exact letter_branch_rows _ _

theorem evaluatedCG_step (h : Covers μ s) (a : Fin d) (H : SSYT s d)
    (P : SYT μ) (x : Word k d) :
    amplitude H (grow h P) (withLetter a x) =
      ∑ G : SSYT μ d, evaluatedCG μ d ⟨⟨s,h⟩,H⟩ (G,a) * amplitude G P x := by
  rw [growth_matrix_real]
  exact Finset.sum_congr rfl (fun G _ => congrArg (· * amplitude G P x)
    (evaluatedCG_apply ⟨⟨s,h⟩,H⟩ (G,a)).symm)

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Corners
section

/-! # The Plancherel factor as a product of adjacent row-length ratios -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

def safeGap (z : ℝ) : ℝ := if z=0 then 1 else z

theorem safeGap_ne (z : ℝ) : safeGap z ≠ 0 := by
  unfold safeGap
  split <;> simp_all

def rowDelta (L : ℕ → ℕ) (z : ℝ) (r : ℕ) :=
  safeGap (z + r + 1 - L r) / safeGap (z + r + 1 - L (r+1))

def rowPlancherel (L : ℕ → ℕ) (z : ℝ) (m : ℕ) :=
  (safeGap (z - L 0))⁻¹ * ∏ r ∈ Finset.range m, rowDelta L z r

theorem chain_content (μ : Shape k) (j : Option (Down μ)) :
    SmallCorner.x (chain μ j) = fresh (nextRow j) := by
  change fresh ((SmallCorner.rows μ).symm (SmallCorner.rows μ (nextRow j))) = _
  rw [Equiv.symm_apply_apply]

theorem rowPlancherel_corners (μ : Shape k) (z : ℝ) :
    rowPlancherel (lengths μ) z k =
      (∏ j : Down μ, safeGap (z-SmallCorner.y j)) / ∏ t : Up μ, safeGap (z-SmallCorner.x t) := by
  rw [rowPlancherel,← Fin.prod_univ_eq_prod_range,← (chain μ).prod_comp
    (fun t => safeGap (z-SmallCorner.x t)),Fintype.prod_option]
  have h₀ : SmallCorner.x (chain μ none) = lengths μ 0 := by
    rw [chain_content]
    simp [fresh,nextRow]
  rw [h₀,← div_div,div_eq_inv_mul _ (safeGap _),mul_div_assoc,← Finset.prod_div_distrib]
  congr 1
  symm
  apply Fintype.prod_of_injective Subtype.val Subtype.val_injective
  · intro r hr
    have he : lengths μ (r.val+1) = lengths μ r.val :=
      le_antisymm (lengths_mono μ (Nat.le_succ _))
        (le_of_not_gt (fun h => hr ⟨⟨r,h⟩,rfl⟩))
    rw [rowDelta,he,div_self (safeGap_ne _)]
  · intro r
    rw [rowDelta,chain_content]
    simp only [fresh,nextRow,Fin.val_succ,SmallCorner.y,Nat.cast_add,Nat.cast_one]
    ring_nf

theorem rowPlancherel_shape (u : Up μ) :
    SmallFourier.probability μ u.val = rowPlancherel (lengths μ) (SmallCorner.x u) k := by
  rw [SmallDimension.probability_eq,rowPlancherel_corners]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    exact (if_neg (sub_ne_zero.mpr (SmallCorner.separate u j))).symm
  · rw [← Finset.mul_prod_erase _ (Finset.mem_univ u) (f:=fun t => safeGap (SmallCorner.x u - SmallCorner.x t))]
    rw [sub_self,show safeGap 0=1 by simp [safeGap],one_mul]
    apply Finset.prod_congr rfl
    intro t ht
    have he := (Finset.mem_erase.mp ht).1.symm
    exact (if_neg (sub_ne_zero.mpr ((SmallCorner.x_injective μ).ne he))).symm

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Rows Charge
section

/-! # Telescoping the Plancherel charge over every occupied row -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

theorem rowPlancherel_stable (μ : Shape k) (z : ℝ) (hm : Tableaux.height μ ≤ m)
    (hn : m≤n) :
    rowPlancherel (lengths μ) z m = rowPlancherel (lengths μ) z n := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ih,rowPlancherel,rowPlancherel,Finset.prod_range_succ]
    have he : rowDelta (lengths μ) z n = 1 := by
      rw [rowDelta,lengths_zero μ _ (hm.trans hn),lengths_zero μ _ (by omega),
        div_self (safeGap_ne _)]
    rw [he,mul_one]

theorem rowPlancherel_eval (h : Covers μ s) (hd : Tableaux.height μ ≤ d) :
    SmallFourier.probability μ s = rowPlancherel (lengths μ) (content (extra h)) d := by
  let u : Up μ := ⟨s,h⟩
  have hu : (content (extra h):ℝ) = SmallCorner.x u := SmallCorner.extra_content u
  have hk : Tableaux.height μ ≤ k := Finset.sup_le (fun c _ => c.1.isLt)
  rw [hu,rowPlancherel_shape u]
  exact (rowPlancherel_stable μ _ hk (le_max_left k d)).trans
    (rowPlancherel_stable μ _ hd (le_max_right k d)).symm

def gapStep (z : ℝ) := safeGap z / safeGap (z+1)
def cornerCell (z : ℝ) := safeGap z ^ 2 / (safeGap (z+1) * safeGap (z-1))

theorem gapStep_ne (z : ℝ) : gapStep z ≠ 0 := div_ne_zero (safeGap_ne _) (safeGap_ne _)

theorem cornerCell_step (z : ℝ) : cornerCell z = gapStep z / gapStep (z-1) := by
  rw [cornerCell,gapStep,gapStep,sub_add_cancel,div_div_eq_mul_div,div_mul_eq_mul_div,sq,
    div_div]

theorem corner_row (z : ℝ) (m : ℕ) :
    ∏ c ∈ Finset.range m, cornerCell (z-c) = gapStep z / gapStep (z-m) := by
  induction m with
  | zero => simp [div_self (gapStep_ne _)]
  | succ m ih =>
    rw [Finset.prod_range_succ,ih,cornerCell_step,Nat.cast_succ,← sub_sub,
      div_mul_div_cancel₀ (gapStep_ne _)]

theorem rowPlancherel_delta (L : ℕ → ℕ) (z : ℝ) (m : ℕ) :
    rowPlancherel L z m =
    (safeGap z)⁻¹ * (∏ r ∈ Finset.range m, gapStep (z+r) / gapStep (z+r-L r)) *
      (safeGap (z+m)/safeGap (z+m-L m)) := by
  induction m with
  | zero => simp [rowPlancherel,mul_div_assoc',safeGap_ne]
  | succ m ih =>
    have he : rowPlancherel L z (m+1) = rowPlancherel L z m * rowDelta L z m := by
      rw [rowPlancherel,rowPlancherel,Finset.prod_range_succ,mul_assoc]
    rw [he,ih,rowDelta,Finset.prod_range_succ,gapStep,gapStep,Nat.cast_succ]
    rw [← add_assoc z,show z+m-L m+1=z+m+1-L m by ring]
    have ha := safeGap_ne (z+m-L m)
    have hb := safeGap_ne (z+m+1)
    field_simp

theorem rowPlancherel_product (L : ℕ → ℕ) (z : ℝ) (hm : L m=0) :
    rowPlancherel L z m =
      (safeGap z)⁻¹ * ∏ r ∈ Finset.range m, ∏ c ∈ Finset.range (L r), cornerCell (z+r-c) := by
  rw [rowPlancherel_delta,hm,Nat.cast_zero,sub_zero,div_self (safeGap_ne _),mul_one]
  simp_rw [corner_row]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Window
section

/-! # Products over cells of nested lower ideals -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

def rowExtent (D : Finset (Cell μ)) (r : ℕ) :=
  D.sup (fun c => if (row c).val = r then (col c).val + 1 else 0)

theorem rowExtent_mem {D : Finset (Cell μ)} (hd : IsLowerSet (D:Set (Cell μ))) (r c : ℕ) :
    c < rowExtent D r ↔ ∃ a ∈ D, (row a).val = r ∧ (col a).val = c := by
  rw [rowExtent,Finset.lt_sup_iff]
  constructor
  · rintro ⟨a,ha,ht⟩
    split at ht
    next hr =>
      let b : Cell μ := ⟨(row a,⟨c,by have := (col a).isLt;omega⟩), μ.property.2
        (show (row a,(⟨c,by have := (col a).isLt;omega⟩:Fin k)) ≤ a.val from
          ⟨le_rfl,Nat.le_of_lt_succ ht⟩) a.property⟩
      exact ⟨b,hd (show b≤a from ⟨le_rfl,Nat.le_of_lt_succ ht⟩) ha,hr,rfl⟩
    next => omega
  · rintro ⟨a,ha,hr,hc⟩
    exact ⟨a,ha,by rw [if_pos hr,hc];omega⟩

theorem rowExtent_le {D : Finset (Cell μ)} (hd : IsLowerSet (D:Set (Cell μ)))
    (r : ℕ) : rowExtent D r ≤ lengths μ r := by
  by_contra! h
  obtain ⟨a,_,hr,hc⟩ := (rowExtent_mem hd r _).mp h
  have ht := SmallCorner.at_cell a
  rw [hr,hc] at ht
  exact lt_irrefl _ ht

theorem rowExtent_univ (μ : Shape k) :
    rowExtent (Finset.univ : Finset (Cell μ)) = lengths μ := by
  funext r
  have hd : IsLowerSet ((Finset.univ:Finset (Cell μ)):Set (Cell μ)) :=
    fun _ _ _ _ => Finset.mem_univ _
  apply le_antisymm (rowExtent_le hd r)
  by_contra! h
  obtain ⟨a,hr,hc⟩ := (SmallCorner.at_position μ r _).mp h
  exact lt_irrefl _ ((rowExtent_mem hd r _).mpr ⟨a,Finset.mem_univ _,hr,hc⟩)

theorem window_prod {A B : Finset (Cell μ)} (ha : IsLowerSet (A:Set (Cell μ)))
    (hb : IsLowerSet (B:Set (Cell μ))) (hd : ∀ a ∈ B, (row a).val < d) (f : ℝ → ℝ) :
    ∏ a ∈ B \ A, f (content a) =
      ∏ r ∈ Finset.range d, ∏ c ∈ Finset.Ico (rowExtent A r) (rowExtent B r), f (c-r) := by
  have he {D : Finset (Cell μ)} (hs : IsLowerSet (D:Set (Cell μ))) (a : Cell μ) :
      (col a).val < rowExtent D (row a).val ↔ a∈D := by
    rw [rowExtent_mem hs]
    constructor
    · rintro ⟨b,hb',hr,hc⟩
      have hh : b=a := Subtype.ext (Prod.ext (Fin.ext hr) (Fin.ext hc))
      exact hh ▸ hb'
    · exact fun h => ⟨a,h,rfl,rfl⟩
  have hm : ∀ a ∈ B \ A, (row a).val ∈ Finset.range d := fun a h =>
    Finset.mem_range.mpr (hd a (Finset.mem_sdiff.mp h).1)
  rw [← Finset.prod_fiberwise_of_maps_to (g:=fun a => (row a).val) hm]
  apply Finset.prod_congr rfl
  intro r hr
  apply Finset.prod_bij (fun a _ => (col a).val)
  · intro a h
    obtain ⟨ha',rfl⟩ := Finset.mem_filter.mp h
    rw [Finset.mem_Ico,← not_lt,he ha,he hb]
    exact (Finset.mem_sdiff.mp ha').symm
  · intro a h₁ b h₂ h
    exact Subtype.ext (Prod.ext (Fin.ext ((Finset.mem_filter.mp h₁).2.trans
      (Finset.mem_filter.mp h₂).2.symm)) (Fin.ext h))
  · intro c h
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp h
    obtain ⟨a,hb',hr',hc⟩ := (rowExtent_mem hb r c).mp h₂
    have hn : a∉A := fun h => h₁.not_gt ((rowExtent_mem ha r c).mpr ⟨a,h,hr',hc⟩)
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb',hn⟩,hr'⟩,hc⟩
  · intro a h
    simp only [content,Int.cast_sub,Int.cast_natCast,(Finset.mem_filter.mp h).2]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Front
section

/-! # The Plancherel charge at a moving tableau boundary -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

def beforeCells (P : SYT μ) (j : Fin k) := (Finset.Iio j).image P.val.symm

theorem beforeCells_mem (P : SYT μ) (j : Fin k) (a : Cell μ) :
    a∈beforeCells P j ↔ P.val a < j := by
  rw [beforeCells,Finset.mem_image]
  simp only [Finset.mem_Iio,Equiv.symm_apply_eq]
  exact ⟨by rintro ⟨b,hb,rfl⟩;exact hb,fun h => ⟨_,h,rfl⟩⟩

theorem beforeCells_lower (P : SYT μ) (j : Fin k) :
    IsLowerSet ((beforeCells P j):Set (Cell μ)) :=
  fun b a hab hb => (beforeCells_mem P j a).mpr
    ((P.property.monotone hab).trans_lt ((beforeCells_mem P j b).mp hb))

def frontCharge (P : SYT μ) (j : Fin k) :=
  (safeGap (atContent P j))⁻¹ * ∏ r ∈ Finset.Iio j, cornerCell (contentGap P r j)

theorem frontCharge_ne (P : SYT μ) (j : Fin k) : frontCharge P j ≠ 0 := by
  apply mul_ne_zero (inv_ne_zero (safeGap_ne _))
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  rw [cornerCell_step]
  exact div_ne_zero (gapStep_ne _) (gapStep_ne _)

theorem frontCharge_rows (P : SYT μ) (j : Fin k)
    (hd : ∀ a ∈ beforeCells P j, (row a).val < d) :
    frontCharge P j = rowPlancherel (rowExtent (beforeCells P j)) (atContent P j) d := by
  have hz : rowExtent (beforeCells P j) d = 0 := by
    by_contra! hn
    obtain ⟨a,ha,hr,_⟩ := (rowExtent_mem (beforeCells_lower P j) d 0).mp
      (Nat.pos_of_ne_zero hn)
    exact (hd a ha).ne hr
  rw [rowPlancherel_product _ _ hz,frontCharge]
  congr 1
  have he := window_prod (A:=∅) (fun _ _ _ h => False.elim (Finset.notMem_empty _ h)) (beforeCells_lower P j) hd
    (fun z => cornerCell (atContent P j-z))
  have h₀ (r : ℕ) : rowExtent (∅:Finset (Cell μ)) r=0 := by simp [rowExtent]
  simp only [Finset.sdiff_empty,h₀,Nat.Ico_zero_eq_range,show ∀ z c r : ℝ, z-(c-r)=z+r-c by intros;ring] at he
  rw [← he,beforeCells,Finset.prod_image (P.val.symm.injective.injOn)]
  rfl

theorem frontCharge_last (h : Covers μ s) (P : SYT μ) :
    frontCharge (grow h P) (Fin.last k) = SmallFourier.probability μ s := by
  have hk : Tableaux.height μ ≤ k := Finset.sup_le (fun c _ => c.1.isLt)
  have hd : ∀ a ∈ beforeCells (grow h P) (Fin.last k), (row a).val < k := by
    intro a ha
    rcases cell_cases h a with ⟨b,rfl⟩|he
    · exact (row b).isLt
    · rw [beforeCells_mem,he,grow_extra] at ha
      exact (lt_irrefl _ ha).elim
  have he : rowExtent (beforeCells (grow h P) (Fin.last k)) = lengths μ := by
    have h₁ := beforeCells_lower (grow h P) (Fin.last k)
    funext r
    apply le_antisymm
    · by_contra! h₂
      obtain ⟨a,ha,hr,hc⟩ := (rowExtent_mem h₁ _ _).mp h₂
      rcases cell_cases h a with ⟨b,rfl⟩|he
      · exact lt_irrefl _ ((SmallCorner.at_position μ r _).mpr ⟨b,hr,hc⟩)
      · rw [beforeCells_mem,he,grow_extra] at ha
        exact lt_irrefl _ ha
    · by_contra! h₂
      obtain ⟨b,hr,hc⟩ := (SmallCorner.at_position μ r _).mp h₂
      have hb : old h b ∈ beforeCells (grow h P) (Fin.last k) := by
        rw [beforeCells_mem,grow_old]
        exact Fin.castSucc_lt_last _
      exact lt_irrefl _ ((rowExtent_mem h₁ r _).mpr ⟨_,hb,hr,hc⟩)
  rw [frontCharge_rows _ _ hd,he,rowPlancherel_eval h hk,atContent,grow_inv_last]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Free
section

/-! # Normalizing the moving one-letter intertwiner -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

def freePairs (x : Word k d) (j : Fin k) :=
  Finset.univ.filter (fun p : Fin k × Fin k =>
    p.1< p.2 ∧ x p.1 = x p.2 ∧ p.1≠j ∧ p.2≠j)

def freeMass (x : Word k d) (P : SYT μ) (j : Fin k) :=
  ∏ q ∈ freePairs x j, factor P q

theorem freePairs_mem (x : Word k d) (j : Fin k) (q : Fin k × Fin k) :
    q ∈ freePairs x j ↔ q.1< q.2 ∧ x q.1 = x q.2 ∧ q.1≠j ∧ q.2≠j := by
  simp [freePairs]

theorem factor_gap (P : SYT μ) (r t : Fin k) :
    factor P (r,t) = 1 + (contentGap P r t)⁻¹ := by
  simp [factor,contentGap,atContent,axial]

theorem freeMass_last (h : Covers μ s) (G : SSYT μ d) (P : SYT μ) (a : Fin d) :
    freeMass (withLetter a (letters G)) (grow h P) (Fin.last k) = mass G P := by
  symm
  apply Finset.prod_bij (fun q _ => (q.1.castSucc,q.2.castSucc))
  · intro q hq
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hq
    rw [freePairs_mem]
    simp only [withLetter,Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff]
    exact ⟨h₁,h₂,(Fin.castSucc_lt_last _).ne,(Fin.castSucc_lt_last _).ne⟩
  · rintro ⟨r,t⟩ _ ⟨r',t'⟩ _ he
    exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst he))
      (Fin.castSucc_injective _ (congrArg Prod.snd he))
  · rintro ⟨r,t⟩ hr
    rw [freePairs_mem] at hr
    cases r using Fin.lastCases
    · exact (hr.2.2.1 rfl).elim
    next r =>
      cases t using Fin.lastCases
      · exact (hr.2.2.2 rfl).elim
      next t =>
        simp only [withLetter,Fin.snoc_castSucc,Fin.castSucc_lt_castSucc_iff] at hr
        exact ⟨(r,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.1,hr.2.1⟩,rfl⟩
  · rintro ⟨r,t⟩ _
    simp only [factor,axial,grow_inv]
    rfl

def normalizedBranch (x : Word k d) (G : SSYT μ d) (P : SYT μ) (j : Fin k) :=
  (amplitude G P x / growthScale μ) *
    Real.sqrt |frontCharge P j| / Real.sqrt |freeMass x P j|

theorem growth_normalized (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    growthRatio h a G H = normalizedBranch (withLetter a (letters G))
      H (grow h (growthPath h G H)) (Fin.last k) := by
  let P := growthPath h G H
  have hp : Refines G P := growthPath_refines h G H
  have hs := strip_descent_exact d (insertionWord_last G a) (insertionPath_initial h G H a)
    (fun t _ => Fin.isLt _)
  have hz : 0<growthScale s := by
    have := SmallFourier.dim_pos s
    unfold growthScale
    positivity
  rw [growth_evaluated,evaluatedGrowth,normalizedBranch,frontCharge_last,freeMass_last,hs,
    mul_div_cancel_left₀ _ hz.ne',abs_of_pos (Strip.mass_positive G P hp),mul_comm]
  rw [abs_of_nonneg (SmallFourier.probability_nonneg μ s)]
  rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Turn
section

/-! # Free-pair invariance through a retained strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

theorem turnSegment_apply (hij : i≤j) (t : Fin k) :
    turnSegment i j t = turnIndex i j t := by
  rw [turnSegment,dif_pos hij]
  rfl

theorem turnSegment_top (hij : i≤j) : turnSegment i j j = i := by
  rw [turnSegment_apply hij,turnIndex,if_pos rfl]

theorem turnSegment_lt (hij : i≤j) {r t : Fin k} (hr : r≠j) (ht : t≠j) :
    turnSegment i j r < turnSegment i j t ↔ r<t := by
  rw [turnSegment_apply hij,turnSegment_apply hij,turnIndex,turnIndex,if_neg hr,if_neg ht]
  split_ifs <;> simp only [Fin.lt_def] <;> omega

theorem turnSegment_letter (hp : beforePeak x i j) (t : Fin k) :
    insertShift x i j (turnSegment i j t) = x t := by
  rw [turnSegment_apply hp.1.le,turnIndex]
  split
  next h => rw [h,insertShift,if_pos rfl]
  next h =>
    split
    next h' =>
      rw [insertShift_const hp _ (show i < (⟨t.val+1,_⟩:Fin k) from Nat.lt_succ_of_le h'.1)
          (show (⟨t.val+1,_⟩:Fin k) ≤ j from h'.2),
        hp.2.2.2 t h'.1 h'.2]
    next h' => rw [insertShift,if_neg (show t≠i by have := hp.1;omega),if_neg h]

theorem turnSegment_cell (hij : i≤j) (hs : slides P Q i j) (t : Fin k) :
    Q.val.symm (turnSegment i j t) = P.val.symm t := by
  rw [turnSegment_apply hij,turnIndex]
  split
  next ht => rw [ht,hs.1]
  next ht =>
    split
    next ha => exact hs.2.2 t _ ha.1 (show t.val+1≤j.val from ha.2) rfl
    next ha => exact hs.2.1 _ (by omega)

theorem turnSegment_pairs (hp : beforePeak x i j) (r t : Fin k) :
    (turnSegment i j r,turnSegment i j t) ∈ freePairs (insertShift x i j) i ↔
      (r,t) ∈ freePairs x j := by
  rw [freePairs_mem,freePairs_mem]
  have hn (v : Fin k) : turnSegment i j v ≠ i ↔ v≠j := by
    conv_lhs => rhs; rw [← turnSegment_top hp.1.le]
    exact not_congr ((turnSegment i j).injective.eq_iff)
  simp only [turnSegment_letter hp,hn]
  by_cases h₁ : r=j
  · simp [h₁]
  by_cases h₂ : t=j
  · simp [h₂]
  rw [turnSegment_lt hp.1.le h₁ h₂]

theorem freeMass_retained (hp : beforePeak x i j) (hs : slides P Q i j) :
    freeMass x P j = freeMass (insertShift x i j) Q i := by
  let f := turnSegment i j
  apply Finset.prod_bij (fun q _ => (f q.1,f q.2))
  · exact fun q h => (turnSegment_pairs hp q.1 q.2).mpr h
  · intro a _ b _ h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ h
    obtain ⟨r,rfl⟩ := f.surjective a
    obtain ⟨t,rfl⟩ := f.surjective b
    exact ⟨(r,t),(turnSegment_pairs hp r t).mp h,rfl⟩
  · rintro ⟨r,t⟩ _
    simp only [factor,axial,f,turnSegment_cell hp.1.le hs]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Retain
section

/-! # A retained strip gives exactly the identity coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

theorem retained_gap (hr : p<j) (hh : atCell G P j < atCell G P p) :
    contentGap P p j ≤ -2 ∨ 2 ≤ contentGap P p j := by
  have hn : ¬ P.val.symm p ≤ P.val.symm j := fun h => hh.not_ge (G.property.1 h)
  have hm : ¬ P.val.symm j ≤ P.val.symm p := by
    intro he
    have hh' := P.property.monotone he
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh'
    exact hr.not_ge hh'
  change ¬ (row (P.val.symm p) ≤ row (P.val.symm j) ∧
    col (P.val.symm p) ≤ col (P.val.symm j)) at hn
  change ¬ (row (P.val.symm j) ≤ row (P.val.symm p) ∧
    col (P.val.symm j) ≤ col (P.val.symm p)) at hm
  have ha : axial P p j ≤ -2 ∨ 2 ≤ axial P p j := by
    unfold axial content
    omega
  rw [show contentGap P p j = (axial P p j:ℝ) by simp [contentGap,atContent,axial]]
  exact_mod_cast ha

theorem charge_cosine (h : z ≤ -2 ∨ 2 ≤ z) :
    gapCosine z * Real.sqrt |cornerCell z| = 1 := by
  have h₁ : z≠0 := by rcases h with h|h <;> linarith
  have h₂ : z+1≠0 := by rcases h with h|h <;> linarith
  have h₃ : z-1≠0 := by rcases h with h|h <;> linarith
  have h₄ : 0<(z+1)*(z-1) := by
    rcases h with h|h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  have he : (1 - (z⁻¹)^2) * (z^2 / ((z+1)*(z-1))) = 1 := by field_simp;ring
  have hp : 0 < z^2 / ((z+1)*(z-1)) := div_pos (sq_pos_of_ne_zero h₁) h₄
  rw [gapCosine,cornerCell,safeGap,safeGap,safeGap,if_neg h₁,if_neg h₂,if_neg h₃,
    abs_of_pos hp,← Real.sqrt_mul' _ hp.le,he,Real.sqrt_one]

theorem frontCharge_slide (hij : i≤j) (hs : slides P Q i j) :
    frontCharge P j = frontCharge Q i * ∏ r ∈ Finset.Ico i j, cornerCell (contentGap P r j) := by
  have hu : Finset.Iio j = Finset.Iio i ∪ Finset.Ico i j := by
    ext r
    simp only [Finset.mem_Iio,Finset.mem_union,Finset.mem_Ico]
    omega
  have hd : Disjoint (Finset.Iio i) (Finset.Ico i j) := Finset.disjoint_left.mpr
    (fun r hr h => (Finset.mem_Iio.mp hr).not_ge (Finset.mem_Ico.mp h).1)
  rw [frontCharge,frontCharge,hu,Finset.prod_union hd,← mul_assoc,
    show atContent Q i = atContent P j by rw [atContent,atContent,hs.1]]
  congr 2
  apply Finset.prod_congr rfl
  intro r hr
  rw [contentGap,contentGap,atContent,atContent,atContent,atContent,hs.1,
    hs.2.1 r (.inl (Finset.mem_Iio.mp hr))]

theorem normalized_retained (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) (ht : keepStrip x G P i j) :
    normalizedBranch x G P j = normalizedBranch (insertShift x i j) G (rotated P i j) i := by
  obtain ⟨Q,hQ,_⟩ := crossing_slide hp.1.le (insertShift_cut hx hp) (insertShift_const hp)
    ht.1 ht.2
  have ht' : slideFactor P i j *
      Real.sqrt |∏ r ∈ Finset.Ico i j, cornerCell (contentGap P r j)| = 1 := by
    rw [slideFactor,Finset.abs_prod,Real.sqrt_prod _ (fun _ _ => abs_nonneg _),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro r hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hr
    exact charge_cosine (retained_gap h₂ (by rw [ht.2 r h₁ h₂];exact ht.1))
  rw [normalizedBranch,normalizedBranch,strip_transition hx hp hu,stripMultiplier,if_pos ht,
    stripPath,if_pos ht,slide_rotate hp.1.le hQ,freeMass_retained hp hQ,
    frontCharge_slide hp.1.le hQ,abs_mul,Real.sqrt_mul (abs_nonneg _)]
  conv_rhs => rw [← one_mul (amplitude _ _ _),← ht']
  ring

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Replace
section

/-! # Cancellation of spectator pairs at a changed strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

def innerFree (x : Word k d) (P : SYT μ) (i j : Fin k) :=
  ∏ q ∈ freePairs x j with ¬ (q.1=i ∨ q.2=i), factor P q

def leaving (P : SYT μ) (i j : Fin k) := ∏ r ∈ Finset.Ioo i j, factor P (i,r)
def arriving (P : SYT μ) (i j : Fin k) := ∏ r ∈ Finset.Ioo i j, factor P (r,j)

theorem freeMass_leaving (hx : insertionWord x j) (hp : beforePeak x i j) (P : SYT μ) :
    freeMass x P j = leaving P i j * innerFree x P i j := by
  rw [freeMass,← Finset.prod_filter_mul_prod_filter_not _ (fun q => q.1=i ∨ q.2=i)]
  unfold innerFree
  congr 1
  symm
  apply Finset.prod_bij (fun r _ => (i,r))
  · intro r hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp hr
    exact Finset.mem_filter.mpr ⟨(freePairs_mem _ _ _).mpr
      ⟨h₁,(hp.2.2.2 r h₁.le h₂).symm,hp.1.ne,h₂.ne⟩,.inl rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨r,t⟩ h
    rw [Finset.mem_filter,freePairs_mem] at h
    obtain ⟨⟨hrt,he,_,ht⟩,h⟩ := h
    change r=i ∨ t=i at h
    rcases h with rfl|rfl
    · have hle := (peak_top hx hp t).mp he.ge
      exact ⟨t,Finset.mem_Ioo.mpr ⟨hrt,lt_of_le_of_ne hle ht⟩,rfl⟩
    · exact ((hp.2.2.1 r hrt).ne he).elim
  · exact fun _ _ => rfl

theorem freeMass_arriving (hx : insertionWord x j) (hp : beforePeak x i j) (P : SYT μ) :
    freeMass (insertShift x i j) P i = arriving P i j * innerFree x P i j := by
  have hsame : ((freePairs (insertShift x i j) i).filter (fun q => ¬ (q.1=j ∨ q.2=j))) =
      (freePairs x j).filter (fun q => ¬ (q.1=i ∨ q.2=i)) := by
    ext q
    simp only [Finset.mem_filter,freePairs_mem]
    by_cases hr : q.1=i ∨ q.2=i
    · rcases hr with h|h <;> simp [h]
    by_cases ht : q.1=j ∨ q.2=j
    · rcases ht with h|h <;> simp [h]
    simp [insertShift,(not_or.mp hr).1,(not_or.mp hr).2,(not_or.mp ht).1,(not_or.mp ht).2]
  rw [freeMass,← Finset.prod_filter_mul_prod_filter_not _ (fun q => q.1=j ∨ q.2=j),hsame]
  unfold innerFree
  congr 1
  symm
  have hj := insertShift_const hp j hp.1 le_rfl
  apply Finset.prod_bij (fun r _ => (r,j))
  · intro r hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp hr
    exact Finset.mem_filter.mpr ⟨(freePairs_mem _ _ _).mpr
      ⟨h₂,(insertShift_const hp r h₁ h₂.le).trans hj.symm,h₁.ne',hp.1.ne'⟩,.inr rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · rintro ⟨r,t⟩ h
    rw [Finset.mem_filter,freePairs_mem] at h
    obtain ⟨⟨hrt,he,hr,_⟩,h⟩ := h
    change r=j ∨ t=j at h
    rcases h with rfl|rfl
    · have hh := hx.2 i t hp.1 hrt
      rw [← insertShift_above hp hrt,← hj] at hh
      exact (hh.ne he).elim
    · have hle : i<r := lt_of_not_ge (fun h =>
        ((insertShift_cut hx hp r).mpr h).ne (he.trans hj))
      exact ⟨r,Finset.mem_Ioo.mpr ⟨hle,hrt⟩,rfl⟩
  · exact fun _ _ => rfl

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Entry
section

/-! # Strict positivity of the leaving and arriving strip factors -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

theorem separated_factor (h : i<t) (hn : col (P.val.symm i) ≠ col (P.val.symm t))
    (hs : ¬(row (P.val.symm i) < row (P.val.symm t) ∧
      col (P.val.symm i) < col (P.val.symm t))) :
    0 < factor P (i,t) ∧ contentGap P i t ≠ 0 := by
  have hm : ¬ (row (P.val.symm t) ≤ row (P.val.symm i) ∧
      col (P.val.symm t) ≤ col (P.val.symm i)) := by
    intro hh
    have ht := P.property.monotone (show P.val.symm t ≤ P.val.symm i from hh)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ht
    exact h.not_ge ht
  have ha : axial P i t ≤ -2 ∨ 1 ≤ axial P i t := by
    unfold axial content
    omega
  rw [factor_gap,show contentGap P i t = (axial P i t:ℝ) by simp [contentGap,atContent,axial]]
  rcases ha with h₁|h₁
  · have he : (axial P i t:ℝ) ≤ -2 := by exact_mod_cast h₁
    have hf : (axial P i t:ℝ) < 0 := by linarith
    have hi : -1 < (axial P i t:ℝ)⁻¹ := by
      rw [← one_div,lt_div_iff_of_neg hf]
      linarith
    exact ⟨by linarith,hf.ne⟩
  · have he : 0 < (axial P i t:ℝ) := by exact_mod_cast (show 0<axial P i t by omega)
    exact ⟨by positivity,he.ne'⟩

theorem peak_factor (hp : beforePeak x i j) (hu : insertionPath x G P j)
    (hit : i<t) (htj : t<j) : 0 < factor P (i,t) ∧ contentGap P i t ≠ 0 := by
  apply separated_factor hit (hu.1 i t hit htj (hp.2.2.2 t hit.le htj).symm)
  rintro ⟨hr,hc⟩
  let u : Cell μ := ⟨(row (P.val.symm t),col (P.val.symm i)), μ.property.2
    (show (row (P.val.symm t),col (P.val.symm i)) ≤ (P.val.symm t).val from ⟨le_rfl,hc.le⟩)
      (P.val.symm t).property⟩
  have h₁ := P.property (show P.val.symm i < u from
    lt_of_le_not_ge ⟨hr.le,le_rfl⟩ (fun h => hr.not_ge h.1))
  have h₂ := P.property (show u < P.val.symm t from
    lt_of_le_not_ge ⟨le_rfl,hc.le⟩ (fun h => hc.not_ge h.2))
  rw [Equiv.apply_symm_apply] at h₁ h₂
  have h₃ := h₂.trans htj
  have he := hu.1 i (P.val u) h₁ h₃ (hp.2.2.2 _ h₁.le h₃).symm
  rw [Equiv.symm_apply_apply] at he
  exact he rfl

theorem equalCell_factor (htj : t<j) (he : atCell G P t = atCell G P j) :
    0 < factor P (t,j) ∧ contentGap P t j ≠ 0 := by
  apply separated_factor htj
  · exact fun h => htj.ne (P.val.symm.injective (Tableaux.equal_letter_strip G _ _ he h))
  · exact fun h => h.1.not_ge (Strip.same_strip_rows G _ _ he h.2)

theorem leaving_positive (hp : beforePeak x i j) (hu : insertionPath x G P j) :
    0 < leaving P i j := by
  apply Finset.prod_pos
  intro t ht
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp ht
  exact (peak_factor hp hu h₁ h₂).1

theorem arriving_positive (hij : i<j) (hc : constantBlock (atCell G P) i j b) :
    0 < arriving P i j := by
  apply Finset.prod_pos
  intro t ht
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp ht
  exact (equalCell_factor h₂ ((hc t h₁ h₂.le).trans (hc j hij le_rfl).symm)).1

theorem leaving_ratio (hp : beforePeak x i j) (hu : insertionPath x G P j) :
    crossingRatio P i j = leaving P i j / contentGap P i j := by
  rw [crossingRatio_product,leaving]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp ht
  rw [factor_gap,add_div,div_self (peak_factor hp hu h₁ h₂).2,one_div]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Reduced
section

/-! # Explicit signed reduced coefficient at an exchanged strip -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def exchangeEntry (P : SYT μ) (i j : Fin k) :=
  Real.sqrt |frontCharge P j / frontCharge P i * leaving P i j * arriving P i j| /
    contentGap P i j

theorem exchange_algebra (A B L R M W U V : ℝ) (hL : 0<L) (hR : 0<R) (hV : V ≠ 0) :
    L / W * A / B * Real.sqrt |U| / Real.sqrt |L*M| =
      Real.sqrt |U/V*L*R| / W * (A / B * Real.sqrt |V| / Real.sqrt |R*M|) := by
  rw [abs_mul L,abs_mul R,abs_mul _ R,abs_mul _ L,abs_div,abs_of_pos hL,abs_of_pos hR,
    Real.sqrt_mul hL.le,Real.sqrt_mul hR.le,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_div (abs_nonneg U)]
  have hv := (Real.sqrt_pos.mpr (abs_pos.mpr hV)).ne'
  have hl := (Real.sqrt_pos.mpr hL).ne'
  have hr := (Real.sqrt_pos.mpr hR).ne'
  conv_lhs =>
    lhs;lhs;lhs;lhs;lhs
    rw [← Real.sq_sqrt hL.le]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem normalized_exchanged (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) (hc : constantBlock (atCell G P) i j (x i)) :
    normalizedBranch x G P j = exchangeEntry P i j *
      normalizedBranch (insertShift x i j) G P i := by
  have ht : ¬ keepStrip x G P i j := fun h => h.1.ne (hc j hp.1 le_rfl)
  rw [normalizedBranch,normalizedBranch,strip_transition hx hp hu,stripMultiplier,if_neg ht,
    if_pos hc,stripPath,if_neg ht,leaving_ratio hp hu,
    freeMass_leaving hx hp,freeMass_arriving hx hp]
  exact exchange_algebra _ _ _ _ _ _ _ _ (leaving_positive hp hu)
    (arriving_positive hp.1 hc) (frontCharge_ne P i)

theorem normalized_inactive (hx : insertionWord x j) (hp : beforePeak x i j)
    (hu : insertionPath x G P j) (hk : ¬ keepStrip x G P i j)
    (hc : ¬ constantBlock (atCell G P) i j (x i)) :
    normalizedBranch x G P j = 0 := by
  have ha : amplitude G P x = 0 :=
    not_ne_iff.mp (fun h => hc ((active_choice hx hp hu h).resolve_left hk))
  simp [normalizedBranch,ha]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Seed
section

/-! # The initial column of the reduced matrix -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def seedProduct (x : Word k d) (P : SYT μ) (j : Fin k) :=
  ∏ t ∈ Finset.Iio j with x t=x j, factor P (t,j)

def seedEntry (x : Word k d) (P : SYT μ) (j : Fin k) :=
  Real.sqrt |frontCharge P j * seedProduct x P j|

theorem sorted_refinement (hx : Monotone x) (he : atCell G P = x) :
    x = letters G ∧ Refines G P := by
  have hr (c : Cell μ) : x (P.val c) = G.val c := by
    rw [← he,atCell,Equiv.symm_apply_apply]
  have hs : x = letters G := by
    let σ := P.val.symm.trans (standardize G).val
    have h₁ : x = letters G ∘ σ := by
      funext t
      obtain ⟨c,rfl⟩ := P.val.surjective t
      simp only [Function.comp_apply,σ,Equiv.trans_apply,Equiv.symm_apply_apply,
        standardize_refines G c,hr c]
    exact h₁.trans (Tuple.unique_monotone (f:=letters G) (σ:=σ)
      (τ:=Equiv.refl _) (h₁ ▸ hx) (Tuple.monotone_sort _))
  exact ⟨hs,fun c => by rw [← hs,hr]⟩

theorem seed_mass (hx : Monotone x) (he : atCell G P = x) (hs : ∀ r, j<r → x j<x r) :
    mass G P = seedProduct x P j * freeMass x P j := by
  have ht := (sorted_refinement hx he).1
  have hw : (pairs G).filter (fun q => ¬ (q.1=j ∨ q.2=j)) = freePairs x j := by
    ext q
    simp only [pairs,ht,freePairs_mem,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [mass,← Finset.prod_filter_mul_prod_filter_not _ (fun q => q.1=j ∨ q.2=j),hw]
  unfold freeMass
  congr 1
  symm
  apply Finset.prod_bij (fun r _ => (r,j))
  · intro r hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hr
    rw [ht] at h₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Finset.mem_Iio.mp h₁,h₂⟩,.inr rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  · rintro ⟨r,t⟩ h
    simp only [Finset.mem_filter,pairs,Finset.mem_univ,true_and,← ht] at h
    obtain ⟨⟨hrt,hh⟩,h⟩ := h
    rcases h with rfl|rfl
    · exact ((hs t hrt).ne hh).elim
    · exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hrt,hh⟩,rfl⟩
  · exact fun _ _ => rfl

theorem normalized_terminal (hx : Monotone x) (hs : ∀ r, j<r → x j<x r)
    (P : SYT μ) (G : SSYT μ d) :
    normalizedBranch x G P j = if atCell G P = x then seedEntry x P j else 0 := by
  rw [normalizedBranch,amplitude_terminal G P x hx,ratioTerminal]
  split
  next he =>
    have hz : 0<growthScale μ := by
      have := SmallFourier.dim_pos μ
      unfold growthScale
      positivity
    have hp := Strip.mass_positive G P (sorted_refinement hx he).2
    have hn := hp.ne'
    rw [seed_mass hx he hs] at hn
    have hf := (Real.sqrt_pos.mpr (abs_pos.mpr (right_ne_zero_of_mul hn))).ne'
    rw [mul_div_cancel_left₀ _ hz.ne',← abs_of_pos hp,seed_mass hx he hs,
      seedEntry,abs_mul,abs_mul,Real.sqrt_mul (abs_nonneg _),Real.sqrt_mul (abs_nonneg _)]
    field_simp
  next => simp

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Telescope
section

/-! # Telescoping the leaving and arriving products on each row -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def stripQuotient (z : ℝ) := safeGap (z+1) / safeGap z

theorem factor_quotient (hp : 0 < factor P (i,t)) (hg : contentGap P i t ≠ 0) :
    factor P (i,t) = stripQuotient (contentGap P i t) := by
  have he : factor P (i,t) = (contentGap P i t+1) / contentGap P i t := by
    rw [factor_gap,add_div,div_self hg,one_div]
  have h₁ : contentGap P i t + 1 ≠ 0 := by
    intro h
    rw [he,h,zero_div] at hp
    exact lt_irrefl _ hp
  rw [he,stripQuotient,safeGap,safeGap,if_neg hg,if_neg h₁]

def rowLeave (A B : ℕ → ℕ) (z : ℝ) (d : ℕ) :=
  ∏ r ∈ Finset.range d, safeGap (B r-r-z) / safeGap (A r-r-z)

def rowArrive (A B : ℕ → ℕ) (z : ℝ) (d : ℕ) :=
  ∏ r ∈ Finset.range d, safeGap (z+r+1-A r) / safeGap (z+r+1-B r)

theorem leave_Ico (z : ℝ) (r : ℕ) (hm : m≤n) :
    ∏ c ∈ Finset.Ico m n, stripQuotient (c-r-z) =
      safeGap (n-r-z) / safeGap (m-r-z) := by
  induction n,hm using Nat.le_induction with
  | base => simp [div_self (safeGap_ne _)]
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn,ih,Nat.cast_succ,stripQuotient,mul_comm,
      div_mul_div_cancel₀ (safeGap_ne _),show (n:ℝ)+1-r-z=n-r-z+1 by ring]

theorem arrive_Ico (z : ℝ) (r : ℕ) (hm : m≤n) :
    ∏ c ∈ Finset.Ico m n, stripQuotient (z-(c-r)) =
      safeGap (z+r+1-m) / safeGap (z+r+1-n) := by
  induction n,hm using Nat.le_induction with
  | base => simp [div_self (safeGap_ne _)]
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn,ih,Nat.cast_succ,stripQuotient,
      show z-(n-r)+1=z+r+1-n by ring,div_mul_div_cancel₀ (safeGap_ne _),
      show z-(n-r)=z+r+1-(n+1) by ring]

theorem leave_window {A B : Finset (Cell μ)} (ha : IsLowerSet (A:Set (Cell μ)))
    (hb : IsLowerSet (B:Set (Cell μ))) (hab : A ⊆ B)
    (hd : ∀ a ∈ B, (row a).val < d) (z : ℝ) :
    ∏ a ∈ B \ A, stripQuotient (content a-z) = rowLeave (rowExtent A) (rowExtent B) z d := by
  rw [window_prod ha hb hd (fun v => stripQuotient (v-z)),rowLeave]
  exact Finset.prod_congr rfl (fun r _ => leave_Ico z r (show rowExtent A r ≤ rowExtent B r
    from Finset.sup_mono hab))

theorem arrive_window {A B : Finset (Cell μ)} (ha : IsLowerSet (A:Set (Cell μ)))
    (hb : IsLowerSet (B:Set (Cell μ))) (hab : A ⊆ B)
    (hd : ∀ a ∈ B, (row a).val < d) (z : ℝ) :
    ∏ a ∈ B \ A, stripQuotient (z-content a) = rowArrive (rowExtent A) (rowExtent B) z d := by
  rw [window_prod ha hb hd (fun v => stripQuotient (z-v)),rowArrive]
  exact Finset.prod_congr rfl (fun r _ => arrive_Ico z r (show rowExtent A r ≤ rowExtent B r
    from Finset.sup_mono hab))

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Row Exchange
section

/-! # Row-only evaluation of the signed reduced coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def throughCells (P : SYT μ) (i : Fin k) := Finset.univ.filter (fun a => P.val a ≤ i)

theorem throughCells_mem (P : SYT μ) (i : Fin k) (a : Cell μ) :
    a∈throughCells P i ↔ P.val a ≤ i := by simp [throughCells]

theorem throughCells_lower (P : SYT μ) (i : Fin k) :
    IsLowerSet ((throughCells P i):Set (Cell μ)) :=
  fun b a hab hb => (throughCells_mem P i a).mpr
    ((P.property.monotone hab).trans ((throughCells_mem P i b).mp hb))

theorem throughCells_sub (P : SYT μ) (h : i<j) : throughCells P i ⊆ beforeCells P j :=
  fun a ha => (beforeCells_mem P j a).mpr (((throughCells_mem P i a).mp ha).trans_lt h)

theorem throughCells_gap (P : SYT μ) (i j : Fin k) :
    beforeCells P j \ throughCells P i = (Finset.Ioo i j).image P.val.symm := by
  ext a
  rw [Finset.mem_sdiff,beforeCells_mem,throughCells_mem,not_le,Finset.mem_image]
  simp only [Finset.mem_Ioo,Equiv.symm_apply_eq]
  exact ⟨fun h => ⟨_,h.symm,rfl⟩,by rintro ⟨b,hb,rfl⟩;exact hb.symm⟩

theorem beforeCells_bound (G : SSYT μ d) (P : SYT μ) (j : Fin k) :
    ∀ a ∈ beforeCells P j, (row a).val < d :=
  fun a _ => (Tableaux.row_le_letter G a).trans_lt (G.val a).isLt

def exchangeRows (A C B : ℕ → ℕ) (v u : ℝ) (d : ℕ) :=
  Real.sqrt |rowPlancherel B u d / rowPlancherel A v d *
    rowLeave C B v d * rowArrive C B u d| / (u-v)

theorem exchangeEntry_rows (hp : beforePeak x i j) (hu : insertionPath x G P j)
    (hc : constantBlock (atCell G P) i j (x i)) :
    exchangeEntry P i j = exchangeRows (rowExtent (beforeCells P i))
      (rowExtent (throughCells P i)) (rowExtent (beforeCells P j))
      (atContent P i) (atContent P j) d := by
  have hl := leave_window (throughCells_lower P i) (beforeCells_lower P j)
    (throughCells_sub P hp.1) (beforeCells_bound G P j) (atContent P i)
  have hr := arrive_window (throughCells_lower P i) (beforeCells_lower P j)
    (throughCells_sub P hp.1) (beforeCells_bound G P j) (atContent P j)
  rw [throughCells_gap,Finset.prod_image P.val.symm.injective.injOn] at hl hr
  rw [exchangeEntry,exchangeRows,frontCharge_rows P j (beforeCells_bound G P j),
    frontCharge_rows P i (beforeCells_bound G P i),← hl,← hr]
  have he₁ : leaving P i j = ∏ t ∈ Finset.Ioo i j,
      stripQuotient (content (P.val.symm t)-atContent P i) := by
    apply Finset.prod_congr rfl
    intro t ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp ht
    obtain ⟨h₃,h₄⟩ := peak_factor hp hu h₁ h₂
    exact factor_quotient h₃ h₄
  have he₂ : arriving P i j = ∏ t ∈ Finset.Ioo i j,
      stripQuotient (atContent P j-content (P.val.symm t)) := by
    apply Finset.prod_congr rfl
    intro t ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp ht
    obtain ⟨h₃,h₄⟩ := equalCell_factor h₂ ((hc t h₁ h₂.le).trans (hc j hp.1 le_rfl).symm)
    exact factor_quotient h₃ h₄
  rw [he₁,he₂,contentGap]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Row Seed
section

/-! # Row-only evaluation of the insertion column -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

def levelsBelow (G : SSYT μ d) (b : Fin d) :=
  Finset.univ.filter (fun a => G.val a < b)

theorem levelsBelow_mem (G : SSYT μ d) (b : Fin d) (a : Cell μ) :
    a∈levelsBelow G b ↔ G.val a < b := by simp [levelsBelow]

theorem levelsBelow_lower (G : SSYT μ d) (b : Fin d) :
    IsLowerSet ((levelsBelow G b):Set (Cell μ)) :=
  fun c a hac hc => (levelsBelow_mem G b a).mpr
    ((G.property.1 hac).trans_lt ((levelsBelow_mem G b c).mp hc))

def seedRows (C B : ℕ → ℕ) (u : ℝ) (d : ℕ) :=
  Real.sqrt |rowPlancherel B u d * rowArrive C B u d|

theorem seedEntry_rows (hx : Monotone x) (he : atCell G P = x) (j : Fin k) :
    seedEntry x P j = seedRows (rowExtent (levelsBelow G (x j)))
      (rowExtent (beforeCells P j)) (atContent P j) d := by
  have hm (a : Cell μ) : x (P.val a) = G.val a := by rw [← he,atCell,Equiv.symm_apply_apply]
  have hsub : levelsBelow G (x j) ⊆ beforeCells P j := by
    intro a ha
    rw [levelsBelow_mem,← hm] at ha
    exact (beforeCells_mem P j a).mpr (lt_of_not_ge (fun h => ha.not_ge (hx h)))
  have heq : beforeCells P j \ levelsBelow G (x j) =
      ((Finset.Iio j).filter (fun t => x t=x j)).image P.val.symm := by
    ext a
    simp only [Finset.mem_sdiff,beforeCells_mem,levelsBelow_mem,← hm,Finset.mem_image,
      Finset.mem_filter,Finset.mem_Iio,Equiv.symm_apply_eq]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨_,⟨h₁,le_antisymm (hx h₁.le) (le_of_not_gt h₂)⟩,rfl⟩
    · rintro ⟨t,⟨h₁,h₂⟩,rfl⟩
      exact ⟨h₁,h₂.not_lt⟩
  have hr := arrive_window (levelsBelow_lower G (x j)) (beforeCells_lower P j)
    hsub (beforeCells_bound G P j) (atContent P j)
  rw [heq,Finset.prod_image P.val.symm.injective.injOn] at hr
  rw [seedEntry,seedRows,frontCharge_rows P j (beforeCells_bound G P j),← hr]
  congr 3
  apply Finset.prod_congr rfl
  intro t ht
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ht
  rw [← he] at h₂
  obtain ⟨h₃,h₄⟩ := equalCell_factor (Finset.mem_Iio.mp h₁) h₂
  exact factor_quotient h₃ h₄

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Mark
section

/-! # Detecting one-box extensions by the difference of row arrays -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

def moreAt (L U : ℕ → ℕ) (r : ℕ) := ∀ n, U n = L n + if n=r then 1 else 0
def moreRows (L U : ℕ → ℕ) := ∃ r, moreAt L U r
def newRow (L U : ℕ → ℕ) := if h : moreRows L U then Classical.choose h else 0
def newSite (L U : ℕ → ℕ) := (newRow L U,L (newRow L U))
def newContent (L U : ℕ → ℕ) : ℝ := (newSite L U).2 - ((newSite L U).1:ℝ)

theorem moreAt_unique {L U : ℕ → ℕ} {r s : ℕ} (h : moreAt L U r) (h' : moreAt L U s) :
    r=s := by
  by_contra hn
  have hr := h r
  rw [h' r,if_neg hn,if_pos rfl] at hr
  omega

theorem newRow_eq {L U : ℕ → ℕ} {r : ℕ} (h : moreAt L U r) : newRow L U = r := by
  have hm : moreRows L U := ⟨_,h⟩
  rw [newRow,dif_pos hm]
  exact moreAt_unique (Classical.choose_spec hm) h

theorem rowExtent_at (ha : IsLowerSet (A:Set (Cell μ))) (a : Cell μ) :
    (col a).val < rowExtent A (row a).val ↔ a∈A := by
  rw [rowExtent_mem ha]
  constructor
  · rintro ⟨b,hb,hr,hc⟩
    have hh : b=a := Subtype.ext (Prod.ext (Fin.ext hr) (Fin.ext hc))
    exact hh ▸ hb
  · exact fun h => ⟨a,h,rfl,rfl⟩

theorem rowExtent_eq (ha : IsLowerSet (A:Set (Cell μ)))
    (hb : IsLowerSet (B:Set (Cell μ))) :
    rowExtent A = rowExtent B ↔ A=B := by
  refine ⟨fun h => ?_,congrArg _⟩
  ext a
  rw [← rowExtent_at ha,← rowExtent_at hb,h]

def addedCell (A B : Finset (Cell μ)) (a : Cell μ) := a∉A ∧ B=insert a A

theorem moreAt_cell (ha : IsLowerSet (A:Set (Cell μ))) (hb : IsLowerSet (B:Set (Cell μ)))
    (h : addedCell A B a) :
    moreAt (rowExtent A) (rowExtent B) (row a).val ∧ rowExtent A (row a).val = (col a).val := by
  have hs : A ⊆ B := h.2.symm ▸ Finset.subset_insert _ _
  have h₁ : rowExtent A (row a).val ≤ (col a).val := le_of_not_gt
    (fun h' => h.1 ((rowExtent_at ha _).mp h'))
  have h₂ : (col a).val < rowExtent B (row a).val :=
    (rowExtent_at hb _).mpr (by rw [h.2];exact Finset.mem_insert_self _ _)
  have hh (r : ℕ) : rowExtent A r ≤ rowExtent B r := Finset.sup_mono hs
  have h₃ (r c : ℕ) (hu : c < rowExtent B r) (hl : rowExtent A r ≤ c) :
      (row a).val=r ∧ (col a).val=c := by
    obtain ⟨b,hb',hr,hc⟩ := (rowExtent_mem hb r c).mp hu
    rw [h.2,Finset.mem_insert] at hb'
    rcases hb' with rfl|hb'
    · exact ⟨hr,hc⟩
    · exact (hl.not_gt ((rowExtent_mem ha _ _).mpr ⟨b,hb',hr,hc⟩)).elim
  have h₄ := (h₃ _ _ (h₁.trans_lt h₂) le_rfl).2.symm
  refine ⟨?_,h₄⟩
  intro r
  by_cases hr : r=(row a).val
  · rw [if_pos hr,hr,h₄]
    apply le_antisymm _ h₂
    by_contra! he
    exact (Nat.ne_of_lt (Nat.lt_succ_self _)) (h₃ _ _ he (by omega)).2
  · rw [if_neg hr,add_zero]
    exact le_antisymm (le_of_not_gt (fun h' => hr (h₃ r _ h' le_rfl).1.symm)) (hh r)

theorem cell_moreAt (ha : IsLowerSet (A:Set (Cell μ))) (hb : IsLowerSet (B:Set (Cell μ)))
    (h : moreRows (rowExtent A) (rowExtent B)) : ∃ a, addedCell A B a := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨a,hb',hr',hc⟩ := (rowExtent_mem hb r (rowExtent A r)).mp
    (by rw [hr r,if_pos rfl];omega)
  refine ⟨a,fun h => lt_irrefl _ ((rowExtent_mem ha _ _).mpr ⟨a,h,hr',hc⟩),?_⟩
  ext b
  rw [Finset.mem_insert,← rowExtent_at ha,← rowExtent_at hb,hr]
  by_cases he : (row b).val=r
  · rw [if_pos he,he]
    have hh : b=a ↔ (col b).val = rowExtent A r :=
      ⟨fun h => h.symm ▸ hc,fun h => Subtype.ext (Prod.ext (Fin.ext (he.trans hr'.symm))
        (Fin.ext (h.trans hc.symm)))⟩
    rw [hh]
    omega
  · rw [if_neg he,add_zero,or_iff_right (fun h : b=a => he (h.symm ▸ hr'))]

theorem newSite_cell (ha : IsLowerSet (A:Set (Cell μ))) (hb : IsLowerSet (B:Set (Cell μ)))
    (h : addedCell A B a) :
    newSite (rowExtent A) (rowExtent B) = ((row a).val,(col a).val) := by
  obtain ⟨h₁,h₂⟩ := moreAt_cell ha hb h
  rw [newSite,newRow_eq h₁,h₂]

theorem newContent_cell (ha : IsLowerSet (A:Set (Cell μ))) (hb : IsLowerSet (B:Set (Cell μ)))
    (h : addedCell A B a) :
    newContent (rowExtent A) (rowExtent B) = content a := by
  simp [newContent,newSite_cell ha hb h,content]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Levels
section

/-! # GT invariants at a descending alphabet threshold -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

def priorCells (x : Word k d) (P : SYT μ) (j : Fin k) (m : ℕ) :=
  (beforeCells P j).filter (fun a => (x (P.val a)).val < m)

def priorRows (x : Word k d) (P : SYT μ) (j : Fin k) (m : ℕ) :=
  rowExtent (priorCells x P j m)
def gtRows (G : SSYT μ d) (m : ℕ) := rowExtent (gt G m)

theorem priorCells_mem (x : Word k d) (P : SYT μ) (j t : Fin k) (m : ℕ) :
    P.val.symm t∈priorCells x P j m ↔ t<j ∧ (x t).val < m := by
  rw [priorCells,Finset.mem_filter,beforeCells_mem,Equiv.apply_symm_apply]

theorem priorCells_lower (hx : insertionWord x j) (P : SYT μ) (m : ℕ) :
    IsLowerSet ((priorCells x P j m):Set (Cell μ)) := by
  intro b a hab hb
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_filter.mp hb
  have ha := P.property.monotone hab
  have ht := (beforeCells_mem P j b).mp hb₁
  exact Finset.mem_filter.mpr ⟨(beforeCells_mem P j a).mpr (ha.trans_lt ht),
    (show (x (P.val a)).val ≤ (x (P.val b)).val from hx.1 _ _ ha ht.ne).trans_lt hb₂⟩

structure AtLevel (x : Word k d) (G : SSYT μ d) (P : SYT μ) (j : Fin k) (m : ℕ) : Prop where
  word : insertionWord x j
  path : insertionPath x G P j
  line : ∀ r, (x r).val<m ↔ r≤j
  goal : ∀ r, (atCell G P r).val<m ↔ r≤j
  tail : ∀ r, j<r → atCell G P r=x r

theorem top_level (h : Covers μ s) (a : Fin d) (G : SSYT μ d) (H : SSYT s d) :
    AtLevel (withLetter a (letters G)) H (grow h (growthPath h G H)) (Fin.last k) d :=
  ⟨insertionWord_last G a,insertionPath_initial h G H a,
    fun t => iff_of_true (Fin.isLt _) (Fin.le_last t),
    fun t => iff_of_true (Fin.isLt _) (Fin.le_last t),
    fun t ht => ((Fin.le_last t).not_gt ht).elim⟩

theorem level_prior (hv : AtLevel x G P j m) : priorCells x P j m = beforeCells P j := by
  ext a
  rw [priorCells,Finset.mem_filter,beforeCells_mem,hv.line]
  exact and_iff_left_of_imp (fun h => h.le)

theorem level_goal (hv : AtLevel x G P j m) : gt G m = throughCells P j := by
  ext a
  obtain ⟨r,rfl⟩ := P.val.symm.surjective a
  rw [gt_mem,throughCells_mem,Equiv.apply_symm_apply]
  exact hv.goal r

theorem level_cell (hv : AtLevel x G P j m) :
    addedCell (priorCells x P j m) (gt G m) (P.val.symm j) := by
  rw [level_prior hv,level_goal hv]
  constructor
  · rw [beforeCells_mem,Equiv.apply_symm_apply]
    exact lt_irrefl _
  · ext a
    rw [throughCells_mem,Finset.mem_insert,beforeCells_mem,← Equiv.apply_eq_iff_eq_symm_apply]
    exact le_iff_eq_or_lt

theorem level_content (hv : AtLevel x G P j m) :
    newContent (priorRows x P j m) (gtRows G m) = atContent P j :=
  newContent_cell (priorCells_lower hv.word _ _) (gt_lower _ _) (level_cell hv)

theorem level_site (hv : AtLevel x G P j m) :
    newSite (priorRows x P j m) (gtRows G m) =
      ((row (P.val.symm j)).val,(col (P.val.symm j)).val) :=
  newSite_cell (priorCells_lower hv.word _ _) (gt_lower _ _) (level_cell hv)

theorem level_top_peak (hv : AtLevel x G P j (m+1)) (ha : (x j).val < m)
    (ht : ∃ r, r<j ∧ (x r).val=m) : ∃ i, beforePeak x i j ∧ (x i).val=m := by
  obtain ⟨r,hr,he⟩ := ht
  have hn : ¬ Monotone x := fun h =>
    (lt_of_lt_of_eq ha he.symm).not_ge (h hr.le)
  obtain ⟨i,hp⟩ := peak_exists hv.word hn
  have h₁ := (peak_top hv.word hp _).mpr hr.le
  have h₂ := (hv.line i).mpr hp.1.le
  exact ⟨i,hp,by omega⟩

theorem prior_peak (hp : beforePeak x i j) (he : (x i).val=m) (P : SYT μ) :
    priorCells x P j m = beforeCells P i := by
  ext a
  obtain ⟨t,rfl⟩ := P.val.symm.surjective a
  rw [priorCells_mem,beforeCells_mem,Equiv.apply_symm_apply,← he]
  constructor
  · rintro ⟨ht,he⟩
    by_contra! hn
    exact he.ne (congrArg Fin.val (hp.2.2.2 _ hn ht))
  · exact fun h => ⟨h.trans hp.1,hp.2.2.1 t h⟩

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Level Move
section

/-! # Descent of both GT chains and their horizontal strips -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

theorem shifted_rows (hp : beforePeak x i j) (he : (x i).val=m)
    (hQ : ∀ t, t < i → Q.val.symm t = P.val.symm t) (hn : n≤m) :
    priorRows (insertShift x i j) Q i n = priorRows x P j n := by
  unfold priorRows
  congr 1
  ext a
  have hsub : ∀ a ∈ priorCells x P j n, P.val a < i := by
    intro c hc
    rw [← beforeCells_mem,← prior_peak hp he]
    obtain ⟨hc₁,hc₂⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hc₁,hc₂.trans_le hn⟩
  constructor
  · intro ha
    obtain ⟨t,rfl⟩ := Q.val.symm.surjective a
    obtain ⟨ht,ha⟩ := (priorCells_mem _ _ _ _ _).mp ha
    rw [hQ t ht,priorCells_mem]
    rw [insertShift_left hp ht] at ha
    exact ⟨ht.trans hp.1,ha⟩
  · intro ha
    have hh := hsub a ha
    obtain ⟨t,rfl⟩ := P.val.symm.surjective a
    rw [Equiv.apply_symm_apply] at hh
    rw [← hQ t hh,priorCells_mem,insertShift_left hp hh]
    exact ⟨hh,((priorCells_mem _ _ _ _ _).mp ha).2⟩

theorem added_before (ha : addedCell (beforeCells P i) (gt G m) (P.val.symm t))
    (r : Fin k) : (atCell G P r).val < m ↔ r < i ∨ r=t := by
  rw [atCell,← gt_mem,ha.2,Finset.mem_insert,beforeCells_mem,Equiv.apply_symm_apply,
    P.val.symm.injective.eq_iff,or_comm]

theorem level_location (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (_he : (x i).val=m) (ha : addedCell (beforeCells P i) (gt G m) (P.val.symm t)) :
    t=j ∨ t=i := by
  have ht : i≤t := le_of_not_gt fun h => ha.1
    ((beforeCells_mem P i _).mpr (by rw [Equiv.apply_symm_apply];exact h))
  have hb := (added_before ha t).mpr (.inr rfl)
  have hl := (hv.goal t).mp (hb.trans (Nat.lt_succ_self _))
  rcases hl.eq_or_lt with hh|hh
  · exact .inl hh
  right
  rcases ht.eq_or_lt with h|h
  · exact h.symm
  have hr := hv.path.2 i t h hh (hp.2.2.2 t ht hh).symm
  exact ((added_before ha i).mp (lt_of_le_of_lt hr hb)).resolve_left (lt_irrefl _) |>.symm

theorem level_shifted (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (he : (x i).val=m)
    (hQ : ∀ t, t < i → Q.val.symm t = P.val.symm t)
    (hg : ∀ r, (atCell G Q r).val<m ↔ r≤ i)
    (hh : constantBlock (atCell G Q) i j (x i))
    (hu : ∀ t, j<t → Q.val.symm t = P.val.symm t) :
    AtLevel (insertShift x i j) G Q i m := by
  refine ⟨insertShift_word hv.word hp,insertionPath_move hp hv.path hQ,?_,hg,?_⟩
  · intro r
    rw [← he]
    exact insertShift_cut hv.word hp r
  · intro r hr
    rcases le_or_gt r j with h|h
    · exact (hh r hr h).trans (insertShift_const hp r hr h).symm
    · rw [insertShift_above hp h,← hv.tail r h,atCell,atCell,hu r h]

theorem level_changed (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (he : (x i).val=m) (ha : addedCell (beforeCells P i) (gt G m) (P.val.symm i)) :
    constantBlock (atCell G P) i j (x i) ∧ AtLevel (insertShift x i j) G P i m := by
  have hg (r : Fin k) : (atCell G P r).val<m ↔ r≤ i := by
    rw [added_before ha,le_iff_lt_or_eq]
  have hh : constantBlock (atCell G P) i j (x i) := by
    intro r hr ht
    have h₁ := (hv.goal r).mpr ht
    have h₂ := not_congr (hg r) |>.mpr hr.not_ge
    exact Fin.ext (by omega)
  exact ⟨hh,level_shifted hv hp he (fun _ _ => rfl) hg hh (fun _ _ => rfl)⟩

theorem level_retained (hv : AtLevel x G P j (m+1)) (hp : beforePeak x i j)
    (he : (x i).val=m) (ha : addedCell (beforeCells P i) (gt G m) (P.val.symm j)) :
    keepStrip x G P i j ∧ AtLevel (insertShift x i j) G (rotated P i j) i m := by
  have hk : keepStrip x G P i j := by
    constructor
    · rw [Fin.lt_def,he,added_before ha]
      exact .inr rfl
    · intro r hr ht
      have h₁ := (hv.goal r).mpr ht.le
      have h₂ := not_congr (added_before ha r) |>.mpr (not_or.mpr ⟨hr.not_gt,ht.ne⟩)
      exact Fin.ext (by omega)
  obtain ⟨Q,hQ,_⟩ := crossing_slide hp.1.le (insertShift_cut hv.word hp)
    (insertShift_const hp) hk.1 hk.2
  rw [slide_rotate hp.1.le hQ]
  have hh : constantBlock (atCell G Q) i j (x i) := by
    intro t h₁ h₂
    let r : Fin k := ⟨t.val-1,by omega⟩
    have hr : i≤r := show i.val≤t.val-1 by omega
    have ht : r.val+1=t.val := show t.val-1+1=t.val by omega
    rw [atCell,hQ.2.2 r t hr h₂ ht]
    exact hk.2 _ hr (by omega)
  refine ⟨hk,level_shifted hv hp he (fun t h => hQ.2.1 _ (.inl h)) ?_ hh
    (fun t h => hQ.2.1 _ (.inr h))⟩
  intro t
  rcases lt_trichotomy t i with ht|ht|ht
  · rw [show atCell G Q t=atCell G P t by rw [atCell,atCell,hQ.2.1 _ (.inl ht)],added_before ha]
    exact iff_of_true (.inl ht) ht.le
  · subst t
    rw [show atCell G Q i=atCell G P j by rw [atCell,atCell,hQ.1],added_before ha]
    exact iff_of_true (.inr rfl) le_rfl
  · rcases le_or_gt t j with h|h
    · rw [hh t ht h,he]
      exact iff_of_false (lt_irrefl _) ht.not_ge
    · rw [show atCell G Q t=atCell G P t by rw [atCell,atCell,hQ.2.1 _ (.inr h)],added_before ha]
      exact iff_of_false (not_or.mpr ⟨ht.not_ge ∘ le_of_lt,h.ne'⟩) ht.not_ge

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Level Support
section

/-! # Excluding incompatible GT differences and skipping empty levels -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

theorem empty_prior (hv : AtLevel x G P j (m+1)) (ht : ¬∃ r, r<j ∧ (x r).val=m) :
    priorCells x P j m = beforeCells P j := by
  ext a
  obtain ⟨t,rfl⟩ := P.val.symm.surjective a
  rw [priorCells_mem,beforeCells_mem,Equiv.apply_symm_apply]
  apply and_iff_left_of_imp
  intro h
  exact lt_of_le_of_ne (Nat.le_of_lt_succ ((hv.line t).mpr h.le)) (fun he => ht ⟨t,h,he⟩)

theorem empty_bound (hv : AtLevel x G P j (m+1)) (ht : ¬∃ r, r<j ∧ (x r).val=m)
    (ha : (x j).val<m) (r : Fin k) : (x r).val<m ↔ r≤j := by
  constructor
  · exact fun h => (hv.line r).mp (h.trans (Nat.lt_succ_self _))
  · intro h
    rcases h.eq_or_lt with h|h
    · exact h.symm ▸ ha
    · exact lt_of_le_of_ne (Nat.le_of_lt_succ ((hv.line r).mpr h.le)) (fun he => ht ⟨r,h,he⟩)

theorem empty_level (hv : AtLevel x G P j (m+1)) (ht : ¬∃ r, r<j ∧ (x r).val=m)
    (ha : (x j).val<m) (hc : addedCell (priorCells x P j m) (gt G m) (P.val.symm t)) :
    t=j ∧ AtLevel x G P j m := by
  rw [empty_prior hv ht] at hc
  have hr : j≤t := le_of_not_gt (fun h => hc.1 ((beforeCells_mem P j _).mpr
    (by rw [Equiv.apply_symm_apply];exact h)))
  have hb := (added_before hc t).mpr (.inr rfl)
  have hl := (hv.goal t).mp (hb.trans (Nat.lt_succ_self _))
  have he := le_antisymm hl hr
  subst t
  exact ⟨rfl,hv.word,hv.path,empty_bound hv ht ha,fun r => by
    rw [added_before hc,le_iff_lt_or_eq],hv.tail⟩

theorem level_incompatible (hv : AtLevel x G P j (m+1)) (hm : m<d) (ha : (x j).val<m)
    (hn : ¬moreRows (priorRows x P j m) (gtRows G m)) :
    normalizedBranch x G P j = 0 := by
  suffices he : amplitude G P x = 0 by simp [normalizedBranch,he]
  by_contra hh
  apply hn
  suffices he : ∃ a, addedCell (priorCells x P j m) (gt G m) a by
    obtain ⟨a,hc⟩ := he
    exact ⟨_,(moreAt_cell (priorCells_lower hv.word P _) (gt_lower G _) hc).1⟩
  by_cases ht : ∃ r, r<j ∧ (x r).val=m
  · obtain ⟨i,hp,he⟩ := level_top_peak hv ha ht
    rw [← insertShift_restore hp] at hh
    obtain ⟨v,hv₁,_,heq⟩ := crossing_location hp.1.le (insertShift_cut hv.word hp)
      (insertShift_const hp) hh
    rw [prior_peak hp he]
    refine ⟨P.val.symm v,?_,?_⟩
    · rw [beforeCells_mem,Equiv.apply_symm_apply]
      exact hv₁.not_gt
    · ext a
      obtain ⟨r,rfl⟩ := P.val.symm.surjective a
      rw [gt_mem,Finset.mem_insert,beforeCells_mem,Equiv.apply_symm_apply,
        P.val.symm.injective.eq_iff,or_comm,← he]
      exact heq r
  · have hb : beforeCut x j ⟨m,hm⟩ := empty_bound hv ht ha
    rw [empty_prior hv ht]
    refine ⟨P.val.symm j,?_,?_⟩
    · rw [beforeCells_mem,Equiv.apply_symm_apply]
      exact lt_irrefl _
    · ext a
      obtain ⟨r,rfl⟩ := P.val.symm.surjective a
      rw [gt_mem,Finset.mem_insert,beforeCells_mem,Equiv.apply_symm_apply,
        P.val.symm.injective.eq_iff,← le_iff_eq_or_lt]
      exact beforeCut_support hb hh r

theorem same_site_iff (hv : AtLevel x G P j (m+1))
    (ha : addedCell (priorCells x P j m) (gt G m) (P.val.symm t)) :
    newSite (priorRows x P j m) (gtRows G m) =
      newSite (priorRows x P j (m+1)) (gtRows G (m+1)) ↔ t=j := by
  rw [level_site hv,priorRows,gtRows,newSite_cell (priorCells_lower hv.word _ _) (gt_lower _ _) ha]
  constructor
  · intro h
    exact P.val.symm.injective (Subtype.ext (Prod.ext
      (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))))
  · exact fun h => by rw [h]

end FourierSchur.SmallUniform

end
end

-- Small Uniform Chronology Branch Phase
section

/-! # Product of explicitly calculated reduced GT entries -/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_eq nat_lt)
open SmallEraseTM
open NandCompiler (Op Wires Program ZeroOn Frame Apart XorSpec)
open scoped Classical
variable {n m N k t u : ℕ}

open Tableaux (Shape SYT SSYT SchurLabel Word Perm letters Refines)
open SmallFourier (grow Covers lift lift_one lift_mul lift_last lift_cast)
open YoungForm (young)
open SlotBlocks (words labels Y S readBlock injectBlock liftBlock slots)
variable {d : ℕ} {μ ν : Shape k} {s : Shape (k+1)} {h : Covers μ s}

open CanonicalGT (amplitude delta delta_amplitude amplitude_pos)
open Tableaux (standardize standardize_refines)

open SmallFourier (Up prefix_grow grow_injective pred_cover grow_preceding)
open scoped ComplexConjugate

open Tableaux (stabilizer coset sorted fourier)
open SmallFourier (old extra grow_old grow_extra)

open Tableaux (generator axial CanSwap content)
variable {i j : Fin k} {G : SSYT μ d} {P Q : SYT μ} {x y : Word k d}

variable {b : Fin d} {p : Fin k}

open Tableaux (Cell row col)
open SmallFourier (grow_inv grow_inv_last extra_not_le cell_cases)

open AlphabetRestriction (lengths lengths_mono lengths_zero)
open SmallCorner (Down nextRow fresh)
open SmallCornersBits (chain)
variable {z : ℝ}

open Strip (factor pairs mass)

variable {t : Fin k}

open Tableaux (gt gt_lower gt_mem)
variable {A B C D : Finset (Cell μ)} {a : Cell μ}

def gtEntry (d a m : ℕ) (A B C D : ℕ → ℕ) : ℝ :=
  if m<a then if B=D then 1 else 0
  else if m=a then seedRows C B (newContent B D) d
  else if moreRows A C then
    if newSite A C = newSite B D then 1
    else exchangeRows A C B (newContent A C) (newContent B D) d
  else 0

def gtProduct (d a : ℕ) (X Y : ℕ → ℕ → ℕ) (m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range m, gtEntry d a r (X r) (X (r+1)) (Y r) (Y (r+1))

theorem gtProduct_succ (d a : ℕ) (X Y : ℕ → ℕ → ℕ) (m : ℕ) :
    gtProduct d a X Y (m+1) =
      gtEntry d a m (X m) (X (m+1)) (Y m) (Y (m+1)) * gtProduct d a X Y m := by
  rw [gtProduct,gtProduct,Finset.prod_range_succ,mul_comm]

theorem gtProduct_congr {X Y Z : ℕ → ℕ → ℕ} (d a : ℕ)
    (h : ∀ r, r≤m → X r=Y r) : gtProduct d a X Z m = gtProduct d a Y Z m := by
  apply Finset.prod_congr rfl
  intro r hr
  have h₁ := Finset.mem_range.mp hr
  rw [h r h₁.le,h _ h₁]

theorem gtProduct_below (X Y : ℕ → ℕ → ℕ) (d m : ℕ) :
    gtProduct d m X Y m = if ∀ r, r<m → X (r+1)=Y (r+1) then 1 else 0 := by
  rw [gtProduct]
  split
  next h =>
    apply Finset.prod_eq_one
    intro r hr
    have ht := Finset.mem_range.mp hr
    rw [gtEntry,if_pos ht,if_pos (h r ht)]
  next h =>
    push Not at h
    obtain ⟨r,hr,he⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hr) (by rw [gtEntry,if_pos hr,if_neg he])

theorem terminal_level (hv : AtLevel x G P j (m+1)) (he : (x j).val=m) :
    Monotone x ∧ ∀ r, j<r → x j<x r := by
  constructor
  · intro r t h
    by_cases ht : t=j
    · subst t
      have h₁ := (hv.line r).mpr h
      exact show (x r).val≤(x j).val by omega
    · exact hv.word.1 r t h ht
  · intro r hr
    have h₁ := (not_congr (hv.line r)).mpr hr.not_ge
    exact show (x j).val<(x r).val by omega

theorem terminal_levels_iff (hv : AtLevel x G P j (m+1)) (he : (x j).val=m) :
    (∀ r, r<m → priorRows x P j (r+1)=gtRows G (r+1)) ↔ atCell G P=x := by
  have hm (r : ℕ) (hr : r<m) (t : Fin k) :
      P.val.symm t ∈ priorCells x P j (r+1) ↔ (x t).val < r+1 := by
    rw [priorCells_mem]
    apply and_iff_right_of_imp
    intro h
    have hl := (hv.line t).mp (by omega)
    exact lt_of_le_of_ne hl (fun h' => by subst t;omega)
  constructor
  · intro h
    funext t
    rcases le_or_gt t j with ht|ht
    · have h₁ := (hv.line t).mpr ht
      have h₂ := (hv.goal t).mpr ht
      have h₃ (r : ℕ) (hr : r<m) : (atCell G P t).val<r+1 ↔ (x t).val<r+1 := by
        have hh := (rowExtent_eq (priorCells_lower hv.word P _) (gt_lower G _)).mp (h r hr)
        rw [atCell,← gt_mem,← hh,hm _ hr]
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · exact h.not_ge (Nat.le_of_lt_succ ((h₃ _ (by omega)).mp (Nat.lt_succ_self _)))
      · exact h.not_ge (Nat.le_of_lt_succ ((h₃ _ (by omega)).mpr (Nat.lt_succ_self _)))
    · exact hv.tail t ht
  · intro h r hr
    apply congrArg rowExtent
    ext a
    obtain ⟨t,rfl⟩ := P.val.symm.surjective a
    rw [hm _ hr,gt_mem]
    exact by rw [← h,atCell]

theorem terminal_product (hv : AtLevel x G P j (m+1)) (he : (x j).val=m) :
    normalizedBranch x G P j =
      gtProduct d (x j).val (priorRows x P j) (gtRows G) (m+1) := by
  obtain ⟨hx,hs⟩ := terminal_level hv he
  rw [normalized_terminal hx hs,he,gtProduct_succ,gtProduct_below,
    gtEntry,if_neg (lt_irrefl _),if_pos rfl,level_content hv]
  simp only [terminal_levels_iff hv he]
  split
  next h =>
    rw [mul_one,seedEntry_rows hx h,priorRows,level_prior hv,gtRows,← he]
    rfl
  next => simp

end FourierSchur.SmallUniform

end
end
