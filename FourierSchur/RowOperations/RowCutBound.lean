import FourierSchur.SchurTransform.RefinementCircuit
import FourierSchur.CircuitPrimitives.SmallPrepareCircuit
import FourierSchur.MatrixMultiplication.RationalRank
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.CircuitPrimitives.CBuildPadding
import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.Encodings.RectCreateRoute
import FourierSchur.Hecke.PhaseCorrection
import FourierSchur.RepresentationTheory.CharacterIsomorphism
import FourierSchur.Encodings.RectCorner
import FourierSchur.Arithmetic.ConditionalProbabilities
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.QueryCircuits.QueryScanSort
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Hecke.InitialState
import FourierSchur.SchurTransform.MultisetShuffles
import FourierSchur.Foundations.CircuitModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import FourierSchur.RowOperations.RowsRealize
import FourierSchur.QueryCircuits.QueryKeyCost
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.Interactions.TwistSites
import FourierSchur.Interactions.PhaseLogCalls

-- A2 TM
section

/-! # Lemma A.2. Uniform polynomial-time elementary functions

Precision, fractional bits and the permitted radius are unary. The
input and output numerators are signed binary integers. The same
machines handle all bit widths, requested precisions and radii.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary

theorem request_size (d p R w : ℕ) (x : ℤ) (h : x.natAbs < 2^w) :
    size (request d p R x) ≤ 4*d + 4*p + 2*R + w + 6 := by
  simp only [request,size_pair,size_ix,TMRequest.size_int]
  have := TMRequest.size_bound _ _ h
  omega

open EffectiveLibraryFrame
open EffectiveLibraryOutput (poly_mono extend_time)

theorem Computes.clock {f : ℝ → ℝ} {valid : ℕ → ℝ → Prop} (h : Computes f valid) :
    ∃ (M : Machine) (P : Polynomial ℕ), (∀ j, Finite (M.tm.Γ j)) ∧
      ∀ d p R w x, Int.natAbs x < 2^w →
      ∃ z : ℤ, Prints M (code (request d p R x)) (code z) (P.eval (w+d+p+R)) ∧
        (valid R (dyad d x) → |dyad (p+1) z - f (dyad d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
        (¬ valid R (dyad d x) → z = 0) := by
  obtain ⟨F,⟨M,P,hM,hP⟩,hF⟩ := h
  refine ⟨M,P.comp (4*Polynomial.X+6),hM,?_⟩
  intro d p R w x hx
  refine ⟨F (request d p R x),?_,hF d p R x⟩
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_ofNat]
  exact extend_time (hP _).2 (poly_mono _ ((request_size d p R w x hx).trans (by omega)))

theorem sqrt_machine : Computes Real.sqrt (fun _ x => 0 ≤ x) := by
  refine ⟨_,A2TMSqrt.fast small_arg small_acc fast_id.snd,?_⟩
  intro d p R x
  refine ⟨fun _ => A2TMSqrt.accuracy d p x, ?_⟩
  intro h
  have hx : x < 0 := by
    have hi := lt_of_not_ge h
    rw [dyad,div_lt_iff₀ (by positivity),zero_mul] at hi
    exact_mod_cast hi
  change A2TMSqrt.numerator d p x = 0
  simp [A2TMSqrt.numerator,show x.toNat = 0 by omega]

def arithmetic (z : ℤ × ℤ) : ℤ × ℤ × ℤ := (z.1+z.2,z.1-z.2,z.1*z.2)

theorem fast_arithmetic : Fast arithmetic := int_add.pair (int_sub.pair int_mul)

theorem arithmetic_value (d : ℕ) (x y : ℤ) :
    dyad d (arithmetic (x,y)).1 = dyad d x + dyad d y ∧
    dyad d (arithmetic (x,y)).2.1 = dyad d x - dyad d y ∧
    dyad (2*d) (arithmetic (x,y)).2.2 = dyad d x * dyad d y := by
  simp [arithmetic,dyad,add_div,sub_div,div_mul_div_comm,two_mul,pow_add]

def quotient (p : ℕ) (x y : ℤ) : ℤ := quantize p ((x:ℝ)/y)

theorem fast_quotient :
    Fast (fun a : Ix × ℤ × ℤ => quotient a.1.val a.2.1 a.2.2) := by
  have h := fast_id (α:=Ix × ℤ × ℤ)
  exact ((Exact.integer h.snd.fst).div (Exact.integer h.snd.snd)).quantize (Small.of_fast h.fst)

theorem quotient_value (d p : ℕ) (x y : ℤ) :
    |dyad (p+1) (quotient p x y) - dyad d x / dyad d y| ≤ ((2:ℝ)^p)⁻¹ ∧
      (y = 0 → quotient p x y = 0) := by
  constructor
  · have h : dyad d x / dyad d y = (x:ℝ)/y := div_div_div_cancel_right₀ (c:=(2:ℝ)^d) (by positivity) _ _
    rw [h]
    exact quantize_error _ (by rw [sub_self,abs_zero]; positivity)
  · intro hy
    simp [quotient,quantize,hy]

theorem lemma_A_2 :
    Fast arithmetic ∧
    (∀ d x y, dyad d (arithmetic (x,y)).1 = dyad d x + dyad d y ∧
      dyad d (arithmetic (x,y)).2.1 = dyad d x - dyad d y ∧
      dyad (2*d) (arithmetic (x,y)).2.2 = dyad d x * dyad d y) ∧
    Fast (fun a : Ix × ℤ × ℤ => quotient a.1.val a.2.1 a.2.2) ∧
    (∀ d p x y, |dyad (p+1) (quotient p x y) - dyad d x / dyad d y| ≤ ((2:ℝ)^p)⁻¹ ∧
      (y = 0 → quotient p x y = 0)) ∧
    Computes Real.sqrt (fun _ x => 0 ≤ x) ∧
    Computes Real.log (fun _ x => 0 < x) ∧
    Computes Real.exp radius ∧ Computes Real.sin radius ∧
    Computes Real.cos radius ∧ Computes Real.arctan radius := by
  exact ⟨fast_arithmetic,arithmetic_value,fast_quotient,quotient_value,sqrt_machine,
    log_machine,exp_machine,sine_machine,cosine_machine,arctangent_machine⟩

end FourierSchur.A2TM

end
end

-- Discrete Gaussian Arithmetic Taylor
section

/-! Rational coefficients of the signed Gaussian cell integral, before normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits GridGaussian Finset Polynomial

def term (c j : ℕ) (θ : ℝ) : ℝ :=
  (-θ / 2^(2*c))^j / ((j.factorial:ℝ) * (2*j+1:ℕ))

def shape (c : ℕ) (θ : ℝ) : Polynomial ℝ :=
  ∑ j ∈ range (terms (c+4) 0), C (term c j θ) * ((X+1)^(2*j+1) - X^(2*j+1))

theorem shape_eval (c : ℕ) (θ x : ℝ) : (shape c θ).eval x =
    ∑ j ∈ range (terms (c+4) 0), term c j θ * ((x+1)^(2*j+1) - x^(2*j+1)) := by
  simp only [shape,eval_finsetSum,eval_mul,eval_C,eval_sub,eval_add,eval_pow,eval_X,eval_one]

theorem degree (c : ℕ) (θ : ℝ) : (shape c θ).natDegree < 2*terms (c+4) 0 + 1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  have h : (X+1 : Polynomial ℝ).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  rw [natDegree_pow,natDegree_X_pow]
  have hj' : 2*j+1 ≤ 2*terms (c+4) 0 := by have := mem_range.mp hj; omega
  exact max_le ((Nat.mul_le_mul_left _ h).trans (by simpa using hj')) hj'

end FourierSchur.DiscreteGaussianArithmetic

end
end

-- Query Cut Level Schedule
section

/-! # Lemma 6.1. Fixed rows with alphabet levels and two admissible sizes -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCutLevelRows
open Finset PrefixCoordinates
open QueryCapacity (Rect Wire)
open QueryCutTemplate (Matches)
variable {k d : ℕ}

abbrev Strip (k d : ℕ) := Rect (Sites k) (Fin d) × Finset (Fin d)

def Cuts (xs : List (Strip k d)) : Prop :=
  QuerySegmentsStatic.Regular Prod.fst xs ∧
  (∃ n ≤ Nat.clog 2 d, QueryCutLevel.Level n xs) ∧
  ∃ (B : Finset ℕ) (ys : List (Wire (Sites k) (Fin d))), B.card ≤ 2 ∧
    List.Forall₂ (Matches Prod.fst 0) xs ys ∧ QueryCut.Batch Prod.fst 0 univ univ B ys

theorem Cuts.sizes {xs : List (Strip k d)} (hx : Cuts xs) :
    ∃ B : Finset ℕ, B.card ≤ 2 ∧ ∀ x ∈ xs, x.1.I.card ∈ B := by
  obtain ⟨_,_,B,ys,hs,hm,hb⟩ := hx
  refine ⟨B,hs,?_⟩
  intro x h
  have hx' : x.1 ∈ ys.map Prod.fst := by
    rw [← QueryCutLevel.matches_fst hm]
    exact List.mem_map_of_mem h
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hx'
  rw [← he]
  exact (hb.base.1 y hy).2

theorem cut_rows {rows : List (List (Strip k d))}
    {zs : List (List (Wire (Sites k) (Fin d)))} {bs : List (Finset ℕ)}
    (hm : List.Forall₂ (List.Forall₂ (Matches Prod.fst 0)) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst 0 univ univ) bs zs)
    (hs : ∀ b ∈ bs, b.card ≤ 2)
    (hl : ∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, QueryCutLevel.Level n row) :
    ∀ xs ∈ rows, Cuts xs := by
  induction hm generalizing bs with
  | nil => simp
  | @cons xs ys rows zs hm _ ih =>
    cases hb with
    | @cons b _ bs _ hy hb =>
      intro s h
      rcases List.mem_cons.mp h with he | h'
      · subst s
        exact ⟨QuerySegmentsStatic.regular hm hy,hl xs (by simp),
          b,ys,hs b (by simp),hm,hy⟩
      · exact ih hb (fun t ht => hs t (List.mem_cons_of_mem _ ht))
          (fun t ht => hl t (List.mem_cons_of_mem _ ht)) s h'

end FourierSchur.QueryCutLevelRows

end
end

-- Query Key Counts
section

/-! # Lemma 6.1. Occupancies and positions for the dynamic query records -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryKey
open Finset QueryCapacity QueryCutLevel PrefixCoordinates
open scoped Classical
variable {n d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {row : Layer S d} {r : Item S d}
  (e : Fin n ≃ S) (x : Fin n → Fin d) (i : Fin n)

omit [Fintype S] in
theorem reindex_count (A : Finset S) (I : Finset (Fin d)) :
    #{j | e j ∈ A ∧ x j ∈ I} = #{s ∈ A | x (e.symm s) ∈ I} := by
  refine card_bij (fun j _ => e j) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro j hj
    simpa only [mem_filter,mem_univ,true_and,e.symm_apply_apply] using hj
  · intro s hs
    refine ⟨e.symm s,?_,e.apply_symm_apply s⟩
    simpa only [mem_filter,mem_univ,true_and,e.apply_symm_apply] using hs

theorem freq_false (hl : Level k row) (hs : Static row) (hr : r ∈ row)
    (hi : Hit e x i r) :
    QueryScan.freq (encode e row k x) i false =
      #{s ∈ r.1.A | x (e.symm s) ∈ r.1.I} := by
  rw [QueryScan.freq,encode_live e x i hl hs hr hi,← reindex_count]
  simp_rw [fun j => encode_false_iff e x j hl hs hr]

theorem freq_true (hl : Level k row) (hs : Static row) (hr : r ∈ row)
    (hi : Hit e x i r) :
    QueryScan.freq (encode e row k x) i true =
      #{s ∈ r.1.B | x (e.symm s) ∈ r.1.I} := by
  rw [QueryScan.freq,encode_live e x i hl hs hr hi,← reindex_count]
  simp_rw [fun j => encode_true_iff e x j hl hs hr]

theorem singleton (hl : Level k row) (hs : Static row)
    (hi : ¬∃ r ∈ row, Hit e x i r) :
    QueryScan.len (encode e row k x) i = 1 := by
  have he (j : Fin n) : (encode e row k x j).1 = (encode e row k x i).1 ↔ j = i := by
    rw [encode_key_iff e x j i hl hs]
    exact or_iff_left (by rintro ⟨r,hr,_,hi'⟩; exact hi ⟨r,hr,hi'⟩)
  have hf (b : Bool) : QueryScan.freq (encode e row k x) i b =
      if (encode e row k x i).2 = b then 1 else 0 := by
    rw [QueryScan.freq]
    simp [card_filter,he,ite_and]
  rw [QueryScan.len,hf,hf]
  cases (encode e row k x i).2 <;> decide

theorem encode_same (y : Fin n → Fin d) (hl : Level k row) (hs : Static row)
    (he : ∀ j, ∀ r ∈ row, Hit e x j r ↔ Hit e y j r) :
    encode e row k x = encode e row k y := by
  funext j
  refine Prod.ext ?_ rfl
  by_cases h : ∃ r ∈ row, Hit e x j r
  · obtain ⟨r,hr,hx⟩ := h
    rw [encode_live e x j hl hs hr hx,encode_live e y j hl hs hr ((he j r hr).mp hx)]
  · have hy : ¬∃ r ∈ row, Hit e y j r := by
      rintro ⟨r,hr,hy⟩
      exact h ⟨r,hr,(he j r hr).mpr hy⟩
    rw [encode_idle e x j hl h,encode_idle e y j hl hy]

section
variable {m : ℕ} {rs : Layer (Sites m) d} {z : Item (Sites m) d}
  (p : Fin n ≃ Sites m) (u : Sites m → Fin d)

theorem side_count {A : Finset (Sites m)} {a : Bool} (I : Finset (Fin d))
    (ha : ∀ s ∈ A, s.1 = a) :
    #{s ∈ A | (u ∘ p) (p.symm s) ∈ I} = (QueryCapacity.side u a I A).card := by
  apply congrArg Finset.card
  ext s
  simp only [QueryCapacity.side,mem_filter,Function.comp_apply,p.apply_symm_apply]
  exact and_congr_right fun h => (and_iff_right (ha s h)).symm

theorem length_eq (hl : Level k rs) (hs : Static rs) (hr : z ∈ rs)
    (hi : Hit p (u ∘ p) i z) {a b : Bool}
    (ha : ∀ s ∈ z.1.A, s.1 = a) (hb : ∀ s ∈ z.1.B, s.1 = b) :
    QueryScan.len (encode p rs k (u ∘ p)) i = QueryCapacity.occupied u a b z.1 := by
  rw [QueryScan.len,freq_false p _ i hl hs hr hi,freq_true p _ i hl hs hr hi,
    side_count p u _ ha,side_count p u _ hb]
  rfl

end

end FourierSchur.QueryKey

end
end

-- Rect Encoder
section

/-! # Lemma 5.2. Encoding a rectangle

The reusable Fourier circuit is invoked at most three times. The one-letter
alphabet is handled by direct reversible coding. In every other case the
controlled complement has the same error budget as one Fourier call.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.RectEncoder
open Model NandCompiler RectShift
open GateBounds (narrow)
variable {N d v : ℕ} {g δ : ℝ}

def fee (N d v : ℕ) (δ : ℝ) :=
  RectBudget.static N d v + (if d = 1 then 0 else RectPrecision.fee N d v δ)

theorem raw (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (f : (narrow Main.data N v).has g (δ/8)) :
    Move (fun q : Label N d v => ket (input q)) (output hd)
      (3*g+↑(fee N d v δ)) δ := by
  by_cases e : d = 1
  · subst d
    exact one he hv hδ.le f 0
  have hd' : 2 ≤ d := by omega
  have he₁ : 0 < δ/8 := by positivity
  have he₂ : δ/8 ≤ 1/10 := by linarith
  have h := HodgeCircuit.implement N d v he hd' hv (δ/8) he₁ he₂
  have t := join_three he hd' hv he₁ he₂ f h
  apply restrict he hd hv
  have eq : RectOne.final hd (N:=N) (v:=v) = fun i => i.final hd' :=
    funext (RectOne.final_eq hd')
  rw [eq,fee,if_neg e]
  exact weaken t le_rfl (by linarith)

theorem bound : ∃ C c : ℕ, ∀ {N d v : ℕ} {δ : ℝ}, N = d*v → 1 ≤ d → 1 ≤ v →
    0 < δ → δ ≤ 1 → fee N d v δ ≤ C*N*(Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊+1)^c := by
  obtain ⟨C,hC⟩ := RectBudget.static_bound
  obtain ⟨D,c,hD⟩ := RectPrecision.bound
  refine ⟨C+D,max 3 c,?_⟩
  intro N d v δ he hd hv hδ hδ'
  have hd' : d ≤ N := (Nat.le_mul_of_pos_right d hv).trans_eq he.symm
  have hv' : v ≤ N := (Nat.le_mul_of_pos_left v hd).trans_eq he.symm
  have hw := (RectPrecision.widths hδ hδ' hd').1
  have hL := (show 0 < RectPrecision.depth N δ from Nat.succ_pos _)
  rw [fee,add_mul,add_mul]
  apply Nat.add_le_add
  · exact (hC N d v he hd hv).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hw 3).trans
      (Nat.pow_le_pow_right hL (le_max_left ..))))
  · split
    · exact Nat.zero_le _
    · have hn : 2 ≤ N := by omega
      exact (hD N d v hn hd' hv' δ hδ hδ').trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_right ..)))

/-- The operator bound holds simultaneously for all shapes and lengths, and
can be extended by an arbitrary mask register via `masks`. -/
theorem encode : ∃ C c : ℕ, ∀ {N d v : ℕ} {δ g : ℝ}, N = d*v → ∀ hd : 1 ≤ d,
    1 ≤ v → 0 < δ → δ ≤ 1/2 → (narrow Main.data N v).has g (δ/8) →
      Move (fun q : Label N d v => ket (input q)) (output hd)
        (3*g+↑(C*N*(Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊+1)^c)) δ := by
  obtain ⟨C,c,h⟩ := bound
  refine ⟨C,c,?_⟩
  intro N d v δ g he hd hv hδ hδ' f
  exact weaken (raw he hd hv hδ hδ' f)
    (add_le_add le_rfl (Nat.cast_le.mpr (h he hd hv hδ (by linarith)))) le_rfl

end FourierSchur.RectEncoder

namespace FourierSchur.RectEncoder
open Model NandCompiler RectShift
open GateBounds (narrow)

theorem depth {N : ℕ} {A B L : ℝ} (hn : 1 ≤ N) (hN : (N:ℝ) ≤ Real.exp (B*L))
    (hL : 1 ≤ L) (hA : 0 < A) :
    (RectPrecision.depth N (Real.exp (-(A*L))/10) : ℝ) ≤
      8*(Real.log 40 + B + A)*L := by
  let δ := Real.exp (-(A*L))/10
  have hl : 0 < L := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have ht : δ ≤ 1/10 := div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.mpr (by nlinarith)) (by norm_num)
  have hp := (SchurBudget.precision (N+1) δ (by omega) hd ht).2
  have hq : RectPrecision.depth N δ ≤ Nat.clog 2 ⌈(((N+1:ℕ):ℝ)+2)/δ⌉₊+5 := by
    refine Nat.add_le_add (Nat.clog_mono_right _ (Nat.ceil_mono
      (div_le_div_of_nonneg_right ?_ hd.le))) (by decide)
    push_cast
    linarith
  refine (Nat.cast_le.mpr hq).trans (hp.trans ?_)
  have hh : ((N+1:ℕ):ℝ) ≤ 2*Real.exp (B*L) := by
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
    push_cast
    linarith
  have hr : 2*((N+1:ℕ):ℝ)/δ ≤ 40*Real.exp (B*L)/Real.exp (-(A*L)) := by
    unfold δ
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hh' := Real.log_le_log (by positivity) hr
  conv_rhs at hh' => rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_exp,Real.log_exp]
  nlinarith only [hh',mul_le_mul_of_nonneg_left hL
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 40))]

/-- The exponential-precision and exponential-capacity form of Lemma 5.2. -/
theorem exponential (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {N d v : ℕ} {L g : ℝ}, N = d*v → ∀ hd : 1 ≤ d, 1 ≤ v →
    1 ≤ L → (N:ℝ) ≤ Real.exp (B*L) →
    (narrow Main.data N v).has g (Real.exp (-(A*L))/80) →
      Move (fun q : Label N d v => ket (input q)) (output hd)
        (3*g+C*N*L^c) (Real.exp (-(A*L))) := by
  obtain ⟨K,c,h⟩ := encode
  refine ⟨(K:ℝ)*(8*(Real.log 40+B+A))^c,c,?_⟩
  intro N d v L g he hd hv hL hN f
  have hn := hd.trans ((Nat.le_mul_of_pos_right d hv).trans_eq he.symm)
  let δ := Real.exp (-(A*L))/10
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := by
    have h₁ := Real.exp_le_one_iff.mpr (show -(A*L) ≤ 0 by nlinarith)
    unfold δ
    linarith
  rw [show Real.exp (-(A*L))/80 = δ/8 by unfold δ; ring] at f
  refine weaken (h he hd hv hδ hδ' f) ?_ ?_
  · have t := depth hn hN hL hA
    apply add_le_add le_rfl
    change ((K*N*(RectPrecision.depth N δ)^c:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t c)
      (by positivity : (0:ℝ) ≤ K*N)).trans ?_
    exact le_of_eq (by simp only [mul_pow]; ring)
  · unfold δ
    linarith [Real.exp_pos (-(A*L))]

end FourierSchur.RectEncoder

namespace FourierSchur.RectEncoder
open Model NandCompiler RectShift
variable {N d v : ℕ} {g δ : ℝ}

abbrev WithMask (N d v t : ℕ) :=
  {a : EuclideanSpace ℂ (Bits t × Label N d v) // ‖a‖ = 1}

/-- A single physical circuit works on all entangled masks and valid labels.
The input and both output words retain the active size. -/
theorem normalized (hd : 1 ≤ d) (hδ : 0 ≤ δ)
    (h : Move (fun q : Label N d v => ket (input q)) (output hd) g δ) (t : ℕ) :
    Routed (fun a : WithMask N d v t => ∑ p, a.val p • ket (join p.1 (input p.2)))
      (fun a => ∑ p, a.val p • front p.1 (output hd p.2)) g δ := by
  let E := fun p : Bits t × Label N d v => join p.1 (input p.2)
  have he : Function.Injective E := by
    intro p q e
    obtain ⟨u,w⟩ := COneCoherent.join_inj e
    exact Prod.ext u (injective w)
  have hh := masks hd h hδ (X:=Bits t × Label N d v) Prod.snd Prod.fst
  obtain ⟨T,hx,hy,c,hc,ha⟩ := hh.circuit
  refine ⟨T,hx,hy,c,hc,fun a => ?_⟩
  have hn : ‖∑ p, a.val p • ket (E p)‖ = 1 :=
    (ShuffleLift.norm_basis E he a.val).trans a.property
  refine (ha id a.val).trans (le_of_eq ?_)
  change δ * ‖∑ p, a.val p • ket (E p)‖ = δ
  rw [hn,mul_one]

end FourierSchur.RectEncoder

end
end

-- Exterior Power Wire State
section

/-! Coefficients of the actual set-1 alternating register of a single group. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec RectHodge HodgeData Finset
variable {r : ℕ}

def amp (r : ℕ) : Word (r*r) (r+r) → ℂ :=
  fun z => Coset.amp (Stab (copies r)) * signed (copies r) (high r) z

theorem amp_live {z : Word (r*r) (r+r)} (hz : amp r z ≠ 0) :
    ∃ q : Stab (copies r), z = high r ∘ q.val := by
  by_contra! h
  exact hz (by simp [amp,signed,h])

theorem orbit_inj (r : ℕ) :
    Function.Injective (fun q : Stab (copies r) => high r ∘ q.val) := by
  intro p q h
  let a : Ordered (copies r) (r+r) := ⟨high r,high_ordered r⟩
  have he : HodgeOrbit.act (a,p) = HodgeOrbit.act (a,q) := h
  exact congrArg Prod.snd (HodgeOrbit.injective (r+r) (sorted r) he)

theorem amp_at (p : Stab (copies r)) :
    amp r (high r ∘ p.val) = Coset.amp (Stab (copies r)) * sign p.val := by
  rw [amp,signed,sum_eq_single p,if_pos rfl]
  · intro q _ hq
    exact if_neg fun he => hq ((orbit_inj r he).symm)
  · simp

theorem amp_alt (r : ℕ) : alt (copies r) (amp r) := by
  intro g hg z
  by_cases h : ∃ q : Stab (copies r), z = high r ∘ q.val
  · obtain ⟨q,rfl⟩ := h
    let p : Stab (copies r) := ⟨q.val*g,by
      change (copies r ∘ q.val) ∘ g = copies r
      rw [q.property,hg]⟩
    change amp r (high r ∘ p.val) = _
    rw [amp_at,amp_at]
    change _ * sign (q.val*g) = _
    rw [sign_mul]
    ring
  · have h₀ : amp r z = 0 := by_contra fun h' => h (amp_live h')
    rw [h₀,mul_zero]
    by_contra hn
    obtain ⟨q,hq⟩ := amp_live hn
    have hi : copies r ∘ g.symm = copies r := by
      funext t
      simpa using (congrFun hg (g.symm t)).symm
    refine h ⟨⟨q.val*g⁻¹,?_⟩,?_⟩
    · change (copies r ∘ q.val) ∘ g.symm = copies r
      rw [q.property,hi]
    · funext t
      exact (congrArg z (g.apply_symm_apply t)).symm.trans (congrFun hq (g.symm t))

theorem amp_one (r : ℕ) : ∑ z, ‖amp r z‖^2 = 1 := by
  have he : ∑ _q : Stab (copies r), ‖Coset.amp (Stab (copies r))‖^2 =
      ∑ z, ‖amp r z‖^2 := by
    refine Fintype.sum_of_injective _ (orbit_inj r) _ _ ?_ ?_
    · intro z hz
      have h₀ : amp r z = 0 := by_contra fun hn => by
        obtain ⟨p,hp⟩ := amp_live hn
        exact hz ⟨p,hp.symm⟩
      simp [h₀]
    · intro p
      rw [amp_at,norm_mul,sign_abs,mul_one]
  rw [← he,sum_const,card_univ,nsmul_eq_mul]
  change _ * ‖(scale (copies r))⁻¹‖^2 = _
  rw [norm_inv,inv_pow,scale_norm,mul_inv_cancel₀ (stab_pos _).ne']

theorem synthesize {E : Type} [AddCommMonoid E] [Module ℂ E] (G : Word (r*r) (r+r) → E) :
    ∑ z, amp r z • G z = wedge (copies r) (high r) G := by
  symm
  refine Fintype.sum_of_injective _ (orbit_inj r) _ _ ?_ ?_
  · intro z hz
    have h₀ : amp r z = 0 := by_contra fun hn => by
      obtain ⟨p,hp⟩ := amp_live hn
      exact hz ⟨p,hp.symm⟩
    rw [h₀,zero_smul]
  · intro p
    rw [amp_at,smul_smul]

end FourierSchur.ExteriorPowerWire

end
end

-- Cut Insert
section

/-! The upper cut followed by reinsertion is an isometry. Its weighted
Gram matrix gives the marginal law on every shortened prefix. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

open CutRatioUnique

theorem V_iso (ht : 1 < t) (_hd : 0 < d) (k r : ℕ) :
    (V k r d t)ᴴ * V k r d t = 1 := by
  exact V_of_A_iso ht k r d (fun m => U (low r d) m t)
    (fun _ _ a z hn f b i hi => CutLaw.support ht f b i hi a z hn)
    (fun _ _ => (HeckeFactor.U_spec _ _ (zero_lt_one.trans ht)).2)

set_option maxHeartbeats 800000 in
theorem gram (ht : 1 < t) (_hd : 0 < d) (g : ℕ → ℝ)
    (f : ℕ) (b : Bool) (i : ℕ) (hi : i < d) (p q : Labels k (r+d+1))
    {a : Labels m (r+d)} {e : Bool → Fin m → Fin k} (ha : Deletes (r+d) p a e) :
    ((V k r d t)ᴴ * Matrix.diagonal (fun z : Residual k r (d+1) => (g (output f b z i):ℂ)) * V k r d t) p q =
      if p = q then (expect (t⁻¹^2) d (fun u => g (u i)) r (input (trim f b p) b a) : ℂ)
      else 0 := by
  let A : Family r d := fun m => U (low r d) m t
  let G := fun z : Residual k r (d+1) => (g (output f b z i):ℂ)
  let H := fun z : Residual m r d => (g (output (trim f b p) b z i):ℂ)
  let D := fun a : Labels m (r+d) =>
    (expect (t⁻¹^2) d (fun u => g (u i)) r (input (trim f b p) b a):ℂ)
  have hs (a : Labels m (r+d)) (z : Residual m r d) (hn : A m z a ≠ 0) :
      Interlaces a z := fun f b i hi => CutLaw.support ht f b i hi a z hn
  have he (y : Residual k r (d+1)) (z : Residual m r d) (hy : Inserts p y a z) :
      G y = H z := by
    unfold G H
    rw [output_trim hy f b i hi]
  have hd : (A m)ᴴ * Matrix.diagonal H * A m = Matrix.diagonal D := by
    ext a' c
    have eq := congrArg (fun B : Matrix (Labels m (r+d)) (Labels m (r+d)) ℂ => B a' c)
      (prefixLaw (low r d) (low_order r d) ht (fun u => g (u i)) m (trim f b p) b)
    unfold H D A
    rw [Matrix.mul_apply] at eq ⊢
    simp only [Matrix.mul_diagonal,Matrix.diagonal_apply] at eq ⊢
    by_cases h : a' = c <;> simpa only [h,if_false,if_true] using eq
  have eq := lift_gram (q := q) ht A hs ha G H he D hd
  unfold G D A at eq
  unfold V
  rw [Matrix.mul_apply] at eq ⊢
  simp only [Matrix.mul_diagonal] at eq ⊢
  by_cases h : p = q <;> simpa only [h,if_false,if_true] using eq

theorem preserves_interlacing (k r d : ℕ) (A : Family r d)
    (hs : ∀ m ≤ k, ∀ a z, A m z a ≠ 0 → Interlaces a z)
    (p : Labels k (r+d+1)) (y : Residual k r (d+1))
    (h : V_of_A k r d A y p ≠ 0) : Interlaces (d := d+1) (r := r) p y := by
  obtain ⟨m,a,z,hy,hn⟩ := V_of_A_witness h
  have ha := hy.choose_spec.choose_spec.1
  have hm := delete_size ha
  intro f b i hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he|hi'
  · subst i
    exact (output_bottom hy.choose_spec.choose_spec.2.2.2 f b).symm.le
  rw [output_trim hy f b i hi',← input_trim ha f b (r+i) (by omega)]
  exact hs m (by omega) a z hn _ _ _ hi'

theorem support (ht : 1 < t) (p : Labels k (r+d+1)) (y : Residual k r (d+1))
    (h : V k r d t y p ≠ 0) : Interlaces (d := d+1) (r := r) p y :=
  preserves_interlacing k r d (fun m => U (low r d) m t)
    (fun _ _ a z hn f b i hi => CutLaw.support ht f b i hi a z hn) p y h

end FourierSchur.CutInsert

end
end

-- Append Route
section

/-! # Algorithm 5.2. Controlled insertion on the successful branch -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.AppendRoute
open BitCircuit NandCompiler Model Control
variable {r d c M : ℕ}

abbrev Pair (M : ℕ) := Reg M × Reg M

/-- The overflow branch is untouched on the entire physical Hilbert space.
The good branch supports arbitrary coherent sums of valid records. -/
theorem controlled (hM : 0 < M) (hd : d ≤ c) (hc : r+c ≤ 2*M) :
    ∃ N, ∃ hx : width (Pair M × Pair M) ≤ N, ∃ hy : width (Pair M) ≤ N,
      N ≤ width (Pair M × Pair M) + fee M ∧ N ≤ width (Pair M) + fee M ∧
      ∃ g : Circuit (N+1), g.length ≤ 22*fee M ∧
        (∀ (ψ : Space (N+1)) (v : Bits 1), v 0 = true →
          split (flat N 1) (run g ψ) v = split (flat N 1) ψ v) ∧
        ∀ (ψ : Space (N+1)) (v : Bits 1), v 0 = false →
        ∀ (J : Type) [Fintype J] (f : J → Entry M r d c) (α : J → ℂ),
          split (flat N 1) ψ v =
            ReachPad hx (∑ j, α j • ket (code (residual M (f j).z, lower M (r+d) (f j).p))) →
          split (flat N 1) (run g ψ) v =
            ReachPad hy (∑ j, α j • ket (code (residual M (f j).y))) := by
  obtain ⟨N,hx,hy,h₁,h₂,t,ht,he⟩ := reach hM hd hc
  obtain ⟨g,hg,eg⟩ := controlled_circuit t false
  refine ⟨N,hx,hy,h₁,h₂,g,hg.trans (Nat.mul_le_mul_left _ ht),?_,?_⟩
  · intro ψ v hv
    rw [eg,if_neg (by simp [hv])]
  · intro ψ v hv J _ f α hf
    rw [eg,if_pos hv,hf]
    simp only [map_sum,map_smul,he]

end FourierSchur.AppendRoute

end
end

-- Row Recursion Split
section

/-! Algorithm 5.2, lines 3 and 7. Stable compaction of one word.
The packed input uses 1,...,d for residual letters and d+1,...,d+r for
retained letters, with zero reserved for unused positions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AppendRoute AlphabetMask BitCircuit NandCompiler RoutingCircuit
variable {M r d k m : ℕ}

def marks (M d : ℕ) (a : Mask k r m) : Reg M :=
  fun i => if h : i.val < k then
    Sum.elim (fun x : Fin r => digit M (d+x.val+1)) (fun _ => 0) (a.val ⟨i.val,h⟩)
  else 0

def spin (r d : ℕ) (x : Fin (r+d)) : ℕ :=
  if x.val < r then d + x.val else x.val - r

theorem spin_lt (x : Fin (r+d)) : spin r d x < r+d := by
  unfold spin
  split <;> omega

def whole (M : ℕ) (a : Mask k r m) (x : Word m d) : Reg M :=
  encoded M (fun i => spin r d (Sum.elim (Fin.castAdd d) (Fin.natAdd r ∘ x) (a.val i)))

def compact (M : ℕ) (x : Word m d) : Reg M := encoded M (fun i => (x i).val)

theorem aligned (a : Mask k r m) (x : Word m d) (hk : k ≤ M) (hd : r+d ≤ 2*M) :
    Aligned (digit M d) (compact M x) (marks M d a) (whole M a x) := by
  choose f hf using a.property.full
  let e := Fin.castLE hk ∘ f
  have he : StrictMono e := fun i j hij => a.property.slot_lt (hf i) (hf j) hij
  have hz (j : Fin m) : marks M d a (e j) = 0 := by
    simp only [marks,e,Function.comp_apply,Fin.val_castLE,dif_pos (f j).isLt,hf,Sum.elim_inr]
  have front (j : Fin m) (i : Fin M) (hi : i < e j) (h0 : marks M d a i = 0) :
      i ∈ Set.range e := by
    have hl := (show i.val < (f j).val from hi).trans (f j).isLt
    simp only [marks,dif_pos hl] at h0
    cases ha : a.val ⟨i.val,hl⟩ with
    | inl v =>
      rw [ha,Sum.elim_inl] at h0
      have h1 := digit_val (M:=M) (show d+v.val+1 ≤ 2*M by omega)
      rw [h0,Fin.val_zero] at h1
      omega
    | inr u => exact ⟨u,congrArg (Fin.castLE hk) (a.property.slot_eq (hf u) ha)⟩
  have hs := stable_slot _ e he hz front
  have pad (i : Fin M) (hi : i ∉ Set.range e) :
      compact M x ((Tuple.sort (marks M d a)).symm i) = 0 := by
    have hg : ¬ ((Tuple.sort (marks M d a)).symm i).val < m := by
      intro hh
      let j : Fin m := ⟨_,hh⟩
      exact hi ⟨j,(Tuple.sort (marks M d a)).symm.injective (Fin.ext (hs j))⟩
    simp only [compact,encoded,dif_neg hg]
  have hm : m ≤ M := by simpa using Fintype.card_le_of_injective e he.injective
  have hc : (digit M d).val = d := digit_val (by omega)
  intro i
  by_cases hl : i.val < k
  · let l : Fin k := ⟨i.val,hl⟩
    have ha : (whole M a x i).val =
        spin r d (Sum.elim (Fin.castAdd d) (Fin.natAdd r ∘ x) (a.val l)) + 1 := by
      exact encoded_at (fun j => spin r d (Sum.elim (Fin.castAdd d) (Fin.natAdd r ∘ x) (a.val j))) (fun j => (spin_lt _).trans_le hd) hk l
    cases hh : a.val l with
    | inl v =>
      have hx : i ∉ Set.range e := by
        rintro ⟨j,rfl⟩
        change a.val (f j) = Sum.inl v at hh
        rw [hf] at hh
        contradiction
      rw [hh,Sum.elim_inl,spin,Fin.val_castAdd,if_pos v.isLt] at ha
      have hv : (marks M d a i).val = d+v.val+1 := by
        simp only [marks,dif_pos hl,show a.val ⟨i.val,hl⟩ = Sum.inl v from hh,Sum.elim_inl]
        exact digit_val (by omega)
      right
      exact ⟨by rw [Fin.lt_def,hc,hv]; omega, Fin.ext (ha.trans hv.symm),pad i hx⟩
    | inr j =>
      have heq : e j = i := congrArg (Fin.castLE hk) (a.property.slot_eq (hf j) hh)
      rw [hh,Sum.elim_inr,Function.comp_apply,spin,Fin.val_natAdd,if_neg (by omega)] at ha
      left
      refine ⟨heq ▸ hz j,by rw [Fin.le_def,hc]; omega,?_⟩
      have hslot : (Tuple.sort (marks M d a)).symm i = Fin.castLE hm j := by
        apply Fin.ext
        rw [← heq]
        exact hs j
      apply Fin.ext
      rw [hslot,compact,encoded_at _ (fun l => (x l).isLt.trans_le (by omega)) hm]
      omega
  · have h0 : whole M a x i = 0 := by simp only [whole,encoded,dif_neg hl]
    have h1 : marks M d a i = 0 := by simp only [marks,dif_neg hl]
    exact Or.inl ⟨h1,h0.le.trans (Fin.zero_le _),h0.trans (pad i (fun ⟨j,hj⟩ =>
      hl (hj ▸ (show (e j).val < k from (f j).isLt)))).symm⟩

end FourierSchur.RowRecursionSplit

end
end

-- Init Suffix
section

/-! # Algorithm 5.3. Padding each inactive slot with a distinct large letter -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InitSuffix
open Model BitCircuit RoutingCircuit NandCompiler InitLayout InitPacking InitUniform InitArray
open Tableaux (Word)
open FisherParallel (Raw)
open GateBounds (bits)
open SchurFront (field choose_field recordCost)

variable {M d e : ℕ}

abbrev Rows (M e : ℕ) := Data M × (Fin M → Raw (bits e))

def rows (z : Data M) (v : Word M e) : Rows M e :=
  (z,fun i => field (v i))

theorem row_code (z : Data M) (v : Word M e) :
    code (rows z v) = code (z,v) := rfl

theorem low (q : Sample M d) (i : Fin M) (hi : i.val < q.1.1.val) :
    ((digits q).2 i).val = ((padded q).2 i).val := by
  change (value q.1.1 q.2 i).val =
    (CosetPad.pad (Nat.le_of_lt_succ q.1.1.isLt) q.2 i).val
  rw [CosetPad.pad_lt _ _ _ hi,value,dif_pos hi]
  exact Nat.mod_eq_of_lt ((q.2 ⟨i.val,hi⟩).isLt.trans_le
    (Nat.le_pow_clog (by decide : 1 < 2) _))

def dataRow (q : Sample M d) := rows (data q.1) (digits q).2
def padRow (q : Sample M d) := rows (data q.1) (padded q).2

theorem forward (M d : ℕ) :
    From (@dataRow M d) padRow (M * recordCost M (bits (d+M))) := by
  have hu := From.self (@dataRow M d)
  have hv (i : Fin M) : From (@dataRow M d) (fun q => field ((padded q).2 i))
      (recordCost M (bits (d+M))) := by
    refine choose_field (k:=fun q => q.1.1) (r:=fun q => (digits q).2 i)
      hu.fst.fst (hu.snd.get i) i (Fin.natAdd d i) (fun q hi => low q i hi) ?_
    intro q hi
    exact (CosetPad.pad_ge (Nat.le_of_lt_succ q.1.1.isLt) _ _ hi).symm
  have h := hu.fst.pair (From.tab (z:=fun q i => field ((padded q).2 i)) hv)
  rw [Nat.zero_add] at h
  exact h

theorem backward (M d : ℕ) :
    From (@padRow M d) dataRow (M * recordCost M (bits (2^w d))) := by
  have hu := From.self (@padRow M d)
  have hv (i : Fin M) : From (@padRow M d) (fun q => field ((digits q).2 i))
      (recordCost M (bits (2^w d))) := by
    refine choose_field (k:=fun q => q.1.1) (r:=fun q => (padded q).2 i)
      hu.fst.fst (hu.snd.get i) i 0 (fun q hi => (low q i hi).symm) ?_
    intro q hi
    simp [digits,value,not_lt.mpr hi]
  have h := hu.fst.pair (From.tab (z:=fun q i => field ((digits q).2 i)) hv)
  rw [Nat.zero_add] at h
  exact h

def cost (M d : ℕ) := 192 * (M * recordCost M (bits (d+M)) +
  M * recordCost M (bits (2^w d))) + 3 * (width (Rows M (2^w d)) + width (Rows M (d+M)))

theorem route (M d : ℕ) :
    Reach (fun q : Sample M d => ket (code (digits q)))
      (fun q => ket (code (padded q))) (cost M d) := by
  have h := Reach.of_from (forward M d) (backward M d)
  exact h

end FourierSchur.InitSuffix

end
end

-- Init Masks
section

/-! # Algorithm 5.3. External occupancy bits for both words -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.InitMasks
open Model BitCircuit RoutingCircuit NandCompiler
open GateBounds (bits)
open InitPacking (Out)
open InitFlatten (Output)
open SchurFront (from_const)

variable {M d b : ℕ}

abbrev Layout (M d : ℕ) := Output M d × (Fin M → Bool) × (Fin M → Bool)

def mask (k : Fin (M+1)) (i : Fin M) := decide (i.castSucc < k)

@[simp] theorem mask_iff (k : Fin (M+1)) (i : Fin M) :
    mask k i = true ↔ i.val < k.val := by
  rw [mask,decide_eq_true_eq]
  rfl

def frame (hd : 2 ≤ d) (z : Out M d) : Layout M d :=
  (InitFlatten.frame hd z,mask z.1,mask z.1)

def enc (M d : ℕ) (hd : 2 ≤ d) : Out M d ↪ Bits (width (Layout M d)) :=
  ⟨fun z => code (frame hd z), fun _ _ h =>
    InitFlatten.frame_injective hd (congrArg Prod.fst (Encoding.inj h))⟩

def cost (M : ℕ) := M*(2 + (4*bits (M+1)+5))

theorem forward (M : ℕ) (hd : 2 ≤ d) :
    From (@InitFlatten.frame M d hd) (frame hd) (cost M + cost M) := by
  have hu := From.self (@InitFlatten.frame M d hd)
  have h : From (@InitFlatten.frame M d hd) (fun z => mask z.1) (cost M) := by
    apply From.tab
    intro i
    exact (hu.fst.pair (from_const _ i.castSucc)).map
      (show HasCost _ _ from fin_compare (M+1))
  have hp := hu.pair (h.pair h)
  rw [Nat.zero_add] at hp
  exact hp

def budget (M d : ℕ) := 192*(cost M + cost M) +
  3*(width (Output M d) + width (Layout M d))

theorem add (M : ℕ) (hd : 2 ≤ d) :
    Reach (fun z => ket (InitFlatten.encoding M d hd z))
      (fun z => ket (enc M d hd z)) (budget M d) := by
  have h := Reach.of_from (forward M hd)
    (show From (@frame M d hd) (InitFlatten.frame hd) 0 from (From.self _).fst)
  exact h

theorem charge (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    budget M d ≤ 100000*M*(b+1) := by
  have hw : width (Output M d) = bits (M+1)+(M*bits d+(M*bits d+(1+CosetCode.m M))) :=
    InitFlatten.pack_width M d
  have hb₁ : bits d ≤ b := Nat.clog_le_of_le_pow (by omega)
  have hb₂ : bits (M+1) ≤ b := Nat.clog_le_of_le_pow (by omega)
  have h₁ := Nat.mul_le_mul_left M hb₁
  have h₂ := Nat.mul_le_mul_left M hb₂
  have h₃ : bits (M+1) ≤ M*bits (M+1) := Nat.le_mul_of_pos_left _ (by omega)
  have h₄ := CosetFrame.source_width M
  have hmasks : width (Fin M → Bool) = M := by
    rw [width_function,Fintype.card_fin]
    change M*1 = M
    exact Nat.mul_one _
  have hL : width (Layout M d) = width (Output M d) + M + M := by
    rw [width_product,width_product (A:=Fin M → Bool),hmasks,Nat.add_assoc]
  rw [budget,hL,hw,cost]
  nlinarith only [h₁,h₂,h₃,h₄,hm,Nat.zero_le (M*bits d)]

end FourierSchur.InitMasks

end
end

-- Tensor Call State
section

/-! # Section 8. Occupation amplitudes jointly indexed by H and the saved labels -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorCall
open ShearGatesWords (Block)
open ShearEndJoint (State)
open TensorPad (T)
open TensorAction (compress active)
open SchurFront (VariableInput)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

abbrev Sample (l a p d : ℕ) := Data l a (Block a p) (ShearGates.Hamiltonian d)

variable {l a p d : ℕ}

def state (ha : 2 ≤ a) (μ : Block a p → ℂ) (x : Block a p → VariableInput l a) :
    State (T l a) a p l :=
  WithLp.toLp 2 fun t => WithLp.toLp 2 fun h =>
    μ h • compress (fits t.val) (active ha t) (block (x h) t.val)

theorem state_apply (ha : 2 ≤ a) (μ : Block a p → ℂ) (x : Block a p → VariableInput l a)
    (t : T l a) (h : Block a p) :
    state ha μ x t h = μ h • compress (fits t.val) (active ha t) (block (x h) t.val) := rfl

theorem state_promise (ha : 2 ≤ a) (w : Sample l a p d) (t : T l a) (h : Block a p)
    (hn : state ha w.weight w.src t h ≠ 0) : ShearGates.Hamiltonian d h (w.U h) := by
  apply w.promise h
  intro hz
  exact hn (by rw [state_apply,hz,zero_smul])

theorem promised_unitary [NeZero a] {h : Block a p} {U : Mat a}
    (hp : ShearGates.Hamiltonian d h U) : U ∈ Matrix.unitaryGroup (Fin a) ℂ := by
  obtain ⟨hs,hn,rfl⟩ := hp
  exact (Shears.taylor_control _ hs hn 0).1

end FourierSchur.TensorCall

end
end

-- Tensor Match Tag
section

/-! # Lemma 3.3. From stable pairs to letter-major occupation registers
The dummy row is discarded only after restriction to the active prefix.
For padded inputs it contains only copies of the zero letter. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.TensorMatch
open Tableaux (Word)
open TensorBundle (row val put)
open TensorPad (T Pairs tag pad)
open TensorAction (tagcount count_apply)
open TensorCall (rows fits)
open ShearEndAction (cutoff)
open Finset
open scoped Classical
variable {k l a : ℕ}

theorem tag_iff (hk : k ≤ l) (r z w : Word k a) :
    tagcount hk r z = tagcount hk r w ↔
      ∃ σ : Coset.Perm k, Coset.move σ r = r ∧ Coset.move σ z = w := by
  rw [← counts_iff]
  unfold tagcount
  rw [Equiv.apply_eq_iff_eq,Subtype.mk.injEq]

theorem signal_ext {u v : ↥(cutoff a l)}
    (h : ∀ i j : Fin a, u.val (Sum.inl (i,j)) = v.val (Sum.inl (i,j))) : u = v := by
  apply (ShearEndJoint.signal a l).injective
  apply Subtype.ext
  exact funext fun i => h i.1 i.2

def data (t : T l a) (μ : Pairs l a) : Word t.val.1.val a :=
  (val ∘ μ.val) ∘ Fin.castLE (fits t.val)

def occupation (ha : 2 ≤ a) (t : T l a) (μ : Pairs l a) : ↥(cutoff a l) :=
  tagcount (fits t.val) (TensorAction.active ha t) (data t μ)

theorem trim (ha : 2 ≤ a) (t : T l a) (y : Word l a) (i j : Fin a) :
    (tagcount (fits t.val) (TensorAction.active ha t) (y ∘ Fin.castLE (fits t.val))).val (Sum.inl (i,j)) =
      TensorRows.count (t.val.1,rows ha t.val,y) j i := by
  rw [count_apply,TensorRows.count]
  refine card_bij' (fun b _ => Fin.castLE (fits t.val) b)
    (fun b hb => ⟨b.val,(mem_filter.mp hb).2.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _,b.isLt,(mem_filter.mp hb).2⟩
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.2⟩

theorem labels (ha : 2 ≤ a) (t : T l a) (μ : Pairs l a) :
    TensorRows.flat (TensorRows.counts (t.val.1,rows ha t.val,val ∘ μ.val)) =
      TensorShear.label (occupation ha t μ) := by
  funext i
  unfold TensorShear.label TensorRows.flat TensorRows.counts occupation data
  rw [trim]
  rfl

theorem joint (ha : 2 ≤ a) (t : T l a) (y : Word l a) (i j : Fin a) :
    (tagcount (fits t.val) (TensorAction.active ha t) (y ∘ Fin.castLE (fits t.val))).val (Sum.inl (i,j)) =
      #{b : Fin l | (tag ha t).val b = i.castSucc ∧ y b = j} := by
  rw [trim,TensorRows.count]
  congr 1
  ext b
  by_cases hb : b.val < t.val.1.val
  · simp [TensorPad.tag_active ha t b hb,hb]
  · simp [TensorPad.tag_unused ha t b (le_of_not_gt hb),hb,(Fin.castSucc_lt_last i).ne']

theorem sorted_tag (ha : 2 ≤ a) (t : T l a) (y : Word l a) :
    row ∘ (Coset.sort (put (tag ha t).val y)).val = (tag ha t).val := by
  let μ := Coset.sort (put (tag ha t).val y)
  let p := Coset.sorter (put (tag ha t).val y)
  have he : row ∘ μ.val = Coset.move p (tag ha t).val := by
    unfold μ p
    rw [← Coset.sorter_spec]
    exact congrArg (Coset.move (Coset.sorter (put (tag ha t).val y))) (TensorBundle.row_put _ _)
  rw [← TensorPad.sort_row μ,he,Coset.sort_move,Coset.sort_id]

theorem occupation_sort (ha : 2 ≤ a) (t : T l a) (y : Word l a) :
    occupation ha t (Coset.sort (put (tag ha t).val y)) =
      tagcount (fits t.val) (TensorAction.active ha t) (y ∘ Fin.castLE (fits t.val)) := by
  let μ := Coset.sort (put (tag ha t).val y)
  have hp : put (tag ha t).val (val ∘ μ.val) = μ.val := by
    have h := TensorBundle.put_split μ.val
    rw [sorted_tag ha t y] at h
    exact h
  have he : Coset.sort (put (tag ha t).val (val ∘ μ.val)) = μ := by
    rw [hp,Coset.sort_id]
  refine signal_ext fun i j => ?_
  rw [occupation,data,joint,joint]
  exact (joint_counts_iff (tag ha t).val (val ∘ μ.val) y).mp he i.castSucc j

variable [NeZero a]

def pairs (ha : 2 ≤ a) (t : T l a) (z : Word t.val.1.val a) : Pairs l a :=
  Coset.sort (put (tag ha t).val (pad t z))

theorem recover (t : T l a) (z : Word t.val.1.val a) :
    pad t z ∘ Fin.castLE (fits t.val) = z := funext (TensorPad.pad_at t z)

theorem occupation_pairs (ha : 2 ≤ a) (t : T l a) (z : Word t.val.1.val a) :
    occupation ha t (pairs ha t z) = tagcount (fits t.val) (TensorAction.active ha t) z := by
  rw [pairs,occupation_sort,recover]

theorem pairs_iff (ha : 2 ≤ a) (t : T l a) (z w : Word t.val.1.val a) :
    pairs ha t z = pairs ha t w ↔
      tagcount (fits t.val) (TensorAction.active ha t) z = tagcount (fits t.val) (TensorAction.active ha t) w := by
  constructor
  · intro h
    rw [← occupation_pairs,← occupation_pairs,h]
  · intro h
    apply (joint_counts_iff (tag ha t).val (pad t z) (pad t w)).mpr
    intro i j
    cases i using Fin.lastCases with
    | cast i =>
      rw [← joint,← joint,recover,recover,h]
    | last =>
      congr 1
      apply Finset.ext
      intro b
      rw [Finset.mem_filter,Finset.mem_filter]
      by_cases hb : b.val < t.val.1.val
      · simp [TensorPad.tag_active ha t b hb,(Fin.castSucc_lt_last _).ne]
      · rw [pad,pad,dif_neg hb,dif_neg hb]

theorem pairs_orbit (ha : 2 ≤ a) (t : T l a) (z w : Word t.val.1.val a) :
    pairs ha t z = pairs ha t w ↔
    ∃ σ : Coset.Perm t.val.1.val, Coset.move σ (TensorAction.active ha t) = TensorAction.active ha t ∧
      Coset.move σ z = w := by
  rw [pairs_iff,tag_iff]

end FourierSchur.TensorMatch

end
end

-- Tensor Shear Route
section

/-! # Lemma 3.3. The joint occupation encoding as a sum of physical basis states -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.TensorShear
open scoped ShearGatesPhysical
open Model Control NandCompiler BitCircuit
open GridFlagAux (branch branch_at branch_ket)
open FisherParallel (Raw)
open ShearGatesWords (Block)
open ShearEndWires (modes controlWidth)
open ShearEndAction (cutoff)
open ShearEndAggregate ShearEndJoint
open LinearOccupationArray (N B)

variable {a l p κ t b : ℕ} {R : Type}

def inside (κ t b : ℕ) (h : Block a p) (u : ↥(cutoff a l)) :=
  ((((⟨zeros _⟩ : Raw (N (modes a) κ + t)),ShearEndWires.label u.val),h),
    (⟨zeros _⟩ : Raw b))

theorem register_sum (v : State R a p l) (r : R) (κ t : ℕ) :
    register κ t (cutoff a l) (fun _ : Block a p => (1 : ℂ))
      (fun h => ShearEndUnitary.coefs a l (v r h)) =
    ∑ h : Block a p, branch (code h)
      (start κ t (cutoff a l) (ShearEndUnitary.coefs a l (v r h))) := by
  apply (split (flat (SumWidth a κ t) (controlWidth a p))).injective
  apply PiLp.ext
  intro j
  obtain ⟨h,rfl⟩ := (controls a p).surjective j
  change split _ (register _ _ _ _ _) (code h) =
    split _ (∑ i : Block a p, branch (code i)
      (start κ t (cutoff a l) (ShearEndUnitary.coefs a l (v r i)))) (code h)
  rw [read_register, one_smul,map_sum, WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single h]
  · rw [branch_at,if_pos rfl]
  · intro i _ hi
    rw [branch_at,if_neg (fun e => hi (Encoding.inj e.symm))]
  · simp

theorem start_sum (y : ShearEndUnitary.Occupation a l) (κ t : ℕ) :
    start κ t (cutoff a l) (ShearEndUnitary.coefs a l y) =
    ∑ u : ↥(cutoff a l), y u •
      ket (join (zeros (N (modes a) κ+t)) (code (ShearEndWires.label u.val))) := by
  rw [start,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ShearEndUnitary.coefs_on]
  exact congrArg (fun x => y u • x)
    (branch_ket (code (ShearEndWires.label u.val)) (zeros (N (modes a) κ+t)))

theorem code_join {X Y : Type} [Encoding X] [Encoding Y] (x : X) (y : Y) :
    code (x,y) = join (code x) (code y) :=
  GridFlagAux.code_pair x y

theorem expand (v : State R a p l) (r : R) (κ t b : ℕ) :
    ShearEndJoint.encode κ t b v r =
      ∑ h : Block a p, ∑ u : ↥(cutoff a l), v r h u • ket (code (inside κ t b h u)) := by
  change clean _ b (register κ t (cutoff a l) (fun _ : Block a p => (1 : ℂ))
    (fun h => ShearEndUnitary.coefs a l (v r h))) = _
  rw [register_sum]
  simp only [start_sum,map_sum,map_smul,branch_ket,clean_ket,inside,code_join]
  rfl

end FourierSchur.TensorShear

/-! # Lemma 3.3. Clean two-way wiring around the shear simulator -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical
namespace FourierSchur.TensorShear
open scoped ShearGatesPhysical
open Model Control NandCompiler BitCircuit RoutingCircuit
open FisherParallel (Raw)
open ShearGatesWords (Block)
open ShearEndWires (modes)
open ShearEndAction (cutoff)
open ShearEndAggregate (widthAll)
open ShearEndJoint (State)
open TensorCall (Header header)
open TensorPad (T)
open LinearOccupationArray (N)

variable {a p l κ t b : ℕ} [NeZero l]

abbrev Index (l a p : ℕ) := Block a p × T l a × ↥(cutoff a l)

def start (x : Index l a p) := (x.1, header x.2.1.val,label x.2.2)

def finish (κ t b : ℕ) (x : Index l a p) :=
  (header x.2.1.val,inside κ t b x.1 x.2.2)

theorem send (κ t b : ℕ)
    (hf : From (label (a:=a) (l:=l)) (fun u => ShearEndWires.label u.val) (fee a)) :
    From (start (l:=l) (a:=a) (p:=p)) (finish κ t b) (fee a+4) := by
  let s := start (l:=l) (a:=a) (p:=p)
  have h := From.self s
  have hs := h.snd.snd.trans (hf.restrict (fun i : Index l a p => i.2.2))
  have hz : From s (fun _ => (⟨zeros _⟩ : Raw (N (modes a) κ+t))) 2 :=
    ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have hy : From s (fun _ => (⟨zeros _⟩ : Raw b)) 2 :=
    ⟨_,HasCost.const _ _,fun _ => rfl⟩
  exact (h.snd.fst.pair (((hz.pair hs).pair h.fst).pair hy)).weaken (by omega)

theorem receive (κ t b : ℕ)
    (hg : From (fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val) (label (a:=a) (l:=l)) (fee a)) :
    From (finish (l:=l) (a:=a) (p:=p) κ t b) start (fee a) := by
  have h := From.self (finish (l:=l) (a:=a) (p:=p) κ t b)
  have hs := h.snd.fst.fst.snd.trans (hg.restrict (fun i : Index l a p => i.2.2))
  exact (h.snd.fst.snd.pair (h.fst.pair hs)).weaken (by omega)

def charge (l a p κ t b : ℕ) :=
  192*((fee a+4)+fee a)+3*(widthOut l a p+(width (Header l)+(widthAll a p κ t+b)))

theorem wire (κ t b : ℕ)
    (hf : From (label (a:=a) (l:=l)) (fun u => ShearEndWires.label u.val) (fee a))
    (hg : From (fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val) (label (a:=a) (l:=l)) (fee a)) :
    Reach (fun i : Index l a p => ket (code (start i)))
      (fun i => ket (code (finish κ t b i))) (charge l a p κ t b) :=
  Reach.of_from (send κ t b hf) (receive κ t b hg)

theorem embed_expand (v : State (T l a) a p l) (κ t b : ℕ) :
    embed (ShearEndJoint.encode κ t b v) =
      ∑ h : Block a p, ∑ r : T l a, ∑ u : ↥(cutoff a l),
        v r h u • ket (code (finish κ t b (h,r,u))) := by
  rw [embed]
  conv_rhs => rw [Finset.sum_comm]
  simp only [expand,map_sum,map_smul,TensorCall.store_ket,finish,code_join]

theorem route (κ t b : ℕ)
    (hf : From (label (a:=a) (l:=l)) (fun u => ShearEndWires.label u.val) (fee a))
    (hg : From (fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val) (label (a:=a) (l:=l)) (fee a)) :
    Reach (fun v : State (T l a) a p l => encode v)
      (fun v => embed (ShearEndJoint.encode κ t b v)) (charge l a p κ t b) := by
  obtain ⟨M,hx,hy,hm,hn,c,hc,he⟩ := wire (p:=p) κ t b hf hg
  refine ⟨M,hx,hy,hm,hn,c,hc,fun v => ?_⟩
  simp only [embed_expand,encode,map_sum,map_smul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun u _ => congrArg (fun z => v r h u • z) ?_
  have e := he (h,r,u)
  simp only [start,code_join] at e
  exact e

end FourierSchur.TensorShear

/-! # Lemma 3.3. The full charge for the two register changes and the controlled shear -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace FourierSchur.TensorShear
open BitCircuit
open ShearGatesBudget (parameter)
open ShearEndBudget (bound labels_bits)
open ShearEndWires (modes controlWidth)
open ShearEndAggregate (widthAll)
open TensorCall (Header)
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels)

variable {l a p κ t b : ℕ} {K τ : ℝ}

theorem header_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (p κ : ℕ) :
    width (Header l) ≤ 10*a^2*parameter a p κ := by
  let q := parameter a p κ
  have hh : 1 ≤ a^2 := by
    have h : 0 < a^2 := by positivity
    omega
  have h₀ : Nat.clog 2 (l+1) ≤ 2*q :=
    (Nat.clog_mono_right 2 (show l+1 ≤ 2*modes a from by unfold modes; omega)).trans
      ((labels_bits a).trans (by unfold q parameter; omega))
  have h₁ := Nat.mul_le_mul hl ((Nat.clog_mono_right 2 (Nat.le_succ l)).trans h₀)
  have h₂ := Nat.mul_le_mul_right q hh
  change Nat.clog 2 (l+1) +
    (l*(Nat.clog 2 l+Nat.clog 2 l) + l*(Nat.clog 2 l+Nat.clog 2 l)) ≤ 10*a^2*q
  nlinarith only [h₀,h₁,h₂]

theorem labels_bound (a p κ : ℕ) :
    width (Labels (a*a)) ≤ 2*a^2*parameter a p κ ∧
      fee a ≤ 12*a^2*parameter a p κ := by
  have h : bits (modes a) ≤ 2*parameter a p κ :=
    (labels_bits a).trans (by unfold parameter; omega)
  have h' : bits (a*a) ≤ 2*parameter a p κ := by
    apply le_trans _ h
    apply Nat.clog_mono_right
    rw [modes,sq]
    omega
  constructor
  · change Fintype.card (Fin (a*a)) * bits (a*a) ≤ _
    rw [Fintype.card_fin]
    nlinarith only [Nat.mul_le_mul_left (a*a) h']
  · have hp : 1 ≤ parameter a p κ := by unfold parameter; omega
    unfold fee
    apply (Nat.mul_le_mul_left _ (show bits (modes a)*2+2 ≤ 6*parameter a p κ by omega)).trans
    unfold modes
    exact le_of_eq (by ring)

theorem charge_bound (ha : 2 ≤ a) (hl : l ≤ a^2) :
    charge l a p κ t b ≤ 6000*a^2*parameter a p κ + 6*(widthAll a p κ t+b) := by
  have h := header_bound ha hl p κ
  obtain ⟨hx,hf⟩ := labels_bound a p κ
  have hc : controlWidth a p ≤ widthAll a p κ t+b :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hq : 1 ≤ a^2*parameter a p κ := by
    have : 0 < parameter a p κ := by unfold parameter; omega
    exact Nat.one_le_of_lt (by positivity)
  unfold charge widthOut
  nlinarith only [h,hx,hf,hc,hq]

theorem gate_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (hτ : Rank.omega < τ)
    (hw : ((widthAll a p κ t+b : ℕ):ℝ) ≤ bound K τ a p κ) :
    (charge l a p κ t b : ℝ) + bound K τ a p κ + (charge l a p κ t b : ℝ)
      ≤ bound (12000 + 13*K) τ a p κ := by
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast show 1 ≤ a by omega
  have h₂ : (a:ℝ)^2 ≤ (a:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num; linarith [Rank.two_le_omega])
  have h₃ : 1 ≤ (parameter a p κ:ℝ) := by
    exact_mod_cast (show 1 ≤ parameter a p κ by unfold parameter; omega)
  have h₄ : (a:ℝ)^2 * (parameter a p κ:ℝ) ≤
      (a:ℝ)^τ * (parameter a p κ:ℝ)^22 :=
    mul_le_mul h₂ (le_self_pow₀ h₃ (by decide)) (by positivity) (by positivity)
  have hc : (charge l a p κ t b : ℝ) ≤
      6000*(a:ℝ)^2*(parameter a p κ:ℝ) + 6*((widthAll a p κ t+b : ℕ):ℝ) := by
    exact_mod_cast charge_bound ha hl
  unfold bound at hw ⊢
  linarith only [hc,h₄,hw]

end FourierSchur.TensorShear

end
end

-- Interaction Layer Price Orient
section

/-! Every orientation uses the same paid circuit up to conjugation
and reversal. Repeating a query repeats its complete transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open PrefixCoordinates QueryPhysical QueryPulse Model
open PhaseLogCalls PhaseLogRetained QuerySegmentsFlags
open QuerySegmentsConjugate (bar clean_bar run_bar bar_sub bar_norm bar_twice)
variable {k d n m B F : ℕ} {X J : Type} {δ H : ℝ} {lib : QueryPhysical.Library}

theorem pad_bar (hm : n ≤ m) (v : Space n) :
    ReachPad hm (bar v) = bar (ReachPad hm v) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [ReachPad_add,clean_bar]

theorem Paid.conjugated {u : X → Space n} {v : X → Space m} (h : Paid lib u v B F H δ) :
    Paid lib (fun x => bar (u x)) (fun x => bar (v x)) B F H δ := by
  obtain ⟨N,hx,hy,h₁,h₂,c,g,hg,l,hl,hm,hbill,he⟩ := h
  refine ⟨N,hx,hy,h₁,h₂,c.map QuerySegmentsConjugate.gate,g,hg,l,hl,hm,hbill.conjugate,?_⟩
  intro x
  rw [pad_bar,pad_bar,run_bar,← bar_sub,bar_norm]
  exact he x

variable [Fintype J] (P : PiLp 2 (fun _ : J => U k d) →ₗᵢ[ℂ] Model.Space n)

theorem mirrored_io (hP : RealEncoding P) (b : Bool) (x y : X → J → U k d)
    (h : Paid lib (fun i => pack P (fun j => mirror b (x i j)))
      (fun i => pack P (fun j => mirror b (y i j))) B F H δ) :
    Paid lib (fun i => pack P (x i)) (fun i => pack P (y i)) B F H δ := by
  cases b
  · exact h
  · have hc := h.conjugated
    simp only [mirror,if_true,hP _,bar_twice] at hc
    exact hc

theorem oriented (hP : RealEncoding P) (c b : Bool) (q : J → Query)
    (hc : ∀ j, (q j).conjugate = c) (hb : ∀ j, (q j).inverse = b)
    (S : ℝ → Mat k d) (hs : ∀ j, S (q j).parameter ∈ unitary (Mat k d))
    (v : X → J → U k d)
    (h : Paid lib (fun x => pack P (fun j => start (q j) S (v x j)))
      (fun x => pack P (fun j => op k d (S (q j).parameter)
        (start (q j) S (v x j)))) B F H δ) :
    Paid lib (fun x => pack P (v x))
      (fun x => pack P (fun j => op k d (PhaseLogCalls.gate S (q j)) (v x j))) B F H δ := by
  have hu (j : J) := gate_start (q j) S (hs j)
  simp only [hu] at h
  simp only [start,hc,hb] at h
  cases b
  · exact mirrored_io P hP c _ _ h
  · exact (mirrored_io P hP c (fun x j => op k d (PhaseLogCalls.gate S (q j)) (v x j)) v h).symm

theorem program (h : J → ℝ) (S : ℝ → Mat k d) (hP : RealEncoding P) (l : List Query)
    (hs : ∀ q ∈ l, ∀ j, S (branch h q j).parameter ∈ unitary (Mat k d))
    {domain : Query → (X → J → U k d) → Prop}
    (hc : ∀ q ∈ l, ∀ v, domain q v →
      Paid lib (fun x => pack P (v x)) (fun x => pack P (fun j =>
        op k d (S (branch h q j).parameter) (v x j))) B F H δ)
    (v : X → J → U k d) (hr : Ready h S domain l v) :
    Paid lib (fun x => pack P (v x))
      (fun x => pack P (fun j => op k d (PhaseLogCalls.run S (l.map (scale (-(h j))))) (v x j)))
      (l.length * B) (l.length * F) H (l.length * δ) := by
  induction l generalizing v with
  | nil =>
    simpa [PhaseLogCalls.run] using! (Paid.ordinary (lib:=lib) (H:=H) (Reach.refl (fun x => pack P (v x))).close)
  | cons q l ih =>
    rw [Ready] at hr
    have h₁ := oriented P hP q.conjugate q.inverse (branch h q)
      (fun _ => rfl) (fun _ => rfl) S (hs q (by simp)) v (hc q (by simp) _ hr.1)
    have h₂ := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      (fun z hz => hc z (List.mem_cons_of_mem _ hz)) (next h S q v) hr.2
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.map_cons,
      PhaseLogCalls.run,map_mul,mul_apply_eq_comp]
    rw [Nat.add_comm,Nat.add_comm (l.length*F),add_comm ((l.length:ℝ)*_)]
    exact h₁.trans h₂

end FourierSchur.InteractionLayerPrice

end
end

-- Interaction Layer Layout Slots
section

/-! Extend an addressed sublist of pulses to all occurrences of a
rectangular bank. Live pulses may act on different wires and on entangled
states. All other occurrences share a single clean physical register. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model Control QueryPhysical QueryCapacity BitCircuit ShuffleLift
open GridFlagAux (turn)
open NandCompiler (zeros ket)
variable {p K j D n a M r : ℕ} {X : Type} {q l : List (ℕ × ℕ)}
  {x y : X → Space n} {sizes : Finset ℕ}

theorem split_tail (u : Space n) (s : Bits n) (a : ℕ) :
    split (turn (flat n a)) (clean n a u) s = u s • ket (zeros a) := by
  apply PiLp.ext
  intro z
  rw [split_pack,GridFlagAux.pack_turn,← split_pack,
    show split (flat n a) (clean n a u) z = if z = zeros a then u else 0 from clean_block _ _]
  by_cases h : z = zeros a
  · simp [h,ket]
  · simp [h,ket]

theorem step_pad (h : Step p K j D x y) (hsize : n ≤ a) :
    Step p K j D (fun i => ReachPad hsize (x i)) (fun i => ReachPad hsize (y i)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hsize
  rw [ReachPad_add]
  exact step_slot h (flat n m) (zeros m)

theorem step_idle (p K D : ℕ) (hj : 0 < j) (x : X → Space n)
    (hsize : wiresCount p K j ≤ a) :
    Step p K j D (fun i => clean n a (x i)) (fun i => clean n a (x i)) := by
  let t := wiresCount p K j
  have he : Step p K j D (fun i => clean n t (x i)) (fun i => clean n t (x i)) := by
    refine ⟨n,turn (flat n t),?_⟩
    intro i z
    rw [split_tail]
    exact idle_ideal p K D hj _
  have h := step_pad he (Nat.add_le_add_left hsize n)
  simp only [← ReachPad_add,ReachPad_comp] at h
  rw [← ReachPad_add]
  exact h

theorem wire_count (p K j : ℕ) :
    wiresCount p K j = 2*p+4 + (1+(K+K)) + (K+K)*Nat.clog 2 j := by
  simp only [wiresCount,Controls,ElementaryFixed.W,Model.Bits,Tableaux.Word,
    width_product,width_function,width_bitvec,Fintype.card_fin]
  change 2*p+4+(1+(K*1+K*1))+(K+K)*Nat.clog 2 j = _
  rw [mul_one]

theorem wires_le (p : ℕ) (hk : K ≤ M) (hj : j ≤ r) :
    wiresCount p K j ≤ wiresCount p M r := by
  rw [wire_count,wire_count]
  exact Nat.add_le_add (by omega)
    (Nat.mul_le_mul (by omega) (Nat.clog_mono_right _ hj))

theorem pad_schedule (h : Schedule p D q x y) (hs : q.Sublist l)
    (hh : Suitable M r l) :
    Schedule p D l (fun i => clean n (wiresCount p M r) (x i))
      (fun i => clean n (wiresCount p M r) (y i)) := by
  induction hs generalizing x with
  | slnil =>
    change x = y at h
    subst x
    rfl
  | cons u _ ih =>
    obtain ⟨K,j⟩ := u
    obtain ⟨_,hk,hj,hr⟩ := hh K j List.mem_cons_self
    exact ⟨_,step_idle p K D hj x (wires_le p hk hr),
      ih h (fun a b hab => hh a b (List.mem_cons_of_mem _ hab))⟩
  | cons_cons u _ ih =>
    obtain ⟨K,j⟩ := u
    obtain ⟨z,hz,hy⟩ := h
    exact ⟨_,step_slot hz (flat n (wiresCount p M r)) (zeros _),
      ih hy (fun a b hab => hh a b (List.mem_cons_of_mem _ hab))⟩

theorem active_slots (h : Schedule p D q x y) (hs : q.Sublist (requests M sizes))
    (hM : 0 < M) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r) :
    Schedule p D (requests M sizes) (fun i => clean n (wiresCount p M r) (x i))
      (fun i => clean n (wiresCount p M r) (y i)) := by
  refine pad_schedule h hs ?_
  intro K j h
  obtain ⟨hk,hj'⟩ := requests_mem h
  exact ⟨bucket_pos hM hk,(bucket_spec hk).1,hj j hj'⟩

theorem single_slot (h : Step p K j D x y) (hk : K ∈ buckets M) (hj : j ∈ sizes)
    (hM : 0 < M) (hh : ∀ j ∈ sizes, 0 < j ∧ j ≤ r) :
    Schedule p D (requests M sizes) (fun i => clean n (wiresCount p M r) (x i))
      (fun i => clean n (wiresCount p M r) (y i)) := by
  refine active_slots (q:=[(K,j)]) ⟨y,h,rfl⟩ (List.singleton_sublist.mpr ?_) hM hh
  refine List.mem_flatMap.mpr ⟨j,Finset.mem_toList.mpr hj,
    List.mem_flatMap.mpr ⟨K,Finset.mem_toList.mpr hk,List.mem_replicate.mpr ⟨?_,rfl⟩⟩⟩
  exact ne_of_gt (Nat.div_pos (by have := (bucket_spec hk).1; omega) (bucket_pos hM hk))

end FourierSchur.InteractionLayerLayout

end
end

-- Query Segments Tables
section

/-! # Digital time tables, clean input/output, and the ancilla-inclusive pulse bill -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QuerySegmentsBank
open QueryPulse QuerySegments QueryPhysical Model Duhamel ElementaryFixed

variable {J X E U : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] {q k n p M r D b f : ℕ}
    {Y : Fin q → End E} (F : Flow Y) (e : E →ₗᵢ[ℂ] U)
    (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)

def input (v : J → E) := pack P (fun j => e (v j))

theorem input_norm (v : J → E) : ‖input e P v‖ = Real.sqrt (square v) := by
  rw [input,pack,P.norm_map,← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
    square,tsum_fintype]
  simp

theorem input_eq (v w : J → E) (hh : ∀ j, ‖v j‖ = ‖w j‖) :
    ‖input e P v‖ = ‖input e P w‖ := by
  simp only [input_norm,square,hh]

def Fits (X : Type) (p M r D b f : ℕ) (z : J → RegisterWord q k) : Prop :=
  ∀ (i : Fin q) (t : J → W k), Tables z i t → (∀ j, |val (t j)| ≤ 1) →
    ∀ v : X → J → E, (∀ x, ‖input e P (v x)‖ ≤ 1) →
      Layout p M r D b f (fun x => input e P (v x))
        (fun x => input e P (fun j => F.P i (val (t j)) (v x j)))

theorem fits_trace (l : List (Fin q)) (z : J → RegisterWord q k)
    (hs : ∀ j, (z j).map Prod.fst = l) (ha : ∀ j, ∀ a ∈ z j, |val a.2| ≤ 1)
    (ht : Fits F e P X p M r D b f z) (v : X → J → E)
    (hv : ∀ x, ‖input e P (v x)‖ ≤ 1) : Trace F p M r D b f (input e P) l.length z v := by
  induction l generalizing z v with
  | nil =>
    have hz : z = fun _ => [] := by funext j; simpa using hs j
    rw [hz]
    exact .nil v
  | cons i l ih =>
    have hd (j : J) : ∃ t : W k, ∃ y : RegisterWord q k,
        z j = (i,t)::y ∧ y.map Prod.fst = l := by
      have h := hs j
      cases hx : z j with
      | nil => simp [hx] at h
      | cons x y =>
        obtain ⟨u,t⟩ := x
        simp only [hx,List.map_cons,List.cons.injEq] at h
        exact ⟨t,y,by rw [h.1],h.2⟩
    choose t y he hy using hd
    have hb (a : J) : |val (t a)| ≤ 1 := ha a (i,t a) (by rw [he]; simp)
    have h' : Fits F e P X p M r D b f y := by
      rintro j s ⟨m,hm⟩
      exact ht j s ⟨m+1,fun a => by rw [he]; simpa using hm a⟩
    have ha' (a : J) (x) (hx : x ∈ y a) : |val x.2| ≤ 1 :=
      ha a x (by rw [he]; exact List.mem_cons_of_mem _ hx)
    rw [show z = fun j => (i,t j)::y j from funext he]
    refine .cons i t y v hb (ht i t ⟨0,fun j => by rw [he]; rfl⟩ hb v hv)
      (ih y hy ha' h' _ ?_)
    intro x
    exact (input_eq e P _ (v x) (fun _ => F.norm i _ _)).trans_le (hv x)

end FourierSchur.QuerySegmentsBank

end
end

-- Schur Direct
section

/-! # Lemma 3.1, fixed-length circuit and its adjoint, in the encoding of 1.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurDirect
open Model GateBounds SchurReduction

theorem fixed_length :
    ∃ c : ℕ, ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d → 0 < ε → ε ≤ 1/10 →
      ∀ g : ℝ, (short Main.data n d).has g (ε/3) →
      (schur Main.data n d).both
        (g+n*(bits d:ℝ)*Real.log (2*n/ε)^c) ε := by
  obtain ⟨c,hc⟩ := SchurBudget.full Refine.tariff
  refine ⟨c,fun n d ε hn hd he he' => ?_⟩
  obtain ⟨L,hN,hδ,hb⟩ := hc n d ε hn hd he he'
  exact fun _ hf => cost hn hd he he' (precision (Refine.prepare hn hd hN) hδ) hf hb

end FourierSchur.SchurDirect

end
end

-- Small Layer Tests
section

/-! A.7. Use the two physical predicates in the reflections at any common
width, so that the workspace of the induction circuit is checked as well. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallLayer
open BitCircuit Model NandCompiler SmallReflection SmallBatch Control
open SmallCycleControl (Digit bits registers off wires)
open SmallValid (label Label)
open GridFlagAux
open scoped Classical
variable {k n : ℕ}

def pathRoom (k : ℕ) := 4000000000 * (k + SmallValid.blocks k)
def pathCost (k : ℕ) := 2000000000000 * SmallValid.blocks k ^ 2 * (k + SmallValid.blocks k)

theorem label_circuit (hk : 0 < k) :
    Realizes (isWord (code ∘ (label (k:=k)))) (pathRoom k) (pathCost k) := by
  obtain ⟨t,G,ht,hg,h⟩ := label_test hk
  exact h.weaken ht hg

def firstRoom (k n : ℕ) := room (room (digitRoom k) (pathRoom k)) (16*(2*n+2))
def firstCost (k n : ℕ) := price (price (digitPrice k) (pathCost k)) (192*(2*n+2)+1)
def goalRoom (k n : ℕ) :=
  room (room (16*(2*registers k+2)) (pathRoom (k+1))) (16*(2*n+2))
def goalCost (k n : ℕ) :=
  price (price (192*(2*registers k+2)+1) (pathCost (k+1))) (192*(2*n+2)+1)

theorem first_test (hk : 0 < k) (h : before k ≤ n) :
    Realizes (isWord (extend h ∘ pair)) (firstRoom k n) (firstCost k n) := by
  have hp : pair (k:=k) = fun z : Digit k × Tableaux.FourierLabel k =>
      join (off z.1) (code (label z.2)) := by
    funext z
    rw [pair,pack_turn]
    rfl
  rw [hp]
  have u := pair_test (off_test k) (label_circuit hk)
  simp only [Function.comp_apply] at u
  have w := extend_test h u
  unfold firstRoom firstCost
  exact w

theorem goal_test (h : wires k ≤ n) :
    Realizes (isWord (extend h ∘ destination)) (goalRoom k n) (goalCost k n) := by
  have u := pair_test (blank_test k) (label_circuit (Nat.succ_pos k))
  have h₀ : Realizes (isWord (destination (k:=k)))
      (room (16*(2*registers k+2)) (pathRoom (k+1)))
      (price (192*(2*registers k+2)+1) (pathCost (k+1))) := by
    convert u using 1
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [word_iff,word_iff]
    simp only [destination,pack_turn,Prod.exists,Function.comp_apply,exists_const]
    rfl
  exact extend_test h h₀

end FourierSchur.SmallLayer

end
end

-- Small Rows Circuit
section

/-! A.7. Realize the mathematical book directly from the wires carrying
the path. Each intermediate array is returned to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallRows
open SmallCornersBits BitCircuit RoutingCircuit RoutingRecord SparseLookup
open LabelConversion (digits Index)
open SmallBatch (Realizes of_cost)
open scoped Classical
variable {k : ℕ}

def clipPrice (k : ℕ) := digits k * (4*digits k+8)
def unpackPrice (k : ℕ) := (2+(4*digits k+5)) + (clipPrice k+clipPrice k)
def renderPrice (k : ℕ) := cap k * unpackPrice k + cap k * unpackPrice k

theorem get_word (k : ℕ) (a : Fin 4) (j : Fin (cap k)) :
    HasCost (fun v : Bundle k => v a j) 0 :=
  ((HasCost.id _).get a).get j

theorem unpack_cost (b : Bool) (i : Fin (cap k)) :
    HasCost (fun v : Bundle k => unpack v b i) (unpackPrice k) := by
  have cmp := Fisher.word_lt (digits k)
  unfold Compare at cmp
  have h := cmp.comp ((get_word k 0 i).pair (HasCost.const _ (0 : Index k)))
  have u := (narrow_cost k).comp (get_word k (if b then 2 else 1) i)
  have v := (narrow_cost k).comp (get_word k 0 i)
  have w := h.pair (u.pair v)
  simp only [Nat.zero_add] at w
  exact w

theorem render_cost (k : ℕ) : HasCost (@render k) (renderPrice k) := by
  have ha (i : Fin (cap k)) : HasCost (fun v : Bundle k => (render v).1 i) (unpackPrice k) := by
    by_cases hi : i.val = 0
    · simp only [render,if_pos hi]
      have h := (narrow_cost k).comp (get_word k 3 i)
      exact ((HasCost.const _ true).pair (h.pair (HasCost.const _ (0 : Fin (k+1))))).mono
        (by unfold unpackPrice clipPrice;omega)
    · simp only [render,if_neg hi]
      exact unpack_cost true _
  have u := (HasCost.tabulate ha).pair (HasCost.tabulate (unpack_cost (k:=k) false))
  simp only [Fintype.card_fin] at u
  exact u

def diagramRoom (k : ℕ) := width (Profile k) +
  (rowRoom k + (width (Bundle k) + (fieldRoom k + 16*renderPrice k)))

def diagramPrice (k : ℕ) := 2*rowPrice k +
  (2*(4*(fieldPrice k + width (Arr (digits k) (cap k)))) +
    (192*renderPrice k + width (SmallCornersBits.Data k)))

theorem diagram_circuit (hk : 0 < k) :
    Realizes (diagram hk) (diagramRoom k) (diagramPrice k) := by
  have h := (rows_circuit hk).comp ((packet_cost hk).comp (of_cost (render_cost k)))
  unfold diagramRoom diagramPrice diagram
  exact h

end FourierSchur.SmallRows

end
end

-- TM Real
section

/-! # Passing from the single generator to every real tolerance in Lemma A.6 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMReal
open Model Generation Library EffectiveLibrary Computability

theorem uniform_synthesis {G : Alphabet} (hG : Good G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ι : Type) (params : Encoding ι Bool) (width : ι → ℕ)
      (C : ∀ i, Circuit (width i)), Generation.Uniform params width C →
    ∃ D : ∀ t : ι × ℕ, Circuit (width t.1+1),
      Generation.Uniform (requests params) (fun t => width t.1+1) D ∧
      ∀ i (ε : ℝ), 0 < ε → ε < 1/2 →
      ∃ r : ℕ, Allowed G (D (i,r)) ∧ (C i).length ≤ (D (i,r)).length ∧
        ((D (i,r)).length:ℝ) ≤ K * (C i).length * Real.log (((C i).length:ℝ) / ε)^26 ∧
        Implements (D (i,r)) (clean _ 1) ((clean _ 1).comp (run (C i)).toLinearIsometry) ε := by
  obtain ⟨c,hc⟩ := TMUniform.uniform hG
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((c:ℝ)+1) * (4 / Real.log 2)^26,by positivity,?_⟩
  intro ι params width C hu
  obtain ⟨D,hD,h⟩ := hc ι params width C hu
  refine ⟨D,hD,fun i ε he hf => ?_⟩
  by_cases ht : (C i).length = 0
  · obtain ⟨ha,hb,hd,he'⟩ := h (i,0)
    have hz : (D (i,0)).length = 0 := Nat.eq_zero_of_le_zero (by simpa [ht] using hd)
    refine ⟨0,ha,hb,?_,?_⟩
    · simp [ht,hz]
    · rw [List.length_eq_zero_iff.mp ht,List.length_eq_zero_iff.mp hz]
      intro x _
      change ‖clean _ 1 x - clean _ 1 x‖ ≤ ε
      simpa using he.le
  obtain ⟨r,hr,hl⟩ := SynthesisCost.precision (Nat.pos_of_ne_zero ht) he hf
  obtain ⟨ha,hb,hd,he'⟩ := h (i,r)
  refine ⟨r,ha,hb,?_,fun x hx => (he' x hx).trans hr⟩
  have hlen := Nat.cast_le (α := ℝ) |>.mpr hd
  push_cast at hlen
  refine hlen.trans ?_
  rw [show ((c:ℝ)+1) * (4 / Real.log 2)^26 * (C i).length *
    Real.log (((C i).length:ℝ) / ε)^26 =
    (C i).length * (((c:ℝ)+1) * ((4 / Real.log 2) * Real.log (((C i).length:ℝ) / ε))^26)
      by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hl 26)
      (by positivity) (by positivity)) (by positivity)

end FourierSchur.TMReal

end
end

-- Small Erase TM Real
section

/-! # A.7. Numerical subroutines for the erasure gate printer

The precision is a unary counter built on the same finite-alphabet TM2
input as the gate parameters. Intermediate rational approximants are
printed as signed integer pairs. Only the final rounding fixes the
denominator at the one required by Definition 2.1.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallEraseTM
open EffectiveLibraryBits A2TM
variable {α : Type} [Data α] {f g : α → ℝ} {p m d : α → ℕ}

def err (p : ℕ) : ℝ := ((2:ℝ)^p)⁻¹

theorem err_one (p : ℕ) : err p ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

theorem err_add (p : ℕ) : err (p+1) + err (p+1) = err p := by
  rw [err,err,pow_succ]
  field_simp
  ring

theorem err_double (p : ℕ) : err (p*2) = err p ^ 2 := by
  rw [err,err,pow_mul,inv_pow]

/-- The exact rational returned for a given counter is allowed to depend
on that counter. The underlying real function is fixed. -/
def Printable (f : α → ℝ) : Prop :=
  ∀ {p : α → ℕ}, Small p → ∃ y : α → ℝ, Exact y ∧ ∀ i, |y i - f i| ≤ err (p i)

theorem printable_exact (h : Exact f) : Printable f := by
  intro p _
  refine ⟨f,h,fun i => ?_⟩
  rw [sub_self,abs_zero,err]
  positivity

theorem Printable.dyadic (hf : Printable f) (hp : Small p) :
    ∃ z : α → ℤ, Fast z ∧ ∀ i, |dyad (p i+1) (z i) - f i| ≤ err (p i) := by
  obtain ⟨x,hx,he⟩ := hf (hp.add (Small.const 1))
  exact ⟨_,hx.quantize hp,fun i => quantize_error (p i) (he i)⟩

theorem Printable.sub (hf : Printable f) (hg : Printable g) :
    Printable (fun i => f i - g i) := by
  intro p hp
  obtain ⟨x,hx,ex⟩ := hf (hp.add (Small.const 1))
  obtain ⟨y,hy,ey⟩ := hg (hp.add (Small.const 1))
  refine ⟨_,hx.sub hy,fun i => ?_⟩
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (ex i) (ey i)).trans_eq (err_add _))

theorem Printable.divide (hf : Printable f) (hg : Exact g) (h : ∀ i, 1 ≤ g i) :
    Printable (fun i => f i / g i) := by
  intro p hp
  obtain ⟨x,hx,ex⟩ := hf hp
  refine ⟨_,hx.div hg,fun i => ?_⟩
  rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le (h i))]
  exact (div_le_self (abs_nonneg _) (h i)).trans (ex i)

theorem product_error {x y u v B e : ℝ} (hb : 1 ≤ B) (he : e ≤ 1)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hu : |u-x| ≤ e) (hv : |v-y| ≤ e) :
    |u*v-x*y| ≤ 4*B*e := by
  have hve : |v| ≤ 2*B := by
    have h := abs_add_le (v-y) y
    rw [sub_add_cancel] at h
    linarith
  have h₀ := (abs_nonneg _).trans hu
  have hb₀ := zero_le_one.trans hb
  calc
    _ = |(u-x)*v + x*(v-y)| := congrArg abs (by ring)
    _ ≤ |(u-x)*v| + |x*(v-y)| := abs_add_le _ _
    _ ≤ e*(2*B) + B*e := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hu hve (abs_nonneg _) h₀)
        (mul_le_mul hx hv (abs_nonneg _) hb₀)
    _ ≤ _ := by nlinarith [mul_nonneg hb₀ h₀]

theorem Printable.mul (hf : Printable f) (hg : Printable g) (hm : Small m)
    (h : ∀ i, |f i| ≤ 2^m i) (k : ∀ i, |g i| ≤ 2^m i) :
    Printable (fun i => f i * g i) := by
  intro p hp
  have hq := (hp.add hm).add (Small.const 2)
  obtain ⟨x,hx,ex⟩ := hf hq
  obtain ⟨y,hy,ey⟩ := hg hq
  refine ⟨_,hx.mul hy,fun i => ?_⟩
  refine (product_error (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (err_one _)
    (h i) (k i) (ex i) (ey i)).trans_eq ?_
  change 4*(2:ℝ)^m i * err (p i + m i + 2) = err (p i)
  rw [err,err,pow_add,pow_add]
  field_simp
  ring

theorem sqrt_difference {x y t : ℝ} (ht : 0 ≤ t) (hxy : x-y ≤ t^2) :
    Real.sqrt x - Real.sqrt y ≤ t := by
  have hy : y ≤ (Real.sqrt y)^2 := by
    rcases le_total y 0 with h | h
    · exact h.trans (sq_nonneg _)
    · exact (Real.sq_sqrt h).symm.le
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [mul_nonneg ht (Real.sqrt_nonneg y)]⟩

theorem Printable.sqrt (hf : Printable f) : Printable (fun i => Real.sqrt (f i)) := by
  intro p hp
  let q := fun i => p i + 1
  have hq : Small q := hp.add (Small.const 1)
  have hd := hq.mul (Small.const 2)
  obtain ⟨z,hz,he⟩ := hf.dyadic hd
  have ht := A2TMSqrt.fast (hd.add (Small.const 1)) hq hz
  refine ⟨_,exact_dyad (hq.add (Small.const 1)) ht,fun i => ?_⟩
  let y := dyad (q i*2+1) (z i)
  have herr : |y - f i| ≤ err (q i)^2 := (he i).trans_eq (err_double _)
  have h₀ : 0 ≤ err (q i) := by unfold err; positivity
  have hs : |Real.sqrt y - Real.sqrt (f i)| ≤ err (q i) := by
    rw [abs_le]
    have hm := sqrt_difference h₀ (le_trans (le_abs_self _) herr)
    have hn := sqrt_difference h₀ (le_trans (le_abs_self _)
      ((abs_sub_comm (f i) y).trans_le herr))
    constructor <;> linarith
  refine (abs_sub_le _ (Real.sqrt y) _).trans ?_
  exact (add_le_add (A2TMSqrt.accuracy (q i*2+1) (q i) (z i)) hs).trans_eq (err_add _)

theorem fast_call {F : Request → ℤ} (hF : Fast F) (hd : Small d) (hp : Small p)
    (R : ℕ) {z : α → ℤ} (hz : Fast z) :
    Fast (fun i => F (request (d i) (p i) R (z i))) := by
  unfold A2TM.Small at hd hp
  exact hF.comp ((hd.pair (hp.pair (fast_const (Ix.mk R)))).pair hz)

theorem printable_pi : Printable (fun _ : α => Real.pi) := by
  intro p hp
  obtain ⟨F,hF,h⟩ := arctangent_machine
  have hq := hp.add (Small.const 2)
  have hz := fast_call hF (Small.const 0) hq 1 (fast_const (1:ℤ))
  have h₄ : Exact (fun _ : α => (4:ℝ)) := by
    simpa using (Small.const (α:=α) 4).exact
  refine ⟨_,h₄.mul (exact_dyad (hq.add (Small.const 1)) hz),fun i => ?_⟩
  have he := (h 0 (p i+2) 1 1).1 (by norm_num [radius,dyad])
  rw [show dyad 0 1 = 1 by norm_num [dyad],Real.arctan_one] at he
  let x := dyad (p i+2+1) (F (request 0 (p i+2) 1 1))
  change |4*x - Real.pi| ≤ err (p i)
  rw [show 4*x - Real.pi = 4*(x-Real.pi/4) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  rw [err,pow_add]
  field_simp
  ring

theorem Printable.sine (hf : Printable f) (hb : ∀ i, |f i| ≤ 4) :
    Printable (fun i => Real.sin (f i)) := by
  intro p hp
  obtain ⟨F,hF,h⟩ := sine_machine
  have hq := hp.add (Small.const 1)
  have hd := hq.add (Small.const 1)
  obtain ⟨z,hz,he⟩ := hf.dyadic hq
  have ht := fast_call hF hd hq 5 hz
  refine ⟨_,exact_dyad hd ht,fun i => ?_⟩
  let x := dyad (p i+1+1) (z i)
  have hx : |x - f i| ≤ err (p i+1) := he i
  have hr : radius 5 x := by
    have hv := abs_add_le (x - f i) (f i)
    rw [sub_add_cancel] at hv
    unfold radius
    norm_num
    linarith [hb i,err_one (p i+1)]
  refine (abs_sub_le _ (Real.sin x) _).trans ?_
  exact (add_le_add ((h (p i+1+1) (p i+1) 5 (z i)).1 hr)
    ((Real.abs_sin_sub_sin_le _ _).trans hx)).trans_eq (err_add _)

theorem Printable.numerators (hf : Printable f) (hp : Small p) :
    ∃ z : α → ℤ, Fast z ∧ ∀ i, Model.Generation.AccurateReal (f i) (z i) (p i) := by
  obtain ⟨x,hx,he⟩ := hf (hp.add (Small.const 1))
  have hz : Fast (fun i => round (x i * 2^p i)) := by
    simp only [round_eq]
    exact ((hx.mul (Exact.two.pow hp)).add (Exact.one.div Exact.two)).floor
  refine ⟨_,hz,fun i => ?_⟩
  unfold Model.Generation.AccurateReal
  refine (abs_sub_le _ (x i * 2^p i) _).trans ?_
  have ha : |f i*2^p i - x i*2^p i| ≤ 1/2 := by
    rw [← sub_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^p i),abs_sub_comm]
    refine (mul_le_mul_of_nonneg_right (he i) (by positivity : (0:ℝ) ≤ 2^p i)).trans_eq ?_
    rw [err,pow_succ]
    field_simp
  exact (add_le_add ha (abs_sub_round _)).trans (by norm_num)

end FourierSchur.SmallEraseTM

end
end

-- Query Segments Ancestry
section

/-! # Ancestry of the occupied site blocks in the alphabet schedule -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsAncestry
open Finset TwistTree QueryCutLevel
open QueryCutTemplate (Matches)
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
open HilbertConnection MixedConnection
variable {S : Type} [DecidableEq S] {k d n m : ℕ}
  {s : Site S} {A B C D : Finset S}

/-- A child block at a prescribed depth of the site tree. -/
def At : Site S → ℕ → Finset S → Prop
  | .empty, _, _ | .leaf _, _, _ => False
  | .node l r, 0, x => x = l.support ∨ x = r.support
  | .node l r, n+1, x => At l n x ∨ At r n x

theorem support (ha : At s n A) : A ⊆ s.support := by
  induction s generalizing n with
  | empty | leaf => simp [At] at ha
  | node l r il ir =>
    rw [Site.support_node]
    cases n with
    | zero =>
      rcases ha with rfl|rfl
      · exact subset_union_left
      · exact subset_union_right
    | succ n =>
      exact ha.elim (fun h => (il h).trans subset_union_left) (fun h => (ir h).trans subset_union_right)

def Refines (A B : Finset S) := Disjoint A B ∨ B ⊆ A

theorem nesting (hs : s.Valid) (ha : At s n A) (hb : At s m B) (hn : n ≤ m) :
    Refines A B := by
  induction s generalizing n m with
  | empty | leaf => simp [At] at ha
  | node l r il ir =>
    obtain ⟨hl,hr,hd⟩ := Site.valid_node.mp hs
    cases n with
    | zero =>
      have he : B ⊆ l.support ∨ B ⊆ r.support := by
        cases m with
        | zero =>
          rcases hb with rfl|rfl
          · exact .inl (Subset.refl _)
          · exact .inr (Subset.refl _)
        | succ m => exact hb.imp support support
      rcases ha with rfl|rfl
      · exact he.elim Or.inr (fun h => .inl (hd.mono_right h))
      · exact he.elim (fun h => .inl (hd.symm.mono_right h)) Or.inr
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rcases ha with ha|ha <;> rcases hb with hb|hb
        · exact il hl ha hb (by omega)
        · exact .inl (hd.mono (support ha) (support hb))
        · exact .inl (hd.symm.mono (support ha) (support hb))
        · exact ir hr ha hb (by omega)

def Covers (g z : Entry S d) :=
  ∀ A, (A = g.1.A ∨ A = g.1.B) → ∀ B, (B = z.1.A ∨ B = z.1.B) → Refines A B

def Later (rows : List (Row S d)) :=
  rows.Pairwise (fun xs ys => ∀ g ∈ xs, ∀ z ∈ ys, Covers g z)

def Path (s : Site S) (n : ℕ) (g : Entry S d) :=
  At s n g.1.A ∧ At s n g.1.B

theorem chronological {rows : List (Row S d)} (hs : s.Valid)
    (hpath : ∀ i (hi : i < rows.length), ∀ g ∈ rows[i], Path s (i / k) g) : Later rows := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij g hg z hz A ha B hb
  have hg' := hpath i hi g hg
  have hz' := hpath j hj z hz
  apply nesting hs (n := i/k) (m := j/k) _ _ (Nat.div_le_div_right hij.le)
  · rcases ha with rfl|rfl
    · exact hg'.1
    · exact hg'.2
  · rcases hb with rfl|rfl
    · exact hz'.1
    · exact hz'.2

variable [Fintype S] {o : S → Bool} {I : Finset (Fin d)}
  {Q : Rule S (Fin d)} {P : Rect S (Fin d) → Prop}
  {bs : List (Finset ℕ)} {X : ℝ → Op (Space S (Fin d))}

theorem attach (hx : Track Q P o A I n bs X) :
    Track (fun i xs => Q i xs ∧ ∀ g ∈ xs, P g.1) (fun _ => True) o A I n bs X := by
  induction bs generalizing n X with
  | nil => exact hx
  | cons b bs ih =>
    rw [Track] at hx ⊢
    obtain ⟨rs,zs,Y,hz,hq,hy,he⟩ := hx
    refine ⟨rs,zs,Y,fun h => ⟨(hz h).1,(hz h).2.1,fun _ _ => trivial⟩,⟨hq,?_⟩,ih hy,he⟩
    intro g hg
    have hm : g.1 ∈ (zs 0).map Prod.fst := by
      rw [← QueryCutLevel.matches_fst (hz 0).1]
      exact List.mem_map_of_mem hg
    obtain ⟨z,hz',he⟩ := List.mem_map.mp hm
    rw [← he]
    exact (hz 0).2.2 z hz'

end FourierSchur.QuerySegmentsAncestry

end
end

-- Query Capacity Pack Level
section

/-! # Lemma 6.1. Actual alphabet layers and the packed pulse interface -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingCircuit Model NandCompiler QueryPhysical
variable {n d k t M : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {X I : Type} [Fintype I]

def layerFee (n d : ℕ) := n * (300000000000000*(QueryKey.size n d)^3)

theorem layer_bound (hn : 0 < n) (d : ℕ) :
    fee n d (QueryKey.keyBits n d) (n * (100*(QueryKey.size n d)^3)) ≤ layerFee n d := by
  let L := QueryKey.size n d
  have hs : size n d (QueryKey.keyBits n d) ≤ 5*L := by
    have h : Nat.clog 2 (2*n+1) ≤ Nat.clog 2 (n+1) + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      have := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
      omega
    have he := QueryKey.keyBits_le n d
    unfold size L QueryKey.size
    unfold QueryKey.size at he
    omega
  refine (fee_bound hn _ _ _).trans ?_
  apply le_trans (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left n
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 3))))
  unfold layerFee L
  ring_nf
  gcongr
  norm_num

def state (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) (x : X) :=
  ∑ i, β x i • ket (join (time x i) (code (u x i)))

def layer (e : Fin n ≃ S) (r : QueryKey.Layer S d) (k : ℕ)
    (time : X → I → Bits t) (u : X → I → Seq n d) (x : X) (i : I) :=
  records (QueryKey.encode e r k) (time x i) (u x i)

section
open QueryKey QueryCutLevel PrefixCoordinates
variable {rs : Layer (Sites M) d} (p : Fin (2*M) ≃ Sites M) (u : Sites M → Fin d)

theorem occupied_bound (hl : Level k rs) (hs : Static rs)
    (h : ∀ z ∈ rs, ∃ a b : Bool, (∀ s ∈ z.1.A, s.1 = a) ∧ (∀ s ∈ z.1.B, s.1 = b))
    (i : Fin (2*M)) : QueryScan.len (encode p rs k (u ∘ p)) i ≤ M := by
  by_cases hh : ∃ z ∈ rs, Hit p (u ∘ p) i z
  · obtain ⟨z,hz,hi⟩ := hh
    obtain ⟨a,b,ha,hb⟩ := h z hz
    rw [length_eq i p u hl hs hz hi ha hb]
    exact QueryCapacity.occupied_le _ _ _ _
  · rw [QueryKey.singleton p _ i hl hs hh]
    have hi := i.isLt
    omega

theorem live_bucket (hl : Level k rs) (hs : Static rs) (τ : Bits t) (i : Fin (2*M))
    {z : Item (Sites M) d} (hz : z ∈ rs) (hi : Hit p (u ∘ p) i z)
    {a b : Bool} (ha : ∀ s ∈ z.1.A, s.1 = a) (hb : ∀ s ∈ z.1.B, s.1 = b) :
    let K := QueryCapacity.cap M (QueryCapacity.occupied u a b z.1)
    K ∈ QueryCapacity.buckets M ∧ QueryScan.pair (encode p rs k (u ∘ p)) i ∈
      QueryCapacity.bucket M (records (encode p rs k) τ (u ∘ p)).2.1.len K := by
  refine ⟨QueryCapacity.cap_mem (QueryCapacity.occupied_le _ _ _ _),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [recorded_length]
  exact ⟨Nat.zero_lt_of_lt (pos_lt _ _),congrArg (QueryCapacity.cap M)
    (length_eq i p u hl hs hz hi ha hb)⟩

end

theorem layer_reach (e : Fin n ≃ S) (r : QueryKey.Layer S d) (hn : 0 < n) (hd : 0 < d)
    (hk : k ≤ Nat.clog 2 d) (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (state time u β) (packedState (layer e r k time u) β) (layerFee n d) :=
  (coherent hd (QueryKey.encode_near_linear e r hk) time u β).mono (layer_bound hn d)

theorem sorted_reach (e : Fin n ≃ S) (r : QueryKey.Layer S d) (hn : 0 < n) (hd : 0 < d)
    (hk : k ≤ Nat.clog 2 d) (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (state time u β) (sortedState (layer e r k time u) β)
      (layerFee n d + routeFee n (bits (Nat.clog 2 d))) :=
  (layer_reach e r hn hd hk time u β).trans
    (QueryPhysical.coherent hn (layer e r k time u) β)

theorem pulse_layout {p a D : ℕ} (e : Fin (2*M) ≃ S) (r : QueryKey.Layer S d)
    (hM : 0 < M) (hd : 0 < d) (hk : k ≤ Nat.clog 2 d)
    (time : X → I → Bits t) (u v : X → I → Seq (2*M) d) (β γ : X → I → ℂ)
    {sizes : Finset ℕ} (hs : sizes.card ≤ 2) (ha : ∀ j ∈ sizes, 0 < j ∧ j ≤ a)
    (h : Schedule p D (QueryCapacity.requests M sizes)
      (sortedState (layer e r k time u) β) (sortedState (layer e r k time v) γ)) :
    QuerySegmentsBank.Layout p M a D (bits (Nat.clog 2 d)) (layerFee (2*M) d)
      (state time u β) (state time v γ) :=
  ⟨I,inferInstance,t+width (Meta (2*M) (QueryKey.keyBits (2*M) d)),sizes,
    layer e r k time u,layer e r k time v,β,γ,hs,ha,layer_reach e r (by omega) hd hk time u β,
    layer_reach e r (by omega) hd hk time v γ,h⟩

end FourierSchur.QueryCapacityPack

end
end

-- Exterior Power Moment High
section

/-! Vacuum boundary conditions for the actual array of normalized physical
alternating tensors, before any occupation-basis identification. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Tableaux RectSpec ExteriorPowerWire Finset
open scoped Classical
variable {r : ℕ}

def filled (r : ℕ) : Finset (Fin (r+r)) := univ.image (Fin.natAdd r)

theorem high_live {x : Word (r*r) (r+r)} (h : amp r x ≠ 0) (p : Fin (r*r)) :
    x p ∈ filled r := by
  obtain ⟨g,rfl⟩ := amp_live h
  exact mem_image.mpr ⟨index r (g.val p),mem_univ _,rfl⟩

theorem high_range {x : Word (r*r) (r+r)} (h : ∀ p, x p ∈ filled r) :
    ∃ y : Word (r*r) r, x = Fin.natAdd r ∘ y := by
  have hh (p) : ∃ j : Fin r, Fin.natAdd r j = x p := by
    obtain ⟨j,_,e⟩ := mem_image.mp (h p)
    exact ⟨j,e⟩
  choose y hy using hh
  exact ⟨y,funext fun p => (hy p).symm⟩

theorem block_empty {j : Fin (r+r)} (h : j ∉ filled r) (i : Fin (r+r))
    (x : Word (r*r) (r+r)) : ExteriorPowerWire.total i j (amp r) x = 0 := by
  apply sum_eq_zero
  intro p _
  split
  · by_contra hn
    exact h (by simpa only [Function.update_self] using high_live hn p)
  · rfl

theorem block_filled {i : Fin (r+r)} (hi : i ∈ filled r) (j : Fin (r+r))
    (x : Word (r*r) (r+r)) :
    ExteriorPowerWire.total i j (amp r) x = if i = j then (r : ℂ) * amp r x else 0 := by
  by_cases hj : j ∈ filled r
  case neg => rw [block_empty hj,if_neg (fun e : i = j => hj (e ▸ hi))]
  by_cases hx : ∀ p, x p ∈ filled r
  case neg =>
    have ha : amp r x = 0 := by_contra fun hn => hx (high_live hn)
    rw [ha,mul_zero,ite_self]
    apply sum_eq_zero
    intro p _
    split
    · rename_i he
      by_contra hn
      apply hx
      intro q
      by_cases h : q = p
      · rw [h,he]; exact hi
      · simpa only [Function.update_of_ne h] using high_live hn q
    · rfl
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  obtain ⟨y,rfl⟩ := high_range hx
  let f : Word (r*r) r → ℂ := fun z => amp r (Fin.natAdd r ∘ z)
  have hf : alt (copies r) f := fun g hg z => amp_alt r g hg (Fin.natAdd r ∘ z)
  have he : full (copies r) (index r) := finProdFinEquiv.symm.bijective
  have hu (p : Fin (r*r)) :
      Function.update (Fin.natAdd r ∘ y) p (Fin.natAdd r j) =
        Fin.natAdd r ∘ Function.update y p j := by
    funext q
    by_cases h : q = p <;> simp [h]
  have hinj : Function.Injective (Fin.natAdd r : Fin r → Fin (r+r)) := by
    intro a b h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  simpa only [ExteriorPowerWire.total,f,Function.comp_apply,hinj.eq_iff,hu] using ExteriorPowerWire.top _ he hf i j y

end FourierSchur.ExteriorPowerMoment.Physical

end

/-! Physical auxiliary arrays and the normalized sum of their transposed
matrix units. The mode g packages both the array label and group index. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Tableaux ExteriorPowerWire Finset HilbertConnection
open scoped Classical
abbrev Sites (G : Type) (r : ℕ) := G × Fin (r*r)
abbrev Basis (G : Type) (r : ℕ) := Sites G r → Fin (r+r)
abbrev H (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) :=
  MixedConnection.Space (Sites G r) (Fin (r+r))

variable {G : Type} [Fintype G] [DecidableEq G] {r : ℕ}

def ψ (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) : H G r :=
  WithLp.toLp 2 fun x => ∏ g, amp r (fun p => x (g,p))

theorem ψ_apply (x : Basis G r) :
    ψ G r x = ∏ g, amp r (fun p => x (g,p)) := rfl

theorem ψ_norm (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) : ‖ψ G r‖ ^ 2 = 1 := by
  let e : Basis G r ≃ (G → Word (r*r) (r+r)) :=
    ⟨fun x g p => x (g,p),fun x a => x a.1 a.2,fun _ => rfl,fun _ => rfl⟩
  rw [PiLp.norm_sq_eq_of_L2]
  have h : (∏ _ : G, ∑ z, ‖amp r z‖ ^ 2) = 1 := by simp [amp_one]
  rw [Fintype.prod_sum] at h
  apply Eq.trans _ h
  apply Fintype.sum_equiv e
  intro x
  rw [ψ_apply,norm_prod,← prod_pow]
  rfl

def rest (x : Basis G r) (g : G) : ℂ :=
  ∏ h ∈ univ.erase g, amp r (fun p => x (h,p))

theorem ψ_split (x : Basis G r) (g : G) :
    ψ G r x = amp r (fun p => x (g,p)) * rest x g :=
  (mul_prod_erase univ (fun h => amp r (fun p => x (h,p))) (mem_univ g)).symm

theorem ψ_update (x : Basis G r) (g : G) (p : Fin (r*r)) (j : Fin (r+r)) :
    ψ G r (Function.update x (g,p) j) =
      amp r (Function.update (fun q => x (g,q)) p j) * rest x g := by
  rw [ψ_split _ g]
  congr 1
  · apply congrArg (amp r)
    funext q
    by_cases h : q = p <;> simp [h]
  · apply prod_congr rfl
    intro h hh
    have hn := (mem_erase.mp hh).1
    apply congrArg (amp r)
    funext q
    exact Function.update_of_ne (show (h,q) ≠ (g,p) from fun e => hn (congrArg Prod.fst e)) _ _

def row (r : ℕ) (g : G) : Finset (Sites G r) := univ.image fun p => (g,p)

def B (r : ℕ) (g : G) (i j : Fin (r+r)) : Op (H G r) :=
  MixedConnection.block (fun _ => false) (row r g) i j

theorem B_apply (g : G) (i j : Fin (r+r)) (x : Basis G r) :
    B r g i j (ψ G r) x = ExteriorPowerWire.total i j (amp r) (fun p => x (g,p)) * rest x g := by
  unfold B MixedConnection.block row
  rw [sum_image (fun p _ q _ h => congrArg Prod.snd h)]
  simp only [MixedConnection.oriented, Bool.false_eq_true, if_false,
    _root_.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,MixedConnection.letter_apply,ψ_update,
    ExteriorPowerWire.total,sum_mul,ite_mul,zero_mul]

theorem B_star (g : G) (i j : Fin (r+r)) :
    star (B r g i j) = B r g j i := MixedConnection.block_star _ _ _ _

theorem B_empty (g : G) (i : Fin (r+r)) {j : Fin (r+r)} (hj : j ∉ filled r) :
    B r g i j (ψ G r) = 0 := by
  apply PiLp.ext
  intro x
  rw [B_apply,block_empty hj,zero_mul]
  rfl

theorem B_filled (g : G) {i : Fin (r+r)} (hi : i ∈ filled r) (j : Fin (r+r)) :
    B r g i j (ψ G r) = if i = j then (r : ℂ) • ψ G r else 0 := by
  apply PiLp.ext
  intro x
  rw [B_apply,block_filled hi]
  split
  · rw [PiLp.smul_apply,smul_eq_mul,ψ_split _ g,mul_assoc]
  · rw [zero_mul]; rfl

def C (r : ℕ) (g : G) (i j : Fin (r+r)) : Op (H G r) := (r : ℂ)⁻¹ • B r g j i

theorem C_star (g : G) (i j : Fin (r+r)) :
    star (C r g i j) = C r g j i := by simp [C,B_star]

theorem C_empty (g : G) {i : Fin (r+r)} (hi : i ∉ filled r) (j : Fin (r+r)) :
    C r g i j (ψ G r) = 0 := by
  rw [C,_root_.smul_apply,B_empty g _ hi,smul_zero]

theorem C_filled (hr : 0 < r) (g : G) {i : Fin (r+r)} (hi : i ∈ filled r) (j : Fin (r+r)) :
    C r g j i (ψ G r) = if i = j then ψ G r else 0 := by
  rw [C,_root_.smul_apply,B_filled g hi]
  split
  · rw [smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'),one_smul]
  · rw [smul_zero]

theorem B_lie (g h : G) (u v a b : Fin (r+r)) :
    B r g v u * B r h b a - B r h b a * B r g v u =
      (if g = h ∧ u = b then B r h v a else 0) -
        (if g = h ∧ a = v then B r h b u else 0) := by
  by_cases e : g = h
  · subst h
    simp only [true_and]
    exact MixedConnection.block_law _ _ _ _ _ _
  · have hd : Disjoint (row r g) (row r h) := by
      apply disjoint_left.mpr
      intro s hs ht
      obtain ⟨p,_,rfl⟩ := mem_image.mp hs
      obtain ⟨q,_,hh⟩ := mem_image.mp ht
      exact e (congrArg Prod.fst hh.symm)
    have hc : Commute (B r g v u) (B r h b a) :=
      MixedConnection.block_commute _ hd v u b a
    simp only [hc.eq,sub_self,e,false_and,if_false]

theorem C_lie (g h : G) (u v a b : Fin (r+r)) :
    C r g u v * C r h a b - C r h a b * C r g u v =
      (r : ℂ)⁻¹ • ((if g = h ∧ u = b then C r h a v else 0) -
        (if g = h ∧ a = v then C r h u b else 0)) := by
  unfold C
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm]
  have aux := congrArg (fun U : Op (H G r) => (r : ℂ)⁻¹ • (r : ℂ)⁻¹ • U) (B_lie g h u v a b)
  split_ifs at aux ⊢ <;> simpa only [smul_sub,smul_zero] using aux

end FourierSchur.ExteriorPowerMoment.Physical

end

/-! I.1, ordered moments of the actual alternating input on r² physical
sites per array and group. The indicator extracts the matching of both
set bits and positions and the equality of the array/group names. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Tableaux ExteriorPowerWire Finset HilbertConnection HaarOrder
open scoped Classical
variable {G : Type} [Fintype G] [DecidableEq G] {r : ℕ}

theorem C_left (hr : 0 < r) (g : G) (u v : Fin (r+r)) (h : v ∉ filled r ∨ u ∈ filled r)
    (z : H G r) : inner ℂ (ψ G r) (C r g u v z) =
      if u = v ∧ v ∈ filled r then inner ℂ (ψ G r) z else 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have he : ContinuousLinearMap.adjoint (C r g u v) = C r g v u := C_star _ _ _
  rw [he]
  rcases h with h|h
  · rw [C_empty g h,inner_zero_left,if_neg (fun a => h a.2)]
  · rw [C_filled hr g h]
    by_cases e : u = v
    · subst v; simp [h]
    · rw [if_neg e,inner_zero_left,if_neg (fun a => e a.1)]

def model (G : Type) [Fintype G] [DecidableEq G] (hr : 0 < r) :
    Model G (Op (H G r)) r (filled r) where
  op := C r
  ev := {
    toFun := fun A => inner ℂ (ψ G r) (A (ψ G r))
    map_add' := by intros; simp [inner_add_right]
    map_smul' := by intros; simp [inner_smul_right] }
  unit := by
    change inner ℂ (ψ G r) (ψ G r) = 1
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,ψ_norm,RCLike.ofReal_one]
  bracket := C_lie
  left := fun g u v h B => C_left hr g u v h (B (ψ G r))
  right := by
    intro g u v h B
    change inner ℂ (ψ G r) (B (C r g u v (ψ G r))) = 0
    rw [C_empty g h,map_zero,inner_zero_right]

def endpoint (b : Bool) (x : Fin r) : Fin (r+r) :=
  if b then Fin.natAdd r x else Fin.castAdd r x

theorem endpoint_eq (a b : Bool) (x y : Fin r) :
    endpoint a x = endpoint b y ↔ a = b ∧ x = y := by
  cases a <;> cases b <;> simp [endpoint,Fin.ext_iff] <;> omega

theorem endpoint_mem (a : Bool) (x : Fin r) :
    endpoint a x ∈ filled r ↔ a = true := by
  rw [filled,mem_image]
  constructor
  · rintro ⟨y,_,h⟩
    exact ((endpoint_eq true a y x).mp h).1.symm
  · rintro rfl; exact ⟨x,mem_univ _,rfl⟩

theorem occupancy {v : ℕ} (a : Fin v → Bool) (x : Fin v → Fin r) :
    occ (filled r) (fun i => endpoint (a i) (x i)) = a := by
  funext i
  simp [occ,endpoint_mem]

theorem physical_moment (G : Type) [Fintype G] [DecidableEq G] (hr : 0 < r)
    (v : ℕ) (a b : Fin v → Bool) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v), ∃ c : Fin n → ℂ,
      (∀ z, ‖c z‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
      ∀ (g : Fin v → G) (x y : Fin v → Fin r),
        inner ℂ (ψ G r) ((List.ofFn fun i => C r (g i) (endpoint (a i) (x i))
          (endpoint (b i) (y i))).prod (ψ G r)) =
          ∑ z, if ∀ i, g i = g (p z i) ∧ a i = b (p z i) ∧ x i = y (p z i)
            then c z else 0 := by
  obtain ⟨n,hn,p,c,hc,h⟩ := ordered_expansion (G:=G) (A:=Op (H G r)) (N:=r+r) hr v
  refine ⟨n,hn,p,fun z => c z a b,fun z => hc z a b,?_⟩
  intro g x y
  have he := h _ (model G hr) g (fun i => endpoint (a i) (x i)) (fun i => endpoint (b i) (y i))
  simp only [occupancy,endpoint_eq] at he
  exact he

end FourierSchur.ExteriorPowerMoment.Physical

end

/-! Agreement of the physical ordered products with the multivariate
squarefree coefficients of products of principal-block determinants. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Tableaux ExteriorPowerWire Finset HilbertConnection HaarOrder
open scoped Classical
variable {G : Type} [Fintype G] [DecidableEq G] {r : ℕ}

def scale (r : ℕ) := Coset.amp (RectSpec.Stab (copies r))

theorem prepared_vacuum (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) :
    Minor.prepared (scale r) (Minor.first r) (Fin.natAdd r ∘ Minor.second r)
      (1 : G → Minor.Mat (r+r)) = ψ G r := by
  apply PiLp.ext
  intro x
  rw [Minor.prepared_apply,ψ_apply]
  apply prod_congr rfl
  intro g _
  rw [Minor.piece,Pi.one_apply,Minor.minor_one]
  rfl

def generator (e : Minor.Label G (r+r)) : Op (H G r) := C r e.1 e.2.2 e.2.1

theorem entries (r : ℕ) :
    Minor.Entries (r : ℂ)⁻¹ (generator (G:=G) (r:=r)) := by
  intro g i j F x
  change ((r : ℂ)⁻¹ • B r g i j) F x = _
  rw [_root_.smul_apply,PiLp.smul_apply,smul_eq_mul]
  unfold B MixedConnection.block row
  rw [sum_image (fun p _ q _ h => congrArg Prod.snd h)]
  simp only [MixedConnection.oriented,Bool.false_eq_true,if_false,_root_.sum_apply,
    WithLp.ofLp_sum,Finset.sum_apply,MixedConnection.letter_apply]

theorem determinant (r : ℕ) (L : List (Minor.Label G (r+r))) :
    Minor.mixed (r : ℂ)⁻¹ L (Minor.character (Fin.natAdd r : Fin r → Fin (r+r))) 1 =
      inner ℂ (ψ G r) ((L.map (generator (r:=r))).prod (ψ G r)) := by
  have hinj : Function.Injective (Fin.natAdd r : Fin r → Fin (r+r)) := by
    intro a b h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have h := Minor.ordered_determinant (scale r) _ hinj (entries (G:=G) r) L
    (by rw [prepared_vacuum,ψ_norm])
  simpa only [prepared_vacuum] using h

end FourierSchur.ExteriorPowerMoment.Physical

end
end

-- Exterior Power Wire Circuit
section

/-! One common circuit prepares the r copies of the alternating set-1 word.
The complement acts on all unit alternating tensors in the same registers.
Both statements use padded physical kets and bound the clean, coherent error. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec HodgeData HodgeCircuit Model NandCompiler RoutingCircuit BitCircuit
open HodgeCode (reg)
open CosetPad (pad)
variable {N d r : ℕ} {δ : ℝ}

def singleValues (c : Config N d r) (f : Word c.n d → ℂ) (i : Config N d r) :
    Word i.n d → ℂ := if h : c = i then h ▸ f else 0

theorem single_self (c : Config N d r) (f : Word c.n d → ℂ) :
    singleValues c f c = f := by simp [singleValues]

theorem single_else (c : Config N d r) (f : Word c.n d → ℂ) {i : Config N d r} (h : i ≠ c) :
    singleValues c f i = 0 := dif_neg (Ne.symm h)

abbrev UnitAlt (c : Config N d r) := {f : Word c.n d → ℂ //
  alt c.u f ∧ ∑ z, ‖f z‖^2 = 1}

def singleInput (c : Config N d r) (f : UnitAlt c) : Input N d r :=
  ⟨singleValues c f.val, by
    constructor
    · intro i
      by_cases h : i = c
      · subst i; rw [single_self]; exact f.property.1
      · rw [single_else _ _ h]
        intro g _ y
        simp
    · rw [Finset.sum_eq_single c,single_self]
      · exact f.property.2
      · intro i _ hi; simp [single_else c _ hi]
      · simp⟩

theorem left_single (c : Config N d r) (f : UnitAlt c) :
    leftPacked (singleInput c f) =
      ∑ z, f.val z • ket (code (c.C,pad c.hn z)) := by
  unfold leftPacked singleInput
  dsimp only
  rw [Finset.sum_eq_single c,single_self]
  · rfl
  · intro i _ hi; simp [single_else c _ hi]
  · simp

theorem right_single (c : Config N d r) (f : UnitAlt c) :
    rightPacked (singleInput c f) =
      ∑ z, hodge c.m c.u c.a c.b f.val z • ket (code (c.C,pad c.hk z)) := by
  unfold rightPacked singleInput
  dsimp only
  rw [Finset.sum_eq_single c,single_self]
  · rfl
  · intro i _ hi; simp [single_else c _ hi,hodge]
  · simp

def basis (r : ℕ) (z : Word (r*r) (r+r)) :=
  ket (code ((frame r).C,pad (frame r).hn z))

def encode (r : ℕ) (f : Word (r*r) (r+r) → ℂ) := ∑ z, f z • basis r z

def complement (r : ℕ) := hodge (copies r) (copies r) (low r) (high r)

def input (r : ℕ) (_ : Unit) := basis r (high r)
def vacuum (r : ℕ) (_ : Unit) := wedge (copies r) (high r) (basis r)

theorem prepare (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (input r) (vacuum r) (spreadBill (capacity r) (r+r) r δ) δ := by
  let c := fun _ : Unit => (frame r).C
  let k := fun _ : Unit => r*r
  let hk := fun _ : Unit => (frame r).hn
  let m := fun _ : Unit => copies r
  let x := fun _ : Unit => high r
  have aux := HodgeSpread.coherent_spread (capacity_ge hr) c k hk m x
    (fun _ => sorted r) (fun _ => high_ordered r)
    (From.self c).snd.snd.fst (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ : Unit => (1:ℂ)) (by simp) δ hδ ht
  unfold HodgeLift.mix at aux
  simp only [Fintype.sum_unique,one_smul] at aux
  exact aux

theorem signed_complement (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (fun f : UnitAlt (frame r) => encode r f.val)
      (fun f => encode r (complement r f.val)) (cost (capacity r) (r+r) r δ) δ := by
  have ht' : δ/2 ≤ 1/10 := by linarith
  have h : 0 < δ/2 := by positivity
  have hd : 2 ≤ r+r := by omega
  have hN := capacity_ge hr
  have aux := (((expand_left hN h ht').symm.trans
    (central (capacity_eq r) hd hr).close).trans (expand_right hN h ht')).reindex
      (singleInput (frame r))
  simp only [left_single,right_single] at aux
  exact aux.mono (by
    have hx := overall_bound (capacity_eq r) hd hr δ
    omega) (by linarith)

theorem vacuum_complement (r : ℕ) :
    wedge (copies r) (high r)
      (HodgeBasis.column (copies r) (copies r) (low r) (high r) (basis r)) =
      wedge (copies r) (low r) (basis r) := by
  rw [HodgeBasis.D6 (fill r) (fill r),RectHodge.kernel_diagonal (fill r),one_smul]

theorem prepare_physical (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (input r) (fun _ : Unit => encode r (amp r)) (spreadBill (capacity r) (r+r) r δ) δ := by
  have he : encode r (amp r) = vacuum r () := synthesize (basis r)
  rw [he]
  exact prepare hr hδ ht

theorem vacuum_output (r : ℕ) :
    encode r (complement r (amp r)) = wedge (copies r) (low r) (basis r) := by
  unfold encode complement
  rw [← HodgeBasis.synthesize,synthesize,vacuum_complement]

theorem signed_vacuum (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (vacuum r) (fun _ : Unit => wedge (copies r) (low r) (basis r))
      (cost (capacity r) (r+r) r δ) δ := by
  have h := (signed_complement hr hδ ht).reindex
    (fun _ : Unit => ⟨amp r,amp_alt r,amp_one r⟩)
  have ha : encode r (amp r) = vacuum r () := synthesize (basis r)
  simp only [ha,vacuum_output] at h
  exact h

theorem square_cost (hr : 0 < r) (δ : ℝ) :
    cost (capacity r) (r+r) r δ ≤
      (capacity r+1)*(Nat.clog 2 (capacity r+1)+1)^3 *
      (100000000000000 + 2*CosetFirst.polynomial (SchurFront.prec (capacity r) (δ/2))) :=
  estimate (by rw [capacity_eq]; exact Nat.le_mul_of_pos_left _ (by omega)) _ _

end FourierSchur.ExteriorPowerWire
end

/-! The physical signed complement on arbitrary entangled input sectors.
There is no error factor from the number of spectator strings. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Model Control GridFlagAux ShuffleLift HodgeLift HodgeData
open Tableaux RectSpec
variable {r t B m n : ℕ} {δ : ℝ} {I X Y : Type} [Fintype I]

def joinState (e : I → Bits t) (v : I → Space n) :=
  ∑ i, slot (turn (flat t n)) (e i) (v i)

theorem slices {u : X → Space n} {v : X → Space m}
    (h : Close u v B δ) (hδ : 0 ≤ δ) (e : I → Bits t) (he : Function.Injective e)
    (a : Y → I → ℂ) (ha : ∀ y, ∑ i, ‖a y i‖^2 = 1) (f : Y → I → X) :
    Close (fun y => joinState e (fun i => a y i • u (f y i)))
      (fun y => joinState e (fun i => a y i • v (f y i))) B δ := by
  obtain ⟨W,hn,hm,h₁,h₂,c,hc,hc'⟩ := h
  refine ⟨t+W,Nat.add_le_add_left hn t,Nat.add_le_add_left hm t,by omega,by omega,
    place (turn (flat t W)) c,by rw [place_length]; exact hc,fun y => ?_⟩
  have hf := HodgeLift.error (turn (flat t W)) e he
    (fun i => run c (ReachPad hn (u (f y i))) - ReachPad hm (v (f y i)))
    (fun i => hc' (f y i)) hδ (a y) (ha y)
  simp only [map_sub,smul_sub,Finset.sum_sub_distrib] at hf
  have hl (i : I) := Reach.pad_front hn (e i) (u (f y i))
  have hj (i : I) := Reach.pad_front hm (e i) (v (f y i))
  simp only [joinState,map_sum,map_smul,hl,hj,slot_run]
  exact hf

theorem normalize (f : Word (r*r) (r+r) → ℂ) (hf : alt (copies r) f) :
    ∃ a : ℂ, ∃ g : UnitAlt (frame r), (∑ z, ‖f z‖^2) = ‖a‖^2 ∧
      ∀ z, f z = a * g.val z := by
  by_cases h : f = 0
  · refine ⟨0,⟨amp r,amp_alt r,amp_one r⟩,?_⟩
    simp [h]
  let a := (Real.sqrt (∑ z, ‖f z‖^2):ℂ)
  have ha : ‖a‖^2 = ∑ z, ‖f z‖^2 := by
    unfold a
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hn : a ≠ 0 := by
    intro he
    apply h
    have hz : ∑ z, ‖f z‖^2 = 0 := by rw [← ha,he,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    funext z
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz z (Finset.mem_univ _)))
  let g := fun z => f z / a
  have h₁ : alt (copies r) g := by
    intro p hp z
    simp only [g,hf p hp,mul_div_assoc]
  have h₂ : ∑ z, ‖g z‖^2 = 1 := by
    simp only [g,norm_div,div_pow,← Finset.sum_div]
    rw [← ha,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
  refine ⟨a,⟨g,h₁,h₂⟩,ha.symm,fun z => ?_⟩
  change f z = a * (f z / a)
  field_simp

theorem entangled (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10)
    (e : I → Bits t) (he : Function.Injective e)
    (f : Y → I → Word (r*r) (r+r) → ℂ)
    (hf : ∀ y i, alt (copies r) (f y i)) (hu : ∀ y, ∑ i, ∑ z, ‖f y i z‖^2 = 1) :
    Close (fun y => joinState e (fun i => encode r (f y i)))
      (fun y => joinState e (fun i => encode r (complement r (f y i))))
      (HodgeCircuit.cost (capacity r) (r+r) r δ) δ := by
  choose a g hg hs using fun y i => normalize _ (hf y i)
  have ha : ∀ y, ∑ i, ‖a y i‖^2 = 1 := by
    intro y
    simp only [← hg,hu]
  have h := slices (signed_complement hr hδ ht) hδ.le e he a ha g
  have hi (y : Y) (i : I) : encode r (f y i) = a y i • encode r (g y i).val := by
    simp only [encode,hs,Finset.smul_sum,smul_smul]
  have ho (y : Y) (i : I) : encode r (complement r (f y i)) =
      a y i • encode r (complement r (g y i).val) := by
    simp only [encode,complement,hodge,hs,mul_assoc,← Finset.mul_sum,mul_div_assoc,
      Finset.smul_sum,smul_smul]
  simp only [hi,ho]
  exact h

end FourierSchur.ExteriorPowerWire

end
end

-- Cut Law Theorem
section

/-! # Lemma 5.6. Row-cut estimate (5.7) -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open HeckeEncoding (Labels)
open HeckeSplit (Residual)
open HeckeFactor (U)
open AlphabetMask (low)
open CutInsert (Interlaces V)
variable {k r d Δ M u s : ℕ} {t : ℝ}

set_option maxHeartbeats 800000 in
theorem trimmed_law (ht : 1 < t) (hd : 0 < d) (k r : ℕ) : Trimmed k r d t := by
  intro p
  obtain ⟨m,a,e,ha⟩ := CutInsert.delete_any ht p
  refine ⟨m,a,?_⟩
  intro f b i hi
  refine ⟨CutInsert.input_trim ha f b _ (Nat.add_lt_add_left hi _),?_⟩
  intro g v
  have h := CutInsert.gram ht hd g f b i hi p v ha
  rw [Matrix.mul_apply] at h ⊢
  simp only [Matrix.mul_diagonal] at h ⊢
  exact h

theorem inserted_filter (ht : 1 < t) (hd : Δ ≤ d) (hd' : 0 < d) (k r j : ℕ) :
    ‖RowCut.filters (first k r d Δ) (second k r d Δ) j (act (V k r d t)) -
      RowCut.filters (first k r d Δ) (second k r d Δ) (j+1) (act (V k r d t))‖^2 ≤ tail t r Δ :=
  all_steps ht hd (fun f b _ => v_bound ht (CutInsert.V_iso ht hd' k r)
    (trimmed_law ht hd' k r) f b) j

theorem uniform_steps (ht : 1 < t) (hΔ : 0 < Δ) (r M : ℕ) : Uniform t r Δ M := by
  intro d k hle hd hk
  have hp : 0 < d := by omega
  exact step_bound ht hΔ hle hd hk (CutInsert.V_iso ht hp k r) (trimmed_law ht hp k r)

theorem append_support (ht : 1 < t) (h : ℕ) (p : Labels k (r+(d+h)))
    (y : Residual k r (d+h)) (hy : append t r d h k y p ≠ 0) : Interlaces p y := by
  induction h generalizing k with
  | zero => exact fun f b i hi => support ht f b i hi p y hy
  | succ h ih =>
    exact CutInsert.preserves_interlacing k r (d+h) (append t r d h)
      (fun _ _ a z hz => ih a z hz) p y hy

/-- The component of the iterated insertion at the next height is
uniquely determined by the deleted positions and a supported coefficient. -/
theorem append_unique (ht : 1 < t) {m h : ℕ}
    {p : Labels k (r+(d+h)+1)} {a : Labels m (r+(d+h))}
    {e : Bool → Fin m → Fin k} {z : Residual m r (d+h)}
    (ha : CutRatioDelete.Deletes (r+(d+h)) p a e) (hz : append t r d h m z a ≠ 0) :
    ∃! y : Residual k r (d+h+1), CutRatioDelete.Inserts p y a z ∧
      append t r d (h+1) k y p = append t r d h m z a := by
  obtain ⟨y,hy,hu⟩ := CutInsert.inserts_unique ht ha (append_support ht h a z hz)
  exact ⟨y,⟨hy,append_entry (t:=t) (d:=d) (h:=h) hy⟩,fun y' h' => hu y' h'.1⟩

theorem cut_indices (hΔ : 8*Δ ≤ u) (hus : u < s) :
    u-2*Δ + 2*Δ = u ∧ u-2*Δ + (2*Δ + (s-u)) = s := by omega

/-- Equation (5.7) on all pairs of width at most w and all lengths at
most M. The input alphabets use the displayed equalities in cut_indices.
The residual width threshold is min(w, ceil(2M/u)). -/
theorem lemma_5_6 (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ u)
    (hus : u < s) (hs : s ≤ 2*M) (w : ℕ) :
    ‖full M w (u-2*Δ) (2*Δ) (s-u) t - inserted M w (u-2*Δ) (2*Δ) (s-u) t‖ +
      ‖CutWidth.component (low (u-2*Δ) (2*Δ)) M w t‖ ≤
        (polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2) :=
  combine ht (uniform_steps ht hΔ (u-2*Δ) M) hΔ (by omega) (s-u) (by omega) w

theorem polynomial_expansion (M : ℕ) :
    polynomial M = 32*M^4 + 96*M^3 + 72*M^2 + 9*M + 1 := by
  unfold polynomial cost
  ring

theorem polynomial_le (hM : 1 ≤ M) : polynomial M ≤ 210*M^4 := by
  rw [polynomial_expansion]
  have h₂ : M ≤ M^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hM
  have h₃ : M^2 ≤ M^3 := by rw [pow_succ M 2]; exact Nat.le_mul_of_pos_right _ hM
  have h₄ : M^3 ≤ M^4 := by rw [pow_succ M 3]; exact Nat.le_mul_of_pos_right _ hM
  omega

theorem lemma_5_6_quartic (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ u)
    (hus : u < s) (hs : s ≤ 2*M) (w : ℕ) :
    ‖full M w (u-2*Δ) (2*Δ) (s-u) t - inserted M w (u-2*Δ) (2*Δ) (s-u) t‖ +
      ‖CutWidth.component (low (u-2*Δ) (2*Δ)) M w t‖ ≤
        210 * (M:ℝ)^4 * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2) := by
  have hn := inv_pos.mpr (zero_lt_one.trans ht)
  apply (lemma_5_6 ht hΔ hu hus hs w).trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hn.le _)
  exact_mod_cast polynomial_le (by omega : 1 ≤ M)

end FourierSchur.CutLaw

end
end

-- Row Recursion Split Digits
section

/-! Width-changing conditional translations of the active letters.
Only the mathematical output is required to lie within the destination range. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AppendRoute BitCircuit RoutingCircuit LabelRankBits
variable {X D : Type} [BitCircuit.Encoding D] {src : X → D}
  {M n m r d : ℕ}

theorem of_vectors {y : X → Fin m} (hm : 0 < m) {s : ℕ}
    (h : From src (fun i => BitVec.ofNat (Nat.clog 2 m) (y i).val) s) :
    From src y (s + (7*Nat.clog 2 m+9)) := by
  have e : (fun i => toWord (BitVec.ofNat (Nat.clog 2 m) (y i).val)) =
      fun i => widen (y i) := by
    funext i
    exact Fin.ext (toBits_val (y i))
  have hw := h.map (toWord_cost _)
  rw [e] at hw
  have hv := hw.map (narrow_cost hm)
  simpa only [narrow_widen,Nat.add_zero] using hv

def unitPrice (M : ℕ) := 200 * (size M + 1)^2

theorem moveDigit {k : X → Fin (M+1)} {x : X → Fin n} {y : X → Fin m}
    {f : X → Bool} {s : ℕ} (hs : s ≤ 4*size M+7)
    (hm : 0 < m) (hm' : m ≤ 2*M+1)
    (hk : From src k 0) (hx : From src x 0) (hf : From src f s)
    (i : Fin M) (a b c d : ℕ)
    (hyes : ∀ j, i.val < (k j).val → f j = true → (x j).val+a = (y j).val+b)
    (hno : ∀ j, i.val < (k j).val → f j = false → (x j).val+c = (y j).val+d)
    (hz : ∀ j, (k j).val ≤ i.val → (y j).val = 0) :
    From src y (unitPrice M) := by
  let w := Nat.clog 2 m
  let shift (u v : ℕ) := BitVec.ofNat w u - BitVec.ofNat w v
  have law (x y u v : ℕ) (e : x+u=y+v) :
      BitVec.ofNat w x + shift u v = BitVec.ofNat w y := by
    dsimp only [shift]
    rw [← add_sub_assoc,sub_eq_iff_eq_add,← BitVec.ofNat_add,← BitVec.ofNat_add,e]
  have test := RectSlide.lt_cost hk i.castSucc
  have bits := hx.map (TensorRows.cast n w)
  have cond := (hf.pair ((const src (shift a b)).pair (const src (shift c d)))).map
    (RoutingCircuit.select (BitVec w))
  have j := (bits.pair cond).map (BitArithmetic.add w)
  have result := (test.pair (j.pair (const src (BitVec.ofNat w 0)))).map
    (RoutingCircuit.select (BitVec w))
  have eq : (fun j => if decide (i.castSucc < k j) then
      BitVec.ofNat w (x j).val + (if f j then shift a b else shift c d)
      else BitVec.ofNat w 0) = fun j => BitVec.ofNat w (y j).val := by
    funext j
    simp only [decide_eq_true_eq,Fin.lt_def,Fin.val_castSucc]
    split
    · next ha =>
      cases ht : f j
      · exact law _ _ _ _ (hno j ha ht)
      · exact law _ _ _ _ (hyes j ha ht)
    · next ha => rw [hz j (by omega)]
  simp only [width_bitvec] at result
  rw [eq] at result
  have h₁ : w ≤ size M := Nat.clog_mono_right _ hm'
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right h₁ 1) 2
  have h₃ : Nat.clog 2 (M+1) ≤ size M := Nat.clog_mono_right 2 (by omega : M+1 ≤ 2*M+1)
  have h₄ : size M+1 ≤ (size M+1)^2 := Nat.le_self_pow (by decide) _
  refine (of_vectors hm result).weaken ?_
  unfold RectSlide.compareBill unitPrice
  change _ + (7*w+9) ≤ _
  omega

def Rotate (r d : ℕ) (x y : ℕ) := if x < r then y = d+x+1 else y = x-r+1

structure Coded (r d : ℕ) (k : Fin (M+1)) (x : Fin M → Fin n) (y : Reg M) : Prop where
  live : ∀ i : Fin M, i.val < k.val → Rotate r d (x i).val (y i).val
  tail : ∀ i : Fin M, k.val ≤ i.val → (x i).val = 0 ∧ (y i).val = 0

variable {k : X → Fin (M+1)} {x : X → Fin M → Fin n} {y : X → Reg M}

theorem pack_digits (hc : ∀ z, Coded r d (k z) (x z) (y z))
    (hr : r < n) (hn : n ≤ 2*M) :
    From (fun z => (k z,x z)) y (M * unitPrice M) := by
  apply From.tab
  intro i
  have h := From.self (fun z => (k z,x z))
  let t : Fin n := ⟨r,hr⟩
  have hf := ((const _ t).pair (h.snd.get i)).map (show HasCost _ _ from fin_compare n)
  have hw : Nat.clog 2 n ≤ size M := Nat.clog_mono_right _ (by omega : n ≤ 2*M+1)
  refine moveDigit (x:=fun z => x z i) (by omega) (by omega) le_rfl h.fst (h.snd.get i) hf i (d+1) 0 1 r ?_ ?_ ?_
  · intro z hi ht
    have e := (hc z).live i hi
    simp only [decide_eq_true_eq,Fin.lt_def,t] at ht
    rw [Rotate,if_pos ht] at e
    omega
  · intro z hi ht
    have e := (hc z).live i hi
    simp only [decide_eq_false_iff_not,Fin.lt_def,t] at ht
    rw [Rotate,if_neg ht] at e
    omega
  · exact fun z hi => ((hc z).tail i hi).2

theorem unpack_digits (hc : ∀ z, Coded r d (k z) (x z) (y z))
    (ht : r+d=n) (hp : 0 < n) (hn : n ≤ 2*M) :
    From (fun z => (k z,y z)) x (M * unitPrice M) := by
  apply From.tab
  intro i
  have h := From.self (fun z => (k z,y z))
  let t : Digit M := ⟨d,by omega⟩
  have hf := ((h.snd.get i).pair (const _ t)).map (show HasCost _ _ from fin_compare (2*M+1))
  refine moveDigit (x:=fun z => y z i) (by unfold size; omega) hp (by omega) h.fst (h.snd.get i) hf i 0 (d+1) r 1 ?_ ?_ ?_
  · intro z hi hq
    have e := (hc z).live i hi
    simp only [decide_eq_true_eq,Fin.lt_def,t] at hq
    unfold Rotate at e
    split at e <;> omega
  · intro z hi hq
    have e := (hc z).live i hi
    simp only [decide_eq_false_iff_not,Fin.lt_def,t] at hq
    unfold Rotate at e
    split at e <;> omega
  · exact fun z hi => ((hc z).tail i hi).1

end FourierSchur.RowRecursionSplit

end
end
