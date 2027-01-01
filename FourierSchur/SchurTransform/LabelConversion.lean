import FourierSchur.Interactions.ApproximateDesigns
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.CircuitPrimitives.DyadicFlag
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.Discretization.GridGroverInput
import FourierSchur.Hecke.InitialState
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.CircuitPrimitives.WidthSubset
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.SchurTransform.TrimmingCircuit
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Arithmetic.ModularOperations
import FourierSchur.Interactions.PhaseLogarithm
import FourierSchur.CircuitPrimitives.ElementarySeries
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.CircuitPrimitives.SmallAmplify
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import FourierSchur.Hecke.SuccessiveMeasurements

-- C Build Fixed Rows
section

/-! # C.4. Numerical error of the grouped fixed-point circuit

The raw coefficients use the tighter size estimate for the exact
polynomial when propagating the diagonal error. Accumulated rounding
errors use the larger bound allowing all intermediate powers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.CBuildFixedRows
open CBuildFixed CBuildFixedBound CBuildFixedTerms CBuildFixedAnalytic
open ElementaryFixed CFourNumeric CFourKernel CFourSlots CFourPolynomial
open CFourCoeff (Deg)
open Finset hiding val

variable {m L : ℕ} (A : Sites m L) (i : Fin m) (t : Bool × Code L)

def term (s : ℝ) (k a : ℕ) :=
  let j := rep A t.1 i t.2
  mono (lower A t.1 i j) (gap A t.1 i j s) (k+1) a *
    (CFourLog.unit A i t a * (1/((k:ℝ)+1)))

theorem log_eq (s : ℝ) : CFourLog.evaluate A i s t =
    Real.log (gap A t.1 i (rep A t.1 i t.2) s) * CFourLog.unit A i t 0 -
      ∑ k ∈ range (degree L), ∑ a ∈ range (k+2), term A i t s k a := by
  simp only [CFourLog.evaluate,term,mono]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  ring

theorem unit_good (x : evalInput L)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val)
    {a : ℕ} (ha : a ≤ degree L) :
    Good L 3 (x.2.2 (index L a)) (CFourLog.unit A i t a) := by
  refine Good.exact (by rw [hu]; simp only [index,min_eq_left ha]) ?_
  refine (CFourLog.unit_bound A i t ha).trans ?_
  rw [pow_succ,CBuildFixedPower.degree_scale,pow_succ (B L) 2]
  exact mul_le_mul_of_nonneg_left (base_small A.large) (sq_nonneg _)

theorem terms_good {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val)
    (hr : rank t.1 (rep A t.1 i t.2) < rank t.1 i) :
    Good L 20 (∑ k ∈ range (degree L), ∑ a ∈ range (k+2), summand L x k a)
      (∑ k ∈ range (degree L), ∑ a ∈ range (k+2), term A i t s k a) := by
  refine Good.sum (e:=19) (range (degree L)) _ _
    (small_count A.large (by rw [card_range]; omega)) (by decide) ?_
  intro k hk
  have hk' := mem_range.mp hk
  refine Good.sum (e:=18) (range (k+2)) _ _
    (small_count A.large (by rw [card_range]; omega)) (by decide) ?_
  intro a ha
  have hm := monomial_good (x:=x.1) (d:=x.2.1) A.large (by rw [hl]; exact lower_small A hr)
    (by rw [hd]; exact (separation A hr hs).1) (show k+1 ≤ degree L from hk') a
  rw [hl,hd] at hm
  have hq : |1/((k:ℝ)+1)| ≤ B L^1 := by
    rw [abs_of_pos (by positivity)]
    exact ((div_le_one (by positivity)).mpr (by simp)).trans (one_power _ _)
  have hc := Good.mul A.large (unit_good A i t x hu (CFourLog.degree_bound hk ha))
    (Good.quantize hq (by decide)) (by decide)
  exact Good.mul A.large hm hc (by decide)

theorem eval_good {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val)
    (hr : rank t.1 (rep A t.1 i t.2) < rank t.1 i) :
    Good L 21 (evaluate L x) (CFourLog.evaluate A i s t) := by
  have hlog := log_good (x:=x.2.1) A.large (by rw [hd]; exact (separation A hr hs).1)
    (by rw [hd]; exact gap_upper A _ _ _ hs)
  rw [hd] at hlog
  have h₁ := Good.mul A.large hlog (unit_good A i t x hu (Nat.zero_le _)) (by decide)
  rw [log_eq]
  exact Good.sub A.large (h₁.raise (by decide : 6 ≤ 20)) (terms_good A i t hs x hl hd hu hr)
    (by decide)

theorem final_product (h : 32 ≤ size L) {e z : Word L} {a b : ℝ}
    (he : |val e - a| ≤ B L^82 * ulp L) (ha : |a| ≤ 3*size L)
    (hz : Good L 16 z b) (hb : |b| ≤ B L^7) :
    |val (mul e z) - a*b| ≤ B L^90 * ulp L := by
  have hB := big h
  have hp := ulp_pos L
  have he' : |val e| ≤ 4*B L := by
    linarith [he.trans (accuracy L (by decide)),base_small h,abs_sub_abs_le_abs_sub (val e) a]
  have hz' : |val z| ≤ 2*B L^7 := by
    linarith [hz.2.trans (accuracy L (by decide)),one_power L 7,abs_sub_abs_le_abs_sub (val z) b]
  have hmul : |val e * val z| ≤ 2^(p L) := by
    rw [abs_mul]
    refine (mul_le_mul he' hz' (abs_nonneg _) (by positivity)).trans
      (le_trans ?_ (range_bound L (show 9 ≤ 100 by decide)))
    rw [show 9 = 7+2 by decide,pow_add]
    linarith only [mul_le_mul_of_nonneg_left (show 8*B L ≤ B L^2 by nlinarith)
      (show 0 ≤ B L^7 by positivity)]
  have ht : |val e * val z - a*b| ≤ 4*(B L^17 * ulp L) + B L^89 * ulp L := by
    rw [show val e * val z - a*b = val e*(val z-b)+(val e-a)*b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul he' hz.2 (abs_nonneg _) (by positivity))
      (mul_le_mul he hb (abs_nonneg _) (by positivity))).trans_eq ?_
    rw [show 17 = 16+1 by decide,pow_succ,show 89 = 82+7 by decide,pow_add]
    ring
  refine (abs_sub_le _ (val e * val z) _).trans ((add_le_add (val_mul hmul) ht).trans ?_)
  change ulp L + _ ≤ _
  rw [pow_succ (B L) 89]
  linarith only [mul_le_mul_of_nonneg_right (up L (show 17 ≤ 89 by decide)) hp.le,
    le_mul_of_one_le_left hp.le (one_power L 89),
    mul_le_mul_of_nonneg_right (show 6 ≤ B L by linarith)
      (show 0 ≤ B L^89 * ulp L by positivity)]

end FourierSchur.CBuildFixedRows

namespace FourierSchur.CBuildFixed
open CBuildFixedBound CBuildFixedTerms CBuildFixedRows
open ElementaryFixed CFourNumeric CFourKernel CFourSlots Interpolation
open CFourCoeff (Deg)

theorem evaluate_error {m L : ℕ} (A : Sites m L) (i : Fin m) (t : Bool × Code L)
    {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val) :
    |val (evaluate L x) - CFourLog.evaluate A i s t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ := by
  by_cases ht : (CFourLog.members A i t).Nonempty
  · obtain ⟨j,hj⟩ := ht
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hj
    have hne : j ≠ i := (Finset.mem_erase.mp hm).1
    subst t
    have hr := rep_before A (rank_lt.mpr ⟨hne,rfl⟩)
    have h := eval_good A i _ hs x hl hd hu hr
    exact (h.raise (by decide : 21 ≤ 60)).2.trans_eq (ulp_power L (n:=60) (k:=40) rfl)
  · have he := Finset.not_nonempty_iff_eq_empty.mp ht
    have hz (a : Deg L) : val (x.2.2 a) = 0 := by
      rw [hu]
      simp [CFourLog.unit,he,moment]
    rw [evaluate_zero x hz,CFourLog.bucket_sum,he]
    simp only [Finset.sum_empty,sub_zero,abs_zero]
    positivity

theorem raw_error {m L : ℕ} (A : Sites m L) (i : Fin m) (c b : Bool) {j : Fin m}
    (hj : rank b j < rank b i) (a : Deg L) (x : rawInput L)
    (he : |val x.1 - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹)
    (hs : val x.2.1 = scale L c * signed 1 b)
    (hl : val x.2.2.1 = lower A b i j)
    (hd : val x.2.2.2 = gap A b i j (scale L c)) :
    |val (raw L a x) - CFourCoeff.raw A i c b j a| ≤ ((2:ℝ)^(500*L^2))⁻¹ := by
  have ht := scale_bound A.geom.big c
  have h₁ : |val x.2.2.1| ≤ size L := by rw [hl]; exact lower_small A hj
  have h₂ : 1/2 ≤ val x.2.2.2 := by rw [hd]; exact (separation A hj ht).1
  have h₃ : |val x.2.1| ≤ 1/2 := by rw [hs]; cases b <;> simpa [signed] using ht
  have h₄ := he.trans_eq (ulp_power L (n:=82) (k:=18) rfl).symm
  have h := final_product A.large h₄ (exp_bound A i ht)
    (prefactor_good A.large h₁ h₂ h₃ a.val) (prefactor_small A.large h₁ h₂ h₃ a.val)
  rw [hl,hd,hs] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (ulp_power L (n:=90) (k:=10) rfl))
  unfold raw CFourCoeff.raw CFourCoeff.factor
  rw [div_eq_mul_inv]
  ring_nf

end FourierSchur.CBuildFixed

end
end

-- Refine Accum
section

/-! # Algorithm 4.2. Norm and error under a controlled binary extension -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefineAccum

open RefineCode RefineKeys Model Finset
variable {n d h : ℕ}

def lift (f : Keys n h → ℂ) (g : Keys n h → Bits n → ℂ)
    (Q : Keys n (h+1)) : ℂ :=
  let u := (extend n h).symm Q
  f u.1 * g u.1 u.2

theorem lift_apply (f : Keys n h → ℂ) (g : Keys n h → Bits n → ℂ)
    (K : Keys n h) (z : Bits n) :
    lift f g (extend n h (K,z)) = f K * g K z := by
  simp only [lift,Equiv.symm_apply_apply]

theorem lift_unit (f : Keys n h → ℂ) (g : Keys n h → Bits n → ℂ)
    (hf : ∑ K, ‖f K‖^2 = 1) (hg : ∀ K, ∑ z, ‖g K z‖^2 = 1) :
    ∑ Q, ‖lift f g Q‖^2 = 1 := by
  rw [← Equiv.sum_comp (extend n h),Fintype.sum_prod_type]
  simp only [lift_apply,norm_mul,mul_pow,← mul_sum,hg,mul_one,hf]

theorem row_unit (A : Sites n d) (K : Keys n h) :
    ∑ z, ‖(Real.sqrt (layer A K z) : ℂ)‖^2 = 1 := by
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (RefineLists.layer_nonneg A K _),RefineLists.layer_sum]

theorem lift_row_error (f : Keys n h → ℂ) (g u : Keys n h → Bits n → ℂ)
    (hf : ∑ K, ‖f K‖^2 = 1) {δ : ℝ} (hg : ∀ K, ∑ z, ‖g K z - u K z‖^2 ≤ δ^2) :
    ∑ Q, ‖lift f g Q - lift f u Q‖^2 ≤ δ^2 := by
  rw [← Equiv.sum_comp (extend n h),Fintype.sum_prod_type]
  simp only [lift_apply,← mul_sub,norm_mul,mul_pow,← mul_sum]
  calc
    _ ≤ ∑ K, ‖f K‖^2 * δ^2 := sum_le_sum fun K _ =>
      mul_le_mul_of_nonneg_left (hg K) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,hf,one_mul]

theorem lift_isometry (f v : Keys n h → ℂ) (u : Keys n h → Bits n → ℂ)
    (hu : ∀ K, ∑ z, ‖u K z‖^2 = 1) :
    ∑ Q, ‖lift f u Q - lift v u Q‖^2 = ∑ K, ‖f K - v K‖^2 := by
  rw [← Equiv.sum_comp (extend n h),Fintype.sum_prod_type]
  simp only [lift_apply,← sub_mul,norm_mul,mul_pow,← mul_sum,hu,mul_one]

theorem exact_layer (A : Sites n d) :
    (fun Q : Keys n (h+1) => (Real.sqrt (weight A Q):ℂ)) =
      lift (fun K => (Real.sqrt (weight A K):ℂ)) (fun K z => (Real.sqrt (layer A K z):ℂ)) := by
  funext Q
  obtain ⟨⟨K,z⟩,rfl⟩ := (extend n h).surjective Q
  rw [lift_apply]
  change (Real.sqrt (weight A (RefineKeys.append K z)):ℂ) = _
  rw [weight_append,Real.sqrt_mul (weight_nonneg A K),Complex.ofReal_mul]

theorem lift_error (A : Sites n d) (f : Keys n h → ℂ) (g : Keys n h → Bits n → ℂ)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hf : ∑ K, ‖f K‖^2 = 1)
    (herr : ∑ K, ‖f K - (Real.sqrt (weight A K):ℂ)‖^2 ≤ ε^2)
    (hg : ∀ K, ∑ z, ‖g K z - (Real.sqrt (layer A K z):ℂ)‖^2 ≤ δ^2) :
    ∑ Q, ‖lift f g Q - (Real.sqrt (weight A Q):ℂ)‖^2 ≤ (ε+δ)^2 := by
  let u := fun (K : Keys n h) (z : Bits n) => (Real.sqrt (layer A K z):ℂ)
  let v := fun K : Keys n h => (Real.sqrt (weight A K):ℂ)
  have he (Q : Keys n (h+1)) : (Real.sqrt (weight A Q):ℂ) = lift v u Q :=
    congrFun (exact_layer A) Q
  simp only [he,add_comm ε δ]
  refine COneError.triangle (lift f u) hδ hε (lift_row_error f g u hf hg) ?_
  rw [lift_isometry f v u (row_unit A)]
  exact herr

end FourierSchur.RefineAccum

end
end

-- C One Cost
section

/-! C.1. Physical gate and ancilla counts, including history cleanup. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneCost
open Model NandCompiler BitCircuit COneFlow COneMachine COneTree COneError
open ElementarySize

variable {X I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m n L s t G : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}

def per (G L : ℕ) := 1200 * G + 2 * (12*L+2) + COneRotation.budget L

theorem per_poly {g : ℕ → ℕ} (h : IsPolynomial g) : IsPolynomial (fun L => per (g L) L) :=
  (((const 1200).mul h).add ((const 2).mul (((const 12).mul index).add (const 2)))).add
    COneRotation.budget_poly

theorem usage {a b r w : ℕ}
    (hs : s ≤ (m+1)*G) (ht : t ≤ G) (hb : b ≤ (m+1)*G) (hw : w ≤ G)
    (ha : a ≤ COneRotation.budget L) (hr : r ≤ COneRotation.budget L) :
    b+((m+1)*w+((12*L+2)+(16*(s+t)+a))) ≤ (m+1)*per G L ∧
    2*(192*s+b+w)+m*(2*(192*t+(12*L+2))+r+2*(192*t+w)) ≤ (m+1)*per G L := by
  have h₁ := Nat.mul_le_mul_left m ht
  have h₂ := Nat.mul_le_mul_left m hw
  have h₃ := Nat.mul_le_mul_left m hr
  have h₄ := Nat.zero_le (m*L)
  have h₅ := Nat.zero_le (m*G)
  have h₆ := Nat.zero_le (m*COneRotation.budget L)
  unfold per
  constructor <;> linarith only [hs,ht,hb,hw,ha,hr,h₁,h₂,h₃,h₄,h₅,h₆,
      Nat.zero_le L,Nat.zero_le G,Nat.zero_le (COneRotation.budget L),Nat.zero_le m]

theorem branch_blank {f : Bits m → Fin m → Bool → ℂ}
    (i : Fin m) (hf : ∀ z, f z i true = 0) {k : ℕ} (hk : k ≤ m) (z : Bits k)
    (hz : extend z i = true) : branch f k z = 0 := by
  induction k with
  | zero => simp [COneTree.extend] at hz
  | succ k ih =>
    obtain ⟨⟨x,b⟩,rfl⟩ := (snoc k).surjective z
    rw [branch_snoc _ _ _ hk]
    rw [extend_snoc _ _ hk] at hz
    by_cases he : i = ⟨k,hk⟩
    · subst i
      rw [Function.update_self] at hz
      rw [hz,hf,mul_zero]
    · rw [Function.update_of_ne he] at hz
      rw [ih (by omega) _ hz,zero_mul]

def Column (input : X → I) (f : X → Bits m → ℂ) (a : ℕ) (c : Circuit (width I+m+a)) : Prop :=
  ∀ x, run c (ket (join (join (code (input x)) (zeros m)) (zeros a))) =
      ∑ z, f x z • ket (join (join (code (input x)) z) (zeros a))

theorem perform (p : Plan input out s t B S)
    (hs : s ≤ (m+1)*G) (ht : t ≤ G) (hb : width B ≤ (m+1)*G) (hw : width S ≤ G)
    (q d : X → Bits m → ℝ) (hm : m ≤ n)
    (hq : ∀ x y, 0 ≤ q x y) (hsum : ∀ x, ∑ y, q x y = 1)
    (hp : ∀ x, Accurate (q x) (out x))
    (hclose : ∀ x, ∑ z, (Real.sqrt (d x z)-Real.sqrt (q x z))^2 ≤ ((n:ℝ)*scale L)^2) :
    ∃ a, a ≤ (m+1)*per G L ∧ ∃ c : Circuit (width I+m+a),
      c.length ≤ (m+1)*per G L ∧ ∃ f : X → Bits m → ℂ, Column input f a c ∧
      (∀ x, ∑ z, ‖f x z - (Real.sqrt (d x z) : ℂ)‖^2 ≤ (5*(n:ℝ)*scale L)^2) ∧
      ∀ x i, (∀ z, 2^(12*L+1) ≤ (out x z i).toNat) → ∀ z, z i = true → f x z = 0 := by
  obtain ⟨a,ha,r,hr,v,h⟩ := COneRotation.prepare L
  obtain ⟨c,hc,he⟩ := COneProgram.compile p a r v (fun x => (h x).1)
  obtain ⟨h₁,h₂⟩ := usage hs ht hb hw ha hr
  refine ⟨scratch p a,by rw [scratch_eq]; exact h₁,c,hc.trans h₂,
    fun x => branch (fun y i => v (out x y i)) m,he,?_,?_⟩
  · exact fun x => total hm (hq x) (hsum x) (hp x) (fun y => (h y).2.1)
      (fun y => (h y).2.2.1) (hclose x)
  · intro x i hi z hz
    exact branch_blank i (fun y => ((h (out x y i)).2.2.2 (hi y)).2) le_rfl z
      (by rw [extend_full,hz])

end FourierSchur.COneCost

end
end

-- C One Rotation Reflect
section

/-! # A.7. The two columns of a coherently controlled reflection

The controlled additions of fixed-point angles also work on an arbitrary
real input ray. A single preceding Z gate changes the resulting rotation
into the symmetric two-dimensional matrix of an adjacent transposition.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.COneRotation
open Model NandCompiler BitCircuit ElementaryFixed Real

variable {n p s u : ℕ}

theorem fixed_line (f : BitVec n → W p) (hf : HasCost f s) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ (2*p+4+1)*(384*s+3) ∧ ∀ (x : BitVec n) (θ : ℝ),
      run c (line (plain u x) θ) = line (plain u x) (θ + 2*val (f x)) := by
  let k := 2*p+4
  have hm : HasCost (fun x => (f x).msb) s := by
    simp only [BitVec.msb_eq_getLsbD_last]
    exact hf.bit ⟨_,by omega⟩
  obtain ⟨c,hc,ec⟩ := boolean_sum (Finset.univ : Finset (Fin k))
    (fun i x => (f x).getLsbD i.val) hf.bit (fun i => 2*(2:ℝ)^i.val/2^p) hu
  obtain ⟨d,hd,ed⟩ := boolean _ hm (-(2*(2:ℝ)^k/2^p)) hu
  refine ⟨c ++ d,?_,fun x θ => ?_⟩
  · rw [List.length_append,add_mul,one_mul]
    rw [Finset.card_univ,Fintype.card_fin] at hc
    exact Nat.add_le_add hc hd
  rw [run_append,ec,ed,nat_angle,val,signed_real]
  congr 1
  unfold k
  split <;> ring

def entry (a : Bool → ℂ) (b i : Bool) : ℂ :=
  if b then (if i then -a false else a true) else a i

theorem entry_error (a z : Bool → ℂ) (b : Bool) :
    (∑ i, ‖entry a b i - entry z b i‖^2) = ∑ i, ‖a i - z i‖^2 := by
  cases b
  · rfl
  · have h : -a false - -z false = -(a false - z false) := by abel
    rw [Fintype.sum_bool,Fintype.sum_bool]
    change ‖-a false - -z false‖^2 + ‖a true - z true‖^2 = _
    rw [h,norm_neg,add_comm]

theorem entry_unit (t : ℝ) (b : Bool) :
    (∑ i, ‖entry (amplitude t) b i‖^2) = 1 := by
  cases b
  · exact amplitude_unit _
  · rw [Fintype.sum_bool]
    change ‖-amplitude t false‖^2 + ‖amplitude t true‖^2 = _
    rw [norm_neg,add_comm,← Fintype.sum_bool (fun i => ‖amplitude t i‖^2)]
    exact amplitude_unit _

theorem reflect (f : BitVec n → W p) (hf : HasCost f s) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ 1+(2*p+4+1)*(384*s+3) ∧
      ∀ (x : BitVec n) (b : Bool), run c (ket (plain u x b)) =
        ∑ i, entry (amplitude (val (f x))) b i • ket (plain u x i) := by
  obtain ⟨c,hc,ec⟩ := fixed_line f hf hu
  let g := DyadicFlag.signGate (left (n+1) u (right n 1 0)) true (-1) (by simp)
  refine ⟨[g] ++ c,?_,fun x b => ?_⟩
  · rw [List.length_append,List.length_singleton]
    exact Nat.add_le_add_left hc _
  have hg : run [g] (ket (plain u x b)) =
      (if b then (-1:ℂ) else 1) • ket (plain u x b) := by
    change g.act (ket (plain u x b)) = _
    unfold g
    rw [DyadicFlag.sign_on,plain_at]
  rw [run_append,hg,map_smul,Fintype.sum_bool]
  cases b
  · have h₀ : ket (plain u x false) = line (plain u x) 0 := by simp [line]
    rw [if_neg Bool.false_ne_true,one_smul,h₀,ec,zero_add,← h₀]
    exact add_comm _ _
  · have h₁ : ket (plain u x true) = line (plain u x) (π / 2) := by simp [line]
    rw [if_pos rfl,h₁,ec,← h₁]
    simp only [entry,if_true,if_false,Bool.false_eq_true,amplitude,line,
      cos_add,sin_add,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,add_zero,
      zero_sub,Complex.ofReal_neg,neg_smul,one_smul]
    abel

end FourierSchur.COneRotation

end
end

-- Young Rotation Word
section

/-! # Lemma A.7. Young's positive axial-distance probability

Compare against y² τ⁴ in widened integer registers. Search in one
extra output bit gives the clipped dyadic square of the cosine.
At τ = 0 every comparison succeeds, so clipping still returns 1.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.YoungRotation
open BitCircuit ElementaryRatio ElementarySearch ElementarySize COneRotation
variable {w L : ℕ}

def cosine (x : BitVec w) : ℝ := 1 / ((max 1 x.toNat : ℕ) : ℝ)
def sine (x : BitVec w) : ℝ := Real.sqrt (1 - cosine x ^ 2)

theorem cos_range (x : BitVec w) : cosine x ∈ Set.Icc (0:ℝ) 1 := by
  unfold cosine
  have h : (1:ℝ) ≤ (max 1 x.toNat : ℕ) := by exact_mod_cast le_max_left 1 x.toNat
  exact ⟨by positivity,(one_div_le_one_div_of_le zero_lt_one h).trans (by norm_num)⟩

def work (L : ℕ) := 4*L+2*frac L+3

def data (L : ℕ) (x : BitVec w) : Pair (work L) :=
  (BitVec.ofInt _ ((2:ℤ)^(2*frac L)),BitVec.ofInt _ ((x.toNat:ℤ)^4))

def probability (L : ℕ) (x : BitVec w) : Word L :=
  root (12*L+2) (data L x)

def wordCost (L : ℕ) :=
  let n := work L
  let s := n*2+n*2 + 16*(n+1)^3
  2 + (s+s+16*(n+1)^3) + charge (12*L+2) (cmpCost n (12*L+2))

theorem word_poly : IsPolynomial wordCost := by
  have hn : IsPolynomial work := (((const 4).mul index).add ((const 2).mul frac_poly)).add (const 3)
  have hm := (const 16).mul ((hn.add (const 1)).pow 3)
  have h := hn.mul (const 2)
  have hs := (h.add h).add hm
  exact ((const 2).add ((hs.add hs).add hm)).add
    (root_size hn (((const 12).mul index).add (const 2)))

theorem word_cost (w L : ℕ) : HasCost (fun x : BitVec w => probability L x) (wordCost L) := by
  let n := work L
  have hw := ElementaryBits.zero_extend w n
  have hh := (BitArithmetic.mul n).comp (hw.pair hw)
  have ht := (BitArithmetic.mul n).comp (hh.pair hh)
  have hd := (HasCost.const (BitVec w) (BitVec.ofInt n ((2:ℤ)^(2*frac L)))).pair ht
  have he (x : BitVec w) : x.setWidth n = BitVec.ofInt n x.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.ofInt_natCast,BitVec.toNat_ofNat]
  have h₄ (x : ℤ) : x*x*(x*x) = x^4 := by ring
  simp only [he,← BitVec.ofInt_mul,h₄] at hd
  exact (root_cost n (12*L+2) (by unfold n work; omega)).comp hd

theorem values (hw : w ≤ L) (x : BitVec w) :
    (data L x).1.toInt = 2^(2*frac L) ∧ (data L x).2.toInt = (x.toNat:ℤ)^4 := by
  have h : 0 < work L := by unfold work; omega
  constructor
  · apply ElementaryBits.exact_cast h
    rw [abs_of_pos (by positivity : (0:ℤ) < 2^(2*frac L))]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold work; omega)
  · apply ElementaryBits.exact_cast h
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ (x.toNat:ℤ)^4)]
    have hu : (x.toNat:ℤ) ≤ 2^w := by exact_mod_cast x.isLt.le
    refine (pow_le_pow_left₀ (by positivity) hu 4).trans_lt ?_
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold work; omega)

theorem clipped_zero (hw : w ≤ L) (x : BitVec w) (hx : x.toNat = 0) :
    clip (probability L x) = 1 := by
  apply clip_high
  have hd := values hw x
  have hs : (probability L x).toNat = 2^(12*L+2)-1 := by
    apply search_exact (candidate (work L) (12*L+2)) (data L x)
      (Nat.sub_lt (by positivity) (by decide))
    intro t
    have ht := t.isLt
    simp only [candidate,decide_eq_true_eq,hd.1,hd.2,hx,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),
      mul_zero]
    exact iff_of_true (by positivity) (by omega)
  rw [hs]
  have : 2^frac L < (2:ℕ)^(12*L+2) := Nat.pow_lt_pow_right (by decide) (by unfold frac; omega)
  omega

theorem clipped_pos (hw : w ≤ L) (x : BitVec w) (hx : 1 ≤ x.toNat) :
    (probability L x).toNat = ⌊cosine x ^ 2 * 2^frac L⌋₊ := by
  obtain ⟨h₁,h₂⟩ := values hw x
  have hx' : (0:ℝ) < x.toNat := by exact_mod_cast hx
  have hh : 0 < (data L x).2.toInt := by rw [h₂]; positivity
  refine root_exact (data L x) hh (by positivity) ?_ ?_
  · have hm : cosine x ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ (cos_range x).1 (cos_range x).2 2).trans (by norm_num)
    exact (mul_le_of_le_one_left (by positivity) hm).trans_lt
      (pow_lt_pow_right₀ (by norm_num) (by unfold frac; omega))
  · rw [h₁,h₂,cosine,max_eq_right hx]
    push_cast
    rw [Nat.mul_comm 2 (frac L),pow_mul]
    field_simp

theorem clip_error (hw : w ≤ L) (x : BitVec w) :
    |clip (probability L x) - cosine x ^ 2| ≤ ((2:ℝ)^frac L)⁻¹ := by
  rcases Nat.eq_zero_or_pos x.toNat with hx|hx
  · rw [clipped_zero hw x hx]
    simp [cosine,hx]
  have hd := clipped_pos hw x hx
  have hm : cosine x ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (cos_range x).1 (cos_range x).2 2).trans (by norm_num)
  have hle : ((probability L x).toNat:ℝ)/2^frac L ≤ 1 := by
    rw [hd,div_le_iff₀ (by positivity),one_mul]
    exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) hm)
  rw [clip,min_eq_right hle]
  exact fixed_error (sq_nonneg _) hd

end FourierSchur.YoungRotation

end
end

-- Decode Wiring
section

/-! # Theorem 4.2. Fourier interface

The low field is the fixed length n. The interleaved output (T,P)
of the Fourier code is split into two arrays of coordinates, then
reassembled for the inverse transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.DecodeWiring
open Model BitCircuit RoutingCircuit
open Tableaux hiding width
open LabelConversion (Packed Index digits expand trim idx)
open DecodeRoute (tab Tab)
variable {n : ℕ}

abbrev Frame (n : ℕ) := Packed (n*4+1) (BitVec (digits n))
abbrev Slot (n : ℕ) := Fin (n*4+1)

def field (x : FourierLabel n) (j : Slot n) : BitVec (digits n) :=
  toBits (FourierCode.fields (FourierCode.pairs (n:=n) ⟨Fin.last n,x⟩) j)

def frame (x : FourierLabel n) : Frame n := ⟨field x⟩

def coords (x : FourierLabel n) := (tab x.2.1,tab x.2.2)

def slot (i : Fin n) (j : Fin 4) : Slot n := (finProdFinEquiv (i,j)).succ

theorem field_zero (x : FourierLabel n) : field x 0 = toBits (Fin.last n) := rfl

theorem field_eq (x : FourierLabel n) (i : Fin n) (j : Fin 4) :
    (field x (slot i j)).toFin = expand (FourierCode.coords x i j) := by
  apply Fin.ext
  change (field x (slot i j)).toNat = (idx n (FourierCode.coords x i j).val).val
  rw [field,toBits_val,LabelConversion.idx_val (Fin.isLt _).le]
  exact FourierCode.pair_record (Fin.last n) x i i.isLt j

theorem frame_code (x : FourierLabel n) :
    code (frame x) = (FourierCode.code n).output ⟨Fin.last n,x⟩ := by
  funext p
  obtain ⟨⟨i,j⟩,rfl⟩ :=
    (finProdFinEquiv : Slot n × Fin (digits n) ≃ Fin _).surjective p
  change SchurCode.pack (fun i => code (field x i)) (finProdFinEquiv (i,j)) = _
  rw [SchurCode.pack_bit]
  change (toBits (FourierCode.fields (FourierCode.pairs (n:=n) ⟨Fin.last n,x⟩) i)).getLsbD j.val = _
  rw [← BitVec.testBit_toNat,toBits_val]
  symm
  apply FourierCode.at_bit
  change j.val + digits n * i.val = _
  rw [Nat.mul_comm]
  rfl

def fee (n : ℕ) := digits n*(4*digits n+8)

theorem read (hn : 0 < n) (i : Fin n) (j : Fin 4) :
    From (@frame n) (fun x => FourierCode.coords x i j) (fee n) := by
  have a := ((From.self (@frame n)).map (LabelConversion.unpack_cost_zero _ _)).get (slot i j)
  have h := (a.map (Fisher.word_cost _)).map (LabelConversion.trim_cost hn)
  apply SparseLookup.from_eq (h.weaken (by unfold fee; omega))
  intro x
  change trim hn (field x (slot i j)).toFin = _
  rw [field_eq,LabelConversion.trim_expand]

theorem forward (hn : 0 < n) :
    From (@frame n) coords (4*n*fee n) := by
  have h₁ : From (@frame n) (fun x => tab x.2.1) (n*(fee n+fee n)) :=
    From.tab fun i => (read hn i 0).pair (read hn i 1)
  have h₂ : From (@frame n) (fun x => tab x.2.2) (n*(fee n+fee n)) :=
    From.tab fun i => (read hn i 2).pair (read hn i 3)
  exact (h₁.pair h₂).weaken (by nlinarith)

theorem write (i : Fin n) (j : Fin 4) :
    From (@coords n) (fun x => field x (slot i j)) (digits n*2) := by
  have a := From.self (@coords n)
  have h : From (@coords n) (fun x => FourierCode.coords x i j) 0 := by
    fin_cases j
    · exact (a.fst.get i).fst
    · exact (a.fst.get i).snd
    · exact (a.snd.get i).fst
    · exact (a.snd.get i).snd
  have e := (h.map (LabelConversion.expand_cost _)).map (Fisher.bits_cost _)
  apply SparseLookup.from_eq (e.weaken (by omega))
  intro x
  rw [← field_eq]

theorem backward (n : ℕ) :
    From (@coords n) frame ((n*4+1)*(digits n*2+2)) := by
  have h : From (@coords n) field ((n*4+1)*(digits n*2+2)) := by
    apply From.tab
    intro i
    cases i using Fin.cases with
    | zero =>
      exact ⟨_,(HasCost.const _ (toBits (Fin.last n))).mono (by omega),fun _ => rfl⟩
    | succ i =>
      obtain ⟨⟨p,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin 4 ≃ Fin _).surjective i
      exact (write p j).weaken (by omega)
  exact h.map (LabelConversion.pack_cost_zero _ _)

end FourierSchur.DecodeWiring

end
end

-- Hodge Permute Word
section

/-! Lemma 5.2. Recover the original row and inverse shuffle by sorting
(column, row, address) records. The keys are strictly ordered before
the shuffle, including the distinct padding letters. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgePermute
open Coset CosetCode BitCircuit RoutingCircuit RoutingRecord
open CosetRoute (small)
variable {N d v : ℕ}

abbrev Key (v d : ℕ) := Fin v ×ₗ Fin d
abbrev Item (N v d : ℕ) := Key v d ×ₗ Addr N

def key (m : Letters N v) (x : Letters N d) (i : Fin N) : Key v d :=
  toLex (m i,x i)

def item (m : Letters N v) (x : Letters N d) (i : Fin N) : Item N v d :=
  toLex (key m x i, address i)

theorem strict_pad {k : ℕ} (hk : k ≤ N) (m : Letters k v) (x : Letters k d)
    (hm : Monotone m) (hx : ∀ i j, i < j → m i = m j → x i < x j) :
    StrictMono (key (CosetPad.pad hk m) (CosetPad.pad hk x)) := by
  intro i j hij
  apply Prod.Lex.toLex_lt_toLex'.mpr
  refine ⟨(CosetPad.sorted hk ⟨m,hm⟩).property hij.le,fun he => ?_⟩
  have hh := congrArg Fin.val he
  change (CosetPad.pad hk m i).val = (CosetPad.pad hk m j).val at hh
  by_cases hj : j.val < k
  · have hi := (show i.val < j.val from hij).trans hj
    rw [CosetPad.pad_lt hk _ _ hi,CosetPad.pad_lt hk _ _ hj] at hh
    rw [Fin.lt_def,CosetPad.pad_lt hk _ _ hi,CosetPad.pad_lt hk _ _ hj]
    exact hx ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij (Fin.ext hh)
  rw [CosetPad.pad_ge hk m j (by omega)] at hh
  by_cases hi : i.val < k
  · rw [CosetPad.pad_lt hk _ _ hi] at hh
    omega
  rw [CosetPad.pad_ge hk _ _ (by omega)] at hh
  omega

theorem item_strict (m : Letters N v) (x : Letters N d) (p : Perm N)
    (hm : m ∘ p = m) (hx : StrictMono (key m x)) :
    StrictMono (item m (x ∘ p) ∘ (p⁻¹ : Perm N)) := by
  have he (i : Fin N) : key m (x ∘ p) (p⁻¹ i) = key m x i := by
    have hh : m (p.symm i) = m i :=
      (congrFun hm (p⁻¹ i)).symm.trans (congrArg m (p.apply_symm_apply _))
    simp [key,hh]
  intro i j hij
  apply Prod.Lex.toLex_lt_toLex.mpr
  exact Or.inl ((he i).trans_lt ((hx hij).trans_eq (he j).symm))

def orderCost (N d v : ℕ) :=
  2 + HodgePermuteSort.charge N (2*(2*(4*w v+5)+(4*w d+5)+2)+(4*w N+5)+2)
    ((w v+w d)+w N)

variable {X : Type}

theorem ordered [NeZero d] [NeZero v] (hN : 2 ≤ N)
    (m : X → Letters N v) (x : X → Letters N d) (p : X → Perm N)
    (hm : ∀ z, m z ∘ p z = m z) (hx : ∀ z, StrictMono (key (m z) (x z))) :
    From (fun z => (m z,x z ∘ p z)) (fun z => (x z,small (p z)⁻¹)) (orderCost N d v) := by
  let input := fun z => (m z,x z ∘ p z)
  let rows := fun z => item (m z) (x z ∘ p z)
  let mid := fun z => (input z,address (k:=N))
  have hi : From input mid 2 := (From.self _).pair ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have h := From.self mid
  have hw : From mid rows 0 := From.wires fun i =>
    ((((h.fst.fst.get i).pair (h.fst.snd.get i)).map (asLex _ _)).pair
       (h.snd.get i)).map (asLex _ _)
  have hc := lex_compare (lex_compare (fin_compare v) (fin_compare d)) (fin_compare (2^w N))
  have ho := HodgePermuteSort.order hN hc rows hw (fun z => (p z)⁻¹)
    (fun z => item_strict _ _ _ (hm z) (hx z))
  have he : w (2^w N) = w N := Nat.clog_pow 2 _ (by decide)
  change From mid (fun z i => rows z ((p z)⁻¹ i))
    (HodgePermuteSort.charge N (2*(2*(4*w v+5)+(4*w d+5)+2)+(4*w (2^w N)+5)+2)
      ((w v+w d)+w (2^w N))) at ho
  rw [he] at ho
  refine (hi.trans ho).trans (t:=0) ?_
  have hb := From.self (fun z i => rows z ((p z)⁻¹ i))
  have hr (i : Fin N) := (hb.get i).map (asPair (Key v d) (Addr N))
  refine From.pair (From.wires fun i => ?_) (From.wires fun i => (hr i).snd)
  refine SparseLookup.from_eq (((hr i).fst.map (asPair _ _)).snd) ?_
  intro z
  change x z (p z ((p z)⁻¹ i)) = x z i
  exact congrArg (x z) ((p z).apply_symm_apply _)

end FourierSchur.HodgePermute

end
end

-- Query Capacity Pack Marks
section

/-! # Section 6.1. Stable ranks give exactly one host per live column -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacityPack
open Capacity Finset QueryScan
variable {n w : ℕ}

def rank (S : Finset (Fin n)) (i : Fin n) := (S.filter (· < i)).card

theorem rank_bound {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    rank S i < S.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => lt_irrefl i (mem_filter.mp (h hi)).2⟩

theorem rank_lt {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hij : i < j) :
    rank S i < rank S j := by
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨hk,h⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk,h.trans hij⟩
  · intro h
    exact lt_irrefl i (mem_filter.mp (h (mem_filter.mpr ⟨hi,hij⟩))).2

theorem rank_inj {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (h : rank S i = rank S j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (ne_of_lt (rank_lt hi h') h).elim
  · exact h'
  · exact (ne_of_lt (rank_lt hj h') h.symm).elim

theorem rank_filled (S : Finset (Fin n)) (p : ℕ) (hp : p < S.card) :
    ∃ i ∈ S, rank S i = p := by
  let f : S → Fin S.card := fun i => ⟨rank S i,rank_bound i.property⟩
  have hf : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => Subtype.ext (rank_inj i.property j.property (congrArg Fin.val h)),
        by simp⟩
  obtain ⟨i,hi⟩ := hf.2 ⟨p,hp⟩
  exact ⟨i,i.property,congrArg Fin.val hi⟩

variable (z : Input n w)

def strand (i : Fin n) (b : Bool) :=
  univ.filter fun j : Fin n => (z j).1 = (z i).1 ∧ (z j).2 = b

theorem mem_strand (i j : Fin n) (b : Bool) :
    j ∈ strand z i b ↔ (z j).1 = (z i).1 ∧ (z j).2 = b := by
  simp [strand]

theorem strand_rank {i j : Fin n} {b : Bool} (h : j ∈ strand z i b) :
    rank (strand z i b) j = QueryScan.pos z j := by
  obtain ⟨hu,hv⟩ := (mem_strand z i j b).mp h
  simp only [rank,strand,filter_filter,QueryScan.pos,hu,hv]
  congr 1
  ext k
  simp [and_comm]

theorem pos_lt (i : Fin n) : QueryScan.pos z i < QueryScan.len z i := by
  have h : i ∈ strand z i (z i).2 := (mem_strand z _ _ _).mpr ⟨rfl,rfl⟩
  rw [← strand_rank z h]
  apply lt_of_lt_of_le (rank_bound h)
  unfold QueryScan.len
  cases (z i).2
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem len_le (i : Fin n) : QueryScan.len z i ≤ n := by
  have h (b : Bool) : freq z i b ≤ n := by
    simpa only [freq,card_univ,Fintype.card_fin] using
      (card_le_card (filter_subset (fun j => (z j).1 = (z i).1 ∧ (z j).2 = b) univ))
  exact max_le (h false) (h true)

theorem row_iff (i j : Fin n) :
    row (marks z) i = row (marks z) j ↔ (z i).1 = (z j).1 := by
  unfold row marks
  simp only [idx_eq (show (pair z i).val ≤ 2*n by omega)
    (show (pair z j).val ≤ 2*n by omega),← Fin.ext_iff,pair_eq_iff]

theorem row_val (i : Fin n) :
    (row (marks z) i).val = (pair z i).val := idx_val _ (by omega)

theorem pos_val (i : Fin n) : (pos (marks z) i).val = QueryScan.pos z i :=
  idx_val _ (by have := pos_lt z i; have := len_le z i; omega)

theorem len_val (i : Fin n) : (len (marks z) i).val = QueryScan.len z i :=
  idx_val _ (by have := len_le z i; omega)

theorem anchor_iff (i : Fin n) :
    host (marks z) i = true ↔ (z i).2 = decide (freq z i false < freq z i true) := by
  simp [host,marks,anchor]

theorem same_freq {i j : Fin n} (h : row (marks z) i = row (marks z) j) :
    freq z i = freq z j := by
  funext b
  unfold freq
  rw [(row_iff z i j).mp h]

theorem same_rank {i j : Fin n} (h : row (marks z) i = row (marks z) j)
    (p : pos (marks z) i = pos (marks z) j) (g : (z i).2 = (z j).2) :
    i = j := by
  have hi := (mem_strand z j i (z j).2).mpr ⟨(row_iff z _ _).mp h,g⟩
  have hj := (mem_strand z j j (z j).2).mpr ⟨rfl,rfl⟩
  refine rank_inj hi hj ?_
  rw [strand_rank z hi,strand_rank z hj,← pos_val,← pos_val z j,p]

def chosen (i : Fin n) := decide (freq z i false < freq z i true)

theorem chosen_len (i : Fin n) :
    (strand z i (chosen z i)).card = QueryScan.len z i := by
  change freq z i (chosen z i) = max _ _
  by_cases h : freq z i false < freq z i true
  · rw [max_eq_right h.le,chosen,decide_eq_true h]
  · rw [max_eq_left (not_lt.mp h),chosen,decide_eq_false h]

theorem valid : Valid (marks z) := by
  constructor
  · intro i
    rw [row_val]
    exact Fin.isLt _
  · intro i j h
    rw [row_val] at h
    have : pair z i = j := Fin.ext h
    subst j
    exact (row_iff z _ _).mpr (pair_mem z i)
  · intro i j h
    apply Fin.ext
    rw [len_val,len_val,QueryScan.len,QueryScan.len,same_freq z h]
  · intro i
    rw [pos_val,len_val]
    exact pos_lt z i
  · intro i j h p g
    exact same_rank z h p g
  · intro i j h p a b
    apply same_rank z h p
    rw [(anchor_iff z i).mp a,(anchor_iff z j).mp b,same_freq z h]
  · intro i p hp
    rw [len_val,← chosen_len] at hp
    obtain ⟨j,hj,he⟩ := rank_filled _ _ hp
    obtain ⟨u,v⟩ := (mem_strand z _ _ _).mp hj
    have h := (row_iff z j i).mpr u
    refine ⟨j,h,?_,?_⟩
    · rwa [pos_val,← strand_rank z hj]
    · rw [anchor_iff,same_freq z h]
      exact v

end FourierSchur.QueryCapacityPack

end
end

-- Query Scan Step
section

/-! # Section 6.1. Stable scans in both directions on the sorted key stream -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingRecord Capacity Finset
variable {n w : ℕ} (z : Input n w)

def key (i : Fin n) := (z i).1
def perm := Tuple.sort (key z)
def here (i : Fin n) := key z (perm z i)
def before (i : Fin n) (b : Bool) :=
  #{j : Fin n | j < i ∧ (z j).1 = (z i).1 ∧ (z j).2 = b}
def through (i : Fin n) (b : Bool) :=
  #{j : Fin n | j ≤ i ∧ (z j).1 = (z i).1 ∧ (z j).2 = b}

theorem through_le (i : Fin n) (b : Bool) : through z i b ≤ n := by
  unfold through
  exact (card_le_univ _).trans (Fintype.card_fin _).le

theorem freq_le (i : Fin n) (b : Bool) : freq z i b ≤ n := by
  unfold freq
  exact (card_le_univ _).trans (Fintype.card_fin _).le

theorem add (i : Fin n) (b : Bool) :
    through z i b = before z i b + (if (z i).2 = b then 1 else 0) := by
  let s := univ.filter fun j : Fin n => j < i ∧ (z j).1 = (z i).1 ∧ (z j).2 = b
  let t := univ.filter fun j : Fin n => j ≤ i ∧ (z j).1 = (z i).1 ∧ (z j).2 = b
  change t.card = s.card + _
  split
  · rename_i h
    have he : t = insert i s := by
      ext j
      by_cases hj : j = i
      · simp [hj,t,h]
      · simp [s,t,hj,le_iff_lt_or_eq]
    rw [he,card_insert_of_notMem (by simp [s])]
  · rename_i h
    have he : t = s := by
      ext j
      by_cases hj : j = i
      · simp [hj,t,s,h]
      · simp [s,t,hj,le_iff_lt_or_eq]
    rw [he,add_zero]

theorem sorted : Monotone (here z) := Tuple.monotone_sort (key z)

theorem earlier {i j : Fin n} (he : here z i = here z j) :
    perm z i < perm z j ↔ i < j := by
  have h (u v : Fin n) (hu : here z u = here z v) (h : u < v) :
      perm z u < perm z v := (Tuple.eq_sort_iff.mp (rfl : Tuple.sort (key z) = _)).2 u v h hu
  refine ⟨fun hij => ?_,h i j he⟩
  rcases lt_trichotomy i j with ht|rfl|ht
  · exact ht
  · exact False.elim (lt_irrefl _ hij)
  · exact False.elim ((not_lt.mpr (h j i he.symm ht).le) hij)

theorem earlier_key {i j : Fin n} (he : (z j).1 = here z i) :
    j < perm z i ↔ (perm z).symm j < i := by
  have h : here z ((perm z).symm j) = here z i := by
    rw [here,Equiv.apply_symm_apply]
    exact he
  simpa only [Equiv.apply_symm_apply] using earlier z h

theorem later_key {i j : Fin n} (he : (z j).1 = here z i) :
    perm z i < j ↔ i < (perm z).symm j := by
  have h : here z i = here z ((perm z).symm j) := by
    rw [show here z ((perm z).symm j) = key z j by simp [here]]
    exact he.symm
  simpa only [Equiv.apply_symm_apply] using earlier z h

def First (i : Fin n) := ∀ j : Fin n, j < i → here z j < here z i
def Last (i : Fin n) := ∀ j : Fin n, i < j → here z i < here z j

theorem first_spec {i : Fin n} (hi : First z i) :
    pair z (perm z i) = perm z i ∧ ∀ b, before z (perm z i) b = 0 := by
  have h (j : Fin n) (hj : (z j).1 = here z i) : ¬j < perm z i := by
    intro e
    have hs := hi _ ((earlier_key z hj).mp e)
    have hk : here z ((perm z).symm j) = here z i := by
      rw [here,Equiv.apply_symm_apply]
      exact hj
    exact hs.ne hk
  refine ⟨le_antisymm (pair_le _ _) (le_of_not_gt (h _ (pair_mem _ _))),fun b => ?_⟩
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨_,hj,he,_⟩ := mem_filter.mp hj
  exact h j he hj

theorem last_spec {i : Fin n} (hi : Last z i) (b : Bool) :
    freq z (perm z i) b = through z (perm z i) b := by
  unfold freq through
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨fun h => ⟨le_of_not_gt fun e => ?_,h⟩,fun h => h.2⟩
  have hs := hi _ ((later_key z (i:=i) h.1).mp e)
  have hk : here z ((perm z).symm j) = here z i := by
    rw [here,Equiv.apply_symm_apply]
    exact h.1
  exact hs.ne hk.symm

theorem next_spec {i j : Fin n} (h : i.val+1 = j.val) (he : here z i = here z j) (b : Bool) :
    before z (perm z j) b = through z (perm z i) b := by
  unfold before through
  have he' : (z (perm z i)).1 = (z (perm z j)).1 := he
  rw [he']
  congr 1
  ext u
  simp only [mem_filter,mem_univ,true_and]
  by_cases hu : (z u).1 = (z (perm z j)).1
  · have h₁ := earlier_key z (i:=j) hu
    have h₂ := later_key z (i:=i) (hu.trans he'.symm)
    have h₃ : u < perm z j ↔ u ≤ perm z i := by
      rw [h₁,← not_lt,h₂]
      omega
    rw [h₃]
  · simp [hu]

theorem restart {i j : Fin n} (h : i.val+1 = j.val) (he : here z i < here z j) :
    Last z i ∧ First z j :=
  ⟨fun _ hu => he.trans_le (sorted z (by omega)),fun _ hu => (sorted z (by omega)).trans_lt he⟩

theorem piece {i j : Fin n} (h : i.val+1 = j.val) :
    pair z (perm z j) =
      (if here z i < here z j then perm z j else pair z (perm z i)) ∧
    (∀ b, before z (perm z j) b =
      (if here z i < here z j then 0 else through z (perm z i) b)) ∧
    ∀ b, freq z (perm z i) b =
      (if here z i < here z j then through z (perm z i) b else freq z (perm z j) b) := by
  rcases (sorted z (show i ≤ j by omega)).eq_or_lt with he|he
  · have he' : (z (perm z i)).1 = (z (perm z j)).1 := he
    simp only [if_neg he.not_lt]
    refine ⟨(pair_eq_iff z _ _).mpr he'.symm,next_spec z h he,fun b => ?_⟩
    unfold freq
    rw [he']
  · obtain ⟨ht,hs⟩ := restart z h he
    simp only [if_pos he]
    exact ⟨(first_spec z hs).1,(first_spec z hs).2,last_spec z ht⟩

end FourierSchur.QueryScan

end
end

-- Tensor Reframe
section

/-! # Moving the scattered letters and their labels to neighboring registers -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorReframe
open Model NandCompiler BitCircuit RoutingCircuit TensorBundle
variable {A : Type} [Encoding A] {l a : ℕ}

def price (A : Type) [Encoding A] (l a : ℕ) :=
  3*(width ((A × Data l a) × RowWord l a) + width (A × TensorStable.Pair l a))

theorem exchange (A : Type) [Encoding A] (l a : ℕ) :
    Reach (fun p : (A × Data l a) × RowWord l a => ket (code p))
      (fun p => ket (code (p.1.1,p.2,p.1.2))) (price A l a) := by
  let x := fun p : (A × Data l a) × RowWord l a => p
  let y := fun p : (A × Data l a) × RowWord l a => (p.1.1,p.2,p.1.2)
  have h := From.self x
  have k := From.self y
  have u : From x y 0 := h.fst.fst.pair (h.snd.pair h.fst.snd)
  have v : From y x 0 := (k.fst.pair k.snd.snd).pair k.snd.fst
  exact (Reach.of_from u v).mono (by simp only [zero_add,Nat.mul_zero]; exact le_rfl)

theorem hold {U V W : Type} [Encoding U] [Encoding V]
    {x : W → U} {y : W → V} {C : ℕ}
    (z : W → A) (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) C) :
    Reach (fun i => ket (code (z i,x i))) (fun i => ket (code (z i,y i))) C := by
  have r := h.left (fun i => code (z i))
  simp only [ShuffleLift.slot_ket,GridFlagAux.pack_turn] at r
  simp only [GridFlagAux.code_pair]
  exact r

theorem stable (A : Type) [Encoding A] (l a : ℕ) :
    Reach (fun p : (A × Data l a) × RowWord l a => ket (code p))
      (fun p => ket (code (p.1.1,TensorStable.undo (p.2,p.1.2)))) (price A l a+TensorStable.cost l a) := by
  apply (exchange A l a).trans
  let x := fun p : (A × Data l a) × RowWord l a => (p.2,p.1.2)
  exact hold (x:=x) (y:=fun p => TensorStable.undo (x p)) (fun p => p.1.1)
    ((TensorStable.inverse l a).reindex x)

end FourierSchur.TensorReframe

end
end

-- Schur Rewrite
section

/-! # Lemma 3.3. Save the shape and tableau and substitute row reading -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.SchurRewrite
open BitCircuit NandCompiler
open TensorCall (key rowLabel header major)
open SchurTrim (Label out records)
open GateBounds (bits)
variable {l a : ℕ} [NeZero l] [NeZero a]

theorem rows (x : Label l a) : first (out x) = LabelConversion.Packed.mk (major (key x)) := by
  apply congrArg LabelConversion.Packed.mk
  funext i
  change (records x i).1 = major (key x) i
  by_cases hi : i.val < x.1.val
  · have hk : i.val < (key x).1.val := hi
    rw [records,dif_pos hi,major,dif_pos hk]
    rfl
  · have hk : ¬ i.val < (key x).1.val := hi
    rw [records,dif_neg hi,major,dif_neg hk]

theorem field_eq (x : Label l a) : save (out x) = (header (key x),out (rowLabel x)) := by
  rw [save,rows]
  rfl

theorem bits_eq (x : Label l a) :
    code (save (out x)) = join (code (header (key x))) (code (out (rowLabel x))) := by
  rw [field_eq,GridFlagAux.code_pair]
  rfl

theorem substitute (l a : ℕ) [NeZero l] [NeZero a] :
    Reach (fun x : Label l a => ket (code (out x)))
      (fun x => ket (join (code (header (key x))) (code (out (rowLabel x)))))
      (100*l*(bits (l+1) + bits a)) := by
  have h := (rearrange l a).reindex out
  simp only [bits_eq] at h
  exact h

theorem restore (l a : ℕ) [NeZero l] [NeZero a] :
    Reach (fun x : Label l a => ket (join (code (header (key x))) (code (out (rowLabel x)))))
      (fun x => ket (code (out x)))
      (100*l*(bits (l+1) + bits a)) :=
  (substitute l a).symm

end FourierSchur.SchurRewrite

end
end

-- Tensor Call Blocks
section

/-! # Section 8. Orthogonal branches indexed by the saved tableau -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open Tableaux
open SchurFront (VariableInput)
open scoped Classical

variable {l a : ℕ}

theorem header_injective [NeZero l] : Function.Injective (@header l _) := by
  rintro ⟨k,s,P⟩ ⟨j,t,Q⟩ h
  have hk : k = j := congrArg Prod.fst h
  subst j
  have hm (i : Fin k.val) : (SchurCode.rowMajor s i).val = (SchurCode.rowMajor t i).val := by
    have he := congrArg (fun z : Header l =>
      z.2.1.data (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)) h
    simp only [header,major,Fin.val_castLE,dif_pos i.isLt,Fin.eta] at he
    exact SchurTrim.keep_inj _ he
  have hs : s = t := by
    apply Subtype.ext
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := (SchurCode.rowMajor s).surjective ⟨p,hp⟩
      have he := hm i
      rw [hi] at he
      exact (show p = (SchurCode.rowMajor t i).val from he).symm ▸
        (SchurCode.rowMajor t i).property
    · intro hp
      obtain ⟨i,hi⟩ := (SchurCode.rowMajor t).surjective ⟨p,hp⟩
      have he := hm i
      rw [hi] at he
      exact (show (SchurCode.rowMajor s i).val = p from he) ▸
        (SchurCode.rowMajor s i).property
  subst t
  have hp : P.val.symm = Q.val.symm := by
    apply Equiv.ext
    intro i
    have he := congrArg (fun z : Header l =>
      z.2.2.data (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)) h
    simp only [header,positions,Fin.val_castLE,dif_pos i.isLt,Fin.eta] at he
    exact Subtype.ext (SchurTrim.keep_inj _ he)
  have he : P = Q := Subtype.ext (by simpa using congrArg Equiv.symm hp)
  rw [he]

theorem block_mass (x : VariableInput l a) (k : Fin (l+1)) :
    (∑ s : Shape k.val, ∑ P : SYT s, ∑ y, ‖block x ⟨k,s,P⟩ y‖^2) =
      ∑ y, ‖x.val k y‖^2 := by
  apply Complex.ofReal_injective
  simpa only [block,Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
    using Bypass.isometry (x.val k) (x.val k)

theorem block_norm (x : VariableInput l a) :
    (∑ r : Key l, ∑ y, ‖block x r y‖^2) = 1 := by
  rw [← x.property,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma]
  exact block_mass x k

theorem block_height (x : VariableInput l a) (r : Key l) (h : block x r ≠ 0) :
    height r.2.1 ≤ a := by
  by_contra hbad
  have : IsEmpty (SSYT r.2.1 a) := ⟨fun G => hbad (height_le G)⟩
  have hzero : ∑ y, ‖block x r y‖^2 = 0 := by
    apply Complex.ofReal_injective
    simpa only [block,Coset.ip,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow,
      Finset.univ_eq_empty,Finset.sum_empty,Complex.ofReal_zero]
      using Bypass.block_inner (x.val r.1) (x.val r.1) r.2.2
  refine h (funext fun y => ?_)
  have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖block x r y‖)).mp
    hzero y (Finset.mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)

theorem block_action (x y : VariableInput l a) (U : Matrix (Fin a) (Fin a) ℂ)
    (hu : ∀ k, y.val k = SlotBlocks.tensor k.val U (x.val k)) (r : Key l) :
    SlotBlocks.tensor r.1.val U (block x r) = block y r := by
  rw [block,block,hu]
  exact Bypass.action _ _ _

theorem row_at (ha : 2 ≤ a) (r : Key l) (hr : height r.2.1 ≤ a) (i : Fin l)
    (hi : i.val < r.1.val) :
    (rows ha r i).val = (row (SchurCode.rowMajor r.2.1 ⟨i,hi⟩)).val := by
  have hj : (row (SchurCode.rowMajor r.2.1 ⟨i,hi⟩)).val < a :=
    Nat.lt_of_succ_le ((Finset.le_sup (f := fun p => p.1.val + 1)
      (SchurCode.rowMajor r.2.1 ⟨i,hi⟩).property).trans hr)
  simp only [rows,dif_pos hi,dif_pos hj]

theorem row_unused (ha : 2 ≤ a) (r : Key l) (i : Fin l) (hi : r.1.val ≤ i.val) :
    (rows ha r i).val = 0 := by
  rw [rows,dif_neg (not_lt.mpr hi)]

theorem rows_mono (ha : 2 ≤ a) (r : Key l) (hr : height r.2.1 ≤ a) (i j : Fin l)
    (hij : i ≤ j) (hj : j.val < r.1.val) :
    rows ha r i ≤ rows ha r j := by
  have hi : i.val < r.1.val := lt_of_le_of_lt hij hj
  rw [Fin.le_def,row_at ha r hr i hi,row_at ha r hr j hj]
  have he := (SchurCode.rowMajor_order r.2.1).monotone
    (show (⟨i.val,hi⟩ : Fin r.1.val) ≤ ⟨j.val,hj⟩ from hij)
  exact Prod.Lex.monotone_fst _ _ he

theorem block_fixed (x : VariableInput l a) (r : Key l) (ha : 2 ≤ a)
    (i j : Fin r.1.val) (h : i.val + 1 = j.val)
    (he : rows ha r (Fin.castLE (fits r) i) = rows ha r (Fin.castLE (fits r) j)) :
    SlotBlocks.slots (Equiv.swap i j) (block x r) = block x r := by
  by_cases hz : block x r = 0
  · rw [hz]; rfl
  have hh := block_height x r hz
  have hh' := congrArg Fin.val he
  rw [row_at ha r hh _ i.isLt,row_at ha r hh _ j.isLt] at hh'
  exact Bypass.row_fixed _ _ _ _ h (Fin.ext hh')

end FourierSchur.TensorCall

end
end

-- Tensor Call Rows
section

/-! # Section 8. Extracting the row identifier stream from the saved shape -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open BitCircuit RoutingCircuit GateBounds
open Tableaux (Word)
open SchurTrim (clip)
variable {l a : ℕ} [NeZero l]

theorem major_row [NeZero a] (ha : 2 ≤ a) (r : Key l) (i : Fin l) :
    clip a l (Fin.castLE (Nat.le_add_left l a) (major r i).1) = rows ha r i := by
  by_cases hi : i.val < r.1.val
  · simp only [major,rows,dif_pos hi,SchurTrim.keep,clip,Fin.val_castLE]
    split <;> rfl
  · simp only [major,rows,dif_neg hi,clip,Fin.val_castLE,Fin.val_zero,
      dif_pos (by omega : 0 < a)]

theorem rows_from (ha : 2 ≤ a) :
    From (@header l _) (rows ha) (l*(9*bits (a+l)+9)) := by
  let : NeZero a := ⟨by omega⟩
  have h := ((From.self (@header l _)).snd.fst).map (LabelConversion.unpack_cost_zero _ _)
  apply From.tab
  intro i
  have hw := (h.get i).fst.map (SchurTrim.widen (Nat.le_add_left l a))
  have hr := hw.map (SchurTrim.clip_cost (d:=a) (n:=l))
  obtain ⟨f,hf,hg⟩ := hr
  refine ⟨f,hf.mono (by omega),fun r => (hg r).trans (major_row ha r i)⟩

omit [NeZero l] in
theorem word_unused (ha : 2 ≤ a) (r : Key l) (x : Word r.1.val a) (i : Fin l)
    (hi : r.1.val ≤ i.val) : (word ha r x i).val = 0 := by
  rw [word,SchurFront.zeroWord,dif_neg (not_lt.mpr hi)]

omit [NeZero l] in
theorem word_at (ha : 2 ≤ a) (r : Key l) (x : Word r.1.val a) (i : Fin l)
    (hi : i.val < r.1.val) : word ha r x i = x ⟨i.val,hi⟩ := by
  rw [word,SchurFront.zeroWord,dif_pos hi]

end FourierSchur.TensorCall

end
end

-- Shuffle Recovery
section

/-! # Lemma 4.4. Prefix the inverse of a retained-row preparation by sorting -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode FourierSchur.NandCompiler
open FourierSchur.ShuffleCopy FourierSchur.ShuffleRow FourierSchur.ShuffleControl
open FourierSchur.ShuffleSorted (rowBits sortNodes)
namespace FourierSchur.ShuffleRecovery

variable {k d u r : ℕ}

def missing (u r : ℕ) (μ : Contents k d) : Space (wires k d u r) :=
  amp (Orbit μ) • ∑ x : Orbit μ, ket (join (zeros (n k d)) (rowBits u r x.val))

theorem recovery (hd : 2 ≤ d) {δ : ℝ} (C : Circuit (wires k d u r)) (hC : Retained C δ) :
    ∃ t, t ≤ 16*sortNodes k d ∧ ∃ D : Circuit (wires k d u r+t),
      D.length ≤ 192*sortNodes k d+n k d+C.length ∧
        ∀ ψ : Row k d,
          let v := clean _ t (∑ μ, ψ μ • missing u r μ)
          let z := clean _ t (∑ μ, ψ μ • blank u r μ)
          ‖run D v - z‖ ≤ δ * ‖ψ‖ ∧ ‖run (dagger D) z - v‖ ≤ δ * ‖ψ‖ := by
  obtain ⟨t,ht,c,hc,h⟩ := ShuffleSorted.recover k d u r hd
  refine ⟨t,ht,c ++ inject t (dagger C),?_,?_⟩
  · rw [List.length_append,ShuffleCopy.length,dagger_cost]
    exact Nat.add_le_add_right hc _
  intro ψ v z
  have he : run c v = clean _ t (∑ μ, ψ μ • saved u r μ) := by
    simp only [v,missing,map_sum,map_smul,clean_ket,h,saved]
    rfl
  have h' : Error (c ++ inject t (dagger C)) v z (δ * ‖ψ‖) := by
    unfold Error
    rw [run_append,he]
    exact ((hC ψ).reverse.lift t)
  exact ⟨h',h'.reverse⟩

theorem overhead (k d : ℕ) : 192*sortNodes k d ≤ 100000*sortCost k d := by
  unfold sortNodes
  split
  · rw [mul_zero]
    exact Nat.zero_le _
  · rename_i hk
    have hl : 0 < k := by omega
    have hs : 0 < sortCost k d := by unfold sortCost; positivity
    omega

end FourierSchur.ShuffleRecovery

end
end

-- Small Probability Pair
section

/-! # A.7. Pairing the contents to keep each quotient between zero and one -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallProbability
open Finset Tableaux SmallFourier SmallCorner SmallCornersBits
open scoped Classical
variable {k : ℕ} {s : Shape k}

theorem skip_val (i : Up s) (j : Down s) :
    (skip (up s i) (down s j)).val =
      if (down s j).val < (up s i).val then (down s j).val else (down s j).val+1 := by
  have h := (down_range s (down s j)).mp ⟨j,rfl⟩
  have hm := count_lt s
  have hd : (down s j).val+1 < cap k := by omega
  rw [skip]
  split
  · rw [if_pos ‹_›]
  · rw [if_neg ‹_›]

theorem has_mate (i : Up s) (j : Down s) :
    skip (up s i) (down s j) ∈ Set.range (up s) := by
  rw [up_range,skip_val]
  have h := (down_range s (down s j)).mp ⟨j,rfl⟩
  split <;> omega

def mate (i : Up s) (j : Down s) : Up s := (has_mate i j).choose

theorem mate_pos (i : Up s) (j : Down s) :
    up s (mate i j) = skip (up s i) (down s j) := (has_mate i j).choose_spec

theorem mate_ne (i : Up s) (j : Down s) : mate i j ≠ i := by
  intro h
  have he := congrArg (fun u => (up s u).val) h
  rw [mate_pos,skip_val] at he
  split at he <;> omega

theorem mate_injective (i : Up s) : Function.Injective (mate i) := by
  intro j t h
  have he := congrArg (fun u => (up s u).val) h
  rw [mate_pos,mate_pos,skip_val,skip_val] at he
  apply (down s).injective
  apply Fin.ext
  split_ifs at he <;> omega

theorem mate_image (i : Up s) : univ.image (mate i) = univ.erase i := by
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact mem_erase.mpr ⟨mate_ne i j,mem_univ _⟩
  · rw [card_image_of_injective _ (mate_injective i),card_erase_of_mem (mem_univ i),
      card_univ,card_univ,SmallCorner.card,Nat.add_sub_cancel]

def ratio (i : Up s) (j : Down s) := (x i - y j) / (x i - x (mate i j))

theorem ratio_range (i : Up s) (j : Down s) : 0 ≤ ratio i j ∧ ratio i j ≤ 1 := by
  have he := congrArg Fin.val (mate_pos i j)
  rw [skip_val] at he
  unfold ratio
  by_cases h : (down s j).val < (up s i).val
  · rw [if_pos h] at he
    have h₁ := right_order i j h
    have h₂ := left_order (mate i j) j (Fin.le_def.mpr he.le)
    have hm := sub_neg.mpr (lt_trans h₁ h₂)
    exact ⟨div_nonneg_of_nonpos (sub_neg.mpr h₁).le hm.le,
      (div_le_iff_of_neg hm).mpr (by linarith)⟩
  · rw [if_neg h] at he
    have h₁ := left_order i j (Fin.le_def.mpr (le_of_not_gt h))
    have h₂ := right_order (mate i j) j (Fin.lt_def.mpr (by omega))
    have hm := sub_pos.mpr (lt_trans h₂ h₁)
    exact ⟨div_nonneg (sub_pos.mpr h₁).le hm.le,
      (div_le_iff₀ hm).mpr (by linarith)⟩

def model (i : Up s) (j : Fin (cap k)) : ℝ :=
  if h : j ∈ Set.range (down s) then ratio i h.choose else 1

theorem model_at (i : Up s) (j : Down s) : model i (down s j) = ratio i j := by
  have h : down s j ∈ Set.range (down s) := ⟨j,rfl⟩
  rw [model,dif_pos h,(down s).injective h.choose_spec]

theorem model_else (i : Up s) (j : Fin (cap k)) (h : j ∉ Set.range (down s)) :
    model i j = 1 := by
  rw [model,dif_neg h]

theorem paired (i : Up s) : ∏ j, model i j = probability s i.val := by
  have he : ∏ j, ratio i j = ∏ j, model i j :=
    Fintype.prod_of_injective (down s) (down s).injective (ratio i) (model i)
      (model_else i) (fun j => (model_at i j).symm)
  rw [← he,SmallDimension.probability_eq]
  unfold ratio
  rw [prod_div_distrib,← mate_image i,prod_image (mate_injective i).injOn]

end FourierSchur.SmallProbability

end
end

-- Tensor Rows Cost
section

/-! Section 8. Size bounds uniform in the active Schur length. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit

variable {l m w a : ℕ}

def forward (l m w : ℕ) := l*addressCost l w + ((l+1)*2+2+joinNodes w w (l+1) m) + m*diffCost w
def backward (l m w a : ℕ) :=
  (2+m*(6*w+2)) + ((m+1)*2+2+joinNodes w w (m+1) l) + l*trimPrice a

abbrev D (m : ℕ) := digits m+1

theorem digits_le (hl : l ≤ m) : digits l ≤ D m :=
  (Nat.clog_le_of_le_pow (show l+1 ≤ 2^digits m from
    (Nat.succ_le_succ hl).trans (LabelConversion.fits m))).trans (Nat.le_succ _)

theorem bits_le (m : ℕ) : bits m ≤ D m := by
  apply Nat.clog_le_of_le_pow
  rw [D,pow_succ]
  have := LabelConversion.fits m
  omega

theorem power (m : ℕ) {i : ℕ} (h : i ≤ 6) : D m ^ i ≤ D m ^ 6 :=
  Nat.pow_le_pow_right (Nat.succ_pos _) h

theorem scalar (m : ℕ) : D m ≤ D m ^ 6 := by simpa using power m (i:=1) (by decide)

theorem cube (m : ℕ) : (bits m + 1)^3 ≤ 8*D m ^ 6 := by
  have h : bits m+1 ≤ 2*D m := by have := bits_le m; unfold D at *; omega
  exact (Nat.pow_le_pow_left h 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left 8 (power m (by decide)))

theorem square (m : ℕ) : (bits m + 1)^2 ≤ 4*D m ^ 6 := by
  have h : bits m+1 ≤ 2*D m := by have := bits_le m; unfold D at *; omega
  exact (Nat.pow_le_pow_left h 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left 4 (power m (by decide)))

theorem price_le (ha : a ≤ m) : trimPrice a ≤ 14*D m ^ 6 := by
  have h := digits_le ha
  unfold trimPrice
  linarith only [h,scalar m,Nat.mul_self_le_mul_self h,power m (i:=2) (by decide)]

theorem address_le (hl : l ≤ m) : addressCost l (bits m) ≤ 200*D m ^ 6 := by
  have h := digits_le hl
  have := bits_le m
  have := cube m
  have := square m
  have := scalar m
  unfold addressCost
  have : 1 ≤ D m := Nat.succ_pos _
  omega

theorem diff_le (m : ℕ) : diffCost (bits m) ≤ 200*D m ^ 6 := by
  have := cube m
  have := square m
  have := scalar m
  unfold diffCost
  have : 1 ≤ D m := Nat.succ_pos _
  omega

theorem join_le {p q : ℕ} (hp : 0 < p+q) (hq : p+q ≤ 3*m) :
    joinNodes (bits m) (bits m) p q ≤ 20000000*(m*D m^6) := by
  have hj : SortedJoin.nodes (bits m) (bits m) (p+q) ≤ SortedJoin.budget (bits m) (bits m) (p+q) := by
    have h := SortedJoin.budget_bound (bits m) (bits m) _ hp
    omega
  have hk : Nat.clog 2 (2*(p+q)) ≤ 3*D m := by
    refine (Nat.clog_le_of_le_pow (x:=2*(p+q)) (y:=digits m + 3) ?_).trans
      (by unfold D; omega)
    rw [pow_add]
    have := LabelConversion.fits m
    omega
  have hw : bits m + bits m + Nat.clog 2 (2*(p+q)) ≤ 5*D m := by have := bits_le m; omega
  have hb : SortedJoin.budget (bits m) (bits m) (p+q) ≤ 17550000*(m*D m^6) := by
    unfold SortedJoin.budget
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) hw)
      (Nat.pow_le_pow_left hk 2)).trans ?_
    convert! Nat.mul_le_mul_left 17550000 (Nat.mul_le_mul_left m (power m (i:=3) (by decide))) using 1
    ring
  have hm : m ≤ m*D m^6 := Nat.le_mul_of_pos_right _ (by unfold D; positivity)
  unfold joinNodes
  omega

theorem costs (hm : 0 < m) (hl : l ≤ m) (ha : a ≤ m) :
    forward l m (bits m) ≤ 1000000000000*m*D m^6 ∧
    2*backward l m (bits m) a ≤ 1000000000000*m*D m^6 := by
  have h₀ : m ≤ m * D m^6 := Nat.le_mul_of_pos_right _ (by unfold D; positivity)
  have h₁ := Nat.mul_le_mul hl (address_le hl)
  have h₂ := Nat.mul_le_mul_left m (diff_le m)
  have h₃ := Nat.mul_le_mul hl (price_le ha)
  have h₄ := Nat.mul_le_mul_left m ((bits_le m).trans (scalar m))
  have h₅ := join_le (p:=l+1) (q:=m) (m:=m) (by omega) (by omega)
  have h₆ := join_le (p:=m+1) (q:=l) (m:=m) (by omega) (by omega)
  unfold forward backward
  constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,hl,hm]

end FourierSchur.TensorRows

end
end

-- Tensor Rows Order
section

/-! Section 8. Stable sorting of all rows in one array. Its permutation
preserves both the active prefix and the rows of an ordered row stream. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open Finset LabelConversion

variable {l a : ℕ}

def perm (y : Source l a) := Tuple.sort (address y)

def sort (y : Source l a) : Source l a :=
  (y.1, y.2.1 ∘ perm y, y.2.2 ∘ perm y)

def Padded (y : Source l a) : Prop :=
  ∀ i : Fin l, y.1.val ≤ i.val → (y.2.1 i).val = 0 ∧ (y.2.2 i).val = 0

def Rows (y : Source l a) : Prop :=
  ∀ i j : Fin l, i ≤ j → j.val < y.1.val → y.2.1 i ≤ y.2.1 j

theorem active_le (y : Source l a) (i j : Fin l) (h : address y i ≤ address y j)
    (hj : j.val < y.1.val) : i.val < y.1.val := by
  by_contra hi
  rw [address,if_neg hi,address,if_pos hj] at h
  exact (Fin.castSucc_lt_last _).not_ge h

theorem stable (y : Source l a) (i j : Fin l) (h : i < j)
    (he : address y (perm y i) = address y (perm y j)) : perm y i < perm y j :=
  (Tuple.eq_sort_iff.mp (show perm y = Tuple.sort (address y) from rfl)).2 i j h he

theorem perm_active (y : Source l a) (i : Fin l) :
    (perm y i).val < y.1.val ↔ i.val < y.1.val := by
  let f := fun i : Fin l => decide (y.1.val ≤ i.val)
  have hf : Monotone (f ∘ Equiv.refl (Fin l)) := by
    intro i j hij
    change f i ≤ f j
    simp only [f,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hi => hi.trans hij
  have hg : Monotone (f ∘ perm y) := by
    intro i j hij
    simp only [Function.comp_apply,f,Bool.le_iff_imp,decide_eq_true_eq]
    exact fun hi => not_lt.mp (fun hj =>
      (active_le y _ _ (Tuple.monotone_sort (address y) hij) hj).not_ge hi)
  have e := congrFun (Tuple.unique_monotone hg hf) i
  change f (perm y i) = f i at e
  have h := Bool.eq_iff_iff.mp e
  simp only [f,decide_eq_true_eq] at h
  omega

theorem sort_valid (y : Source l a) (hy : Padded y) : Valid (sort y) := by
  constructor
  · intro i hi
    exact hy _ (not_lt.mp ((perm_active y i).not.mpr (not_lt.mpr hi)))
  intro i j hij hj
  have hi : i.val < y.1.val := (show i.val ≤ j.val from hij).trans_lt hj
  have hs : address y (perm y i) ≤ address y (perm y j) :=
    Tuple.monotone_sort (address y) hij
  rw [address,if_pos ((perm_active y i).mpr hi),address,if_pos ((perm_active y j).mpr hj)] at hs
  exact Fin.castSucc_le_castSucc_iff.mp hs

theorem slot_row {r r' j j' : Fin a} (h : slot r j ≤ slot r' j') : r ≤ r' := by
  change j.val+a*r.val ≤ j'.val+a*r'.val at h
  by_contra! he
  have hm := Nat.mul_le_mul_left a (show r'.val+1 ≤ r.val from he)
  rw [Nat.mul_succ] at hm
  omega

theorem sort_rows (y : Source l a) (hy : Padded y) (hr : Rows y) :
    (sort y).2.1 = y.2.1 := by
  let f := fun i : Fin l => if i.val < y.1.val then (y.2.1 i).val else a
  have hf : Monotone (f ∘ Equiv.refl (Fin l)) := by
    intro i j hij
    change f i ≤ f j
    unfold f
    by_cases hj : j.val < y.1.val
    · rw [if_pos ((show i.val ≤ j.val from hij).trans_lt hj),if_pos hj]
      exact hr i j hij hj
    · rw [if_neg hj]
      split <;> omega
  have hg : Monotone (f ∘ perm y) := by
    intro i j hij
    simp only [Function.comp_apply,f,perm_active]
    by_cases hj : j.val < y.1.val
    · rw [if_pos ((show i.val ≤ j.val from hij).trans_lt hj),if_pos hj]
      exact slot_row ((sort_valid y hy).2 i j hij hj)
    · rw [if_neg hj]
      split <;> omega
  funext i
  apply Fin.ext
  by_cases hi : i.val < y.1.val
  · have e := congrFun (Tuple.unique_monotone hg hf) i
    change f (perm y i) = f i at e
    change (y.2.1 (perm y i)).val = (y.2.1 i).val
    simpa only [f,perm_active,if_pos hi] using e
  exact ((sort_valid y hy).1 i (le_of_not_gt hi)).1.trans (hy i (le_of_not_gt hi)).1.symm

theorem sort_count (y : Source l a) (j r : Fin a) : count (sort y) j r = count y j r := by
  unfold count
  refine card_bij' (fun i _ => perm y i) (fun i _ => (perm y).symm i) ?_ ?_
    (fun _ _ => (perm y).symm_apply_apply _) (fun _ _ => (perm y).apply_symm_apply _)
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,(perm_active y _).mpr h.1,h.2⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,(perm_active y _).mp ?_,?_⟩
    · rw [Equiv.apply_symm_apply]
      exact h.1
    · simpa only [sort,Function.comp_apply,Equiv.apply_symm_apply] using h.2

theorem sort_counts (y : Source l a) : counts (sort y) = counts y := by
  funext j r
  rw [counts,counts,sort_count]

theorem sort_fixed (y : Source l a) (hy : Valid y) : sort y = y := by
  have h := Tuple.sort_eq_refl_iff_monotone.mpr (address_mono hy)
  simp only [sort,perm,h,Equiv.coe_refl,Function.comp_id]

end FourierSchur.TensorRows

end
end

-- Label Conversion Fields
section

/-!
# Lemma 4.5. Contents of the output fields

The alphabet is stored as R pairs (valid, letter), followed by the
R by R array of row lengths. The statements below read directly from
these registers and identify the occupied and padding conventions.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelConversion

open Tableaux Finset
variable {n d : ℕ}

theorem valid_level (t : Tableau n d) (k : Fin (min n d)) :
    ((output t).1.data k).1 = true ↔ k.val < (LabelRank.letters (symbols t)).card :=
  LabelRank.occupied (symbols t) k

theorem sorted_alphabet (t : Tableau n d) (k j : Fin (min n d)) (h : k < j)
    (hj : ((output t).1.data j).1 = true) :
    ((output t).1.data k).2 < ((output t).1.data j).2 :=
  LabelRank.strict_alphabet (symbols t) k j h hj

theorem alphabet_complete (t : Tableau n d) (i : Fin n) :
    let k := (actual t).level i
    ((output t).1.data k).1 = true ∧
      ((output t).1.data k).2.val = (raw t i).2.val :=
  LabelRank.alphabet_spec (symbols t) i

theorem alphabet_padding (t : Tableau n d) (k : Fin (min n d))
    (hk : ((output t).1.data k).1 = false) : (output t).1.data k = (false,0) := by
  apply LabelRank.alphabet_unused (symbols t) k
  exact le_of_not_gt fun h => Bool.false_ne_true (hk.symm.trans ((valid_level t k).mpr h))

theorem read_length (t : Tableau n d) (r k : Fin (min n d)) :
    ((output t).2.data (slot r k)).val = (actual t).length r k := by
  change ((actual t).grid (slot r k)).val = _
  rw [Layout.grid_slot, idx_val ((actual t).length_le r k)]

theorem active_shape (t : Tableau n d) (r k : Fin (min n d))
    (hk : ((output t).1.data k).1 = true) :
    ((output t).2.data (slot r k)).val =
      ((gt t.2 (((output t).1.data k).2.val + 1)).filter fun c => (row c).val = r.val).card := by
  exact (read_length t r k).trans (occupied_length t r k ((valid_level t k).mp hk))

theorem terminal_shape (t : Tableau n d) (r k : Fin (min n d))
    (hk : ((output t).1.data k).1 = false) :
    ((output t).2.data (slot r k)).val = #{c : Cell t.1 | (row c).val = r.val} := by
  rw [read_length]
  exact unused_level t r k (le_of_not_gt fun h =>
    Bool.false_ne_true (hk.symm.trans ((valid_level t k).mpr h)))

theorem empty_row (t : Tableau n d) (r k : Fin (min n d)) (hr : height t.1 ≤ r.val) :
    ((output t).2.data (slot r k)).val = 0 :=
  (read_length t r k).trans (unused_row t r k hr)

end FourierSchur.LabelConversion

end
end

-- Label Conversion Physical
section

/-!
# Lemma 4.5. Reversible physical interconversion

A single clean Clifford+T circuit and its adjoint work on arbitrary
superpositions. The gate and scratch bounds are explicit. The second
statement includes the unchanged standard tableau block of the full
Schur transform.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit PhysicalRouting

variable {n d : ℕ}

theorem rows_bound (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Layout.forwardNodes n (min n d) + Layout.backwardNodes n (min n d) ≤
      121000000 * work n d := by
  let r := min n d
  let a := digits n
  have hr : r ≤ n := min_le_left _ _
  have ha : 1 ≤ a := dig_pos hn
  have hb : r*r+n ≤ work n d := work_base hn hd
  have h₁ := join_bound (u := a+a) (v := a) (m := r+n+r*r) hn hd
    (by omega) (by change _ ≤ 2*(r*r+n); omega) (by change _ ≤ 3*a; omega)
  have h₂ := join_bound (u := a) (v := a) (m := r*r+n) hn hd
    (by omega) (by change _ ≤ 2*(r*r+n); omega) (by change _ ≤ 3*a; omega)
  have s₁ := work_linear (m := r+n) (p := 6*a+4) (c := 10) hn hd
    (by change _ ≤ 2*(r*r+n); omega) (by change _ ≤ 10*a; omega)
  have s₂ := work_linear (m := r) (p := 6*a+2) (c := 8) hn hd
    (by change _ ≤ 2*(r*r+n); omega) (by change _ ≤ 8*a; omega)
  have s₃ := work_linear (m := r*r) (p := 6*a+4) (c := 10) hn hd
    (by change _ ≤ 2*(r*r+n); omega) (by change _ ≤ 10*a; omega)
  have s₄ := work_linear (m := n) (p := 20*a+17) (c := 37) hn hd
    (by change _ ≤ 2*(r*r+n); omega) (by change _ ≤ 37*a; omega)
  change Layout.forwardNodes n r + Layout.backwardNodes n r ≤ _
  unfold Layout.forwardNodes Layout.backwardNodes Layout.traceNodes Layout.scatterNodes joinNodes
  unfold r a at *
  omega

theorem conversion_nodes (hn : 2 ≤ n) (hd : 2 ≤ d) :
    toGT n d + fromGT n d ≤ 722000000 * work n d := by
  have h₁ := rows_bound hn hd
  have h₂ := rank_bound hn hd
  have h₃ := split_bound hn hd
  unfold toGT fromGT
  omega

abbrev Cells (n d : ℕ) := Packed n (Record n d)
abbrev Standard (n : ℕ) := Packed n (Fin n × Fin n)

theorem input_width (n d : ℕ) :
    width (Cells n d) = n*(Nat.clog 2 n+Nat.clog 2 n+Nat.clog 2 d) := rfl

theorem output_width (n d : ℕ) :
    width (GT n d) = min n d*(1+Nat.clog 2 d) + min n d*min n d*digits n := by
  unfold GT AlphabetEntry Index
  rw [width_product,packed_width,packed_width,width_product,SortedJoin.width_word,
    SortedJoin.width_word]
  rfl

theorem wire_bound (hn : 2 ≤ n) (hd : 2 ≤ d) :
    width (Cells n d) + width (GT n d) + 2*width (Standard n) ≤ 20*work n d := by
  have hs : width (Standard n) = n*(Nat.clog 2 n+Nat.clog 2 n) := rfl
  rw [input_width,output_width,hs]
  have hn' := work_base hn hd
  have hb := work_letters hn hd
  have hr := min_le_left n d
  have h₁ : n * Nat.clog 2 n ≤ 2*1*work n d :=
    work_linear hn hd (by omega) (by rw [one_mul]; exact Nat.clog_mono_right _ (by omega))
  have h₂ : min n d * min n d * digits n ≤ 2*1*work n d :=
    work_linear hn hd (by omega) (by rw [one_mul])
  have h₃ := Nat.mul_le_mul_right (Nat.clog 2 d) hr
  simp only [mul_add,mul_one]
  omega

theorem physical_budget (hn : 2 ≤ n) (hd : 2 ≤ d) :
    192*(toGT n d+fromGT n d) +
      width (Cells n d × Standard n) + width (GT n d × Standard n) ≤ budget n d := by
  have hw := wire_bound hn hd
  have hg := conversion_nodes hn hd
  rw [width_product,width_product,budget]
  omega

/-- Lemma 4.5 on just the semistandard tableau. -/
theorem physical (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reversible (@cellInput n d) (@output n d) (budget n d) := by
  refine realize (forward n d hn hd) (backward n d hn hd) _ ?_
  have hb := physical_budget hn hd
  rw [width_product,width_product] at hb
  change 192*(toGT n d+fromGT n d) + width (Cells n d) + width (GT n d) ≤ budget n d
  omega

/-- Lemma 4.5 with the standard tableau block retained. -/
theorem full_physical (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reversible (@fullInput n d) (@fullOutput n d) (budget n d) := by
  exact realize (full_forward n d hn hd) (full_backward n d hn hd) _ (physical_budget hn hd)

theorem polylog (hn : 2 ≤ n) (d : ℕ) :
    budget n d ≤ 16000000000000 *
      ((min n d)^2 + n*Nat.clog 2 d) * (Nat.clog 2 n)^4 := by
  have h : digits n ≤ 2*Nat.clog 2 n := by
    have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
    refine le_trans (b := Nat.clog 2 n + 1) (Nat.clog_le_of_le_pow ?_) (by omega)
    rw [pow_succ]
    have hs := Nat.le_pow_clog (by decide : 1 < 2) n
    omega
  unfold budget work
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4))).trans ?_
  exact le_of_eq (by ring)

open Model

/-- The physical circuit on the exact input bits of §2.1, with its
adjoint on the occupied-level encoding. Workspace is clean on both ends. -/
theorem schur_circuit (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ u, u ≤ budget n d ∧
      ∃ c : Circuit (SchurCode.wires n d + width (GT n d × Standard n) + u),
      c.length ≤ budget n d ∧ (dagger c).length ≤ budget n d ∧
      ∀ (ι : Type) [Fintype ι] (x : ι → Tableaux.SchurLabel n d) (v : ι → ℂ),
        let src := ∑ i, v i • before (SchurCode.output (x i)) (width (GT n d × Standard n)) u
        let dst := ∑ i, v i • after (code (fullOutput (x i))) (SchurCode.wires n d) u
        run c src = dst ∧ run (dagger c) dst = src := by
  obtain ⟨u,hu,c,hc,hdg,h⟩ := full_physical n d hn hd
  refine ⟨u,hu,c,hc,hdg,?_⟩
  intro ι _ x v
  have h' := h ι x v
  simp only [full_input_bits] at h'
  exact h'

end FourierSchur.LabelConversion

end
end

-- Small Valid Cost
section

/-! A.7. Chunk sizes keep the validator's work linear up to an additive
polynomial in the bit length. No sorting network for all k keys is stored. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
namespace FourierSchur.SmallValid
open SmallBatch SparseLookup
variable {k r m : ℕ}

theorem chunk_bound (k m : ℕ) :
    flagPrice k m ≤ 200000000 * (blocks k * m) := by
  unfold flagPrice lookupPrice rate blocks
  rw [depth_eq]
  let w := bits k
  have h : w+1 ≤ (w+1)^3 := Nat.le_self_pow (by decide) _
  have ht : (w+w+1)^3 ≤ 8*(w+1)^3 := by
    have := Nat.pow_le_pow_left (show w+w+1 ≤ 2*(w+1) by omega) 3
    rwa [mul_pow] at this
  dsimp [w] at *
  linarith only [Nat.mul_le_mul_left m h,Nat.mul_le_mul_left m ht,
    Nat.zero_le ((bits k + 1)^3 * m)]

theorem chunks_space (k : ℕ) :
    scratch k (blocks k) (spanSize k) ≤ 4000000000 * (k + blocks k) := by
  let r := blocks k
  let m := spanSize k
  have h := total k
  have hr := blocks_pos k
  have hm : m ≤ r*m := Nat.le_mul_of_pos_left _ hr
  have ha := chunk_bound k m
  unfold scratch work
  dsimp [r,m] at *
  linarith

theorem chunks_cost (k : ℕ) :
    gates k (blocks k) (spanSize k) ≤
      2000000000000 * blocks k ^ 2 * (k + blocks k) := by
  let r := blocks k
  let m := spanSize k
  have hr : 1 ≤ r := blocks_pos k
  have hs : 1 ≤ k+r := by omega
  have hm : m ≤ r*m := Nat.le_mul_of_pos_left _ hr
  have ht : r*m ≤ k+r := total k
  have he : m*(r+3)+2 ≤ 6*(k+r) := by linarith
  have h₀ : 192 * flagPrice k m + m ≤ 39000000000 * (k+r) := by
    linarith [chunk_bound k m]
  have h₁ : r ≤ r^2 := Nat.le_self_pow (by decide) _
  have h₂ : r ≤ r^2*(k+r) := h₁.trans (Nat.le_mul_of_pos_right _ hs)
  have h₃ : r*(k+r) ≤ r^2*(k+r) := Nat.mul_le_mul_right _ h₁
  have h₄ := Nat.mul_le_mul_left (r^2) h₀
  have h₅ := Nat.mul_le_mul_left r he
  change gates k r m ≤ 2000000000000*r^2*(k+r)
  unfold gates cost
  linarith only [hr,h₂,h₃,h₄,h₅]

theorem circuit (hk : 0 < k) :
    ∃ t G, t ≤ 4000000000 * (k + blocks k) ∧
      G ≤ 2000000000000 * blocks k ^ 2 * (k + blocks k) ∧
      Realizes (accepted (k:=k)) t G :=
  ⟨_,_,chunks_space k,chunks_cost k,
    validate (chunks hk) (covering hk) (span_pos k) (span_le hk)⟩

end FourierSchur.SmallValid

end
end

-- Small Rows Cost
section

/-! A.7. A sort is run separately for each pair of chunks. Only one
word per query survives to the final maximum computation. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallRows
open BitCircuit RoutingCircuit RoutingRecord SparseLookup Finset
open SmallValid (chunks blocks spanSize)
open scoped Classical
variable {w k r m n : ℕ}

def maxPrice (w : ℕ) := 4*w+5+w*3

theorem max_cost (w : ℕ) : HasCost (fun z : Word w × Word w => max z.1 z.2)
    (maxPrice w) := by
  let a := fun z : Word w × Word w => z
  have h := (From.self a).fst.max (From.self a).snd (Fisher.word_lt w)
  rw [SortedJoin.width_word] at h
  obtain ⟨f,hf,he⟩ := h
  exact (show f = _ from funext he) ▸ hf

theorem max_all (w r n : ℕ) (i : Fin n) (s : Finset (Fin r)) :
    HasCost (fun x : Fin r → Arr w n => s.sup (fun a => x a i)) (2+s.card*maxPrice w) := by
  induction s using Finset.induction_on with
  | empty => simpa using HasCost.const (Fin r → Arr w n) (⊥ : Word w)
  | @insert a s ha ih =>
    have h := ((HasCost.id (Fin r → Arr w n)).get a).get i
    have u := (max_cost w).comp (h.pair ih)
    rw [Nat.zero_add,show 2 + s.card * maxPrice w + maxPrice w =
      2 + (s.card+1)*maxPrice w by ring] at u
    simp only [Finset.sup_insert,card_insert_of_notMem ha]
    exact u

theorem aggregate_cost (r w n : ℕ) : HasCost (@aggregate w n r) (n*(2+r*maxPrice w)) := by
  have h := HasCost.tabulate (fun i => max_all w r n i univ)
  rw [card_univ,Fintype.card_fin,Fintype.card_fin] at h
  exact h

def answerPrice (w m n : ℕ) := (m+n)*rate w + n*(2+w*3)

theorem answer_cost (w m n : ℕ) (hn : 0 < n) (hs : m+n ≤ 8*2^w) :
    HasCost (fun z : Table w m × Arr w n => answer z.1 z.2) (answerPrice w m n) := by
  have h (i : Fin n) :=
    let a := (HasCost.id (Fin n → Bool × Word w)).get i
    (select (Word w)).comp (((HasCost.fst _ _).comp a).pair
      (((HasCost.snd _ _).comp a).pair (HasCost.const _ (0 : Word w))))
  have H := HasCost.tabulate h
  simp only [SortedJoin.width_word,Nat.zero_add,Fintype.card_fin] at H
  exact H.comp (SmallValid.fetch_cost w m n hn hs)

end FourierSchur.SmallRows

end
end

-- Small Rows Rank
section

/-! A.7. Counting previous strict row-length drops yields precisely the
ordered removable-corner address used by the interlacing formula. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallRows
open Tableaux SmallCorner SmallCornersBits Finset
open AlphabetRestriction (lengths)
open SmallDimension (corners)
open scoped Classical
variable {k : ℕ}

def prior (s : Shape k) (i : ℕ) := (corners s).filter (fun j => j.val < i)

theorem prior_le (s : Shape k) (i : ℕ) : (prior s i).card ≤ k :=
  card_le_univ _ |>.trans (Fintype.card_fin k).le

theorem prior_initial (s : Shape k) : (prior s 0).card = 0 := by simp [prior]

theorem prior_step (s : Shape k) (i : Fin k) :
    (prior s (i.val+1)).card = (prior s i.val).card +
      if lengths s (i.val+1) < lengths s i.val then 1 else 0 := by
  by_cases h : lengths s (i.val+1) < lengths s i.val
  · have e : prior s (i.val+1) = insert i (prior s i.val) := by
      ext j
      by_cases hj : j = i
      · simp [hj,prior,corners,h]
      · have : j.val < i.val+1 ↔ j.val < i.val := by omega
        simp only [prior,mem_filter,mem_insert,hj,false_or,this]
    rw [e,card_insert_of_notMem (by simp [prior]),if_pos h]
  · have e : prior s (i.val+1) = prior s i.val := by
      ext j
      by_cases hj : j = i
      · simp [hj,prior,corners,h]
      · have : j.val < i.val+1 ↔ j.val < i.val := by omega
        simp only [prior,mem_filter,this]
    rw [e,if_neg h,Nat.add_zero]

theorem prior_addr (s : Shape k) (j : Down s) :
    (prior s j.val.val).card = (down s j).val := by
  let a := (ordered s).symm j
  have e : prior s j.val.val =
      (Finset.Iio a).image (fun i => (ordered s i).val) := by
    ext r
    constructor
    · intro hr
      obtain ⟨hc,hlt⟩ := mem_filter.mp hr
      let u : Down s := ⟨r,(mem_filter.mp hc).2⟩
      refine mem_image.mpr ⟨(ordered s).symm u,mem_Iio.mpr ?_,?_⟩
      · apply (ordered_strict s).lt_iff_lt.mp
        simp only [a,Equiv.apply_symm_apply]
        exact hlt
      · rw [Equiv.apply_symm_apply]
    · intro hr
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(ordered s l).property⟩,?_⟩
      have h := ordered_strict s (mem_Iio.mp hl)
      simp only [a,Equiv.apply_symm_apply] at h
      exact h
  rw [e,card_image_of_injective _ (ordered_strict s).injective,Fin.card_Iio]
  rfl

end FourierSchur.SmallRows

end
end

-- Fisher Uniform
section

/-!
# Lemma 4.3. Uniform orders by parallel insertion digits

The circuit accepts arbitrary superpositions of contiguous-list boundaries.
A known array of identity images is initialized from scratch. Relative
insertion distances are prepared coherently, then converted to absolute
permutation images by a clean reversal of the sparse decoder.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord (Word)
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.Model
open FourierSchur.UniformDigitCore
namespace FourierSchur.Fisher
open scoped InnerProductSpace Classical

variable {w m u : ℕ}

/-- The target is precisely the tensor of uniform list orders, with local
positions represented by their absolute addresses. -/
theorem target_lists (m u : ℕ) (s : Labels w) :
    target m u s =
      (∏ r, ((Real.sqrt (listSize s.val r).factorial : ℂ))⁻¹) •
        (∑ p : ListOrders s.val, ket (dest m u s ((listEquiv s.val).symm p))) := by
  have e := uniform_lists s.val s.property (fun p => ket (dest m u s p))
  rw [Equiv.sum_comp (permute s.val s.property) (fun p => ket (dest m u s p)),
    Fintype.card_congr (permute s.val s.property)] at e
  exact e

theorem dest_distance (m u : ℕ) (s : Labels w) (y : Distances s.val) :
    dest m u s (permute s.val s.property y) = entry m u s.val (fun i => (y i).val) := by
  rfl

theorem zero_entry (m u : ℕ) (s : Labels w) :
    entry m u s.val (fun _ => 0) = basisBits m u s.val (code (id : Vec w)) := by
  rw [entry,ordered_zero]
  rfl

theorem column_product {c : Circuit (size w m)} {a : Word w → ℝ}
    (hc : CleanCols c) (ha : FlatCols c a) (s r : Labels w) (y : Distances r.val) :
    (∏ i, run c (ket (packed m s.val (fun _ => 0) i).val)
      (packed m r.val (fun i => (y i).val) i).val) =
        if r = s then ∏ i, (a (reflect r.val i) : ℂ) else 0 := by
  by_cases he : r = s
  · rw [if_pos he]
    subst s
    exact Finset.prod_congr rfl (fun i _ => ha _ _ (y i).property)
  · rw [if_neg he]
    have hne : reflect r.val ≠ reflect s.val := by
      intro e
      have h := congrArg reflect e
      rw [reflect_inverse _ r.property.1,reflect_inverse _ s.property.1] at h
      exact he (Subtype.ext h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (hc (tag (reflect s.val i)) (tag (reflect r.val i))
        (fun e => hi (congrArg Prod.fst e)) (y i).val (y i).property)

theorem placed_columns (w m : ℕ) (c : Circuit (size w m)) (a : Word w → ℝ)
    (hc : CleanCols c) (ha : FlatCols c a) :
    ∃ u, u ≤ price w m ∧ ∃ C : Circuit (wires w m u),
      C.length ≤ wires w m u + 2*price w m + 2^w*c.length ∧
        ∀ r s : Labels w, ⟪target m u r,run C (source m u s)⟫_ℂ =
          if r = s then (weight a r : ℂ) else 0 := by
  obtain ⟨u,hu,D,hD,e⟩ := array_coefficients w m c
  obtain ⟨B,hB,eb⟩ := prepare_id w m u
  refine ⟨u,hu,B ++ D,by rw [List.length_append]; omega,?_⟩
  apply overlap (fun s => run (B ++ D) (source m u s)) a
  intro s r p
  obtain ⟨y,rfl⟩ := (permute r.val r.property).surjective p
  rw [run_append,eb,← zero_entry,dest_distance,
    e _ _ _ _ s.property.1 (fun _ => Fin.zero_le _) r.property.1
      (fun i => (y i).property.trans (gap_le _ _))]
  exact column_product hc ha s r y

/-- A degree-fourteen polynomial in b = log₂ N. -/
def rate (w m : ℕ) :=
  384 * (2*(20*w+17) + 100000000*(w+1)^5 + (w*(4*w+8)+2)) + 2*w + (w+w+w+m)

def polynomial (b : ℕ) := 2*(4*rate b (16*b+1)+UniformDigit.cost b b)

theorem price_rate (w m : ℕ) : price w m = 2^w * rate w m := by
  unfold price conversionCost SparseFisher.budget rate
  ring

theorem wires_le_price (hu : u ≤ price w m) : wires w m u ≤ 2*price w m := by
  have h : width (Bundle w m) = 2^w * (w+w+w+m) := by
    rw [width_function,Fintype.card_fin]
    rfl
  rw [wires,width_product,SparseFisher.register_width,h]
  unfold price at *
  omega

theorem bounded_cost (n b : ℕ) (hn : 2 ≤ n) (hb : 32*n ≤ 2^b) :
    4*price (Nat.clog 2 n) (UniformDigit.steps b) +
      2^Nat.clog 2 n * UniformDigit.cost (Nat.clog 2 n) b ≤ n*polynomial b := by
  have hw : Nat.clog 2 n ≤ b := Nat.clog_le_of_le_pow (by omega)
  have hm : UniformDigit.steps b ≤ 16*b+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 16*b+1)).le
  rw [price_rate,← mul_assoc,mul_comm 4,mul_assoc,← mul_add,polynomial,
    ← mul_assoc n 2,mul_comm n 2]
  apply Nat.mul_le_mul (padded_power hn)
  unfold rate UniformDigit.cost
  gcongr

/-- Lemma 4.3. Set b = log₂ N. Padding to 2^w addresses is by singleton
lists. The stronger statement allows every partition of the padded array. -/
theorem uniform_orders (n b : ℕ) (hn : 2 ≤ n) (hb : 32*n ≤ 2^b) :
    ∃ u, ∃ C : Circuit (wires (Nat.clog 2 n) (UniformDigit.steps b) u),
      wires (Nat.clog 2 n) (UniformDigit.steps b) u ≤ n*polynomial b ∧
      C.length ≤ n*polynomial b ∧ ∀ β : Labels (Nat.clog 2 n) → ℂ,
        ‖run C (∑ s, β s • source (UniformDigit.steps b) u s) -
          ∑ s, β s • target (UniformDigit.steps b) u s‖ ≤
            2*(n:ℝ)/((2:ℝ)^b)^2 * ‖WithLp.toLp 2 β‖ := by
  let w := Nat.clog 2 n
  let m := UniformDigit.steps b
  have hw : 0 < w := Nat.clog_pos (by decide) hn
  obtain ⟨c,hc,h,a,ha,he⟩ := UniformDigit.columns w b hw
  obtain ⟨u,hu,C,hC,hh⟩ := placed_columns w m c a h ha
  have h₁ := wires_le_price hu
  have h₂ : 4*price w m + 2^w*UniformDigit.cost w b ≤ n*polynomial b :=
    bounded_cost n b hn hb
  have h₃ := Nat.mul_le_mul_left (2^w) hc
  refine ⟨u,C,?_,?_,?_⟩
  · change wires w m u ≤ _
    omega
  · omega
  intro β
  simp only [map_sum,map_smul]
  exact UniformDigitError.coherent (fun s => run C (source m u s)) (target m u) (weight a)
    (2*(n:ℝ)/((2:ℝ)^b)^2) (by positivity) (fun i j => by
      rw [LinearIsometryEquiv.inner_map_map,source_inner]) target_inner hh
    (weight_bound n b hn a he) β

theorem single_order (n b : ℕ) (hn : 2 ≤ n) (hb : 32*n ≤ 2^b) :
    ∃ u, ∃ C : Circuit (wires (Nat.clog 2 n) (UniformDigit.steps b) u),
      wires (Nat.clog 2 n) (UniformDigit.steps b) u ≤ n*polynomial b ∧
      C.length ≤ n*polynomial b ∧ ∀ s : Labels (Nat.clog 2 n),
        ‖run C (source (UniformDigit.steps b) u s) - target (UniformDigit.steps b) u s‖ ≤
          2*(n:ℝ)/((2:ℝ)^b)^2 := by
  obtain ⟨u,C,hw,hc,h⟩ := uniform_orders n b hn hb
  refine ⟨u,C,hw,hc,?_⟩
  intro s
  let β := fun r : Labels (Nat.clog 2 n) => if r = s then (1:ℂ) else 0
  have e : ‖WithLp.toLp 2 β‖ = 1 := by
    have e' : ‖WithLp.toLp 2 β‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2,Finset.sum_eq_single s]
      · simp [β]
      · intro r _ hr
        simp [β,hr]
      · simp
    nlinarith [norm_nonneg (WithLp.toLp 2 β)]
  have hs := h β
  rw [e,mul_one] at hs
  simpa [β] using hs

end FourierSchur.Fisher

end
end

-- Original Alphabet Design Family
section

/-! # A single fixed inverse-closed design alphabet on an ordered pair

Determinant normalization introduces a scalar per word. Taking the
commutator of the two approximations cancels both scalars exactly.
The existence result only concerns density and finite cardinality.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model SpecialNormalize SpecialLibrary
open scoped Classical

def normalizedPair (G : Finset (UnitaryOn 2)) :
    Option (↥G × Bool) → UnitaryOn 2
  | none => 1
  | some (U,false) => normalized U.val
  | some (U,true) => (normalized U.val)⁻¹

theorem pair_special (G : Finset (UnitaryOn 2)) (i : Option (↥G × Bool)) :
    DesignSK.special (normalizedPair G i) := by
  rcases i with _|⟨U,_|_⟩
  · exact LinearMap.det_id
  · exact normalized_det U.val
  · exact normalized_symm_det U.val

theorem pair_inverse (G : Finset (UnitaryOn 2)) : DesignSK.closed (normalizedPair G) := by
  rintro (_|⟨U,_|_⟩)
  · exact ⟨none,by simp [normalizedPair]⟩
  · exact ⟨some (U,true),rfl⟩
  · exact ⟨some (U,false),by simp [normalizedPair]⟩

theorem normalized_list (G : Finset (UnitaryOn 2)) (l : List (UnitaryOn 2))
    (hl : ∀ g ∈ l, g ∈ G) :
    ∃ (w : List (Option (↥G × Bool))) (z : ℂ), ‖z‖ = 1 ∧
      ∀ x, DesignSK.value (normalizedPair G) w x = z • l.prod x := by
  induction l with
  | nil => exact ⟨[],1,norm_one,fun x => (one_smul ℂ x).symm⟩
  | cons U l ih =>
    obtain ⟨w,z,hz,hw⟩ := ih (fun g h => hl g (List.mem_cons_of_mem _ h))
    refine ⟨some (⟨U,hl U List.mem_cons_self⟩,false) :: w,phase U*z,
      by rw [norm_mul,phase_unit,hz,mul_one],?_⟩
    intro x
    change normalized U (DesignSK.value (normalizedPair G) w x) =
      (phase U*z) • U (l.prod x)
    rw [normalized_apply,hw,map_smul,smul_smul]

theorem normalized_dense (G : Finset (UnitaryOn 2))
    (h : ∀ (U : UnitaryOn 2) (ε : ℝ), 0 < ε →
      ∃ l : List (UnitaryOn 2), (∀ g ∈ l, g ∈ G) ∧ Near l.prod U ε) :
    DesignSK.dense (normalizedPair G) := by
  intro V hV δ hδ
  obtain ⟨A,B,_,_,he⟩ := SKTransfer.special_factors V hV
  obtain ⟨u,hu,eu⟩ := h A (δ/4) (by positivity)
  obtain ⟨v,hv,ev⟩ := h B (δ/4) (by positivity)
  obtain ⟨a,z,hz,ha⟩ := normalized_list G u hu
  obtain ⟨b,w,hw,hb⟩ := normalized_list G v hv
  obtain ⟨p,_,hp⟩ := DesignSK.commutator _ (pair_inverse G) a b
  refine ⟨p,?_⟩
  rw [hp,scalar_cancel hz hw ha hb,he]
  exact DesignSK.norm hδ.le (SKTransfer.comm_error eu ev)

theorem enumerate_pair {I : Type} [Fintype I] [Nonempty I] (S : I → UnitaryOn 2)
    (hs : ∀ i, DesignSK.special (S i)) (hi : DesignSK.closed S) (hd : DesignSK.dense S) :
    ∃ m : ℕ, ∃ T : Fin (m+1) → UnitaryOn 2,
      (∀ i, DesignSK.special (T i)) ∧ DesignSK.closed T ∧ DesignSK.dense T := by
  let m := Fintype.card I - 1
  let e := Fintype.equivFinOfCardEq (show Fintype.card I = m+1 by
    have := Fintype.card_pos (α:=I); unfold m; omega)
  let T := S ∘ e.symm
  refine ⟨m,T,fun i => hs _,?_,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := hi (e.symm i)
    exact ⟨e j,by simp [T,hj]⟩
  · intro V hV δ hδ
    obtain ⟨w,hw⟩ := hd V hV δ hδ
    refine ⟨w.map e,?_⟩
    simpa [DesignSK.value,T,List.map_map,Function.comp_def] using hw

theorem fixed_pair_exists :
    ∃ m : ℕ, ∃ S : Fin (m+1) → UnitaryOn 2,
      (∀ i, DesignSK.special (S i)) ∧ DesignSK.closed S ∧ DesignSK.dense S := by
  obtain ⟨G,_,h⟩ := DenseLibrary.exists_local_library 2
  apply enumerate_pair (normalizedPair G) (pair_special G) (pair_inverse G)
  apply normalized_dense G
  intro U δ hδ
  obtain ⟨l,hl,he⟩ := h U δ hδ
  refine ⟨l.reverse,by simpa using hl,?_⟩
  rw [← DenseLibrary.execution_order l.reverse,List.reverse_reverse]
  exact he

end FourierSchur.OriginalAlphabet

end
end

-- Effective Library Integer
section

/-! # Arithmetic on the integer record syntax used by the circuit generator -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.EffectiveLibraryInteger
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryBits EffectiveLibraryBinary Polynomial

def strip (a : Γ') : Tape := if a = .comma then [] else [a]

theorem strip_bits (xs : Digits) : (xs.map Γ'.bit ++ [Γ'.comma]).flatMap strip =
    xs.map Γ'.bit := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact congrArg (List.cons (Γ'.bit b)) ih

theorem strip_signed (z : ℤ) : (signed z).flatMap strip = code z := by
  exact congrArg (List.cons (Γ'.bit (decide (z<0)))) (strip_bits _)

theorem strip_unsigned (n : ℕ) : (unsigned n).flatMap strip = code n := by
  exact strip_bits _

theorem append_signed (z : ℤ) : code z ++ [.comma] = signed z := by rfl

theorem append_unsigned (n : ℕ) : code n ++ [.comma] = unsigned n := by rfl

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {u v : ι → ℤ} {p q : ι → ℕ}

theorem signed_iff :
    Writes w x (fun i => signed (u i)) ↔ Writes w x (fun i => code (u i)) := by
  constructor
  · intro h
    have hh := h.then_apply (poly_flatMap strip)
    simp only [strip_signed] at hh
    exact hh
  · intro h
    exact h.append (h.then_apply (Poly.const [Γ'.comma]))

theorem unsigned_iff :
    Writes w x (fun i => unsigned (p i)) ↔ Writes w x (fun i => code (p i)) := by
  constructor
  · intro h
    have hh := h.then_apply (poly_flatMap strip)
    simp only [strip_unsigned] at hh
    exact hh
  · intro h
    exact h.append (h.then_apply (Poly.const [Γ'.comma]))

theorem tuple {α β : Type} [Data α] [Data β] {f : ι → α} {g : ι → β}
    (hf : Writes w x (fun i => code (f i))) (hg : Writes w x (fun i => code (g i))) :
    Writes w x (fun i => code (f i,g i)) := by
  exact (hf.then_apply (poly_flatMap tag)).append
    ((hf.then_apply (Poly.const [Γ'.comma])).append hg)

theorem signed_pair (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => code (u i,v i)) := by
  exact tuple (signed_iff.mp hu) (signed_iff.mp hv)

theorem unsigned_pair (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => code (p i,q i)) := by
  exact tuple (unsigned_iff.mp hp) (unsigned_iff.mp hq)

theorem signed_neg (hu : Writes w x (fun i => signed (u i))) :
    Writes w x (fun i => signed (-u i)) := by
  exact signed_iff.mpr (int_neg.apply (u:=u) (signed_iff.mp hu))

theorem signed_add (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => signed (u i + v i)) := by
  exact signed_iff.mpr (int_add.apply (u:=fun i => (u i,v i)) (signed_pair hu hv))

theorem signed_sub (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => signed (u i - v i)) := by
  exact signed_iff.mpr (int_sub.apply (u:=fun i => (u i,v i)) (signed_pair hu hv))

theorem signed_mul (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => signed (u i * v i)) := by
  exact signed_iff.mpr (int_mul.apply (u:=fun i => (u i,v i)) (signed_pair hu hv))

theorem signed_lt (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => [Γ'.bit (decide (u i < v i))]) := by
  exact int_lt.apply (u:=fun i => (u i,v i)) (signed_pair hu hv)

theorem signed_le (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => [Γ'.bit (decide (u i ≤ v i))]) := by
  exact int_le.apply (u:=fun i => (u i,v i)) (signed_pair hu hv)

theorem signed_eq (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => [Γ'.bit (decide (u i = v i))]) := by
  exact int_eq.apply (u:=fun i => (u i,v i)) (signed_pair hu hv)

theorem unsigned_add (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => unsigned (p i + q i)) := by
  exact unsigned_iff.mpr (nat_add.apply (u:=fun i => (p i,q i)) (unsigned_pair hp hq))

theorem unsigned_sub (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => unsigned (p i - q i)) := by
  exact unsigned_iff.mpr (nat_sub.apply (u:=fun i => (p i,q i)) (unsigned_pair hp hq))

theorem unsigned_mul (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => unsigned (p i * q i)) := by
  exact unsigned_iff.mpr (nat_mul.apply (u:=fun i => (p i,q i)) (unsigned_pair hp hq))

theorem unsigned_lt (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => [Γ'.bit (decide (p i < q i))]) := by
  exact nat_lt.apply (u:=fun i => (p i,q i)) (unsigned_pair hp hq)

/-- First and second fields of a pair of comma-terminated integer records.
The first output retains its terminating comma. -/
def chooseRecord (b : Bool) : Reader Bool where
  initial := false
  next s x := s || decide (x = Γ'.comma)
  emit s x := if s = b then [x] else []
  finish _ := []

theorem select_record (b : Bool) (xs : Digits) (ys : Tape) :
    read (chooseRecord b) (xs.map Γ'.bit ++ Γ'.comma :: ys) =
    if b then ys else xs.map Γ'.bit ++ [.comma] := by
  have h (t : Tape) : scan (chooseRecord b) true t = if b then t else [] := by
    induction t with
    | nil => cases b <;> rfl
    | cons a t ih =>
      cases b
      · exact ih
      · exact congrArg (List.cons a) ih
  induction xs with
  | nil =>
    cases b
    · exact congrArg (List.cons Γ'.comma) (h ys)
    · exact h ys
  | cons a xs ih =>
    cases b
    · exact congrArg (List.cons (Γ'.bit a)) ih
    · exact ih

theorem select_signed (b : Bool) (z t : ℤ) :
    read (chooseRecord b) (signed z ++ signed t) = if b then signed t else signed z := by
  simpa only [signed,List.append_assoc,List.singleton_append,List.map_cons,List.cons_append,List.nil_append]
    using select_record b (decide (z<0)::encodeNat z.natAbs) (signed t)

def source (v : ℤ × ℤ) : Tape := signed v.1 ++ signed v.2

def cost (v : ℤ × ℤ) : ℕ := (source v).length

theorem read_pair (b : Bool) :
    Writes cost source (fun v => if b then signed v.2 else signed v.1) := by
  have h := (poly_read (chooseRecord b)).apply (x:=source) (w:=cost) (Q:=X)
    (fun _ => by rw [eval_X]; exact le_rfl)
  simp only [source,select_signed] at h
  exact h

theorem add : Writes cost source (fun v => signed (v.1 + v.2)) := by
  exact signed_add (u:=Prod.fst) (v:=Prod.snd) (read_pair false) (read_pair true)

theorem subtract : Writes cost source (fun v => signed (v.1 - v.2)) := by
  exact signed_sub (u:=Prod.fst) (v:=Prod.snd) (read_pair false) (read_pair true)

theorem multiply : Writes cost source (fun v => signed (v.1 * v.2)) := by
  exact signed_mul (u:=Prod.fst) (v:=Prod.snd) (read_pair false) (read_pair true)

theorem less : Writes cost source (fun v => [Γ'.bit (decide (v.1 < v.2))]) := by
  exact signed_lt (u:=Prod.fst) (v:=Prod.snd) (read_pair false) (read_pair true)

theorem less_eq : Writes cost source (fun v => [Γ'.bit (decide (v.1 ≤ v.2))]) := by
  exact signed_le (u:=Prod.fst) (v:=Prod.snd) (read_pair false) (read_pair true)

theorem equal : Writes cost source (fun v => [Γ'.bit (decide (v.1 = v.2))]) := by
  exact signed_eq (u:=Prod.fst) (v:=Prod.snd) (read_pair false) (read_pair true)

end FourierSchur.EffectiveLibraryInteger

end
end

-- TM List Access
section

/-! # Polynomial-time field access and unary indexing of tagged lists -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop EffectiveLibraryBits
open Polynomial

variable {ι α β : Type} {w : ι → ℕ} {x y z : ι → Tape}

theorem store_map (e : β → Tape) (f : α → β) (xs : List α) :
    store e (xs.map f) = xs.flatMap (fun a => pack (e (f a)) []) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,store,List.flatMap_cons] at ih ⊢; rw [ih]

theorem store_flatMap (e : β → Tape) (f : α → List β) (xs : List α) :
    store e (xs.flatMap f) = xs.flatMap (fun a => store e (f a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,store_append,ih,List.flatMap_cons]

theorem pack_length (a b : Tape) : (pack a b).length = 2*a.length+1+b.length := by
  exact size_pair a b

theorem count_le (e : α → Tape) (xs : List α) : xs.length ≤ (store e xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => rw [List.length_cons,store_cons,pack_length]; omega

theorem item_le (e : α → Tape) {a : α} {xs : List α} (ha : a ∈ xs) :
    (e a).length ≤ (store e xs).length := by
  induction xs with
  | nil => cases ha
  | cons b xs ih =>
    rw [store_cons,pack_length]
    rcases List.mem_cons.mp ha with rfl|h
    · omega
    · have := ih h; omega

theorem drop_le (e : α → Tape) (xs : List α) (j : ℕ) :
    (store e (xs.drop j)).length ≤ (store e xs).length := by
  have h := store_append e (xs.take j) (xs.drop j)
  rw [List.take_append_drop] at h
  rw [h,List.length_append]
  omega

theorem writes_pack (ha : Writes w x y) (hb : Writes w x z) :
    Writes w x (fun i => pack (y i) (z i)) := by
  exact (ha.then_apply (poly_flatMap tag)).append ((ha.then_apply (Poly.const [.comma])).append hb)

theorem writes_fst (h : Writes w x (fun i => pack (y i) (z i))) : Writes w x y := by
  simpa only [field_pack,Bool.false_eq_true,if_false] using h.then_apply (poly_read (field false))

theorem writes_snd (h : Writes w x (fun i => pack (y i) (z i))) : Writes w x z := by
  simpa only [field_pack,if_true] using h.then_apply (poly_read (field true))

theorem writes_if {p : ι → Bool} (hp : Writes w x (fun i => [Γ'.bit (p i)]))
    (ha : Writes w x y) (hb : Writes w x z) :
    Writes w x (fun i => if p i then y i else z i) := by
  have h := ((hp.append ha).then_apply (poly_read (keep true))).append
    ((hp.append hb).then_apply (poly_read (keep false)))
  have he (i : ι) :
      read (keep true) ([Γ'.bit (p i)] ++ y i) ++ read (keep false) ([Γ'.bit (p i)] ++ z i) =
      if p i then y i else z i := by
    simp only [List.singleton_append,keep_if]
    cases p i <;> simp
  simp only [he] at h
  exact h

def counter : Reader Bool where
  initial := false
  next b a := if b then false else decide (a ≠ .comma)
  emit b a := if !b && decide (a = .comma) then [.bit false] else []
  finish _ := []

theorem count_pack (a b : Tape) :
    read counter (pack a b) = Γ'.bit false :: read counter b := by
  induction a with
  | nil => rfl
  | cons c a ih => exact ih

theorem count_store (e : α → Tape) (xs : List α) :
    read counter (store e xs) = unary xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [store_cons,count_pack,ih,List.length_cons,unary_succ]

theorem writes_length {e : α → Tape} {xs : ι → List α}
    (h : Writes w x (fun i => store e (xs i))) :
    Writes w x (fun i => unary (xs i).length) := by
  simpa only [count_store] using h.then_apply (poly_read counter)

theorem field_tail (e : α → Tape) (xs : List α) :
    read (field true) (store e xs) = store e xs.tail := by
  cases xs with
  | nil => rfl
  | cons a xs => rw [store_cons,field_pack]; rfl

theorem field_drop (e : α → Tape) (xs : List α) (j : ℕ) :
    (read (field true))^[j] (store e xs) = store e (xs.drop j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,field_tail,List.tail_drop]

theorem writes_drop {e : α → Tape} {xs : ι → List α} {j : ι → ℕ}
    (h : Writes w x (fun i => store e (xs i))) (hj : Writes w x (fun i => unary (j i))) :
    Writes w x (fun i => store e ((xs i).drop (j i))) := by
  obtain ⟨Q,hQ⟩ := h.output_bound
  simpa only [field_drop] using
    bounded_iterate hj h (poly_read (field true)) Q (by
      intro i k _
      rw [field_drop]
      exact (drop_le _ _ _).trans (hQ i))

def present : Reader Bool where
  initial := false
  next _ _ := true
  emit _ _ := []
  finish b := [.bit b]

theorem present_true (t : Tape) : scan present true t = [.bit true] := by
  induction t with
  | nil => rfl
  | cons a t ih => exact ih

theorem present_store (e : α → Tape) (xs : List α) :
    read present (store e xs) = [Γ'.bit (!xs.isEmpty)] := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [store_cons]
    cases h : pack (e a) (store e xs) with
    | nil => have := pack_length (e a) (store e xs); rw [h,List.length_nil] at this; omega
    | cons b t => exact present_true t

theorem writes_head {e : α → Tape} {xs : ι → List α} (d : α)
    (h : Writes w x (fun i => store e (xs i))) :
    Writes w x (fun i => e ((xs i).head?.getD d)) := by
  have hp := h.then_apply (poly_read present)
  simp only [present_store] at hp
  have g := writes_if hp (h.then_apply (poly_read (field false))) (h.then_apply (Poly.const (e d)))
  have he (l : List α) :
      (if !l.isEmpty then read (field false) (store e l) else e d) = e (l.head?.getD d) := by
    cases l with
    | nil => rfl
    | cons a l => rw [store_cons,field_pack]; rfl
  simp only [he] at g
  exact g

theorem writes_get {e : α → Tape} {xs : ι → List α} {j : ι → ℕ} (d : α)
    (h : Writes w x (fun i => store e (xs i))) (hj : Writes w x (fun i => unary (j i))) :
    Writes w x (fun i => e ((xs i)[j i]?.getD d)) := by
  simpa only [List.head?_drop] using writes_head d (writes_drop h hj)

theorem unary_code (k : ℕ) : code (List.replicate k false) = unary k := by
  change (List.replicate k false).map Γ'.bit = List.replicate k (Γ'.bit false)
  rw [List.map_replicate]

theorem fast_length [Data α] : Fast (fun z : Rows α => List.replicate z.vals.length false) := by
  unfold Fast
  simp only [unary_code]
  exact writes_length (e := code) (xs := fun z : Rows α => z.vals) fast_id

theorem fast_get [Data β] (d : β) :
    Fast (fun z : Rows β × List Bool => z.1.vals[z.2.length]?.getD d) := by
  have h := fast_id (α := Rows β × List Bool)
  exact writes_get (e := code) (xs := fun z : Rows β × List Bool => z.1.vals)
    (j := fun z => z.2.length) d h.fst (count h.snd)

theorem fast_drop [Data β] :
    Fast (fun z : Rows β × List Bool => Rows.mk (z.1.vals.drop z.2.length)) := by
  have h := fast_id (α := Rows β × List Bool)
  exact writes_drop (e := code) (xs := fun z : Rows β × List Bool => z.1.vals)
    (j := fun z => z.2.length) h.fst (count h.snd)

end FourierSchur.TMList

end
end

-- TM Multiply
section

/-! # A.6. Turing-machine implementations of the exact matrix step and final rounding

This compiles each operation used in the evaluation sweep, for each fixed wire
count. The magnitudes, signs and requested precisions are input data. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.TMMultiply
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryBinary
open SKEvaluateCore (Gaussian)

theorem fast_power_of_two : Fast (fun z : List Bool => (2:ℤ)^z.length) := by
  have h := nat_cast.comp TMMultiplyShift.power_nat
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

/-- For negative numbers take the predecessor before dropping low digits.
This implements flooring even when the shift is longer than the number. -/
theorem shift_formula (z : ℤ) (k : ℕ) :
    z >>> k = if decide (z < 0) then
      (↑(0:ℕ):ℤ) - (((z.natAbs-1) >>> k)+1:ℕ)
      else ((z.natAbs >>> k:ℕ):ℤ) := by
  cases z with
  | ofNat n =>
    rw [if_neg (by simp)]
    rfl
  | negSucc n =>
    rw [if_pos (by simp),Int.negSucc_shiftRight]
    change Int.negSucc (n >>> k) = (↑(0:ℕ):ℤ) - ((((n+1)-1) >>> k)+1:ℕ)
    rw [Nat.add_sub_cancel]
    omega

theorem fast_shift : Fast (fun z : List Bool × ℤ => z.2 >>> z.1.length) := by
  have h : Fast (fun z : List Bool × ℤ => z) := fast_id
  have hm := magnitude.comp h.snd
  have hp := nat_cast.comp (TMMultiplyShift.unsigned.comp (h.fst.pair hm))
  have hs := nat_sub.comp (hm.pair (fast_const 1))
  have ht := nat_add.comp ((TMMultiplyShift.unsigned.comp (h.fst.pair hs)).pair (fast_const 1))
  have hn := difference.comp ((fast_const 0).pair ht)
  simp_rw [shift_formula]
  exact (EffectiveLibraryBinary.sign.comp h.snd).branch hn hp

theorem floor_division : Fast (fun z : List Bool × ℤ => z.2 / (2:ℤ)^z.1.length) := by
  have h := fast_shift
  simp only [Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

theorem fast_nearest : Fast (fun z : List Bool × ℤ => SKEvaluate.nearest z.1.length z.2) := by
  have h : Fast (fun z : List Bool × ℤ => z) := fast_id
  have t := (fast_const false).cons h.fst
  have r := int_add.comp (h.snd.pair (fast_power_of_two.comp h.fst))
  exact fast_shift.comp (t.pair r)

theorem fast_rounded : Fast
    (fun z : List Bool × Gaussian => SKEvaluate.rounded (z.1.length+1) z.2) := by
  have h : Fast (fun z : List Bool × Gaussian => z) := fast_id
  have t := (fast_const false).cons h.fst
  exact (fast_nearest.comp (t.pair h.snd.fst)).pair (fast_nearest.comp (t.pair h.snd.snd))

theorem fast_gaussian_add : Fast (fun z : Gaussian × Gaussian => z.1 + z.2) := by
  have h : Fast (fun z : Gaussian × Gaussian => z) := fast_id
  exact (int_add.comp (h.fst.fst.pair h.snd.fst)).pair
    (int_add.comp (h.fst.snd.pair h.snd.snd))

theorem fast_gaussian_mul : Fast (fun z : Gaussian × Gaussian => SKEvaluateCore.mul z.1 z.2) := by
  have h : Fast (fun z : Gaussian × Gaussian => z) := fast_id
  have hr := int_sub.comp ((int_mul.comp (h.fst.fst.pair h.snd.fst)).pair
    (int_mul.comp (h.fst.snd.pair h.snd.snd)))
  have hi := int_add.comp ((int_mul.comp (h.fst.fst.pair h.snd.snd)).pair
    (int_mul.comp (h.fst.snd.pair h.snd.fst)))
  exact hr.pair hi

theorem fast_sum {α ι : Type} [Data α] (s : Finset ι) (f : α → ι → Gaussian)
    (hf : ∀ i, Fast (fun a => f a i)) :
    Fast (fun a => ∑ i ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fast_const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h := fast_gaussian_add.comp ((hf i).pair ih)
    exact h

theorem fast_entry {n : ℕ} (i j : Bits n) :
    Fast (fun A : Numerators n => A i j) :=
  (TMMatrix.fast_iff (fun A : Numerators n => A)).mp fast_id i j

theorem fast_place {n k a : ℕ} (e : Layout n k a) : Fast (SKEvaluateCore.place e) := by
  apply (TMMatrix.fast_iff _).mpr
  intro i j
  by_cases he : (splitBits e i).1 = (splitBits e j).1
  · simp only [SKEvaluateCore.place,if_pos he]
    exact fast_entry _ _
  · simp only [SKEvaluateCore.place,if_neg he]
    exact fast_const _

theorem fast_multiply (n : ℕ) :
    Fast (fun z : Numerators n × Numerators n => SKEvaluateCore.multiply z.1 z.2) := by
  have h : Fast (fun z : Numerators n × Numerators n => z) := fast_id
  refine TMMatrix.assemble (fun z : Numerators n × Numerators n =>
      SKEvaluateCore.multiply z.1 z.2) ?_
  intro i j
  refine fast_sum (Finset.univ : Finset (Bits n)) (fun z : Numerators n × Numerators n =>
    fun k => SKEvaluateCore.mul (z.1 i k) (z.2 k j)) ?_
  intro k
  have hx := TMMatrix.coordinate (fun z : Numerators n × Numerators n => z.1) h.fst i k
  have hy := TMMatrix.coordinate (fun z : Numerators n × Numerators n => z.2) h.snd k j
  have ht := fast_gaussian_mul.comp (hx.pair hy)
  exact ht

theorem fast_round (n : ℕ) :
    Fast (fun z : List Bool × Numerators n => fun i j =>
      SKEvaluate.rounded (z.1.length+1) (z.2 i j)) := by
  have h : Fast (fun z : List Bool × Numerators n => z) := fast_id
  refine TMMatrix.assemble (fun z : List Bool × Numerators n => fun i j =>
      SKEvaluate.rounded (z.1.length+1) (z.2 i j)) ?_
  intro i j
  have hx := TMMatrix.coordinate (fun z : List Bool × Numerators n => z.2) h.snd i j
  have ht := fast_rounded.comp (h.fst.pair hx)
  exact ht

end FourierSchur.TMMultiply

end
end

-- Holomorphic Sectors
section

/-!
# Real products, geometric input to Lemma 6.3 and the clean schedule

The geometric input consists of the seed and preservation of the classical
prefix sectors.  The analytic continuation, growth estimate, individual
phase lines and phase corrections follow from these data.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace FourierSchur.HolomorphicSectors

open Set Matrix
open FourierSchur.HolomorphicProduct FourierSchur.HolomorphicPhase
open FourierSchur.HeckeTensor FourierSchur.PhaseLogHecke
open FourierSchur.PhaseLogCalls FourierSchur.PhaseLogClean FourierSchur.PhaseLogInverse
open FourierSchur.PhaseLogImage FourierSchur.PhaseLogSectors
open FourierSchur.HolomorphicClean (matrix_data)

variable {k d : ℕ} {T : Realization k d} {P : Connections k d}
variable {A C L K h : ℝ} {κ : Type*} [Fintype κ]
variable [DecidableEq κ]

theorem carries (hk : 2 ≤ K) (hn : (P.length:ℝ) ≤ K) (hf : ∀ F ∈ P, Factor K F)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a)) (matrix P a * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Sectors (Real.exp (-Real.pi*a)) (matrix P a * atParameter T 0)) :
    Carries T P := by
  obtain ⟨S,hd,_,hr,hu,h0⟩ := matrix_data (by norm_num : (0:ℝ) ≤ 0) hk hn hf
  have hs : ContinuousOn (fun a : ℝ => S a) (Icc (-1:ℝ) 0) :=
    hd.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ ha => PhaseLog.omega_real (by linarith : 0 < K) ha)
  have ht : CarriesLines T S := by
    apply PhaseLogSectors.identify hs h0 hu
    · intro a ha
      rw [← hr a ha]
      exact hw a ha
    · intro a ha
      rw [← hr a ha]
      exact hg a ha
  intro a ha
  rw [hr a ha]
  exact ht a ha

theorem basis {J : Matrix κ (Register k d) ℂ} {V : Query → Matrix κ κ ℂ}
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hl : 1 ≤ L) (hk : 2 ≤ K) (hk' : K ≤ Real.exp (C*L))
    (hh : h ∈ Icc (-1:ℝ) 0) (hn : (P.length:ℝ) ≤ K) (hf : ∀ F ∈ P, Factor K F)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a)) (matrix P a * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Sectors (Real.exp (-Real.pi*a)) (matrix P a * atParameter T 0))
    (hj : Jᴴ * J = 1)
    (hp : Local (matrix P) J V (Real.exp (-(A+countFactor A (3000+C) 3+3)*L))
      (schedule A (3000+C) 3 L h) (atParameter T 0)) :
    let l := schedule A (3000+C) 3 L h
    let X := J * atParameter T 0
    let Y := J * atParameter T h
    ‖(Matrix.toEuclideanLin (circuit V l * X - Y)).toContinuousLinearMap‖ ≤ Real.exp (-A*L) ∧
    ‖(Matrix.toEuclideanLin (circuit (reverseGate V) (backwards l) * Y - X)
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by
  exact HolomorphicClean.basis ha hc hl hk hk' hh hn hf (carries hk hn hf hw hg) hj hp

end FourierSchur.HolomorphicSectors

end
end

-- Prefix Tableau
section

/-! # Lemma 6.3. Classical adjacent action on the paired tableau basis -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PrefixTableau
open Tableaux HeckeTensor HeckeEncoding PhaseLogHecke PhaseLogImage PhaseLogRigidity
open PhaseLogJucys PhaseLogSectors Matrix

variable {k d : ℕ} {s : Shape k} {i j : Fin k}

theorem left_unit (B : HeckeForm.Blocks k) (P Q : SYT s) :
    B * unit P Q = ∑ U : SYT s, B s U P • unit U Q := by
  funext r
  by_cases h : r = s
  · subst r
    ext x y
    simp only [Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,unit_self,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simp [Matrix.mul_apply,Matrix.single_apply,ite_and]
  · simp [Finset.sum_apply,Pi.smul_apply,unit_other _ _ h]

theorem right_unit (B : HeckeForm.Blocks k) (P Q : SYT s) :
    unit P Q * B = ∑ U : SYT s, B s Q U • unit P U := by
  funext r
  by_cases h : r = s
  · subst r
    ext x y
    simp only [Pi.mul_apply,Finset.sum_apply,Pi.smul_apply,unit_self,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simp [Matrix.mul_apply,Matrix.single_apply,ite_and]
  · simp [Finset.sum_apply,Pi.smul_apply,unit_other _ _ h]

def replace (b : Bool) (x : Labels k d) (U : SYT x.1.val) : Labels k d :=
  if b then ⟨x.1,x.2.1,U⟩ else ⟨x.1,U,x.2.2⟩

def entry (b : Bool) (u : ℕ) (x : Labels k d) (U : SYT x.1.val) : ℂ :=
  let H := HeckeForm.family 1 k u x.1.val
  if b then H x.2.2 U else H U x.2.1

def col (T : Realization k d) (x : Labels k d) : Register k d → ℂ :=
  fun i => atParameter T 0 i x

theorem col_eq (T : Realization k d) (x : Labels k d) :
    col T x = (Real.sqrt (Z x.1.val (principal 1 d)) : ℂ)⁻¹ •
      Hecke.vec (T.L 1 (unit x.2.1 x.2.2)) := by
  funext z
  rw [col,at_zero,PhaseTaylorHecke.W_entry]
  simp [principal,Hecke.vec]

theorem expand (T : Realization k d) (b : Bool) (u : ℕ) (x : Labels k d) :
    side b (family 1 k d u) *ᵥ col T x =
      ∑ U : SYT x.1.val, entry b u x U • col T (replace b x U) := by
  rw [col_eq,Matrix.mulVec_smul,← T.generator 1 one_pos u]
  cases b
  · rw [show side false _ = left _ from rfl,left_action,← map_mul,left_unit,map_sum]
    funext z
    simp only [col_eq,replace,entry,Bool.false_eq_true,if_false,Hecke.vec,Pi.smul_apply,
      Finset.sum_apply,Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rw [show side true _ = right _ from rfl,right_action,← map_mul,right_unit,map_sum]
    funext z
    simp only [col_eq,replace,entry,if_true,Hecke.vec,Pi.smul_apply,Finset.sum_apply,
      Matrix.sum_apply,map_smul,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def cells (n : ℕ) (P : SYT s) : Finset (Fin k × Fin k) :=
  (Finset.univ.filter (fun i : Fin k => i.val < n)).image (fun i => (P.val.symm i).val)

theorem swapped {n : ℕ} (hi : i.val < n) (hj : j.val < n)
    (P Q : SYT s) (h : Q.val = P.val.trans (Equiv.swap i j)) :
    cells n Q = cells n P := by
  have hm (l : Fin k) (hl : l.val < n) : (Equiv.swap i j l).val < n := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  ext z
  simp only [cells,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,h,
    Equiv.symm_trans_apply,Equiv.symm_swap]
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact ⟨_,hm l hl,rfl⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨_,hm l hl,by simp⟩

theorem family_cells {n : ℕ} (hij : i.val+1 = j.val) (hj : j.val < n)
    (P Q : SYT s) (h : HeckeForm.family 1 k i.val s Q P ≠ 0) :
    cells n Q = cells n P := by
  rw [HeckeForm.family_entry _ _ _ hij] at h
  by_cases he : Q = P
  · rw [he]
  by_cases hh : Q.val = P.val.trans (Equiv.swap i j)
  · exact swapped (by omega) hj P Q hh
  simp [HeckeForm.gen,he,hh] at h

theorem support {n : ℕ} (b : Bool) (hij : i.val+1 = j.val) (hj : j.val < n)
    (x : Labels k d) (U : SYT x.1.val) (h : entry b i.val x U ≠ 0) :
    diagram b n (replace b x U) = diagram b n x := by
  cases b
  · exact family_cells hij hj x.2.1 U h
  · exact (family_cells hij hj U x.2.2 h).symm

end FourierSchur.PrefixTableau

end
end

-- Hecke Bottom
section

/-! D.5. The case in which every step of the bottom row is at the end. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeBottom
open Tableaux HeckeEncoding HeckeInitialTrace
open HeckeInitial (J)
open HeckeUniform (Starts Tail)
open AlphabetRestriction (lengths)
open BottomSort (rowAt last)
variable {k n d : ℕ} {t : ℝ} {s : Shape (k+n)} {r : Shape k}

theorem marked {P : SYT s} (hP : last d P) (hn : lengths s d = n) (a : Cell s) :
    (row a).val = d ↔ k ≤ (P.val a).val := by
  have h := BottomSort.suffix d P hP (P.val a)
  change BottomSort.count d s = n at hn
  simpa only [rowAt, Equiv.symm_apply_apply, hn, Nat.add_sub_cancel] using h

theorem late_time {P : SYT s} (hP : last d P) (hn : lengths s d = n)
    (Q : SYT s) (a : Cell s) (ha : (row a).val = d) :
    (Q.val a).val ≤ (P.val a).val := by
  let f := P.val.symm.trans Q.val
  have hsub : (Finset.Ici (P.val a)).image f ⊆ Finset.Ici (Q.val a) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hp := Finset.mem_Ici.mp hi
    let b := P.val.symm i
    have hb : P.val b = i := P.val.apply_symm_apply _
    have hr : (row b).val = d := (marked hP hn b).mpr (by
      rw [hb]; exact le_trans ((marked hP hn a).mp ha) hp)
    have he : row a = row b := Fin.ext (ha.trans hr.symm)
    have hc : col a ≤ col b := by
      by_contra! h
      have hba : b < a := lt_of_le_of_ne (show b ≤ a from ⟨he.ge,h.le⟩)
        (fun e => h.ne (congrArg col e))
      have h' := P.property hba
      rw [hb] at h'
      exact h'.not_ge hp
    exact Finset.mem_Ici.mpr (Q.property.monotone (show a ≤ b from ⟨he.le,hc⟩))
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ f.injective,Fin.card_Ici,Fin.card_Ici] at h
  omega

theorem same_tail (hn : lengths s d = n) {P Q : SYT s} (hP : last d P) (hQ : last d Q) :
    Tail k n P Q := by
  intro i
  let a := P.val.symm (Fin.natAdd k i)
  have ha : P.val a = Fin.natAdd k i := P.val.apply_symm_apply _
  have hd := (marked hP hn a).mpr (by rw [ha]; exact Nat.le_add_right _ _)
  have he : Q.val a = P.val a :=
    Fin.ext (le_antisymm (late_time hP hn Q _ hd) (late_time hQ hn P _ hd))
  have hq := Q.val.symm_apply_apply a
  rw [he, ha] at hq
  rw [YoungIrrep.colVal, YoungIrrep.colVal, hq]

theorem prefix_lengths (hs : height s ≤ d+1) (hn : lengths s d = n)
    {P : SYT s} (hP : last d P) :
    lengths (YoungPrefix.shape (Nat.le_add_right k n) P) =
      RowCut.pad (RowCut.trunc d (lengths s)) := by
  funext i
  have h : lengths (YoungPrefix.shape (Nat.le_add_right k n) P) i =
      ((path P k).filter fun a => (row a).val = i).card :=
    YoungPrefix.shape_weight (Nat.le_add_right k n) P (i+1) (Fin.last i)
  rw [h,RowCut.pad]
  split
  · rename_i hi
    change _ = (Finset.univ.filter (fun a : Cell s => (row a).val = i)).card
    congr 1
    ext a
    simp only [path, Finset.mem_filter, Finset.mem_univ,true_and]
    exact ⟨And.right, fun he => ⟨lt_of_not_ge fun hg =>
      hi.ne (he.symm.trans ((marked hP hn a).mpr hg)),he⟩⟩
  · rename_i hi
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    simp only [path, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hb : (row a).val < height s := Finset.le_sup
      (f := fun p : Fin (k+n) × Fin (k+n) => p.1.val + 1) a.property
    exact ha.1.not_ge ((marked hP hn a).mp (by omega))

theorem shape_ext {a b : Shape k} (he : lengths a = lengths b) : a = b := by
  have hf (r : Shape k) (i j : Fin k) : (i,j) ∈ r.val ↔ j.val < lengths r i.val := by
    rw [show lengths r i.val = HighestWeight.shapeWeight r k i from rfl, Partition.in_row]
    refine ⟨fun h => ⟨⟨(i,j),h⟩,rfl,rfl⟩, ?_⟩
    rintro ⟨c,hi,hj⟩
    have h : c.val = (i,j) := Prod.ext (Fin.ext hi) (Fin.ext hj)
    rw [← h]
    exact c.property
  apply Subtype.ext
  ext ⟨i,j⟩
  rw [hf, hf, he]

theorem prefix_height (hs : height s ≤ d+1) (hn : lengths s d = n)
    {P : SYT s} (hP : last d P) :
    height (YoungPrefix.shape (Nat.le_add_right k n) P) ≤ d := by
  let a := YoungPrefix.shape (Nat.le_add_right k n) P
  apply Finset.sup_le
  intro x hx
  change x.1.val + 1 ≤ d
  by_contra! h
  have hp : x.2.val < lengths a x.1.val :=
    (Partition.in_row a x.1 x.2.val).mpr ⟨⟨x,hx⟩, rfl, rfl⟩
  unfold a at hp
  rw [prefix_lengths hs hn hP, RowCut.pad, dif_neg (by omega)] at hp
  omega

theorem prefix_equal (hs : height s ≤ d+1) (hn : lengths s d = n)
    {P Q : SYT s} (hP : last d P) (hQ : last d Q) :
    ∃ r : Shape k, height r ≤ d ∧ ∃ T V : SYT r, Starts P T ∧ Starts Q V := by
  have he := shape_ext ((prefix_lengths hs hn hP).trans (prefix_lengths hs hn hQ).symm)
  refine ⟨_, prefix_height hs hn hP, YoungPrefix.path (Nat.le_add_right k n) P, ?_⟩
  suffices ∃ V : SYT (YoungPrefix.shape (Nat.le_add_right k n) P), Starts Q V by
    obtain ⟨V,hV⟩ := this
    exact ⟨V,rfl,hV⟩
  rw [he]
  exact ⟨YoungPrefix.path (Nat.le_add_right k n) Q,rfl⟩

/-- The full normalized initial amplitude, including its sign and its
factorization into one factor for each higher row. -/
theorem sorted (ht : 1 < t) (hs : height s ≤ d+1) (hr : height r ≤ d)
    (hn : lengths s d = n) {P Q : SYT s} {T V : SYT r}
    (hp : Starts P T) (hq : Starts Q V) (hP : last d P) (hQ : last d Q) :
    0 < gamma d n t s r ∧
    gamma d n t s r ^ 2 = (∏ i ∈ Finset.range d,
      RowCut.initialPair (t⁻¹^2) (d-i) (lengths s i) (lengths s d)) ∧
    ∀ x y : Word k d, AlphabetRestriction.column t (principal t (d+1)) hs P Q (J n x) (J n y) =
      (gamma d n t s r : ℂ) * AlphabetRestriction.column t (principal t d) hr T V x y := by
  have ht' := zero_lt_one.trans ht
  have hs' : YoungPrefix.shape (Nat.le_add_right k n) P = r :=
    congrArg Sigma.fst hp
  have hl := prefix_lengths hs hn hP
  rw [hs'] at hl
  exact ⟨gamma_pos ht' hs hr, gamma_product ht hs hr hn hl,
    projected_column ht' hs hr hp hq (same_tail hn hP hQ) (BottomSupport.forced_suffix ht' P hn)⟩

end FourierSchur.HeckeBottom

end
end

-- Hodge Code
section

/-! # D.3. Registers for the signed complement circuit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeCode
open Tableaux RectSpec Model BitCircuit NandCompiler
variable {k n d v N : ℕ}

abbrev Control (N d v : ℕ) :=
  Fin (N+1) × Word N (v+N) × Word N (v+N) × Word N (d+N) × Word N (d+N)

def control (hk : k ≤ N) (hn : n ≤ N) (m : Word k v) (u : Word n v)
    (a : Word k d) (b : Word n d) : Control N d v :=
  (⟨k,Nat.lt_succ_of_le hk⟩, CosetPad.pad hk m, CosetPad.pad hn u,
    CosetPad.pad hk a, CosetPad.pad hn b)

def reg (hd : 2 ≤ d) (C : Control N d v) (hk : k ≤ N) (x : Word k d) :=
  join (code C) (SchurFront.variableWord hd (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (N+1)) x)

def ordered (m : Word k v) (x : Word k d) : Prop :=
  ∀ i j, i < j → m i = m j → x i < x j

end FourierSchur.HodgeCode

end
end

-- Hodge Parity
section

/-! # D.6. Applying a permutation sign to a padded image register

Only the first N entries are read. The remaining entries are fixed
padding. The comparison trace is erased by inverting the reversible
computation after the sign gate.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.HodgeParity
open Model BitCircuit NandCompiler RoutingCircuit CosetCode
variable {N : ℕ}

def keys (p : Tableaux.Perm N) (i : Fin N) : BitVec (w N) :=
  BitVec.ofFin (address (p i))

def wire (i : Fin N) (j : Fin (w N)) : Fin (m N) :=
  loc (Addr N) (width (Addr N)) (address i,Fin.cast (SortedJoin.width_word (w N)).symm j)

def readAt (i : Fin N) (x : Bits (m N)) : BitVec (w N) :=
  BitVec.ofFin ((Equiv.ofBijective _ (UniformDigitPhase.bits_bijective (w N))).symm
    fun j => x (wire i j))

theorem read_bit (i : Fin N) (x : Bits (m N)) (j : Fin (w N)) :
    (readAt i x).getLsbD j.val = x (wire i j) := by
  rw [← BitVec.testBit_toNat]
  exact congrFun ((Equiv.ofBijective _ (UniformDigitPhase.bits_bijective (w N))).apply_symm_apply
    (fun j => x (wire i j))) j

theorem read_cost (i : Fin N) : HasCost (readAt i) 0 := by
  refine (HasCost.ofBits (f:=readAt i) (s:=0) ?_).mono (by simp)
  intro j
  simp only [read_bit]
  exact (HasCost.id _).get _

theorem read_keys (N : ℕ) :
    From (fun p : Tableaux.Perm N => code (images p)) keys 0 := by
  refine From.wires fun i => ⟨readAt i,read_cost i,?_⟩
  intro p
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  refine (read_bit i _ ⟨j,hj⟩).trans ?_
  let r : Fin (width (Addr N)) := Fin.cast (SortedJoin.width_word (w N)).symm ⟨j,hj⟩
  refine (code_loc (images p) (address i) r).trans ?_
  rw [images_address]
  refine (SortedJoin.code_word (address (p i)) r).trans ?_
  exact BitVec.testBit_toNat (i := j) (keys p i)

theorem parity_sign (p : Tableaux.Perm N) :
    (if SignSort.parity (keys p) then (-1:ℂ) else 1) = RectSpec.sign p := by
  have h : StrictMono (fun i => (keys p (p.symm i)).toNat) := by
    intro i j hij
    simp only [keys,Equiv.apply_symm_apply]
    exact hij
  have hs := SignSort.parity_eq (keys p) p.symm h
  have hi : Transpose.sign p.symm = Transpose.sign p := by
    change Transpose.sign p⁻¹ = _
    simp [Transpose.sign]
  rw [hi] at hs
  have he : RectSpec.sign p = (Transpose.sign p:ℂ) := by simp [RectSpec.sign,Transpose.sign]
  rw [he,← hs]
  split <;> simp

def cost (N : ℕ) := 384 * SignSort.cost N (w N) + 3

theorem reach (N : ℕ) :
    Reach (fun p : Tableaux.Perm N => ket (code (images p)))
      (fun p => RectSpec.sign p • ket (code (images p))) (cost N) := by
  obtain ⟨u,hu,c,hc,he⟩ := SignPostPhase.phase _ _
    ((read_keys N).map (SignSort.parity_cost N (w N)))
  rw [zero_add] at hu hc
  have hub : m N + u ≤ m N + cost N := by unfold cost; omega
  refine ⟨m N+u,Nat.le_add_right _ _,Nat.le_add_right _ _,hub,hub,c,hc,fun p => ?_⟩
  rw [ReachPad_add,he,parity_sign,map_smul]

theorem cost_le (N : ℕ) :
    cost N ≤ 100000000*(N+1)*(Nat.clog 2 N+1)^3 := by
  let L := Nat.clog 2 N+1
  have h₁ : 1 ≤ L^3 := one_le_pow₀ (by unfold L;omega)
  have h₂ := Nat.pow_le_pow_left (show w N+Nat.clog 2 N+1 ≤ 2*L by unfold w L;omega) 3
  have h₃ := Nat.mul_le_mul_left N h₂
  change 384*(1000*N*(w N+Nat.clog 2 N+1)^3+2)+3 ≤ 100000000*(N+1)*L^3
  nlinarith only [h₁,h₃,Nat.zero_le (N*L^3)]

end FourierSchur.HodgeParity

end
end
