import FourierSchur.SchurTransform.LabelConversion
import FourierSchur.CircuitPrimitives.CountPhase
import FourierSchur.Uniformity.LetterEncoding
import FourierSchur.Fourier.RestrictedTransform
import FourierSchur.ExteriorPowers.MomentEstimates
import FourierSchur.Hecke.InitialState
import FourierSchur.SchurTransform.TrimmingCost
import FourierSchur.Interactions.CommutatorIdentity
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.QueryCircuits.QueryCapacityPackBase
import FourierSchur.CircuitPrimitives.CapacityInput
import FourierSchur.CircuitPrimitives.UniformDigitPhase
import Mathlib.NumberTheory.Niven
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Nat.Log
import FourierSchur.Interactions.PhaseLogarithm
import FourierSchur.Encodings.RectCorner
import FourierSchur.SchurTransform.TrimmingCircuit

-- C One Result
section

/-! C.1. Exact columns of the physical circuit and its coherent operator
bound are part of the same specification. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COne
open Model BitCircuit COneLaw COneCoherent COneCost

variable {X I : Type} [Encoding I] {m n L K K' : ℕ}
    {input : X → I} {d : X → Bits m → ℝ} {active : X → Bits m} {δ : ℝ}

abbrev Packed (m n : ℕ) := Σ s : Lists m n, Fin s.count → Bool

def sites (x : Packed m n) : Bits m := fun i => x.2 (x.1.block i)

def epsilon (n L : ℕ) := 5*(n:ℝ)*COneError.scale L

theorem epsilon_eq (n L : ℕ) :
    epsilon n L = 5*(n:ℝ)/((↑(2^L : ℕ) : ℝ)^6) := by
  simp only [epsilon,COneError.scale,Nat.cast_pow,Nat.cast_ofNat,inv_pow,div_eq_mul_inv]

theorem epsilon_nonneg (n L : ℕ) : 0 ≤ epsilon n L :=
  mul_nonneg (by positivity) (COneError.scale_pos L).le

/-- "Active" specifies where a bit can be set. Disabled bits and
auxiliary registers stay exactly zero. -/
def Prepared (input : X → I) (d : X → Bits m → ℝ) (active : X → Bits m)
    (δ : ℝ) (K : ℕ) : Prop :=
  ∃ a, a ≤ K ∧ ∃ c : Circuit (width I+m+a), c.length ≤ K ∧
    ∃ f : X → Bits m → ℂ, Column input f a c ∧
      (∀ x, ∑ z, ‖f x z - (Real.sqrt (d x z) : ℂ)‖^2 ≤ δ^2) ∧
      (∀ x i, active x i = false → ∀ z, z i = true → f x z = 0) ∧
      ∀ {J : Type} [Fintype J] (j : J → X) (hj : Function.Injective (input ∘ j))
        (hd : ∀ i z, 0 ≤ d (j i) z) (hs : ∀ i, ∑ z, d (j i) z = 1),
        Implements c ((clean _ a).comp (source hj m))
          ((clean _ a).comp (target hj (d ∘ j) hd hs)) δ

theorem conclude (hδ : 0 ≤ δ) {a : ℕ} (ha : a ≤ K)
    {c : Circuit (width I+m+a)} (hc : c.length ≤ K)
    {f : X → Bits m → ℂ} (h : Column input f a c)
    (he : ∀ x, ∑ z, ‖f x z - (Real.sqrt (d x z) : ℂ)‖^2 ≤ δ^2)
    (hb : ∀ x i, active x i = false → ∀ z, z i = true → f x z = 0) :
    Prepared input d active δ K := by
  refine ⟨a,ha,c,hc,f,h,he,hb,?_⟩
  intro J _ j hj hd hs
  exact realize hj c (f ∘ j) (fun i => h _) (d ∘ j) hd hs δ hδ (fun i => he _)

theorem Prepared.weaken (h : Prepared input d active δ K) (hK : K ≤ K') :
    Prepared input d active δ K' := by
  obtain ⟨a,ha,c,hc,h⟩ := h
  exact ⟨a,ha.trans hK,c,hc.trans hK,h⟩

theorem no_bits (input : X → I) (d : X → Bits 0 → ℝ) (active : X → Bits 0)
    (hs : ∀ x, ∑ z, d x z = 1) (hδ : 0 ≤ δ) :
    Prepared input d active δ K := by
  refine conclude hδ (a:=0) (Nat.zero_le _) (c:=[]) (Nat.zero_le _)
    (f:=fun _ _ => 1) ?_ ?_ (fun _ i => Fin.elim0 i)
  · intro x
    rw [Fintype.sum_unique,one_smul]
    exact congrArg (fun z : Bits 0 => NandCompiler.ket (NandCompiler.join
      (NandCompiler.join (code (input x)) z) (NandCompiler.zeros 0))) (Subsingleton.elim _ _)
  · intro x
    have hh := hs x
    rw [Fintype.sum_unique] at hh
    rw [Fintype.sum_unique,hh]
    simp [sq_nonneg]

end FourierSchur.COne

end
end

-- Small Prepare Law
section

/-! Lemma A.7. A nonnegative table of dyadic underestimates can be used
without repairing its entries. Conditional ratios of its subtree masses
prepare the normalized table. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.SmallPrepare
open Model BitCircuit Finset COneError
open scoped Classical
variable {N L : ℕ}

abbrev digits (N : ℕ) := Nat.clog 2 N
abbrev Addr (N : ℕ) := Bits (digits N)
def precision (L : ℕ) := 12*L+3
abbrev Scores (N L : ℕ) := Fin N → BitVec (precision L+1)

def spread (d : Fin N → ℝ) (y : Addr N) : ℝ :=
  ∑ j, if code j = y then d j else 0

theorem spread_at (d : Fin N → ℝ) (i : Fin N) : spread d (code i) = d i := by
  have e (j : Fin N) : code j = code i ↔ j = i :=
    ⟨fun h => Encoding.inj h, fun h => by rw [h]⟩
  simp [spread,e]

theorem spread_nonneg {d : Fin N → ℝ} (hd : ∀ j, 0 ≤ d j) (y : Addr N) : 0 ≤ spread d y :=
  sum_nonneg (fun j _ => by split <;> simp [hd])

theorem spread_mono {d e : Fin N → ℝ} (hd : ∀ j, d j ≤ e j) (y : Addr N) :
    spread d y ≤ spread e y :=
  sum_le_sum (fun j _ => by split <;> simp [hd])

theorem spread_sum (d : Fin N → ℝ) : ∑ y, spread d y = ∑ j, d j := by
  unfold spread
  rw [sum_comm]
  simp

theorem spread_filter (d : Fin N → ℝ) (P : Addr N → Prop) [DecidablePred P] :
    ∑ y with P y, spread d y = ∑ j, if P (code j) then d j else 0 := by
  unfold spread
  rw [sum_comm]
  simp

def weight (x : Scores N L) (j : Fin N) : ℝ := ((x j).toNat:ℝ) / 2^precision L
def mass (x : Scores N L) : ℝ := ∑ j, weight x j
def law (x : Scores N L) (y : Addr N) : ℝ := spread (weight x) y / mass x

theorem weight_nonneg (x : Scores N L) (j : Fin N) : 0 ≤ weight x j := by
  unfold weight
  positivity

theorem law_nonneg (x : Scores N L) (y : Addr N) : 0 ≤ law x y :=
  div_nonneg (spread_nonneg (weight_nonneg x) _) (sum_nonneg (fun j _ => weight_nonneg x j))

theorem law_sum (x : Scores N L) (hx : 0 < mass x) : ∑ y, law x y = 1 := by
  unfold law
  simp only [← sum_div,spread_sum]
  exact div_self hx.ne'

def Estimate (x : Scores N L) (d : Fin N → ℝ) : Prop :=
  ∀ j, 0 ≤ d j - weight x j ∧ d j - weight x j ≤ 2*(N:ℝ) / 2^precision L

theorem gap (x : Scores N L) (d : Fin N → ℝ) (hs : ∑ j, d j = 1) (he : Estimate x d) :
    0 ≤ 1 - mass x ∧ 1 - mass x ≤ ((N:ℝ)*scale L)^2 / 4 := by
  have ht : (1:ℝ)-mass x = ∑ j, (d j - weight x j) := by rw [sum_sub_distrib, hs]; rfl
  rw [ht]
  refine ⟨sum_nonneg (fun j _ => (he j).1), ?_⟩
  refine (sum_le_sum (fun j _ => (he j).2)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, scale_square]
  rw [precision, pow_add, Nat.mul_comm 12 L, pow_mul, inv_pow]
  ring

theorem mass_pos (hN : N ≤ 2^L) (x : Scores N L) (d : Fin N → ℝ)
    (hs : ∑ j, d j = 1) (he : Estimate x d) : 0 < mass x := by
  have ht : (N:ℝ)*scale L ≤ 1 := by
    rw [scale,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact (show (N:ℝ) ≤ 2^L by exact_mod_cast hN).trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  have hm : 0 ≤ (N:ℝ)*scale L := mul_nonneg (Nat.cast_nonneg _) (scale_pos L).le
  nlinarith [(gap x d hs he).2]

theorem sqrt_bound {u v w : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hw : u ≤ w) :
    (Real.sqrt v - Real.sqrt w)^2 ≤ v+w-2*u := by
  have hv' := Real.sqrt_le_sqrt hv
  have hw' := Real.sqrt_le_sqrt hw
  have ht := mul_le_mul hv' hw' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← sq, Real.sq_sqrt hu] at ht
  nlinarith [Real.sq_sqrt (hu.trans hv), Real.sq_sqrt (hu.trans hw)]

theorem close (x : Scores N L) (d : Fin N → ℝ)
    (hs : ∑ j, d j = 1) (he : Estimate x d) (hx : 0 < mass x) :
    ∑ y, (Real.sqrt (spread d y) - Real.sqrt (law x y))^2 ≤ ((N:ℝ)*scale L)^2 := by
  have hu := spread_nonneg (weight_nonneg x)
  have hv := spread_mono (fun j => sub_nonneg.mp (he j).1)
  have hm := gap x d hs he
  have hw (y : Addr N) : spread (weight x) y ≤ law x y := by
    rw [law, le_div_iff₀ hx]
    exact mul_le_of_le_one_right (hu _) (sub_nonneg.mp hm.1)
  refine (sum_le_sum (fun y _ => sqrt_bound (hu y) (hv y) (hw y))).trans ?_
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, spread_sum, hs, law_sum x hx, spread_sum]
  unfold mass at hm
  linarith

end FourierSchur.SmallPrepare

end
end

-- Small Young Model
section

/-! A.7. Identify the ideal two-cell reflection with the Young action.
At a blocked pair the coefficient of the invalid swapped word is zero. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.SmallYoung
open Tableaux SmallValid Model NandCompiler BitCircuit YoungForm
open YoungRotation (cosine sine)
open scoped Classical
variable {k : ℕ} {i j : Fin k}

def input (z : FourierLabel k → ℂ) : Space (width (Label k)) :=
  ∑ L, z L • ket (code (label L))

def column (i j : Fin k) (c s : BitVec (w k) → ℝ) (L : FourierLabel k) :
    Space (width (Label k)) :=
  (diag c (coord i j (label L)) : ℂ) • ket (code (label L)) +
    (s (mag (coord i j (label L))) : ℂ) • ket (code (rawFlip i j (label L)))

def image (i j : Fin k) (c s : BitVec (w k) → ℝ) (z : FourierLabel k → ℂ) :=
  ∑ L, z L • column i j c s L

theorem values (q : Pair k) (h : ax q ≠ 0) :
    diag cosine q = (ax q : ℝ)⁻¹ ∧
    sine (mag q) = Real.sqrt (1 - ((ax q : ℝ)⁻¹)^2) := by
  have hm : 1 ≤ (ax q).natAbs := by omega
  have cv : cosine (mag q) = |(ax q : ℝ)|⁻¹ := by
    rw [cosine,mag_val,max_eq_right hm,one_div]
    congr 1
    rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
  simp only [diag,sine,cv,negative]
  by_cases hs : ax q < 0
  · rw [if_pos hs,abs_of_neg (show (ax q : ℝ) < 0 by exact_mod_cast hs)]
    simp
  · rw [if_neg hs,abs_of_nonneg (show (0:ℝ) ≤ ax q by exact_mod_cast le_of_not_gt hs)]
    exact ⟨rfl,rfl⟩

theorem column_eq (h : i.val+1 = j.val) (r : Shape k) (T Q : SYT r) :
    (∑ P : SYT r, (generator r i j P T : ℂ) •
      ket (code (label (k:=k) ⟨r,P,Q⟩))) = column i j cosine sine ⟨r,T,Q⟩ := by
  have val := values (coord i j (label (k:=k) ⟨r,T,Q⟩)) (axial_ne_zero T h)
  rw [column,val.1,val.2,coord_ax]
  by_cases hs : CanSwap T i j
  · let U : SYT r := ⟨T.val.trans (Equiv.swap i j),hs⟩
    have he (P : SYT r) :
        P.val = T.val.trans (Equiv.swap i j) ↔ P = U := by
      exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    have eu : label (k:=k) ⟨r,U,Q⟩ =
        rawFlip i j (label (k:=k) ⟨r,T,Q⟩) := by
      simp [U,label,SmallValid.path,rawFlip,Function.comp_def]
    simp [generator,he,apply_ite Complex.ofReal,add_smul,ite_smul,
      Finset.sum_add_distrib,eu]
  · simp_rw [generator_blocked T h hs]
    rcases blocked_axial T h hs with ⟨_,e⟩ | ⟨_,e⟩ <;>
      norm_num [e,apply_ite Complex.ofReal,ite_smul]

theorem action_eq (h : i.val+1 = j.val) (z : FourierLabel k → ℂ) :
    input (SmallFourier.action (Equiv.swap i j) z) = image i j cosine sine z := by
  rw [input,image,Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro Q _
  simp only [SmallFourier.action,(young _).adjacent _ _ _ h,Finset.sum_smul]
  trans ∑ T : SYT r, ∑ P : SYT r, ((generator r i j P T : ℂ) * z ⟨r,T,Q⟩) •
    ket (code (label (k:=k) ⟨r,P,Q⟩))
  · exact Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f := fun P T : SYT r =>
      ((generator r i j P T : ℂ) * z ⟨r,T,Q⟩) • ket (code (label (k:=k) ⟨r,P,Q⟩)))
  apply Finset.sum_congr rfl
  intro T _
  rw [← column_eq h,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [smul_smul,mul_comm]

end FourierSchur.SmallYoung

end
end

-- Young Rotation Error
section

/-! # Lemma A.7. Entrywise error for the two columns of Young's reflection -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.YoungRotation
open Real COneRotation
variable {L w p : ℕ}

theorem square_root {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (he : |x-y| ≤ u^2) : |√x-√y| ≤ u := by
  apply (sq_le_sq₀ (abs_nonneg _) hu).mp
  rw [sq_abs]
  have hh := abs_le.mp he
  have hs := Real.sq_sqrt hx
  have ht := Real.sq_sqrt hy
  rcases le_total (√x) (√y) with h|h
  · nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (Real.sqrt_nonneg y) (sub_nonneg.mpr h)]

def radius (L : ℕ) := (((2:ℝ)^L)⁻¹)^6

theorem radius_sq (L : ℕ) : radius L ^ 2 = ((2:ℝ)^L)⁻¹^12 := by
  rw [radius,← pow_mul]

theorem shrink (hp : p+1 ≤ L) : radius L + radius L ≤ ((2:ℝ)^p)⁻¹ := by
  have h : radius L ≤ ((2:ℝ)^(p+1))⁻¹ := by
    rw [radius,inv_pow,← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [pow_succ,mul_inv] at h
  linarith

theorem root_error (hw : w ≤ L) (x : BitVec w) :
    |√(clip (probability L x)) - cosine x| ≤ radius L ∧
    |√(1 - clip (probability L x)) - sine x| ≤ radius L := by
  have hh : |clip (probability L x) - cosine x^2| ≤ radius L^2 := by
    refine (clip_error hw x).trans ?_
    rw [radius_sq,inv_pow,← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold frac; omega))
  have hp := clip_range (probability L x)
  have hc : cosine x ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (cos_range x).1 (cos_range x).2 2).trans (by norm_num)
  have hu : 0 ≤ radius L := by unfold radius; positivity
  constructor
  · simpa only [Real.sqrt_sq (cos_range x).1] using square_root hp.1 (sq_nonneg _) hu hh
  · apply square_root (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hc) hu
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hh

theorem entry_error (x : Word L) (t : ℝ)
    (h : |t - target x| ≤ 4*((2:ℝ)^prec L)⁻¹) :
    |Real.cos (2*t) - √(clip x)| ≤ radius L ∧
    |Real.sin (2*t) - √(1-clip x)| ≤ radius L := by
  have he := amplitude_error x t h
  simp only [Fintype.sum_bool,amplitude,ideal,if_false,if_true,Bool.false_eq_true,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [← radius_sq] at he
  have hu : 0 ≤ radius L := by unfold radius; positivity
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) hu).mp
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans he
  · apply (sq_le_sq₀ (abs_nonneg _) hu).mp
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans he

theorem accuracy (hw : w ≤ L) (hp : p+1 ≤ L) (x : BitVec w) (t : ℝ)
    (h : |t - target (probability L x)| ≤ 4*((2:ℝ)^prec L)⁻¹) :
    |Real.cos (2*t) - cosine x| ≤ ((2:ℝ)^p)⁻¹ ∧
    |Real.sin (2*t) - sine x| ≤ ((2:ℝ)^p)⁻¹ := by
  obtain ⟨hc,hs⟩ := entry_error _ t h
  obtain ⟨hc',hs'⟩ := root_error hw x
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add hc hc').trans (shrink hp)),
    (abs_sub_le _ _ _).trans ((add_le_add hs hs').trans (shrink hp))⟩

end FourierSchur.YoungRotation

end
end

-- Schur Pad Scan
section

/-! Lemma 3.1. A scan of the live column coordinates finds the width
of the original first row. Each further entry extends that row by one. -/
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

abbrev Digit (n : ℕ) := BitVec (digits n)

def raw (p : Pairs n) (i : Slot n) : Digit n :=
  toBits (FourierCode.fields (FourierCode.pairs p) i)

def frame (p : Pairs n) : Frame n := ⟨raw p⟩

theorem frame_code (p : Pairs n) :
    code (frame p) = (FourierCode.code n).output p := by
  funext q
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Slot n × Fin (digits n) ≃ Fin _).surjective q
  change SchurCode.pack (fun i => code (raw p i)) (finProdFinEquiv (i,j)) = _
  rw [SchurCode.pack_bit]
  change (raw p i).getLsbD j.val = _
  rw [raw,← BitVec.testBit_toNat,toBits_val]
  symm
  apply FourierCode.at_bit
  change j.val + digits n * i.val = _
  rw [Nat.mul_comm]
  rfl

theorem raw_live (p : Pairs n) (i : Fin n) (z : Fin 4) (hi : i.val < p.1.val) :
    (raw p (slot i z)).toNat = (FourierCode.coords p.2 ⟨i.val,hi⟩ z).val := by
  rw [raw,toBits_val]
  exact FourierCode.pair_record p.1 p.2 i hi z

def running (p : Pairs n) : ℕ → ℕ
  | 0 => 0
  | i+1 => if h : i < p.1.val then
      max (running p i) ((col (p.2.2.1.val.symm ⟨i,h⟩)).val + 1)
    else running p i + 1

theorem column_lt (p : Pairs n) (i : Fin p.1.val) :
    (col (p.2.2.1.val.symm i)).val < Tableaux.width p.2.1 :=
  Finset.le_sup (f:=fun x : Fin p.1.val × Fin p.1.val => x.2.val+1)
    (p.2.2.1.val.symm i).property

theorem width_limit (p : Pairs n) : Tableaux.width p.2.1 ≤ p.1.val :=
  Finset.sup_le fun x _ => x.2.isLt

theorem running_upper (p : Pairs n) (i : ℕ) (hi : i ≤ p.1.val) :
    running p i ≤ Tableaux.width p.2.1 := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [running,dif_pos (show i < p.1.val from hi)]
    exact max_le (ih (by omega)) (column_lt p ⟨i,hi⟩)

theorem running_lower (p : Pairs n) (i : ℕ) (hi : i ≤ p.1.val)
    (j : Fin p.1.val) (hj : j.val < i) :
    (col (p.2.2.1.val.symm j)).val < running p i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [running,dif_pos (show i < p.1.val from hi)]
    by_cases e : j.val = i
    · have he : j = ⟨i,hi⟩ := Fin.ext e
      subst j
      exact Nat.le_max_right _ _
    · exact (ih (by omega) (by omega)).trans_le (le_max_left _ _)

theorem running_length (p : Pairs n) : running p p.1.val = Tableaux.width p.2.1 := by
  refine le_antisymm (running_upper p _ le_rfl) (Finset.sup_le ?_)
  intro x hx
  let c : Cell p.2.1 := ⟨x,hx⟩
  have h := running_lower p _ le_rfl (p.2.2.1.val c) (p.2.2.1.val c).isLt
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem running_tail (p : Pairs n) (i : ℕ) (h : p.1.val ≤ i) :
    running p i = Tableaux.width p.2.1 + (i-p.1.val) := by
  induction i, h using Nat.le_induction with
  | base => rw [running_length,Nat.sub_self,add_zero]
  | succ i hi ih =>
    rw [running,dif_neg (not_lt.mpr hi),ih]
    omega

theorem running_le (p : Pairs n) (i : ℕ) (hi : i ≤ n) : running p i ≤ n := by
  have h := width_limit p
  by_cases e : p.1.val ≤ i
  · rw [running_tail p i e]
    omega
  · exact (running_upper p i (by omega)).trans (by omega)

def state (p : Pairs n) (i : ℕ) : Digit n := BitVec.ofNat _ (running p i)

theorem digit_bound (n : ℕ) : n < 2^digits n := Nat.le_pow_clog (by decide) (n+1)

theorem state_val (p : Pairs n) (i : Fin n) : (state p i.val).toNat = running p i.val := by
  rw [state,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  exact (running_le p i.val i.isLt.le).trans_lt (digit_bound n)

end FourierSchur.SchurPad

end
end

-- Hodge Permute
section

/-! Lemma 5.2. Exact clean preparation and erasure of the permutation
register on all padded sizes and all sorted column lists at once. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgePermute
open Coset CosetCode BitCircuit RoutingCircuit
open CosetRoute (small)
open Model NandCompiler
variable {X : Type} {N d v : ℕ}

abbrev In (N d v : ℕ) := Letters N v × Letters N d × Fisher.Vec (w N)
abbrev Out (N d v : ℕ) := Letters N v × Letters N d

def forwardCost (N d : ℕ) := 2 + sortCost N d + sortCost N d
def backwardCost (N d v : ℕ) := orderCost N d v + (2 + sortCost N d + 2^w N*2)

theorem forward [NeZero d] (hN : 2 ≤ N) (m : X → Letters N v) (x : X → Letters N d)
    (p : X → Perm N) :
    From (fun z => (m z,x z,images (p z))) (fun z => (m z,x z ∘ p z)) (forwardCost N d) := by
  have h := From.self (fun z => (m z,x z,images (p z)))
  have hi := CosetRoute.inverse d hN p (CosetRoute.read h.snd.snd)
  have hs := From.self (fun z => (small (p z)⁻¹,x z))
  have hw := CosetRoute.route_on hN (Nat.le_add_right (w d) (w N))
    (fun z => (p z)⁻¹) x hs.fst hs.snd
  have hr := h.fst.pair ((hi.pair h.snd.fst).trans hw)
  simp only [Nat.zero_add,Nat.add_zero,move,inv_inv] at hr
  exact hr

theorem backward [NeZero d] [NeZero v] (hN : 2 ≤ N)
    (m : X → Letters N v) (x : X → Letters N d) (p : X → Perm N)
    (hm : ∀ z, m z ∘ p z = m z) (hx : ∀ z, StrictMono (key (m z) (x z))) :
    From (fun z => (m z,x z ∘ p z)) (fun z => (m z,x z,images (p z)))
      (backwardCost N d v) := by
  have hs := ordered hN m x p hm hx
  have h := From.self (fun z => (x z,small (p z)⁻¹))
  have hi := CosetRoute.inverse d hN (fun z => (p z)⁻¹) h.snd
  simp only [inv_inv] at hi
  have hp := hi.trans (CosetRoute.full (g := p) (From.self _))
  have hr := (From.self (fun z => (m z,x z ∘ p z))).fst.pair (hs.trans (h.fst.pair hp))
  simp only [Nat.zero_add] at hr
  exact hr

def budget (N d v : ℕ) :=
  10000000000*N*(w (d+N) + w (v+N) + w N + 1)^3

theorem width_pair (N d v : ℕ) :
    width (In N d v) + width (Out N d v) =
      N*w v + (N*w d+2^w N*w N) + (N*w v+N*w d) := by
  change Fintype.card (Fin N)*w v + (Fintype.card (Fin N)*w d +
      Fintype.card (Fin (2^w N))*w (2^w N)) +
      (Fintype.card (Fin N)*w v + Fintype.card (Fin N)*w d) = _
  rw [Fintype.card_fin,Fintype.card_fin,show w (2^w N) = w N from Nat.clog_pow 2 _ (by decide)]

theorem budget_bound (hN : 2 ≤ N) (d v : ℕ) :
    192*(forwardCost N d+backwardCost N d v)+3*(width (In N d v)+width (Out N d v)) ≤
    10000000000*N*(w d + w v + w N + 1)^3 := by
  let t := w d + w v + w N + 1
  have ht : 1 ≤ t := by unfold t; omega
  have hw : 2^w N ≤ 2*N := by
    have h := Primitives.width_clog_lt N hN
    rw [Primitives.width_pow] at h
    exact h.le
  have hn : N ≤ N*t := Nat.le_mul_of_pos_right N ht
  have hn' : N*t ≤ N*t^3 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have hd : N*w d ≤ N*t := Nat.mul_le_mul_left _ (by unfold t; omega)
  have hv : N*w v ≤ N*t := Nat.mul_le_mul_left _ (by unfold t; omega)
  have hp : 2^w N*w N ≤ 2*(N*t) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul hw (by unfold t; omega)
  have hs : sortCost N d ≤ 1000000*N*t^3 := by
    unfold sortCost
    rw [show t^3 = t*t^2 by ring,← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by unfold t; omega))
      (Nat.pow_le_pow_left (by unfold t; omega) _)
  have ho : orderCost N d v ≤ 2 + (2*N*2 + 1000*N*t^3) := by
    unfold orderCost HodgePermuteSort.charge
    apply Nat.add_le_add_left
    apply Nat.add_le_add_left
    rw [show 1000*N*t^3 = (2*N*t^2)*(500*t) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold t; omega) _))
      (by unfold t; omega)
  rw [width_pair]
  unfold forwardCost backwardCost
  change _ ≤ 10000000000*N*t^3
  rw [mul_assoc 10000000000 N]
  rw [mul_assoc 1000000 N] at hs
  rw [mul_assoc 1000 N] at ho
  omega

theorem reach (hN : 2 ≤ N) (k : X → ℕ) (hk : ∀ z, k z ≤ N)
    (m : ∀ z, Tableaux.Word (k z) v) (x : ∀ z, Tableaux.Word (k z) d)
    (p : ∀ z, RectSpec.Stab (m z)) (hm : ∀ z, Monotone (m z))
    (hx : ∀ z i j, i < j → m z i = m z j → x z i < x z j) :
    Reach (fun z => ket (code (CosetPad.pad (hk z) (m z),CosetPad.pad (hk z) (x z),
        images (CosetPad.perm (hk z) (p z).val))))
      (fun z => ket (code (CosetPad.pad (hk z) (m z),
        CosetPad.pad (hk z) (x z ∘ (p z).val)))) (budget N d v) := by
  let _ : NeZero (d+N) := ⟨by omega⟩
  let _ : NeZero (v+N) := ⟨by omega⟩
  let a := fun z => CosetPad.pad (hk z) (m z)
  let b := fun z => CosetPad.pad (hk z) (x z)
  let g := fun z => CosetPad.perm (hk z) (p z).val
  have ha (z : X) : a z ∘ g z = a z := by
    unfold a g
    rw [CosetPad.pad_comp,(p z).property]
  have hb (z : X) : StrictMono (key (a z) (b z)) :=
    strict_pad (hk z) (m z) (x z) (hm z) (hx z)
  have h := Reach.of_from (forward hN a b g) (backward hN a b g ha hb)
  have hh := h.mono (budget_bound hN (d+N) (v+N))
  simp only [a,b,g,CosetPad.pad_comp] at hh
  exact hh

end FourierSchur.HodgePermute

end
end

-- Query Scan Bounded
section

/-! # Section 6.1. Two bounded sweeps on a stable permutation -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QueryScan
open RoutingCircuit RoutingRecord Capacity BitCircuit
open CosetCode (address Addr)
variable {n w : ℕ} {X A B : Type} [Encoding A] [Encoding B]

theorem sweep (a : X → A) (v : X → Fin n → B) (seed : B) (q : ℕ)
    (h₀ : ∀ i : Fin n, i.val = 0 → From a (fun x => v x i) q)
    (hs : ∀ i j : Fin n, i.val+1 = j.val →
      From (fun x => (a x,v x i)) (fun x => v x j) q) :
    From a v (2+n*q) := by
  let f (x : X) (i : ℕ) : B := if h : 0 < i ∧ i ≤ n then v x ⟨i-1,by omega⟩ else seed
  have he (x : X) (i : ℕ) (hi : i < n) : f x (i+1) = v x ⟨i,hi⟩ := by
    unfold f
    rw [dif_pos (by omega)]
    exact congrArg (v x) (Fin.ext (by simp))
  have h : From a (fun x => RoutingNetwork.take (n+1) (f x)) (2+n*q) := by
    apply PrefixCircuit.scan
    · exact ⟨_,HasCost.const _ seed,fun _ => by simp [f]⟩
    intro i hi
    simp only [he _ _ hi]
    cases i with
    | zero => exact ((From.self _).fst.trans (h₀ ⟨0,hi⟩ rfl)).weaken (by omega)
    | succ i =>
      simp only [he _ i (by omega)]
      exact hs _ _ rfl
  apply h.trans (t:=0)
  apply From.wires
  intro i
  exact SparseLookup.from_eq ((From.self _).get i.succ) (fun x => he x i.val i.isLt)

theorem backwards (a : X → A) (v : X → Fin n → B) (seed : B) (q : ℕ)
    (h₀ : ∀ i : Fin n, i.val+1 = n → From a (fun x => v x i) q)
    (hs : ∀ i j : Fin n, i.val+1 = j.val →
      From (fun x => (a x,v x j)) (fun x => v x i) q) :
    From a v (2+n*q) := by
  let r := fun x (i : Fin n) => v x i.rev
  have h : From a r (2+n*q) := by
    refine sweep a r seed q ?_ ?_
    · intro i hi
      exact h₀ i.rev (by rw [Fin.val_rev]; omega)
    · intro i j hij
      exact hs j.rev i.rev (by rw [Fin.val_rev,Fin.val_rev]; omega)
  apply h.trans (t:=0)
  apply From.wires
  intro i
  exact SparseLookup.from_eq ((From.self _).get i.rev) (fun x =>
    congrArg (v x) (Fin.rev_rev _))

def stepCost (n w : ℕ) := 100*(w + bits n + 1)
def charge (n w : ℕ) := 2 + n*stepCost n w
def side (z : Input n w) (i : Fin n) := (z i).2
def frame (z : Input n w) :=
  (here z,side z ∘ perm z,CosetRoute.small (perm z))
def names (z : Input n w) (i : Fin n) := address (pair z (perm z i))

def seen (b : Bool) (z : Input n w) (i : Fin n) := idx n (before z (perm z i) b)
def full (b : Bool) (z : Input n w) (i : Fin n) := idx n (freq z (perm z i) b)
def partials (b : Bool) (z : Input n w) := (frame z,seen b z)

theorem key_cmp (w : ℕ) : Compare (Word w) (4*w+5) := by
  have h := fin_compare (2^w)
  rw [Nat.clog_pow 2 _ (by decide)] at h
  exact h

theorem address_width (n : ℕ) : width (Addr n) ≤ bits n := by
  rw [SortedJoin.width_word]
  exact Nat.clog_mono_right _ (by omega : n ≤ 2*n+1)

theorem names_cost (n w : ℕ) :
    From (@frame n w) names (charge n w) := by
  apply sweep frame names 0 (stepCost n w)
  · intro i hi
    have h (z : Input n w) : names z i = address (perm z i) :=
      congrArg address (first_spec z (i:=i) (fun j hj => by omega)).1
    simp only [h]
    exact ((From.self _).snd.snd.get i).weaken (Nat.zero_le _)
  intro i j hij
  have h := From.self (fun z : Input n w => (frame z,names z i))
  have hcmp := (h.fst.fst.get j).compare (h.fst.fst.get i) (key_cmp w)
  refine SparseLookup.from_eq ((hcmp.select (h.fst.snd.snd.get j) h.snd).weaken
    (t:=stepCost n w) (by have := address_width n; unfold stepCost; omega)) ?_
  intro z
  change (if decide (here z i < here z j) then address (perm z j) else names z i) = names z j
  simp only [decide_eq_true_eq,names,(piece z hij).1,apply_ite address]

theorem plus_cost {u : Input n w → A} (i : Fin n) (b : Bool)
    (hc : From u (fun z => seen b z i) 0)
    (hs : From u (fun z => side z (perm z i)) 0) :
    From u (fun z => idx n (through z (perm z i) b)) (20*bits n+20) := by
  have he := PrefixCircuit.gate (fun x _ => decide (x = b)) hs hs
  have h₁ : From u (fun _ => idx n 1) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have h₀ : From u (fun _ => idx n 0) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have h := (he.pair (h₁.pair h₀)).map (RoutingCircuit.select (Index n))
  have h' := (hc.pair h).map (CapacityInput.auxiliary_cost n)
  have hw : width (Index n) = bits n := rfl
  refine SparseLookup.from_eq (h'.weaken (t:=20*bits n+20)
    (by rw [hw]; change 0 + (0+0+1+(2+2)+bits n*3) + (13*bits n+11) ≤ _; omega)) ?_
  intro z
  have hle := through_le z (perm z i) b
  rw [add] at hle ⊢
  simp only [side,seen]
  by_cases he : (z (perm z i)).2 = b
  · rw [if_pos he] at hle
    simpa [he] using CapacityInput.auxiliary_eq (m:=n) (before z (perm z i) b) 1 (by omega)
  · rw [if_neg he] at hle
    simpa [he] using CapacityInput.auxiliary_eq (m:=n) (before z (perm z i) b) 0 (by omega)

theorem seen_cost (n w : ℕ) (b : Bool) :
    From (@frame n w) (seen b) (charge n w) := by
  apply sweep frame (seen b) 0 (stepCost n w)
  · intro i hi
    have h (z : Input n w) : seen b z i = idx n 0 :=
      congrArg (idx n) ((first_spec z (i:=i) (fun j hj => by omega)).2 b)
    simp only [h]
    exact ⟨_,(HasCost.const _ _).mono (by unfold stepCost; omega),fun _ => rfl⟩
  intro i j hij
  let u := fun z : Input n w => (frame z,seen b z i)
  have h := From.self u
  have cmp := (h.fst.fst.get j).compare (h.fst.fst.get i) (key_cmp w)
  have plus := plus_cost i b h.snd (h.fst.snd.fst.get i)
  have hz : From u (fun _ => idx n 0) 2 := ⟨_,HasCost.const _ _,fun _ => rfl⟩
  have hw : width (Index n) = bits n := rfl
  have h' := (cmp.pair (hz.pair plus)).map (RoutingCircuit.select (Index n))
  refine SparseLookup.from_eq (h'.weaken (t:=stepCost n w) (by rw [hw]; unfold stepCost; omega)) ?_
  intro z
  change (if decide (here z i < here z j) then idx n 0 else idx n (through z (perm z i) b)) = seen b z j
  simp only [seen,(piece z hij).2.1,apply_ite (idx n),decide_eq_true_eq]

theorem full_cost (n w : ℕ) (b : Bool) :
    From (@partials n w b) (full b) (charge n w) := by
  apply backwards (partials b) (full b) 0 (stepCost n w)
  · intro i hi
    have h := From.self (@partials n w b)
    have plus := plus_cost i b (h.snd.get i) (h.fst.snd.fst.get i)
    refine SparseLookup.from_eq (plus.weaken (t:=stepCost n w) (by unfold stepCost; omega)) ?_
    intro z
    rw [full,last_spec z (i:=i) (fun j hj => by omega)]
  intro i j hij
  let u := fun z : Input n w => (partials b z,full b z j)
  have h := From.self u
  have cmp := (h.fst.fst.fst.get j).compare (h.fst.fst.fst.get i) (key_cmp w)
  have plus := plus_cost i b (h.fst.snd.get i) (h.fst.fst.snd.fst.get i)
  have hw : width (Index n) = bits n := rfl
  have h' := (cmp.pair (plus.pair h.snd)).map (RoutingCircuit.select (Index n))
  refine SparseLookup.from_eq (h'.weaken (t:=stepCost n w) (by rw [hw]; unfold stepCost; omega)) ?_
  intro z
  change (if decide (here z i < here z j) then idx n (through z (perm z i) b)
    else full b z j) = full b z i
  simp only [full,(piece z hij).2.2,apply_ite (idx n),decide_eq_true_eq]

theorem both_cost (n w : ℕ) (b : Bool) :
    From (@frame n w) (full b) (2*charge n w) := by
  exact (((From.self _).pair (seen_cost n w b)).trans (full_cost n w b)).weaken (by omega)

end FourierSchur.QueryScan

end
end

-- Tensor Call Control
section

/-! # Section 8. One circuit acting on every matrix branch coherently -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorCall
open Model NandCompiler Control
open ShuffleLift (slot slot_block slot_run)
open GridFlagAux (turn)
open SchurFront (VariableInput)
open scoped Classical InnerProductSpace

abbrev Mat (a : ℕ) := Matrix (Fin a) (Fin a) ℂ

/-- Coherent input and exact output. A promise may restrict the choices
of matrix on each occupied classical control value. -/
structure Data (l a : ℕ) (I : Type) [Fintype I] (P : I → Mat a → Prop) where
  U : I → Mat a
  weight : I → ℂ
  norm : ∑ i, ‖weight i‖^2 = 1
  src : I → VariableInput l a
  dst : I → VariableInput l a
  promise : ∀ i, weight i ≠ 0 → P i (U i)
  step : ∀ i, weight i ≠ 0 → ∀ k, (dst i).val k =
    SlotBlocks.tensor k.val (U i) ((src i).val k)

variable {I X : Type} [Fintype I] {l a t n m N : ℕ} {B δ : ℝ}

def controlled (p : I → Bits t) (v : I → Space n) (μ : I → ℂ) : Space (t+n) :=
  ∑ i, μ i • slot (turn (flat t n)) (p i) (v i)

theorem controlled_norm (p : I → Bits t) (hp : Function.Injective p) (v : I → Space n)
    (μ : I → ℂ) : ‖controlled p v μ‖^2 = ∑ i, ‖μ i‖^2 * ‖v i‖^2 := by
  rw [controlled,UniformDigit.pythagoras]
  · simp only [norm_smul,LinearIsometry.norm_map,mul_pow]
  intro i j hij
  let e := turn (flat t n)
  rw [inner_smul_left,inner_smul_right,← (split e).inner_map_map,PiLp.inner_apply]
  suffices (∑ k, ⟪split e (slot e (p i) (v i)) k,
      split e (slot e (p j) (v j)) k⟫_ℂ) = 0 by
    rw [this,mul_zero,mul_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [slot_block,slot_block]
  by_cases hk : k = p i
  · simp [hk,hp.ne hij]
  simp [hk]

theorem controlled_branch {P : I → Mat a → Prop} (w : Data l a I P) (i : I)
    (hi : w.weight i ≠ 0) (r : Key l) :
    SlotBlocks.tensor r.1.val (w.U i) (block (w.src i) r) = block (w.dst i) r :=
  block_action _ _ _ (w.step i hi) r

theorem controlled_error (p : I → Bits t) (hp : Function.Injective p)
    (c : Circuit N) (hx : n ≤ N) (hy : m ≤ N) (hδ : 0 ≤ δ)
    (u : I → Space n) (v : I → Space m) (μ : I → ℂ)
    (hμ : ∑ i, ‖μ i‖^2 = 1)
    (h : ∀ i, μ i ≠ 0 → ‖run c (ReachPad hx (u i)) - ReachPad hy (v i)‖ ≤ δ) :
    ‖run (place (turn (flat t N)) c)
        (ReachPad (Nat.add_le_add_left hx t) (controlled p u μ)) -
        ReachPad (Nat.add_le_add_left hy t) (controlled p v μ)‖ ≤ δ := by
  let error (i : I) := run c (ReachPad hx (u i)) - ReachPad hy (v i)
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  have he :
      run (place (turn (flat t N)) c)
          (ReachPad (Nat.add_le_add_left hx t) (controlled p u μ)) -
          ReachPad (Nat.add_le_add_left hy t) (controlled p v μ) = controlled p error μ := by
    simp only [controlled,map_sum,map_smul,← Finset.sum_sub_distrib,← smul_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Reach.pad_front hx,Reach.pad_front hy,slot_run]
    simp only [error,map_sub]
  rw [he,controlled_norm p hp]
  calc
    _ ≤ ∑ i, ‖μ i‖^2 * δ^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : μ i = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2)
        (sq_nonneg _)
    _ = δ^2 := by rw [← Finset.sum_mul,hμ,one_mul]

theorem controlled_circuit (p : I → Bits t) (hp : Function.Injective p)
    (u : X → Space n) (v : X → Space m) (hδ : 0 ≤ δ)
    (h : RoutedBoth u v B δ) :
    ∃ N, ∃ hx : t+n ≤ N, ∃ hy : t+m ≤ N, ∃ c : Circuit N, (c.length:ℝ) ≤ B ∧
    ∀ (x : I → X) (μ : I → ℂ), (∑ i, ‖μ i‖^2 = 1) →
      ‖run c (ReachPad hx (controlled p (u ∘ x) μ)) -
        ReachPad hy (controlled p (v ∘ x) μ)‖ ≤ δ := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  refine ⟨t+N,Nat.add_le_add_left hx t,Nat.add_le_add_left hy t,
    place (turn (flat t N)) c,by rw [place_length]; exact hc,fun x μ hμ => ?_⟩
  exact controlled_error p hp c hx hy hδ _ _ μ hμ fun i _ => (he (x i)).1

end FourierSchur.TensorCall

end
end

-- Tensor Pad
section

/-! # Section 8. Extend each row state by a distinguished padding row -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorPad
open Tableaux (Word height)
open TensorCall (Key rows block fits)
open SchurFront (VariableInput)
open scoped Classical

abbrev T (l a : ℕ) := {r : Key l // height r.2.1 ≤ a}

variable {l a : ℕ}

def tag (ha : 2 ≤ a) (t : T l a) : Coset.Sorted l (Fin (a+1)) :=
  ⟨fun i => if i.val < t.val.1.val then (rows ha t.val i).castSucc else Fin.last a, by
    intro i j hij
    by_cases hj : j.val < t.val.1.val
    · have hi : i.val < t.val.1.val := lt_of_le_of_lt hij hj
      simp only [if_pos hi,if_pos hj]
      exact TensorCall.rows_mono ha t.val t.property i j hij hj
    · simp only [if_neg hj]
      exact Fin.le_last _⟩

theorem tag_active (ha : 2 ≤ a) (t : T l a) (i : Fin l) (hi : i.val < t.val.1.val) :
    (tag ha t).val i = (rows ha t.val i).castSucc := by
  exact if_pos hi

theorem tag_unused (ha : 2 ≤ a) (t : T l a) (i : Fin l) (hi : t.val.1.val ≤ i.val) :
    (tag ha t).val i = Fin.last a := by
  exact if_neg (not_lt.mpr hi)

theorem tag_lt (ha : 2 ≤ a) (t : T l a) (i : Fin l) :
    ((tag ha t).val i).val < a ↔ i.val < t.val.1.val := by
  by_cases hi : i.val < t.val.1.val
  · rw [tag_active ha t i hi]
    exact iff_of_true (rows ha t.val i).isLt hi
  · rw [tag_unused ha t i (le_of_not_gt hi)]
    exact iff_of_false (lt_irrefl a) hi

variable [NeZero a]

def pad (t : T l a) (z : Word t.val.1.val a) : Word l a :=
  fun i => if h : i.val < t.val.1.val then z ⟨i.val,h⟩ else 0

theorem pad_eq (ha : 2 ≤ a) (t : T l a) (z : Word t.val.1.val a) :
    pad t z = TensorCall.word ha t.val z := rfl

theorem pad_at (t : T l a) (z : Word t.val.1.val a) (i : Fin t.val.1.val) :
    pad t z (Fin.castLE (fits t.val) i) = z i := by
  simp only [pad,Fin.val_castLE,dif_pos i.isLt,Fin.eta]

theorem pad_injective (t : T l a) : Function.Injective (pad t) := by
  intro v w h
  funext i
  exact (pad_at t v i).symm.trans ((congrFun h _).trans (pad_at t w i))

def f (x : VariableInput l a) (t : T l a) : Word l a → ℂ :=
  Function.extend (pad t) (block x t.val) (fun _ => 0)

theorem f_pad (x : VariableInput l a) (t : T l a) (z : Word t.val.1.val a) :
    f x t (pad t z) = block x t.val z :=
  (pad_injective t).extend_apply _ _ _

theorem f_off (x : VariableInput l a) (t : T l a) (z : Word l a) (hz : z ∉ Set.range (pad t)) :
    f x t z = 0 :=
  Function.extend_apply' _ _ _ hz

/-! ## Restrict the padded row stabilizer to the active prefix -/
open TensorOrbit (index)
open Coset (move Perm)

omit [NeZero a] in
theorem restrict_perm (ha : 2 ≤ a) (t : T l a) (g : Perm l)
    (hg : move g (tag ha t).val = (tag ha t).val) :
    ∃ σ : Perm t.val.1.val,
      (∀ i, g⁻¹ (Fin.castLE (fits t.val) i) = Fin.castLE (fits t.val) (σ i)) ∧
      move σ (index t.val.2.1) = index t.val.2.1 ∧
      ∀ i, (g⁻¹ i).val < t.val.1.val ↔ i.val < t.val.1.val := by
  have htag (i : Fin l) : (tag ha t).val (g⁻¹ i) = (tag ha t).val i := congrFun hg i
  have hlt (i : Fin l) : (g⁻¹ i).val < t.val.1.val ↔ i.val < t.val.1.val := by
    rw [← tag_lt ha t (g⁻¹ i),htag,tag_lt]
  let p : Fin t.val.1.val → Fin t.val.1.val := fun i =>
    ⟨(g⁻¹ (Fin.castLE (fits t.val) i)).val,(hlt _).mpr i.isLt⟩
  have hp : Function.Injective p := by
    intro i j h
    have hv := congrArg Fin.val h
    have he : g⁻¹ (Fin.castLE (fits t.val) i) = g⁻¹ (Fin.castLE (fits t.val) j) :=
      Fin.ext hv
    have hu := congrArg Fin.val ((g⁻¹ : Perm l).injective he)
    exact Fin.ext hu
  let σ : Perm t.val.1.val := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨hp,rfl⟩)
  have hs (i : Fin t.val.1.val) :
      g⁻¹ (Fin.castLE (fits t.val) i) = Fin.castLE (fits t.val) (σ i) := Fin.ext rfl
  refine ⟨σ,hs,?_,hlt⟩
  have hrow (i : Fin t.val.1.val) : index t.val.2.1 (σ i) = index t.val.2.1 i := by
    have h := htag (Fin.castLE (fits t.val) i)
    rw [hs,tag_active ha t (Fin.castLE (fits t.val) (σ i)) (σ i).isLt,
      tag_active ha t (Fin.castLE (fits t.val) i) i.isLt] at h
    have e := congrArg Fin.val h
    rw [Fin.val_castSucc,Fin.val_castSucc,
      TensorCall.row_at ha t.val t.property (Fin.castLE (fits t.val) (σ i)) (σ i).isLt,
      TensorCall.row_at ha t.val t.property (Fin.castLE (fits t.val) i) i.isLt] at e
    exact Fin.ext e
  funext i
  have e := (hrow (σ.symm i)).symm
  rw [Equiv.apply_symm_apply] at e
  exact e

theorem move_pad (t : T l a) (g : Perm l) (σ : Perm t.val.1.val)
    (hs : ∀ i, g⁻¹ (Fin.castLE (fits t.val) i) = Fin.castLE (fits t.val) (σ i))
    (hlt : ∀ i, (g⁻¹ i).val < t.val.1.val ↔ i.val < t.val.1.val)
    (z : Word t.val.1.val a) :
    move g (pad t z) = pad t (z ∘ σ) := by
  funext i
  change pad t z (g⁻¹ i) = _
  by_cases hi : i.val < t.val.1.val
  · let j : Fin t.val.1.val := ⟨i.val,hi⟩
    change pad t z (g⁻¹ (Fin.castLE (fits t.val) j)) = pad t (z ∘ σ) (Fin.castLE (fits t.val) j)
    simp only [hs,pad_at,Function.comp_apply]
  · simp only [pad,dif_neg hi,dif_neg (mt (hlt i).mp hi)]

theorem fixed (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) :
    TensorFiber.Fixed (tag ha t) (f x t) := by
  intro g hg y
  obtain ⟨σ,hs,hrow,hlt⟩ := restrict_perm ha t g hg
  have hm := move_pad t g σ hs hlt
  by_cases hy : y ∈ Set.range (pad t)
  · obtain ⟨z,rfl⟩ := hy
    rw [hm,f_pad,f_pad]
    exact congrFun (TensorOrbit.stable (x.val t.val.1) t.val.2.2 σ hrow) z
  · have hgy : move g y ∉ Set.range (pad t) := by
      rintro ⟨z,hz⟩
      apply hy
      refine ⟨z ∘ σ.symm,?_⟩
      have he : (z ∘ σ.symm) ∘ σ = z := by
        funext i
        simp
      have eq := hm (z ∘ σ.symm)
      rw [he,hz] at eq
      simpa only [Coset.move_cancel] using congrArg (move g⁻¹) eq
    rw [f_off _ _ _ hgy,f_off _ _ _ hy]

/-! ## Coherent expansion on full-length words -/
open TensorCall (header)
open NandCompiler BitCircuit

theorem sum_pad {V : Type} [AddCommMonoid V] (x : VariableInput l a)
    (H : (r : Key l) → Word r.1.val a → ℂ → V) (G : T l a → Word l a → ℂ → V)
    (hh : ∀ r z, H r z 0 = 0) (hg : ∀ t y, G t y 0 = 0)
    (he : ∀ (t : T l a) z u, H t.val z u = G t (pad t z) u) :
    (∑ r : Key l, ∑ z, H r z (block x r z)) = ∑ t, ∑ y, G t y (f x t y) := by
  symm
  apply Fintype.sum_of_injective (Subtype.val : T l a → Key l) Subtype.val_injective
  · intro r hr
    have hz : block x r = 0 := by
      by_contra h
      exact hr ⟨⟨r,TensorCall.block_height x r h⟩,rfl⟩
    simp only [hz,Pi.zero_apply,hh,Finset.sum_const_zero]
  · intro t
    symm
    apply Fintype.sum_of_injective (pad t) (pad_injective t)
    · intro y hy
      rw [f_off _ _ _ hy,hg]
    · intro z
      rw [f_pad,he]

theorem norm_f (x : VariableInput l a) : ∑ t, ∑ y, ‖f x t y‖^2 = 1 := by
  rw [← TensorCall.block_norm x]
  exact (sum_pad x (fun _ _ z => ‖z‖^2) (fun _ _ z => ‖z‖^2) (by simp)
    (by simp) (fun _ _ _ => rfl)).symm

theorem encoded [NeZero l] (ha : 2 ≤ a) (x : VariableInput l a) :
    TensorCall.encoded ha x = ∑ t : T l a, ∑ y, f x t y •
      ket (join (code (header t.val)) (join (code t.val.1) (code y))) := by
  exact sum_pad x
    (fun r z u => u • ket (join (code (header r)) (SchurFront.variableWord ha r.1 z)))
    (fun t y u => u • ket (join (code (header t.val)) (join (code t.val.1) (code y))))
    (fun _ _ => zero_smul _ _) (fun _ _ => zero_smul _ _) (fun _ _ _ => rfl)

end FourierSchur.TensorPad

end
end

-- Small Probability Quotient
section

/-! A.7. Exact directed rounding of a paired corner factor. The signed
division circuit stores the magnitude separately from the sign. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section
namespace FourierSchur.SmallProbability
open Finset Tableaux SmallFourier SmallCorner SmallCornersBits ElementaryRatio
open ElementaryBits (exact_cast abs_word abs_word_real)
open scoped Classical
variable {k w p : ℕ} {s : Shape k}

theorem division_floor (p : ℕ) (z : Pair w) (hy : z.2.toInt ≠ 0) :
    (division p z).2.toNat = ⌊|(z.1.toInt:ℝ)/z.2.toInt| * 2^p⌋₊ := by
  let v := divWidth w p
  have hv : 0 < v := by unfold v divWidth; omega
  have h₁ : (divInputs p z).1.toInt = z.1.toInt^2 * 2^(2*p) := by
    apply exact_cast hv
    rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(2*p)), abs_pow]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_word z.1) 2) (by positivity)).trans_lt ?_
    rw [← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v divWidth; omega)
  have h₂ : (divInputs p z).2.toInt = z.2.toInt^2 := by
    apply exact_cast hv
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_word z.2) 2).trans_lt ?_
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by unfold v divWidth; omega)
  apply root_exact (divInputs p z) (by rw [h₂]; positivity) (by positivity)
  · have hb : 1 ≤ |(z.2.toInt:ℝ)| := by
      have hh : 0 < |z.2.toInt| := abs_pos.mpr hy
      exact_mod_cast (show 1 ≤ |z.2.toInt| by omega)
    have h₃ : |(z.1.toInt:ℝ)/z.2.toInt| ≤ 2^w := by
      rw [abs_div]
      exact (div_le_self (abs_nonneg _) hb).trans (abs_word_real z.1)
    rw [pow_succ, pow_add]
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_lt (by
      linarith [show 0 < (2:ℝ)^w*2^p by positivity])
  · rw [h₁,h₂,mul_pow,sq_abs,div_pow]
    push_cast
    rw [Nat.mul_comm 2 p, pow_mul]
    have hne : (z.2.toInt:ℝ) ≠ 0 := by exact_mod_cast hy
    field_simp

theorem delta_int (a b : Item k) : (delta a b).toInt = value a - value b := by
  apply exact_cast (by unfold width;omega)
  rw [width,show Nat.clog 2 (k+1) + 3 - 1 = Nat.clog 2 (k+1) + 2 by omega,pow_add]
  have hk := Nat.le_pow_clog (by decide : 1 < 2) (k+1)
  have h : (k:ℤ)+1 ≤ 2^(Nat.clog 2 (k+1)) := by exact_mod_cast hk
  unfold value
  rw [abs_lt]
  constructor <;> omega

theorem ratio_floor (p : ℕ) (i : Up s) (j : Down s) :
    (quotient p ((book s).1 (up s i)) ((book s).2 (down s j))
      ((book s).1 (up s (mate i j)))).toNat = ⌊ratio i j * 2^p⌋₊ := by
  let a := (book s).1 (up s i)
  let b := (book s).2 (down s j)
  let c := (book s).1 (up s (mate i j))
  have h₁ : ((delta a b).toInt:ℝ) = x i - y j := by
    rw [delta_int,Int.cast_sub,up_value,down_value,x_int,y_int]
  have h₂ : ((delta a c).toInt:ℝ) = x i - x (mate i j) := by
    rw [delta_int,Int.cast_sub,up_value,up_value,x_int,x_int]
  have hne : (delta a c).toInt ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at h₂
    exact mate_ne i j (x_injective s (sub_eq_zero.mp h₂.symm).symm)
  have he := division_floor p (delta a b,delta a c) hne
  obtain ⟨h₀,h₃⟩ := ratio_range i j
  simp only [h₁,h₂] at he
  change (division p (delta a b,delta a c)).2.toNat = ⌊|ratio i j| * 2^p⌋₊ at he
  rw [abs_of_nonneg h₀] at he
  change ((division p (delta a b,delta a c)).2.setWidth (p+1)).toNat = _
  rw [BitVec.toNat_setWidth,he,Nat.mod_eq_of_lt]
  apply Nat.floor_lt (by positivity) |>.mpr
  push_cast
  rw [pow_succ]
  nlinarith [show 0 < (2:ℝ)^p by positivity]

end FourierSchur.SmallProbability

end
end

-- Tensor Rows
section

/-! Section 8. A single clean reversible conversion across all lengths,
from sorted row/letter pairs to occupation counts and back. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit RoutingCircuit NandCompiler

variable {X : Type} {l a : ℕ}

theorem pack :
    From (fun y : Source l a => totals (bits (a*a)) (address y)) counts 0 := by
  apply From.wires
  intro j
  apply From.wires
  intro r
  have h := (From.self (fun y : Source l a => totals (bits (a*a)) (address y))).get (slot r j)
  simp only [totals,address_freq] at h
  exact h

theorem unpack :
    From (counts (l:=l) (a:=a)) (fun y => totals (bits (a*a)) (address y)) 0 := by
  apply From.wires
  intro i
  have h := ((From.self (counts (l:=l) (a:=a))).get (coord i).2).get (coord i).1
  simp only [counts,← address_freq,slot_coord] at h
  exact h

theorem encode (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    From y (fun x => ((y x).1,counts (y x))) (budget a) := by
  rw [sq] at hl
  have hm : 0 < a*a := by positivity
  have ht := fits _ hm
  have h₁ := (address_cost l a (bits (a*a))).restrict y
  have h₂ := last_circuit (fun x => address (y x)) (fun x => address_mono (hy x)) ht
  have h₃ := (difference_circuit (a*a) (hl.trans_lt ht)).restrict (fun x => address (y x))
  have h := ((h₁.trans h₂).trans h₃).trans (pack.restrict y)
  refine ((From.self y).fst.pair h).weaken ?_
  simp only [Nat.zero_add,Nat.add_zero]
  exact (costs hm hl (Nat.le_mul_of_pos_right a (by omega))).1

theorem decode (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    From (fun x => ((y x).1,counts (y x))) y (budget a) := by
  rw [sq] at hl
  have hm : 0 < a*a := by positivity
  have h₀ : a ≤ a*a := Nat.le_mul_of_pos_right a (by omega)
  have ht := fits _ hm
  let src := fun x => ((y x).1,counts (y x))
  have ht' := (From.self src).snd.trans (unpack.restrict y)
  have field (u : Fin a × Fin a → Fin a)
      (hu : u (⟨0,by omega⟩,⟨0,by omega⟩) = ⟨0,by omega⟩) :
      From src (fun x i => u ((y x).2.1 i,(y x).2.2 i))
        (backward l (a*a) (bits (a*a)) a) := by
    have hc := restore_circuit (fun x => address (y x)) (fun x => address_mono (hy x))
      (hl.trans_lt ht) (fun j => num (bits (a*a)) (payload ha u j).val)
    have hd := decode_word ha (h₀.trans ht.le) y hy u hu
    exact ((ht'.trans hc).trans hd).weaken (by unfold backward; omega)
  have hg := (field Prod.fst rfl).pair (field Prod.snd rfl)
  refine ((From.self src).fst.pair hg).weaken ?_
  rw [Nat.zero_add,← two_mul]
  exact (costs hm hl h₀).2

theorem width_bound (ha : 2 ≤ a) (hl : l ≤ a^2) :
    width (Source l a) + width (Fin (l+1) × Counts a) ≤ budget a := by
  rw [sq] at hl
  have hm : 0 < a*a := by positivity
  have hs : Nat.clog 2 a ≤ D (a*a) ^ 6 := by
    exact (Nat.clog_le_of_le_pow (show a ≤ 2^digits (a*a) from
      (Nat.le_mul_of_pos_right a (by omega)).trans (LabelConversion.fits _).le)).trans
        ((Nat.le_succ _).trans (scalar _))
  have h₁ := Nat.mul_le_mul hl hs
  have h₂ := Nat.mul_le_mul_left (a*a) ((bits_le (a*a)).trans (scalar _))
  have h₃ := ((digits_le hl).trans (scalar _)).trans
    (Nat.le_mul_of_pos_left _ hm)
  have hf (n : ℕ) : width (Fin n) = Nat.clog 2 n := rfl
  simp only [Source,Counts,width_product,width_function,width_bitvec,hf,Fintype.card_fin]
  change digits l + (l*Nat.clog 2 a + l*Nat.clog 2 a) +
    (digits l+a*(a*bits (a*a))) ≤ 1000000000000*(a*a)*D (a*a)^6
  linarith only [h₁,h₂,h₃,Nat.zero_le ((a*a)*D (a*a)^6)]

theorem physical (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    Reach (fun x => ket (code (y x))) (fun x => ket (code ((y x).1,counts (y x))))
      (400*budget a) := by
  refine (Reach.of_from (encode ha hl y hy) (decode ha hl y hy)).mono ?_
  have h := width_bound ha hl
  omega

end FourierSchur.TensorRows

end
end

-- Small Rows Batch
section

/-! A.7. Reversible chunked lookup for static groups of row or rank
queries. One scratch bank is shared across both loop indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.SmallRows
open BitCircuit RoutingCircuit RoutingRecord SparseLookup Finset SmallBatch
open SmallValid (chunks blocks spanSize)
open scoped Classical
variable {w k r m n : ℕ}

theorem report_cost (hk : 0 < k) (q : Arr w n) (a : Fin (blocks k))
    (hn : 0 < n) (hs : spanSize k+n ≤ 8*2^w) :
    HasCost (fun d : Table w k => reports hk d q a) (2 + answerPrice w (spanSize k) n) := by
  have ht : HasCost (fun d : Table w k => d ∘ chunks hk a) 0 := by
    have h := HasCost.tabulate (fun i => (HasCost.id (Table w k)).get (chunks hk a i))
    rw [Nat.mul_zero] at h
    exact h
  have h := (answer_cost w (spanSize k) n hn hs).comp (ht.pair (HasCost.const _ q))
  simp only [Nat.zero_add] at h
  exact h

def firstPass (k w n : ℕ) := 2 + answerPrice w (spanSize k) n
def secondPass (k w n : ℕ) := n*(2+blocks k*maxPrice w)
def kept (k w n : ℕ) := width (Fin (blocks k) → Arr w n)
def scratch (k w n : ℕ) := kept k w n + (16*firstPass k w n + 16*secondPass k w n)
def price (k w n : ℕ) := 2*(blocks k*(192*firstPass k w n + width (Arr w n))) +
  (192*secondPass k w n + width (Arr w n))

def query (hk : 0 < k) (q : Arr w n) (d : Table w k) :=
  aggregate (reports hk d q)

theorem query_cost (hk : 0 < k) (q : Arr w n)
    (hn : 0 < n) (hs : spanSize k+n ≤ 8*2^w) :
    Realizes (query hk q) (scratch k w n) (price k w n) := by
  have hf := batch (fun a => of_cost (report_cost hk q a hn hs))
  exact hf.comp (of_cost (aggregate_cost (blocks k) w n))

theorem queries (hk : 0 < k) (q : Fin r → Arr w n)
    (hn : 0 < n) (hs : spanSize k+n ≤ 8*2^w) :
    Realizes (fun d => fun i => query hk (q i) d) (scratch k w n) (r * price k w n) :=
  batch (fun i => query_cost hk (q i) hn hs)

theorem kept_eq (k w n : ℕ) : kept k w n = blocks k * (n*w) := by
  simp only [kept,Arr,width_function,Fintype.card_fin,SortedJoin.width_word]

end FourierSchur.SmallRows

end
end

-- Coset Physical
section

/-! Exact wire layout and coherent control for the coset embedding. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.CosetPhysical
open Model NandCompiler Control BitCircuit RoutingCircuit CosetCode
open GridFlagAux (turn record pack_zero pack_turn code_pair)
open FisherParallel (Raw)
open ShuffleLift (slot slot_ket slot_run slot_block norm_basis)
open scoped Classical InnerProductSpace

variable {X A B : Type} [Encoding A] [Encoding B] {k d p q G r v : ℕ}

def front (x : Bits p) (q G : ℕ) := ket (join x (zeros (q+G)))
def back (y : Bits q) (p G : ℕ) := ket (join (zeros p) (join y (zeros G)))

theorem bridge {f : X → A} {g : X → B} (hf : PhysicalRouting.Reversible f g G) :
    ∃ c : Circuit (width A+(width B+G)), c.length ≤ G ∧
      ∀ x, run c (front (code (f x)) (width B) G) = back (code (g x)) (width A) G := by
  obtain ⟨u,hu,c,hc,_,he⟩ := hf
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hu
  let e := flat (width A) (width B+(u+t))
  let l := GridFlagAux.evaluator (m:=width B) (u:=u) (q:=t) e
  refine ⟨place l c,by rw [place_length]; exact hc,?_⟩
  intro x
  have h : run c (ket (join (join (code (f x)) (zeros (width B))) (zeros u))) =
      ket (join (join (zeros (width A)) (code (g x))) (zeros u)) := by
    simpa only [Fintype.sum_unique,one_smul,PhysicalRouting.before,PhysicalRouting.after] using
      (he Unit (fun _ => x) (fun _ => 1)).1
  have h' := GridFlagAux.place_ket l (zeros t) _ _ c h
  unfold l at h'
  rw [GridFlagAux.record_eval,GridFlagAux.record_eval] at h'
  unfold record at h'
  rw [pack_zero] at h'
  exact h'

abbrev P (k d : ℕ) := n k d + m k
abbrev span (k r v : ℕ) := Fisher.wires (w k) r v
abbrev Q (k d r v : ℕ) := n k d + span k r v
abbrev N (k d r v G : ℕ) := P k d + (Q k d r v + G)

abbrev staging (k d r v : ℕ) :=
  Letters k d × (((Fisher.Vec (w k) × Fisher.Vec (w k)) ×
    Raw (width (Fisher.Bundle (w k) r))) × Raw v)

def stage (r v : ℕ) (z : Letters k d × Fisher.Vec (w k) × Fisher.Vec (w k)) :
    staging k d r v :=
  (z.1,((z.2,⟨zeros _⟩),⟨zeros _⟩))

theorem stage_cost (k d r v : ℕ) :
    From (fun x : Letters k d × Fisher.Vec (w k) × Fisher.Vec (w k) => x)
      (stage r v) 4 ∧ From (stage (k:=k) (d:=d) r v) (fun x => x) 0 := by
  have h := From.self (fun x : Letters k d × Fisher.Vec (w k) × Fisher.Vec (w k) => x)
  have g := From.self (stage (k:=k) (d:=d) r v)
  exact ⟨h.fst.pair ((h.snd.pair (h.map (HasCost.const _ _))).pair
    (h.map (HasCost.const _ _))),g.fst.pair g.snd.fst.fst⟩

theorem stage_code (r v : ℕ) (x : Letters k d) (s y : Fisher.Vec (w k)) :
    code (stage r v (x,s,y)) = join (code x) (Fisher.basisBits r v s (code y)) := by
  unfold stage
  dsimp only
  rw [code_pair,code_pair,code_pair]
  rfl

def here (k d r v G : ℕ) : Layout (N k d r v G) (span k r v) (n k d+G+P k d) :=
  nest (turn (flat (P k d) (Q k d r v+G)))
    (nest (flat (Q k d r v) G) (turn (flat (n k d) (span k r v))))

def held (G : ℕ) (x : Letters k d) :=
  join (join (code x) (zeros G)) (zeros (P k d))

theorem held_injective (k d G : ℕ) : Function.Injective (held (k:=k) (d:=d) G) := by
  intro x y h
  simp only [held,Fisher.join_eq] at h
  exact Encoding.inj h.1.1

theorem stage_slot (r v G : ℕ) (x : Letters k d) (s y : Fisher.Vec (w k)) :
    back (code (stage r v (x,s,y))) (P k d) G =
    slot (here k d r v G) (held G x) (ket (Fisher.basisBits r v s (code y))) := by
  rw [stage_code,slot_ket]
  let z := Fisher.basisBits r v s (code y)
  change _ = ket (pack (here k d r v G)
    (pack (flat (n k d+G) (P k d)) (zeros (P k d))
    (pack (flat (n k d) G) (zeros G) (code x))) z)
  rw [here,pack_nest,pack_turn,pack_nest,pack_turn]
  rfl

theorem code_zero (k : ℕ) : code (fun _ : Addr k => (0 : Addr k)) = zeros (m k) := by
  funext i
  obtain ⟨⟨j,l⟩,rfl⟩ := (loc (Addr k) (width (Addr k))).surjective i
  rw [code_loc,SortedJoin.code_word]
  simp [zeros]

theorem inj_in (k d u : ℕ) : Function.Injective (inCode (k:=k) (d:=d) u) := by
  intro x y h
  simp only [inCode,Fisher.join_eq] at h
  exact Encoding.inj h.1.1

theorem controlled {I : Type} [Fintype I] {a : ℕ} (e : Layout p q a)
    (f : I → Bits a) (hf : Function.Injective f) (c : Circuit q) (s t : I → Space q)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ x, ‖run c (s x) - t x‖ ≤ δ) (α : I → ℂ) :
    ‖run (place e c) (∑ i, α i • slot e (f i) (s i)) -
      ∑ i, α i • slot e (f i) (t i)‖ ≤ δ * ‖WithLp.toLp 2 α‖ := by
  let r := fun i => run c (s i) - t i
  let v := fun i => α i • slot e (f i) (r i)
  have hv : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℂ = 0 := by
    intro i j hij
    unfold v
    rw [inner_smul_left,inner_smul_right,← (split e).inner_map_map,PiLp.inner_apply]
    have he : ∑ l, ⟪split e (slot e (f i) (r i)) l,split e (slot e (f j) (r j)) l⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [slot_block,slot_block]
      by_cases hl : l = f i
      · simp [hl,hf.ne hij]
      · simp [hl]
    rw [he,mul_zero,mul_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [map_sum,map_smul,slot_run,← Finset.sum_sub_distrib,← smul_sub,← map_sub]
  change ‖∑ i, v i‖^2 ≤ _
  rw [UniformDigit.pythagoras _ hv,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold v
  rw [norm_smul,LinearIsometry.norm_map,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) _) (sq_nonneg _)

end FourierSchur.CosetPhysical

namespace FourierSchur.CosetFirst
open Model NandCompiler Control BitCircuit RoutingCircuit Coset CosetCode
open CosetPhysical CosetRoute CosetBoundary
open ShuffleLift (slot)
open scoped Classical

variable {k d b r v G : ℕ}

def budget (k d b : ℕ) := 100000*sortCost k d + 10*(k*Fisher.polynomial b)
def cost (k d b : ℕ) := 10000*sortCost k d + k*Fisher.polynomial b

theorem size (k d : ℕ) (hk : 2 ≤ k) :
    fee k d + 4 ≤ 10*sortCost k d ∧ n k d + m k ≤ sortCost k d := by
  have hw : 2^w k ≤ 2*k := Fisher.padded_power hk
  have hv := Nat.mul_le_mul_right (4*w d+7+w k*3) hw
  have ht := Nat.mul_le_mul_right (w k) hw
  have hs : k*(w d+w k+1) ≤ k*(w d+w k+1)*(w k+1)^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hm : m k = 2^w k*w k := SparseFisher.register_width _
  have hn : n k d = k*w d := by rw [n,width_function,Fintype.card_fin]; rfl
  rw [hm,hn]
  unfold fee CosetBoundary.cost sortCost
  constructor <;> nlinarith only [hk,hw,hv,ht,hs,Nat.zero_le (k*w d),Nat.zero_le (k*w k)]

theorem arithmetic (hk : 2 ≤ k) (hw : span k r v ≤ k*Fisher.polynomial b) :
    192*((fee k d + 4)+fee k d)+P k d+Q k d r v ≤ cost k d b ∧
    Q k d r v + cost k d b ≤ budget k d b ∧
    2*cost k d b+k*Fisher.polynomial b ≤ budget k d b := by
  have h := size k d hk
  unfold P Q cost budget
  omega

def lead (r v : ℕ) (x : Letters k d) := stage r v (start x)
def tail (r v : ℕ) (x : Index k d) := stage r v (finish x)

theorem forward (hk : 2 ≤ k) (hd : 2 ≤ d) (hw : span k r v ≤ k*Fisher.polynomial b) :
    ∃ c : Circuit (N k d r v (cost k d b)), c.length ≤ cost k d b ∧
      ∀ x : Letters k d,
        run c (ket (inCode (Q k d r v+cost k d b) x)) =
        slot (here k d r v (cost k d b)) (held (cost k d b) x)
          (Fisher.source r v (label (Coset.sort x))) := by
  obtain ⟨hf,hg⟩ := init_cost k d hk hd
  obtain ⟨hs,ht⟩ := stage_cost k d r v
  have he : PhysicalRouting.Reversible (input (k:=k) (d:=d)) (lead r v) (cost k d b) := by
    refine PhysicalRouting.realize (hf.trans (hs.restrict start)) ((ht.restrict start).trans hg) _ ?_
    change 192*((fee k d + 4)+(0+0))+P k d+Q k d r v ≤ cost k d b
    have ha := (arithmetic (d:=d) hk hw).1
    omega
  obtain ⟨c,hc,h⟩ := bridge he
  refine ⟨c,hc,?_⟩
  intro x
  have h' := h x
  unfold lead start mid input at h'
  have e := h'.trans (stage_slot r v (cost k d b) x (starts (Coset.sort x)) (fun _ => 0))
  rw [GridFlagAux.code_pair] at e
  have hz : code (fun _ : Addr k => (0 : Addr k)) = zeros (m k) := code_zero k
  rw [hz] at e
  exact e

theorem backward (hk : 2 ≤ k) (hd : 2 ≤ d) (hw : span k r v ≤ k*Fisher.polynomial b) :
    ∃ c : Circuit (N k d r v (cost k d b)), c.length ≤ cost k d b ∧
      ∀ x : Letters k d, ∀ h : Stabilizer (Coset.sort x),
        run c (ket (outCode (Q k d r v+cost k d b) (Coset.sort x)
          (h.val * sorter x))) =
        slot (here k d r v (cost k d b)) (held (cost k d b) x)
          (ket (Fisher.dest r v (label (Coset.sort x)) (equiv (Coset.sort x) h))) := by
  have hf := recover_cost k d hk hd
  have hg := out_cost k d hk hd
  obtain ⟨hs,ht⟩ := stage_cost k d r v
  have he : PhysicalRouting.Reversible (output (k:=k) (d:=d)) (tail r v) (cost k d b) := by
    refine PhysicalRouting.realize (hf.trans (hs.restrict finish)) ((ht.restrict finish).trans hg) _ ?_
    rw [Nat.zero_add]
    exact (arithmetic (d:=d) hk hw).1
  obtain ⟨c,hc,h⟩ := bridge he
  refine ⟨c,hc,?_⟩
  intro x p
  have h' := h ⟨x,p⟩
  unfold tail finish mid output at h'
  rw [GridFlagAux.code_pair] at h'
  exact h'.trans (stage_slot r v (cost k d b) x (starts (Coset.sort x)) (images p.val))

theorem reindex (c : Circuit (N k d r v G)) (h : ∀ x : Letters k d,
    ∀ p : Stabilizer (Coset.sort x),
    run c (ket (outCode (Q k d r v+G) (Coset.sort x) (p.val * sorter x))) =
      slot (here k d r v G) (held G x)
        (ket (Fisher.dest r v (label (Coset.sort x)) (equiv (Coset.sort x) p))))
    (a : Letters k d → ℂ) :
    run c (∑ μ : Sorted k (Fin d), ∑ g : Perm k,
      (amp (Stabilizer μ) * a (recover μ g).val) • ket (outCode (Q k d r v+G) μ g)) =
    ∑ x, a x • slot (here k d r v G) (held G x) (Fisher.target r v (label (Coset.sort x))) := by
  rw [← Fintype.sum_fiberwise Coset.sort (fun x => a x •
    slot (here k d r v G) (held G x) (Fisher.target r v (label (Coset.sort x)))),map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Equiv.sum_comp (route μ),Fintype.sum_prod_type,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with ⟨x,hx⟩
  subst μ
  simp only [map_sum,map_smul,recover_route]
  simp only [route_formula,h]
  let μ := Coset.sort x
  change (∑ p : Stabilizer μ, (amp (Stabilizer μ)*a x) •
    slot (here k d r v G) (held G x) (ket (Fisher.dest r v (label μ) (equiv μ p)))) =
    a x • slot (here k d r v G) (held G x) (amp (Fisher.Orders (starts μ)) •
      ∑ p : Fisher.Orders (starts μ), ket (Fisher.dest r v (label μ) p))
  rw [← Equiv.sum_comp (equiv μ),map_smul,map_sum,Finset.smul_sum,Finset.smul_sum]
  have ha : amp (Stabilizer μ) = amp (Fisher.Orders (starts μ)) := by
    unfold amp
    rw [Fintype.card_congr (equiv μ)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ha,mul_comm,mul_smul]

set_option maxHeartbeats 600000 in
theorem prepare (k d b : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (hb : 32*k ≤ 2^b) :
    ∃ u, u ≤ budget k d b ∧ ∃ c : Circuit (n k d + m k + u),
      c.length ≤ budget k d b ∧ ∀ a : Letters k d → ℂ,
      ‖run c (∑ x, a x • ket (inCode u x)) -
        ∑ μ : Sorted k (Fin d), ∑ g : Perm k,
          (amp (Stabilizer μ)*a (recover μ g).val) • ket (outCode u μ g)‖ ≤
        2*(k:ℝ)/((2:ℝ)^b)^2 * ‖∑ x, a x • ket (inCode u x)‖ := by
  obtain ⟨v,C,hw,hC,h⟩ := Fisher.single_order k b hk hb
  let r := UniformDigit.steps b
  let G := cost k d b
  change span k r v ≤ k*Fisher.polynomial b at hw
  obtain ⟨B,hB,hb'⟩ := forward hk hd hw
  obtain ⟨D,hD,hd'⟩ := backward hk hd hw
  let e := here k d r v G
  have ha := (arithmetic (d:=d) hk hw).2
  refine ⟨Q k d r v+cost k d b,ha.1,B ++ place e C ++ dagger D,?_,?_⟩
  · rw [List.length_append,List.length_append,place_length,dagger_cost]
    exact le_trans (by omega) ha.2
  intro a
  rw [run_append,run_dagger,← (run D).norm_map, map_sub,LinearIsometryEquiv.apply_symm_apply,
    reindex D hd' a, run_append,ShuffleLift.norm_basis _ (inj_in _ _ _) a]
  have hf : run B (∑ x, a x • ket (inCode (Q k d r v+cost k d b) x)) =
      ∑ x, a x • slot e (held G x) (Fisher.source r v (label (Coset.sort x))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul,hb' x]
  rw [hf]
  exact controlled e (held G) (held_injective _ _ _) C
    (fun x => Fisher.source r v (label (Coset.sort x)))
    (fun x => Fisher.target r v (label (Coset.sort x)))
    _ (by positivity) (fun x => h _) a

end FourierSchur.CosetFirst

end
end

-- Shuffle Cost
section

/-! # Lemma 4.4. Precision, gate count and the size of all work registers -/
set_option autoImplicit false
noncomputable section
open FourierSchur.Coset FourierSchur.CosetCode FourierSchur.BitCircuit
namespace FourierSchur.ShuffleCost

def logBudget (k : ℕ) (δ : ℝ) := Nat.clog 2 ⌈((k : ℝ) + 2) / δ⌉₊ + 6

theorem precision (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ b, w k ≤ b ∧ b ≤ logBudget k δ ∧ 32*k ≤ 2^b ∧
      2*(k:ℝ)/((2:ℝ)^b)^2 + 2*(k:ℝ)/((2:ℝ)^b)^2 ≤ δ := by
  have h : 0 < δ / 2 := by positivity
  have h' : δ / 2 ≤ 1 := by linarith
  refine ⟨keyBits k (δ/2),(keyBits_bound k h h').1,?_,?_,?_⟩
  · unfold logBudget
    apply (keyBits_iff _ _ _).mpr
    rw [pow_add]
    have hh : ((k : ℝ) + 2) / δ ≤ (2 : ℝ) ^ Nat.clog 2 ⌈((k : ℝ) + 2) / δ⌉₊ := by
      exact_mod_cast (Nat.ceil_le (a := ((k : ℝ) + 2) / δ)).mp
        (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) _)
    rw [div_le_iff₀ hδ] at hh
    rw [div_le_iff₀ h]
    nlinarith
  · have he : 32*(k:ℝ) ≤ 32*k/(δ/2) := by
      rw [le_div_iff₀ h]
      exact mul_le_of_le_one_right (by positivity) h'
    exact_mod_cast he.trans (keyBits_size k (δ/2))
  · linarith [keyBits_error k h]

theorem word_width (k d : ℕ) : n k d = k*w d := by
  change width (Fin k → Fin d) = _
  rw [width_function,Fintype.card_fin]
  rfl

theorem image_width (k : ℕ) : m k ≤ 2*k*w k := by
  change width (Fin (2^w k) → Fin (2^w k)) ≤ _
  rw [width_function,Fintype.card_fin,SortedJoin.width_word]
  by_cases hk : 2 ≤ k
  · exact Nat.mul_le_mul_right _ (Fisher.padded_power hk)
  · have hz : w k = 0 := Nat.eq_zero_of_le_zero
      ((Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).mpr (by simp; omega))
    rw [hz,mul_zero,mul_zero]

def extra (b : ℕ) := 3 * Fisher.polynomial b + 2*b + 2

theorem overhead (k d b : ℕ) (hd : 2 ≤ d) (hb : w k ≤ b) :
    3*(k*Fisher.polynomial b) + m k + 2*n k d ≤ k*w d*extra b := by
  have hl : 1 ≤ w d := Nat.clog_pos (by decide) hd
  have h₁ := Nat.mul_le_mul_right (Fisher.polynomial b) (Nat.le_mul_of_pos_right k hl)
  have h₂ := Nat.mul_le_mul (Nat.le_mul_of_pos_right k hl) hb
  rw [word_width]
  unfold extra
  nlinarith only [h₁,h₂,image_width k]

theorem extra_mono : Monotone extra := by
  intro a b hab
  unfold extra Fisher.polynomial Fisher.rate UniformDigit.cost
  gcongr

end FourierSchur.ShuffleCost

end
end

-- Original Alphabet Ray
section

/-! # A rational angle and complex rank-one phase gates

The angle with cosine 3/5 and sine 4/5 is an irrational multiple of π.
For any rank-one orthogonal projection P the single phase exp(4iθ)
on its image therefore generates the full one-parameter subgroup there.
The fourth power allows the determinant to be corrected later using the
Gaussian rational exp(-iθ) itself.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.OriginalAlphabet.RationalPair
open DenseLibrary Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

def angle := Real.arccos (3/5)

def phase (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp [phase,add_mul,Complex.exp_add]

theorem phase_0 : phase 0 = 1 := by simp [phase]

theorem phase_neg (s : ℝ) : phase (-s) = star (phase s) := by
  simp [phase,← Complex.exp_conj]

theorem angle_value : phase angle = (3/5 : ℂ) + (4/5 : ℂ) * Complex.I := by
  have hc : Real.cos angle = 3/5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin angle = 4/5 := by
    rw [angle,Real.sin_arccos, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  apply Complex.ext <;> simp [phase,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,hc,hs]

theorem phase_four : phase (4*angle) = (phase angle)^4 := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

theorem angle_ratio : Irrational (4 * angle / (2 * Real.pi)) := by
  rintro ⟨q,hq⟩
  have eq : angle = ((q / 2 : ℚ) : ℝ) * Real.pi := by
    push_cast
    have h : (q : ℝ) * (2 * Real.pi) = 4 * angle :=
      (eq_div_iff (by positivity)).mp hq
    linarith
  have hc : Real.cos angle = 3/5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hf := niven ⟨_,eq⟩ ⟨3/5,by push_cast; exact hc⟩
  rw [hc] at hf
  norm_num at hf

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Ray (ι : Type) [Fintype ι] [DecidableEq ι] where
  P : Mat ι
  herm : star P = P
  idem : P * P = P
  det : ∀ z : ℂ, (1 + z • P).det = 1 + z

def ray (x : ι → ℂ) (a : ℝ) (h : (a : ℂ) * (star x ⬝ᵥ x) = 1) : Ray ι where
  P := (a : ℂ) • vecMulVec x (star x)
  herm := by rw [star_smul,star_eq_conjTranspose,conjTranspose_vecMulVec,
    star_star,Complex.star_def,Complex.conj_ofReal]
  idem := by
    rw [← smul_vecMulVec,vecMulVec_mul_vecMulVec,dotProduct_smul,smul_eq_mul,h,one_smul]
  det z := by
    have hrep (u v : ι → ℂ) :
        vecMulVec u v = replicateCol Unit u * replicateRow Unit v := by
      ext i j
      simp [Matrix.mul_apply,vecMulVec_apply]
    rw [smul_smul,← smul_vecMulVec,hrep,det_one_add_replicateCol_mul_replicateRow,
      dotProduct_smul,smul_eq_mul,mul_assoc,h,mul_one]

def spin (R : Ray ι) (t : ℝ) : Mat ι := 1 + (phase t - 1) • R.P

theorem spin_add (R : Ray ι) (s t : ℝ) : spin R (s+t) = spin R s * spin R t := by
  unfold spin
  rw [phase_add,add_mul,mul_add,one_mul,mul_add,mul_one,smul_mul_assoc,
    one_mul,mul_smul_comm,R.idem,smul_smul,add_assoc,← add_smul,← add_smul]
  congr 2
  ring

theorem spin_zero (R : Ray ι) : spin R 0 = 1 := by simp [spin,phase_0]

theorem spin_star (R : Ray ι) (t : ℝ) : star (spin R t) = spin R (-t) := by
  rw [spin,spin,star_add,star_one,star_smul,R.herm,star_sub,star_one,phase_neg]

def rotate (R : Ray ι) (t : ℝ) : GroupU ι :=
  ⟨spin R t,by
    constructor
    · rw [spin_star,← spin_add,neg_add_cancel,spin_zero]
    · rw [spin_star,← spin_add,add_neg_cancel,spin_zero]⟩

theorem rotate_zero (R : Ray ι) : rotate R 0 = 1 := Subtype.ext (spin_zero R)

theorem rotate_add (R : Ray ι) (s t : ℝ) :
    rotate R (s+t) = rotate R s * rotate R t := Subtype.ext (spin_add R s t)

theorem rotate_neg (R : Ray ι) (s : ℝ) : rotate R (-s) = (rotate R s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rotate_add,neg_add_cancel,rotate_zero]

theorem rotate_continuous (R : Ray ι) : Continuous (rotate R) := by
  have hp : Continuous phase := by unfold phase; fun_prop
  exact (continuous_const.add ((hp.sub continuous_const).smul continuous_const)).subtype_mk _

theorem rotate_all (H : Subgroup (GroupU ι)) (hc : IsClosed (H : Set (GroupU ι)))
    (R : Ray ι) (hs : rotate R (4 * angle) ∈ H) (t : ℝ) : rotate R t ∈ H := by
  let T : AddSubgroup ℝ :=
    { carrier := {s | rotate R s ∈ H}
      zero_mem' := by simp [rotate_zero]
      add_mem' := by
        intro a b ha hb
        change rotate R (a+b) ∈ H
        rw [rotate_add]
        exact H.mul_mem ha hb
      neg_mem' := by
        intro a ha
        change rotate R (-a) ∈ H
        rw [rotate_neg]
        exact H.inv_mem ha }
  have he : rotate R (2 * Real.pi) = 1 := by
    apply Subtype.ext
    change spin R _ = 1
    simp [spin,phase,Complex.exp_two_pi_mul_I]
  have hT : AddSubgroup.closure {4*angle,2*Real.pi} ≤ T :=
    (AddSubgroup.closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨hs,show rotate R (2 * Real.pi) ∈ H by rw [he]; exact H.one_mem⟩)
  have hd : Dense (AddSubgroup.closure {4*angle,2*Real.pi} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr angle_ratio
  have ht : IsClosed (T : Set ℝ) := hc.preimage (rotate_continuous R)
  exact ht.closure_subset ((hd.mono (show _ ⊆ (T : Set ℝ) from hT)) t)

theorem attained_rotation (H : Subgroup (GroupU ι)) (R : Ray ι)
    (h : ∀ t, rotate R t ∈ H) (c : Mat ι →L[ℝ] ℝ) :
    Attained H (c.smulRight (Complex.I • R.P)) := by
  refine ⟨fun X => rotate R (c X),by simp [rotate_zero],fun _ => h _,?_⟩
  let f := c.smulRight Complex.I
  have hd := (Complex.hasStrictDerivAt_exp (f 0)).comp_hasStrictFDerivAt 0 f.hasStrictFDerivAt
  rw [map_zero,Complex.exp_zero,one_smul] at hd
  have he := ((hd.sub_const 1).smul_const R.P).const_add (1 : Mat ι)
  have hD : f.smulRight R.P = c.smulRight (Complex.I • R.P) := by
    ext X i j
    simp [f,mul_assoc]
  rw [hD] at he
  exact he

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Original Alphabet Walk
section

/-! # A fixed length rule for Lemma 7.3

Only a single integer comparison constant is fixed with the two-qubit
alphabet. For error exp(-q), the walk length is an integer expression
in the qubit count, design order, accuracy exponent and that constant.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet
open Model (UnitaryOn)
open DesignWalk (design Comparison qubit)
open DesignSize (rate overlap)
open DesignLocal (letter)
open scoped Classical

structure PairLibrary where
  count : ℕ
  gate : Fin (count+1) → UnitaryOn 2
  special : ∀ i, DesignSK.special (gate i)
  closed : DesignSK.closed gate
  dense : DesignSK.dense gate

theorem library_exists : Nonempty PairLibrary := by
  obtain ⟨m,S,hs,hi,hd⟩ := fixed_pair_exists
  exact ⟨m,S,hs,hi,hd⟩

def fixedLibrary := Classical.choice library_exists

namespace PairLibrary

variable (G : PairLibrary) {b T q n : ℕ}

def Calibrated (R : ℕ) : Prop :=
  ∀ b T : ℕ, 2 ≤ b → ∀ t : ℕ, 1 ≤ t → t ≤ T →
    Comparison (qubit t b) (letter G.gate b) (rate R b T)

theorem calibration : ∃ R : ℕ, 1 ≤ R ∧ G.Calibrated R := by
  obtain ⟨C,hC,h⟩ := DesignLocal.comparison G.gate G.special G.closed G.dense 36
  refine ⟨⌈C⌉₊,Nat.ceil_pos.mpr hC,?_⟩
  intro b T hb t ht ht'
  obtain ⟨h₁,h₂⟩ := DesignSize.valid ht
  have hc : 0 ≤ C*(t:ℝ)^4044 := by positivity
  have localGap (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 4*overlap t) :
      Comparison (qubit t k) (letter G.gate k) (C*(t:ℝ)^4044) := by
    apply (DesignInterval.comparison_iff G.gate).mpr
    apply h k t hk ht
    unfold overlap at hk'
    omega
  have ht0 := DesignInterval.comparison G.gate hb h₁ (DesignInterval.overlap h₂) hc localGap
  have hi : rate C b T ≤ rate ⌈C⌉₊ b T := by
    unfold rate
    gcongr
    exact Nat.le_ceil C
  intro x y
  exact (ht0 x y).trans (mul_le_mul_of_nonneg_right
    ((DesignSize.increase hC.le b ht').trans hi)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def constant : ℕ := G.calibration.choose

theorem constant_pos : 1 ≤ G.constant := G.calibration.choose_spec.1

theorem calibrated : G.Calibrated G.constant := G.calibration.choose_spec.2

def choices (b : ℕ) := (b-1)*(G.count+1)

def steps (b T q : ℕ) :=
  2*(b^3*(G.constant*T^4044)+1)*G.choices b*q

theorem exact_length (b T q : ℕ) :
    (G.steps b T q : ℝ) = 2*rate G.constant b T*
      Fintype.card (Fin (b-1) × Fin (G.count+1)) * Real.log (1/Real.exp (-(q:ℝ))) := by
  rw [Real.exp_neg,one_div,inv_inv,Real.log_exp,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,steps,choices,rate]
  push_cast
  rfl

def distribution (b T q : ℕ) (hb : 2 ≤ b) : Haar.Design (2^b) :=
  letI : NeZero (b-1) := ⟨by omega⟩
  design (letter G.gate b) (G.steps b T q)

theorem distribution_good (b T q : ℕ) (hb : 2 ≤ b) :
    (G.distribution b T q hb).Good T (Real.exp (-(q:ℝ))) := by
  let : NeZero (b-1) := ⟨by omega⟩
  exact DesignWalk.lemma_7_3_positive (letter G.gate b) T (G.steps b T q)
    (rate G.constant b T) _ (DesignSize.lower (by positivity) _ _)
    (G.calibrated b T hb) (G.exact_length b T q).symm.le (Real.exp_pos _)

theorem distribution_size (b T q : ℕ) (hb : 2 ≤ b) :
    (G.distribution b T q hb).n = (G.choices b)^(G.steps b T q) := by
  let : NeZero (b-1) := ⟨by omega⟩
  change Fintype.card (Fin (G.steps b T q) → Fin (b-1) × Fin (G.count+1)) = _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem distribution_weight (b T q : ℕ) (hb : 2 ≤ b)
    (z : Fin (G.distribution b T q hb).n) :
    (G.distribution b T q hb).p z = ((G.distribution b T q hb).n:ℝ)⁻¹ := rfl

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- TM Request
section

/-!
# A.6. Parsing a synthesis request and computing the recursion budget

The extra binary reciprocal r is unbounded in value. The output-digit
precision p may be expanded to unary because the time measure charges p.
The logarithmic budget uses the binary product, including for T = 0.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMRequest
open Computability Model Model.Generation EffectiveLibrary EffectiveLibraryTime
open EffectiveLibraryScan EffectiveLibraryLoop EffectiveLibraryBits EffectiveLibraryBinary
open EffectiveLibraryInput (Phase)
open Polynomial

theorem size_nat (n : ℕ) : size n = (encodeNat n).length := by
  exact size_list (encodeNat n)

theorem size_int (n : ℤ) : size n = size n.natAbs + 1 := by rfl

theorem value_lt (n : ℕ) : n < 2^size n := by
  have h := EffectiveLibraryCarry.max_value (encodeNat n)
  rw [value_encode,← size_nat] at h
  exact h

theorem size_bound (n k : ℕ) (h : n < 2^k) : size n ≤ k := by
  rw [size_nat]
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n = 0 by omega]
    exact le_rfl
  | succ k ih =>
    rw [pow_succ] at h
    have e : ∃ b : Bool, n = 2*(n/2)+b.toNat := by
      by_cases h : n%2=0
      · exact ⟨false,by rw [Bool.toNat_false]; omega⟩
      · exact ⟨true,by rw [Bool.toNat_true]; omega⟩
    obtain ⟨b,hb⟩ := e
    have h₁ := prepend_length (encodeNat (n/2)) b
    rw [prepend_encode,← hb] at h₁
    exact h₁.trans (Nat.succ_le_succ (ih (n/2) (by omega)))

theorem size_mono {m n : ℕ} (h : m ≤ n) : size m ≤ size n := by
  exact size_bound _ _ (h.trans_lt (value_lt n))

theorem tail_length (n : ℕ) : (encodeNat n).tail.length = Nat.log 2 n := by
  rw [List.length_tail,← size_nat]
  by_cases hn : n = 0
  · rw [hn]
    exact (Nat.log_zero_right 2).symm
  have h := size_bound _ _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have h' := Nat.log_lt_of_lt_pow hn (value_lt n)
  omega

theorem fast_log : Fast (fun n : ℕ => List.replicate (Nat.log 2 n) false) := by
  have h := count bits.tail
  simp only [tail_length] at h
  change Writes size code (fun n : ℕ => (List.replicate (Nat.log 2 n) false).map Γ'.bit)
  simp only [List.map_replicate]
  exact h

theorem fast_budget :
    Fast (fun z : ℕ × ℕ => List.replicate (Nat.log 2 (z.1*(z.2+3))) false) := by
  have h := fast_id (α:=ℕ × ℕ)
  exact fast_log.comp (nat_mul.comp (h.fst.pair (nat_add.comp (h.snd.pair (fast_const 3)))))

theorem budget {ι : Type} {w : ι → ℕ} {x : ι → Tape} {T r : ι → ℕ}
    (hT : Writes w x (fun i => code (T i))) (hr : Writes w x (fun i => code (r i))) :
    Writes w x (fun i => unary (Nat.log 2 (T i*(r i+3)))) := by
  have h := fast_budget.apply (u:=fun i => (T i,r i)) (EffectiveLibraryInteger.tuple hT hr)
  have he (n : ℕ) : code (List.replicate n false) = unary n := by
    change (List.replicate n false).map Γ'.bit = _
    rw [List.map_replicate]; rfl
  simp only [he] at h
  exact h

def project (second : Bool) : Reader Phase where
  initial := .tag
  next := fun
    | .tag,.bit false => .bit
    | .tag,_ => .skip
    | .bit,_ => .tag
    | .skip,_ => .skip
    | .rest,_ => .rest
  emit := fun
    | .bit,x => if second then [] else [x]
    | .skip,x => if second then [x] else []
    | _,_ => []
  finish _ := []

theorem project_pair (b : Bool) (xs ys : List Bool) :
    read (project b) ((pairBits xs ys).map Γ'.bit) =
    if b then ys.map Γ'.bit else xs.map Γ'.bit := by
  have he (s : Tape) : scan (project b) .skip s = if b then s else [] := by
    induction s with
    | nil => cases b <;> rfl
    | cons a s ih =>
      cases b
      · exact ih
      · exact congrArg (List.cons a) ih
  induction xs with
  | nil =>
    cases b
    · exact he (ys.map Γ'.bit)
    · exact he (ys.map Γ'.bit)
  | cons a xs ih =>
    cases b
    · exact congrArg (List.cons (Γ'.bit a)) ih
    · exact ih

open EffectiveLibraryInteger (chooseRecord strip strip_bits select_record)
variable {ι : Type} (params : Encoding ι Bool) {width : ι → ℕ}
  (D : ∀ t : ι × ℕ, Circuit (width t.1+1))

theorem precision : Writes (charge (requests params) D) (query (requests params))
    (fun t => unary t.2) := by
  have h := (poly_read (chooseRecord true)).apply (query_bound (requests params) D)
  have he (t : (ι × ℕ) × ℕ) :
      read (chooseRecord true) (query (requests params) t) = unsigned t.2 :=
    select_record true ((requests params).encode t.1) (unsigned t.2)
  simp only [he] at h
  exact EffectiveLibraryArithmetic.decode h X (by
    intro t
    rw [eval_X,charge]
    omega)

theorem encoded : Writes (charge (requests params) D) (query (requests params))
    (fun t => (pairBits (params.encode t.1.1) (encodeNat t.1.2)).map Γ'.bit) := by
  have h := (poly_read (chooseRecord false)).apply (query_bound (requests params) D)
  have he (t : (ι × ℕ) × ℕ) :
      read (chooseRecord false) (query (requests params) t) =
        ((requests params).encode t.1).map Γ'.bit ++ [.comma] :=
    select_record false _ (unsigned t.2)
  have hh := h.then_apply (poly_flatMap strip)
  simp only [he,strip_bits] at hh
  exact hh

theorem reciprocal : Writes (charge (requests params) D) (query (requests params))
    (fun t => code t.1.2) := by
  have h := (encoded params D).then_apply (poly_read (project true))
  simp only [project_pair,if_true] at h
  exact h

theorem original : Writes (charge (requests params) D) (query (requests params))
    (fun t => (params.encode t.1.1).map Γ'.bit) := by
  have h := (encoded params D).then_apply (poly_read (project false))
  simp only [project_pair,Bool.false_eq_true,if_false] at h
  exact h

end FourierSchur.TMRequest

end
end

-- TM List Walk
section

/-!
# Bounded application of a subroutine to each record

The loop carries a fixed auxiliary tape, an unread suffix and a growing
output. The procedure for a record may be partial away from actual input
pairs. Polynomial bounds on the two inputs and on each output follow
from the step-machine witnesses.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop EffectiveLibraryBits
open Polynomial

variable {ι α β : Type} {w : ι → ℕ} {x aux : ι → Tape}
  {xs : ι → List α} {e : α → Tape} {f : ι → α → Tape}

abbrev Items (xs : ι → List α) := {p : ι × α // p.2 ∈ xs p.1}
abbrev Steps (xs : ι → List α) := {p : ι × ℕ // p.2 < (xs p.1).length}

def item (j : Steps xs) : Items xs :=
  ⟨(j.val.1, (xs j.val.1)[j.val.2]'j.property),List.getElem_mem _⟩

def state (e : α → Tape) (a : Tape) (s : List α) (g : α → Tape) (j : ℕ) : Tape :=
  pack a (pack (store e (s.drop j)) ((s.take j).flatMap g))

theorem prefix_bound (g : α → Tape) (s : List α) (k : ℕ)
    (h : ∀ a ∈ s, (g a).length ≤ k) :
    (s.flatMap g).length ≤ s.length*k := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have h₁ := h a (List.mem_cons_self ..)
    have h₂ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem state_bound (e : α → Tape) (a : Tape) (s : List α) (g : α → Tape)
    (u v k : ℕ) (ha : a.length ≤ u) (hs : (store e s).length ≤ v)
    (h : ∀ b ∈ s, (g b).length ≤ k) (j : ℕ) :
    (state e a s g j).length ≤ 2*u + 1 + (2*v + 1 + v*k) := by
  have h₁ := (drop_le e s j).trans hs
  have h₂ := prefix_bound g (s.take j) k (fun b hb => h b (List.mem_of_mem_take hb))
  have h₃ := h₂.trans (Nat.mul_le_mul_right k
    ((List.length_take_le' _ _).trans ((count_le e s).trans hs)))
  rw [state,pack_length,pack_length]
  omega

theorem state_readable
    (ha : Writes w x aux) (hl : Writes w x (fun i => store e (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) (e t.val.2)) (fun t => f t.val.1 t.val.2)) :
    let y := fun j : Steps xs => state e (aux j.val.1) (xs j.val.1) (f j.val.1) j.val.2
    Writes (fun j : Steps xs => w j.val.1) y y := by
  obtain ⟨P,hP⟩ := ha.output_bound
  obtain ⟨Q,hQ⟩ := hl.output_bound
  obtain ⟨R,hR⟩ := hf.output_bound
  intro y
  apply poly_id.apply (Q := 2*P + 1 + (2*Q + 1 + Q*R))
  intro j
  simp only [eval_add,eval_mul,eval_one,eval_ofNat]
  exact state_bound e _ _ _ _ _ _ (hP _) (hQ _)
    (fun b hb => hR ⟨(_,b),hb⟩) j.val.2

theorem writes_congr (h : Writes w x aux) {v : ι → Tape} (he : ∀ i, aux i = v i) :
    Writes w x v := by
  rw [← funext he]
  exact h

theorem state_next
    (ha : Writes w x aux) (hl : Writes w x (fun i => store e (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) (e t.val.2)) (fun t => f t.val.1 t.val.2)) :
    Writes (fun j : Steps xs => w j.val.1)
      (fun j => state e (aux j.val.1) (xs j.val.1) (f j.val.1) j.val.2)
      (fun j => state e (aux j.val.1) (xs j.val.1) (f j.val.1) (j.val.2+1)) := by
  let a := fun j : Steps xs => aux j.val.1
  let u := fun j : Steps xs => e (item j).val.2
  let r := fun j : Steps xs => store e ((xs j.val.1).drop (j.val.2+1))
  let v := fun j : Steps xs => ((xs j.val.1).take j.val.2).flatMap (f j.val.1)
  let inp := fun j : Steps xs => state e (a j) (xs j.val.1) (f j.val.1) j.val.2
  let W := fun j : Steps xs => w j.val.1
  have h : Writes W inp (fun j => pack (a j) (pack (pack (u j) (r j)) (v j))) := by
    refine writes_congr (state_readable ha hl hf) ?_
    intro j
    rw [state,List.drop_eq_getElem_cons j.property,store_cons]
    rfl
  have he := writes_fst h
  have hu := writes_fst (writes_fst (writes_snd h))
  have hr := writes_snd (writes_fst (writes_snd h))
  have hv := writes_snd (writes_snd h)
  have hcall : Writes W (fun j => pack (a j) (u j)) (fun j => f j.val.1 (item j).val.2) :=
    hf.reindex item X (by intro j; rw [eval_X]; exact le_rfl)
  have ho := hv.append ((writes_pack he hu).trans hcall)
  refine writes_congr (writes_pack he (writes_pack hr ho)) ?_
  intro j
  rw [state,List.take_succ_eq_append_getElem j.property,List.flatMap_append,
    List.flatMap_singleton]
  rfl

theorem traverse
    (ha : Writes w x aux) (hl : Writes w x (fun i => store e (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) (e t.val.2)) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => (xs i).flatMap (f i)) := by
  let run := fun i => state e (aux i) (xs i) (f i)
  have h₀ : Writes w x (fun i => run i 0) :=
    writes_pack ha (writes_pack hl (ha.then_apply (Poly.const [])))
  have h := TMLoop.iterate (writes_length hl) run h₀ (state_next ha hl hf)
  unfold run state at h
  have ho := writes_snd (writes_snd h)
  simpa only [List.take_length] using ho

end FourierSchur.TMList

end
end

-- TM Word Reverse
section

/-! Reversing a tagged list on the typed TM2 interface. One step moves
the next whole entry to the front of the accumulator. Its unescaped tape
length may be arbitrary. The total encoded state size never increases. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMWord
open Model.Generation EffectiveLibraryBits TMList EffectiveLibraryTime
open Polynomial
variable {α : Type} [Data α]

def move (d : α) (v : Rows α × Rows α) : Rows α × Rows α :=
  (⟨v.1.vals.tail⟩,⟨v.1.vals.head?.getD d :: v.2.vals⟩)

theorem move_fast (d : α) : Fast (move d) := by
  have h := fast_id (α := Rows α × Rows α)
  have ht : Fast (fun v : Rows α × Rows α => Rows.mk v.1.vals.tail) := by
    have h' := Writes.then_apply h.fst (EffectiveLibraryScan.poly_read (field true))
    have he (x : Rows α) :
        EffectiveLibraryScan.read (field true) (code x) = store code x.vals.tail :=
      field_tail code x.vals
    simp only [he] at h'
    exact h'
  have hp := writes_head (e := code) (xs := fun v : Rows α × Rows α => v.1.vals) d h.fst
  have hs : Fast (fun v : Rows α × Rows α => Rows.mk (v.1.vals.head?.getD d :: v.2.vals)) := by
    have hh := writes_pack hp h.snd
    have he (v : Rows α × Rows α) : code (Rows.mk (v.1.vals.head?.getD d :: v.2.vals)) =
        pack (code (v.1.vals.head?.getD d)) (code v.2) := store_cons _ _ _
    unfold Fast
    simp only [he]
    exact hh
  exact ht.pair hs

omit [Data α] in
theorem move_run (d : α) (xs ys : List α) :
    (move d)^[xs.length] (⟨xs⟩,⟨ys⟩) = (⟨[]⟩,⟨xs.reverse ++ ys⟩) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,List.reverse_cons,List.append_assoc]
    exact ih (a :: ys)

theorem row_size (xs : List α) :
    size (Rows.mk xs) = (store code xs).length := rfl

theorem move_size (d : α) (xs ys : List α) (j : ℕ) (hj : j ≤ xs.length) :
    size ((move d)^[j] (⟨xs⟩,⟨ys⟩)) ≤ size (Rows.mk xs,Rows.mk ys) := by
  induction j generalizing xs ys with
  | zero => exact le_rfl
  | succ j ih =>
    cases xs with
    | nil => simp at hj
    | cons a xs =>
      rw [Function.iterate_succ_apply]
      apply (ih xs (a :: ys) (Nat.le_of_succ_le_succ hj)).trans
      simp only [size_pair,row_size,store_cons,pack_length]
      omega

theorem fast_reverse : Fast (fun x : Rows α => Rows.mk x.vals.reverse) := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    have he : (fun x : Rows α => Rows.mk x.vals.reverse) = fun x => x := by
      funext x
      obtain ⟨xs⟩ := x
      cases xs with
      | nil => rfl
      | cons a _ => exact (h.false a).elim
    rw [he]
    exact fast_id
  | inr h =>
    let d := Classical.choice h
    have init : Fast (fun x : Rows α => (x,Rows.mk ([] : List α))) :=
      fast_id.pair (fast_const _)
    have hi := iterate (fast_length (α := α)) init (move_fast d) (2*X+1) (by
      intro x j hj
      rw [List.length_replicate] at hj
      refine (move_size d x.vals [] j hj).trans ?_
      rw [eval_add,eval_mul,eval_ofNat,eval_X,eval_one,size_pair]
      exact le_rfl)
    have hf := hi.snd
    have he (x : Rows α) : (move d)^[x.vals.length] (x,Rows.mk []) =
        (Rows.mk [],Rows.mk x.vals.reverse) := by
      obtain ⟨xs⟩ := x
      simpa only [List.append_nil] using move_run d xs []
    simp only [List.length_replicate,he] at hf
    exact hf

end FourierSchur.TMWord

end
end

-- Holomorphic Prefix
section

/-! # Lemma 6.3. Converting a mixed site product to the paired-word coordinates -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HolomorphicPrefix

open Set Matrix PrefixCoordinates HeckeTensor PhaseLogHecke PhaseLogImage PhaseLogSectors
open HolomorphicProduct HolomorphicPhase HilbertConnection

variable {k d : ℕ} {K : ℝ} {L : List (ℝ → O k d)}

def toRegister (k d : ℕ) : O k d ≃⋆ₐ[ℂ] Op (EuclideanSpace ℂ (Register k d)) :=
  (op k d).symm.trans (Matrix.toEuclideanCLM (n:=Register k d) (𝕜:=ℂ))

def convert (L : List (ℝ → O k d)) : Connections k d :=
  L.map fun F h => toRegister k d (F h)

theorem length (L : List (ℝ → O k d)) : (convert L).length = L.length :=
  List.length_map _

theorem product_eq (L : List (ℝ → O k d)) (h : ℝ) :
    product (convert L) h = toRegister k d (product L h) := by
  simp only [convert,product,List.map_map,Function.comp_def,map_list_prod]

theorem matrix_eq (L : List (ℝ → O k d)) (h : ℝ) :
    matrix (convert L) h = (op k d).symm (product L h) := by
  rw [HolomorphicPhase.matrix,product_eq]
  exact (Matrix.toEuclideanCLM (n:=Register k d) (𝕜:=ℂ)).symm_apply_apply _

theorem factors (hf : ∀ F ∈ L, Factor K F) : ∀ F ∈ convert L, Factor K F := by
  intro F hF
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hF
  exact HolomorphicMap.factor (toRegister k d) (hf G hG)

theorem carries {T : Realization k d} (hk : 2 ≤ K) (hn : (L.length:ℝ) ≤ K)
    (hf : ∀ F ∈ L, Factor K F)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a))
      ((op k d).symm (product L a) * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Sectors (Real.exp (-Real.pi*a))
      ((op k d).symm (product L a) * atParameter T 0)) :
    Carries T (convert L) := by
  apply HolomorphicSectors.carries hk (by rwa [length]) (factors hf)
  · intro a ha
    rw [matrix_eq]
    exact hw a ha
  · intro a ha
    rw [matrix_eq]
    exact hg a ha

end FourierSchur.HolomorphicPrefix

end
end

-- Interaction Layer Width Stride
section

/-! A common static slot address for all lengths in one dyadic layer.
Padding changes the two masks but not the address or the letter offset. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset QueryCapacity PrefixCoordinates
variable {k M u j a b : ℕ}

theorem scale_mem (M u : ℕ) : scale M u ∈ buckets M := by
  by_cases h : u ≤ Nat.clog 2 M
  · exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩
  have hm := Nat.le_pow_clog (by decide : 1 < 2) M
  have hu : M ≤ 2^u := hm.trans (Nat.pow_le_pow_right (by decide) (le_of_not_ge h))
  rw [scale,min_eq_left hu]
  simpa only [cap,scale,min_eq_left hm] using cap_mem (le_refl M)

theorem slot_lt (ha : a < M) (hj : 2*j ≤ a / 2^u) :
    j < 4*M / scale M u := by
  have h0 := lt_of_le_of_lt (Nat.zero_le _) ha
  have hp := bucket_pos h0 (scale_mem M u)
  have hs : scale M u ≤ M := min_le_left _ _
  have ht : scale M u ≤ 2^u := min_le_right _ _
  have h : j * scale M u ≤ a :=
    (Nat.mul_le_mul (show j ≤ a / 2^u by omega) ht).trans (Nat.div_mul_le_self _ _)
  apply Nat.le_div_iff_mul_le hp |>.mpr
  rw [Nat.succ_mul]
  omega

theorem offset_lt (ha : a < M) : a % 2^u < scale M u :=
  lt_min ((Nat.mod_le _ _).trans_lt ha) (Nat.mod_lt _ (by positivity))

def lane (M u : ℕ) (hk : k ≤ M) (s : Sites k) : Fin (scale M u) :=
  ⟨s.2.val % 2^u,offset_lt (s.2.isLt.trans_le hk)⟩

theorem recover (s : Sites k) (hk : k ≤ M) :
    (lane M u hk s).val + 2^u * (s.2.val / 2^u) = s.2.val := Nat.mod_add_div _ _

theorem fits_capacity (hk : k ≤ M) (X : Finset (Sites k)) (c : Bool) (q : ℕ)
    (h : ∀ s ∈ X, s.1 = c ∧ s.2.val / 2^u = q) : X.card ≤ scale M u := by
  have hn : Set.InjOn (lane M u hk) X := by
    intro s hs z hz hl
    obtain ⟨hs₁,hs₂⟩ := h _ hs
    obtain ⟨hz₁,hz₂⟩ := h _ hz
    refine Prod.ext (hs₁.trans hz₁.symm) (Fin.ext ?_)
    exact (recover (u := u) s hk).symm.trans
      ((congrArg₂ (· + ·) (congrArg Fin.val hl)
        (congrArg (2^u * ·) (hs₂.trans hz₂.symm))).trans (recover z hk))
  rw [← card_image_of_injOn hn]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

end FourierSchur.InteractionLayerAddress

end
end

-- Seed Frame
section

/-! # Lemma 6.3. Nested matching pairs and their spectator amplitudes -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.SeedFrame

open PrefixCoordinates MixedConnection TwistTree TwoGroupsFrameSites
open Function Finset

variable {k d : ℕ} {l : List (Fin k)} {r : Fin k}

abbrev V (k d : ℕ) := Space (Sites k) (Fin d)

def wrap : List (Fin k) → Site (Sites k)
  | [] => .empty
  | r :: l => .node (.leaf (false,r)) (.node (wrap l) (.leaf (true,r)))

theorem leaves (l : List (Fin k)) :
    (wrap l).leaves = l.map (Prod.mk false) ++ l.reverse.map (Prod.mk true) := by
  induction l <;> simp_all [wrap,Site.leaves]

theorem support (x : Sites k) : x ∈ (wrap l).support ↔ x.2 ∈ l := by
  obtain ⟨b,i⟩ := x
  cases b <;> simp [Site.support,leaves]

theorem valid (hl : l.Nodup) : (wrap l).Valid := by
  rw [Site.Valid,leaves,List.nodup_append]
  refine ⟨hl.map (fun _ _ h => congrArg Prod.snd h),
    (List.nodup_reverse.mpr hl).map (fun _ _ h => congrArg Prod.snd h),?_⟩
  intro x hx y hy hxy
  subst y
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,he⟩ := List.mem_map.mp hy
  simp at he

def Free (f : V k d) (r : Fin k) : Prop :=
  ∀ (b : Bool) (x : Sites k → Fin d) (i : Fin d), f (update x (b,r) i) = f x

def Spectator (f : V k d) (l : List (Fin k)) : Prop := ∀ r ∈ l, Free f r

def fix (r : Fin k) (f : V k d) (i j : Fin d) : V k d :=
  WithLp.toLp 2 fun x => if x (false,r) = i ∧ x (true,r) = j then f x else 0

def pair (a : Fin d → ℂ) (x : Sites k → Fin d) (r : Fin k) : ℂ :=
  if x (false,r) = x (true,r) then a (x (false,r)) else 0

def state (l : List (Fin k)) (a : Fin d → ℂ) (f : V k d) : V k d :=
  WithLp.toLp 2 fun x => (∏ r ∈ l.toFinset, pair a x r) * f x

theorem fix_apply (r : Fin k) (f : V k d) (i j : Fin d) (x : Sites k → Fin d) :
    fix r f i j x = if x (false,r) = i ∧ x (true,r) = j then f x else 0 := rfl

theorem state_apply (l : List (Fin k)) (a : Fin d → ℂ) (f : V k d)
    (x : Sites k → Fin d) :
    state l a f x = (∏ r ∈ l.toFinset, pair a x r) * f x := rfl

variable {f : V k d}

theorem free_tail (hf : Spectator f (r::l)) : Spectator f l :=
  fun _ hi => hf _ (List.mem_cons_of_mem _ hi)

theorem spectator_fix (hr : r ∉ l) (hf : Spectator f l) (i j : Fin d) :
    Spectator (fix r f i j) l := by
  intro p hp b x v
  have hne : r ≠ p := by rintro rfl; exact hr hp
  simp [fix_apply,Function.update_of_ne,hne,hf p hp b x v]

theorem free_state (a : Fin d → ℂ) (hr : r ∉ l) (hf : Free f r) :
    Free (state l a f) r := by
  intro b x v
  rw [state_apply,state_apply,hf b x v]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : p ≠ r := fun he => hr (he ▸ List.mem_toFinset.mp hp)
  simp [pair,Function.update_of_ne,hne]

theorem swap_fix (l : List (Fin k)) (r : Fin k) (a : Fin d → ℂ) (f : V k d)
    (i j : Fin d) :
    state l a (fix r f i j) = fix r (state l a f) i j := by
  apply PiLp.ext
  intro x
  simp [state_apply,fix_apply]

theorem state_cons (hr : r ∉ l) (a : Fin d → ℂ) (f : V k d) :
    state (r::l) a f = ∑ j : Fin d, a j • state l a (fix r f j j) := by
  apply PiLp.ext
  intro x
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,state_apply,
    List.toFinset_cons,Finset.prod_insert (mt List.mem_toFinset.mp hr)]
  rw [Finset.sum_eq_single (x (false,r))]
  · by_cases h : x (false,r) = x (true,r)
    · simp [pair,fix_apply,h,mul_assoc]
    · simp [pair,fix_apply,h,Ne.symm h]
  · intro y _ hy
    simp [fix_apply,Ne.symm hy]
  · simp

theorem local_frame (hf : Free f r) :
    Frame Prod.fst {(false,r)} {(true,r)} false true (fix r f) := by
  constructor
  · intro u v i j
    apply PiLp.ext
    intro x
    simp only [block,Finset.sum_singleton,oriented,Bool.false_eq_true,if_false,
      letter_apply,fix_apply,update_self,update_of_ne (show (true,r) ≠ (false,r) by simp),
      hf false,act]
    by_cases h : v = i <;> simp [h,fix_apply,ite_and]
  · intro u v i j
    apply PiLp.ext
    intro x
    simp only [block,Finset.sum_singleton,oriented,if_true,Collective.dual,
      _root_.neg_apply,PiLp.neg_apply,letter_apply,fix_apply,update_self,
      update_of_ne (show (false,r) ≠ (true,r) by simp),hf true,act]
    by_cases h : u = j <;> simp [h,fix_apply,ite_and]
    split_ifs <;> simp_all

end FourierSchur.SeedFrame

end
end

-- Two Groups Projector
section

/-!
# Identification from one eigenspace of a Hecke generator

An orthogonal projector is determined by its range. In the unnormalized
convention used here this is an equality between the two shifts after
scaling by their respective positive eigenvalues.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsProjector
open Finset MixedConnection PrefixCoordinates

variable {k d : ℕ} {i j : Fin k} {b : Bool} {t : ℝ}

def traceValue (t : ℝ) : ℂ := (t:ℂ) + (t:ℂ)⁻¹

def shift (t : ℝ) (k d : ℕ) (b : Bool) (u : ℕ) : O k d :=
  G t k d b u + (t:ℂ)⁻¹ • (1 : O k d)

def e (w : Sites k → Fin d) : Space (Sites k) (Fin d) := EuclideanSpace.single w 1

theorem ext {M N : O k d} (he : ∀ w, M (e w) = N (e w)) : M = N := by
  apply ContinuousLinearMap.ext
  intro f
  have hf : (∑ w, f w • e w) = f := by
    apply PiLp.ext
    intro x
    simp [e,WithLp.ofLp_sum,Finset.sum_apply,Pi.single_apply]
  rw [← hf,map_sum,map_sum]
  exact sum_congr rfl fun w _ => by rw [map_smul,map_smul,he]

theorem G_quad (ht : 0 < t) (d : ℕ) (b : Bool) (hij : i.val+1 = j.val) :
    G t k d b i.val * G t k d b i.val =
      ((t:ℂ) - (t:ℂ)⁻¹) • G t k d b i.val + 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply PiLp.ext
  intro x
  have h := congrFun (Hecke.tensor_quadratic (Complex.ofReal_ne_zero.mpr ht.ne')
    (b,i) (b,j) f.ofLp) x
  simpa only [Hecke.tensor_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    mul_apply_eq_comp,G_apply _ b hij,_root_.add_apply,_root_.smul_apply,
    PiLp.add_apply,PiLp.smul_apply] using! h

theorem shift_quad (ht : 0 < t) (d : ℕ) (b : Bool) (hij : i.val+1 = j.val) :
    shift t k d b i.val * shift t k d b i.val =
      traceValue t • shift t k d b i.val := by
  have h := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [shift,traceValue,add_mul,mul_add,mul_add,G_quad ht d b hij,
    mul_smul_comm,mul_one,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    smul_add,add_smul (t:ℂ),add_smul (t:ℂ),smul_smul (t:ℂ),
    mul_inv_cancel₀ h,one_smul,sub_smul]
  abel

theorem shift_star (t : ℝ) (k d : ℕ) (b : Bool) (u : ℕ) :
    star (shift t k d b u) = shift t k d b u := by
  simp [shift,G_star]

theorem shift_single (t : ℝ) (b : Bool) (hij : i.val+1 = j.val) (w : Sites k → Fin d) :
    shift t k d b i.val (e w) =
      e (w ∘ Equiv.swap (b,i) (b,j)) +
        (Hecke.diagonal t (w (b,i)) (w (b,j)) + (t:ℂ)⁻¹) • e w := by
  rw [shift,_root_.add_apply,_root_.smul_apply,add_smul,e,G_single t b hij,add_assoc]
  rfl

theorem shift_one (b : Bool) (hij : i.val+1 = j.val) (w : Sites k → Fin d) :
    shift 1 k d b i.val (e w) = e (w ∘ Equiv.swap (b,i) (b,j)) + e w := by
  simp [shift_single _ b hij,Hecke.diagonal]

def Lines (W : O k d) (b : Bool) (u : ℕ) (t : ℝ) :=
  ∀ w, ∃ c : ℂ, c ≠ 0 ∧ W (shift 1 k d b u (e w)) = c • shift t k d b u (e w)

theorem intertwine {W : O k d} (hw : W ∈ unitary (O k d))
    (ht : 0 < t) (hij : i.val+1 = j.val) (hl : Lines W b i.val t) :
    (2:ℂ) • (shift t k d b i.val * W) =
      traceValue t • (W * shift 1 k d b i.val) := by
  let Q := shift t k d b i.val
  let P := shift 1 k d b i.val
  have hp : P * P = (2:ℂ) • P := by
    simpa [P,traceValue,one_add_one_eq_two] using shift_quad (t:=1) zero_lt_one d b hij
  have hq : Q * Q = traceValue t • Q := shift_quad ht d b hij
  have h1 : Q * (W * P) = traceValue t • (W * P) := by
    apply ext
    intro w
    obtain ⟨c,_,hc⟩ := hl w
    change W (P (e w)) = c • Q (e w) at hc
    change Q (W (P (e w))) = traceValue t • W (P (e w))
    rw [hc,map_smul,← mul_apply_eq_comp,hq,_root_.smul_apply,smul_comm]
  have h2 : P * (star W * Q) = (2:ℂ) • (star W * Q) := by
    apply ext
    intro w
    obtain ⟨c,hn,hc⟩ := hl w
    change W (P (e w)) = c • Q (e w) at hc
    change P (star W (Q (e w))) = (2:ℂ) • star W (Q (e w))
    apply smul_right_injective _ hn
    dsimp only
    rw [smul_comm c (2:ℂ),← map_smul,← map_smul,← hc,
      ← mul_apply_eq_comp (star W),Unitary.star_mul_self_of_mem hw]
    change P (P (e w)) = (2:ℂ) • P (e w)
    rw [← mul_apply_eq_comp,hp,_root_.smul_apply]
  have h3 := congrArg star h2
  simp only [P,Q,star_mul,star_smul,star_star,shift_star,star_ofNat] at h3
  rw [← h3,mul_assoc]
  exact h1

end FourierSchur.TwoGroupsProjector

end
end

-- Prefix Projection
section

/-! # Lemma 6.3. Projections onto the classical prefix diagrams -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PrefixProjection
open HeckeEncoding HeckeTensor PhaseLogHecke PhaseLogJucys PhaseLogSectors Matrix

variable {k d n : ℕ} {b : Bool} {i j : Fin k} (T : Realization k d)

def select (b : Bool) (n : ℕ) (x y : Labels k d) : ℂ :=
  if diagram b n y = diagram b n x then 1 else 0

def D (b : Bool) (n : ℕ) (x : Labels k d) : Matrix (Labels k d) (Labels k d) ℂ :=
  diagonal (select b n x)

def P (b : Bool) (n : ℕ) (x : Labels k d) : Matrix (Register k d) (Register k d) ℂ :=
  atParameter T 0 * D b n x * (atParameter T 0)ᴴ

theorem P_star (b : Bool) (n : ℕ) (x : Labels k d) :
    (P T b n x)ᴴ = P T b n x := by
  have hd : (D b n x)ᴴ = D b n x := by
    rw [D,Matrix.diagonal_conjTranspose]
    congr 1
    funext y
    simp [select,apply_ite star]
  rw [P,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hd,Matrix.mul_assoc]

theorem P_at (b : Bool) (n : ℕ) (x : Labels k d) :
    P T b n x * atParameter T 0 = atParameter T 0 * D b n x := by
  rw [P,Matrix.mul_assoc,PhaseLogHecke.isometry,Matrix.mul_one]

theorem at_P (b : Bool) (n : ℕ) (x : Labels k d) :
    (atParameter T 0)ᴴ * P T b n x = D b n x * (atParameter T 0)ᴴ := by
  rw [P,← Matrix.mul_assoc,← Matrix.mul_assoc,PhaseLogHecke.isometry,Matrix.one_mul]

theorem P_col (b : Bool) (n : ℕ) (x y : Labels k d) :
    P T b n x *ᵥ PrefixTableau.col T y = select b n x y • PrefixTableau.col T y := by
  funext w
  change (P T b n x * atParameter T 0) w y = select b n x y * atParameter T 0 w y
  rw [P_at,D,Matrix.mul_diagonal,mul_comm]

theorem preserve (b : Bool) (hij : i.val+1 = j.val) (hj : j.val < n)
    (x y : Labels k d) (hy : diagram b n y = diagram b n x) :
    P T b n x *ᵥ (side b (family 1 k d i.val) *ᵥ PrefixTableau.col T y) =
      side b (family 1 k d i.val) *ᵥ PrefixTableau.col T y := by
  rw [PrefixTableau.expand,Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Matrix.mulVec_smul,P_col]
  by_cases h : PrefixTableau.entry b i.val y U = 0
  · rw [h,zero_smul,zero_smul]
  · rw [select,if_pos ((PrefixTableau.support b hij hj y U h).trans hy),one_smul]

theorem compatible (b : Bool) (hij : i.val+1 = j.val) (hj : j.val < n)
    (x : Labels k d) : Commute (side b (family 1 k d i.val)) (P T b n x) := by
  let G := side b (family 1 k d i.val)
  let A := atParameter T 0
  let Q := P T b n x
  have hq : Q * (G*A) * D b n x = G*A * D b n x := by
    ext w y
    rw [D,Matrix.mul_diagonal,Matrix.mul_diagonal]
    by_cases hy : diagram b n y = diagram b n x
    · exact congrArg (· * select b n x y) (congrFun (preserve T b hij hj x y hy) w)
    · simp [select,hy]
  have hh : Q * (G * Q) = G * Q := by
    have he := congrArg (· * Aᴴ) hq
    change Q * (G * (A * D b n x * Aᴴ)) = G * (A * D b n x * Aᴴ)
    simpa only [Matrix.mul_assoc] using he
  have hs : Gᴴ = G := side_star _ _ (family_star _ _ _ _)
  have hp : Qᴴ = Q := P_star T b n x
  have he := congrArg Matrix.conjTranspose hh
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp,hs,Matrix.mul_assoc] at he
  exact hh.symm.trans he

theorem compress {M : Matrix (Register k d) (Register k d) ℂ}
    (h : ∀ x : Labels k d, Commute M (P T b n x)) :
    ∃ C : Matrix (Labels k d) (Labels k d) ℂ,
      M * atParameter T 0 = atParameter T 0 * C ∧
      ∀ x y, diagram b n x ≠ diagram b n y → C x y = 0 := by
  let A := atParameter T 0
  let C := Aᴴ * M * A
  have hA : Aᴴ * A = 1 := PhaseLogHecke.isometry T 0
  have hh (y : Labels k d) : P T b n y * (M * A) = M * A * D b n y := by
    rw [← Matrix.mul_assoc,← (h y).eq,Matrix.mul_assoc,
      show P T b n y * A = A * D b n y from P_at T b n y,Matrix.mul_assoc]
  refine ⟨C,?_,?_⟩
  · ext w y
    have hp : A * Aᴴ * P T b n y = P T b n y := by
      change A * Aᴴ * (A * _ * _) = A * _ * _
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc A Aᴴ,hA,Matrix.mul_one]
    have he : M * A * D b n y = A * C * D b n y := by
      calc
        _ = P T b n y * (M * A) := (hh y).symm
        _ = A * Aᴴ * P T b n y * (M * A) := by rw [hp]
        _ = A * C * D b n y := by
          rw [Matrix.mul_assoc (A * Aᴴ),hh]
          simp only [C,Matrix.mul_assoc]
    have ha := congrArg (fun Z => Z w y) he
    simpa [D,Matrix.mul_diagonal,select] using ha
  · intro x y hxy
    have he : D b n y * C = C * D b n y := by
      change D b n y * (Aᴴ * M * A) = Aᴴ * M * A * D b n y
      have hd : D b n y * Aᴴ = Aᴴ * P T b n y := (at_P T b n y).symm
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hd]
      simp only [Matrix.mul_assoc,hh]
    have ha := congrArg (fun Z => Z x y) he
    simpa [D,Matrix.diagonal_mul,Matrix.mul_diagonal,select,hxy] using ha.symm

end FourierSchur.PrefixProjection

end
end

-- Hodge Code Pair
section

/-! # D.3. The two ordered words and the reference filling -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgeCode
open Tableaux RectSpec
variable {N d v : ℕ}

structure Pair (N d v : ℕ) where
  k : ℕ
  n : ℕ
  hk : k ≤ N
  hn : n ≤ N
  size : k+n = N
  m : Word k v
  u : Word n v
  a : Word k d
  b : Word n d
  hm : Monotone m
  hu : Monotone u
  ha : ordered m a
  hb : ordered u b
  hf : full (Fin.append m u) (Fin.append a b)
  y : Word k d
  z : Word n d
  hy : ordered m y
  hz : ordered u z
  hfull : full (Fin.append m u) (Fin.append y z)

def Pair.C (p : Pair N d v) := control p.hk p.hn p.m p.u p.a p.b
def Pair.Y (p : Pair N d v) := CosetPad.pad p.hk p.y
def Pair.Z (p : Pair N d v) := CosetPad.pad p.hn p.z

end FourierSchur.HodgeCode

end
end

-- Rect Change
section

/-! # Lemma 5.2. Replacing the second tableau in the ordinary Schur basis -/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
open scoped Classical
namespace FourierSchur.RectChange
open Tableaux RectTrace HeckeTensor HeckeCharacter Matrix
variable {k d : ℕ} {r : Shape k}

/-- Apply (2.6) to the second word. -/
def read (M : Mat k d) (x : Word k d) (l : SchurLabel k d) : ℂ :=
  Canonical.transform (fun y => M x y) l

/-- Retain the semistandard label and change only the standard tableau. -/
def change (C Q : SYT r) (M : Mat k d) : Mat k d :=
  Matrix.of fun x y => ∑ G : SSYT r d, read M x ⟨r,G,C⟩ * Canonical.basis ⟨r,G,Q⟩ y

theorem inner (M : Mat k d) (x : Word k d) (l : SchurLabel k d) :
    read M x l = Coset.ip (Canonical.basis l) (fun y => M x y) :=
  (SchurBasis.schur_entry _ Canonical.vectors (SchurAssembly.irreps _)
    (Canonical.complete k) l _).symm

theorem coefficient (P C : SYT r) (hd : height r ≤ d) (x : Word k d) (l : SchurLabel k d) :
    read (W1 P C hd) x l =
      (∑ G : SSYT r d, Canonical.basis ⟨r,G,P⟩ x *
        (if l = ⟨r,G,C⟩ then 1 else 0)) / (Real.sqrt (Fintype.card (SSYT r d)) : ℂ) := by
  rw [inner,Coset.ip]
  simp only [W1_formula,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro G _
  rw [← Canonical.orthonormal l ⟨r,G,C⟩,Coset.ip,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [RectPhase.basis_amplitude G C y,Complex.star_def,Complex.conj_ofReal]
  ring

theorem support (P C : SYT r) (hd : height r ≤ d) (x : Word k d) (l : SchurLabel k d)
    (hl : ∀ G : SSYT r d, l ≠ ⟨r,G,C⟩) : read (W1 P C hd) x l = 0 := by
  simp [coefficient,hl]

theorem on_column (P C : SYT r) (hd : height r ≤ d) (x : Word k d) (G : SSYT r d) :
    read (W1 P C hd) x ⟨r,G,C⟩ =
      Canonical.basis ⟨r,G,P⟩ x / (Real.sqrt (Fintype.card (SSYT r d)) : ℂ) := by
  rw [coefficient,Finset.sum_eq_single G]
  · simp
  · intro H _ h
    simp [Ne.symm h]
  · simp

theorem replace (P C Q : SYT r) (hd : height r ≤ d) :
    change C Q (W1 P C hd) = W1 P Q hd := by
  ext x y
  rw [change,Matrix.of_apply,W1_formula,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro G _
  rw [on_column,RectPhase.basis_amplitude G Q y,Complex.star_def,Complex.conj_ofReal]
  ring

end FourierSchur.RectChange

end
end

-- Hodge Orbit
section

/-! # Lemma 5.2. Decomposition of an alternating function into sorted orbits -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeOrbit
open Tableaux RectSpec HodgeCode
variable {k d v : ℕ} {m : Word k v} {x y : Word k d}

def pair (m : Word k v) (x : Word k d) (i : Fin k) : Fin v ×ₗ Fin d :=
  toLex (m i,x i)

theorem strict (hm : Monotone m) (hx : ordered m x) : StrictMono (pair m x) := by
  intro i j h
  exact Prod.Lex.toLex_lt_toLex'.mpr ⟨hm h.le,hx i j h⟩

theorem representative (hm : Monotone m) (hx : Function.Injective (fun i => (m i,x i))) :
    ∃ y : Word k d, ordered m y ∧ ∃ p : Stab m, x = y ∘ p.val := by
  let p := Tuple.sort (pair m x)
  have hs : Monotone (pair m x ∘ p) := Tuple.monotone_sort _
  have hu : StrictMono (pair m x ∘ p) := hs.strictMono_of_injective
    (fun _ _ he => p.injective (hx (congrArg ofLex he)))
  have h : Monotone (m ∘ p) := fun _ _ hij => (Prod.Lex.toLex_le_toLex'.mp (hs hij)).1
  have e : m ∘ p = m := Tuple.unique_monotone h (τ:=Equiv.refl _) hm
  refine ⟨x ∘ p, ?_, ⟨p⁻¹,?_⟩, ?_⟩
  · intro i j hij he
    exact (Prod.Lex.toLex_lt_toLex'.mp (hu hij)).2
      ((congrFun e i).trans (he.trans (congrFun e j).symm))
  · funext i
    simpa using (congrFun e (p.symm i)).symm
  · funext i
    simp

def act (q : {x : Word k d // ordered m x} × Stab m) : Word k d :=
  q.1.val ∘ q.2.val

theorem unsort (a : {x : Word k d // ordered m x}) (p : Stab m) :
    pair m (act (a,p)) ∘ p.val.symm = pair m a.val := by
  funext i
  have h : m (p.val.symm i) = m i := by simpa using (congrFun p.property (p.val.symm i)).symm
  simp [pair,act,h]

theorem injective (d : ℕ) (hm : Monotone m) : Function.Injective (act (m:=m) (d:=d)) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  have e := unsort a p
  rw [h] at e
  have e' := unsort b q
  have h₁ : Monotone (pair m (act (b,q)) ∘ p.val.symm) := by
    rw [e]
    exact (strict hm a.property).monotone
  have h₂ : Monotone (pair m (act (b,q)) ∘ q.val.symm) := by
    rw [e']
    exact (strict hm b.property).monotone
  have he : pair m a.val = pair m b.val := e.symm.trans ((Tuple.unique_monotone h₁ h₂).trans e')
  have he' : a = b := Subtype.ext (funext fun i =>
    congrArg (fun j : Fin v ×ₗ Fin d => (ofLex j).2) (congrFun he i))
  subst b
  refine Prod.ext rfl ?_
  change p = q
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply (strict hm a.property).injective
  exact congrArg toLex (Prod.ext ((congrFun p.property i).trans (congrFun q.property i).symm)
    (congrFun h i))

theorem expand {E : Type*} [AddCommMonoid E] [Module ℂ E] (hm : Monotone m)
    {f : Word k d → ℂ} (ha : alt m f) (G : Word k d → E) :
    ∑ x, f x • G x =
      ∑ x : {x : Word k d // ordered m x}, ∑ p : Stab m,
        (sign p.val * f x.val) • G (x.val ∘ p.val) := by
  have he := Fintype.sum_of_injective _ (injective d hm)
    (fun q => (sign q.2.val * f q.1.val) • G (act q)) (fun x => f x • G x)
  rw [Fintype.sum_prod_type] at he
  symm
  apply he
  · intro x hx
    have hf : f x = 0 := by
      by_contra hn
      obtain ⟨y,hy,p,hp⟩ := representative hm (RectDet.injective ha hn)
      exact hx ⟨(⟨y,hy⟩,p),hp.symm⟩
    rw [hf,zero_smul]
  · rintro ⟨a,p⟩
    simp only [act,ha _ p.property]

end FourierSchur.HodgeOrbit

end
end

-- Rect Hodge Signs
section

/-! # D.3. Transformation laws and support of the signed complementary kernel -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open scoped Classical
namespace FourierSchur.RectHodge
open RectSpec Tableaux
variable {k n d v : ℕ} {m : Word k v} {u : Word n v} {a y : Word k d} {b z : Word n d}

theorem sign_one : sign (1 : Perm k) = 1 := by simp [sign]

theorem sign_mul (g h : Perm k) : sign (g*h) = sign g * sign h := by simp [sign]

theorem sign_square (g : Perm k) : sign g * sign g = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h <;> simp [sign,h]

theorem sign_abs (g : Perm k) : ‖sign g‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h|h <;> simp [sign,h]

theorem permuted (g : Perm k) (hg : m ∘ g = m) : full m (y ∘ g) ↔ full m y := by
  have he : (fun i => (m i,(y ∘ g) i)) = (fun i => (m i,y i)) ∘ g := by
    funext i
    exact Prod.ext (congrFun hg i).symm rfl
  unfold full
  rw [he]
  exact Function.Bijective.of_comp_iff _ g.bijective

theorem signed_zero (hf : full m a) (h : ¬ full m y) : signed m a y = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  apply if_neg
  rintro rfl
  exact h ((permuted _ g.property).mpr hf)

theorem signed_abs (hf : full m a) (h : full m y) : ‖signed m a y‖ = 1 := by
  obtain ⟨p,rfl⟩ := RectDet.source hf h.1
  rw [RectDet.signed_on hf,sign_abs]

theorem signed_covariant (hf : full m a) : alt m (signed m a) := by
  intro g hg x
  by_cases h : full m x
  · obtain ⟨p,rfl⟩ := RectDet.source hf h.1
    let q : Stab m := ⟨p.val*g,by
      change (m ∘ p.val) ∘ g = m
      rw [p.property,hg]⟩
    change signed m a (a ∘ q.val) = _
    rw [RectDet.signed_on hf,RectDet.signed_on hf]
    exact (sign_mul p.val g).trans (mul_comm _ _)
  rw [signed_zero hf (mt (permuted g hg).mp h), signed_zero hf h,mul_zero]

def block (p : Perm k) (q : Perm n) : Perm (k+n) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr p q)

theorem block_sign (p : Perm k) (q : Perm n) :
    sign (block p q) = sign p * sign q := by
  simp [sign,block,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]

theorem append_block (x : Word k d) (w : Word n d) (p : Perm k) (q : Perm n) :
    Fin.append x w ∘ block p q = Fin.append (x ∘ p) (w ∘ q) := by
  funext i
  obtain ⟨j|j,rfl⟩ := (finSumFinEquiv : Fin k ⊕ Fin n ≃ Fin (k+n)).surjective i
  · simp only [Function.comp_apply,block,Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    change Fin.append x w (Fin.castAdd n (p j)) = Fin.append _ _ (Fin.castAdd n j)
    rw [Fin.append_left,Fin.append_left]
    rfl
  · simp only [Function.comp_apply,block,Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
    change Fin.append x w (Fin.natAdd k (q j)) = Fin.append _ _ (Fin.natAdd k j)
    rw [Fin.append_right,Fin.append_right]
    rfl

theorem kernel_covariant (hf : fills m u a b) (p : Stab m) (q : Stab u)
    (y : Word k d) (z : Word n d) :
    kernel m u a b (y ∘ p.val) (z ∘ q.val) =
      sign p.val * sign q.val * kernel m u a b y z := by
  have h : Fin.append m u ∘ block p.val q.val = Fin.append m u := by
    rw [append_block,p.property,q.property]
  rw [kernel,← append_block,signed_covariant hf _ h,block_sign]
  rfl

theorem kernel_right (hf : fills m u a b) (y : Word k d) (z : Word n d) (q : Stab u) :
    kernel m u a b y (z ∘ q.val) = sign q.val * kernel m u a b y z := by
  have h := kernel_covariant hf ⟨1,rfl⟩ q y z
  rw [show sign (1:Perm k) = 1 from sign_one, one_mul] at h
  exact h

theorem kernel_left (hf : fills m u a b) (y : Word k d) (z : Word n d) (p : Stab m) :
    kernel m u a b (y ∘ p.val) z = sign p.val * kernel m u a b y z := by
  have h := kernel_covariant hf p ⟨1,rfl⟩ y z
  rw [show sign (1:Perm n) = 1 from sign_one, mul_one] at h
  exact h

theorem kernel_zero (hf : fills m u a b) (h : ¬ fills m u y z) :
    kernel m u a b y z = 0 := signed_zero hf h

theorem kernel_abs (hf : fills m u a b) (h : fills m u y z) :
    ‖kernel m u a b y z‖ = 1 := signed_abs hf h

theorem kernel_diagonal (hf : fills m u a b) : kernel m u a b a b = 1 :=
  (RectDet.signed_on hf ⟨1,rfl⟩).trans sign_one

end FourierSchur.RectHodge

end
end

-- Rect Layout Order
section

/-! # Lemma 5.2. Column order and completion with a prescribed prefix -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RectLayout
open Tableaux RectSpec Finset
open Encoding (rank rank_lt rank_bijection complete_rectangle completionKey)
open scoped Classical

variable {k n d v : ℕ} {r : Shape k}

def number {α : Type} [Fintype α] {f : α → ℕ} (hf : Function.Injective f)
    (he : Fintype.card α = k) : α ≃ Fin k :=
  (Equiv.ofBijective _ (rank_bijection hf)).trans (finCongr he)

theorem number_val {α : Type} [Fintype α] {f : α → ℕ} (hf : Function.Injective f)
    (he : Fintype.card α = k) (x : α) :
    (number hf he x).val = rank f x := rfl

def key (x : Cell r) := (col x).val * k + (row x).val

theorem key_lt {x y : Cell r} (h : col x < col y) : key x < key y := by
  have hh := Nat.mul_le_mul_right k (show (col x).val+1 ≤ (col y).val from h)
  rw [Nat.add_mul,one_mul] at hh
  have := (row x).isLt
  unfold key
  omega

theorem key_inj (r : Shape k) : Function.Injective (key (r:=r)) := by
  intro x y h
  rcases lt_trichotomy (col x) (col y) with he|he|he
  · exact ((key_lt he).ne h).elim
  · apply Subtype.ext
    refine Prod.ext (Fin.ext ?_) he
    rw [key,key,he] at h
    exact Nat.add_left_cancel h
  · exact ((key_lt he).ne h.symm).elim

theorem key_strict (r : Shape k) : StrictMono (key (r:=r)) := by
  intro x y h
  have he : col x ≤ col y := h.le.2
  rcases he.eq_or_lt with e|e
  · have hr : row x < row y := lt_of_le_not_ge h.le.1 (fun hl => h.not_ge ⟨hl,e.ge⟩)
    rw [key,key,e]
    exact Nat.add_lt_add_left hr _
  · exact key_lt e

theorem column_tableau (r : Shape k) :
    ∃ C : SYT r, Monotone (fun i => col (C.val.symm i)) := by
  let e := number (key_inj r) (card_cells r)
  have h (x y : Cell r) (he : key x < key y) : e x < e y := rank_lt he
  refine ⟨⟨e,fun x y hxy => h x y (key_strict r hxy)⟩,?_⟩
  intro i j hij
  change col (e.symm i) ≤ col (e.symm j)
  by_contra! hn
  have ht := h _ _ (key_lt hn)
  rw [e.apply_symm_apply,e.apply_symm_apply] at ht
  exact (not_lt.mpr hij) ht

def assigned (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) (x : Fin d × Fin v) : ℕ :=
  if h : x ∈ included hd hv then (P.val (((included_mem hd hv x).mp h).choose)).val else 0

theorem assigned_loc (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) (x : Cell r) :
    assigned P hd hv (loc hd hv x) = (P.val x).val := by
  have h : loc hd hv x ∈ included hd hv := (included_mem _ _ _).mpr ⟨x,rfl⟩
  rw [assigned,dif_pos h,loc_inj hd hv ((included_mem hd hv _).mp h).choose_spec]

def priority (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) :=
  completionKey (included hd hv) (assigned P hd hv)

theorem priority_spec (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) :
    Function.Injective (priority P hd hv) ∧ StrictMono (rank (priority P hd hv)) ∧
    (∀ x : Cell r, rank (priority P hd hv) (loc hd hv x) = (P.val x).val) ∧
    (∀ x ∉ included hd hv, ∀ y ∉ included hd hv, x.2 < y.2 →
      rank (priority P hd hv) x < rank (priority P hd hv) y) := by
  have hb : ∀ x ∈ included hd hv, assigned P hd hv x < (included hd hv).card := by
    intro x hx
    obtain ⟨c,rfl⟩ := (included_mem hd hv _).mp hx
    rw [assigned_loc,included_card]
    exact (P.val c).isLt
  have hi : Set.InjOn (assigned P hd hv) (↑(included hd hv)) := by
    intro x hx y hy h
    obtain ⟨a,rfl⟩ := (included_mem hd hv _).mp hx
    obtain ⟨b,rfl⟩ := (included_mem hd hv _).mp hy
    rw [assigned_loc,assigned_loc] at h
    rw [P.val.injective (Fin.ext h)]
  have hm : ∀ x y, x < y → y ∈ included hd hv → assigned P hd hv x < assigned P hd hv y := by
    intro x y h hy
    obtain ⟨a,rfl⟩ := (included_mem hd hv _).mp (included_lower hd hv _ _ h.le hy)
    obtain ⟨b,rfl⟩ := (included_mem hd hv _).mp hy
    rw [assigned_loc,assigned_loc]
    exact P.property (loc_strict hd hv h)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := complete_rectangle _ _ (included_lower hd hv) hb hi hm
  exact ⟨h₁,h₂,fun x => (h₃ _ ((included_mem _ _ _).mpr ⟨x,rfl⟩)).trans
    (assigned_loc P hd hv x),h₄⟩

theorem completion {R : Shape (k+n)} (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (he : k+n = d*v) (hr : height R ≤ d) (wr : width R ≤ v) :
    ∃ S : SYT R, (∀ i : Fin k,
      loc hr wr (S.val.symm (Fin.castAdd n i)) = loc hd hv (P.val.symm i)) ∧
      Monotone (suffix (k:=k) (n:=n) (cols S wr)) := by
  obtain ⟨hi,hm,hp,hc⟩ := priority_spec P hd hv
  have hcard : Fintype.card (Fin d × Fin v) = k+n := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,he]
  let t := number hi hcard
  let e := (Equiv.ofBijective _ (loc_bijective he hr wr)).trans t
  have ht (x : Cell R) : t (loc hr wr x) = e x := rfl
  have hmono : StrictMono e := by
    intro x y h
    exact hm (loc_mono hr wr h)
  have hfix (i : Fin k) :
      t (loc hd hv (P.val.symm i)) = Fin.castAdd n i := by
    apply Fin.ext
    rw [show (t (loc hd hv (P.val.symm i))).val = _ from number_val hi hcard _,
      hp,P.val.apply_symm_apply]
    rfl
  have hout (j : Fin n) :
      loc hr wr (e.symm (Fin.natAdd k j)) ∉ included hd hv := by
    intro h
    obtain ⟨c,hc⟩ := (included_mem hd hv _).mp h
    have hh := hfix (P.val c)
    rw [P.val.symm_apply_apply,hc,ht,e.apply_symm_apply] at hh
    have hv' := congrArg Fin.val hh
    simp only [Fin.val_castAdd,Fin.val_natAdd] at hv'
    omega
  refine ⟨⟨e,hmono⟩,?_,?_⟩
  · intro i
    apply t.injective
    change t (loc hr wr (e.symm (Fin.castAdd n i))) = _
    rw [ht,e.apply_symm_apply,hfix]
  · intro i j hij
    by_contra! hn
    have hh := hc _ (hout j) _ (hout i) hn
    have hlt : e (e.symm (Fin.natAdd k j)) < e (e.symm (Fin.natAdd k i)) := hh
    rw [e.apply_symm_apply,e.apply_symm_apply] at hlt
    have hl : k+j.val < k+i.val := hlt
    omega

end FourierSchur.RectLayout

end
end

-- Threshold Basis
section

/-! # The residual shape projector in the two encodings -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ThresholdBasis
open HeckeTensor HeckeCharacter HeckeEncoding HeckeFactor PathMarginals Matrix
open HighestWeight (shapeWeight)
open ResidualTrace (select)
open AlphabetMask (Pair Paired Tag Mask)
open Tableaux (Word)
open MaskPrefix (front take size size_le size_bound project)

variable {k n r d c m : ℕ} {t : ℝ}

def orient (b : Bool) (x y : Word k d) : Pair k d :=
  if b then (y,x) else (x,y)

theorem encode_orient (ht : 0 < t) (b : Bool) (x y : Word k d) (p : Labels k d) :
    encode k d t (orient b x y) p = amplitude t (turn b p) x y := by
  rw [← side_amplitude ht]
  cases b <;> rfl

def shape (h : m ≤ k) (b : Bool) (p : Labels k d) : Fin d → ℕ :=
  shapeWeight (YoungPrefix.shape h (turn b p).2.1) d

theorem select_column (ht : 0 < t) (h : m ≤ k) (p : Labels k d) (a : Fin d → ℕ)
    (x y : Word k d) :
    ∑ u : Word m d, lift m d t (select m a) (x ∘ Fin.castLE h) u *
      amplitude t p (BottomPrefix.insert x u) y =
    if shapeWeight (YoungPrefix.shape h p.2.1) d = a then amplitude t p x y else 0 := by
  let q : HeckeUnits.Path m := ⟨_,YoungPrefix.path h p.2.1⟩
  let L := lift k d t (unit p.2.1 p.2.2)
  let A : Mat m d := Matrix.of fun u _ => L (BottomPrefix.insert x u) y
  let z := x ∘ Fin.castLE h
  have hf : PrefixContents.projector d t q * A = A :=
    (BottomPrefix.owns_column h x ht p.2.1 p.2.2 y).self ht
  have he (u : Word k d) : amplitude t p u y =
      scale t p * (L u y * Hecke.weight (fun i => (principal t d i : ℂ)) y) := by
    rw [amplitude_eq,Matrix.smul_apply,smul_eq_mul,half,D,Matrix.mul_diagonal]
  have hsum : (∑ u, lift m d t (select m a) z u * L (BottomPrefix.insert x u) y) =
      if shapeWeight (YoungPrefix.shape h p.2.1) d = a then L x y else 0 := by
    change (lift m d t (select m a) * A) z z = _
    conv_lhs => rw [← hf, ← Matrix.mul_assoc,PrefixContents.projector,← map_mul]
    by_cases hshape : shapeWeight q.1 d = a
    · have hs : select m a * unit q.2 q.2 = unit q.2 q.2 := by
        funext s
        rw [ResidualTrace.select_mul]
        by_cases hq : s = q.1
        · subst s
          rw [if_pos hshape]
        · simp [unit_other _ _ hq]
      rw [hs,show lift m d t (unit q.2 q.2) * A = A from hf,if_pos hshape]
      simp only [A,z,Matrix.of_apply,BottomPrefix.insert_self]
    · have hs : select m a * unit q.2 q.2 = 0 := by
        funext s
        rw [ResidualTrace.select_mul]
        by_cases hq : s = q.1
        · subst s
          rw [if_neg hshape]
          rfl
        · simp [unit_other _ _ hq]
      rw [hs,map_zero,Matrix.zero_mul,if_neg hshape,Matrix.zero_apply]
  simp_rw [he]
  have hs := congrArg (fun v => scale t p *
      (v * Hecke.weight (fun i => (principal t d i : ℂ)) y)) hsum
  simp only [Finset.sum_mul,Finset.mul_sum,ite_mul,mul_ite,zero_mul,mul_zero] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro u _
  unfold z
  ring

theorem select_orient (ht : 0 < t) (h : m ≤ k) (b : Bool) (p : Labels k d)
    (a : Fin d → ℕ) (x y : Word k d) :
    (∑ u : Word m d, lift m d t (select m a) (x ∘ Fin.castLE h) u *
      encode k d t (orient b (BottomPrefix.insert x u) y) p) =
      if shape h b p = a then encode k d t (orient b x y) p else 0 := by
  simp_rw [encode_orient ht]
  exact select_column ht h (turn b p) a x y

end FourierSchur.ThresholdBasis

end
end
