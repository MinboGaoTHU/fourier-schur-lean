import FourierSchur.Synthesis.EffectiveLibrary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.BitVec
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import FourierSchur.Foundations.GateBounds
import FourierSchur.RepresentationTheory.SchurEncoding
import FourierSchur.Foundations.Interpolation
import FourierSchur.Synthesis.DenseLibrary
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.Fourier.BinaryTransform
import FourierSchur.MainResults.TransformDefinitions
import FourierSchur.HarmonicAnalysis.PulseGridBoxes
import FourierSchur.HarmonicAnalysis.FockExpansion
import FourierSchur.Foundations.RegisterBlocks
import FourierSchur.Fourier.CosetCircuits
import FourierSchur.Foundations.FreeWords
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import FourierSchur.RepresentationTheory.YoungClassification
import FourierSchur.Interactions.PhaseLogBounds

-- Twist Flat Chart
section

/-! # F.2. A common frame for all four sides of the truncated wedge -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFlatChart
open Set Filter
open scoped Topology

variable {A : Type*} [CStarAlgebra A] {X Y Z : ℝ → A} {a b R x t y : ℝ}

def pos (b x t : ℝ) := b+t*(x-2*b)

def F (X Y : ℝ → A) (b x t : ℝ) := (x-2*b) • (X (pos b x t)-Y (x-pos b x t))

def G (X Y Z : ℝ → A) (b x t : ℝ) :=
  Z x + Y (x-pos b x t) + t • (X (pos b x t)-Y (x-pos b x t))

def H (X Y : ℝ → A) (b x t : ℝ) :=
  (x-2*b) • (t • deriv X (pos b x t) - (1-t) • deriv Y (x-pos b x t)) +
    (X (pos b x t)-Y (x-pos b x t))

theorem cross
    (hx : HasDerivAt X (deriv X (pos b x t)) (pos b x t))
    (hy : HasDerivAt Y (deriv Y (x-pos b x t)) (x-pos b x t)) :
    HasDerivAt (fun r => F X Y b r t) (H X Y b x t) x ∧
    HasDerivAt (G X Y Z b x) (H X Y b x t) t := by
  have hpx : HasDerivAt (fun r => pos b r t) t x := by
    have d := (((hasDerivAt_id' x).sub_const (2*b)).const_mul t).const_add b
    rw [mul_one] at d
    exact d
  have hpt : HasDerivAt (pos b x) (x-2*b) t := by
    have d := ((hasDerivAt_id' t).mul_const (x-2*b)).const_add b
    rw [one_mul] at d
    exact d
  constructor
  · have d := ((hasDerivAt_id' x).sub_const (2*b)).smul
      ((hx.scomp x hpx).sub (hy.scomp x ((hasDerivAt_id' x).sub hpx)))
    rw [one_smul] at d
    exact d
  · have dy := hy.scomp t (hpt.const_sub x)
    have d := (dy.const_add (Z x)).add ((hasDerivAt_id' t).smul ((hx.scomp t hpt).sub dy))
    have he : H X Y b x t = -(x-2*b) • deriv Y (x-pos b x t) +
        (t • ((x-2*b) • deriv X (pos b x t) - -(x-2*b) • deriv Y (x-pos b x t)) +
           (1:ℝ) • (X (pos b x t) - Y (x-pos b x t))) := by unfold H; module
    rw [he]
    exact d

theorem compatibility
    (hX : star (X (pos b x t)) = -X (pos b x t))
    (hY : star (Y (x-pos b x t)) = -Y (x-pos b x t))
    (hZ : star (Z x) = -Z x)
    (hc : Commute (X (pos b x t)-Y (x-pos b x t)) (Z x + Y (x-pos b x t))) :
    star (F X Y b x t) = -F X Y b x t ∧ star (G X Y Z b x t) = -G X Y Z b x t ∧
    Commute (F X Y b x t) (G X Y Z b x t) := by
  have hD : star (X (pos b x t) - Y (x-pos b x t)) =
      -(X (pos b x t) - Y (x-pos b x t)) := by rw [star_sub,hX,hY]; abel
  constructor
  · rw [F,star_smul,star_trivial,hD,smul_neg]
  constructor
  · rw [G,star_add,star_add,hZ,hY,star_smul,star_trivial,hD,smul_neg]
    abel
  · exact (hc.add_right ((Commute.refl _).smul_right t)).smul_left (x-2*b)

def horiz (b R : ℝ) := Ioo (2*b) (R+1)
def vert (b R : ℝ) := Ioo (-(b/(R+1))) (1+b/(R+1))

theorem bounds (hb : 0 < b) (hx : x ∈ horiz b R) (ht : t ∈ vert b R) :
    0 < pos b x t ∧ pos b x t < x := by
  have hw : 0 < x-2*b := sub_pos.mpr hx.1
  have hb' : 0 < R+1 := by linarith [hx.1,hx.2]
  have h : b/(R+1)*(x-2*b) < b := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hb']
    exact mul_lt_mul_of_pos_left (by linarith [hx.2]) hb
  unfold pos
  constructor
  · linarith [mul_lt_mul_of_pos_right ht.1 hw]
  · linarith [mul_lt_mul_of_pos_right ht.2 hw]

theorem continuity (hx : ContDiffOn ℝ 1 X (Ioi 0)) (hy : ContDiffOn ℝ 1 Y (Ioi 0))
    (hz : ContDiffOn ℝ 1 Z (Ioi 0)) (hb : 0 < b) (R : ℝ) :
    ContinuousOn (Function.uncurry (F X Y b)) (horiz b R ×ˢ vert b R) ∧
    ContinuousOn (Function.uncurry (G X Y Z b)) (horiz b R ×ˢ vert b R) ∧
    ContinuousOn (Function.uncurry (H X Y b)) (horiz b R ×ˢ vert b R) := by
  let S := horiz b R ×ˢ vert b R
  let p := Function.uncurry (pos b)
  let q := fun z : ℝ × ℝ => z.1 - p z
  have hp : ContinuousOn p S := by unfold p Function.uncurry pos; fun_prop
  have hq : ContinuousOn q S := continuous_fst.continuousOn.sub hp
  have h1 : MapsTo p S (Ioi 0) := fun _ h => (bounds hb h.1 h.2).1
  have h2 : MapsTo q S (Ioi 0) := fun _ h => sub_pos.mpr (bounds hb h.1 h.2).2
  have h3 : MapsTo Prod.fst S (Ioi 0) := fun z h => by
    change 0 < z.1
    linarith [h.1.1]
  have hD := (hx.continuousOn.comp hp h1).sub (hy.continuousOn.comp hq h2)
  have hw : ContinuousOn (fun z : ℝ × ℝ => z.1-2*b) S :=
    continuous_fst.continuousOn.sub continuousOn_const
  have ht : ContinuousOn (fun z : ℝ × ℝ => 1-z.2) S :=
    continuousOn_const.sub continuous_snd.continuousOn
  have hX := (hx.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp hp h1
  have hY := (hy.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp hq h2
  exact ⟨hw.smul hD,((hz.continuousOn.comp continuous_fst.continuousOn h3).add
    (hy.continuousOn.comp hq h2)).add (continuous_snd.continuousOn.smul hD),
    (hw.smul ((continuous_snd.continuousOn.smul hX).sub (ht.smul hY))).add hD⟩

theorem chart [Nontrivial A] (X Y Z : ℝ → A)
    (hx : ContDiffOn ℝ 1 X (Ioi 0)) (hy : ContDiffOn ℝ 1 Y (Ioi 0))
    (hz : ContDiffOn ℝ 1 Z (Ioi 0))
    (hsk : ∀ t > 0, star (X t) = -X t ∧ star (Y t) = -Y t ∧ star (Z t) = -Z t)
    (hcom : ∀ x y : ℝ, 0 < y → y < x → Commute (X y - Y (x-y)) (Z x + Y (x-y)))
    {a R b : ℝ} (hb : 0 < b) (ha : 2*b < a) (hR : a ≤ R) :
    ∃ U : ℝ → ℝ → A, ∀ x ∈ Icc a R,
      (∀ y ∈ Icc b (x-b), U x y ∈ unitary A ∧
        HasDerivAt (U x) ((X y - Y (x-y)) * U x y) y) ∧
      HasDerivAt (fun t => U t b) ((Z x + Y (x-b)) * U x b) x ∧
      HasDerivAt (fun t => U t (t-b)) ((X (x-b) + Z x) * U x (x-b)) x := by
  have hb' : 0 < b/(R+1) := div_pos hb (by linarith)
  have h1 : Icc a R ⊆ horiz b R := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt (by linarith)⟩
  have h2 : Icc (0:ℝ) 1 ⊆ vert b R := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have h0 := h2 (left_mem_Icc.mpr zero_le_one)
  have hu := h2 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨hf,hg,hh⟩ := continuity hx hy hz hb R
  have hX (r : ℝ) (hr : 0 < r) : HasDerivAt X (deriv X r) r :=
    ((hx.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have hY (r : ℝ) (hr : 0 < r) : HasDerivAt Y (deriv Y r) r :=
    ((hy.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
  have hd (x : ℝ) (hxi : x ∈ horiz b R) (t : ℝ) (ht : t ∈ vert b R) :
      star (F X Y b x t) = -F X Y b x t ∧ star (G X Y Z b x t) = -G X Y Z b x t ∧
      Commute (F X Y b x t) (G X Y Z b x t) ∧
      HasDerivAt (fun r => F X Y b r t) (H X Y b x t) x ∧
      HasDerivAt (G X Y Z b x) (H X Y b x t) t := by
    obtain ⟨hl,hr⟩ := bounds hb hxi ht
    obtain ⟨hs,hs',hc⟩ := compatibility (hsk _ hl).1 (hsk _ (sub_pos.mpr hr)).2.1
      (hsk _ (hl.trans hr)).2.2 (hcom _ _ hl hr)
    exact ⟨hs,hs',hc,cross (hX _ hl) (hY _ (sub_pos.mpr hr))⟩
  obtain ⟨V,hV⟩ := TwistFlat.flat (I := horiz b R) (J := vert b R)
    isOpen_Ioo isOpen_Ioo isPreconnected_Ioo isPreconnected_Ioo (h1 (left_mem_Icc.mpr hR)) h0
    _ _ _ hf hg hh hd
  let U := fun x y => V x ((y-b)/(x-2*b))
  have bottom (x : ℝ) : U x b = V x 0 := by simp [U]
  have top (x : ℝ) (h : 2*b < x) : U x (x-b) = V x 1 := by
    unfold U
    rw [show x-b-b = x-2*b by ring,div_self (sub_pos.mpr h).ne']
  refine ⟨U,fun x hxi => ?_⟩
  have hxi' := h1 hxi
  have hw : 0 < x-2*b := sub_pos.mpr hxi'.1
  refine ⟨?_,?_,?_⟩
  · intro y hy'
    have ht : (y-b)/(x-2*b) ∈ vert b R := h2
      ⟨div_nonneg (sub_nonneg.mpr hy'.1) hw.le,(div_le_one hw).mpr (by linarith [hy'.2])⟩
    have he : pos b x ((y-b)/(x-2*b)) = y := by
      rw [pos,div_mul_cancel₀ _ hw.ne']
      ring
    obtain ⟨hv,dv,_⟩ := hV x hxi' _ ht
    have d := dv.scomp (h := fun r => (r-b)/(x-2*b)) y
      (((hasDerivAt_id' y).sub_const b).div_const (x-2*b))
    rw [F,he,smul_mul_assoc,smul_smul,div_mul_cancel₀ _ hw.ne',one_smul] at d
    exact ⟨hv,d⟩
  · have d := (hV x hxi' 0 h0).2.2
    have he : G X Y Z b x 0 = Z x + Y (x-b) := by simp [G,pos]
    rw [he] at d
    rw [bottom x]
    exact d.congr_of_eventuallyEq (Eventually.of_forall bottom)
  · have d := (hV x hxi' 1 hu).2.2
    have he : G X Y Z b x 1 = X (x-b) + Z x := by
      rw [G,one_smul,show pos b x 1 = x-b by unfold pos; ring]
      abel
    rw [he] at d
    rw [top x hxi'.1]
    exact d.congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioi.mem_nhds (show x ∈ Ioi (2*b) from hxi'.1)) top)

end FourierSchur.TwistFlatChart

end
end

-- Twist Frame
section

/-! # Algebra of the endpoint frames in Lemma F.2 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFrame

open Filter Topology Set NormedSpace
open FourierSchur.Infinity FourierSchur.Connection FourierSchur.TwistNear

variable {A : Type*} [CStarAlgebra A] {X Y U V W : A}

theorem frame_add (h : Commute X Y) (t : ℝ) : frame (X+Y) t = frame X t * frame Y t := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [frame,frame,frame,smul_add,exp_add_of_commute ((h.smul_left _).smul_right _)]

theorem frame_mul (X : A) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    frame X (r*s) = frame X r * frame X s := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [frame,frame,frame,Real.log_mul hr.ne' hs.ne',add_smul,
    exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]

theorem frame_star (h : star X = -X) (s : ℝ) :
    star (frame X s) = exp ((-Real.log s) • X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [frame,star_exp,star_smul,h,star_trivial,smul_neg,neg_smul]

theorem frame_inv (h : star X = -X) (s : ℝ) :
    frame X s⁻¹ = star (frame X s) := by rw [frame_star h,frame,Real.log_inv]

theorem frame_div (h : star X = -X) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    frame X (s/r) = frame X s * star (frame X r) := by
  rw [div_eq_mul_inv,frame_mul _ hs (inv_pos.mpr hr),frame_inv h]

def trim (X Y M : A) (t : ℝ) : A := star (frame Y t) * M * frame X t

theorem trim_unit (hx : star X = -X) (hy : star Y = -Y) (hu : U ∈ unitary A) (t : ℝ) :
    trim X Y U t ∈ unitary A := (unitary A).mul_mem
  ((unitary A).mul_mem (Unitary.star_mem (frame_unitary _ hy t)) hu) (frame_unitary _ hx t)

theorem trim_dist (hx : star X = -X) (hy : star Y = -Y) (U V : A) (t : ℝ) :
    ‖trim X Y U t - trim X Y V t‖ = ‖U-V‖ := by
  rw [trim,trim,← sub_mul,← mul_sub,CStarRing.norm_mul_mem_unitary _ (frame_unitary _ hx t),
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (frame_unitary _ hy t))]

theorem trim_coord (hx : star X = -X) (hy : star Y = -Y) (U : A)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    trim X Y U s = trim X Y (trim X Y U (s/r)) r := by
  rw [trim,trim,trim,frame_div hx hs hr,frame_div hy hs hr,star_mul,star_star]
  simp only [mul_assoc,← mul_assoc (star (frame Y r)) (frame Y r),
    (Unitary.mem_iff.mp (frame_unitary _ hy r)).1,
    (Unitary.mem_iff.mp (frame_unitary _ hx r)).1,one_mul,mul_one]

end FourierSchur.TwistFrame

end
end

-- C One Flow
section

/-! C.1–C.2. The shared offline/online interface for sequential preparation. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneFlow
open Model BitCircuit RoutingCircuit

abbrev Prob (L : ℕ) := BitVec (12*L+2)

def val {L : ℕ} (p : Prob L) : ℝ := (p.toNat:ℝ) / 2^(12*L+1)

structure Plan {X I : Type} [Encoding I] {m L : ℕ}
    (input : X → I) (out : X → Bits m → Fin m → Prob L) (s t : ℕ)
    (B S : Type) [Encoding B] [Encoding S] where
  base : X → B
  state : X → Bits m → ℕ → S
  init : From (fun z : X × Bits m => input z.1)
    (fun z => (base z.1,state z.1 z.2 0)) s
  current : ∀ i : Fin m, From (fun z : X × Bits m => (base z.1,state z.1 z.2 i.val))
    (fun z => out z.1 z.2 i) t
  next : ∀ i : Fin m, From (fun z : X × Bits m => (base z.1,state z.1 z.2 i.val,z.2 i))
    (fun z => state z.1 z.2 (i.val+1)) t

end FourierSchur.COneFlow

end
end

-- Elementary Bits
section

/-! # Lemma A.2. Boolean circuits for signed words and extraction of integer quotients -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.ElementaryBits
open FourierSchur.BitCircuit

theorem abs_word {w : ℕ} (x : BitVec w) : |x.toInt| ≤ (2:ℤ)^w := by
  refine (abs_le.mpr ⟨BitVec.le_toInt x, BitVec.toInt_lt.le⟩).trans ?_
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)

theorem abs_word_real {w : ℕ} (x : BitVec w) : |(x.toInt:ℝ)| ≤ (2:ℝ)^w := by
  exact_mod_cast abs_word x

theorem exact_cast {w : ℕ} (hw : 0 < w) {x : ℤ} (hx : |x| < (2:ℤ)^(w-1)) :
    (BitVec.ofInt w x).toInt = x :=
  BitVec.toInt_ofInt_eq_self hw (abs_lt.mp hx).1.le (abs_lt.mp hx).2

theorem exact_real {w : ℕ} (hw : 0 < w) {x : ℤ} (hx : |(x:ℝ)| < (2:ℝ)^(w-1)) :
    (BitVec.ofInt w x).toInt = x :=
  exact_cast hw (by exact_mod_cast hx)

theorem compare (w : ℕ) (hw : 1 ≤ w) :
    HasCost (fun z : BitVec w × BitVec w => decide (z.1.toInt < z.2.toInt)) (4*w+7) := by
  have hl := HasCost.fst (BitVec w) (BitVec w)
  have hr := HasCost.snd (BitVec w) (BitVec w)
  have hu := (RoutingCircuit.unsigned w).comp (hr.pair hl)
  have hm := BitArithmetic.gate (· != ·) (hl.bit ⟨w-1,by omega⟩) (hr.bit ⟨w-1,by omega⟩)
  have he := BitArithmetic.gate (· ^^ ·) hm hu
  simp only [← BitVec.slt_eq_decide, BitVec.slt_eq_ult, BitVec.msb_eq_getLsbD_last]
  exact he.mono (by omega)

theorem subtract (w : ℕ) :
    HasCost (fun z : BitVec w × BitVec w => z.1 - z.2)
      (2 + 16*(w+1)^3 + 8*(w+1)^2) := by
  have h₁ := HasCost.fst (BitVec w) (BitVec w)
  have h₂ := HasCost.snd (BitVec w) (BitVec w)
  have hn := (BitArithmetic.mul w).comp ((HasCost.const _ (-1:BitVec w)).pair h₂)
  have hs := (BitArithmetic.add w).comp (h₁.pair hn)
  simpa [BitVec.sub_eq_add_neg] using hs

theorem zero_extend (w n : ℕ) :
    HasCost (fun x : BitVec w => x.setWidth n) (n*2) := by
  apply HasCost.ofBits
  intro i
  by_cases h : i.val < w
  · simpa only [BitVec.getLsbD_setWidth, decide_eq_true (show i.val < n from i.isLt),
      Bool.true_and] using ((HasCost.id (BitVec w)).bit ⟨i.val,h⟩).mono (by decide : 0 ≤ 2)
  · simpa [BitVec.getLsbD_setWidth, i.isLt, BitVec.getLsbD_of_ge _ _ (le_of_not_gt h)] using
      HasCost.const (BitVec w) false

theorem shift_cost (w s : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => x.sshiftRight s) 0 := by
  apply HasCost.rewire (fun i : Fin w => (⟨min (s+i.val) (w-1),by omega⟩ : Fin w))
  intro x
  funext i
  change x.getLsbD (min (s+i.val) (w-1)) = (x.sshiftRight s).getLsbD i.val
  rw [BitVec.getLsbD_sshiftRight, decide_eq_false (show ¬w ≤ i.val from Nat.not_le.mpr i.isLt)]
  simp only [Bool.not_false, Bool.true_and, BitVec.msb_eq_getLsbD_last]
  split
  · rw [min_eq_left (by omega)]
  · rw [min_eq_right (by omega)]

theorem floor_shift (n : ℕ) (x : ℤ) : ⌊(x:ℝ)/2^n⌋ = x >>> n := by
  rw [Int.shiftRight_eq_div_pow]
  simpa only [Int.floor_intCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
    Int.floor_div_cast_of_nonneg (by positivity : 0 ≤ (2:ℤ)^n) (x:ℝ)

theorem shave_cost (w s v : ℕ) (hw : 1 ≤ w) :
    HasCost (fun x : BitVec w => BitVec.ofInt v ⌊(x.toInt:ℝ)/2^s⌋) 0 := by
  simp only [floor_shift, ← BitVec.toInt_sshiftRight]
  exact (shift_cost w s hw).signExtend hw

theorem signed_mul {w : ℕ} (x y : BitVec w) :
    ((x.signExtend (2*w+2)) * (y.signExtend (2*w+2))).toInt = x.toInt * y.toInt := by
  rw [BitVec.signExtend, BitVec.signExtend, ← BitVec.ofInt_mul]
  apply exact_cast (by omega)
  rw [abs_mul]
  refine (mul_le_mul (abs_word x) (abs_word y) (abs_nonneg _) (by positivity)).trans_lt ?_
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

end FourierSchur.ElementaryBits

end
end

-- Refine Code
section

/-! # Algorithm 4.2. Retained labels, physical code and sorting keys -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefineCode
open Tableaux hiding width
open Model BitCircuit NandCompiler Finset

abbrev Label (n d : ℕ) := Σ s : Shape n, SSYT s d
abbrev Data (n d : ℕ) := Fin n → (Fin n × Fin n) × Fin d
abbrev Tab (n : ℕ) := Fin n → Fin n × Fin n
abbrev Keys (n h : ℕ) := Fin n → Fin (2^h)

structure Sites (n d : ℕ) where
  letter : Fin n → Fin d
  col : Fin n → Fin n
  pos : Fin n → ℤ
  unique : ∀ i j, letter i = letter j → col i = col j → i = j
  strict : ∀ i j, letter i = letter j → col i < col j → pos i < pos j
  bound : ∀ i, -(n:ℤ) ≤ pos i ∧ pos i ≤ n

variable {n d h : ℕ}

def data (l : Label n d) : Data n d := fun i =>
  let c := SchurCode.rowMajor l.1 i
  (c.val,l.2.val c)

def tab {s : Shape n} (T : SYT s) : Tab n := fun i => (T.val.symm i).val

def sites (l : Label n d) : Sites n d where
  letter i := (data l i).2
  col i := (data l i).1.2
  pos i := content (SchurCode.rowMajor l.1 i)
  unique i j he hc := (SchurCode.rowMajor _).injective (equal_letter_strip l.2 _ _ he hc)
  strict i j he hc := by
    change col (SchurCode.rowMajor l.1 i) < col (SchurCode.rowMajor l.1 j) at hc
    have hr := Strip.same_strip_rows l.2 _ _ he hc
    unfold content
    omega
  bound i := by
    unfold content
    omega

def consecutive (l : Label n d) : Sites n d where
  letter := letters l.2
  col := id
  pos i := i.val
  unique _ _ _ h := h
  strict i j _ h := by exact_mod_cast h
  bound i := by omega

def priority (A : Sites n d) (K : Keys n h) (i : Fin n) :=
  toLex (A.letter i, toLex (K i,A.col i))

def order (A : Sites n d) (K : Keys n h) : Equiv.Perm (Fin n) :=
  Tuple.sort (priority A K)

theorem priority_injective (A : Sites n d) (K : Keys n h) :
    Function.Injective (priority A K) := by
  intro i j e
  obtain ⟨he,hc⟩ := Prod.mk.inj (toLex.injective e)
  exact A.unique i j he (Prod.mk.inj (toLex.injective hc)).2

theorem priority_mono (A : Sites n d) (K : Keys n h) :
    StrictMono (priority A K ∘ order A K) :=
  (Tuple.monotone_sort (priority A K)).strictMono_of_injective
    ((priority_injective A K).comp (order A K).injective)

def factor (A : Sites n d) (K : Keys n h) (z : Bits n) (i j : Fin n) : ℝ :=
  if A.letter i = A.letter j ∧ K i = K j then
    ((A.pos j + (if z j then 1 else 0) : ℝ) - (A.pos i + (if z i then 1 else 0) : ℝ)) /
      ((A.pos j:ℝ) - A.pos i)
  else 1

def layer (A : Sites n d) (K : Keys n h) (z : Bits n) : ℝ :=
  ((2:ℝ)^n)⁻¹ * ∏ i, ∏ j ∈ Ioi i, factor A K z i j

def source (l : Label n d) :=
  ket (join (code (data l)) (zeros (width (Tab n))))

def target (l : Label n d) :=
  ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T : ℂ) •
    ket (join (code (data l)) (code (tab T)))

def Prepared (n d budget : ℕ) (δ : ℝ) : Prop :=
  ∃ a, a ≤ budget ∧ ∃ c : Circuit (width (Data n d)+width (Tab n)+a),
    c.length ≤ budget ∧ ∀ ψ : Label n d → ℂ,
      ‖run c (clean _ a (∑ l, ψ l • source l)) - clean _ a (∑ l, ψ l • target l)‖ ≤
        δ * ‖WithLp.toLp 2 ψ‖

end FourierSchur.RefineCode

end
end

-- Routing Network
section

/-! A.5. Compile the full network, including ordinary and odd-even
parallelism. The forward path emits the actual comparison bits. The
backward path does not use the order and works on arbitrary payloads. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Primitives FourierSchur.RoutingCircuit
open FourierSchur.BitCircuit (Encoding)
namespace FourierSchur.RoutingNetwork

variable {A B C X : Type} [Encoding A] [Encoding B] [Encoding C]
  {n m k s t : ℕ} {a : X → A}

def take (n : ℕ) (x : ℕ → B) : Fin n → B := fun i => x i.val

theorem combine {u : X → LogBits n} {v : X → LogBits m}
    (hu : From a u 0) (hv : From a v 0) :
    From a (fun x => joinBits (u x) (v x)) 0 := by
  apply From.wires
  intro i
  unfold joinBits
  by_cases hi : i.val < n
  · simp only [dif_pos hi]
    exact hu.get _
  · simp only [dif_neg hi]
    exact hv.get _

/-- One implementation of a fixed parallel layer, including any two
unpaired endpoints. -/
theorem last_bound (n r : ℕ) :
    2*n*(if n ≤ 1 then 0 else r) ≤ 4*(n-1)*r := by
  split
  · simp
  · exact Nat.mul_le_mul_right _ (by omega)

theorem forward [LinearOrder B] (net : Net n) (h : Compare B k)
    (x : X → ℕ → B) (hx : ∀ i, i < n → From a (fun z => x z i) 0) :
    From a (fun z => (take n (net.run (x z)),net.trace (x z)))
      (net.cost * (5*(k+BitCircuit.width B*3))) := by
  induction net generalizing A a x with
  | one =>
    have h₁ : From a (fun z => take 1 (x z)) 0 :=
      From.wires (fun i => hx i.val i.isLt)
    have h₂ : From a (fun z => Net.one.trace (x z)) 0 := by
      apply From.wires
      exact fun i => Fin.elim0 i
    exact (h₁.pair h₂).weaken (Nat.zero_le _)
  | cmp =>
    have h₁ : From a (fun z => take 2 (Net.cmp.run (x z))) (2*(k+BitCircuit.width B*3)) := by
      apply From.tab
      intro i
      simp only [take,Net.run]
      by_cases hi : i.val = 0
      · simp only [if_pos hi]
        exact (hx 0 (by decide)).min (hx 1 (by decide)) h
      · simp only [if_neg hi]
        exact (hx 0 (by decide)).max (hx 1 (by decide)) h
    have h₂ : From a (fun z => Net.cmp.trace (x z)) (1*k) :=
      From.tab (fun _ => (hx 0 (by decide)).compare (hx 1 (by decide)) h)
    exact (h₁.pair h₂).weaken (by rw [Net.cost]; omega)
  | @halves n u v iu iv =>
    have hu := iu x (fun i hi => hx i (by omega))
    have hv := iv (fun z j => x z (n+j)) (fun i hi => hx (n+i) (by omega))
    simp only [Net.cost, add_mul]
    refine (hu.pair hv).trans (t := 0) ?_
    apply From.pair (s := 0) (t := 0)
    · apply From.wires
      intro i
      simp only [take,Net.run]
      by_cases hi : i.val < n
      · simp only [if_pos hi]
        exact (From.self _).fst.fst.get (⟨i.val,hi⟩ : Fin n)
      · simp only [if_neg hi]
        exact (From.self _).snd.fst.get (⟨i.val-n,by omega⟩ : Fin n)
    · exact combine (From.self _).fst.snd (From.self _).snd.snd
  | @lanes n u v iu iv =>
    have hu := iu (fun z j => x z (2*j)) (fun i hi => hx (2*i) (by omega))
    have hv := iv (fun z j => x z (2*j+1)) (fun i hi => hx (2*i+1) (by omega))
    simp only [Net.cost, add_mul]
    refine (hu.pair hv).trans (t := 0) ?_
    apply From.pair (s := 0) (t := 0)
    · apply From.wires
      intro i
      simp only [take,Net.run]
      by_cases hi : i.val % 2 = 0
      · simp only [if_pos hi]
        exact (From.self _).fst.fst.get (⟨i.val/2,by omega⟩ : Fin n)
      · simp only [if_neg hi]
        exact (From.self _).snd.fst.get (⟨i.val/2,by omega⟩ : Fin n)
    · exact combine (From.self _).fst.snd (From.self _).snd.snd
  | last n =>
    let r := k+BitCircuit.width B*3
    have h₁ : From a (fun z => take (2*n) ((Net.last n).run (x z)))
        (2*n*(if n ≤ 1 then 0 else r)) := by
      apply From.tab
      intro i
      simp only [take,Net.run,lastLayer]
      by_cases hi : i.val = 0 ∨ i.val+1 = 2*n
      · simp only [if_pos hi]
        exact (hx i.val i.isLt).weaken (Nat.zero_le _)
      · simp only [if_neg hi, if_neg (show ¬ n ≤ 1 by omega)]
        by_cases hp : i.val % 2 = 1
        · simp only [if_pos hp]
          exact (hx i.val i.isLt).min (hx (i.val+1) (by omega)) h
        · simp only [if_neg hp]
          exact (hx (i.val-1) (by omega)).max (hx i.val i.isLt) h
    have h₂ : From a (fun z => (Net.last n).trace (x z)) ((n-1)*k) := by
      apply From.tab
      intro j
      have hj : j.val < n-1 := j.isLt
      exact (hx (2*j.val+1) (by omega)).compare (hx (2*j.val+2) (by omega)) h
    apply (h₁.pair h₂).weaken
    change _ ≤ (n-1)*(5*r)
    have hr := last_bound n r
    have hk := Nat.mul_le_mul_left (n-1) (show k ≤ r from Nat.le_add_right _ _)
    rw [show (n-1)*(5*r) = 4*(n-1)*r+(n-1)*r by ring]
    omega
  | @seq n u v iu iv =>
    have hu := iu x hx
    let y := fun z => (take n (u.run (x z)),u.trace (x z))
    have hy := From.self y
    have hv := iv (fun z => u.run (x z)) (fun i hi => hy.fst.get ⟨i,hi⟩)
    simp only [Net.cost, add_mul]
    refine hu.trans ?_
    apply (hv.pair hy.snd).trans (t := 0)
    apply From.pair (s := 0) (t := 0)
    · exact (From.self _).fst.fst
    · exact combine (From.self _).snd (From.self _).fst.snd

theorem leftLog {u : X → LogBits (n+m)} (hu : From a u 0) :
    From a (fun x => leftBits (u x)) 0 :=
  From.wires (fun i => hu.get ⟨i,by omega⟩)

theorem rightLog {u : X → LogBits (n+m)} (hu : From a u 0) :
    From a (fun x => rightBits (u x)) 0 :=
  From.wires (fun i => hu.get ⟨n+i.val,by omega⟩)

theorem backward (net : Net n)
    (x : X → ℕ → B) (hx : ∀ i, i < n → From a (fun z => x z i) 0)
    (w : X → LogBits net.cost) (hw : From a w 0) :
    From a (fun z => take n (net.undo (w z) (x z))) (net.cost * (4*(BitCircuit.width B*3))) := by
  induction net generalizing A a x with
  | one =>
    have h : From a (fun z => take 1 (x z)) 0 :=
      From.wires (fun i => hx i.val i.isLt)
    exact h.weaken (Nat.zero_le _)
  | cmp =>
    refine (From.tab (s := BitCircuit.width B*3) ?_).weaken (by rw [Net.cost]; omega)
    intro i
    have hw₀ := hw.get ⟨0, by exact Nat.zero_lt_one⟩
    exact (hw₀.select (hx (1-i.val) (by omega)) (hx i.val i.isLt)).weaken (by omega)
  | @halves n u v iu iv =>
    have hu := iu x (fun i hi => hx i (by omega)) _ (leftLog (n := u.cost) (m := v.cost) hw)
    have hv := iv (fun z j => x z (n+j)) (fun i hi => hx (n+i) (by omega)) _
      (rightLog (n := u.cost) (m := v.cost) hw)
    refine ((hu.pair hv).trans (t := 0) ?_).weaken (by rw [Net.cost, add_mul]; exact le_rfl)
    apply From.wires
    intro i
    simp only [take,Net.undo]
    by_cases hi : i.val < n
    · simp only [if_pos hi]
      exact (From.self _).fst.get (⟨i.val,hi⟩ : Fin n)
    · simp only [if_neg hi]
      exact (From.self _).snd.get (⟨i.val-n,by omega⟩ : Fin n)
  | @lanes n u v iu iv =>
    have hu := iu (fun z j => x z (2*j)) (fun i hi => hx (2*i) (by omega)) _
      (leftLog (n := u.cost) (m := v.cost) hw)
    have hv := iv (fun z j => x z (2*j+1)) (fun i hi => hx (2*i+1) (by omega)) _
      (rightLog (n := u.cost) (m := v.cost) hw)
    refine ((hu.pair hv).trans (t := 0) ?_).weaken (by rw [Net.cost, add_mul]; exact le_rfl)
    apply From.wires
    intro i
    simp only [take,Net.undo]
    by_cases hi : i.val % 2 = 0
    · simp only [if_pos hi]
      exact (From.self _).fst.get (⟨i.val/2,by omega⟩ : Fin n)
    · simp only [if_neg hi]
      exact (From.self _).snd.get (⟨i.val/2,by omega⟩ : Fin n)
  | last n =>
    let r := BitCircuit.width B*3
    refine (From.tab (s := if n ≤ 1 then 0 else r) ?_).weaken ?_
    · intro i
      simp only [take,Net.undo,undoLast]
      by_cases hi : 0 < i.val ∧ i.val + 1 < 2*n
      · simp only [dif_pos hi,if_neg (show ¬ n ≤ 1 by omega)]
        have hf := hw.get ⟨(i.val-1)/2, by change _ < n-1; omega⟩
        by_cases hp : i.val % 2 = 1
        · simp only [if_pos hp]
          exact (hf.select (hx (i.val+1) (by omega)) (hx i.val i.isLt)).weaken (by
            unfold r; omega)
        · simp only [if_neg hp]
          exact (hf.select (hx (i.val-1) (by omega)) (hx i.val i.isLt)).weaken (by
            unfold r; omega)
      · simp only [dif_neg hi]
        exact (hx i.val i.isLt).weaken (Nat.zero_le _)
    · rw [Net.cost,show (n-1)*(4*(BitCircuit.width B*3)) = 4*(n-1)*r by unfold r; ring]
      exact last_bound _ _
  | @seq n u v iu iv =>
    have hv := iv x hx _ (rightLog (n := u.cost) (m := v.cost) hw)
    have hl := leftLog (n := u.cost) (m := v.cost) hw
    let y := fun z => (take n (v.undo (rightBits (w z)) (x z)), leftBits (w z))
    have hy := From.self y
    have hu := iu (fun z => v.undo (rightBits (w z)) (x z))
      (fun i hi => hy.fst.get ⟨i,hi⟩) _ hy.snd
    exact ((hv.pair hl).trans hu).weaken (by rw [Net.cost, add_mul]; omega)

/-- The two directions hold for the very same trace, with no assumptions
on inputs. Each leg is an independent DAG. -/
theorem both [LinearOrder B] (net : Net n) (h : Compare B k) :
    let input := fun x : ℕ → B => take n x
    let output := fun x : ℕ → B => (take n (net.run x),net.trace x)
    From input output (net.cost * (5*(k+BitCircuit.width B*3))) ∧
    From output input (net.cost * (4*(BitCircuit.width B*3))) := by
  intro input output
  constructor
  · exact forward net h (fun x => x) (fun i hi => (From.self input).get ⟨i,hi⟩)
  · have h₁ := From.self output
    have h₂ := backward net (fun x => net.run x) (fun i hi => h₁.fst.get ⟨i,hi⟩) _ h₁.snd
    have he : (fun x : ℕ → B => take n (net.undo (net.trace x) (net.run x))) = input :=
      funext fun x => funext fun i => reverse_routing net x i.val i.isLt
    rw [← he]
    exact h₂

end FourierSchur.RoutingNetwork

end
end

-- Shuffle Copy
section

/-! # Lemma 4.4. Recovering and retaining the sorted word without disturbing a row -/
set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.BitCircuit
open FourierSchur.RoutingCircuit FourierSchur.Control
namespace FourierSchur.ShuffleCopy

variable {A B X : Type} [Encoding A] [Encoding B] {n m t b : ℕ}

/-- Run a Boolean circuit on a fixed subregister of a larger state. The
unselected bits are restored, even if they are not initialized. -/
theorem readout {f : X → A} {g : X → B} (h : From f g b)
    (p : Wires (width A) n) (z : X → Bits n) (hz : ∀ x, z x ∘ p = code (f x)) :
    ∃ u, u ≤ 16*b ∧ ∃ c : Circuit (n+width B+u), c.length ≤ 192*b+width B ∧
      ∀ x, run c (ket (join (join (z x) (zeros (width B))) (zeros u))) =
        ket (join (join (z x) (code (g x))) (zeros u)) := by
  obtain ⟨r,⟨k,hk,d,hd⟩,e⟩ := h
  obtain ⟨u,hu,q,hq⟩ := FanInTwo.lower (pull p d)
  obtain ⟨c,hc,hc'⟩ := Bennett.xor_on_registers q
  refine ⟨u,by omega,c,by omega,fun x => ?_⟩
  rw [hc',hq,pull_eval,hz,hd,e]
  simp only [zeros,Bool.false_xor]

def inject (m : ℕ) (c : Circuit n) := place (flat n m) c

theorem length (m : ℕ) (c : Circuit n) : (inject m c).length = c.length :=
  place_length _ _

theorem apply_clean (m : ℕ) (c : Circuit n) (v : Space n) :
    run (inject m c) (clean n m v) = clean n m (run c v) := by
  rw [inject,run_place]
  exact extend_clean _ _

def Error (c : Circuit n) (x y : Space n) (r : ℝ) := ‖run c x - y‖ ≤ r

variable {x y z : Space n} {c d : Circuit n} {r s : ℝ}

theorem Error.reverse (h : Error c x y r) : Error (dagger c) y x r := by
  unfold Error
  rw [run_dagger,← (run c).norm_map, map_sub,LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact h

theorem Error.trans (h : Error c x y r) (g : Error d y z s) :
    Error (c ++ d) x z (r+s) := by
  unfold Error
  rw [run_append]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run d y) _).trans (add_le_add ?_ g)
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact h

theorem Error.lift (h : Error c x y r) (m : ℕ) :
    Error (inject m c) (clean n m x) (clean n m y) r := by
  unfold Error
  rw [apply_clean,← map_sub,LinearIsometry.norm_map]
  exact h

theorem Error.post (h : Error c x y r) (g : run d y = z) : Error (c ++ d) x z r := by
  unfold Error
  rw [run_append,← g,← map_sub,LinearIsometryEquiv.norm_map]
  exact h

theorem Error.weaken (h : Error c x y r) (hr : r ≤ s) : Error c x y s := le_trans h hr

end FourierSchur.ShuffleCopy

end
end

-- Shear Gates Words
section

/-! # Modular complex matrix arithmetic for E.3

Every complex matrix uses two little-endian matrices of two's-complement
words. Products use four instances of the fast signed multiplier of 8.2,
followed by a static truncation of each entry. The congruence lemmas
allow any intermediate computation to overflow.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.ShearGatesWords

open BitCircuit IntegerGates Rank ModularProduct
variable {n w p s : ℕ}

abbrev ZPair (n : ℕ) := ZMat n × ZMat n
abbrev Block (n w : ℕ) := Inputs n w

def pack (w : ℕ) (X : ZPair n) : Block n w := (bits w X.1, bits w X.2)
def read (x : Block n w) : ZPair n := (signed x.1,signed x.2)

theorem pack_read (x : Block n w) : pack w (read x) = x := by
  apply Prod.ext <;> funext i j <;> exact BitVec.ofInt_toInt

theorem pack_add (w : ℕ) (X Y : ZPair n) : pack w (X + Y) = pack w X + pack w Y := by
  apply Prod.ext <;> funext i j <;> exact BitVec.ofInt_add _ _

theorem pack_neg (w : ℕ) (X : ZPair n) : pack w (-X) = -pack w X := by
  apply Prod.ext <;> funext i j <;> exact BitVec.ofInt_neg

def lowProduct (z : Inputs n w) : Words n w :=
  fun i j => ∑ k, z.1 i k * z.2 k j

theorem lowProduct_bits (w : ℕ) (X Y : ZMat n) :
    lowProduct (bits w X, bits w Y) = bits w (X * Y) := by
  funext i j
  simp only [lowProduct, bits, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem lowProduct_signed (z : Inputs n w) :
    lowProduct z = bits w (signed z.1 * signed z.2) := by
  rw [← lowProduct_bits]
  exact congrArg lowProduct (pack_read z).symm

theorem extract_low (z : ℤ) (h : w ≤ p) :
    BitVec.extractLsb' 0 w (BitVec.ofInt p z) = BitVec.ofInt w z := by
  rw [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.ofNat_toNat, OddDivision.shrink h]

theorem lowProduct_cost (hp : HasCost (product (n:=n) (p:=w)) s) :
    HasCost (lowProduct (n:=n) (w:=w)) s := by
  let trim := fun z : Words n (outWidth n w) => fun i j => BitVec.extractLsb' 0 w (z i j)
  have ht : HasCost trim 0 := by
    have h : 0 + w ≤ outWidth n w := by unfold outWidth; omega
    have hw (i j : Fin n) : HasCost (fun z => trim z i j) 0 :=
      (((HasCost.id _).get i).get j).extract h
    simpa using MatrixCircuit.table trim hw
  have he : (fun z : Inputs n w => trim (product z)) = lowProduct := by
    funext z i j
    rw [lowProduct_signed]
    exact extract_low _ (by unfold outWidth; omega)
  have h := ht.comp hp
  rw [he, Nat.add_zero] at h
  exact h

def zmul (X Y : ZPair n) : ZPair n :=
  (X.1 * Y.1 - X.2 * Y.2, X.1 * Y.2 + X.2 * Y.1)

def bmul (X Y : Block n w) : Block n w :=
  (lowProduct (X.1,Y.1) - lowProduct (X.2,Y.2),
   lowProduct (X.1,Y.2) + lowProduct (X.2,Y.1))

theorem bmul_pack (w : ℕ) (X Y : ZPair n) :
    bmul (pack w X) (pack w Y) = pack w (zmul X Y) := by
  simp only [bmul, pack, lowProduct_bits, zmul]
  apply Prod.ext <;> funext i j <;> simp [bits]

def unitCost (n w s : ℕ) : ℕ := n^2 * (wordCost w + 2) + s + 2

theorem cost_ge (n w s : ℕ) :
    n^2 * (wordCost w + 2) ≤ unitCost n w s ∧ s ≤ unitCost n w s ∧ 2 ≤ unitCost n w s := by
  unfold unitCost
  omega

variable {A : Type} [Encoding A]

theorem table_cost {f : A → Words n w} {t : ℕ}
    (hf : ∀ i j, HasCost (fun z => f z i j) t) (ht : t ≤ wordCost w + 2) :
    HasCost f (unitCost n w s) := by
  exact (MatrixCircuit.table f hf).mono
    ((Nat.mul_le_mul_left _ ht).trans (cost_ge _ _ _).1)

theorem add_cost {f g : A → Words n w} {a b : ℕ}
    (hf : HasCost f a) (hg : HasCost g b) :
    HasCost (fun x => f x + g x) (a + b + unitCost n w s) := by
  let X := Words n w
  have h : HasCost (fun z : X × X => z.1 + z.2) (unitCost n w s) := by
    refine table_cost (t:=wordCost w) (fun i j => ?_) (by omega)
    simpa using! (arithmetic_gates w).add.comp
      ((((HasCost.fst X X).get i).get j).pair (((HasCost.snd X X).get i).get j))
  exact h.comp (hf.pair hg)

theorem neg_cost {f : A → Words n w} {a : ℕ}
    (hf : HasCost f a) : HasCost (fun x => -f x) (a + unitCost n w s) := by
  have h : HasCost (fun z : Words n w => -z) (unitCost n w s) := by
    refine table_cost (t:=2+wordCost w) (fun i j => ?_) (by omega)
    simpa using! (arithmetic_gates w).mul.comp
      ((HasCost.const (Words n w) (-1:BitVec w)).pair (((HasCost.id _).get i).get j))
  exact h.comp hf

theorem left_real (n w : ℕ) : HasCost (fun z : Block n w × Block n w => z.1.1) 0 := by
  exact (HasCost.fst _ _).comp (HasCost.fst _ _)

theorem left_imag (n w : ℕ) : HasCost (fun z : Block n w × Block n w => z.1.2) 0 := by
  exact (HasCost.snd _ _).comp (HasCost.fst _ _)

theorem right_real (n w : ℕ) : HasCost (fun z : Block n w × Block n w => z.2.1) 0 := by
  exact (HasCost.fst _ _).comp (HasCost.snd _ _)

theorem right_imag (n w : ℕ) : HasCost (fun z : Block n w × Block n w => z.2.2) 0 := by
  exact (HasCost.snd _ _).comp (HasCost.snd _ _)

theorem basic_plus (n w s : ℕ) :
    HasCost (fun z : Block n w × Block n w => z.1 + z.2) (2 * unitCost n w s) := by
  have hr := add_cost (s:=s) (left_real n w) (right_real n w)
  have hi := add_cost (s:=s) (left_imag n w) (right_imag n w)
  rw [two_mul]
  simp only [Nat.zero_add] at hr hi
  exact hr.pair hi

theorem plus_cost {f g : A → Block n w} {a b : ℕ} (hf : HasCost f a) (hg : HasCost g b) :
    HasCost (fun x => f x + g x) (a + b + 2 * unitCost n w s) := by
  have h := (basic_plus n w s).comp (hf.pair hg)
  exact h

theorem negative_cost {f : A → Block n w} {a : ℕ} (hf : HasCost f a) :
    HasCost (fun x => -f x) (a + 2 * unitCost n w s) := by
  let R := HasCost.fst (Words n w) (Words n w)
  let J := HasCost.snd (Words n w) (Words n w)
  have h : HasCost (fun z : Block n w => -z) (2 * unitCost n w s) :=
    ((neg_cost (s:=s) R).pair (neg_cost (s:=s) J)).mono (by omega)
  exact h.comp hf

theorem basic_multiply (hp : HasCost (product (n:=n) (p:=w)) s) :
    HasCost (fun z : Block n w × Block n w => bmul z.1 z.2) (7 * unitCost n w s) := by
  have hmul := lowProduct_cost hp
  have h₁ := hmul.comp ((left_real n w).pair (right_real n w))
  have h₂ := hmul.comp ((left_imag n w).pair (right_imag n w))
  have h₃ := hmul.comp ((left_real n w).pair (right_imag n w))
  have h₄ := hmul.comp ((left_imag n w).pair (right_real n w))
  have hr := add_cost (s:=s) h₁ (neg_cost (s:=s) h₂)
  have hi := add_cost (s:=s) h₃ h₄
  have h := hr.pair hi
  simp only [bmul, sub_eq_add_neg]
  exact h.mono (by have := (cost_ge n w s).2.1; omega)

theorem multiply_cost (hp : HasCost (product (n:=n) (p:=w)) s)
    {f g : A → Block n w} {a b : ℕ} (hf : HasCost f a) (hg : HasCost g b) :
    HasCost (fun x => bmul (f x) (g x)) (a + b + 7 * unitCost n w s) := by
  have h := (basic_multiply hp).comp (hf.pair hg)
  exact h

def widen (w : ℕ) (X : Block n p) : Block n w := pack w (read X)

theorem widen_cost (hp : 1 ≤ p) : HasCost (widen (n:=n) (p:=p) w) 0 := by
  have h (f : Block n p → Words n p) (hf : HasCost f 0) :
      HasCost (fun x => bits w (signed (f x))) 0 := by
    have h₁ (i j : Fin n) : HasCost (fun x => bits w (signed (f x)) i j) 0 :=
      HasCost.signExtend hp ((hf.get i).get j)
    simpa using MatrixCircuit.table _ h₁
  exact (h _ (HasCost.fst _ _)).pair (h _ (HasCost.snd _ _))

end FourierSchur.ShearGatesWords

end
end

-- Effective Library Frame
section

/-! # Subroutine calls for finite stack machines
A caller adds disjoint stack banks and translates a halt into a return.
Each simulated transition uses exactly one transition of the caller.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.EffectiveLibraryFrame
open Computability Turing StateTransition Model.Generation

abbrev Machine := TM2ComputableAux Γ' Γ'
abbrev Stack {K : Type} (Γ : K → Type) := ∀ k, List (Γ k)

def Runs {X : Type} (f : X → Option X) (b : ℕ) (x y : X) : Prop :=
  Nonempty (EvalsToInTime f x (some y) b)

variable {X Y : Type} {f : X → Option X} {b c : ℕ} {x y z : X}

theorem Runs.step (h : f x = some y) : Runs f 1 x y := by
  exact ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem Runs.trans (h : Runs f b x y) (g : Runs f c y z) : Runs f (b+c) x z := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h g⟩

theorem Runs.mono (h : Runs f b x y) (hbc : b ≤ c) : Runs f c x y := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans hbc⟩⟩

theorem exact_induction (P : ℕ → X → X → Prop)
    (hr : ∀ x, P 0 x x)
    (hs : ∀ n x y z, f x = some y → P n y z → P (n+1) x z)
    (h : (flip bind f)^[b] (some x) = some y) : P b x y := by
  induction b generalizing x with
  | zero =>
    change some x = some y at h
    exact (Option.some.inj h) ▸ hr x
  | succ b ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind f)^[b] (f x) = some y at h
    cases h₁ : f x with
    | none =>
      rw [h₁,Function.iterate_fixed (show flip bind f (none : Option X) = none from rfl)] at h
      contradiction
    | some t => rw [h₁] at h; exact hs b x t y h₁ (ih h)

theorem Runs.lift (h : Runs f b x y) (g : Y → Option Y) (e : X → Y)
    (hs : ∀ u v, f u = some v → g (e u) = some (e v)) : Runs g b (e x) (e y) := by
  obtain ⟨⟨⟨m,h⟩,hm⟩⟩ := h
  refine Runs.mono (b:=m) ?_ hm
  apply exact_induction (f:=f) (fun n u v => Runs g n (e u) (e v)) _ _ h
  · intro u; exact ⟨EvalsToInTime.refl _ _⟩
  · intro n u v w huv hw
    rw [Nat.add_comm]
    exact (Runs.step (hs u v huv)).trans hw

/-- A finite machine can push only a fixed number of letters in one transition. -/
def writes {K : Type} {Γ : K → Type} {L S : Type} : TM2.Stmt Γ L S → ℕ
  | .push _ _ q => writes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => writes q
  | .branch _ q r => max (writes q) (writes r)
  | .goto _ | .halt => 0

theorem step_growth {K : Type} [DecidableEq K] {Γ : K → Type} {L S : Type}
    (q : TM2.Stmt Γ L S) (v : S) (s : Stack Γ) (k : K) :
    ((TM2.stepAux q v s).stk k).length ≤ (s k).length + writes q := by
  induction q generalizing v s with
  | push i f q ih =>
    rw [TM2.stepAux,writes]
    refine (ih _ _).trans ?_
    by_cases h : k = i
    · subst k; simp [Function.update_self]; omega
    · rw [Function.update_of_ne h]; omega
  | pop i f q ih =>
    rw [TM2.stepAux,writes]
    refine (ih _ _).trans ?_
    by_cases h : k = i
    · subst k; simp
    · rw [Function.update_of_ne h]
  | peek i f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r ih jh =>
    rw [TM2.stepAux,writes]
    cases f v
    · exact (jh v s).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih v s).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto | halt => exact le_rfl

def pace (M : FinTM2) : ℕ :=
  let _ := M.ΛFin
  Finset.univ.sup (fun l => writes (M.m l))

theorem machine_growth (M : FinTM2) (s t : TM2.Cfg M.Γ M.Λ M.σ) (k : M.K)
    (h : Runs (TM2.step M.m) b s t) :
    (t.stk k).length ≤ (s.stk k).length + pace M * b := by
  obtain ⟨⟨⟨m,h⟩,hm⟩⟩ := h
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left (pace M) hm) (s.stk k).length)
  refine exact_induction (f:=TM2.step M.m)
    (fun n s t => (t.stk k).length ≤ (s.stk k).length + pace M * n) ?_ ?_ h
  · intro x; simp
  · rintro n ⟨_|l,v,w⟩ y z hxy hy
    · contradiction
    rw [TM2.step] at hxy
    have hstep := step_growth (M.m l) v w k
    rw [Option.some.inj hxy] at hstep
    let _ := M.ΛFin
    have hw : writes (M.m l) ≤ pace M :=
      Finset.le_sup (f := fun i => writes (M.m i)) (Finset.mem_univ l)
    change (z.stk k).length ≤ (w k).length + pace M * (n+1)
    rw [Nat.mul_add,Nat.mul_one]; omega

def Prints (M : Machine) (x y : Tape) (b : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) b)

theorem Prints.length {M : Machine} {a d : Tape} (h : Prints M a d b) :
    d.length ≤ a.length + pace M.tm * b := by
  have hh := machine_growth M.tm (initList M.tm (a.map M.inputAlphabet.invFun))
    (haltList M.tm (d.map M.outputAlphabet.invFun)) M.tm.k₁ h
  by_cases e : M.tm.k₁ = M.tm.k₀
  · have h₀ : ((initList M.tm (a.map M.inputAlphabet.invFun) :
        TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ).stk M.tm.k₁).length = a.length := by
      rw [e]; simp [initList]
    rw [h₀] at hh
    simpa [haltList] using hh
  · simp [initList,haltList,e] at hh
    omega

variable {K : Type} {Γ : K → Type} {L S : Type} {M : FinTM2}

/-- The calling convention for one bank of the combined machine. -/
structure Frame (M : FinTM2) {K : Type} (Γ : K → Type) (L S : Type) where
  index : M.K → K
  letter : ∀ i, M.Γ i ≃ Γ (index i)
  label : Option M.Λ → L
  save : M.σ → S
  read : S → M.σ
  read_save : ∀ v, read (save v) = v

variable (e : Frame M Γ L S)

def Frame.translate : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt Γ L S
  | .push i f q => .push (e.index i) (fun s => e.letter i (f (e.read s))) (Frame.translate q)
  | .peek i f q => .peek (e.index i)
    (fun s a => e.save (f (e.read s) (a.map (e.letter i).symm))) (Frame.translate q)
  | .pop i f q => .pop (e.index i)
    (fun s a => e.save (f (e.read s) (a.map (e.letter i).symm))) (Frame.translate q)
  | .load f q => .load (fun s => e.save (f (e.read s))) (Frame.translate q)
  | .branch f q r => .branch (fun s => f (e.read s)) (Frame.translate q) (Frame.translate r)
  | .goto f => .goto (fun s => e.label (some (f (e.read s))))
  | .halt => .goto (fun _ => e.label none)

structure Storage [DecidableEq K] (e : Frame M Γ L S) where
  store : Stack M.Γ → Stack Γ
  at_index : ∀ s i, store s (e.index i) = (s i).map (e.letter i)
  update : ∀ s i w, store (Function.update s i w) =
    Function.update (store s) (e.index i) (w.map (e.letter i))

variable [DecidableEq K] (st : Storage e)

def Frame.embed (st : Storage e) (u : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg Γ L S :=
  ⟨some (e.label u.l),e.save u.var,st.store u.stk⟩

theorem Frame.step (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : Stack M.Γ) :
    TM2.stepAux (e.translate q) (e.save v) (st.store s) =
      e.embed st (TM2.stepAux q v s) := by
  have he (i : M.K) (s : Stack M.Γ) :
      ((st.store s (e.index i)).head?).map (e.letter i).symm = (s i).head? := by
    rw [st.at_index,List.head?_map]
    cases (s i).head? <;> simp
  induction q generalizing v s with
  | push i f q ih =>
    rw [translate,TM2.stepAux,TM2.stepAux,← ih,st.update,st.at_index,List.map_cons,e.read_save]
  | pop i f q ih =>
    rw [translate,TM2.stepAux,TM2.stepAux,← ih,he,e.read_save,st.update,st.at_index,List.map_tail]
  | peek i f q ih =>
    rw [translate,TM2.stepAux,TM2.stepAux,← ih,he,e.read_save]
  | load f q ih =>
    rw [translate,TM2.stepAux,TM2.stepAux,← ih,e.read_save]
  | branch f q r iq ir =>
    rw [translate,TM2.stepAux,TM2.stepAux,e.read_save]
    cases f v
    · exact ir _ _
    · exact iq _ _
  | goto f => simp [translate,Frame.embed,read_save]
  | halt => rfl

theorem Frame.simulate (F : L → TM2.Stmt Γ L S)
    (hF : ∀ l, F (e.label (some l)) = e.translate (M.m l))
    {u v : TM2.Cfg M.Γ M.Λ M.σ} (h : Runs (TM2.step M.m) b u v) :
    Runs (TM2.step F) b (e.embed st u) (e.embed st v) := by
  apply h.lift
  rintro ⟨_|l,v,s⟩ y hxy
  · contradiction
  rw [TM2.step] at hxy
  rw [← Option.some.inj hxy]
  change some (TM2.stepAux (F (e.label (some l))) (e.save v) (st.store s)) = _
  rw [hF,e.step]

end FourierSchur.EffectiveLibraryFrame

end
end

-- Design Local
section

/-! # Lemma 7.3. Exact local synthesis on a short interval

The column-elimination circuit uses no ancillas. Move one endpoint of
each nonlocal pair along the path and undo the moves after applying the
two-qubit gate. A one-qubit gate uses the identity on its neighbour.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.DesignLocal
open Model
open Control (pack pack_left pack_right split_pack nest nested_action)
variable {b k a : ℕ}

def evaluate (c : List (Letter b)) : UnitaryOn b :=
  (c.map fun p => place b p.1 p.2).prod

theorem evaluate_append (c d : List (Letter b)) :
    evaluate (c++d) = evaluate c * evaluate d := by
  simp [evaluate]

theorem evaluate_one (p : Letter b) : evaluate [p] = place b p.1 p.2 := by
  simp [evaluate]

theorem on_edge (e : Layout b k a) (U : UnitaryOn k) (i : Fin (b-1))
    (h : ∀ j, i.val ≤ (e (.inl j)).val ∧ (e (.inl j)).val ≤ i.val+1) :
    ∃ V : UnitaryOn 2, place b i V = extend e U := by
  let f : Fin k ↪ Fin 2 := {
    toFun j := ⟨(e (.inl j)).val - i.val,by have := h j; omega⟩
    inj' := by
      intro j l he
      have ht : (e (.inl j)).val-i.val = (e (.inl l)).val-i.val := congrArg Fin.val he
      exact Sum.inl.inj (e.injective (Fin.ext (by have := h j; have := h l; omega))) }
  obtain ⟨r,w,hw⟩ := layout_exists f
  refine ⟨extend w U,?_⟩
  have he : ∀ j, nest (edge b i) w (.inl j) = e (.inl j) := by
    intro j
    change edge b i (.inl (w (.inl j))) = _
    apply Fin.ext
    rw [edge_val,hw]
    exact Nat.add_sub_of_le (h j).1
  rw [← extend_eq_of_active he U,place_apply]
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split (edge b i)).injective
  apply PiLp.ext
  intro t
  rw [extend_block,nested_action]

def swap (i j : Fin b) : UnitaryOn b :=
  Toffoli.perm (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool))

theorem swap_apply (i j : Fin b) (ψ : Space b) (x : Bits b) :
    swap i j ψ x = ψ (x ∘ Equiv.swap i j) := rfl

theorem swap_extend (e : Layout b 2 a) :
    extend e (swap 0 1) = swap (e (.inl 0)) (e (.inl 1)) := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply PiLp.ext
  intro x
  rw [extend_apply,swap_apply,swap_apply]
  change ψ (overwrite e x ((splitBits e x).2 ∘ Equiv.swap 0 1)) = _
  apply congrArg (fun z => ψ z)
  funext r
  obtain ⟨z,rfl⟩ := e.surjective r
  cases z with
  | inl l =>
    rw [overwrite_active]
    fin_cases l <;> simp [splitBits_active]
  | inr l =>
    have h (u : Fin 2) : e (.inr l) ≠ e (.inl u) :=
      fun ht => by cases e.injective ht
    rw [overwrite_inactive,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (h 0) (h 1)]

theorem split_swap (e : Layout b k a) (i j : Fin b) (ψ : Space b) (t : Bits a) :
    split e (swap i j ψ) t = split (e.trans (Equiv.swap i j)) ψ t := by
  apply PiLp.ext
  intro x
  rw [split_pack,swap_apply,split_pack]
  apply congrArg (fun z => ψ z)
  funext r
  obtain ⟨u,rfl⟩ := (e.trans (Equiv.swap i j)).surjective r
  rw [Function.comp_apply]
  cases u with
  | inl l =>
    rw [pack_left (e.trans _),Equiv.trans_apply,Equiv.swap_apply_self,pack_left]
  | inr l =>
    rw [pack_right (e.trans _),Equiv.trans_apply,Equiv.swap_apply_self,pack_right]

theorem move (e : Layout b k a) (U : UnitaryOn k) (i j : Fin b) :
    swap i j * extend (e.trans (Equiv.swap i j)) U * swap i j = extend e U := by
  apply LinearIsometryEquiv.ext
  intro ψ
  apply (split e).injective
  apply PiLp.ext
  intro t
  change split e (swap i j (extend (e.trans (Equiv.swap i j)) U (swap i j ψ))) t = _
  rw [split_swap,extend_block,← split_swap e]
  have h : swap i j (swap i j ψ) = ψ := by
    apply PiLp.ext
    intro x
    rw [swap_apply,swap_apply]
    apply congrArg (fun z => ψ z)
    funext u
    simp
  rw [h,extend_block]

def gap (i j : Fin b) := (i.val - j.val) + (j.val - i.val)

theorem swap_one (i j : Fin b) (h : gap i j = 1) :
    ∃ p : Letter b, place b p.1 p.2 = swap i j := by
  unfold gap at h
  obtain ⟨r,e,h₀,h₁⟩ := Toffoli.layout_pair i j (by intro he; subst i; omega)
  let q : Fin (b-1) := ⟨min i.val j.val,by omega⟩
  have he (l : Fin 2) : q.val ≤ (e (.inl l)).val ∧ (e (.inl l)).val ≤ q.val+1 := by
    fin_cases l
    · change q.val ≤ (e (.inl 0)).val ∧ (e (.inl 0)).val ≤ q.val+1
      rw [h₀]
      dsimp [q]
      omega
    · change q.val ≤ (e (.inl 1)).val ∧ (e (.inl 1)).val ≤ q.val+1
      rw [h₁]
      dsimp [q]
      omega
  obtain ⟨V,hV⟩ := on_edge e (swap 0 1) q he
  exact ⟨(q,V),hV.trans (by rw [swap_extend,h₀,h₁])⟩

theorem step (i j : Fin b) (h : 1 < gap i j) :
    ∃ m : Fin b, gap i m = 1 ∧ m ≠ j ∧ gap m j + 1 = gap i j := by
  unfold gap at *
  by_cases e : i.val < j.val
  · let m : Fin b := ⟨i.val+1,by omega⟩
    have hm : m.val = i.val+1 := rfl
    exact ⟨m,by omega,by omega,by omega⟩
  · let m : Fin b := ⟨i.val-1,by omega⟩
    have hm : m.val = i.val-1 := rfl
    exact ⟨m,by omega,by omega,by omega⟩

theorem pair (U : UnitaryOn 2) (s : ℕ) (e : Layout b 2 a)
    (hs : gap (e (.inl 0)) (e (.inl 1)) ≤ s+1) :
    ∃ c : List (Letter b), c.length ≤ 2*s+1 ∧ evaluate c = extend e U := by
  induction s generalizing e with
  | zero =>
    let i := e (.inl 0)
    let j := e (.inl 1)
    have ne : i ≠ j := fun h => (by decide : (0:Fin 2) ≠ 1) (Sum.inl.inj (e.injective h))
    change gap i j ≤ 1 at hs
    unfold gap at hs
    let q : Fin (b-1) := ⟨min i.val j.val,by omega⟩
    have hr (z : Fin 2) : q.val ≤ (e (.inl z)).val ∧ (e (.inl z)).val ≤ q.val+1 := by
      fin_cases z
      · change min i.val j.val ≤ i.val ∧ i.val ≤ min i.val j.val+1
        omega
      · change min i.val j.val ≤ j.val ∧ j.val ≤ min i.val j.val+1
        omega
    obtain ⟨V,hV⟩ := on_edge e U q hr
    exact ⟨[(q,V)],le_rfl,(evaluate_one _).trans hV⟩
  | succ s ih =>
    let i := e (.inl 0)
    let j := e (.inl 1)
    change gap i j ≤ s+1+1 at hs
    by_cases h : gap i j ≤ s+1
    · obtain ⟨c,hc,ec⟩ := ih e h
      exact ⟨c,by omega,ec⟩
    have ne : i ≠ j := fun h => (by decide : (0:Fin 2) ≠ 1) (Sum.inl.inj (e.injective h))
    obtain ⟨m,hm,hn,he⟩ := step i j (by omega)
    obtain ⟨p,hp⟩ := swap_one i m hm
    have ht : gap (Equiv.swap i m i) (Equiv.swap i m j) ≤ s+1 := by
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ne.symm hn.symm]
      omega
    obtain ⟨c,hc,ec⟩ := ih (e.trans (Equiv.swap i m)) ht
    refine ⟨[p] ++ c ++ [p],?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · rw [evaluate_append,evaluate_append,evaluate_one,hp,ec,move]

theorem single (hb : 2 ≤ b) (e : Layout b 1 a) (U : UnitaryOn 1) :
    ∃ p : Letter b, place b p.1 p.2 = extend e U := by
  let z := e (.inl 0)
  let q : Fin (b-1) := ⟨min z.val (b-2),by omega⟩
  have hr (i : Fin 1) : q.val ≤ (e (.inl i)).val ∧ (e (.inl i)).val ≤ q.val+1 := by
    rw [Subsingleton.elim i 0]
    change min z.val (b-2) ≤ z.val ∧ z.val ≤ min z.val (b-2)+1
    omega
  obtain ⟨V,hV⟩ := on_edge e U q hr
  exact ⟨(q,V),hV⟩

theorem gate (hb : 2 ≤ b) (g : Gate b) :
    ∃ c : List (Letter b), c.length ≤ 2*b-3 ∧ evaluate c = g.act := by
  rcases g with ⟨k,hk,r,e,U⟩
  rcases hk with rfl|rfl
  · obtain ⟨p,hp⟩ := single hb e U
    exact ⟨[p],by change 1 ≤ _; omega,(evaluate_one p).trans hp⟩
  · obtain ⟨c,hc,ec⟩ := pair U (b-2) e (by unfold gap; omega)
    exact ⟨c,by omega,ec⟩

theorem compile (hb : 2 ≤ b) (d : Circuit b) :
    ∃ c : List (Letter b), c.length ≤ (2*b-3)*d.length ∧ evaluate c = run d := by
  induction d with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons g d ih =>
    obtain ⟨c,hc,ec⟩ := ih
    obtain ⟨w,hw,ew⟩ := gate hb g
    refine ⟨c++w,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.mul_succ]
      exact Nat.add_le_add hc hw
    · rw [evaluate_append,ec,ew]
      rfl

theorem line_bound (b : ℕ) : 2*b ≤ 2^b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ]
    by_cases h : b = 0
    · subst b
      decide
    · omega

/-- Exact universality of adjacent pairs with an explicit exponential bound.
The product convention agrees with multiplication in the unitary group. -/
theorem synthesize (hb : 2 ≤ b) (U : UnitaryOn b) :
    ∃ c : List (Fin (b-1) × UnitaryOn 2), c.length ≤ 256^b ∧
      (c.map (fun p => place b p.1 p.2)).prod = U := by
  obtain ⟨d,hd,ed⟩ := Synthesis.exact_bound (by omega) U
  obtain ⟨c,hc,ec⟩ := compile hb d
  refine ⟨c,hc.trans ?_,ec.trans ed⟩
  have h := Nat.mul_le_mul ((Nat.sub_le (2*b) 3).trans (line_bound b)) hd
  rw [← mul_pow] at h
  exact h.trans (Nat.pow_le_pow_left (by decide : 2*90 ≤ 256) b)

def physical (c : List (Letter b)) : Circuit b := (c.map localGate).reverse

theorem physical_run (c : List (Letter b)) : run (physical c) = evaluate c := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    have e : physical (p::c) = physical c ++ [localGate p] := by simp [physical]
    apply LinearIsometryEquiv.ext
    intro ψ
    rw [e,run_append,ih]
    change place b p.1 p.2 (evaluate c ψ) = _
    unfold evaluate
    rw [List.map_cons,List.prod_cons]
    rfl

theorem synthesize_circuit (hb : 2 ≤ b) (U : UnitaryOn b) :
    ∃ c : Circuit b, c.length ≤ 256^b ∧ run c = U ∧
      ∀ g ∈ c, ∃ i : Fin (b-1), ∃ V, g = localGate (i,V) := by
  obtain ⟨w,hw,ew⟩ := synthesize hb U
  refine ⟨physical w,by simpa only [physical,List.length_reverse,List.length_map] using hw,
    (physical_run _).trans ew,?_⟩
  intro g hg
  rw [physical,List.mem_reverse,List.mem_map] at hg
  obtain ⟨⟨i,V⟩,_,rfl⟩ := hg
  exact ⟨i,V,rfl⟩

theorem matrix (hb : 2 ≤ b) (U : ExactThree.UnitaryMatrix b) :
    ∃ c : List (Letter b), c.length ≤ 256^b ∧ evaluate c = ExactThree.ofMatrix U :=
  synthesize hb _

abbrev Special := {V : UnitaryOn 2 // LinearMap.det V.toLinearEquiv.toLinearMap = 1}

def unit (p : Letter b) : Fin (b-1) × Special :=
  (p.1,⟨SpecialNormalize.normalized p.2,SpecialNormalize.normalized_det p.2⟩)

theorem apply_unit (p : Letter b) (x : Space b) :
    place b (unit p).1 (unit p).2.val x =
      SpecialNormalize.phase p.2 • place b p.1 p.2 x :=
  place_scalar p.1 _ _ _ (SpecialNormalize.normalized_apply p.2) x

theorem special_word (w : List (Letter b)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space b,
      ((w.map unit).map (fun p => place b p.1 p.2.val)).prod x = z • evaluate w x := by
  induction w with
  | nil => exact ⟨1,norm_one,fun x => (one_smul ℂ x).symm⟩
  | cons p w ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨z*SpecialNormalize.phase p.2,
      by rw [norm_mul,hz,SpecialNormalize.phase_unit,one_mul],?_⟩
    intro x
    rw [List.map_cons,List.map_cons,List.prod_cons,LinearIsometryEquiv.coe_mul,
      Function.comp_apply,h,map_smul,apply_unit,smul_smul]
    unfold evaluate
    rw [List.map_cons,List.prod_cons]
    rfl

/-- Normalizing every local determinant costs no gates and leaves a single
global phase independent of the input. -/
theorem synthesize_special (hb : 2 ≤ b) (U : UnitaryOn b) :
    ∃ c : List (Fin (b-1) × {V : UnitaryOn 2 // LinearMap.det V.toLinearEquiv.toLinearMap = 1}),
      c.length ≤ 256^b ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space b,
        (c.map (fun p => place b p.1 p.2.val)).prod x = z • U x := by
  obtain ⟨w,hw,ew⟩ := synthesize hb U
  obtain ⟨z,hz,h⟩ := special_word w
  exact ⟨w.map unit,by rwa [List.length_map],z,hz,
    fun x => (h x).trans (by rw [← ew]; rfl)⟩

/-- Explicit polynomial overhead for an interval of logarithmic size. -/
theorem interval_cost {t r : ℕ} (ht : 1 ≤ t) (hr : b ≤ r*Nat.clog 2 (t+1)) :
    256^b ≤ (2*t)^(8*r) := by
  have hp : 0 < Nat.clog 2 (t+1) := Nat.clog_pos (by decide) (by omega)
  have hm := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < t+1)
  have hh : 2^Nat.clog 2 (t+1) ≤ 2*t := by
    calc
      _ = 2 * 2^(Nat.clog 2 (t+1)).pred := by
        rw [← pow_succ',show (Nat.clog 2 (t+1)).pred+1 = _ from Nat.succ_pred_eq_of_pos hp]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hm)
  calc
    256^b ≤ 256^(r*Nat.clog 2 (t+1)) := Nat.pow_le_pow_right (by decide) hr
    _ = (2^Nat.clog 2 (t+1))^(8*r) := by
      rw [show 256 = 2^8 by decide,← pow_mul,← pow_mul,
        mul_comm (Nat.clog 2 (t+1)),mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_left hh _

end FourierSchur.DesignLocal

end
end

-- C Build Blank Probability
section

/-! Applying the single-list estimate at a position of the joint
conditioning problem. No extra loss arises from joining the lists. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}
open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

variable [Fintype ι] [DecidableEq ι] (A : Bands s ι) {L N : ℕ}

theorem output_cond (h : ∀ b, Stable (A b) L) (hN : 32*n ≤ N)
    (u v : ι) {ε : ℝ}
    (ha : ∀ b p i, |CTwoSystem.output (A b) p i u v -
      estimate (s.nodes b) (N:ℝ) p (Ioi i) i| ≤ ε)
    (p : Bits m) (i : Fin m) :
    |CTwoSystem.output (fuse s A) p i u v - COneLaw.cond s N p i| ≤ ε := by
  obtain ⟨⟨b,j⟩,rfl⟩ := s.ix.surjective i
  rw [output_eq s A h,conditional s hN]
  exact ha _ _ _

theorem precision_preserved (h : ∀ b, Stable (A b) L) (hN : 32*n ≤ N)
    (u v : ι)
    (ha : ∀ b p i, |CTwoSystem.output (A b) p i u v -
      estimate (s.nodes b) (N:ℝ) p (Ioi i) i| ≤ 1/(N:ℝ)^20) :
    Stable (fuse s A) L ∧ ∀ p i,
      |CTwoSystem.output (fuse s A) p i u v - COneLaw.cond s N p i| ≤ 1/(N:ℝ)^20 :=
  ⟨stable s A h,output_cond s A h hN u v ha⟩

end FourierSchur.CBuildBlank

end
end

-- C Build Blank Stable
section

/-! Identity blanks for the concatenated band. The selected inverse
entries do not change. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}
open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

variable [DecidableEq ι] [Fintype ι] {L : ℕ}

theorem padded_lists (A : Bands s ι)
    (h : ∀ b p U J, Interval J → Bounds (full (A b) p U J) (scale L))
    {k : ℕ} (e : Fin m → Fin k) (he : StrictMono e)
    (p : Bits m) (U : Finset (Fin m)) (J : Finset (Fin k)) (hJ : Interval J) :
    Bounds (restrict (enlarged e (original (fuse s A) p U)) J) (scale L) :=
  blank_band e (fuse s A) he p U
    (full_bounds s A (by unfold scale; positivity) h p U) J hJ

theorem padded_output (A : Bands s ι) (h : ∀ b, Stable (A b) L)
    {k : ℕ} (e : Fin m → Fin k) (he : StrictMono e)
    (p : Bits m) (b : Fin s.count) (j : Fin (s.len b)) (u v : ι) :
    let i := s.ix ⟨b,j⟩
    (restrict (enlarged e (original (fuse s A) p (Ici i))) univ)⁻¹
      (idx (e i) u) (idx (e i) v) / 2 =
      CTwoSystem.output (A b) (s.read p b) j u v := by
  let i := s.ix ⟨b,j⟩
  have hJ : active e univ = univ := by ext l; simp [active]
  have hi : i ∈ active e univ := (active_mem _ _ _).mpr (mem_univ _)
  have hh : IsUnit (restrict (original (fuse s A) p (Ici i)) (active e univ)).det :=
    ((stable s A h).bound p (Ici i) _ (active_interval e he (fun _ _ _ _ _ _ _ => mem_univ _))).1
  have hz := padded_inverse e (original (fuse s A) p (Ici i)) he univ hh
  have heq : (restrict (enlarged e (original (fuse s A) p (Ici i))) univ)⁻¹
      (idx (e i) u) (idx (e i) v) =
      corner (fuse s A) p (Ici i) (active e univ) i hi u v :=
    congrArg (fun T : Matrix (PadIndex e univ ι) (PadIndex e univ ι) ℝ =>
      T (.inl (⟨i,hi⟩,u)) (.inl (⟨i,hi⟩,v))) hz
  simp only [hJ] at heq
  exact (congrArg (· / 2) heq).trans (output_eq s A h p b j u v)

end FourierSchur.CBuildBlank

end
end

-- Fock Physical
section

/-! # The actual pulses in Lemma 7.2
Apply (7.4), including the change of alphabet basis, to both words.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.FockPhysical

open FourierSchur.Fock FourierSchur.Oscillator FourierSchur.FockFields
open FourierSchur.FockWords FourierSchur.Collective FourierSchur.FockCoupling
open FourierSchur.FockBasis FourierSchur.FockLie FourierSchur.FockExpansion

variable {S : Type*} {g r : ℕ}

def oscillatorBlock (S : Type*) (g r : ℕ) (a p : Bool) :
    Full (Op (Register S g r)) g r :=
  if a then raw₂ (fun k v => raw S p (Sum.inr (k,v) : Entry g r))
  else raw₁ (fun u k => raw S p (Sum.inl (u,k) : Entry g r))

def H (A : FockCoupling.Units S g r) (a p c : Bool) : Op (Register S g r) :=
  J A (change (if a then M₂ _ g r else M₁ _ g r)
    (phase (if c then Complex.I else 1) (oscillatorBlock S g r a p)))

variable [DecidableEq S]

def representation (g r : ℕ) (s : Finset S) (d : Bool) : FockCoupling.Units S g r :=
  if d then dual (wordUnits (Occupation g r) s) else wordUnits (Occupation g r) s

theorem rep_adjoint (s : Finset S) (d : Bool) :
    AdjointUnits (representation g r s d) := by
  cases d
  · exact wordUnits_star _ _
  · exact adjoint_dual (wordUnits_star _ _)

theorem word_creator (a : S) (u v : Alphabet g r) (m : Entry g r × Bool) :
    Commute (wordSite (Occupation g r) a u v) (create m) := by
  apply op_ext
  rintro ⟨w,n⟩
  by_cases hw : v = w a <;> simp [act_mul, site_basis, create_basis, hw]

theorem word_annihilator (a : S) (u v : Alphabet g r) (m : Entry g r × Bool) :
    Commute (wordSite (Occupation g r) a u v) (star (create m)) := by
  apply op_ext
  rintro ⟨w,n⟩
  by_cases hw : v = w a <;> simp [act_mul, site_basis, annihilate_basis, hw]

theorem word_raw (a : S) (u v : Alphabet g r) (p : Bool) (e : Entry g r) :
    Commute (wordSite (Occupation g r) a u v) (raw S p e) := by
  have hq (m : Entry g r × Bool) :
      Commute (wordSite (Occupation g r) a u v) (position m) :=
    ((word_creator a u v m).add_right (word_annihilator a u v m)).smul_right _
  have hp (m : Entry g r × Bool) :
      Commute (wordSite (Occupation g r) a u v) (momentum m) :=
    (((word_creator a u v m).sub_right (word_annihilator a u v m)).smul_right _).smul_right _
  cases p
  · exact ((hq _).add_right ((hq _).smul_right _)).smul_right _
  · exact ((hp _).add_right ((hp _).smul_right _)).smul_right _

theorem word_oriented (s : Finset S) (d a p : Bool) (u v : Alphabet g r) (i j : Letters g r) :
    Commute (representation g r s d u v) (oriented S a p i j) := by
  have h (x y : Alphabet g r) :
      Commute (wordUnits (Occupation g r) s x y) (oriented S a p i j) := by
    apply Commute.sum_left
    intro z _
    rw [oriented]
    split
    · exact (word_raw z x y p _).smul_right _
    · rw [upperBlock]
      split
      · exact word_raw z x y p _
      · exact Commute.zero_right _
  cases d
  · exact h _ _
  · exact (h _ _).neg_left

/-- The nonzero block formula for each skew generator is exactly (7.4). -/
theorem physical_pulse (s : Finset S) (d a p c : Bool) :
    (-Complex.I) • H (representation g r s d) a p c =
      pulse (representation g r s d) a p c := by
  cases a
  · exact pulse₁ (fun u k => raw S p (Sum.inl (u,k) : Entry g r))
      (word_oriented s d false p) (rep_adjoint s d) _
  · exact pulse₂ (fun k v => raw S p (Sum.inr (k,v) : Entry g r))
      (word_oriented s d true p) (rep_adjoint s d) _

theorem physical_skew (s : Finset S) (d a p c : Bool) :
    star ((-Complex.I) • H (representation g r s d) a p c) =
      -((-Complex.I) • H (representation g r s d) a p c) := by
  rw [physical_pulse, skew_pulse]

def elementary (s t : Finset S) (d : Bool) (x : Op (Register S g r)) : Prop :=
  ∃ a p c, x = (-Complex.I) • H (representation g r s false) a p c ∨
    x = (-Complex.I) • H (representation g r t d) a p c

theorem elementary_iff (s t : Finset S) (d : Bool) :
    elementary (g := g) (r := r) s t d =
      Allowed (representation g r s false) (representation g r t d) := by
  funext x
  simp only [elementary, physical_pulse, Allowed]

/-- Last assertion of Lemma 7.2 in terms of the pre-conjugation fields. -/
theorem physical_expansion (s t : Finset S) (d : Bool) :
    ∃ (I : Type) (_ : Fintype I) (f : I → Op (Register S g r)),
      Fintype.card I = 128 ∧ (∀ i, Signed (elementary s t d) 4 (f i)) ∧
      (-Complex.I) • interaction (representation g r s false) (representation g r t d) =
        (64:ℂ)⁻¹ • ∑ i, f i := by
  rw [elementary_iff]
  exact bounded_real_combination _ _

end FourierSchur.FockPhysical

end
end

-- Krovi Channel
section

/-! Appendix J. The physical Schur isometry in diamond norm,
with the clean ancillas either retained or traced out. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.Krovi
open Model GateBounds Control
open Physical (Source Target)
variable {n d a : ℕ} {ε : ℝ}

abbrev B (n d : ℕ) := (SchurCode.code n d).wires

def start (n d a : ℕ) : Source n d →ₗᵢ[ℂ] Space (B n d+a) :=
  (clean _ a).comp (Source n d).subtypeₗᵢ

def finish (n d a : ℕ) : Source n d →ₗᵢ[ℂ] Space (B n d+a) :=
  (clean _ a).comp (Bridge.ideal n d)

section Generic
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {m : ℕ}

def channels (m a : ℕ) (u v : E →ₗᵢ[ℂ] Space (m+a)) (ε : ℝ) : Prop :=
  Diamond.diamond u.toContinuousLinearMap v.toContinuousLinearMap ≤ ε ∧
  DiamondDual.reducedDiamond
    (((split (flat m a)).toLinearIsometry.comp u).toContinuousLinearMap)
    (((split (flat m a)).toLinearIsometry.comp v).toContinuousLinearMap) ≤ ε

theorem channels_le (u v : E →ₗᵢ[ℂ] Space (m+a)) (he : 0 ≤ ε)
    (h : ∀ x, ‖x‖ = 1 → ‖u x - v x‖ ≤ ε/2) : channels m a u v ε := by
  constructor
  · have ht : ‖u.toContinuousLinearMap - v.toContinuousLinearMap‖ ≤ ε/2 :=
      ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) h
    exact (Diamond.induced_channel_error u v ht).trans_eq (by ring)
  · apply DiamondDual.reduced_diamond_bound
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    change ‖split (flat m a) (u x) - split (flat m a) (v x)‖ ≤ _
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact h x hx

end Generic

/-- The same circuit and its adjoint, on the true source and target
supports. Every reference dimension is allowed in each assertion. -/
def Accurate (n d a : ℕ) (c : Circuit (B n d+a)) (ε : ℝ) : Prop :=
  channels (E:=↥(Source n d)) (B n d) a ((run c).toLinearIsometry.comp (start n d a)) (finish n d a) ε ∧
  channels (E:=↥(Target n d)) (B n d) a
    ((run (dagger c)).toLinearIsometry.comp ((clean _ a).comp (Target n d).subtypeₗᵢ))
    ((start n d a).comp (Physical.unitary n d).symm.toLinearIsometry) ε

theorem accurate (c : Circuit (B n d+a)) (he : 0 ≤ ε)
    (hc : CleanImplements c (Source n d) (Bridge.ideal n d) (ε/2)) :
    Accurate n d a c ε := by
  refine ⟨channels_le _ _ he hc,channels_le _ _ he ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := (Physical.unitary n d).surjective y
  rw [LinearIsometryEquiv.norm_map] at hy
  change ‖run (dagger c) (finish n d a x) -
    start n d a ((Physical.unitary n d).symm (Physical.unitary n d x))‖ ≤ _
  rw [LinearIsometryEquiv.symm_apply_apply,run_dagger,← (run c).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]
  exact hc x hy

theorem channel_of_task {g : ℝ} (he : 0 ≤ ε)
    (h : (schur Main.data n d).has g (ε/2)) :
    ∃ a, ∃ c : Circuit (B n d+a), (c.length:ℝ) ≤ g ∧ Accurate n d a c ε := by
  obtain ⟨a,c,hc,e⟩ := Bridge.schur_iff.mp h
  exact ⟨a,c,hc,accurate c he e⟩

end FourierSchur.Krovi

end
end

-- Bypass
section

/-! The ideal four Schur calls in Figure 4. Arbitrary complex word amplitudes
and arbitrary letter matrices, with the actual row-reading tableau. -/
set_option autoImplicit false
open scoped Classical
open FourierSchur.Tableaux FourierSchur.SlotBlocks
noncomputable section
namespace FourierSchur.Bypass

variable {k d : ℕ} {s t : Shape k}

def rowTableau (s : Shape k) : SYT s :=
  ⟨(SchurCode.rowMajor s).symm, by
    intro a b h
    apply (SchurCode.rowMajor_order s).lt_iff_lt.mp
    simp only [Equiv.apply_symm_apply]
    exact Prod.Lex.toLex_strictMono (show a.val < b.val from h)⟩

def substitute (x : words k d) (P : SYT s) (l : SchurLabel k d) : ℂ :=
  if h : l.1 = s then
    if l.2.2 = rowTableau l.1 then S k d x ⟨s,h ▸ l.2.1,P⟩ else 0
  else 0

def encode (x : words k d) (P : SYT s) : words k d := (S k d).symm (substitute x P)
abbrev Retained (k d : ℕ) := ∀ s : Shape k, SYT s → words k d

def decode (y : Retained k d) : words k d :=
  (S k d).symm (fun l => S k d (y l.1 l.2.2) ⟨l.1,l.2.1,rowTableau l.1⟩)

theorem retained (x : words k d) (P : SYT s) (G : SSYT s d) (Q : SYT s) :
    S k d (encode x P) ⟨s,G,Q⟩ =
      if Q = rowTableau s then S k d x ⟨s,G,P⟩ else 0 := by
  simp [encode, substitute]

theorem other (x : words k d) (P : SYT s) (H : SSYT t d) (Q : SYT t) (hne : t ≠ s) :
    S k d (encode x P) ⟨t,H,Q⟩ = 0 := by
  simp [encode, substitute, hne]

theorem restored (x : words k d) : decode (fun _ P => encode x P) = x := by
  apply (S k d).injective
  rw [decode, LinearEquiv.apply_symm_apply]
  funext l
  rcases l with ⟨s,G,P⟩
  exact (retained x P G (rowTableau s)).trans (if_pos rfl)

theorem action (U : Matrix (Fin d) (Fin d) ℂ) (x : words k d) (P : SYT s) :
    tensor k U (encode x P) = encode (tensor k U x) P := by
  apply (S k d).injective
  funext l
  rcases l with ⟨t,H,Q⟩
  change Canonical.transform (tensor k U (encode x P)) ⟨t,H,Q⟩ =
    S k d (encode (tensor k U x) P) ⟨t,H,Q⟩
  rw [LetterAction.action]
  by_cases h : t = s
  · subst t
    rw [retained]
    change (∑ G, LetterAction.matrix s U H G * S k d (encode x P) ⟨s,G,Q⟩) =
      if Q = rowTableau s then Canonical.transform (tensor k U x) ⟨s,H,P⟩ else 0
    by_cases hq : Q = rowTableau s
    · simp only [retained,if_pos hq, LetterAction.action]
      rfl
    · simp only [retained,if_neg hq, mul_zero, Finset.sum_const_zero]
  · rw [other _ _ _ _ h]
    exact Finset.sum_eq_zero fun G _ => mul_eq_zero_of_right _ (other x P G Q h)

theorem four_calls (U : Matrix (Fin d) (Fin d) ℂ) (x : words k d) :
    decode (fun _ P => tensor k U (encode x P)) = tensor k U x := by
  simp only [action,restored]

theorem row_entry (T Q : SYT s) (i j : Fin k) (h : i.val + 1 = j.val)
    (hr : row (T.val.symm i) = row (T.val.symm j)) :
    generator s i j Q T = if Q = T then 1 else 0 := by
  have hij : i < j := by omega
  have hn : ¬ T.val.symm j ≤ T.val.symm i := by
    intro he
    have he' := T.property.monotone he
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he'
    exact hij.not_ge he'
  have hc : col (T.val.symm i) < col (T.val.symm j) :=
    lt_of_not_ge fun he => hn ⟨hr.ge,he⟩
  have hb : ¬ CanSwap T i j := fun hs => (canSwap_iff T h).mp hs ⟨hr.le,hc.le⟩
  have ha := ((blocked_axial T h hb).resolve_right fun e => hc.ne e.1).2
  rw [generator_blocked T h hb,ha,Int.cast_one]

theorem row_fixed (x : words k d) (P : SYT s) (i j : Fin k)
    (h : i.val + 1 = j.val)
    (hr : row (SchurCode.rowMajor s i) = row (SchurCode.rowMajor s j)) :
    slots (Equiv.swap i j) (encode x P) = encode x P := by
  apply (S k d).injective
  funext l
  rcases l with ⟨t,H,Q⟩
  change readBlock H (S k d (slots (Equiv.swap i j) (encode x P))) Q =
    S k d (encode x P) ⟨t,H,Q⟩
  rw [slot_action]
  change (∑ T, ((YoungForm.young k).rho t (Equiv.swap i j) Q T : ℂ) *
    S k d (encode x P) ⟨t,H,T⟩) = _
  rw [(YoungForm.young k).adjacent t i j h]
  by_cases ht : t = s
  · subst t
    rw [Finset.sum_eq_single (rowTableau s)]
    · rw [row_entry (rowTableau s) Q i j h hr, retained, if_pos rfl, retained]
      split <;> simp
    · intro T _ hn
      rw [retained, if_neg hn, mul_zero]
    · simp
  · rw [other _ _ _ _ ht]
    exact Finset.sum_eq_zero fun T _ => mul_eq_zero_of_right _ (other x P H T ht)

theorem block_inner (x y : words k d) (P : SYT s) :
    Coset.ip (encode x P) (encode y P) =
      ∑ G : SSYT s d, star (S k d x ⟨s,G,P⟩) * S k d y ⟨s,G,P⟩ := by
  rw [← Canonical.inner]
  change (∑ l : SchurLabel k d, star (S k d (encode x P) l) * S k d (encode y P) l) = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [Finset.sum_eq_single (rowTableau s)]
    · simp [retained]
    · intro Q _ hq
      rw [retained, if_neg hq, star_zero, zero_mul]
    · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases l with ⟨G,Q⟩
    rw [other x P G Q ht, star_zero, zero_mul]
  · simp

theorem isometry (x y : words k d) :
    ∑ s : Shape k, ∑ P : SYT s, Coset.ip (encode x P) (encode y P) = Coset.ip x y := by
  rw [← Canonical.inner x y]
  change _ = ∑ l : SchurLabel k d, star (S k d x l) * S k d y l
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun P _ => block_inner x y P

end FourierSchur.Bypass

end
end

-- Refinement Pad
section

/-!
# Lemma 3.1. The entire positive refinement vector under length padding

The padded word is the word used by the coset isometry. The refinement
correspondence includes all nonzero coordinates, even for k = 0 and k = n.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.RefinementPad
open Tableaux Finset

variable {k n d : ℕ} {s : Shape k} (hn : k ≤ n) (G : SSYT s d)

theorem pad_refinement (T : SYT s) (ht : Refines G T) :
    CosetPad.pad hn (letters G) ∘ (syt hn T).val = (ssyt hn G).val := by
  funext c
  apply Fin.ext
  obtain ⟨a,rfl⟩ | ⟨j,rfl⟩ := cases_cell hn c
  · rw [Function.comp_apply,syt_old,CosetPad.pad_at,ht,ssyt_old]
  · have h : k ≤ ((syt hn T).val (extra hn s j)).val := by rw [syt_extra]; omega
    rw [Function.comp_apply,CosetPad.pad_ge _ _ _ h,syt_extra,ssyt_extra]

theorem letters_eq : letters (ssyt hn G) = CosetPad.pad hn (letters G) := by
  have hm : Monotone (letters G) := Tuple.monotone_sort _
  apply FixedSpace.letters_eq (CosetPad.sorted hn ⟨letters G,hm⟩).property _
    (syt hn (standardize G))
  exact pad_refinement hn G _ (standardize_refines G)

theorem letters_val (i : Fin n) :
    (letters (ssyt hn G) i).val =
      if hi : i.val < k then (letters G ⟨i.val,hi⟩).val else d + i.val := by
  rw [letters_eq]
  split
  next hi => exact CosetPad.pad_lt _ _ _ hi
  next hi => exact CosetPad.pad_ge _ _ _ (le_of_not_gt hi)

theorem letters_old (i : Fin k) :
    (letters (ssyt hn G) (Fin.castLE hn i)).val = (letters G i).val := by
  rw [letters_eq,CosetPad.pad_at]

theorem letters_eq_iff (i j : Fin k) :
    letters (ssyt hn G) (Fin.castLE hn i) = letters (ssyt hn G) (Fin.castLE hn j) ↔
      letters G i = letters G j := by
  rw [← Fin.val_inj,letters_old,letters_old,Fin.val_inj]

theorem letters_singleton (i j : Fin n) (hi : k ≤ i.val)
    (he : letters (ssyt hn G) i = letters (ssyt hn G) j) : i = j := by
  have hv := congrArg Fin.val he
  rw [letters_val,letters_val,dif_neg hi.not_gt] at hv
  split at hv <;> omega

theorem refines_iff (T : SYT s) :
    Refines G T ↔ Refines (ssyt hn G) (syt hn T) := by
  constructor
  · intro ht c
    rw [letters_eq]
    exact congrFun (pad_refinement hn G T ht) c
  · intro ht c
    have h := congrArg Fin.val (ht (old hn c))
    rw [syt_old,letters_old,ssyt_old] at h
    exact Fin.ext h

theorem image (U : SYT (shape hn s)) (hu : Refines (ssyt hn G) U) :
    ∃ T : SYT s, syt hn T = U := by
  have hb (a : Cell s) : (U.val (old hn a)).val < k := by
    by_contra! hi
    have hh := congrArg Fin.val (hu (old hn a))
    rw [letters_val,dif_neg hi.not_gt,ssyt_old] at hh
    omega
  let f : Cell s → Fin k := fun c => ⟨(U.val (old hn c)).val,hb c⟩
  have hf : StrictMono f := by
    intro a c h
    have he : old hn a < old hn c := by
      rw [lt_iff_le_not_ge,old_order,old_order]
      exact lt_iff_le_not_ge.mp h
    exact U.property he
  have hi : Function.Injective f := by
    intro a b he
    have hv := congrArg Fin.val he
    change (U.val (old hn a)).val = (U.val (old hn b)).val at hv
    have hh : Sum.inl a = (Sum.inl b : Cell s ⊕ Fin (n-k)) :=
      (cells hn s).injective (U.val.injective (Fin.ext hv))
    exact Sum.inl.inj hh
  have hc : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,Fintype.card_congr (enumerate s)⟩
  let T : SYT s := ⟨Equiv.ofBijective f hc,hf⟩
  refine ⟨T,Subtype.ext (Equiv.ext fun c => ?_)⟩
  obtain ⟨a,rfl⟩ | ⟨j,rfl⟩ := cases_cell hn c
  · rw [syt_old]
    rfl
  · apply letters_singleton hn G
    · rw [syt_extra]
      omega
    rw [hu]
    apply Fin.ext
    rw [letters_val,syt_extra,dif_neg (by omega),ssyt_extra]

theorem refinement_equiv (U : SYT (shape hn s)) :
    Refines (ssyt hn G) U ↔ ∃ T : SYT s, Refines G T ∧ syt hn T = U := by
  constructor
  · intro hu
    obtain ⟨T,rfl⟩ := image hn G U hu
    exact ⟨T,(refines_iff hn G T).mpr hu,rfl⟩
  · rintro ⟨T,ht,rfl⟩
    exact (refines_iff hn G T).mp ht

variable {R : YoungSystem k} {R' : YoungSystem n}

theorem coeff (v : Positive R G) (w : Positive R' (ssyt hn G)) (T : SYT s) :
    w.coeff (syt hn T) = v.coeff T := by
  exact coeff_general hn v w (refines_iff hn G T) (letters_eq_iff hn G)
    (letters_singleton hn G) (axial_eq hn T)

theorem off (w : Positive R' (ssyt hn G)) (U : SYT (shape hn s))
    (hu : U ∉ Set.range (syt hn (s:=s))) : w.coeff U = 0 := by
  exact w.support U fun ht => hu (image hn G U ht)

theorem vector (v : Positive R G) (w : Positive R' (ssyt hn G))
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (F : SYT (shape hn s) → E) :
    (∑ U, w.coeff U • F U) = ∑ T, v.coeff T • F (syt hn T) := by
  symm
  apply Fintype.sum_of_injective (syt hn) (syt_injective hn s)
  · intro U hu
    rw [off hn G w _ hu,zero_smul]
  · intro T
    rw [coeff hn G v w]

end FourierSchur.RefinementPad

end
end

-- Grid Moments
section

/-! # Appendix E.1. Exact exponential moments and pointwise bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open MeasureTheory
open scoped Real
namespace FourierSchur.GridMoments
open FourierSchur.GridGaussian FourierSchur.GridDeficit FourierSchur.WaveDerivative
open FourierSchur.Shears

theorem real_half_moment :
    (∫ x : ℝ, Real.exp (x^2/2) * ‖gaussian x‖^2) = √2 := by
  have he (x : ℝ) : Real.exp (x^2/2) * ‖gaussian x‖^2 = ‖gaussian ((√2)⁻¹ • x)‖^2 := by
    rw [gaussian_norm_sq, gaussian_norm_sq, ← mul_div_assoc, ← Real.exp_add,
      smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    ring_nf
  simp_rw [he]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖gaussian x‖^2)
    (Real.sqrt_nonneg _), Module.finrank_self, pow_one, gaussian_norm_integral,
    smul_eq_mul, mul_one]

theorem scaled_occupation (u : ℕ) (z : ℂ) :
    Real.exp (‖z‖^2/2) * ‖occupation u z‖^2 =
      2^u * ‖occupation u ((√2)⁻¹ • z)‖^2 := by
  have hn : ‖(√2)⁻¹ • z‖^2 = ‖z‖^2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [occupation_norm_sq, occupation_norm_sq, pow_mul, pow_mul, hn, ← mul_div_assoc,
    ← mul_div_assoc, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
    show ‖z‖^2/2 + -‖z‖^2 = -(‖z‖^2/2) by ring, ← mul_assoc, ← mul_pow,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem complex_half_moment (u : ℕ) :
    (∫ z : ℂ, Real.exp (‖z‖^2/2) * ‖occupation u z‖^2) = 2^(u+1) := by
  simp_rw [scaled_occupation]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z => ‖occupation u z‖^2) (Real.sqrt_nonneg _), Complex.finrank_real_complex,
    Real.sq_sqrt (by norm_num), occupation_norm_integral, smul_eq_mul, mul_one, pow_succ]

theorem plane_half_moment (u : ℕ) :
    (∫ p : ℝ × ℝ, Real.exp ((p.1^2+p.2^2)/2) * ‖wave u p‖^2) = 2^(u+1) := by
  simp_rw [← complex_radius]
  exact ((Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun z => Real.exp (‖z‖^2/2) * ‖occupation u z‖^2)).trans (complex_half_moment u)

theorem gaussian_modulus (x : ℝ) : ‖gaussian x‖ ≤ 1 := by
  have hp : 1 ≤ √π := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ π by linarith [Real.two_le_pi])
  have hu : ‖gaussian x‖^2 ≤ 1 := by
    rw [gaussian_norm_sq, div_le_iff₀ (by positivity), one_mul]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))).trans hp
  nlinarith

theorem occupation_modulus (u : ℕ) (z : ℂ) : ‖occupation u z‖ ≤ 1 := by
  have ht := Real.pow_div_factorial_le_exp (‖z‖^2) (sq_nonneg _) u
  have hu : ‖occupation u z‖^2 ≤ 1 := by
    rw [occupation_norm_sq, pow_mul, mul_comm π, div_mul_eq_div_div]
    rw [div_le_iff₀ (by positivity), one_mul, mul_div_right_comm, Real.exp_neg]
    refine le_trans (mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (Real.exp_pos _).le)) ?_
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne']
    linarith [Real.two_le_pi]
  nlinarith

theorem gaussian_gradient (x : ℝ) : ‖-(x • gaussian x)‖ ≤ 2 := by
  have hp : 1 ≤ √π := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ π by linarith [Real.two_le_pi])
  have hr : reference x ≤ 1 := by
    rw [reference, div_le_iff₀ (by positivity), one_mul]
    exact (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])).trans hp
  rw [norm_neg]
  nlinarith [GaussianDeficit.moment_bound x]

theorem wave_gradient (u : ℕ) {v : ℂ} (hv : ‖v‖ = 1) (p : ℝ × ℝ) :
    ‖directional u v p‖ ≤ 2 * ((u:ℝ)+1) := by
  have hw (k : ℕ) : ‖wave k p‖^2 ≤ 1 := by
    simpa [wave] using pow_le_pow_left₀ (norm_nonneg _) (occupation_modulus k (Complex.mk p.1 p.2)) 2
  have ht := directional_pointwise u hv p
  rw [moment_identity] at ht
  have hb : ‖directional u v p‖^2 ≤ 2 * ((u:ℝ)*1 + ((u:ℝ)+1)*1) :=
    ht.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hw _) (by positivity))
        (mul_le_mul_of_nonneg_left (hw _) (by positivity))) (by norm_num))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact hb.trans (by nlinarith [sq_nonneg (u:ℝ), Nat.cast_nonneg (α:=ℝ) u])

end FourierSchur.GridMoments

end
end

-- Gaussian Preparation
section

/-! # E.1. Physical Gaussian preparation

We use the finite-rank polynomial approximation and compress it directly.
There is no postselection and there are no garbage wires. Both ascending
indices and signed residues are supported. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.GaussianPreparation
open FourierSchur.Model FourierSchur.MPS FourierSchur.MPSCoordinates
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridWindow
open FourierSchur.ExactThree (ket zeroBits)

def realCost (κ : ℕ) : ℕ := lineCost (2*κ) (122*(κ+3))

def occupationCost (κ u : ℕ) : ℕ := planeCost (2*κ) (122*(κ+u+3))

def realState (κ : ℕ) : Space (2*κ) :=
  line (2*κ) (lineSample (2^(2*κ)/2) (spacing (2^(2*κ))))

def occupationState (κ u : ℕ) : Space (2*κ+2*κ) :=
  plane (2*κ) (planeSample u (2^(2*κ)/2) (spacing (2^(2*κ))))

theorem gaussian_circuit (κ : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ), c.length ≤ realCost κ ∧
      ‖run c (ket (zeroBits (2*κ))) - realState κ‖ ≤ 5 * spacing (2^(2*κ)) := by
  let N := 2^(2*κ)
  let m := N/2
  let h := spacing N
  have hp : 0 < 2*κ := by omega
  obtain ⟨ht,h₁⟩ := GaussianDeficit.spacing_parameters κ hκ
  obtain ⟨P,hP,he⟩ := GridPolynomial.line_approximation N κ m (spacing_pos N) h₁
  have hd : P.natDegree ≤ 122*(κ+3) := hP.trans (by
    simpa using GridPolynomial.linear_degree κ 0)
  obtain ⟨c,hc,hce⟩ := approximate_line (2*κ) (122*(κ+3))
    (lower κ 0 m h) (upper κ 0 m h) hp P hd (lineSample m h) (tolerance_pos κ).le he
  refine ⟨c,hc,hce.trans ?_⟩
  have hl := GaussianDeficit.line_deficit (2*κ) hp
  change 2*tolerance κ + |1 - ‖realState κ‖| ≤ 5*h
  change |1 - ‖realState κ‖| ≤ 3*h at hl
  change tolerance κ ≤ h at ht
  linarith

/-- A final high-bit flip converts the output to the Fourier circuit's
signed representation. -/
theorem gaussian_signed (κ : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ), c.length ≤ realCost κ + 1 ∧
      ‖run c (ket (zeroBits (2*κ))) - BinaryQFT.encode (2*κ)
        (fun j => encode (spacing (2^(2*κ))) gaussian (signed j))‖ ≤
       5 * spacing (2^(2*κ)) := by
  obtain ⟨c,hc,he⟩ := gaussian_circuit κ hκ
  unfold realState at he
  have hpos : 0 < 2*κ := by omega
  generalize 2*κ = n at c he hpos ⊢
  cases n with
  | zero => omega
  | succ p =>
    obtain ⟨d,hd,hde⟩ := signed_line p (encode (spacing (2^(p+1))) gaussian)
    refine ⟨c ++ d,by rw [List.length_append]; exact Nat.add_le_add hc hd,?_⟩
    rw [run_append,← hde,← map_sub,LinearIsometryEquiv.norm_map,
      ← show lineSample (2^(p+1)/2) (spacing (2^(p+1))) =
        (fun i : ℕ => encode (spacing (2^(p+1))) gaussian ((i:ℤ) - ((2^(p+1)/2:ℕ):ℤ)))
        from funext (GaussianDeficit.lineSample_eq _ _)]
    exact he

theorem occupation_circuit (κ u : ℕ) (hκ : 2 ≤ κ) :
    ∃ c : Circuit (2*κ+2*κ), c.length ≤ occupationCost κ u ∧
      ‖run c (ket (zeroBits (2*κ+2*κ))) - occupationState κ u‖ ≤
        2 * tolerance κ + |1 - ‖occupationState κ u‖| := by
  let N := 2^(2*κ)
  let m := N/2
  let h := spacing N
  have hp : 0 < 2*κ := by omega
  obtain ⟨P,hP,hQ,he⟩ := GridPolynomial.plane_approximation N κ u m
    (spacing_pos N) (GaussianDeficit.spacing_parameters κ hκ).2
  have hd := GridPolynomial.linear_degree κ u
  exact approximate_plane (2*κ) (122*(κ+u+3)) (lower κ u m h) (upper κ u m h) hp P
    (hP.trans hd) (fun i => (hQ i).trans hd) (planeSample u m h) (tolerance_pos κ).le he

end FourierSchur.GaussianPreparation

end
end

-- MPS Control
section

/-! # Appendix E.1. Retaining an occupation register

The control occupies the high wires. We prove the estimate on the
entire input space of coherent control amplitudes. A spectator register
may remain entangled with that input. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MPSControl
open FourierSchur.Model FourierSchur.Control FourierSchur.MPSCoordinates
open FourierSchur.ExactThree (ket ket_norm zeroBits)
open FourierSchur.MPS
open Polynomial

variable {n a m r K : ℕ}

/-- The control wires remain in the same position after the preparation. -/
def loaded (v : Bits a → Space n) (α : Space a) : Space (n+a) :=
  (split (flat n a)).symm (WithLp.toLp 2 (fun i => α i • v i))

def start (n : ℕ) (α : Space a) : Space (n+a) :=
  loaded (fun _ => ket (zeroBits n)) α

theorem loaded_at (v : Bits a → Space n) (α : Space a) (i : Bits a) :
    split (flat n a) (loaded v α) i = α i • v i := by
  rw [loaded, LinearIsometryEquiv.apply_symm_apply]

theorem start_norm (n : ℕ) (α : Space a) : ‖start n α‖ = ‖α‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (split (flat n a)).norm_map,PiLp.norm_sq_eq_of_L2,EuclideanSpace.norm_sq_eq]
  simp only [start,loaded_at,norm_smul,ket_norm,mul_one]

theorem loaded_error (v w : Bits a → Space n) (α : Space a) :
    ‖loaded v α - loaded w α‖^2 = ∑ i, ‖α i‖^2 * ‖v i - w i‖^2 := by
  rw [← (split (flat n a)).norm_map,map_sub,PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply,loaded_at,← smul_sub,norm_smul,mul_pow]

theorem loaded_bound (v w : Bits a → Space n) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i, ‖v i - w i‖ ≤ δ) (α : Space a) :
    ‖loaded v α - loaded w α‖ ≤ δ*‖α‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [loaded_error,mul_comm δ,mul_pow,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (he i) 2) (sq_nonneg _)

theorem controlled_action (c : Bits a → Circuit n) (d : Circuit (n+a))
    (hd : run d = multiplex (flat n a) (fun i => run (c i))) (α : Space a) :
    run d (start n α) = loaded (fun i => run (c i) (ket (zeroBits n))) α := by
  apply (split (flat n a)).injective
  apply PiLp.ext
  intro i
  rw [hd,multiplex_block,start,loaded_at,loaded_at,map_smul]

theorem controlled (v : Bits a → Space n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i, ∃ c : Circuit n, c.length ≤ K ∧ ‖run c (ket (zeroBits n)) - v i‖ ≤ δ) :
    ∃ d : Circuit (n+a), d.length ≤ 2^a * (18*(a+2)^4*K) ∧
      ∀ α : Space a, ‖run d (start n α) - loaded v α‖ ≤ δ * ‖α‖ := by
  choose c hlen he using hc
  obtain ⟨d,hd,hu⟩ := MultiplexLinear.compile c hlen
  refine ⟨d,hd,?_⟩
  intro α
  rw [controlled_action c d hu]
  exact loaded_bound _ _ hδ he _

/-- The same error on an arbitrary reference register, with no gate charge. -/
theorem with_reference (e : Layout m (n+a) r) (v : Bits a → Space n)
    (d : Circuit (n+a)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ α, ‖run d (start n α) - loaded v α‖ ≤ δ * ‖α‖)
    (α : Blocks a r) :
    ‖run (place e d) ((split e).symm (WithLp.toLp 2 (fun j => start n (α j)))) -
      (split e).symm (WithLp.toLp 2 (fun j => loaded v (α j)))‖ ≤ δ * ‖α‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← (split e).norm_map,map_sub,PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [PiLp.sub_apply,place_run,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hd _) _

theorem coherent_polynomial (p d : ℕ) (hp : 0 < p) (l u : Bits a → ℕ)
    (P : Bits a → (ℂ[X])[X]) (hP : ∀ i, (P i).natDegree ≤ d)
    (hQ : ∀ i j, ((P i).coeff j).natDegree ≤ d)
    (hne : ∀ i, plane p (planePoly (l i) (u i) (P i)) ≠ 0) :
    ∃ c : Circuit (p+p+a), c.length ≤ 2^a * (18*(a+2)^4*planeCost p d) ∧
      ∀ α : Space a, run c (start (p+p) α) =
        loaded (fun i => ‖plane p (planePoly (l i) (u i) (P i))‖⁻¹ •
          plane p (planePoly (l i) (u i) (P i))) α := by
  choose c hlen hprep using fun i => prepare_plane p d (l i) (u i) hp (P i) (hP i) (hQ i) (hne i)
  obtain ⟨t,ht,he⟩ := MultiplexLinear.compile c hlen
  refine ⟨t,ht,?_⟩
  intro α
  rw [controlled_action c t he]
  simp only [hprep]

end FourierSchur.MPSControl

end
end

-- Grid Seed Mass
section

/-! # G.3. A coefficient bound charged by the unscaled seed word -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower DuhamelComparison PowerSeries Finset

variable {ι : Type*}

theorem word_mass (v : Word ι) (D : ℝ) (hd : 0 < D) (hv : 8*charge id v ≤ D)
    (n : ℕ) : mass (coeff n (series v)) ≤ D^n := by
  by_cases hz : n = 0
  · rw [hz,coeff_zero_eq_constantCoeff_apply,constant_series,mass_one,pow_zero]
  have h₀ : 0 ≤ D⁻¹ := by positivity
  have hg : charge id v * D⁻¹ ≤ 1/8 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hd (by norm_num)]
    linarith
  have h := near_series (L := n) (by omega) h₀ v hg
  have h1 : (D⁻¹)^n * mass (coeff n (1-series v)) ≤ weight n D⁻¹ (1-series v) := by
    apply single_le_sum (f := fun k => (D⁻¹)^k * mass (coeff k (1-series v))) _
      (mem_range.mpr (Nat.lt_succ_self n))
    exact fun k _ => mul_nonneg (by positivity) (mass_nonneg _)
  rw [map_sub,coeff_one,if_neg hz,zero_sub,mass_neg,inv_pow] at h1
  have hh := h1.trans (h.trans (by linarith : 4 * (charge id v * D⁻¹) ≤ 1))
  rwa [inv_mul_le_iff₀ (by positivity),mul_one] at hh

theorem charge_flip (v : Word ι) : charge id v.reverse = charge id v := by
  simp [charge]

end FourierSchur.GridSeed

end
end

-- Duhamel Linear
section

/-! # Lemma G.4 for the time-dependent linear generator
Use the joint first variation to approximate the real trajectory at
amplitude s and the formal trajectory at amplitude one, then remove
the auxiliary approximation by an arbitrary precision argument.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelLinear

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelPower
open FourierSchur.DuhamelRemainder FourierSchur.DuhamelClosure FourierSchur.FreeWords
open FourierSchur.DuhamelTangent FourierSchur.DuhamelApprox FourierSchur.DuhamelComparison
open Set

variable {ι E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedRing R] [NormedAlgebra ℂ R] [NormOneClass R]
variable {L : ℕ} {ρ B W M K s A Z r : ℝ}
variable (T : Series ι →ₐ[ℂ] R) {Y : ι → End E} (F : Flow Y)

theorem joint_approximation (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : ℝ → Word ι) (hB : 0 ≤ B)
    (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ B)
    (y : ℝ → E) (f : ℝ → R) (h₀ : f 0 = 1)
    (cy : ContinuousOn y (Icc 0 1)) (cf : ContinuousOn f (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (w t) (y t)) t)
    (hf : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt f (T (linear generator (w t)) * f t) t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : Word ι, charge id a ≤ B+3 ∧
      ‖evolve F a s (y 0) - y 1‖ < ε ∧ ‖T (series a) - f 1‖ < ε := by
  let C := B*ρ+1
  let z (t : ℝ) := (y t,f t)
  have hs : Steps (joint T F s) z B C :=
    tangent_steps T F s hL hρ hT z w hB hw (fun t ht => (hy t ht).prodMk (hf t ht))
  have hc : 0 ≤ C := by unfold C; positivity
  let e := min ε 1 / (Real.exp ((C+2)*1)+1)
  have he : 0 < e := by unfold e; positivity
  have heq : e * Real.exp ((C+2)*1)+e = min ε 1 := by
    calc
      _ = e * (Real.exp ((C+2)*1)+1) := by ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨a,ha,h⟩ := concatenate (joint T F s) z hc (joint_append T F s)
    (by simp [joint, evolve, series]) (cy.prodMk cf) hs he 1 (by simp) e he
  rw [heq] at h
  have he1 : e ≤ 1 := by
    nlinarith [min_le_right ε (1:ℝ), mul_pos he (Real.exp_pos ((C+2)*1))]
  have hj := h.trans_le (min_le_left ε 1)
  simp only [joint,z,h₀,mul_one,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_lt_iff] at hj
  exact ⟨a,by linarith,hj⟩

/-- The ideal physical and formal paths satisfy the same nonautonomous
equation at amplitudes s and one respectively. The real coefficient
list w t is expressed as pairs of generator labels and coefficients. -/
theorem linear_transfer (hL : 1 ≤ L) (hW : 0 ≤ W) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : M ≤ K*ρ) (hs : |s| * K ≤ r) (hr : r*L ≤ 1)
    (hz : 2*W*(20+1) ≤ Real.exp (Z*L)) (hA : r ≤ Real.exp (-A-Z))
    (a : Word ι) (hc : charge id a * M ≤ K)
    (hT : ∀ f, ‖T f‖ = weight L ρ f)
    (w : ℝ → Word ι) (hB : 0 ≤ B)
    (hw : ∀ t ∈ Ico (0:ℝ) 1, charge id (w t) ≤ B)
    (hκ : (B+3)*M ≤ K) (hσ : (B+3)*ρ ≤ 1/8)
    (y : ℝ → E) (f : ℝ → R) (h₀ : f 0 = 1)
    (cy : ContinuousOn y (Icc 0 1)) (cf : ContinuousOn f (Icc 0 1))
    (hy : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt y (s • linear Y (w t) (y t)) t)
    (hf : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt f (T (linear generator (w t)) * f t) t)
    (hr' : 0 < r) (hrL : r^L ≤ 1/4)
    (he : ‖T (series a) - f 1‖ ≤ r^L/2)
    (hv : ‖y 0‖ = 1) (h : Uniform Y L W M) :
    ‖evolve F a s (y 0) - y 1‖ ≤ Real.exp (-A*L) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv',hp,hp'⟩ := joint_approximation T F hL hρ.le hT w hB hw y f h₀
    cy cf hy hf (min ε (r^L/2)) (by positivity)
  have hm' : weight L ρ (series a - series v) ≤ r^L := by
    rw [← hT, map_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f 1) _).trans ?_
    rw [norm_sub_rev (f 1)]
    exact (add_le_add he (hp'.le.trans (min_le_right _ _))).trans (by linarith)
  have hc' := (mul_le_mul_of_nonneg_right hv' hM).trans hκ
  have hb' := (mul_le_mul_of_nonneg_right hv' hρ.le).trans hσ
  exact (norm_sub_le_norm_sub_add_norm_sub _ (evolve F v s (y 0)) _).trans
    (add_le_add (DuhamelComparison.compare F hL hW hM hK hρ hm hs hr hz hA
      a v hc hc' hb' (hm'.trans hrL) hm' (y 0) hv h) (hp.le.trans (min_le_left _ _)))

end FourierSchur.DuhamelLinear

end
end

-- Free Words Schedule
section

/-!
# Appendix G. The scheduled pulse word acts by the signed grid product

The schedule is in left-to-right multiplication order. The Duhamel
derivative uses chronological lists. Reversing the list once converts
between the two conventions, without changing the unscaled durations.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open PowerSeries Pulse DuhamelJet DuhamelPower DuhamelSeries

variable {ι : Type*} {L : ℕ}

theorem slope_commute (i : ι) (b : ℝ) :
    DuhamelSeries.slope i b * pulseSeries i b = pulseSeries i b * DuhamelSeries.slope i b := by
  rw [DuhamelSeries.slope, smul_mul_assoc, mul_smul_comm, ← mul_assoc _ X, ← X_mul, mul_assoc, mul_assoc]
  congr 2
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul, coeff_mul_C, pulseSeries, coeff_mk, mul_smul_comm, smul_mul_assoc,
    ← pow_succ, ← pow_succ']

theorem pulse_inverse (i : ι) (b : ℝ) : pulseSeries i b * pulseSeries i (-b) = 1 := by
  have hz : DuhamelSeries.slope i (0 : ℝ) = 0 := by simp [DuhamelSeries.slope]
  have hn : DuhamelSeries.slope i (-b) = -DuhamelSeries.slope i b := by simp [DuhamelSeries.slope]
  apply DuhamelSeries.unique i 0
  · rw [degree_mul, degree_pulse, degree_pulse, hn, slope_commute, mul_assoc,
      neg_mul, mul_neg, add_neg_cancel, hz, zero_mul]
  · rw [← map_one (C : Poly ι →+* Series ι), degree_C, hz, zero_mul]
  · rw [map_mul, map_one, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
    simp [pulseSeries, factor]

def pulseUnit (L : ℕ) (i : ι) (b : ℝ) : (Jet ι L)ˣ where
  val := cut L (pulseSeries i b)
  inv := cut L (pulseSeries i (-b))
  val_inv := by rw [← map_mul, pulse_inverse, map_one]
  inv_val := by
    have h := pulse_inverse i (-b)
    rw [neg_neg] at h
    rw [← map_mul, h, map_one]

theorem pulseUnit_neg (i : ι) (b : ℝ) : pulseUnit L i (-b) = (pulseUnit L i b)⁻¹ := by
  exact Units.ext rfl

theorem series_last (w : Word ι) (i : ι) (b : ℝ) :
    series (w ++ [(i,b)]) = pulseSeries i b * series w := by
  induction w with
  | nil => simp [series]
  | cons p w ih =>
    obtain ⟨j,c⟩ := p
    rw [List.cons_append, series, ih, series, mul_assoc]

theorem run_cut (L : ℕ) (v : Word ι) :
    (↑(run (pulseUnit L) v) : Jet ι L) = cut L (series v.reverse) := by
  induction v with
  | nil => simp [run, series]
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    rw [List.reverse_cons, series_last, map_mul, ← ih]
    simp [run, pulseUnit]

theorem run_range {G : Type*} [Group G] (U : ι → ℝ → G) (f : ℕ → Word ι) (n : ℕ) :
    run U ((List.range n).flatMap f) = ordered (fun i => run U (f i)) n := by
  induction n with
  | zero => simp [run, ordered]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, run_append, ih, ordered_add _ n 1, ordered, ordered]
    simp

abbrev Seed (ι : Type*) := ℝ → ℝ → ℝ → ℝ → Word ι

def table (S : Seed ι) (L k : ℕ) (ν z e : ℝ) : SeedTable ι L :=
  fun i m =>
    let w := scale L (i+1) z
    let x := 1/(1+ν) + w
    let b := ν/(1+ν)
    let h := w^k
    run (pulseUnit L) (S (max (-1) (e - (m+1:ℝ)*h*x)) (ν*e - (m+1:ℝ)*h*b) x w)

theorem run_gridWord (S : Seed ι) (L k : ℕ) (ν z e : ℝ) (i : ℕ) :
    run (pulseUnit L) (gridWord S (steps L k z) k ν e (scale L (i+1) z)) =
      loop k z (table S L k ν z e) i := by
  unfold gridWord
  exact run_range _ _ _

theorem run_ratioWord (S : Seed ι) (L k : ℕ) (ν z : ℝ) (i : ℕ) :
    run (pulseUnit L) (ratioWord S (steps L k z) k ν (scale L (i+1) z)) =
      gridUnit k z (table S L k ν z 1) (table S L k ν z 0) i := by
  rw [ratioWord, run_append, run_reverse _ pulseUnit_neg, run_gridWord, run_gridWord]
  rfl

theorem pulseWord_series (S : Seed ι) (L k : ℕ) (ν z : ℝ) :
    cut L (series (pulseWord S L k ν z).reverse) =
      gridProduct k z (table S L k ν z 1) (table S L k ν z 0) := by
  rw [← run_cut, pulseWord, run_range, ordered_val]
  unfold gridProduct signedGrid
  congr 1
  funext i
  dsimp only
  split
  · rw [run_reverse _ pulseUnit_neg, run_ratioWord]
  · rw [run_ratioWord]

end FourierSchur.FreeWords

end
end

-- Grid Cutoff Signal
section

/-! # Appendix G. Global Fourier modes for locally specified coefficients -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridCutoff
open GridSymbol Set
variable {L n : ℕ} {P : ℝ} {a : ℤ → ℝ → ℂ} {c : ℝ → ℝ → ℝ}

def signal (a : ℤ → ℝ → ℂ) (t θ : ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m t).re

theorem signal_eq {t θ : ℝ}
    (h : (∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m t).im = 0) :
    (signal a t θ : ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m t := by
  exact Complex.ext rfl h.symm

theorem signal_agrees {s : Set ℝ} {b : ℤ → ℝ → ℂ}
    (hc : ∀ x ∈ s, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x)
    (hb : ∀ m, EqOn (b m) (a m) s) : EqOn (signal b) c s := by
  intro x hx
  funext θ
  unfold signal
  simp only [fun m => hb m hx,← hc x hx θ,Complex.ofReal_re]

theorem signal_extend (hP : 0 < P)
    (hf : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ContDiffOn ℝ (4*L:ℕ) (a m) (Icc 0 1))
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x) :
    let b := fun m => globalExt L P (a m)
    EqOn (signal b) c (Icc 0 1) ∧
    ∀ t θ, (signal b t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * b m t :=
  ⟨signal_agrees hc (fun m => global_eq L P (a m)),
    fun t θ => signal_eq (modes_real hP hf hc t θ)⟩

theorem signal_rep
    (hf : ∀ m ∈ Finset.Icc (-1:ℤ) 1, ContDiffOn ℝ n (a m) (Icc (-1) 1))
    (hc : ∀ x ∈ Icc (-1:ℝ) 1, ∀ θ, (c x θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * a m x) :
    let b := fun m => GridSeed.globalRep n (a m)
    EqOn (signal b) c (Icc (-1) 1) ∧
    ∀ t θ, (signal b t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * b m t :=
  ⟨signal_agrees hc (fun m => GridSeed.global_eq n (a m)),
    fun t θ => signal_eq (modes_real_rep hf hc t θ)⟩

end FourierSchur.GridCutoff

end
end
