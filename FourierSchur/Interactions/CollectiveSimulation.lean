import FourierSchur.ExteriorPowers.ExteriorDualWoven
import FourierSchur.Hecke.BasisChange
import FourierSchur.ExteriorPowers.ExteriorTintClock
import FourierSchur.ExteriorPowers.ExteriorDualRow
import FourierSchur.ExteriorPowers.ExteriorFieldGroupsStandard
import FourierSchur.Recursion.RecursionNodeBatch
import Mathlib.Analysis.Complex.ExponentialBounds
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.PulseGeneration.RouteInsertRateDense
import FourierSchur.AlphabetCircuits.FanRequest

-- Exterior Mask Relative
section

/-! Applying the uniform retained-time bound to any magnitude and either polarity. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth native_norm)
open PulseSlot.Variable.Physical.Digit.Unified (RealAction)
open PulseCompact (defect)
open ElementaryFixed (quant)
universe u

theorem relative {F : Model.Circuit n} {ε : ℝ} (h : RealAction.{u} F p K b D ε) :
    ∃ w : nativeWidth p K b ≤ n, ∀ (v : Sections p K b) (T : Controls p K → ℝ),
      Supported D v → (∀ c, v c ≠ 0 → |T c| ≤ 1 ∧ quant p (T c) = c.1) →
      ‖defect F w (nativeState v) (nativeState (pulse D T v))‖ ≤ ε * ‖nativeState v‖ := by
  obtain ⟨w,h⟩ := h
  refine ⟨w,?_⟩
  intro v T hv ht
  by_cases hz : nativeState v = 0
  · have hy : nativeState (pulse D T v) = 0 := norm_eq_zero.mp (by
      rw [native_norm,state_pulse,← native_norm,hz,norm_zero])
    simp [hz,hy,defect]
  let a := (‖nativeState v‖ : ℂ)⁻¹
  have ha : ‖a‖ = ‖nativeState v‖⁻¹ := by simp [a]
  have hn : ‖nativeState (a • v)‖ = 1 := by
    rw [native_scale,norm_smul,ha,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hh := (h PUnit.{u+1} (fun _ => a • v) (fun _ => T) (fun _ => supported_scale a v hv)
    (fun _ c hc => ht c (fun e => hc (by rw [Pi.smul_apply,e,smul_zero]))) (by simp [hn])).1.2
  rw [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] at hh
  simp only [pulse_scale,native_scale,defect,map_smul,← smul_sub,norm_smul,ha] at hh
  rw [mul_comm ε]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hz)).mp hh

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Charged
section

/-! Binary generation and gate accounting of the reflected word step. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

variable {B R W P N : ℕ → ℕ}

theorem chain_uniform {M : ℕ → ℕ} {U : ∀ z, Circuit (W z)}
    (hm : Fast M) (hw : Fast W) (hu : Uniform parameters W U)
    (hl : ∀ z, 0 < (U z).length) :
    Uniform parameters W (fun z => chain (M z) (U z)) := by
  refine uniform_range (fun z _ => U z) hw hm ?_
    (SmallUniform.uniform_reindex hu TMPair.unpair.fst)
  intro z
  change M z ≤ (chain (M z) (U z)).length
  rw [chain_length]
  exact Nat.le_mul_of_pos_right _ (hl z)

theorem step_print {U : ∀ z, Circuit (2*P z+4+N z+W z)}
    (hb : Fast B) (hr : Fast R) (hp : Fast P) (hn : Fast N) (hw : Fast W)
    (hnp : ∀ z, 0 < N z) (hu : Uniform parameters _ U) (hl : ∀ z, 0 < (U z).length) :
    let V := fun z => stepCircuit (P z) (N z) (divisions (B z) (R z)) (W z) (U z)
    Uniform parameters _ V ∧ Uniform parameters _ (fun z => dagger (V z)) ∧
      ∀ z, (V z).length = divisions (B z) (R z)*(U z).length+N z*(P z+3) := by
  have hc := fadd (fadd (fmul (fast_const 2) hp) (fast_const 4)) hn
  have he := TMAdjoint.uniform_append
    (chain_uniform (divisions_fast hb hr) (fadd hc hw) hu hl)
    (flat_uniform hc hw (flags_uniform hp hn hnp))
  exact ⟨he,TMAdjoint.uniform_dagger he,fun z => step_length _ _ _ _ _⟩

end FourierSchur.ExteriorDual

end
end

-- Exterior Join Words
section

/-! The ordinary short register and the prefix-masked physical input of an H⁺ call.
Clock bits are copied coherently, once for the pulse and once for its scalar correction. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open SmallValid (bits)
open SmallUniform
open ExteriorMask (ctrl mask double)
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields field_read mask_read)
variable {v : ℕ → Bool} {X Y : DataBank} {z a m : ℕ}

abbrev timeBits (p : ℕ) := 2*p+4
abbrev headBits (p K : ℕ) := timeBits p+K
abbrev title (p K : ℕ) := timeBits p+(1+(K+K)*1)
abbrev short (p k l j : ℕ) := timeBits p+k*bits j+l*bits j
abbrev wide (p K b : ℕ) := headBits p K+nativeWidth p K b

def raw (q : W p) (u : Word k j) (w : Word l j) : Bits (short p k l j) :=
  join (join (code q) (code (digitInput u))) (code (digitInput w))

def active (K : ℕ) (hb : 0<b) (q : W p) (u : Word k b) (w : Word l b) :=
  join (join (code q) (mask K k)) (nativeCode (ctrl K k l q) (double K hb u w))

def castWord (h : j ≤ b) (w : Word l j) : Word l b := fun i => Fin.castLE h (w i)
def toCall (K : ℕ) (hb : 0<b) (h : j ≤ b) (q : W p) (u : Word k j) (w : Word l j) :=
  active K hb q (castWord h u) (castWord h w)

theorem fields_as_packed (w : Word (K+K) b) :
    fields (K:=K) w = code (digitInput w) := by
  funext i
  obtain ⟨⟨i,t⟩,rfl⟩ := (finProdFinEquiv : Fin (K+K) × Fin (bits b) ≃ _).surjective i
  exact (congrFun (field_read w i) t).trans (SchurCode.pack_bit (fun i => code (w i)) i t).symm

theorem mask_at (q : W p) (i : Fin ((K+K)*1)) :
    masksAt (ctrl K k l q) i =
      if i.val < K then decide (i.val < k) else decide (i.val-K < l) := by
  obtain ⟨⟨a,t⟩,rfl⟩ := (finProdFinEquiv : Fin (K+K) × Fin 1 ≃ _).surjective i
  have h := congrFun (mask_read (ctrl K k l q) a) t
  change masksAt (ctrl K k l q) (finProdFinEquiv (a,t)) = join (mask K k) (mask K l) a at h
  rw [h,show (finProdFinEquiv (a,t)).val = a.val by
    change t.val+1*a.val = a.val;omega]
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin K ⊕ Fin K ≃ _).surjective a
  cases i with
  | inl i =>
    change join _ _ (NandCompiler.left K K i) = if i.val < K then _ else _
    rw [NandCompiler.join_left,if_pos i.isLt]
    rfl
  | inr i =>
    change join _ _ (NandCompiler.right K K i) =
      if K+i.val < K then _ else decide (K+i.val-K < l)
    rw [NandCompiler.join_right,if_neg (by omega),Nat.add_sub_cancel_left]
    rfl

def liftBank (z k j a : ℕ) : DataBank := fun i t =>
  if i < k ∧ t < bits j then wordAt a (bits j) i t else z

theorem lift_before (ha : a+k*bits j ≤ z) :
    Available (z+2) K (bits b) (liftBank z k j a) := by
  intro i hi t ht
  unfold liftBank
  split
  · rename_i h
    exact (wordAt_before a k (bits j) i h.1 t h.2).trans_le (ha.trans (Nat.le_add_right ..))
  omega

theorem lift_read (K : ℕ) (hb : 0<b) (h : j ≤ b) {w : Word k j}
    (hx : AtBits v a (code (digitInput w))) (hz : FixedPair v z) :
    storesLetters v (liftBank z k j a) (ExteriorMask.extend K hb (castWord h w)) := by
  intro i t ht
  unfold liftBank ExteriorMask.extend
  by_cases hi : i.val < k
  · rw [dif_pos hi]
    by_cases he : t < bits j
    · rw [if_pos ⟨hi,he⟩]
      exact digitLetters_read hx ⟨i.val,hi⟩ t he
    rw [if_neg (by tauto),hz.1]
    exact (Nat.testBit_eq_false_of_lt (show (w ⟨i.val,hi⟩).val < 2^t from
      (w _).isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt he))))).symm
  rw [dif_neg hi,if_neg (by tauto),hz.1]
  simp

def pairBank (z p k l K j : ℕ) : DataBank := fun i =>
  if i < K then liftBank z k j (0+timeBits p) i
  else liftBank z l j (0+(timeBits p+k*bits j)) (i-K)

theorem pair_before (p k l K j b : ℕ) :
    Available (short p k l j+2) (K+K) (bits b) (pairBank (short p k l j) p k l K j) := by
  intro i hi
  unfold pairBank
  split
  · rename_i h
    exact lift_before (K:=K) (by unfold short;omega) _ h
  exact lift_before (K:=K) (by unfold short;omega) _ (by omega)

theorem pair_read (K : ℕ) (hb : 0<b) (h : j ≤ b) {u : Word k j} {w : Word l j}
    (hu : AtBits v (0+timeBits p) (code (digitInput u)))
    (hw : AtBits v (0+(timeBits p+k*bits j)) (code (digitInput w))) (hz : FixedPair v z) :
    storesLetters v (pairBank z p k l K j) (double K hb (castWord h u) (castWord h w)) := by
  intro i
  unfold pairBank double
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left,Fin.val_castAdd,if_pos i.isLt]
    exact lift_read K hb h hu hz i
  | right i =>
    rw [Fin.append_right,Fin.val_natAdd,if_neg (by omega),Nat.add_sub_cancel_left]
    exact lift_read K hb h hw hz i

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Rate
section

/-! Appendix I.2. The input pairs an alphabet with an integer reciprocal
accuracy. The logarithmic fixed-point field represents the retained time.
There is no efficiency assumption on reading or predicting auxiliary size. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete

def precision (a q : ℕ) := 16*Nat.clog 2 (max a q)

def Hypothesis (p : ℝ) : Prop :=
  ∃ (w : ℕ → ℕ) (D : ∀ x, Circuit (w x)) (C : ℝ) (d : ℕ), 0 < C ∧
    Generation.Uniform parameters w D ∧
    ∀ a q : ℕ, 2 ≤ a → 3 ≤ q →
      let U := D (Nat.pair a q)
      (U.length:ℝ) ≤ (a:ℝ)^p * (C * Real.log ((a:ℝ)*q)^d) ∧
      SwapAction U (precision a q) (a^2) a (1/(q:ℝ))

def price (p C : ℝ) (d a t : ℕ) : ℝ := (a:ℝ)^p * (C*(t:ℝ)^d)

def rate (C : ℝ) (d : ℕ) := C*4^d+2

theorem rate_pos (hC : 0 < C) (d : ℕ) : 0 < rate C d := by
  unfold rate
  positivity

theorem clock_bound (t : ℕ) : Real.exp t ≤ (2:ℝ)^(2*t) := by
  rw [pow_mul,← mul_one (t:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem log_bound (ha : 2 ≤ a) (hu : (a:ℝ) ≤ (2:ℝ)^(2*t)) :
    0 ≤ Real.log ((a:ℝ)*2^(2*t)) ∧ Real.log ((a:ℝ)*2^(2*t)) ≤ 4*t := by
  have hx : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hq : (2:ℝ) ≤ (2:ℝ)^(2*t) := hx.trans hu
  refine ⟨Real.log_nonneg (by nlinarith),?_⟩
  have hx0 : 0 < (a:ℝ) := by linarith
  have hb := Real.log_le_log (by positivity : 0 < (a:ℝ)*2^(2*t))
    (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (2:ℝ)^(2*t)))
  refine hb.trans ?_
  rw [← pow_add,Real.log_pow]
  push_cast
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem price_bound (hp : 2 ≤ p) (hC : 0 < C) (ha : 2 ≤ a) (ht : 1 ≤ t)
    (hu : (a:ℝ) ≤ (2:ℝ)^(2*t)) :
    (a:ℝ)^p * (C * Real.log ((a:ℝ)*2^(2*t))^d) + 2*t ≤ price p (rate C d) (d+1) a t := by
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h2 : 1 ≤ (a:ℝ)^p := Real.one_le_rpow
    (by exact_mod_cast (by omega : 1 ≤ a)) (by linarith)
  obtain ⟨he,hl⟩ := log_bound ha hu
  have h3 : (t:ℝ)^d ≤ (t:ℝ)^(d+1) := pow_le_pow_right₀ h1 (Nat.le_succ d)
  have h4 : (t:ℝ) ≤ (t:ℝ)^(d+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ d+1 by omega)
  have h5 : Real.log ((a:ℝ)*2^(2*t))^d ≤ 4^d * (t:ℝ)^(d+1) :=
    (pow_le_pow_left₀ he hl _).trans (by rw [mul_pow]; gcongr)
  unfold price rate
  rw [add_mul,mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hC.le) (by positivity)
  · exact (mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_left (by positivity) h2)

end FourierSchur.MainSwap

end
end

-- Exterior Mask Swap
section

/-! Each implementation supplied by Proposition 7.1 acts as the swap call of Appendix I. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit.Unified (RealAction)
universe u

theorem real_swap {F : Model.Circuit n} {ε : ℝ} (h : RealAction.{u} F p K b b ε) :
    ExteriorJoin.SwapAction F p K b ε := by
  obtain ⟨w,he⟩ := relative h
  exact ⟨w,fun v t hv hq ht => he v (fun _ => t) hv (fun c hc => ⟨ht,(hq c hc).2⟩)⟩

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Bridge
section

/-! Actual raw binary registers for Appendix I.1.  Each local discrepancy
is measured on the promised ideal input at that step. No assertion that
an approximate output remains in the promised subspace is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

open OriginalAlphabet.VacuumGrid (Words rawBits)
open ElementaryFixed (quant)
variable {b D M : ℕ}

def rawState (k r b M : ℕ) :
    HaarPair.Joint k (r*r) b →ₗᵢ[ℂ] Space (rawBits k (r*r) b + M) :=
  (clean _ M).comp (PulseGrid.wordRegister (Words k (r*r) b))

def clock (A a : ℝ) (L : ℕ) (t : ℝ) := code (quant (QueryPrecision.bits (A+a) L) t)

def ideal (v : HaarPair.Space k (r*r) b b) (t : ℝ) (j : ℕ) :=
  (singleCall k (r*r) b (duration b r t))^[j] v

theorem ideal_norm (v : HaarPair.Space k (r*r) b b) (t : ℝ) (j : ℕ) :
    ‖ideal v t j‖ = ‖v‖ := by
  rw [ideal,call_add,evolution_norm]

theorem ideal_succ (v : HaarPair.Space k (r*r) b b) (t : ℝ) (j : ℕ) :
    ideal v t (j+1) = evolution k (r*r) b b false (duration b r t) (ideal v t j) := by
  rw [ideal,Function.iterate_succ_apply']
  rfl

abbrev stepWidth (p n k r b M : ℕ) := 2*p+4+n+(rawBits k (r*r) b + M)

def physicalPath (v : HaarPair.Space k (r*r) b b) (M : ℕ)
    (q : Bits (2*p+4)) (x : Bits n) (t : ℝ) (j : ℕ) : Space (stepWidth p n k r b M) :=
  attach q x (rawState k r b M (ideal v t j).val)

theorem binary_error (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (A a : ℝ) (L : ℕ)
    (hn : (n:ℝ) ≤ Real.exp (a*L)) (x : Bits n) (hx : occupiedCount x = k)
    {t : ℝ} (ht : |t| ≤ 1)
    (U : Circuit (stepWidth (QueryPrecision.bits (A+a) L) n k r b M)) :
    let p := QueryPrecision.bits (A+a) L
    let q := clock A a L t
    let V := stepCircuit p n (divisions b r) (rawBits k (r*r) b + M) U
    let path := physicalPath (dualInput h hw hD hf hd) M q x t
    let start := attach q x (rawState k r b M (target h f))
    let goal := attach q x (rawState k r b M (target h (pulse k r true t f)))
    let e := (∑ i ∈ Finset.range (divisions b r), ‖run U (path i) - path (i+1)‖) +
        Real.exp (-A*L)*‖f‖
    ‖run V start - goal‖ ≤ e ∧ ‖run (dagger V) goal - start‖ ≤ e := by
  intro p q V path start goal e
  rw [reverse_distance,and_self]
  let v := dualInput h hw hD hf hd
  let u := fun j => rawState k r b M (ideal v t j).val
  have he := step_error q x (divisions b r) U u
    (rawState k r b M (target h (pulse k r true t f)))
  apply he.trans
  refine add_le_add le_rfl ?_
  unfold u
  rw [hx,← map_smul,← map_sub,LinearIsometry.norm_map]
  exact corrected_calls_bound h hr hw hD hf hd A a L hn x hx ht

end FourierSchur.ExteriorDual

end
end

-- Exterior Join Codec
section

/-! Exact conversion between the compact words and the H⁺ binary input. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open SmallValid (bits)
open SmallUniform
open ExteriorMask (ctrl mask double)
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields field_read mask_read)
variable {v : ℕ → Bool} {X Y : DataBank} {z a m : ℕ}

def oneMask (z k i : ℕ) := bitAddr z (decide (i<k))
def bothMasks (z K k l i : ℕ) :=
  bitAddr z (if i<K then decide (i<k) else decide (i-K<l))
def titlePorts (z p K k l : ℕ) :=
  joinAt (timeBits p) id (joinAt 1 (fun _ => z) (bothMasks z K k l))
def ports (p k l K j b : ℕ) :=
  let z := short p k l j
  joinAt (headBits p K) (joinAt (timeBits p) id (oneMask z k))
    (joinAt (title p K) (titlePorts z p K k l)
      (interleave (bits b) (pairBank z p k l K j)))

theorem clock_before (p k l j : ℕ) : Accepts (short p k l j+2) (timeBits p) id :=
  fun _ h => h.trans_le (by unfold short;omega)
theorem const_before (z : ℕ) (u : ℕ → Bool) :
    Accepts (z+2) n (fun i => bitAddr z (u i)) := by
  intro i _
  simp only [bitAddr]
  split <;> omega

def forward (p k l K j b : ℕ) : BinaryMap (short p k l j) (wide p K b) where
  count := 2
  rows := firstPair
  out := ports p k l K j b
  pos := Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos _) _) _
  safe := firstPair_safe _
  ready := by
    have hh := clock_before p k l j
    apply join_safe (join_safe hh (const_before _ _))
    exact join_safe (join_safe hh (join_safe (fun _ _ => by omega) (const_before _ _)))
      (interleave_safe (pair_before _ _ _ _ _ _))

theorem forward_run (K : ℕ) (hb : 0<b) (h : j ≤ b)
    (q : W p) (u : Word k j) (w : Word l j) :
    ComputesBits (forward p k l K j b) (raw q u w) (toCall K hb h q u w) := by
  intro v hv hu
  obtain ⟨hq,hw⟩ := at_join.mp hv
  obtain ⟨hq,hy⟩ := at_join.mp hq
  have hz := firstPair_run hu
  have hclock : Reads v id (code q) := by intro i; have h := hq i; rw [Nat.zero_add] at h;exact h
  have hm : Reads v (oneMask (short p k l j) k) (mask K k) :=
    fun _ => bitAddr_run hz _
  have ht : Reads v (bothMasks (short p k l j) K k l) (masksAt (ctrl K k l q)) := by
    intro i
    rw [mask_at]
    exact bitAddr_run hz _
  have he : Reads v (fun _ => short p k l j) (code false) := fun _ => hz.1
  unfold toCall active nativeCode
  rw [fields_as_packed]
  exact (hclock.joined hm).joined
    ((hclock.joined (he.joined ht)).joined (digitLetters_write (pair_read K hb h hy hw hz)))

def fromLetters (p K b i : ℕ) : DataBank :=
  fun a => wordAt (0+headBits p K+title p K) (bits b) (i+a)
def recoverPorts (p k K j b : ℕ) :=
  joinAt (timeBits p+k*bits j)
    (joinAt (timeBits p) id (interleave (bits j) (fromLetters p K b 0)))
    (interleave (bits j) (fromLetters p K b K))

theorem letters_before (h : j ≤ b) (hi : a+m ≤ K+K) :
    Available (wide p K b+2) m (bits j) (fromLetters p K b a) := by
  intro i hu t ht
  have h₀ := wordAt_before (0+headBits p K+title p K) (K+K) (bits b)
    (a+i) (by omega) t (ht.trans_le (Nat.clog_mono_right 2 h))
  apply h₀.trans_le
  change _ ≤ headBits p K+(title p K+(K+K)*bits b)+2
  omega

def backward (p : ℕ) (hk : k ≤ K) (hl : l ≤ K) (h : j ≤ b) :
    BinaryMap (wide p K b) (short p k l j) where
  count := 2
  rows := firstPair
  out := recoverPorts p k K j b
  pos := by unfold short timeBits;omega
  safe := firstPair_safe _
  ready := by
    apply join_safe
    · apply join_safe
      · intro i hi
        unfold wide headBits
        exact hi.trans_le (by omega)
      exact interleave_safe (letters_before (a:=0) h (by omega))
    exact interleave_safe (letters_before (a:=K) h (by omega))

theorem backward_run (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (h : j ≤ b)
    (q : W p) (u : Word k j) (w : Word l j) :
    ComputesBits (backward p hk hl h) (toCall K hb h q u w) (raw q u w) := by
  intro v hv _
  unfold toCall active nativeCode at hv
  rw [fields_as_packed] at hv
  obtain ⟨hc,ha⟩ := at_join.mp hv
  have hq : Reads v id (code q) := by
    have hp := (at_join.mp hc).1
    simpa only [AtBits,Reads,Nat.zero_add,id] using hp
  have hh := digitLetters_read (at_join.mp ha).2
  apply Reads.joined
  · apply Reads.joined hq
    apply digitLetters_write
    intro i t ht
    have he := hh ((Fin.castLE hk i).castAdd K) t (ht.trans_le (Nat.clog_mono_right 2 h))
    rw [double,Fin.append_left,ExteriorMask.extend,dif_pos (show (Fin.castLE hk i).val < k from i.isLt)] at he
    rw [fromLetters,Nat.zero_add i.val]
    exact he
  apply digitLetters_write
  intro i t ht
  have he := hh (Fin.natAdd K (Fin.castLE hl i)) t (ht.trans_le (Nat.clog_mono_right 2 h))
  rw [double,Fin.append_right,ExteriorMask.extend,dif_pos (show (Fin.castLE hl i).val < l from i.isLt)] at he
  exact he

abbrev transferWidth (p k l K j b : ℕ) := short p k l j + wide p K b + 2 + 2 + 3
def transfer (p : ℕ) (hk : k ≤ K) (hl : l ≤ K) (h : j ≤ b) :
    Circuit (transferWidth p k l K j b) :=
  codec (forward p k l K j b) (backward p hk hl h)

theorem transfer_run (hk : k ≤ K) (hl : l ≤ K) (hb : 0<b) (h : j ≤ b)
    (q : W p) (u : Word k j) (w : Word l j) :
    run (transfer p hk hl h) (ReachPad (by unfold transferWidth;omega) (ket (raw q u w))) =
      ReachPad (by change wide p K b ≤ _;unfold transferWidth;omega) (ket (toCall K hb h q u w)) :=
  codec_run (forward_run K hb h q u w) (backward_run hk hl hb h q u w)

theorem transfer_bound (p : ℕ) (hk : k ≤ K) (hl : l ≤ K) (h : j ≤ b) :
    (transfer p hk hl h).length ≤ 48 + short p k l j + 2*wide p K b :=
  codec_fee _ _

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Issued
section

/-! The same H⁺ gate list and input/output controls at error exp(-T).
For the chosen binary reciprocal the clock has exactly 32T digits. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete

def Supplied (p C : ℝ) (d : ℕ) (D : ∀ x, Circuit (w x)) : Prop :=
  ∀ a q : ℕ, 2 ≤ a → 3 ≤ q →
    let U := D (Nat.pair a q)
    (U.length:ℝ) ≤ (a:ℝ)^p * (C * Real.log ((a:ℝ)*q)^d) ∧
    SwapAction U (precision a q) (a^2) a (1/(q:ℝ))

def frame (a t : ℕ) := nativeWidth (32*t) (a^2) a

theorem frame_pos (a t : ℕ) : 0 < frame a t := by unfold frame nativeWidth; omega

theorem frame_fast (hF : Fast F) (hJ : Fast J) : Fast (fun i => frame (F i) (J i)) := by
  have hs := npow hF 2
  have h₂ := nplus hs hs
  have hw := index_fast.comp hF
  have hh := nplus (nprod (fast_const 2) (nprod (fast_const 32) hJ)) (fast_const 4)
  have hv := nplus (fast_const 1) (nprod h₂ (fast_const 1))
  have hx := nplus (nplus hh hv) (nprod h₂ hw)
  exact hx

theorem request_precision (_ha : 2 ≤ a) (ht : 1 ≤ t) (hu : (a:ℝ) ≤ (2:ℝ)^(2*t)) :
    3 ≤ 2^(2*t) ∧ precision a (2^(2*t)) = 32*t := by
  have hq : 3 ≤ (2:ℕ)^(2*t) :=
    (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h : a ≤ 2^(2*t) := by exact_mod_cast hu
  rw [precision,max_eq_right h,Nat.clog_pow _ _ (by decide)]
  exact ⟨hq,by ring⟩

theorem issue (h : Supplied p C d D) (ha : 2 ≤ a) (ht : 1 ≤ t)
    (hu : (a:ℝ) ≤ (2:ℝ)^(2*t)) :
    let U := D (key a t)
    (U.length:ℝ) ≤ (a:ℝ)^p * (C * Real.log ((a:ℝ)*2^(2*t))^d) ∧
    SwapAction U (32*t) (a^2) a (1/((2:ℝ)^(2*t))) := by
  obtain ⟨hq,he⟩ := request_precision ha ht hu
  have h' := h a (2^(2*t)) ha hq
  dsimp only at h'
  rw [he,Nat.cast_pow,Nat.cast_ofNat] at h'
  exact h'

theorem issue_paid (hp : 2 ≤ p) (hC : 0 < C) (h : Supplied p C d D)
    (ha : 2 ≤ a) (ht : 1 ≤ t) (hu : (a:ℝ) ≤ (2:ℝ)^(2*t))
    (hn : 0 < w (key a t)) :
    let V := D (key a t) ++ clockPad hn t
    (V.length:ℝ) ≤ price p (rate C d) (d+1) a t ∧
    SwapAction V (32*t) (a^2) a (Real.exp (-(t:ℝ))) := by
  intro V
  obtain ⟨hl,hw,he⟩ := issue h ha ht hu
  refine ⟨?_,hw,?_⟩
  · rw [show V.length = (D (key a t)).length + 2*t by
      unfold V; rw [List.length_append,clockPad_length]]
    push_cast
    exact (add_le_add hl le_rfl).trans (price_bound hp hC ha ht hu)
  intro v z hv ht' hz
  unfold V defect
  rw [run_append,clockPad_run]
  have hr : 1/((2:ℝ)^(2*t)) ≤ Real.exp (-(t:ℝ)) := by
    rw [one_div,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (clock_bound t)
  exact (he v z hv ht' hz).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

end FourierSchur.MainSwap

end
end

-- Pulse Slot Port Exact Size
section

/-! Scale the integer level once for an arbitrary fixed exponential size constant.
This leaves all fixed-point precisions linear and both invoiced costs polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open HaarFinalParam (power)
open PaddedPhysical (countPower)

open EffectiveLibraryBits EffectiveLibraryTime

def scale (C : ℝ) := ⌈C⌉₊ + 1

theorem scale_exponent (C : ℝ) (L : ℕ) :
    Real.exp (C*L) ≤ Real.exp (1*((scale C*L : ℕ):ℝ)) := by
  rw [one_mul, Nat.cast_mul]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact (Nat.le_ceil C).trans (Nat.cast_le.mpr (Nat.le_succ _))

theorem scale_level (C : ℝ) (L : ℕ) : L ≤ scale C * L :=
  Nat.le_mul_of_pos_left L (Nat.succ_pos _)

theorem linear_time (A : ℝ) (r w L : ℕ) :
    bitsAt A r (w*L) = bitsAt A r w * L := by
  unfold bitsAt QueryPulseThreshold.callBits QueryPulseThreshold.bits QueryPrecision.bits
  exact (Nat.mul_assoc _ _ _).symm

theorem scale_cost (G : Polynomial ℕ) (q : ℕ) :
    ∃ L₀ t : ℕ, ∀ L ≥ L₀, G.eval (q*L) ≤ L^t := by
  let P := G.comp (Polynomial.C q * Polynomial.X)
  obtain ⟨L₀,t,_,hh⟩ := polynomial_rates P P
  refine ⟨L₀,t,fun L hL => ?_⟩
  have h := (hh L hL).2.1
  simpa only [P,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using h

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Exterior Dual Accuracy
section

/-! The fixed accuracy exponent A+c+2 pays for all divisions and the
phase clock when the dimension is at most exp(cL). -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

open OriginalAlphabet.VacuumGrid (rawBits)
variable {b D M : ℕ}

theorem cumulative (A c : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : (b:ℝ) ≤ Real.exp (c*L)) :
    ((divisions b r:ℝ)+1)*Real.exp (-(A+c+2)*L) ≤ Real.exp (-A*L) := by
  have he : divisions b r + 1 ≤ 3*b := by
    unfold divisions
    have h := Nat.div_le_self b r
    omega
  have e : (divisions b r:ℝ)+1 ≤ 3*b := by exact_mod_cast he
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have ec : (3:ℝ) ≤ Real.exp (2*L) := by
    linarith [Real.add_one_le_exp (2*L)]
  refine (mul_le_mul_of_nonneg_right
    (e.trans (mul_le_mul ec hb' (Nat.cast_nonneg b) (Real.exp_pos _).le))
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem budget (A c : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hb : 0 < b) (hb' : (b:ℝ) ≤ Real.exp (c*L)) (E : ℕ → ℝ)
    (s : ℝ) (hs : 0 ≤ s) (he : ∀ i < divisions b r, E i ≤ Real.exp (-(A+c+2)*L)*s) :
    (∑ i ∈ Finset.range (divisions b r), E i) + Real.exp (-(A+c+2)*L)*s ≤
      Real.exp (-A*L)*s := by
  refine (add_le_add (Finset.sum_le_sum (fun i hi => he i (Finset.mem_range.mp hi))) le_rfl).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← add_one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cumulative A c L hL hb hb') hs

theorem accumulated (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (A a c : ℝ) (L : ℕ)
    (hL : 1 ≤ L) (hb : (b:ℝ) ≤ Real.exp (c*L))
    (hn : (n:ℝ) ≤ Real.exp (a*L)) (x : Bits n) (hx : occupiedCount x = k)
    {t : ℝ} (ht : |t| ≤ 1)
    (U : Circuit (stepWidth (QueryPrecision.bits (A+c+2+a) L) n k r b M)) :
    let p := QueryPrecision.bits (A+c+2+a) L
    let q := clock (A+c+2) a L t
    let V := stepCircuit p n (divisions b r) (rawBits k (r*r) b + M) U
    let path := physicalPath (dualInput h hw hD hf hd) M q x t
    let start := attach q x (rawState k r b M (target h f))
    let goal := attach q x (rawState k r b M (target h (pulse k r true t f)))
    (∀ i < divisions b r, ‖run U (path i) - path (i+1)‖ ≤
        Real.exp (-(A+c+2)*L)*‖path i‖) →
      ‖run V start - goal‖ ≤ Real.exp (-A*L)*‖f‖ ∧
      ‖run (dagger V) goal - start‖ ≤ Real.exp (-A*L)*‖f‖ := by
  intro p q V path start goal he
  have hp (i : ℕ) : ‖path i‖ = ‖f‖ := by
    unfold path physicalPath
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact (ideal_norm _ _ _).trans (dualInput_norm _ _ _ _ _)
  simp_rw [hp] at he
  have htotal := budget A c L hL (hr.trans_le (hw.trans hD)) hb
    (fun i => ‖run U (path i) - path (i+1)‖) ‖f‖ (norm_nonneg _) he
  obtain ⟨hu,hv⟩ := binary_error h hr hw hD hf hd (A+c+2) a L hn x hx ht U
  exact ⟨hu.trans htotal,hv.trans htotal⟩

end FourierSchur.ExteriorDual

end
end

-- Exterior Join Print
section

/-! Address formulas on arbitrary binary parameters for loading and erasing the H⁺ register. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5300
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorJoin
open Model Model.Generation
open PulseSlot.Variable.Physical.Query.Wire (nativeCode nativeState nativeWidth native_norm)
open ElementaryFixed (W quant)
open BitCircuit (code)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallEraseTM (parameters)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n r p k l j b K N M : ℕ}

open SmallValid (bits)
open SmallUniform
open ExteriorMask (ctrl mask double)
open PulseSlot.Variable.Physical.Query.Wire (masksAt fields field_read mask_read)
variable {v : ℕ → Bool} {X Y : DataBank} {z a m : ℕ}

open EffectiveLibraryBinary (nat_lt nat_eq nat_add nat_sub nat_mul)
variable {P S T H J B Z A : ℕ → ℕ}

theorem time_fast (hp : Fast P) : Fast (fun i => timeBits (P i)) :=
  nplus (nprod (fast_const 2) hp) (fast_const 4)
theorem head_fast (hp : Fast P) (hh : Fast H) :
    Fast (fun i => headBits (P i) (H i)) := nplus (time_fast hp) hh
theorem title_fast (hp : Fast P) (hh : Fast H) :
    Fast (fun i => title (P i) (H i)) :=
  nplus (time_fast hp) (nplus (fast_const 1) (nprod (nplus hh hh) (fast_const 1)))
theorem native_fast (hp : Fast P) (hh : Fast H) (hb : Fast B) :
    Fast (fun i => nativeWidth (P i) (H i) (B i)) :=
  nplus (title_fast hp hh) (nprod (nplus hh hh) (index_fast.comp hb))
theorem wide_fast (hp : Fast P) (hh : Fast H) (hb : Fast B) :
    Fast (fun i => wide (P i) (H i) (B i)) := nplus (head_fast hp hh) (native_fast hp hh hb)
theorem short_fast (hp : Fast P) (hs : Fast S) (ht : Fast T) (hj : Fast J) :
    Fast (fun i => short (P i) (S i) (T i) (J i)) :=
  nplus (nplus (time_fast hp) (nprod hs (index_fast.comp hj))) (nprod ht (index_fast.comp hj))
theorem lift_fast (hz : Fast Z) (hs : Fast S) (hj : Fast J) (ha : Fast A) :
    BinaryBank (fun i => liftBank (Z i) (S i) (J i) (A i)) := by
  intro i hi t ht
  simp only [liftBank,ite_and]
  exact A2TM.choose (nat_lt.comp (hi.pair hs))
    (A2TM.choose (nat_lt.comp (ht.pair (index_fast.comp hj)))
      (wordAt_fast ha (index_fast.comp hj) hi ht) hz) hz
theorem pair_fast (hz : Fast Z) (hp : Fast P) (hs : Fast S) (ht : Fast T)
    (hh : Fast H) (hj : Fast J) :
    BinaryBank (fun i => pairBank (Z i) (P i) (S i) (T i) (H i) (J i)) := by
  intro i hi t hr
  simp only [pairBank,ite_apply]
  exact A2TM.choose (nat_lt.comp (hi.pair hh))
    (lift_fast hz hs hj (nplus (fast_const 0) (time_fast hp)) hi hr)
    (lift_fast hz ht hj (nplus (fast_const 0)
      (nplus (time_fast hp) (nprod hs (index_fast.comp hj)))) (nat_sub.comp (hi.pair hh)) hr)
theorem one_fast (hz : Fast Z) (hs : Fast S) : TableBits (fun i => oneMask (Z i) (S i)) :=
  fun {_} hi => bitAddr_fast hz (nat_lt.comp (hi.pair hs))
theorem both_fast (hz : Fast Z) (hh : Fast H) (hs : Fast S) (ht : Fast T) :
    TableBits (fun i => bothMasks (Z i) (H i) (S i) (T i)) :=
  fun {_} hi => bitAddr_fast hz (A2TM.choose (nat_lt.comp (hi.pair hh))
    (nat_lt.comp (hi.pair hs)) (nat_lt.comp ((nat_sub.comp (hi.pair hh)).pair ht)))
theorem titlePorts_fast (hz : Fast Z) (hp : Fast P) (hh : Fast H) (hs : Fast S) (ht : Fast T) :
    TableBits (fun i => titlePorts (Z i) (P i) (H i) (S i) (T i)) :=
  joinAt_fast (time_fast hp) (show TableBits (fun _ : ℕ => id) from fun {_} hi => hi)
    (joinAt_fast (fast_const 1) (fun {_} _ => hz) (both_fast hz hh hs ht))
theorem ports_fast (hp : Fast P) (hs : Fast S) (ht : Fast T) (hh : Fast H)
    (hj : Fast J) (hb : Fast B) :
    TableBits (fun i => ports (P i) (S i) (T i) (H i) (J i) (B i)) := by
  have hz := short_fast hp hs ht hj
  intro i hi
  exact joinAt_fast (head_fast hp hh)
    (joinAt_fast (time_fast hp) (show TableBits (fun _ : ℕ => id) from fun {_} hi => hi) (one_fast hz hs))
    (joinAt_fast (title_fast hp hh) (titlePorts_fast hz hp hh hs ht)
      (interleave_fast (index_fast.comp hb) (pair_fast hz hp hs ht hh hj))) hi
theorem from_fast (hp : Fast P) (hh : Fast H) (hb : Fast B) (ha : Fast A) :
    BinaryBank (fun i => fromLetters (P i) (H i) (B i) (A i)) :=
  fun {_} hi => wordAt_fast (nplus (nplus (fast_const 0) (head_fast hp hh)) (title_fast hp hh))
    (index_fast.comp hb) (nplus ha hi)
theorem retrieve_fast (hp : Fast P) (hs : Fast S) (hh : Fast H) (hj : Fast J) (hb : Fast B) :
    TableBits (fun i => recoverPorts (P i) (S i) (H i) (J i) (B i)) :=
  joinAt_fast (nplus (time_fast hp) (nprod hs (index_fast.comp hj)))
    (joinAt_fast (time_fast hp) (show TableBits (fun _ : ℕ => id) from fun {_} hi => hi)
      (interleave_fast (index_fast.comp hj) (from_fast hp hh hb (fast_const 0))))
    (interleave_fast (index_fast.comp hj) (from_fast hp hh hb hh))

theorem transfer_print (hp : Fast P) (hs : Fast S) (ht : Fast T) (hh : Fast H)
    (hj : Fast J) (hb : Fast B) (hk : ∀ i, S i ≤ H i) (hl : ∀ i, T i ≤ H i)
    (he : ∀ i, J i ≤ B i) :
    let F := fun i => forward (P i) (S i) (T i) (H i) (J i) (B i)
    let G := fun i => backward (P i) (hk i) (hl i) (he i)
    Fast (fun i => bridgeRoom (F i) (G i)) ∧
      Uniform parameters _ (fun i => codec (F i) (G i)) := by
  intro F G
  have h := TMPair.unpair.fst
  have hf : BinaryPrinted F := ⟨fast_const 2,firstPair_fast,
    ports_fast (hp.comp h) (hs.comp h) (ht.comp h) (hh.comp h) (hj.comp h) (hb.comp h)⟩
  have hg : BinaryPrinted G := ⟨fast_const 2,firstPair_fast,
    retrieve_fast (hp.comp h) (hs.comp h) (hh.comp h) (hj.comp h) (hb.comp h)⟩
  have hu := short_fast hp hs ht hj
  have hv := wide_fast hp hh hb
  exact ⟨bridgeRoom_fast hu hv hf hg,codec_print hu hv hf hg⟩

end FourierSchur.ExteriorJoin

end
end

-- Main Swap Primitive
section

/-! Uniform H⁺ calls on binary scale families. The output includes a
binary-time width bound and both gate printers. The real exponent p in
the gate estimate is never rounded; rounding only allocates spare wires. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete

def reserve (p C : ℝ) (d a t : ℕ) := 2*(a^⌈p⌉₊ * (⌈C⌉₊*t^d))

theorem reserve_fast (p C : ℝ) (d : ℕ) (hF : Fast F) (hJ : Fast J) :
    Fast (fun x => reserve p C d (F x) (J x)) :=
  nprod (fast_const 2) (nprod (npow hF _) (nprod (fast_const _) (npow hJ _)))

theorem reserve_le (hC : 0 < C) (ha : 2 ≤ a) {g : ℕ} (hg : (g:ℝ) ≤ price p C d a t) :
    2*g ≤ reserve p C d a t := by
  apply Nat.mul_le_mul_left
  have he : (a:ℝ)^p ≤ ((a^⌈p⌉₊:ℕ):ℝ) := by
    rw [Nat.cast_pow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ a)) (Nat.le_ceil p)
  have hc := Nat.le_ceil C
  have h : (g:ℝ) ≤ ((a^⌈p⌉₊:ℕ):ℝ) * ((⌈C⌉₊:ℝ) * (t:ℝ)^d) :=
    hg.trans (mul_le_mul he (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (by positivity))
  exact_mod_cast h

theorem primitive (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ F J : ℕ → ℕ, Fast F → Fast J →
      (∀ z : ℕ, 2 ≤ F z) → (∀ z, 1 ≤ J z) →
      (∀ z, (F z:ℝ) ≤ (2:ℝ)^(2*J z)) →
      let size := fun z => frame (F z) (J z) + reserve p C d (F z) (J z)
      ∃ D : ∀ z, Circuit (size z), Fast size ∧
        Generation.Uniform parameters size D ∧
        Generation.Uniform parameters size (fun z => dagger (D z)) ∧
        ∀ z, ((D z).length:ℝ) ≤ price p C d (F z) (J z) ∧
          SwapAction (D z) (32*J z) ((F z)^2) (F z) (Real.exp (-(J z:ℝ))) := by
  obtain ⟨w,D,C,d,hC,hD,h⟩ := hyp
  change Supplied p C d D at h
  refine ⟨rate C d,d+1,rate_pos hC d,?_⟩
  intro F J hF hJ ha ht hu size
  have hw (z : ℕ) : frame (F z) (J z) ≤ w (key (F z) (J z)) :=
    (issue h (ha z) (ht z) (hu z)).2.choose
  have hn (z : ℕ) : 0 < w (key (F z) (J z)) := (frame_pos _ _).trans_le (hw z)
  have hprint := paid_print hD hF hJ hn
  have hm (z : ℕ) : 2*(paid D F J hn z).length ≤ reserve p (rate C d) (d+1) (F z) (J z) :=
    reserve_le (rate_pos hC d) (ha z) (issue_paid hp hC h (ha z) (ht z) (hu z) (hn z)).1
  obtain ⟨V,hv,hd,hd',he⟩ := compact_uniform hprint (frame_fast hF hJ)
    (reserve_fast p (rate C d) (d+1) hF hJ) hw hm
  refine ⟨V,hv,hd,hd',?_⟩
  intro z
  obtain ⟨hl,_,hr⟩ := issue_paid hp hC h (ha z) (ht z) (hu z) (hn z)
  refine ⟨(Nat.cast_le.mpr (he z).1.le).trans hl,Nat.le_add_right _ _,?_⟩
  intro v t hv' hc hx
  exact ((he z).2 _ _).trans_le (hr v t hv' hc hx)

end FourierSchur.MainSwap

end
end

-- Pulse Slot Port Exact Result
section

/-! Collective evolution at real times on the physically printed register.
One fixed forward and adjoint printer covers all lengths, masks, signs and widths. -/
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5400
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Digit.Unified
open Model Model.Generation QueryPhysical
open Query.Wire (nativeWorks nativeWidth nativeStep_iff nativeState native_norm dictionary dictionary_state)
open OriginalAlphabet
open PulseRoutePlace (transport)
open PulseCompact (defect)
open ElementaryFixed (quant)
open scoped Classical Real
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n b j K D L r M : ℕ} {δ A a : ℝ}
variable {F : Circuit n} {I : Type*}

open HaarFinalParam (power)
open PaddedPhysical (countPower)

open EffectiveLibraryBits EffectiveLibraryTime

theorem proposition_7_1 (A C : ℝ) (r : ℕ) (hA : 0 < A)
    (ha : (power countPower:ℝ) ≤ a) (ha₁ : 1 ≤ a) :
    ∃ (V : ℕ → Σ n, Circuit n) (G R : Polynomial ℕ) (L₀ t : ℕ),
      Published A r a V G R (pool A r a) ∧
      (∀ (H S D₀ J : ℕ → ℕ), Fast H → Fast S → Fast D₀ → Fast J →
        Generated (fun i => V (request (scale C*H i) (S i) (D₀ i) (J i)))) ∧
      ∀ L K j D : ℕ, L₀ ≤ L → 0 < K → 0 < j → j ≤ D →
        (K:ℝ) ≤ Real.exp (C*L) → (D:ℝ) ≤ Real.exp (C*L) →
        let N := scale C * L
        let z := request N K D j
        let b := bitsAt A r N
        let lib := pool A r a K D N
        let U := (V z).2
        b = bitsAt A r (scale C) * L ∧
        G.eval N ≤ L^t ∧
        recorded lib U b K j D (G.eval N) (precisionAt A r N) (callsAt A r a z) ∧
        RealAction U b K j D (Real.exp (-A*L)) := by
  obtain ⟨V,G,R,h⟩ := gaussian_supply hA.le r ha
  obtain ⟨L₀,t,hg⟩ := scale_cost G (scale C)
  refine ⟨V,G,R,max L₀ (max (floorLevel A r a) (QueryPulseThreshold.threshold (A+4+6) 1 r)),
    t,h,?_,?_⟩
  · intro H S D₀ J hf hs hd hj
    exact h.for_requests (GridPrinter.fmul (fast_const (scale C)) hf) hs hd hj
  intro L K j D hl hk hj hjd hK hD N z b lib U
  obtain ⟨hl₀,hfloor,hprec⟩ := And.imp_right max_le_iff.mp (max_le_iff.mp hl)
  have hN : L ≤ N := scale_level C L
  have he : Real.exp (C*L) ≤ Real.exp (1*N) := scale_exponent C L
  have ha' := he.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg N)))
  have hd : 0 < D := hj.trans_le hjd
  have hr : Range A r a N K D := ⟨hfloor.trans hN,hd,hD.trans ha',hK.trans ha'⟩
  have hrec := (h.certify K D N hr).records K j hk le_rfl hjd
  unfold Receipt at hrec
  refine ⟨linear_time A r _ _,hg L hl₀,hrec,?_⟩
  refine real_reference hrec.1 hd (Real.exp_pos _).le ?_
  have eh := precise (A:=A) (r:=r) (hprec.trans hN) (hK.trans he)
    ((Nat.cast_le.mpr hjd).trans (hD.trans he)) hk hd
  exact eh.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hN) (neg_nonpos.mpr hA.le)))

end FourierSchur.PulseSlot.Variable.Physical.Digit.Unified

end
end

-- Exterior Dual Across
section

/-! A common sequence of calls for a coherent family of retained times.
External labels need not be reconstructed from their rounded clocks. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

open OriginalAlphabet.VacuumGrid (rawBits)
variable {b D M : ℕ}

theorem cross_reference {ι : Type*} (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    (f : ι → Vector k r) (hf : ∀ i, supported (f i)) (hd : ∀ i, dataWidth D (f i))
    (hu : HasSum (fun i => ‖f i‖^2) 1)
    (A a c : ℝ) (L : ℕ) (hL : 1 ≤ L) (hb : (b:ℝ) ≤ Real.exp (c*L))
    (hn : (n:ℝ) ≤ Real.exp (a*L)) (x : ι → Bits n) (hx : ∀ i, occupiedCount (x i) = k)
    (t : ι → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (U : Circuit (stepWidth (QueryPrecision.bits (A+c+2+a) L) n k r b M)) :
    let p := QueryPrecision.bits (A+c+2+a) L
    let q := fun i => clock (A+c+2) a L (t i)
    let V := stepCircuit p n (divisions b r) (rawBits k (r*r) b + M) U
    let path := fun i => physicalPath (dualInput h hw hD (hf i) (hd i)) M (q i) (x i) (t i)
    let start := fun i => attach (q i) (x i) (rawState k r b M (target h (f i)))
    let goal := fun i => attach (q i) (x i)
      (rawState k r b M (target h (pulse k r true (t i) (f i))))

    let E := fun i => ‖run V (start i) - goal i‖ ^ 2
    let F := fun i => ‖run (dagger V) (goal i) - start i‖ ^ 2
    (∀ i j, j < divisions b r → ‖run U (path i j) - path i (j+1)‖ ≤
        Real.exp (-(A+c+2)*L)*‖path i j‖) →
      (Summable E ∧ Real.sqrt (∑' i, E i) ≤ Real.exp (-A*L)) ∧
      (Summable F ∧ Real.sqrt (∑' i, F i) ≤ Real.exp (-A*L)) := by
  intro p q V path start goal E F he
  refine ActiveKeys.by_reference V start goal (fun i => ‖f i‖) _ (Real.exp_pos _).le hu ?_
  intro i
  rw [mul_comm ‖f i‖]
  exact accumulated h hr hw hD (hf i) (hd i) A a c L hL hb hn (x i) (hx i) (ht i) U (he i)

end FourierSchur.ExteriorDual

end
end

-- Main Swap Book
section

/-! One uniform device covers all valid alphabet and time pairs. The same
generator and the same constants are used at all levels of the tree. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 5600
noncomputable section
namespace FourierSchur.MainSwap
open Model Model.Generation Control PulseSlot.Visit PulseCompact
open scoped Classical
variable {n m k a b i j : ℕ} {U : Circuit n} {V : Circuit (k+m)} {xs : List ℕ}
open ExteriorJoin (SwapAction)
open PulseSlot.Variable.Physical.Query.Wire (nativeWidth)
open EffectiveLibraryBits SmallUniform
open SmallEraseTM (parameters)
variable {t d L A : ℕ} {p C c : ℝ}
variable {w J F : ℕ → ℕ} {D : ∀ x, Circuit (w x)}
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete

def alphabet (z : ℕ) := max 2 z.unpair.1
def steps (z : ℕ) :=
  if Nat.clog 2 (alphabet z) ≤ 2*z.unpair.2 then z.unpair.2 else Nat.clog 2 (alphabet z)

theorem alphabet_fast : Fast alphabet := max_fast (fast_const 2) TMPair.unpair.fst

theorem steps_fast : Fast steps := by
  have hx := index_fast.comp alphabet_fast
  have ht := nprod (fast_const 2) TMPair.unpair.snd
  have hc := EffectiveLibraryBinary.nat_le.comp (hx.pair ht)
  exact A2TM.choose hc TMPair.unpair.snd hx

theorem steps_pos (z : ℕ) : 1 ≤ steps z := by
  have h : 0 < Nat.clog 2 (alphabet z) := Nat.clog_pos (by decide) (show 2 ≤ alphabet z from le_max_left _ _)
  unfold steps
  split <;> omega

theorem steps_fit (z : ℕ) : (alphabet z:ℝ) ≤ (2:ℝ)^(2*steps z) := by
  have h : Nat.clog 2 (alphabet z) ≤ 2*steps z := by unfold steps;split <;> omega
  exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (alphabet z)).trans
    (Nat.pow_le_pow_right (by decide) h)

theorem steps_pair (ha : 2 ≤ a) (ht : (a:ℝ) ≤ Real.exp t) :
    alphabet (Nat.pair a t) = a ∧ steps (Nat.pair a t) = t := by
  have h₁ : a ≤ 2^(2*t) := by exact_mod_cast ht.trans (clock_bound t)
  have h₂ := Nat.clog_le_of_le_pow h₁
  simp [steps,alphabet,max_eq_right ha,h₂]

def Legal (p C : ℝ) (d : ℕ) (D : ∀ z, Circuit (w z)) :=
  ∀ a t : ℕ, 2 ≤ a → (a:ℝ) ≤ Real.exp t →
    ((D (Nat.pair a t)).length:ℝ) ≤ price p C d a t ∧
    SwapAction (D (Nat.pair a t)) (32*t) (a^2) a (Real.exp (-(t:ℝ)))

theorem book (hp : 2 ≤ p) (hyp : Hypothesis p) :
    ∃ (C : ℝ) (d : ℕ) (w : ℕ → ℕ) (D : ∀ z, Circuit (w z)),
      0 < C ∧ Fast w ∧ Generation.Uniform parameters w D ∧
      Generation.Uniform parameters w (fun z => dagger (D z)) ∧ Legal p C d D := by
  obtain ⟨C,d,hC,h⟩ := primitive hp hyp
  obtain ⟨D,hw,hf,hi,ha⟩ := h alphabet steps alphabet_fast steps_fast
    (fun _ => le_max_left _ _) steps_pos steps_fit
  refine ⟨C,d,_,D,hC,hw,hf,hi,?_⟩
  intro a t hb ht
  obtain ⟨h₁,h₂⟩ := steps_pair hb ht
  have h₃ := ha (Nat.pair a t)
  exact (show ∀ b s : ℕ, alphabet (Nat.pair a t) = b → steps (Nat.pair a t) = s →
    ((D (Nat.pair a t)).length:ℝ) ≤ price p C d b s ∧
    SwapAction (D (Nat.pair a t)) (32*s) (b^2) b (Real.exp (-(s:ℝ))) from
      fun _ _ e f => by rw [← e,← f]; exact h₃) a t h₁ h₂

end FourierSchur.MainSwap

end
end

-- Exterior Mask Supply Clock
section

/-! A single linear number of clock bits suffices for all lengths of both padded words. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit.Unified (bitsAt scale)
variable {c T s : ℕ}

theorem square_growth (h : (b:ℝ) ≤ Real.exp (2*T)) :
    ((b^2:ℕ):ℝ) ≤ Real.exp (4*T) := by
  rw [Nat.cast_pow,show (4:ℝ)*T = 2*T+2*T by ring,Real.exp_add,sq]
  exact mul_self_le_mul_self (by positivity) h

theorem clock (hc : 32 ≤ c) (h : (b:ℝ) ≤ Real.exp (2*T)) (hk : k ≤ b^2) :
    ((2:ℝ)^(c*T))⁻¹ * k ≤ Real.exp (-(T:ℝ)) := by
  have hd : QueryPrecision.bits 5 T ≤ c*T := by
    unfold QueryPrecision.bits
    apply Nat.mul_le_mul_right
    norm_num
    omega
  have hh := (inv_anti₀ (by positivity : 0 < (2:ℝ)^(QueryPrecision.bits 5 T))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)).trans (QueryPrecision.precision 5 T)
  refine (mul_le_mul hh ((Nat.cast_le.mpr hk).trans (square_growth h))
    (by positivity) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem clock_positive (r L : ℕ) (hL : 0 < L) : 0 < bitsAt 1 r L := by
  unfold bitsAt QueryPulseThreshold.callBits QueryPulseThreshold.bits QueryPrecision.bits
  positivity

theorem clock_slope (hs : 32 ≤ s) :
    32 ≤ bitsAt 1 10 (scale 4) * s :=
  hs.trans (Nat.le_mul_of_pos_left s (clock_positive 10 _ (Nat.succ_pos _)))

theorem exponent_mono (h : (b:ℝ) ≤ Real.exp (2*T)) (hs : 0 < s) :
    ((b^2:ℕ):ℝ) ≤ Real.exp (4*(↑(s*T:ℕ):ℝ)) ∧
    (b:ℝ) ≤ Real.exp (4*(↑(s*T:ℕ):ℝ)) := by
  have he := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left T hs)) (by norm_num : (0:ℝ) ≤ 4)
  exact ⟨(square_growth h).trans (Real.exp_le_exp.mpr he),
    h.trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
      (by norm_num : (2:ℝ) ≤ 4) (Nat.cast_nonneg _)).trans he))⟩

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Same Clock
section

/-! When b is a multiple of r, b/r exact calls can share the retained
time word unchanged. In particular every sparse pulse (r=1) has this form. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

variable {b D m : ℕ}

def unscaled (k b r m : ℕ) (t : ℝ) := (singleCall k (r*r) b t)^[m]

theorem clock_multiple (hr : 0 < r) (hb : b = m*r) (t : ℝ) :
    (m:ℝ)*t = t*b/r := by
  rw [hb,Nat.cast_mul]
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp

theorem same_swap (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    (hb : b = m*r) {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (t : ℝ) :
    (unscaled k b r m t (forSwap h hw hD hf hd)).val =
      padJoint k (r*r) (alphabet h) (woven k r (pulse k r false t f)) := by
  rw [unscaled,call_add,clock_multiple hr hb t]
  exact on_b_letters h (hr.trans_le (hw.trans hD)) hw hD hf hd t

theorem same_corrected (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    (hb : b = m*r) {f : Vector k r} (hf : supported f) (hd : dataWidth D f) (t : ℝ) :
    correction k t • (unscaled k b r m t (dualInput h hw hD hf hd)).val =
      target h (pulse k r true t f) := by
  rw [dualInput,same_swap h hr hw hD hb,target,corrected_swap hr,map_smul,map_smul]

theorem same_norm (m : ℕ) (t : ℝ) (v : HaarPair.Space k (r*r) b b) :
    ‖unscaled k b r m t v‖ = ‖v‖ := by
  rw [unscaled,call_add,evolution_norm]

theorem same_precision (h : r+r ≤ b) (hr : 0 < r) (hw : r ≤ D) (hD : D ≤ b)
    (hb : b = m*r) {f : Vector k r} (hf : supported f) (hd : dataWidth D f)
    (p : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    let δ := decode p (code (ElementaryFixed.quant p t))
    ‖correction k δ • (unscaled k b r m t (dualInput h hw hD hf hd)).val -
      target h (pulse k r true t f)‖ ≤ ((2:ℝ)^p)⁻¹ * k * ‖f‖ := by
  intro δ
  rw [← same_corrected h hr hw hD hb hf hd,← sub_smul,norm_smul]
  have he : ‖(unscaled k b r m t (dualInput h hw hD hf hd)).val‖ = ‖f‖ :=
    (same_norm m t _).trans (dualInput_norm _ _ _ _ _)
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold δ
  rw [PulseSlot.Signed.decode_quant p ht]
  exact (correction_lipschitz _ _ _).trans
    (mul_le_mul_of_nonneg_right (QueryPrecision.time_error p ht) (Nat.cast_nonneg _))

end FourierSchur.ExteriorDual

end
end

-- Main Swap Scalar
section

/-! For constant-letter words the masked positive interaction is a scalar,
the product of the two retained lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.MainSwap.One
open Model Model.Generation
open scoped Classical
open QueryPhysical (Controls Sections Words Supported fits pulse)
open PulseSlot.Variable.Physical.Query.Wire (nativeState nativeWidth nativeCode native_norm)
open Tableaux (Word)
open NandCompiler (ket join zeros)
open ExteriorJoin (SwapAction)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM SmallUniform
open SmallEraseTM (parameters)
attribute [local instance] QueryPhysical.finiteBits
attribute [local instance 9000] HaarLoops.space_complete
variable {n m K j p N k l : ℕ} {t δ : ℝ}
open NormedSpace (exp exp_series_hasSum_exp')
open TransportWords (wordMap)
open QueryPrecision (interaction evolution)

theorem vector_exp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E) (v : E) (z : ℂ) (h : B v = z • v) :
    exp B v = Complex.exp z • v := by
  let f := ContinuousLinearMap.apply ℂ E v
  have hl := (exp_series_hasSum_exp' (𝕂:=ℂ) B).map f f.continuous
  have hr := (exp_series_hasSum_exp' (𝕂:=ℂ) z).smul_const v
  have hp (n : ℕ) : (B^n) v = z^n • v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ,mul_apply_eq_comp,ih,map_smul,h,smul_smul]
  have he (n : ℕ) : f (((n.factorial:ℂ)⁻¹) • B^n) = (((n.factorial:ℂ)⁻¹) • z^n) • v := by
    rw [map_smul]
    change (n.factorial:ℂ)⁻¹ • ((B^n) v) = _
    rw [hp,smul_assoc]
  rw [Complex.exp_eq_exp_ℂ]
  change f (exp B) = _
  exact hl.unique (by simpa only [Function.comp_def,he] using hr)

def monoWord (n : ℕ) (a : Fin j) : Word n j := fun _ => a

def mono (n : ℕ) (a : Fin j) : EuclideanSpace ℂ (Word n j) :=
  wordMap n j (Collective.ket (monoWord n a))

theorem mono_apply (a : Fin j) (x : Word n j) :
    mono n a x = if x = monoWord n a then 1 else 0 := by
  change (Collective.ket (monoWord n a)) x = _
  simp only [Collective.ket,Finsupp.single_apply,eq_comm (a:=monoWord n a)]

theorem dwell {s u : Finset (Fin n)} (h : Disjoint s u) (a : Fin j) :
    interaction j s u false (mono n a) =
      ((s.card:ℂ) * (u.card:ℂ)) • mono n a := by
  rw [mono,QueryPrecision.interaction_apply,if_neg (by decide),Collective.swap_decomp]
  let v := Collective.ket (monoWord n a)
  have he : ∀ i ∈ s, ∀ b ∈ u,
      Collective.swapSum (Collective.site i) (Collective.site b) v = v := by
    intro i hi b hb
    have hb' : i ≠ b := fun hh => Finset.disjoint_left.mp h hi (hh.symm ▸ hb)
    unfold v
    rw [Collective.swap_site_ket hb']
    have hr (l q : Fin n) : Function.update (monoWord n a) l (monoWord n a q) =
        monoWord n a := Function.update_eq_self l _
    rw [hr,hr]
  rw [LinearMap.sum_apply]
  have hg : (∑ i ∈ s, (∑ b ∈ u, Collective.swapSum (Collective.site i)
      (Collective.site b)) v) = ∑ _i ∈ s, ∑ _b ∈ u, v := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl (he i hi)
  rw [hg,Finset.sum_const,Finset.sum_const,map_nsmul,map_nsmul,mul_smul,
    Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]

def factor (D : ℝ) (s u : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((-t/D : ℝ):ℂ)*Complex.I * ((s:ℂ)*(u:ℂ)))

theorem dwell_exp {s u : Finset (Fin n)} (h : Disjoint s u) (a : Fin j) (D t : ℝ) :
    evolution (interaction j s u false) D t (mono n a) =
      factor D s.card u.card t • mono n a := by
  unfold evolution ModeDecomposition.rotation factor
  apply vector_exp
  rw [_root_.smul_apply,dwell h,smul_smul]

end FourierSchur.MainSwap.One

end
end

-- Exterior Mask Supply Machine
section

/-! Specializing the real-time printer to the two b²-site words. The fully expanded gate count is distinct from the width bound. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
namespace FourierSchur.ExteriorMask
open Tableaux SiteWidth PulseSlot.Masked QueryPhysical
open HaarPair (Joint)
open scoped Classical
attribute [local instance] QueryPhysical.finiteBits
variable {p k l K b n D : ℕ} {s t : Finset (Fin n)}

open PulseSlot.Variable.Physical.Digit (request floorLevel)
open PulseSlot.Variable.Physical.Digit.Unified
open Model (Circuit dagger)
open EffectiveLibraryBits (Fast)
open OriginalAlphabet.GridPrinter (fmul)
open ExteriorJoin (SwapAction)
variable {c T s e : ℕ}

abbrev Device := ℕ → Σ n, Circuit n
abbrev Family := ℕ → ℕ → Σ n, Circuit n

def device (U : Device) (s b T : ℕ) := U (request (scale 4 * (s*T)) (b^2) b b)

theorem device_print {U : Device} (hU : Generated U) (s : ℕ)
    (B T : ℕ → ℕ) (hb : Fast B) (ht : Fast T) :
    Generated (fun z => device U s (B z) (T z)) := by
  have hs := fmul (EffectiveLibraryBits.fast_const (scale 4))
    (fmul (EffectiveLibraryBits.fast_const s) ht)
  have hsq : Fast (fun z => B z ^ 2) := by simp only [sq];exact fmul hb hb
  exact pull hU hs hsq hb hb

theorem device_range (hs : 32 ≤ s) (hf : floorLevel 1 10 growthRate ≤ s)
    (hb : 0 < b) (ht : 0 < T) (h : (b:ℝ) ≤ Real.exp (2*T)) :
    Range 1 10 growthRate (scale 4 * (s*T)) (b^2) b := by
  have hx := Nat.le_mul_of_pos_right s ht
  have he := exponent_mono h (show 0<s by omega)
  have ha := (scale_exponent 4 (s*T)).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right growth_one (Nat.cast_nonneg _)))
  exact ⟨hf.trans (hx.trans (scale_level _ _)),hb,he.2.trans ha,he.1.trans ha⟩

theorem device_expanded {U : Device} {G R : Polynomial ℕ}
    (hU : Published 1 10 growthRate U G R (pool 1 10 growthRate))
    (hs : 32 ≤ s) (hf : floorLevel 1 10 growthRate ≤ s)
    (hb : 0 < b) (ht : 0 < T) (h : (b:ℝ) ≤ Real.exp (2*T)) :
    let S := device U s b T
    S.1 + S.2.length + (dagger S.2).length ≤
      b^2 * (b^3 * (G+2*(G+G*R)).eval (scale 4 * (s*T))) := by
  have cert := hU.certify _ _ _ (device_range hs hf hb ht h)
  exact cert.total hb (by rw [sq]) (show 0 < b^2 by positivity) le_rfl (le_refl b)

end FourierSchur.ExteriorMask

end
end

-- Exterior Dual Addresses
section

/-! A sparse row carries a single exterior mode and w remaining wires.
Only the m payload bits in the expanded directory are made active. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.ExteriorDual
open Model Model.Generation NandCompiler
open EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open SmallUniform (bitNot not_run uniform_not uniform_range indexed)
open SmallEraseTM (parameters)
open OriginalAlphabet.GridPrinter (fadd fmul)
open scoped Classical Real
variable {n r k p : ℕ}

open OriginalAlphabet OriginalAlphabet.Retained
open Twos.Phase (program)
open PulseSlot.Signed (decode)
open GridFlagAux (pack_surj pack_turn split_ket)
open Control (pack flat place promote place_length pack_promote)
open BinaryQFT (localLayout oneWire layout_active)
open ShuffleLift (slot slot_run slot_ket)

open BitCircuit (width code)
open GridFlagAux (turn)
open PulseCompact (beside)

namespace Sparse
open DigitalPulse.Edge
open PulseSparse (Frame opened blocked)
open RoutingRecord (Word)
open PulseAddress.Bank (bank run_bank length_bank)
open GridTensorCore (state)
open Hot (rows)
variable {m w o R K : ℕ}

def rowWire (h : o+m ≤ R) (i : Fin m) : Fin (w+1) → Fin (R+m*w) :=
  Fin.cases ⟨o+i.val,by omega⟩
    fun j : Fin w => Fin.natAdd R (finProdFinEquiv (i,j))

theorem row_zero (h : o+m ≤ R) (i : Fin m) :
    (rowWire (w:=w) h i 0).val = o+i.val := rfl

theorem row_next (h : o+m ≤ R) (i : Fin m) (j : Fin w) :
    rowWire h i j.succ = Fin.natAdd R (finProdFinEquiv (i,j)) := rfl

theorem row_inj (h : o+m ≤ R) :
    Function.Injective (fun x : Fin m × Fin (w+1) => rowWire h x.1 x.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  cases a using Fin.cases <;> cases b using Fin.cases
  · have v := congrArg Fin.val e
    simp only [row_zero] at v
    rw [Fin.ext (Nat.add_left_cancel v)]
  · have v := congrArg Fin.val e
    simp only [row_zero,row_next,Fin.val_natAdd] at v
    omega
  · have v := congrArg Fin.val e
    simp only [row_zero,row_next,Fin.val_natAdd] at v
    omega
  · simp only [row_next] at e
    have he := finProdFinEquiv.injective (Fin.natAdd_injective _ _ e)
    simp_all

def live (h : o+m ≤ R) (w : ℕ) : Fin (m*(w+1)) ↪ Fin (R+m*w) :=
  ⟨_, (row_inj (w:=w) h).comp finProdFinEquiv.symm.injective⟩

theorem live_at (h : o+m ≤ R) (i : Fin m) (a : Fin (w+1)) :
    live h w (finProdFinEquiv (i,a)) = rowWire h i a := by
  simp [live]

end Sparse
end FourierSchur.ExteriorDual

end
end
