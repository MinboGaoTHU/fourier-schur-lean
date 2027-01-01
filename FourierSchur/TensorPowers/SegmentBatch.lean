import FourierSchur.TensorPowers.SegmentRoute
import FourierSchur.CircuitAssembly.RowRead
import FourierSchur.Uniformity.GeneratedCircuits
import FourierSchur.AlphabetCircuits.DensePair
import FourierSchur.QueryCircuits.QueryScanSort

-- Main Tensor Segment Batch
section

/-! All full intervals use one register. The clipped offset makes the binary row generator total. -/

set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

namespace Segment
open Tableaux (Word)
open Matrix
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

variable (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)

def base (l s i : ℕ) := min (i*s) (l-s)

theorem base_fit (hl : s ≤ l) (i : ℕ) : base l s i+s ≤ l := by
  unfold base
  omega

theorem base_eq (hi : i < l/s) : base l s i = i*s := by
  have h : (i+1)*s ≤ l :=
    (Nat.mul_le_mul_right s hi).trans (Nat.div_mul_le_self l s)
  rw [Nat.succ_mul] at h
  exact min_eq_left (by omega)

abbrev bank (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l) (N : ℕ) :=
  slabSpace hp ha hs (base_fit hl 0) N

def leaf (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    (T : Circuit N) (i : ℕ) : Circuit (bank hp ha hs hl N) :=
  repack (slab_same hp ha hs (base_fit hl i) (base_fit hl 0) N) (slab hp ha hs (base_fit hl i) T)

def batch (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    (T : Circuit N) : Circuit (bank hp ha hs hl N) :=
  (List.range (l/s)).flatMap (leaf hp ha hs hl T)

theorem leaf_pos (T : Circuit N) (i : ℕ) : 0 < (leaf hp ha hs hl T i).length :=
  by
    rw [leaf,repack_length]
    exact slab_pos hp ha hs (base_fit hl i) T

theorem leaf_cost (T : Circuit N) (i : ℕ) :
    bank hp ha hs hl N + (leaf hp ha hs hl T i).length ≤ N + T.length + rent l a p :=
  by
    rw [leaf,repack_length,bank,slab_same hp ha hs (base_fit hl 0) (base_fit hl i)]
    exact slab_cost hp ha hs (base_fit hl i) T

theorem many_cost {C : ℕ → Circuit N} (h : ∀ i, 0 < (C i).length ∧ N+(C i).length ≤ k) :
    t ≤ ((List.range t).flatMap C).length ∧
      N*t + ((List.range t).flatMap C).length ≤ t*k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
      Nat.mul_succ,Nat.succ_mul]
    have := h t
    omega

theorem batch_cost (T : Circuit N) :
    l/s ≤ (batch hp ha hs hl T).length ∧
      bank hp ha hs hl N + (batch hp ha hs hl T).length ≤ (l/s)*(N+T.length+rent l a p) := by
  have h := many_cost (t:=l/s) (C:=leaf hp ha hs hl T)
    (fun i => ⟨leaf_pos hp ha hs hl T i,leaf_cost hp ha hs hl T i⟩)
  exact ⟨h.1,(Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.div_pos hl hs)) _).trans h.2⟩

theorem walk_leaf {T : Circuit N} (ht : acts s p d ha T ε) (he : 0 ≤ ε) (hi : i < l/s) :
    Walk l p d ha (i*s) (i*s+s) (leaf hp ha hs hl T i) ε := by
  rw [leaf,← base_eq hi]
  exact repack_walk _ (walk_slab hp ha hs (base_fit hl i) ht he)

theorem walk_batch {T : Circuit N} (ht : acts s p d ha T ε) (he : 0 ≤ ε) :
    Walk l p d ha 0 (l/s*s) (batch hp ha hs hl T) (((l/s:ℕ):ℝ)*ε) := by
  have h := walk_leaf hp ha hs hl ht he (i:=0) (Nat.div_pos hl hs)
  exact Walk.range h.choose (fun i hi => walk_leaf hp ha hs hl ht he hi)

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Invoice
section

/-! Exact four-child recursion cost, also valid above the global length and for capacity zero. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

open RecursionNode (tensorCalls invoice invoice_tensor)
open Recursion (packed)
variable {s : ℕ}

def first (a s : ℕ) := min (max 1 s) (a^2)
def price (f : ℕ → ℕ → ℝ) (k : ℕ) := (multiplicity k:ℝ) * f k k

theorem square_pos (ha : 2 ≤ a) : 0 < a^2 := by
  have : 0 < a := by omega
  positivity

theorem first_pos (ha : 2 ≤ a) (s : ℕ) : 0 < first a s :=
  lt_min (le_max_left 1 s) (square_pos ha)

theorem first_le (a s : ℕ) : first a s ≤ a^2 := min_le_right (max 1 s) (a^2)

theorem first_fast (ha : Fast f) (hs : Fast g) :
    Fast (fun z => first (f z) (g z)) := by
  unfold first
  simp only [sq]
  exact min_binary (max_fast (fast_const 1) hs) (nprod ha ha)

theorem price_zero (f : ℕ → ℕ → ℝ) : price f 0 = 0 := by
  simp [price,multiplicity]

theorem price_eq (f : ℕ → ℕ → ℝ) (k : ℕ) :
    price f k = 4*(if k ≤ 1 then 0 else f k k) := by
  unfold price multiplicity
  by_cases h : k < 2
  · simp [h,show k ≤ 1 by omega]
  · simp [h,show ¬ k ≤ 1 by omega]

theorem price_packed (f : ℕ → ℕ → ℝ) (a s : ℕ) :
    packed (price f) s (a^2) = invoice f (tensorCalls s a) := by
  rw [invoice_tensor]
  simp only [packed,price_eq]
  ring

theorem first_packed (ha : 2 ≤ a) (s : ℕ) (f : ℕ → ℕ → ℝ) :
    packed (price f) (first a s) (a^2) = invoice f (tensorCalls (max 1 s) a) := by
  rw [← price_packed]
  unfold first
  by_cases h : max 1 s ≤ a^2
  · rw [min_eq_left h]
  have hh : a^2 < max 1 s := lt_of_not_ge h
  rw [min_eq_right hh.le]
  simp [packed,Nat.div_self (square_pos ha),Nat.div_eq_of_lt hh,Nat.mod_eq_of_lt hh,price_zero]

def ordinary (f : ℕ → ℝ) (a s : ℕ) :=
  packed f (first a s) (a^2)

theorem packed_sum (ha : 2 ≤ a) (s : ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    packed (fun k => price f k + g k) (first a s) (a^2) =
      invoice f (tensorCalls (max 1 s) a) + ordinary g a s := by
  rw [← first_packed ha]
  unfold ordinary packed
  ring

theorem ordinary_const (ha : 2 ≤ a) (s : ℕ) (hδ : 0 ≤ δ) :
    ordinary (fun _ => δ) a s ≤
      (((a^2/(max 1 s):ℕ):ℝ)+1)*δ + δ := by
  unfold ordinary packed first
  by_cases h : max 1 s ≤ a^2
  · rw [min_eq_left h]
    linarith
  have hh := lt_of_not_ge h
  rw [min_eq_right hh.le,Nat.div_self (square_pos ha),Nat.div_eq_of_lt hh]
  simp

end FourierSchur.MainTensor

end
end

-- Main Tensor Scale
section

/-! Binary precision and oscillator cutoff for an arbitrary reciprocal accuracy. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

open SmallValid (bits)
open LabelConversion (digits)
open ShearEndEncoder (threshold)

def scale (a q : ℕ) := bits a + digits q + 1
def cutoff (a q : ℕ) := (⌈threshold 1 1⌉₊ + 3) * scale a q

theorem scale_small (ha : Fast f) (hq : Fast g) :
    Small (fun i => scale (f i) (g i)) :=
  ((small_index.comp ha).add (SmallEraseTM.bits_small.comp hq)).add (Small.const 1)

theorem cutoff_small (ha : Fast f) (hq : Fast g) :
    Small (fun i => cutoff (f i) (g i)) :=
  (Small.const _).mul (scale_small ha hq)

theorem scale_one (a q : ℕ) : (1:ℝ) ≤ scale a q := by
  exact_mod_cast Nat.succ_pos _

theorem cutoff_large (a q : ℕ) :
    threshold 1 1 * (scale a q:ℝ) ≤ (cutoff a q:ℝ) := by
  rw [cutoff,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (by push_cast; linarith)) (by positivity)

theorem cutoff_two (a q : ℕ) : 2 ≤ cutoff a q := by
  have h : 1 ≤ scale a q := Nat.succ_pos _
  exact le_trans (by omega : 2 ≤ ⌈threshold 1 1⌉₊ + 3) (Nat.le_mul_of_pos_right _ h)

theorem cutoff_room (a q : ℕ) :
    LinearOccupationSort.bits (a*a) ≤ cutoff a q + 1 := by
  have h : LinearOccupationSort.bits (a*a) ≤ bits a + bits a + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ,pow_add,mul_comm _ 2]
    have hb : a ≤ 2^(bits a) := Nat.le_pow_clog (by decide) _
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb)
  have h' : 3 * scale a q ≤ cutoff a q :=
    Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  unfold scale at h'
  omega

theorem scale_high {t : ℕ} (k : ℕ) (h : bits k ≤ t) : (k:ℝ) ≤ Real.exp t := by
  have hk : k ≤ 2^t := (Nat.le_pow_clog (by decide : 1 < 2) k).trans
    (Nat.pow_le_pow_right (by decide) h)
  have hn : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply le_trans (b:=(2:ℝ)^t) (by exact_mod_cast hk)
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) hn t

theorem scale_dim (a q : ℕ) : (a:ℝ) ≤ Real.exp (1 * (scale a q:ℝ)) := by
  rw [one_mul]
  exact scale_high a (by unfold scale;omega)

theorem scale_accuracy (a : ℕ) (hq : 0 < q) :
    Real.exp (-(1:ℝ) * (scale a q:ℝ)) ≤ 1/(q:ℝ) := by
  rw [neg_one_mul,Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact scale_high q (by
    have h : bits q ≤ digits q := Nat.clog_mono_right 2 (Nat.le_succ _)
    unfold scale
    omega)

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Batch TM
section

/-! A positive number of full-capacity calls, including all indexed reversible routing. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open SchurFront (VariableInput)
open TensorCall (Input Sample controlled exactInput exactOutput)
open ShearGatesWords (Block)
open DigitalPulse.Edge.Binary (matrix result)
open scoped Classical ShearGatesPhysical
variable {m n N i j t l a p d k q : ℕ} {δ η ε : ℝ}
variable {f g h u b : ℕ → ℕ}

namespace Segment
open Tableaux (Word)
open Matrix
open DigitalPulse.Edge.Series.Tests.Factors (act tensor Table multiply mass identity)
open ShearGatesAccuracy (target)
open ShearGatesNumbers (decode)
open scoped Matrix.Norms.L2Operator
variable {o s r : ℕ}

open NandCompiler (join ket join_left join_right left right)
open BitCircuit (code)
open SmallValid (bits)
open LabelConversion (digits)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub nat_lt)
variable {w z : ℕ} {O S L A P R : ℕ → ℕ}

variable {hp : ∀ z, 0 < P z} {ha : ∀ z, 2 ≤ A z} {hs : ∀ z, 0 < S z}
    {hl : ∀ z, S z ≤ L z}
    {T : ∀ z, Circuit (f z)}

theorem base_fast (hL : Fast L) (hS : Fast S) (hf : Fast f) :
    Fast (fun z => base (L z) (S z) (f z)) :=
  min_fast.comp ((nprod hf hS).pair (nat_sub.comp (hL.pair hS)))

theorem leaf_uniform (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (ht : Uniform parameters f T) (hi : Fast g) :
    Uniform parameters (fun z => bank (hp z) (ha z) (hs z) (hl z) (f z))
      (fun z => leaf (hp z) (ha z) (hs z) (hl z) (T z) (g z)) := by
  unfold bank leaf
  apply repack_uniform
  exact slab_uniform (hp:=hp) (ha:=ha) (hs:=hs) (ho:=fun z => base_fit (hl z) (g z))
    hL hA hP (base_fast hL hS hi) hS ht

theorem batch_uniform (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (ht : Uniform parameters f T) :
    Uniform parameters (fun z => bank (hp z) (ha z) (hs z) (hl z) (f z))
      (fun z => batch (hp z) (ha z) (hs z) (hl z) (T z)) := by
  apply positive_rows (fun z => leaf (hp z) (ha z) (hs z) (hl z) (T z))
    (TMDiv.nat_div.comp (hL.pair hS))
    (fun z => (batch_cost (hp z) (ha z) (hs z) (hl z) (T z)).1)
    (fun z => Nat.div_pos (hl z) (hs z))
    (leaf_uniform hL hA hP hS ht (fast_const 0))
  have hu := TMPair.unpair.fst
  exact leaf_uniform (hL.comp hu) (hA.comp hu) (hP.comp hu) (hS.comp hu)
    (uniform_reindex ht hu) TMPair.unpair.snd

theorem bank_fast (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (hf : Fast f) :
    Fast (fun z => bank (hp z) (ha z) (hs z) (hl z) (f z)) :=
  slab_fast hL hA hP (base_fast hL hS (fast_const 0)) hS hf

end Segment

end FourierSchur.MainTensor

end
end
