import Reference.TensorPowers.SegmentRoute
import Reference.CircuitAssembly.RowRead
import Reference.Uniformity.GeneratedCircuits
import Reference.AlphabetCircuits.DensePair
import Reference.QueryCircuits.QueryScanSort

-- Main Tensor Segment Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem base_fit (hl : s ≤ l) (i : ℕ) : base l s i+s ≤ l := by sorry

theorem base_eq (hi : i < l/s) : base l s i = i*s := by sorry

abbrev bank (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l) (N : ℕ) :=
  slabSpace hp ha hs (base_fit hl 0) N

def leaf (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    (T : Circuit N) (i : ℕ) : Circuit (bank hp ha hs hl N) :=
  repack (slab_same hp ha hs (base_fit hl i) (base_fit hl 0) N) (slab hp ha hs (base_fit hl i) T)

def batch (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    (T : Circuit N) : Circuit (bank hp ha hs hl N) :=
  (List.range (l/s)).flatMap (leaf hp ha hs hl T)

theorem leaf_pos (T : Circuit N) (i : ℕ) : 0 < (leaf hp ha hs hl T i).length := by sorry

theorem leaf_cost (T : Circuit N) (i : ℕ) :
    bank hp ha hs hl N + (leaf hp ha hs hl T i).length ≤ N + T.length + rent l a p := by sorry

theorem many_cost {C : ℕ → Circuit N} (h : ∀ i, 0 < (C i).length ∧ N+(C i).length ≤ k) :
    t ≤ ((List.range t).flatMap C).length ∧
      N*t + ((List.range t).flatMap C).length ≤ t*k := by sorry

theorem batch_cost (T : Circuit N) :
    l/s ≤ (batch hp ha hs hl T).length ∧
      bank hp ha hs hl N + (batch hp ha hs hl T).length ≤ (l/s)*(N+T.length+rent l a p) := by sorry

theorem walk_leaf {T : Circuit N} (ht : acts s p d ha T ε) (he : 0 ≤ ε) (hi : i < l/s) :
    Walk l p d ha (i*s) (i*s+s) (leaf hp ha hs hl T i) ε := by sorry

theorem walk_batch {T : Circuit N} (ht : acts s p d ha T ε) (he : 0 ≤ ε) :
    Walk l p d ha 0 (l/s*s) (batch hp ha hs hl T) (((l/s:ℕ):ℝ)*ε) := by sorry

end Segment

end FourierSchur.MainTensor

end
end

-- Main Tensor Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem square_pos (ha : 2 ≤ a) : 0 < a^2 := by sorry

theorem first_pos (ha : 2 ≤ a) (s : ℕ) : 0 < first a s := by sorry

theorem first_le (a s : ℕ) : first a s ≤ a^2 := by sorry

theorem first_fast (ha : Fast f) (hs : Fast g) :
    Fast (fun z => first (f z) (g z)) := by sorry

theorem price_zero (f : ℕ → ℕ → ℝ) : price f 0 = 0 := by sorry

theorem price_eq (f : ℕ → ℕ → ℝ) (k : ℕ) :
    price f k = 4*(if k ≤ 1 then 0 else f k k) := by sorry

theorem price_packed (f : ℕ → ℕ → ℝ) (a s : ℕ) :
    packed (price f) s (a^2) = invoice f (tensorCalls s a) := by sorry

theorem first_packed (ha : 2 ≤ a) (s : ℕ) (f : ℕ → ℕ → ℝ) :
    packed (price f) (first a s) (a^2) = invoice f (tensorCalls (max 1 s) a) := by sorry

def ordinary (f : ℕ → ℝ) (a s : ℕ) :=
  packed f (first a s) (a^2)

theorem packed_sum (ha : 2 ≤ a) (s : ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    packed (fun k => price f k + g k) (first a s) (a^2) =
      invoice f (tensorCalls (max 1 s) a) + ordinary g a s := by sorry

theorem ordinary_const (ha : 2 ≤ a) (s : ℕ) (hδ : 0 ≤ δ) :
    ordinary (fun _ => δ) a s ≤
      (((a^2/(max 1 s):ℕ):ℝ)+1)*δ + δ := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Small (fun i => scale (f i) (g i)) := by sorry

theorem cutoff_small (ha : Fast f) (hq : Fast g) :
    Small (fun i => cutoff (f i) (g i)) := by sorry

theorem scale_one (a q : ℕ) : (1:ℝ) ≤ scale a q := by sorry

theorem cutoff_large (a q : ℕ) :
    threshold 1 1 * (scale a q:ℝ) ≤ (cutoff a q:ℝ) := by sorry

theorem cutoff_two (a q : ℕ) : 2 ≤ cutoff a q := by sorry

theorem cutoff_room (a q : ℕ) :
    LinearOccupationSort.bits (a*a) ≤ cutoff a q + 1 := by sorry

theorem scale_high {t : ℕ} (k : ℕ) (h : bits k ≤ t) : (k:ℝ) ≤ Real.exp t := by sorry

theorem scale_dim (a q : ℕ) : (a:ℝ) ≤ Real.exp (1 * (scale a q:ℝ)) := by sorry

theorem scale_accuracy (a : ℕ) (hq : 0 < q) :
    Real.exp (-(1:ℝ) * (scale a q:ℝ)) ≤ 1/(q:ℝ) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Segment Batch TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Fast (fun z => base (L z) (S z) (f z)) := by sorry

theorem leaf_uniform (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (ht : Uniform parameters f T) (hi : Fast g) :
    Uniform parameters (fun z => bank (hp z) (ha z) (hs z) (hl z) (f z))
      (fun z => leaf (hp z) (ha z) (hs z) (hl z) (T z) (g z)) := by sorry

theorem batch_uniform (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (ht : Uniform parameters f T) :
    Uniform parameters (fun z => bank (hp z) (ha z) (hs z) (hl z) (f z))
      (fun z => batch (hp z) (ha z) (hs z) (hl z) (T z)) := by sorry

theorem bank_fast (hL : Fast L) (hA : Fast A) (hP : Fast P) (hS : Fast S)
    (hf : Fast f) :
    Fast (fun z => bank (hp z) (ha z) (hs z) (hl z) (f z)) := by sorry

end Segment

end FourierSchur.MainTensor

end
end
