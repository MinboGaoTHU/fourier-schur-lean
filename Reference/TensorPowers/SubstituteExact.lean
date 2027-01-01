import Reference.CircuitAssembly.Dense01
import Reference.Workspace.Step
import Reference.Uniformity.PositiveVariableMiddlePrepare
import Reference.Interactions.SharePulse
import Reference.Uniformity.PositiveVariableMiddleSplit
import Reference.ExteriorPowers.WireOperations
import Reference.AlphabetCircuits.CoherentBound
import Reference.AlphabetCircuits.ClockFan
import Reference.PulseGeneration.Trace
import Reference.CircuitAssembly.Budget
import Reference.Workspace.Rate
import Reference.Interactions.LedgerChosen

-- Main Tensor Substitute Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact substitution identities. Replacing all child calls by the empty
gate list on the base Fourier register removes exactly their printed lengths.
This separates the recursive gate charge from the peak-width estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open SchurSlice (W)
open RecursionNode (tensorCalls invoice)
open scoped Classical
variable {a p d s v l i q m n m' n' : ℕ} {τ : ℝ} (F : Shears τ) (D : MainCount.Driver)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))

def bare (_ : pvParameter) := 0
def omitted (x : pvParameter) : Circuit (W x.1+bare x) := []
def childLength (U : ∀ x : pvParameter, Circuit (W x.1+B x)) (a q l : ℕ) :=
  multiplicity l * (U (l,a,3*q)).length

theorem select_count (u : Bool) (C : Circuit m) (G : Circuit n) :
    (pvSelect u C G).length = if u then C.length else G.length := by sorry

theorem bypass_exact (l : ℕ) (ha : 2 ≤ a) (hq : 10 ≤ q) :
    2*(pvBypass U (l,a,q)).length =
      2*(pvBypass omitted (l,a,q)).length + childLength U a q l := by sorry

theorem row_exact (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) :
    (row F D U hl ha hp d q).length =
      (row F D omitted hl ha hp d q).length + childLength U a q l := by sorry

namespace Segment

theorem leaf_delta (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    {C : Circuit n} {C' : Circuit n'} {x : ℕ} (hc : C.length = C'.length+x) (i : ℕ) :
    (leaf hp ha hs hl C i).length = (leaf hp ha hs hl C' i).length+x := by sorry

theorem repeated_delta {C : ℕ → Circuit n} {C' : ℕ → Circuit n'} {x : ℕ}
    (hc : ∀ i, (C i).length = (C' i).length+x) (t : ℕ) :
    ((List.range t).flatMap C).length = ((List.range t).flatMap C').length+t*x := by sorry

theorem finish_length (u : Bool) (C : Circuit n) (G : Circuit m) :
    (finish u C G).length = C.length + if u then G.length else 0 := by sorry

theorem strip_delta (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    {C : Circuit n} {C' : Circuit n'} {G : Circuit m} {G' : Circuit m'} {x y : ℕ}
    (hc : C.length = C'.length+x) (hg : G.length = G'.length+y) :
    (strip hp ha hs hl C G).length =
      (strip hp ha hs hl C' G').length + (l/s*x + if hasRest l s then y else 0) := by sorry

end Segment

open Segment (part part_pos hasRest last_equal)

theorem substitute_exact (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) (s : ℕ) :
    ((substitute F D U ha hp d q s).length:ℝ) =
      ((substitute F D omitted ha hp d q s).length:ℝ) +
        invoice (fun i _ => ((U (i,a,3*q)).length:ℝ)) (tensorCalls (max 1 s) a) := by sorry

theorem substitute_exact_inverse (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) (s : ℕ) :
    ((dagger (substitute F D U ha hp d q s)).length:ℝ) =
      ((dagger (substitute F D omitted ha hp d q s)).length:ℝ) +
        invoice (fun i _ => ((U (i,a,3*q)).length:ℝ)) (tensorCalls (max 1 s) a) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single polynomial pays for every non-recursive operation in each
segment, including both boundary permutations, the frame and the bypass.
The remaining sum is over the precise recursive call list. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open MainCount (Driver)
open Segment (stripSpace strip part part_pos part_le first_mem part_mem child_mem rent)
open RecursionNode (tensorCalls segmentList invoice)
open scoped Classical
variable {l a p d q s : ℕ} {τ : ℝ} (F : Shears τ) (D : Driver)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H P E Q S L : ℕ → ℕ}

open ElementarySize (IsPolynomial)

theorem local_fee_bound (ha : 2 ≤ a) (hτ : Rank.omega < τ) (hl : l ≤ a^2) (p q : ℕ) :
    ((bodyCharge l a p q + rent (a^2) a p:ℕ):ℝ) ≤
      (a:ℝ)^τ * (localFee (radix a p q):ℝ) := by sorry

theorem substitute_price (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {a p d q : ℕ} (ha : 2 ≤ a) (hp : 0 < p), d ≤ p → 10 ≤ q → ∀ s,
      ((substitution F D B ha hp d q s + (substitute F D U ha hp d q s).length:ℕ):ℝ) ≤
        invoice (fun k _ => childFee U a q k) (tensorCalls (max 1 s) a) +
          (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (G (radix a p q):ℝ)) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The printer works on all binary requests. Both rows are generated by
composition, then the serial batch and the optional final row are wired. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open MainCount (Driver)
open Segment (stripSpace strip part part_pos part_le first_mem part_mem child_mem rent)
open RecursionNode (tensorCalls segmentList invoice)
open scoped Classical
variable {l a p d q s : ℕ} {τ : ℝ} (F : Shears τ) (D : Driver)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H P E Q S L : ℕ → ℕ}

open Shears (shearWidth_fast shear_print)

theorem row_width_fast (hL : Fast L) (hA : Fast H) (hP : Small P) (hD : Small E)
    (hQ : Fast Q) (ha : ∀ z, 2 ≤ H z) (hp : ∀ z, 0 < P z)
    (hb : Fast (fun z => B (pvOpen z))) :
    Fast (fun z => rowWidth F D B (L z) (ha z) (hp z) (E z) (Q z)) := by sorry

theorem row_uniform (hL : Fast L) (hA : Fast H) (hP : Small P) (hD : Small E)
    (hQ : Fast Q) (hl : ∀ z, 0 < L z) (ha : ∀ z, 2 ≤ H z) (hp : ∀ z, 0 < P z)
    (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform parameters (fun z => rowWidth F D B (L z) (ha z) (hp z) (E z) (Q z))
      (fun z => row F D U (hl z) (ha z) (hp z) (E z) (Q z)) := by sorry

theorem substitution_fast (hA : Fast H) (hP : Small P) (hD : Small E) (hQ : Fast Q) (hS : Fast S)
    (ha : ∀ z, 2 ≤ H z) (hp : ∀ z, 0 < P z) (hb : Fast (fun z => B (pvOpen z))) :
    Fast (fun z => substitution F D B (ha z) (hp z) (E z) (Q z) (S z)) := by sorry

theorem substitute_uniform (hA : Fast H) (hP : Small P) (hD : Small E) (hQ : Fast Q) (hS : Fast S)
    (ha : ∀ z, 2 ≤ H z) (hp : ∀ z, 0 < P z) (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform parameters (fun z => substitution F D B (ha z) (hp z) (E z) (Q z) (S z))
      (fun z => substitute F D U (ha z) (hp z) (E z) (Q z) (S z)) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Correctness of the segmented substitution on the ordered matrix and letter
registers. Precision is charged to the actual multiplicity list, with the
length-zero and length-one cases supplied locally. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open MainCount (Driver)
open Segment (stripSpace strip part part_pos part_le first_mem part_mem child_mem rent)
open RecursionNode (tensorCalls segmentList invoice)
open scoped Classical
variable {l a p d q s : ℕ} {τ : ℝ} (F : Shears τ) (D : Driver)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H P E Q S L : ℕ → ℕ}

open Shears (shear_ok)
open DigitalPulse.Edge.Dispatch.Coordinate.Inline (Valid)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)

theorem row_ok (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ)
    (hlt : l ≤ a^2) (hq : 10 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : 2 ≤ l → pvShort l a (U (l,a,3*q)) δ) :
    acts l p d ha (row F D U hl ha hp d q) ((multiplicity l:ℝ)*δ + 9/(q:ℝ)) := by sorry

theorem substitute_ok (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) (s : ℕ)
    {err : ℕ → ℕ → ℝ} (he : ∀ k, 0 ≤ err k k)
    (hu : ∀ k, (k,k) ∈ tensorCalls (max 1 s) a → pvShort k a (U (k,a,3*q)) (err k k)) :
    acts (a^2) p d ha (substitute F D U ha hp d q s)
      (invoice err (tensorCalls (max 1 s) a) + ordinary (fun _ => 9/(q:ℝ)) a s) := by sorry

theorem flat_limit (ha : 2 ≤ a) (s q : ℕ) :
    invoice (fun _ _ => 1/((3*q:ℕ):ℝ)) (tensorCalls (max 1 s) a) +
      ordinary (fun _ => 9/(q:ℝ)) a s ≤ (((a^2/max 1 s:ℕ):ℝ)+2) * (12/(q:ℝ)) := by sorry

theorem substitute_at (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ)
    (hu : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a →
      pvShort i a (U (i,a,3*target a s v)) (1/((3*target a s v:ℕ):ℝ))) :
    acts (a^2) p d ha (substitute F D U ha hp d (target a s v) s) ((2:ℝ)^v)⁻¹ := by sorry

theorem substitute_valid (ha : 2 ≤ a) (d s : ℕ)
    (hu : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a →
      pvShort i a (U (i,a,3*target a s d)) (1/((3*target a s d:ℕ):ℝ))) :
    Valid ha d (substitute F D U ha (by omega : 0 < fractionAt d + 3)
      (fractionAt d) (target a s d) s) ((2:ℝ)^d)⁻¹ := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Peak width of Algorithm 8.1. The full segments reuse a register.
The final interval consumes its own register only when nonempty.
No factor from the number of intervals occurs in this bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open MainCount (Driver)
open Segment (stripSpace strip part part_pos part_le first_mem part_mem child_mem rent)
open RecursionNode (tensorCalls segmentList invoice)
open scoped Classical
variable {l a p d q s : ℕ} {τ : ℝ} (F : Shears τ) (D : Driver)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H P E Q S L : ℕ → ℕ}

open Shears (shearWidth)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open LabelConversion (digits)
open ElementarySize (IsPolynomial index const)
open ShearEndEncoder (threshold)
open Segment (slabSpace slab_cost base_fit last_fit last_pos hasRest)
variable {v b w R : ℕ}

def depthArg (r : ℕ) := 7*r+8 + (⌈threshold 1 1⌉₊ + 3)*(4*r+7) + r + 2
def tapeFee (b w r : ℕ) := 2*(4*b+w+localFee (depthArg r))

theorem depthArg_poly : IsPolynomial depthArg := by sorry

theorem tapeFee_poly {f g : ℕ → ℕ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun r => tapeFee (f r) (g r) r) := by sorry

theorem depthArg_bound (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) :
    radix a (fractionAt v+3) (target a s v) ≤ depthArg R := by sorry

theorem row_width (B : pvParameter → ℕ) (ha : 2 ≤ a) (hp : 0 < p) (hl : 0 < l)
    (ht : l ≤ a^2) (hq : 10 ≤ q) (d : ℕ) :
    rowWidth F D B l ha hp d q + rent (a^2) a p ≤
      multiplicity l * B (l,a,3*q) + shearWidth F D ha hp (cutoff_two a q) l d +
        a^2 * localFee (radix a p q) := by sorry

theorem slab_width {o : ℕ} (ha : 2 ≤ a) (hp : 0 < p) (hl : 0 < l) (ho : o+l ≤ a^2)
    (m : ℕ) : slabSpace hp ha hl ho m ≤ m + rent (a^2) a p := by sorry

theorem substitution_width (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) (s : ℕ)
    (hb : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a → B (i,a,3*q) ≤ b)
    (hw : ∀ k, 0 < k → k ≤ a^2 → shearWidth F D ha hp (cutoff_two a q) k d ≤ w) :
    substitution F D B ha hp d q s ≤
      2*(4*b + w + a^2 * localFee (radix a p q)) := by sorry

theorem substitution_fit (ha : 2 ≤ a) (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R)
    (hb : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a → B (i,a,3*target a s v) ≤ a^2*b)
    (hw : ∀ k, 0 < k → k ≤ a^2 → shearWidth F D ha (by omega : 0 < fractionAt v+3)
      (cutoff_two a (target a s v)) k (fractionAt v) ≤ a^2*w) :
    substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v) (target a s v) s ≤
      a^2 * tapeFee b w R := by sorry

theorem compact_width (hF : F.Compact D) (P : Polynomial ℕ) :
    ∃ G : Polynomial ℕ, ∀ {B : pvParameter → ℕ} {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      (∀ i, (i,i) ∈ tensorCalls (max 1 s) a → B (i,a,3*target a s v) ≤ a^2 * P.eval R) →
      substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v) (target a s v) s ≤
        a^2 * G.eval R := by sorry

end FourierSchur.MainTensor

end
end

-- Main Install Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The section 7 interface for the segmented section 8 program. The binary
request remains the fan key. The order of the matrix and the variable-length
word, and both directions of the clean action, are those of the physical list. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainInstall.Tensor
open Model Model.Generation EffectiveLibraryBits
open SmallUniform (pvParameter pvOpen pvShort pvOracle polynomial_fast max_fast fast_power)
open SmallEraseTM (parameters)
open A2TM (Small)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open OriginalAlphabet OriginalAlphabet.ClockLift
open Fan.Request (depth depth_fast level)
open ClockLift.Request (capacity capacity_fast allowance accurate guaranteed)
open Device (cap)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open MainTensor (substitution substitute target target_fast substitute_at)
open RecursionNode (tensorCalls)
variable {τ : ℝ} (F : MainTensor.Shears τ) (D : MainCount.Driver)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1 + B x))
variable {S : ℕ → ℕ} (P : Polynomial ℕ) {z : ℕ} {A a : ℝ}

def radius (z d : ℕ) := max d (Nat.clog 2 (capacity z))
def allot (P : Polynomial ℕ) (z d : ℕ) := (capacity z)^2 * P.eval (radius z d)
def quota (S : ℕ → ℕ) (z d : ℕ) := target (capacity z) (S z) d

theorem positive (d : ℕ) : 0 < fractionAt d+3 := by sorry

def rawWidth (B : pvParameter → ℕ) (S : ℕ → ℕ) (z d : ℕ) :=
  substitution F D B (cap z) (positive d) (fractionAt d) (quota S z d) (S z)

def raw (S : ℕ → ℕ) (z d : ℕ) : Circuit (rawWidth F D B S z d) :=
  substitute F D U (cap z) (positive d) (fractionAt d) (quota S z d) (S z)

def width (B : pvParameter → ℕ) (S : ℕ → ℕ) (P : Polynomial ℕ) (A a : ℝ) (z : ℕ) :=
  Meter.span (rawWidth F D B S z (depth A a z)) (allot P z (depth A a z))

def program (S : ℕ → ℕ) (P : Polynomial ℕ) (A a : ℝ) (z : ℕ) :
    Circuit (width F D B S P A a z) :=
  Meter.pad (allot P z (depth A a z)) (depth A a z) (raw F D U S z (depth A a z))

theorem length (S : ℕ → ℕ) (A a : ℝ) (z : ℕ) :
    (program F D U S P A a z).length =
      2*(depth A a z+1) + (raw F D U S z (depth A a z)).length := by sorry

def Children (S : ℕ → ℕ) (z d : ℕ) : Prop :=
  ∀ i, (i,i) ∈ tensorCalls (max 1 (S z)) (capacity z) →
    pvShort i (capacity z) (U (i,capacity z,3*quota S z d)) (1/((3*quota S z d:ℕ):ℝ))

theorem children_of_oracle (h : pvOracle U) (S : ℕ → ℕ) (z d : ℕ) :
    Children U S z d := by sorry

theorem acts (h : Children U S z (depth A a z)) :
    let d := depth A a z
    MainTensor.acts ((capacity z)^2) (fractionAt d+3) (fractionAt d) (cap z)
      (program F D U S P A a z) ((2:ℝ)^d)⁻¹ := by sorry

theorem tolerance (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (hL : 240 ≤ level z) :
    ((2:ℝ)^depth A a z)⁻¹ ≤ allowance A a z := by sorry

theorem correct (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (hL : 240 ≤ level z)
    (h : Children U S z (depth A a z)) :
    accurate A a z hL (program F D U S P A a z) := by sorry

theorem controlled {Z : DigitalPulse.Arithmetic.Request → ℤ}
    (hZ : ClockLift.Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*level z))
    (h : Children U S z (depth A a z)) :
    guaranteed Z A a z H.1 (program F D U S P A a z) := by sorry

theorem allot_fast (A a : ℝ) : Fast (fun z => allot P z (depth A a z)) := by sorry

open Meter (base count base_fast count_small)
theorem frac_small : Small (fun y => fractionAt (count y)) := by sorry

theorem quota_fast (hs : Fast S) : Fast (fun y => quota S (base y) (count y)) := by sorry

theorem expanded_size (hs : Fast S) (hb : Fast (fun y => B (pvOpen y))) :
    Fast (fun y => rawWidth F D B S (base y) (count y)) := by sorry

theorem expanded_print (hs : Fast S) (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform parameters (fun y => rawWidth F D B S (base y) (count y))
      (fun y => raw F D U S (base y) (count y)) := by sorry

theorem generated (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Uniform params (fun x => W x.1+B x) U) (A a : ℝ) :
    Uniform parameters (width F D B S P A a) (program F D U S P A a) := by sorry

end FourierSchur.MainInstall.Tensor

end
end

-- Main Tensor Root Width
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The generated Fourier family has a small workspace even when its
non-recursive gate count is large. This bound follows from its actual
wire layout, uniformly over every segment request. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform EffectiveLibraryBits
open SchurSlice (W)
open RecursionNode (tensorCalls)
open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial const index)
open LabelConversion (digits)
open scoped Classical
variable {a i d v s R : ℕ}

theorem psRootExtra_fast : Fast (fun z => psRootExtra (pvOpen z)) := by sorry

theorem root_space (hi : 2 ≤ i) (ht : i ≤ a^2) (s : ℕ)
    (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) :
    psRootExtra (i,a,3*target a s v) ≤ i * rootSpaceFee R := by sorry

theorem child_space (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R)
    (hi : (i,i) ∈ tensorCalls (max 1 s) a) :
    psRootExtra (i,a,3*target a s v) ≤ a^2 * rootSpaceFee R := by sorry

theorem compact_root {τ : ℝ} (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D) :
    ∃ G : Polynomial ℕ, ∀ {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      substitution F D psRootExtra ha (by omega : 0 < fractionAt v+3)
        (fractionAt v) (target a s v) s ≤ a^2 * G.eval R := by sorry

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical order and degree bounds at the actual precision selected by
the dense pulse printer. The polynomial is independent of the recursive
family. In the width estimate there is no interval multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.MainTensor
open Model Model.Generation SmallUniform EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open MainCount (Driver)
open Segment (stripSpace strip part part_pos part_le first_mem part_mem child_mem rent)
open RecursionNode (tensorCalls segmentList invoice)
open scoped Classical
variable {l a p d q s : ℕ} {τ : ℝ} (F : Shears τ) (D : Driver)
variable {B : pvParameter → ℕ} {U : ∀ x : pvParameter, Circuit (W x.1+B x)}
variable {H P E Q S L : ℕ → ℕ}

open DigitalPulse.Edge.Series.Tests.Factors.Deploy (fractionAt)
open ElementarySize (IsPolynomial index const)
variable {v b R : ℕ}

theorem compose_depth {P : ℕ → ℕ} (hP : IsPolynomial P) :
    IsPolynomial (fun r => P (depthArg r)) := by sorry

theorem calibrated_cost (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ), Nat.clog 2 a ≤ R → v ≤ R →
      ((substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v) (target a s v) s +
        (substitute F D U ha (by omega : 0 < fractionAt v+3) (fractionAt v)
          (target a s v) s).length:ℕ):ℝ) ≤
        invoice (fun k _ => childFee U a (target a s v) k) (tensorCalls (max 1 s) a) +
          (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (G R:ℝ)) := by sorry

theorem calibrated_width (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} {a v R b : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      (∀ i, (i,i) ∈ tensorCalls (max 1 s) a → B (i,a,3*target a s v) ≤ b) →
      (substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v)
        (target a s v) s:ℝ) ≤ 8*(b:ℝ) + (a:ℝ)^τ * (G R:ℝ) := by sorry

theorem fifth_bound (hτ : Rank.omega < τ) (hu : τ ≤ 3) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {a v R b : ℕ} (ha : 2 ≤ a) (s : ℕ), Nat.clog 2 a ≤ R → v ≤ R →
      (∀ i, (i,i) ∈ tensorCalls (max 1 s) a →
        B (i,a,3*target a s v) + (U (i,a,3*target a s v)).length ≤ a^3*b) →
      substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v) (target a s v) s +
        (substitute F D U ha (by omega : 0 < fractionAt v+3) (fractionAt v)
          (target a s v) s).length ≤ a^5*(8*b + 2*G R) := by sorry

end FourierSchur.MainTensor

end
end

-- Main Install Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Carry the actual controlled program through the grouped comparison, loader,
row permutation and uncomputation. The output length pays for the expanded
precision key. There is no width oracle in the binary input. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainInstall.Rows
open Model Model.Generation EffectiveLibraryBits
open OriginalAlphabet OriginalAlphabet.ClockLift
open Fan.Request (depth depth_fast slots slots_fast slots_pos limit limit_fast rank rank_fast)
open ClockLift.Request (capacity capacity_fast rounds rounds_fast rounds_pos labels labels_fast
  alphabet alphabet_fast)
open DigitalPulse.Edge
open Echo.Explicit (coeff coeff_fast)
open Echo.Local (trigger trigger_bound)
open Guard (Trace inverted charged)
open RowMove.Matrix (token extent batch rowSize)
open Binary.Order (inletCount)
open Binary.Requests (index loader)
open SmallEraseTM (parameters)
open SmallUniform (max_fast)
open GridPrinter (fadd)
open Meter (base count base_fast count_small)
variable {n : ℕ} {N : ℕ → ℕ} {C : ∀ z, Circuit (N z)}

def cell (z d : ℕ) (T : Circuit n) :=
  token coeff (limit z) (rank z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z) d (trigger T)

def sheet (side : Bool) (z d : ℕ) (T : Circuit n) :=
  batch coeff (slots z) (limit z) (labels side z) (alphabet z) (rank z) (capacity z)
    (OriginalAlphabet.ClockLift.Request.rounds z) d (trigger T)

theorem cell_trace (z d : ℕ) (T : Circuit n) :
    Trace (trigger T) (cell z d T) (OriginalAlphabet.ClockLift.Request.rounds z) := by sorry

theorem sheet_trace (side : Bool) (z d : ℕ) (T : Circuit n) :
    Trace (trigger T) (sheet side z d T) (slots z * OriginalAlphabet.ClockLift.Request.rounds z) := by sorry

def overhead (z d : ℕ) :=
  2*(SmallUniform.compareDigit (limit z+(capacity z)^2) ((capacity z)^2+1)).length +
    2*(loader coeff (index (rank z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z) d)).length

def routing (side : Bool) (z d : ℕ) :=
  slots z * (2*(RowMove.Loader.circuit (limit z) (labels side z) (alphabet z) (rank z)
    (capacity z) (2*d) (ticks d)).length + overhead z d + 2*Empty.front (rank z) (2*d) (ticks d))

theorem cell_count (z d : ℕ) (T : Circuit n) :
    (cell z d T).length = overhead z d + OriginalAlphabet.ClockLift.Request.rounds z * (trigger T).length := by sorry

theorem sheet_count (side : Bool) (z d : ℕ) (T : Circuit n) :
    (sheet side z d T).length =
      routing side z d + (slots z * OriginalAlphabet.ClockLift.Request.rounds z) * (trigger T).length := by sorry

theorem enough {k m : ℕ} (T : Circuit n) (U : Circuit m) (hk : 1 ≤ k)
    (h : Trace (trigger T) U k) : T.length ≤ U.length := by sorry

theorem lifted_cell (hn : Fast N) (hc : Uniform parameters N C) :
    Uniform parameters _ (fun y => cell (base y) (count y) (C y)) := by sorry

theorem lifted_sheet (side : Bool) (hn : Fast N) (hc : Uniform parameters N C) :
    Uniform parameters _ (fun y => sheet side (base y) (count y) (C y)) := by sorry

variable {w : ℕ → ℕ → ℕ} {u : ∀ z d, Circuit (w z d)} {L R : ℕ → ℕ}

theorem print_cell (hl : Fast L) (hr : Fast R)
    (hw : Fast (fun y => w (base y) (count y)))
    (hu : Uniform parameters _ (fun y => u (base y) (count y))) :
    Uniform parameters _ (fun z => cell z (L z) (Meter.pad (R z) (L z) (u z (L z)))) := by sorry

theorem print_sheet (side : Bool) (hl : Fast L) (hr : Fast R)
    (hw : Fast (fun y => w (base y) (count y)))
    (hu : Uniform parameters _ (fun y => u (base y) (count y))) :
    Uniform parameters _ (fun z => sheet side z (L z) (Meter.pad (R z) (L z) (u z (L z)))) := by sorry

end FourierSchur.MainInstall.Rows

end
end

-- Main Tensor Root Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Bounds for the actual, non-recursive Fourier implementation. These
suffice for the coarse fifth-degree test of the pulse clock if the interval
size is at most the square root of the alphabet. The sharper recursive
gate equation is independent of this fallback bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.MainTensor
open Model SmallUniform
open RecursionNode (tensorCalls)
open ElementarySize (IsPolynomial const index)
open scoped Classical
variable {a i d v s R : ℕ}

theorem root_gate :
    ∃ G, IsPolynomial G ∧ ∀ {a i v R : ℕ} (s : ℕ), 2 ≤ i → i ≤ a^2 →
      Nat.clog 2 a ≤ R → v ≤ R →
      (psRoot (i,a,3*target a s v)).length ≤ i^4 * G R := by sorry

theorem root_child_cost :
    ∃ P : Polynomial ℕ, ∀ {a i v R s : ℕ}, s^2 ≤ a → Nat.clog 2 a ≤ R → v ≤ R →
      (i,i) ∈ tensorCalls (max 1 s) a →
      psRootExtra (i,a,3*target a s v) + (psRoot (i,a,3*target a s v)).length ≤
        a^3 * P.eval R := by sorry

end FourierSchur.MainTensor

end
end

-- Main Install Compact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The register count supplied to the outer clock is a binary function of
the original request. Padding to a polynomial envelope only adds idle wires.
The growth estimate uses the actual child calls, with no sum over widths. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.MainInstall.Tensor
open Model Model.Generation EffectiveLibraryBits
open SmallUniform (pvParameter pvOpen pvShort pvOracle)
open SmallEraseTM (parameters)
open FourierSchur.Uniform (params)
open SchurSlice (W)
open OriginalAlphabet OriginalAlphabet.ClockLift
open Fan.Request (depth level)
open ClockLift.Request (capacity)
open Device (cap)
open PulseSlot.Variable.Physical.Vacua.Print (deviceFee)
open RecursionNode (tensorCalls)
open Polynomial (eval_add eval_mul eval_one eval_ofNat)
variable {τ : ℝ} (F : MainTensor.Shears τ) (D : MainCount.Driver)
variable {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1 + B x))
variable {S : ℕ → ℕ} {P : Polynomial ℕ}

def Admissible (B : pvParameter → ℕ) (S : ℕ → ℕ) (P : Polynomial ℕ) :=
  ∀ z d, rawWidth F D B S z d ≤ allot P z d

def ChildWidth (B : pvParameter → ℕ) (S : ℕ → ℕ) (P : Polynomial ℕ) :=
  ∀ z d i, (i,i) ∈ tensorCalls (max 1 (S z)) (capacity z) →
    B (i,capacity z,3*quota S z d) ≤ (capacity z)^2 * P.eval (radius z d)

theorem envelope (hF : F.Compact D) (h : ChildWidth B S P) :
    ∃ G, Admissible F D B S G := by sorry

theorem width_eq (h : Admissible F D B S P) (A a : ℝ) (z : ℕ) :
    width F D B S P A a z = allot P z (depth A a z) + 1 := by sorry

theorem size (h : Admissible F D B S P) (A a : ℝ) : Fast (width F D B S P A a) := by sorry

def reserve (P : Polynomial ℕ) := 2 * (P+1)

theorem allot_fit {z d R : ℕ} (hb : capacity z ≤ 2^d) (hr : d ≤ R) :
    (allot P z d+1) + (allot P z d+1) ≤ (capacity z)^2 * (deviceFee R + (reserve P).eval R) := by sorry

def source (P : Polynomial ℕ) (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Uniform params (fun x => W x.1+B x) U)
    (ho : ∀ z d, Children U S z d) : Source where
  reserve := reserve P
  cols := width F D B S P
  word := program F D U S P
  print := generated F D U P hs hb hu
  ok ha hA z hL := correct F D U P ha hA hL (ho z _)

theorem source_fast (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Uniform params (fun x => W x.1+B x) U)
    (ho : ∀ z d, Children U S z d) (h : Admissible F D B S P) :
    FastWidth (source F D U P hs hb hu ho) where
  size := by sorry

theorem source_fits (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Uniform params (fun x => W x.1+B x) U)
    (ho : ∀ z d, Children U S z d) (h : Admissible F D B S P) :
    Fits (source F D U P hs hb hu ho) where
  fit A a z R _ hcap hr := by sorry

def ChildCost (S : ℕ → ℕ) (Q : Polynomial ℕ) :=
  ∀ z d, capacity z ≤ 2^d → ∀ i, (i,i) ∈ tensorCalls (max 1 (S z)) (capacity z) →
    B (i,capacity z,3*quota S z d) + (U (i,capacity z,3*quota S z d)).length ≤
      (capacity z)^3 * Q.eval d

theorem coarse {b d j k : ℕ} (hb : 2 ≤ b) (h : j ≤ b^5*k) :
    2*(d+1)+j ≤ 64000000000000*b^5*(d + (2*(d+1)+k))^3 := by sorry

theorem coarse_fee (hτ : Rank.omega < τ) (ht : τ ≤ 3)
    (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Uniform params (fun x => W x.1+B x) U)
    (ho : ∀ z d, Children U S z d) (P : Polynomial ℕ)
    {Q : Polynomial ℕ} (hc : ChildCost U S Q) :
    Nonempty (Fee (source F D U P hs hb hu ho)) := by sorry

end FourierSchur.MainInstall.Tensor

end
end
