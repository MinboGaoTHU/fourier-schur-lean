import FourierSchur.CircuitAssembly.Dense01
import FourierSchur.Workspace.Step
import FourierSchur.Uniformity.PositiveVariableMiddlePrepare
import FourierSchur.Interactions.SharePulse
import FourierSchur.Uniformity.PositiveVariableMiddleSplit
import FourierSchur.ExteriorPowers.WireOperations
import FourierSchur.AlphabetCircuits.CoherentBound
import FourierSchur.AlphabetCircuits.ClockFan
import FourierSchur.PulseGeneration.Trace
import FourierSchur.CircuitAssembly.Budget
import FourierSchur.Workspace.Rate
import FourierSchur.Interactions.LedgerChosen

-- Main Tensor Substitute Exact
section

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
    (pvSelect u C G).length = if u then C.length else G.length := by
  cases u <;> rfl

theorem bypass_exact (l : ℕ) (ha : 2 ≤ a) (hq : 10 ≤ q) :
    2*(pvBypass U (l,a,q)).length =
      2*(pvBypass omitted (l,a,q)).length + childLength U a q l := by
  have counts {E : pvParameter → ℕ} (G : ∀ x : pvParameter, Circuit (W x.1+E x)) (x : pvParameter) :
      (pvBypass G x).length = if pvIsTiny x then (pvTinyEncoder (le_max_left 2 x.2.1)).length
        else (pvEncoderProgram G x).length :=
    select_count (pvIsTiny x) (pvTinyEncoder (le_max_left 2 x.2.1)) (pvEncoderProgram G x)
  rw [counts U,counts omitted]
  by_cases hl : l < 2
  · have h : pvIsTiny (l,a,q) = true := decide_eq_true hl
    simp only [pvBypass, select_count, h, if_true, childLength, multiplicity, if_pos hl, zero_mul, add_zero]
  have h : pvIsTiny (l,a,q) = false := decide_eq_false hl
  have h' : 2 ≤ l := by omega
  simp only [pvBypass, select_count, h, Bool.false_eq_true, if_false, childLength, multiplicity, if_neg hl,
    pvEncoderProgram_length h' ha hq]
  have hz : (omitted (l,a,3*q)).length = 0 := rfl
  omega

theorem row_exact (hl : 0 < l) (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) :
    (row F D U hl ha hp d q).length =
      (row F D omitted hl ha hp d q).length + childLength U a q l := by
  have counts {E : pvParameter → ℕ} (G : ∀ x : pvParameter, Circuit (W x.1+E x)) :
      (row F D G hl ha hp d q).length = 2*(pvBypass G (l,a,q)).length +
        2*(Payload.encode hl ha q).length + (F.shear D ha hp (cutoff_two a q) l d).length :=
    bill a p (pvBypass G (l,a,q)) (Payload.encode hl ha q) (F.shear D ha hp (cutoff_two a q) l d)
  rw [counts U,counts omitted,bypass_exact U l ha hq]
  omega

namespace Segment

theorem leaf_delta (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    {C : Circuit n} {C' : Circuit n'} {x : ℕ} (hc : C.length = C'.length+x) (i : ℕ) :
    (leaf hp ha hs hl C i).length = (leaf hp ha hs hl C' i).length+x := by
  rw [leaf,leaf,repack_length,repack_length,slab,slab,step_length,step_length,hc,add_assoc]

theorem repeated_delta {C : ℕ → Circuit n} {C' : ℕ → Circuit n'} {x : ℕ}
    (hc : ∀ i, (C i).length = (C' i).length+x) (t : ℕ) :
    ((List.range t).flatMap C).length = ((List.range t).flatMap C').length+t*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,
      List.flatMap_singleton,List.length_append,List.length_append,ih,hc,Nat.succ_mul]
    omega

theorem finish_length (u : Bool) (C : Circuit n) (G : Circuit m) :
    (finish u C G).length = C.length + if u then G.length else 0 := by
  cases u
  · rfl
  · exact pvTie_length _ _

theorem strip_delta (hp : 0 < p) (ha : 2 ≤ a) (hs : 0 < s) (hl : s ≤ l)
    {C : Circuit n} {C' : Circuit n'} {G : Circuit m} {G' : Circuit m'} {x y : ℕ}
    (hc : C.length = C'.length+x) (hg : G.length = G'.length+y) :
    (strip hp ha hs hl C G).length =
      (strip hp ha hs hl C' G').length + (l/s*x + if hasRest l s then y else 0) := by
  have hb : (batch hp ha hs hl C).length = (batch hp ha hs hl C').length+l/s*x :=
    repeated_delta (C:=leaf hp ha hs hl C) (C':=leaf hp ha hs hl C')
      (leaf_delta hp ha hs hl hc) _
  rw [strip,strip,finish_length,finish_length,hb]
  split
  · rw [rest,rest,slab,slab,step_length,step_length,hg]
    omega
  · omega

end Segment

open Segment (part part_pos hasRest last_equal)

theorem substitute_exact (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) (s : ℕ) :
    ((substitute F D U ha hp d q s).length:ℝ) =
      ((substitute F D omitted ha hp d q s).length:ℝ) +
        invoice (fun i _ => ((U (i,a,3*q)).length:ℝ)) (tensorCalls (max 1 s) a) := by
  have h := Segment.strip_delta hp ha (first_pos ha s) (first_le a s)
    (row_exact F D U (first_pos ha s) ha hp d hq)
    (row_exact F D U (part_pos a s) ha hp d hq)
  have e : (substitute F D U ha hp d q s).length =
      (substitute F D omitted ha hp d q s).length +
        (a^2 / first a s * childLength U a q (first a s) +
          if hasRest (a^2) (first a s) then childLength U a q (part a s) else 0) := h
  rw [e,Nat.cast_add,← first_packed ha,Recursion.packed]
  congr 1
  rw [Nat.cast_add,Nat.cast_mul,childLength,Nat.cast_mul]
  refine congrArg (fun y : ℝ => ((a^2 / first a s:ℕ):ℝ) *
    price (fun i _ => ((U (i,a,3*q)).length:ℝ)) (first a s) + y) ?_
  split
  · rename_i hr
    rw [childLength,Nat.cast_mul,part,last_equal hr]
    rfl
  · rename_i hr
    have he : a^2 % first a s = 0 := by
      have hh : ¬ 0 < a^2 % first a s := by simpa [hasRest] using hr
      omega
    rw [he,price_zero,Nat.cast_zero]

theorem substitute_exact_inverse (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) (s : ℕ) :
    ((dagger (substitute F D U ha hp d q s)).length:ℝ) =
      ((dagger (substitute F D omitted ha hp d q s)).length:ℝ) +
        invoice (fun i _ => ((U (i,a,3*q)).length:ℝ)) (tensorCalls (max 1 s) a) := by
  rw [pvDagger_length,pvDagger_length,substitute_exact F D U ha hp d hq s]

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Price
section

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
      (a:ℝ)^τ * (localFee (radix a p q):ℝ) := by
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1≤a by omega)
  have h₂ : (a:ℝ)^2 ≤ (a:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num; linarith [Rank.two_le_omega])
  apply (Nat.cast_le.mpr (local_bound ha hl p q)).trans
  rw [Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)

theorem substitute_price (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {a p d q : ℕ} (ha : 2 ≤ a) (hp : 0 < p), d ≤ p → 10 ≤ q → ∀ s,
      ((substitution F D B ha hp d q s + (substitute F D U ha hp d q s).length:ℕ):ℝ) ≤
        invoice (fun k _ => childFee U a q k) (tensorCalls (max 1 s) a) +
          (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (G (radix a p q):ℝ)) := by
  obtain ⟨P,hP,hs⟩ := Shears.shear_cost F D hτ
  refine ⟨fun k => localFee k + P k,local_poly.add hP,?_⟩
  intro B U a p d q ha hp hd hq s
  refine assemble_price F D U ha hp d q s (by positivity) ?_
  intro k hk ht
  refine (row_charge F D U hk ha hp ht hq d).trans ?_
  rw [add_assoc,Nat.cast_add (localFee _),mul_add]
  exact add_le_add le_rfl (add_le_add (local_fee_bound ha hτ ht p q)
    (hs a p (cutoff a q) k d ha hp (cutoff_two a q) ht hd (modes_room a q)))

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Print
section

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
    Fast (fun z => rowWidth F D B (L z) (ha z) (hp z) (E z) (Q z)) :=
  body_fast (B:=B) hL hA hP.binary hQ hb (shearWidth_fast F D hL hA hP
    (cutoff_small hA hQ) hD ha hp (fun z => cutoff_two (H z) (Q z)))

theorem row_uniform (hL : Fast L) (hA : Fast H) (hP : Small P) (hD : Small E)
    (hQ : Fast Q) (hl : ∀ z, 0 < L z) (ha : ∀ z, 2 ≤ H z) (hp : ∀ z, 0 < P z)
    (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform parameters (fun z => rowWidth F D B (L z) (ha z) (hp z) (E z) (Q z))
      (fun z => row F D U (hl z) (ha z) (hp z) (E z) (Q z)) :=
  body_uniform (hl:=hl) (ha:=ha) hL hA hP.binary hQ hu (shear_print F D hL hA hP
    (cutoff_small hA hQ) hD ha hp (fun z => cutoff_two (H z) (Q z))
    (fun z => modes_room (H z) (Q z)))

theorem substitution_fast (hA : Fast H) (hP : Small P) (hD : Small E) (hQ : Fast Q) (hS : Fast S)
    (ha : ∀ z, 2 ≤ H z) (hp : ∀ z, 0 < P z) (hb : Fast (fun z => B (pvOpen z))) :
    Fast (fun z => substitution F D B (ha z) (hp z) (E z) (Q z) (S z)) :=
  Segment.strip_fast (hp:=hp) (ha:=ha) (hs:=fun z => first_pos (ha z) (S z))
    (hl:=fun z => first_le (H z) (S z)) ((fast_power 2).comp hA) hA hP.binary (first_fast hA hS)
    (row_width_fast F D (B:=B) (first_fast hA hS) hA hP hD hQ ha hp hb)
    (row_width_fast F D (B:=B) (Segment.part_fast hA hS) hA hP hD hQ ha hp hb)

theorem substitute_uniform (hA : Fast H) (hP : Small P) (hD : Small E) (hQ : Fast Q) (hS : Fast S)
    (ha : ∀ z, 2 ≤ H z) (hp : ∀ z, 0 < P z) (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform parameters (fun z => substitution F D B (ha z) (hp z) (E z) (Q z) (S z))
      (fun z => substitute F D U (ha z) (hp z) (E z) (Q z) (S z)) :=
  Segment.strip_uniform (hp:=hp) (ha:=ha) (hs:=fun z => first_pos (ha z) (S z))
    (hl:=fun z => first_le (H z) (S z)) ((fast_power 2).comp hA) hA hP.binary (first_fast hA hS)
    (row_uniform F D (first_fast hA hS) hA hP hD hQ (fun z => first_pos (ha z) (S z)) ha hp hu)
    (row_uniform F D (Segment.part_fast hA hS) hA hP hD hQ
      (fun z => part_pos (H z) (S z)) ha hp hu)

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Run
section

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
    acts l p d ha (row F D U hl ha hp d q) ((multiplicity l:ℝ)*δ + 9/(q:ℝ)) := by
  letI : NeZero l := ⟨hl.ne'⟩
  have hs := shear_ok F D ha hp (cutoff_two a q) d hlt (by norm_num : (0:ℝ) ≤ 1)
    (scale_one a q) (scale_dim a q) (cutoff_large a q)
  refine acts_mono (body_action (U:=U) hl ha hlt hq hδ hu hs) ?_
  refine add_le_add le_rfl ((add_le_add le_rfl (scale_accuracy a (by omega : 0 < q))).trans ?_)
  exact le_of_eq (by ring)

theorem substitute_ok (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) (s : ℕ)
    {err : ℕ → ℕ → ℝ} (he : ∀ k, 0 ≤ err k k)
    (hu : ∀ k, (k,k) ∈ tensorCalls (max 1 s) a → pvShort k a (U (k,a,3*q)) (err k k)) :
    acts (a^2) p d ha (substitute F D U ha hp d q s)
      (invoice err (tensorCalls (max 1 s) a) + ordinary (fun _ => 9/(q:ℝ)) a s) :=
  assemble_error F D (U:=U) ha hp d q s he fun k hm hk ht =>
    row_ok F D (U:=U) hk ha hp d ht hq (he k) (fun hi => hu k (child_mem hi hm))

theorem flat_limit (ha : 2 ≤ a) (s q : ℕ) :
    invoice (fun _ _ => 1/((3*q:ℕ):ℝ)) (tensorCalls (max 1 s) a) +
      ordinary (fun _ => 9/(q:ℝ)) a s ≤ (((a^2/max 1 s:ℕ):ℝ)+2) * (12/(q:ℝ)) := by
  have h : ∀ k, price (fun _ _ => 1/((3*q:ℕ):ℝ)) k + 9/(q:ℝ) ≤ 12/(q:ℝ) := by
    intro k
    rw [price_eq,Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div]
    split <;> ring_nf <;> linarith [show 0 ≤ (q:ℝ)⁻¹ by positivity]
  rw [← packed_sum ha]
  refine le_trans (b := ordinary (fun _ => 12/(q:ℝ)) a s) ?_
    ((ordinary_const ha s (by positivity)).trans_eq (by ring))
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (by positivity)) (h _)

theorem substitute_at (ha : 2 ≤ a) (hp : 0 < p) (d s v : ℕ)
    (hu : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a →
      pvShort i a (U (i,a,3*target a s v)) (1/((3*target a s v:ℕ):ℝ))) :
    acts (a^2) p d ha (substitute F D U ha hp d (target a s v) s) ((2:ℝ)^v)⁻¹ :=
  acts_mono (substitute_ok F D (U:=U) ha hp d (target_large a s v) s
    (err:=fun _ _ => 1/((3*target a s v:ℕ):ℝ)) (fun _ => by positivity) hu)
    ((flat_limit ha s _).trans_eq (target_limit a s v))

theorem substitute_valid (ha : 2 ≤ a) (d s : ℕ)
    (hu : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a →
      pvShort i a (U (i,a,3*target a s d)) (1/((3*target a s d:ℕ):ℝ))) :
    Valid ha d (substitute F D U ha (by omega : 0 < fractionAt d + 3)
      (fractionAt d) (target a s d) s) ((2:ℝ)^d)⁻¹ :=
  valid (substitute_at F D (U:=U) ha (by omega : 0 < fractionAt d+3) (fractionAt d) s d hu)

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Width
section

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

theorem depthArg_poly : IsPolynomial depthArg :=
  (((((const 7).mul index).add (const 8)).add
    ((const (⌈threshold 1 1⌉₊ + 3)).mul (((const 4).mul index).add (const 7)))).add index).add (const 2)

theorem tapeFee_poly {f g : ℕ → ℕ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun r => tapeFee (f r) (g r) r) := by
  have h : IsPolynomial (fun r => localFee (depthArg r)) := by
    obtain ⟨P,hP⟩ := local_poly
    simp only [← hP]
    exact SmallCost.compose_poly P depthArg_poly
  exact (const 2).mul ((((const 4).mul hf).add hg).add h)

theorem depthArg_bound (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) :
    radix a (fractionAt v+3) (target a s v) ≤ depthArg R := by
  have h : scale a (target a s v) ≤ 4*R+7 := by
    change Nat.clog 2 a + digits (target a s v) + 1 ≤ _
    have hd := target_digits s hm hr
    omega
  have h₁ : fractionAt v + 3 ≤ 7*R+8 := by
    change 5*v+1+(2*v+4)+3 ≤ _
    omega
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h)) hm) le_rfl

theorem row_width (B : pvParameter → ℕ) (ha : 2 ≤ a) (hp : 0 < p) (hl : 0 < l)
    (ht : l ≤ a^2) (hq : 10 ≤ q) (d : ℕ) :
    rowWidth F D B l ha hp d q + rent (a^2) a p ≤
      multiplicity l * B (l,a,3*q) + shearWidth F D ha hp (cutoff_two a q) l d +
        a^2 * localFee (radix a p q) := by
  let C : ∀ x : pvParameter, Circuit (W x.1+B x) := fun _ => []
  let S : Circuit (shearWidth F D ha hp (cutoff_two a q) l d) := []
  have h := body_charge C hl ha p ht hq S
  change bodySpan B l a p q _ + _ ≤ multiplicity l * (B (l,a,3*q) + 0) +
      bodyCharge l a p q + (shearWidth F D ha hp (cutoff_two a q) l d + 0) at h
  simp only [Nat.add_zero] at h
  have h' := (Nat.le_add_right _ _).trans h
  have hj := local_bound ha ht p q
  unfold rowWidth
  omega

theorem slab_width {o : ℕ} (ha : 2 ≤ a) (hp : 0 < p) (hl : 0 < l) (ho : o+l ≤ a^2)
    (m : ℕ) : slabSpace hp ha hl ho m ≤ m + rent (a^2) a p :=
  (Nat.le_add_right _ _).trans (slab_cost hp ha hl ho ([] : Circuit m))

theorem substitution_width (ha : 2 ≤ a) (hp : 0 < p) (d : ℕ) (hq : 10 ≤ q) (s : ℕ)
    (hb : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a → B (i,a,3*q) ≤ b)
    (hw : ∀ k, 0 < k → k ≤ a^2 → shearWidth F D ha hp (cutoff_two a q) k d ≤ w) :
    substitution F D B ha hp d q s ≤
      2*(4*b + w + a^2 * localFee (radix a p q)) := by
  have hi : ∀ l, l ∈ segmentList (max 1 s) (a^2) → ∀ hl : 0 < l,
      ∀ o, ∀ ho : o+l ≤ a^2,
      slabSpace hp ha hl ho (rowWidth F D B l ha hp d q) ≤
        4*b + w + a^2 * localFee (radix a p q) := by
    intro l hm hl o ho
    have ht : l ≤ a^2 := (Nat.le_add_left ..).trans ho
    apply (slab_width ha hp hl ho _).trans
    apply (row_width F D B ha hp hl ht hq d).trans
    refine Nat.add_le_add (Nat.add_le_add ?_ (hw _ hl ht)) le_rfl
    unfold multiplicity
    split
    · simp
    · exact Nat.mul_le_mul_left _ (hb _ (child_mem (by omega) hm))
  have hf := hi _ (first_mem a s) (first_pos ha s) _ (base_fit (first_le a s) 0)
  unfold substitution stripSpace Segment.finishSpace pvSelectWidth
  rw [two_mul]
  split
  · rename_i h
    exact Nat.add_le_add hf (hi _ (part_mem a s h) (part_pos a s) _
      (last_fit (first_pos ha s) (first_le a s)))
  · exact hf.trans (Nat.le_add_right ..)

theorem substitution_fit (ha : 2 ≤ a) (s : ℕ) (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R)
    (hb : ∀ i, (i,i) ∈ tensorCalls (max 1 s) a → B (i,a,3*target a s v) ≤ a^2*b)
    (hw : ∀ k, 0 < k → k ≤ a^2 → shearWidth F D ha (by omega : 0 < fractionAt v+3)
      (cutoff_two a (target a s v)) k (fractionAt v) ≤ a^2*w) :
    substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v) (target a s v) s ≤
      a^2 * tapeFee b w R := by
  have h := substitution_width F D (B:=B) ha (by omega : 0 < fractionAt v+3)
    (fractionAt v) (target_large a s v) s hb hw
  have h' := poly_monotone local_poly (depthArg_bound s hm hr)
  refine h.trans ((Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left (a^2) h'))).trans_eq ?_)
  unfold tapeFee
  ring

theorem compact_width (hF : F.Compact D) (P : Polynomial ℕ) :
    ∃ G : Polynomial ℕ, ∀ {B : pvParameter → ℕ} {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      (∀ i, (i,i) ∈ tensorCalls (max 1 s) a → B (i,a,3*target a s v) ≤ a^2 * P.eval R) →
      substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v) (target a s v) s ≤
        a^2 * G.eval R := by
  obtain ⟨T,hT,h⟩ := hF
  have hg : IsPolynomial (fun r => T (depthArg r)) := by
    obtain ⟨Q,hQ⟩ := hT
    simp only [← hQ]
    exact SmallCost.compose_poly Q depthArg_poly
  obtain ⟨G,hG⟩ := tapeFee_poly (f:=fun r => P.eval r) ⟨P,fun _ => rfl⟩ hg
  refine ⟨G,?_⟩
  intro B a v R ha s hm hr hb
  rw [hG]
  apply substitution_fit F D (B:=B) ha s hm hr hb
  intro k _ ht
  refine (h a _ _ k (fractionAt v) ha (by omega : 0 < fractionAt v+3)
    (cutoff_two a (target a s v)) ht (Nat.le_add_right ..) (modes_room _ _)).trans ?_
  exact Nat.mul_le_mul_left _ (poly_monotone hT (depthArg_bound s hm hr))

end FourierSchur.MainTensor

end
end

-- Main Install Tensor
section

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

theorem positive (d : ℕ) : 0 < fractionAt d+3 := Nat.succ_pos _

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
      2*(depth A a z+1) + (raw F D U S z (depth A a z)).length :=
  Meter.pad_length _ _ _

def Children (S : ℕ → ℕ) (z d : ℕ) : Prop :=
  ∀ i, (i,i) ∈ tensorCalls (max 1 (S z)) (capacity z) →
    pvShort i (capacity z) (U (i,capacity z,3*quota S z d)) (1/((3*quota S z d:ℕ):ℝ))

theorem children_of_oracle (h : pvOracle U) (S : ℕ → ℕ) (z d : ℕ) :
    Children U S z d := by
  intro i hi
  have hi' : 2 ≤ i := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
    by_cases hsmall : j ≤ 1
    · simp [RecursionNode.fourierList,hsmall] at hj
    rw [RecursionNode.fourierList,if_neg hsmall,List.mem_replicate] at hj
    have he : i = j := congrArg Prod.fst hj.2
    omega
  have hq : 10 ≤ quota S z d := MainTensor.target_large _ _ _
  exact h _ _ _ hi' (cap z) (by omega)

theorem acts (h : Children U S z (depth A a z)) :
    let d := depth A a z
    MainTensor.acts ((capacity z)^2) (fractionAt d+3) (fractionAt d) (cap z)
      (program F D U S P A a z) ((2:ℝ)^d)⁻¹ :=
  Meter.pad_acts _ _ (substitute_at F D (U:=U) (cap z) (positive (depth A a z))
    (fractionAt (depth A a z)) (S z) (depth A a z) h)

theorem tolerance (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (hL : 240 ≤ level z) :
    ((2:ℝ)^depth A a z)⁻¹ ≤ allowance A a z := by
  have hl : 1 ≤ (level z : ℝ) := by exact_mod_cast (by omega : 1 ≤ level z)
  have h := DigitalPulse.Edge.Series.Tests.Factors.Deploy.controlled_error
    (ClockLift.Request.rate_pos ha hA) (PulseSlot.callFactor_two ha) hl
  rw [ClockLift.Request.digit_count] at h
  exact h

theorem correct (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (hL : 240 ≤ level z)
    (h : Children U S z (depth A a z)) :
    accurate A a z hL (program F D U S P A a z) :=
  MainInstall.insert hL (tolerance ha hA hL) (acts F D U P h)

theorem controlled {Z : DigitalPulse.Arithmetic.Request → ℤ}
    (hZ : ClockLift.Request.valid Z) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (H : PulseGrid.evolutionReady a (ClockLift.Request.target A a) (level z))
    (hD : (Fan.Request.dim z:ℝ) ≤ Real.exp (a*level z))
    (h : Children U S z (depth A a z)) :
    guaranteed Z A a z H.1 (program F D U S P A a z) :=
  ClockLift.Request.calibrate hZ ha hA z H hD _ (correct F D U P ha hA H.1 h)

theorem allot_fast (A a : ℝ) : Fast (fun z => allot P z (depth A a z)) :=
  GridPrinter.fmul ((fast_power 2).comp capacity_fast) ((polynomial_fast P).comp
    (max_fast (depth_fast A a) (PulseAddress.small_clog.binary.comp capacity_fast)))

open Meter (base count base_fast count_small)
theorem frac_small : Small (fun y => fractionAt (count y)) :=
  (((Small.const 5).mul count_small).add (Small.const 1)).add
    (((Small.const 2).mul count_small).add (Small.const 4))

theorem quota_fast (hs : Fast S) : Fast (fun y => quota S (base y) (count y)) :=
  target_fast (capacity_fast.comp base_fast) (hs.comp base_fast) count_small

theorem expanded_size (hs : Fast S) (hb : Fast (fun y => B (pvOpen y))) :
    Fast (fun y => rawWidth F D B S (base y) (count y)) :=
  MainTensor.substitution_fast F D (B:=B) (capacity_fast.comp base_fast)
    (frac_small.add (Small.const 3)) frac_small (quota_fast hs) (hs.comp base_fast)
    (fun y => cap (base y)) (fun y => positive (count y)) hb

theorem expanded_print (hs : Fast S) (hu : Uniform params (fun x => W x.1+B x) U) :
    Uniform parameters (fun y => rawWidth F D B S (base y) (count y))
      (fun y => raw F D U S (base y) (count y)) :=
  MainTensor.substitute_uniform F D (capacity_fast.comp base_fast)
    (frac_small.add (Small.const 3)) frac_small (quota_fast hs) (hs.comp base_fast)
    (fun y => cap (base y)) (fun y => positive (count y)) hu

theorem generated (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Uniform params (fun x => W x.1+B x) U) (A a : ℝ) :
    Uniform parameters (width F D B S P A a) (program F D U S P A a) :=
  Meter.print (w:=rawWidth F D B S) (u:=raw F D U S)
    (allot_fast P A a) (depth_fast A a) (expanded_size F D hs hb) (expanded_print F D U hs hu)

end FourierSchur.MainInstall.Tensor

end
end

-- Main Tensor Root Width
section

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

theorem psRootExtra_fast : Fast (fun z => psRootExtra (pvOpen z)) :=
  baseExtra_fast

theorem root_space (hi : 2 ≤ i) (ht : i ≤ a^2) (s : ℕ)
    (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R) :
    psRootExtra (i,a,3*target a s v) ≤ i * rootSpaceFee R :=
  base_space hi ht s hm hr

theorem child_space (hm : Nat.clog 2 a ≤ R) (hr : v ≤ R)
    (hi : (i,i) ∈ tensorCalls (max 1 s) a) :
    psRootExtra (i,a,3*target a s v) ≤ a^2 * rootSpaceFee R :=
  base_child_space hm hr hi

theorem compact_root {τ : ℝ} (F : Shears τ) (D : MainCount.Driver) (hF : F.Compact D) :
    ∃ G : Polynomial ℕ, ∀ {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      substitution F D psRootExtra ha (by omega : 0 < fractionAt v+3)
        (fractionAt v) (target a s v) s ≤ a^2 * G.eval R := by
  obtain ⟨P,hP⟩ := rootSpaceFee_poly
  obtain ⟨G,hG⟩ := compact_width F D hF P
  refine ⟨G,?_⟩
  intro a v R ha s hm hr
  apply hG (B:=psRootExtra) ha s hm hr
  intro i hi
  rw [hP]
  exact child_space hm hr hi

end FourierSchur.MainTensor

end
end

-- Main Tensor Substitute Bound
section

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
    IsPolynomial (fun r => P (depthArg r)) := by
  obtain ⟨G,hG⟩ := hP
  simp only [← hG]
  exact SmallCost.compose_poly G depthArg_poly

theorem calibrated_cost (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {a v R : ℕ} (ha : 2 ≤ a) (s : ℕ), Nat.clog 2 a ≤ R → v ≤ R →
      ((substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v) (target a s v) s +
        (substitute F D U ha (by omega : 0 < fractionAt v+3) (fractionAt v)
          (target a s v) s).length:ℕ):ℝ) ≤
        invoice (fun k _ => childFee U a (target a s v) k) (tensorCalls (max 1 s) a) +
          (((a^2/max 1 s:ℕ):ℝ)+2) * ((a:ℝ)^τ * (G R:ℝ)) := by
  obtain ⟨P,hP,h⟩ := substitute_price F D hτ
  refine ⟨_,compose_depth hP,?_⟩
  intro B U a v R ha s hm hr
  have h₁ := h U ha (by omega : 0 < fractionAt v+3) (Nat.le_add_right (fractionAt v) 3)
    (target_large a s v) s
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (poly_monotone hP (depthArg_bound s hm hr))) (by positivity)) (by positivity)))

theorem calibrated_width (hτ : Rank.omega < τ) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} {a v R b : ℕ} (ha : 2 ≤ a) (s : ℕ),
      Nat.clog 2 a ≤ R → v ≤ R →
      (∀ i, (i,i) ∈ tensorCalls (max 1 s) a → B (i,a,3*target a s v) ≤ b) →
      (substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v)
        (target a s v) s:ℝ) ≤ 8*(b:ℝ) + (a:ℝ)^τ * (G R:ℝ) := by
  obtain ⟨P,hP,h⟩ := Shears.shear_cost F D hτ
  refine ⟨fun r => 2*(P (depthArg r)+localFee (depthArg r)),
    (const 2).mul ((compose_depth hP).add (compose_depth local_poly)),?_⟩
  intro B a v R b ha s hm hr hb
  let K := radix a (fractionAt v+3) (target a s v)
  have hK : K ≤ depthArg R := depthArg_bound s hm hr
  let J := (a:ℝ)^τ * (P (depthArg R):ℝ)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hp : 0 < fractionAt v+3 := by omega
  have hw : ∀ k, 0 < k → k ≤ a^2 → Shears.shearWidth F D ha hp
      (cutoff_two a (target a s v)) k (fractionAt v) ≤ ⌊J⌋₊ := by
    intro k _ ht
    have h₁ := h a _ _ k (fractionAt v) ha hp (cutoff_two a (target a s v)) ht
      (Nat.le_add_right ..) (modes_room a (target a s v))
    apply Nat.le_floor
    refine (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (h₁.trans ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (poly_monotone hP hK)) (by positivity)
  have h₁ : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1≤a by omega)
  have h₂ : (a:ℝ)^2 ≤ (a:ℝ)^τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num; linarith [Rank.two_le_omega])
  have h₃ : ((a^2 * localFee K:ℕ):ℝ) ≤ (a:ℝ)^τ * (localFee (depthArg R):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul h₂ (Nat.cast_le.mpr (poly_monotone local_poly hK))
      (by positivity) (by positivity)
  refine (Nat.cast_le.mpr (substitution_width F D (B:=B) ha hp (fractionAt v)
    (target_large a s v) s hb hw)).trans ?_
  change ((2*(4*b+⌊J⌋₊+a^2*localFee K):ℕ):ℝ) ≤ _
  have h₄ := Nat.floor_le hJ
  push_cast at h₃ ⊢
  unfold J at h₄ ⊢
  linarith only [h₃,h₄]

theorem fifth_bound (hτ : Rank.omega < τ) (hu : τ ≤ 3) :
    ∃ G, IsPolynomial G ∧
    ∀ {B : pvParameter → ℕ} (U : ∀ x : pvParameter, Circuit (W x.1+B x))
      {a v R b : ℕ} (ha : 2 ≤ a) (s : ℕ), Nat.clog 2 a ≤ R → v ≤ R →
      (∀ i, (i,i) ∈ tensorCalls (max 1 s) a →
        B (i,a,3*target a s v) + (U (i,a,3*target a s v)).length ≤ a^3*b) →
      substitution F D B ha (by omega : 0 < fractionAt v+3) (fractionAt v) (target a s v) s +
        (substitute F D U ha (by omega : 0 < fractionAt v+3) (fractionAt v)
          (target a s v) s).length ≤ a^5*(8*b + 2*G R) := by
  obtain ⟨G,hG,h⟩ := calibrated_cost F D hτ
  refine ⟨G,hG,?_⟩
  intro B U a v R b ha s hm hr hb
  have hc := bounded_child_invoice s a (f:=fun i _ => childFee U a (target a s v) i)
    (by positivity : 0 ≤ (a:ℝ)^3 * (b:ℝ)) (by
      intro i hi
      unfold childFee
      exact_mod_cast hb i hi)
  have hh := (h U ha s hm hr).trans ((add_le_add hc le_rfl).trans
    (cubic_majorant ha hu s b (G R)))
  exact_mod_cast hh

end FourierSchur.MainTensor

end
end

-- Main Install Rows
section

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
    Trace (trigger T) (cell z d T) (OriginalAlphabet.ClockLift.Request.rounds z) :=
  Guard.device_calls (limit z) (capacity z) (inletCount (rank z) d) (OriginalAlphabet.ClockLift.Request.rounds z)
    (loader coeff (index (rank z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z) d)) (trigger T)

theorem sheet_trace (side : Bool) (z d : ℕ) (T : Circuit n) :
    Trace (trigger T) (sheet side z d T) (slots z * OriginalAlphabet.ClockLift.Request.rounds z) := by
  delta sheet batch
  exact RowMove.Guarded.calls (slots z) (limit z) (labels side z) (alphabet z) (rank z)
    (capacity z) (2*d) (ticks d) (inletCount (rank z) d) (OriginalAlphabet.ClockLift.Request.rounds z)
    (loader coeff (index (rank z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z) d)) (trigger T)

def overhead (z d : ℕ) :=
  2*(SmallUniform.compareDigit (limit z+(capacity z)^2) ((capacity z)^2+1)).length +
    2*(loader coeff (index (rank z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z) d)).length

def routing (side : Bool) (z d : ℕ) :=
  slots z * (2*(RowMove.Loader.circuit (limit z) (labels side z) (alphabet z) (rank z)
    (capacity z) (2*d) (ticks d)).length + overhead z d + 2*Empty.front (rank z) (2*d) (ticks d))

theorem cell_count (z d : ℕ) (T : Circuit n) :
    (cell z d T).length = overhead z d + OriginalAlphabet.ClockLift.Request.rounds z * (trigger T).length :=
  Guard.device_length (limit z) (capacity z) (inletCount (rank z) d) (OriginalAlphabet.ClockLift.Request.rounds z)
    (loader coeff (index (rank z) (capacity z) (OriginalAlphabet.ClockLift.Request.rounds z) d)) (trigger T)

theorem sheet_count (side : Bool) (z d : ℕ) (T : Circuit n) :
    (sheet side z d T).length =
      routing side z d + (slots z * OriginalAlphabet.ClockLift.Request.rounds z) * (trigger T).length := by
  unfold sheet batch routing overhead
  rw [RowMove.Guarded.total_length]
  simp only [Nat.add_assoc]

theorem enough {k m : ℕ} (T : Circuit n) (U : Circuit m) (hk : 1 ≤ k)
    (h : Trace (trigger T) U k) : T.length ≤ U.length := by
  have hh := (trigger_bound T).1
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
    (hh.trans ((Nat.le_mul_of_pos_left _ hk).trans (charged h)))

theorem lifted_cell (hn : Fast N) (hc : Uniform parameters N C) :
    Uniform parameters _ (fun y => cell (base y) (count y) (C y)) :=
  (Echo.print_cells coeff_fast (limit_fast.comp base_fast) (rank_fast.comp base_fast)
    (capacity_fast.comp base_fast) (rounds_fast.comp base_fast) count_small.binary
    (fun y => rounds_pos (base y)) hn hc).2.1

theorem lifted_sheet (side : Bool) (hn : Fast N) (hc : Uniform parameters N C) :
    Uniform parameters _ (fun y => sheet side (base y) (count y) (C y)) :=
  (RowMove.Matrix.generated (D:=fun y => labels side (base y))
    (U:=fun y => alphabet (base y)) (J:=fun y => N y + N y)
    (F:=fun y => trigger (C y)) coeff_fast (slots_fast.comp base_fast)
    (fun y => slots_pos (base y)) (limit_fast.comp base_fast) ((labels_fast side).comp base_fast)
    (alphabet_fast.comp base_fast) (rank_fast.comp base_fast) (capacity_fast.comp base_fast)
    count_small.binary (fadd hn hn) (rounds_fast.comp base_fast)
    (fun y => rounds_pos (base y)) (Echo.Local.uniform_trigger hc)).2.1

variable {w : ℕ → ℕ → ℕ} {u : ∀ z d, Circuit (w z d)} {L R : ℕ → ℕ}

theorem print_cell (hl : Fast L) (hr : Fast R)
    (hw : Fast (fun y => w (base y) (count y)))
    (hu : Uniform parameters _ (fun y => u (base y) (count y))) :
    Uniform parameters _ (fun z => cell z (L z) (Meter.pad (R z) (L z) (u z (L z)))) := by
  have hc := Meter.pad_uniform hw (hr.comp base_fast) count_small.binary hu
  have hn := fadd (max_fast hw (hr.comp base_fast)) (fast_const 1)
  refine Meter.pull (u:=fun z d => cell z d (Meter.pad (R z) d (u z d)))
    hl (lifted_cell hn hc) ?_
  intro z
  refine le_trans ?_ (enough _ _ (rounds_pos z)
    (cell_trace z (L z) (Meter.pad (R z) (L z) (u z (L z)))))
  rw [Meter.pad_length]
  omega

theorem print_sheet (side : Bool) (hl : Fast L) (hr : Fast R)
    (hw : Fast (fun y => w (base y) (count y)))
    (hu : Uniform parameters _ (fun y => u (base y) (count y))) :
    Uniform parameters _ (fun z => sheet side z (L z) (Meter.pad (R z) (L z) (u z (L z)))) := by
  have hc := Meter.pad_uniform hw (hr.comp base_fast) count_small.binary hu
  have hn := fadd (max_fast hw (hr.comp base_fast)) (fast_const 1)
  refine Meter.pull (u:=fun z d => sheet side z d (Meter.pad (R z) d (u z d)))
    hl (lifted_sheet side hn hc) ?_
  intro z
  refine le_trans ?_ (enough _ _ (Nat.mul_pos (slots_pos z) (rounds_pos z))
    (sheet_trace side z (L z) (Meter.pad (R z) (L z) (u z (L z)))))
  rw [Meter.pad_length]
  omega

end FourierSchur.MainInstall.Rows

end
end

-- Main Tensor Root Gate
section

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
      (psRoot (i,a,3*target a s v)).length ≤ i^4 * G R := by
  obtain ⟨G,hG,h⟩ := raw_gate
  refine ⟨G,hG,?_⟩
  intro a i v R s hi ht hm hr
  rw [psRoot,cast_length (psRootWidth _)]
  exact h s hi ht hm hr

theorem root_child_cost :
    ∃ P : Polynomial ℕ, ∀ {a i v R s : ℕ}, s^2 ≤ a → Nat.clog 2 a ≤ R → v ≤ R →
      (i,i) ∈ tensorCalls (max 1 s) a →
      psRootExtra (i,a,3*target a s v) + (psRoot (i,a,3*target a s v)).length ≤
        a^3 * P.eval R := by
  obtain ⟨G,hG,h⟩ := root_gate
  obtain ⟨P,hP⟩ := rootSpaceFee_poly.add hG
  refine ⟨P,?_⟩
  intro a i v R s hs hm hr hi
  have hrange := child_range hi
  have he : i ≤ s := by omega
  have hf : i^2 ≤ a := (Nat.pow_le_pow_left he 2).trans hs
  have hg : i^4 ≤ a^2 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
    exact Nat.pow_le_pow_left hf 2
  have ha : 0 < a := by nlinarith [hrange.1]
  have h₁ := child_space hm hr hi
  have h₂ := h s hrange.1 hrange.2.2 hm hr
  rw [hP]
  refine le_trans (b:=a^2 * (rootSpaceFee R + G R)) ?_
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by decide : 2 ≤ 3)))
  rw [mul_add]
  exact Nat.add_le_add h₁ (h₂.trans (Nat.mul_le_mul_right _ hg))

end FourierSchur.MainTensor

end
end

-- Main Install Compact
section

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
    ∃ G, Admissible F D B S G := by
  obtain ⟨G,hG⟩ := MainTensor.compact_width F D hF P
  refine ⟨G,fun z d => ?_⟩
  exact hG (B:=B) (v:=d) (R:=radius z d) (cap z) (S z) (le_max_right _ _) (le_max_left _ _) (h z d)

theorem width_eq (h : Admissible F D B S P) (A a : ℝ) (z : ℕ) :
    width F D B S P A a z = allot P z (depth A a z) + 1 := by
  rw [width,Meter.span,max_eq_right (h z _)]

theorem size (h : Admissible F D B S P) (A a : ℝ) : Fast (width F D B S P A a) := by
  rw [funext (width_eq F D h A a)]
  exact GridPrinter.fadd (allot_fast P A a) (fast_const 1)

def reserve (P : Polynomial ℕ) := 2 * (P+1)

theorem allot_fit {z d R : ℕ} (hb : capacity z ≤ 2^d) (hr : d ≤ R) :
    (allot P z d+1) + (allot P z d+1) ≤ (capacity z)^2 * (deviceFee R + (reserve P).eval R) := by
  have hm : Nat.clog 2 (capacity z) ≤ d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hb
  have hi : 1 ≤ (capacity z)^2 := Nat.one_le_pow _ _ ((by decide : 1 ≤ 2).trans (cap z))
  have hh := Nat.add_le_add (Nat.mul_le_mul_left ((capacity z)^2) (SmallCost.eval_mono P hr)) hi
  rw [allot,radius,max_eq_left hm,reserve,eval_mul,eval_ofNat,eval_add,eval_one]
  refine (Nat.add_le_add hh hh).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
  exact le_of_eq (by ring)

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
  size := size F D h

theorem source_fits (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Uniform params (fun x => W x.1+B x) U)
    (ho : ∀ z d, Children U S z d) (h : Admissible F D B S P) :
    Fits (source F D U P hs hb hu ho) where
  fit A a z R _ hcap hr := by
    change width F D B S P A a z + width F D B S P A a z ≤
      (capacity z)^2 * (deviceFee R + (reserve P).eval R)
    rw [width_eq F D h A a z]
    exact allot_fit hcap hr

def ChildCost (S : ℕ → ℕ) (Q : Polynomial ℕ) :=
  ∀ z d, capacity z ≤ 2^d → ∀ i, (i,i) ∈ tensorCalls (max 1 (S z)) (capacity z) →
    B (i,capacity z,3*quota S z d) + (U (i,capacity z,3*quota S z d)).length ≤
      (capacity z)^3 * Q.eval d

theorem coarse {b d j k : ℕ} (hb : 2 ≤ b) (h : j ≤ b^5*k) :
    2*(d+1)+j ≤ 64000000000000*b^5*(d + (2*(d+1)+k))^3 := by
  have hi : 1 ≤ b^5 := Nat.one_le_pow _ _ ((by decide : 1 ≤ 2).trans hb)
  have he : 2*(d+1)+k ≤ (d + (2*(d+1)+k))^3 :=
    (Nat.le_add_left ..).trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ b^5*(2*(d+1)+k) := by
      rw [Nat.mul_add (b^5) (2*(d+1)) k]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ hi) h
    _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) he

theorem coarse_fee (hτ : Rank.omega < τ) (ht : τ ≤ 3)
    (hs : Fast S) (hb : Fast (fun y => B (pvOpen y)))
    (hu : Uniform params (fun x => W x.1+B x) U)
    (ho : ∀ z d, Children U S z d) (P : Polynomial ℕ)
    {Q : Polynomial ℕ} (hc : ChildCost U S Q) :
    Nonempty (Fee (source F D U P hs hb hu ho)) := by
  obtain ⟨G,⟨Y,hY⟩,hG⟩ := MainTensor.fifth_bound F D hτ ht
  refine ⟨⟨2*(Polynomial.X+1) + (8*Q+2*Y),?_⟩⟩
  intro A a z _ hcap
  let d := depth A a z
  have hm : Nat.clog 2 (capacity z) ≤ d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hcap
  have hg := hG U (v:=d) (b:=Q.eval d) (cap z) (S z) hm le_rfl (hc z d hcap)
  change (program F D U S P A a z).length ≤ _
  rw [length]
  simp only [eval_add,eval_mul,Polynomial.eval_X,eval_one,eval_ofNat,hY]
  exact coarse (cap z) ((Nat.le_add_left ..).trans hg)

end FourierSchur.MainInstall.Tensor

end
end
