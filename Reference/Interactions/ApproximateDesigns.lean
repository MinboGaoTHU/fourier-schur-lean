import Reference.Hecke.InitialState
import Reference.CircuitPrimitives.CFourBlocks
import Reference.Fourier.RestrictedTransform
import Reference.CircuitPrimitives.SmallAmplify
import Reference.Arithmetic.ModularOperations
import Reference.Fourier.BinaryTransform
import Reference.Arithmetic.FisherSampling
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.ExteriorPowers.MomentEstimates
import Reference.CircuitPrimitives.CapacityInput
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.CircuitPrimitives.CountPhase
import Reference.SchurTransform.TrimmingCost
import Reference.Interactions.TwoGroupLaplacian
import Reference.SchurTransform.TrimmingCircuit
import Reference.Uniformity.GeneratedCircuits
import Reference.Interactions.CommutatorIdentity
set_option Elab.async true

-- C Build Lists Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A site record contains both local directions. The route table
is empty at a list boundary, so no relation crosses that boundary. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildLists
open COneLaw CBuildBase CFourKernel CFourSlots CFourCoeff CBuildScan
variable {m n L : ℕ}

abbrev Context (L : ℕ) := Bool → (SiteInfo L × SlotState L) × (Code L → Code L → Bool)

def Valid (A : Sites m L) (i : Fin m) (x : Context L) : Prop :=
  ∀ b : Bool, let z := x b;
    z.1.1.1.toNat = A.tick b i ∧
    (∀ a, (z.1.1.2 a).toNat = A.tick b i ^ a.val) ∧
    Good A b i z.1.2 ∧
    (∀ j, rank b i = rank b j + 1 → ∀ t r, z.2 t r = decide (r = send A b i j t)) ∧
    (rank b i = 0 → ∀ t r, z.2 t r = false)

end FourierSchur.CBuildLists

end
end

-- C Build Scan Good
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. The live slots, their representative sites and their exact moments -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff CFourLog CFourNumeric Finset
open scoped Classical

variable {m L : ℕ} {A : Sites m L} {b : Bool} {i j k : Fin m} {s t : Code L}
variable {q : SlotState L}

theorem mem_bucket : j ∈ bucket A b i s ↔ rank b j ≤ rank b i ∧ slot A b i j = s := by sorry

theorem strict {j : Fin m} (hs : s ≠ none) (hj : j ∈ bucket A b i s) :
    rank b j < rank b i := by sorry

theorem bucket_none (A : Sites m L) (b : Bool) (i : Fin m) : bucket A b i none = {i} := by sorry

theorem bucket_members (A : Sites m L) (b : Bool) (i : Fin m) (hs : s ≠ none) :
    bucket A b i s = members A i (b,s) := by sorry

theorem Good.members (h : Good A b i q) (hs : s ≠ none) (a : Deg L) :
    ((q s).2.2 a).toNat = ∑ j ∈ CFourLog.members A i (b,s), A.tick b j ^ a.val := by sorry

theorem Good.live (h : Good A b i q) (hs : s ≠ none) (h1 : (q s).1 = true) :
    ∃ j, rank b j < rank b i ∧ slot A b i j = s ∧ A.tick b j = (q s).2.1.toNat := by sorry

theorem Good.empty (h : Good A b i q) (hs : s ≠ none) (h0 : (q s).1 = false) :
    CFourLog.members A i (b,s) = ∅ := by sorry

theorem Good.inactive (h : Good A b i q) (h0 : (q s).1 = false) :
    A.tick b i = (q s).2.1.toNat := by sorry

theorem sum_bound (A : Sites m L) (b : Bool) (S : Finset (Fin m)) (a : Deg L) :
    (∑ j ∈ S, A.tick b j ^ a.val) < 2^(500*L^2+2) := by sorry

theorem first_good (z : SiteInfo L) (hi : rank b i = 0) (hz : z.1.toNat = A.tick b i)
    (hp : ∀ a, (z.2 a).toNat = A.tick b i ^ a.val) :
    Good A b i (first L z) := by sorry

end FourierSchur.CBuildScan

end
end

-- C Two Complexity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. One fixed polynomial for the causal solver

A step costs a polynomial in L independent of the number of sites.
Initialization and storage of the data for all sites add one linear factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.CTwoComplexity
open BitCircuit CBuildBase ElementarySize
open CTwoSystem (precision)
open CTwoRound (M wide full determinantBits scalarCost cost)

variable {r w t : ℕ → ℕ}

theorem lanes : IsPolynomial CFour.width := by sorry

theorem digits : IsPolynomial precision := by sorry

theorem extended (hw : IsPolynomial w) : IsPolynomial (fun i => wide (w i)) := by sorry

theorem determinant (hr : IsPolynomial r) (hw : IsPolynomial w) :
    IsPolynomial (fun i => determinantBits (r i) (w i)) := by sorry

theorem full_digits (hr : IsPolynomial r) (hw : IsPolynomial w) :
    IsPolynomial (fun i => full (r i) (w i)) := by sorry

theorem scalar (hr : IsPolynomial r) (hw : IsPolynomial w) (ht : IsPolynomial t) :
    IsPolynomial (fun i => scalarCost (r i) (w i) (t i)) := by sorry

theorem kernel (hr : IsPolynomial r) (hw : IsPolynomial w) (ht : IsPolynomial t) :
    IsPolynomial (fun i => cost (r i) (w i) (t i)) := by sorry

theorem per_step : IsPolynomial (fun L => CTwoFlow.step (CFour.width L) (precision L) L) := by sorry

def total (L : ℕ) := 6 * CTwoFlow.step (CFour.width L) (precision L) L + 6

theorem polynomial : IsPolynomial total := by sorry

def budget : Polynomial ℕ := polynomial.choose

theorem eval_budget (L : ℕ) : budget.eval L =
    6 * CTwoFlow.step (Fintype.card (Lane L)) (precision L) L + 6 := by sorry

theorem step_le (L : ℕ) :
    CTwoFlow.step (Fintype.card (Lane L)) (precision L) L ≤ budget.eval L := by sorry

theorem word_le (L : ℕ) : width (M (Lane L) (precision L)) ≤ budget.eval L := by sorry

theorem init_arithmetic (m s u v d : ℕ) :
    s + (2+m*(u+2)+2) ≤ s + (m+1)*(6*(u+v+3*d+2)+6) := by sorry

theorem base_arithmetic (m u v d : ℕ) :
    (6*m+1)*d ≤ (m+1)*(6*(u+v+3*d+2)+6) := by sorry

theorem init_le (m L s : ℕ) :
    CTwoFlow.init m (Fintype.card (Lane L)) (precision L) s ≤
      s + (m+1)*budget.eval L := by sorry

theorem base_le (m L : ℕ) :
    width (CTwoFlow.Base m (Lane L) (precision L)) ≤ (m+1)*budget.eval L := by sorry

end FourierSchur.CTwoComplexity

end
end

-- C Two Storage
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Euclidean bounds on the stored corrections and on each rounding -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoStorage
open CTwoBase CTwoRow CTwoStability CTwoSystem CTwoSweep CTwoPrecision
open CTwoRound (Kernel decode)
open Interpolation (EuclideanLE euclidean_of_entries)

variable {m n L : ℕ} {ι : Type} [Fintype ι]

theorem lanes (hn : 0 < n) (hN : 32*n ≤ 2^L) :
    (Fintype.card (CBuildBase.Lane L) : ℝ)^2 ≤ scale L := by sorry

theorem enlarge {M : Block ι} {r s : ℝ} (h : EuclideanLE M r) (he : r ≤ s) :
    EuclideanLE M s := by sorry

theorem single_round (hL : 0 < L) :
    scale L * ((2:ℝ)^precision L)⁻¹ ≤ 1/(scale L ^ 2)^6 := by sorry

variable [DecidableEq ι]
variable (K : Kernel ι (precision L)) (T : Data m ι (precision L)) (p : Fin m → Bool)

theorem round (h : Stable (band T) L) (hs : Size m ι L) (d : Bool) (i : Fin m) :
    EuclideanLE (debt K T p d i) (1/(scale L ^ 2)^6) := by sorry

theorem product (h : Stable (band T) L) (hs : Size m ι L)
    (hr : (Fintype.card ι:ℝ)^2 ≤ scale L) (d : Bool) (i : Fin m) (a b : ι) :
    |exactAt K T p d i a b| ≤ 2*scale L^5 := by sorry

theorem storage (h : Stable (band T) L) (hs : Size m ι L)
    (hr : (Fintype.card ι:ℝ)^2 ≤ scale L) (d : Bool) (i : Fin m) :
    EuclideanLE (decode (corr K T p d i)) (2*(scale L^2)^3+1) := by sorry

end FourierSchur.CTwoStorage

end
end

-- C Build Fixed Analytic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Common precision after logarithm and exponential evaluation -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CBuildFixedAnalytic
open CBuildFixed CBuildFixedBound ElementaryFixed CFourNumeric CFourKernel
open ElementaryArithmetic (shorten)

variable {L : ℕ} {x : Word L}

theorem round_ulp {b : ℕ} (hb : p L ≤ b) {z : W b} {a : ℝ}
    (ha : |a| ≤ 2^(p L)) (hz : |val z - a| ≤ ulp L) :
    |val (shorten b (p L) z) - a| ≤ 2*ulp L := by sorry

theorem log_good (h : 32 ≤ size L) (hd : 1/2 ≤ val x) (hu : val x ≤ 2*size L) :
    Good L 2 (logWord L x) (Real.log (val x)) := by sorry

theorem exp_close (h : 32 ≤ size L) (hx : |val x| ≤ radius L) :
    |val (diagonal L x) - Real.exp (val x)| ≤ 2*ulp L := by sorry

theorem accuracy {e : ℕ} (L : ℕ) (he : e ≤ 100) : B L^e * ulp L ≤ 1 := by sorry

theorem exp_transfer (h : 32 ≤ size L) {y : ℝ} (hy : |y| ≤ ((2*L+3:ℕ):ℝ))
    (he : |Real.exp y| ≤ 3*size L) (hx : |val x-y| ≤ B L^80*ulp L) :
    |val (diagonal L x) - Real.exp y| ≤ B L^82 * ulp L := by sorry

end FourierSchur.CBuildFixedAnalytic

namespace FourierSchur.CBuildFixed
open CFourNumeric CFourKernel CBuildFixedBound ElementaryFixed

theorem diagonal_error {m L : ℕ} (A : Sites m L) (i : Fin m) (c : Bool) (y : Word L)
    (hy : |val y - logSum A i (scale L c)| ≤ ((2:ℝ)^(1000*L^2))⁻¹) :
    |val (diagonal L y) - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹ := by sorry

end FourierSchur.CBuildFixed

end
end

-- C Build Fixed Terms
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Accuracy of every expanded polynomial coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.CBuildFixedTerms
open CBuildFixed CBuildFixedBound CBuildFixedPower ElementaryFixed
open CFourKernel CFourNumeric CFourPolynomial
open Finset hiding val

variable {m L k : ℕ} {x d : Word L}

theorem small_count (h : 32 ≤ size L) {c : ℕ} (hc : c ≤ degree L + 1) :
    (c:ℝ) ≤ B L := by sorry

theorem inverse_small (h : 32 ≤ size L) (hd : 1/2 ≤ val d) : |(val d)⁻¹| ≤ size L := by sorry

theorem lower_small (A : Sites m L) {i j : Fin m} {b : Bool} (hj : rank b j < rank b i) :
    |lower A b i j| ≤ size L := by sorry

theorem gap_upper (A : Sites m L) (i j : Fin m) (b : Bool) {s : ℝ} (hs : |s| ≤ 1/2) :
    gap A b i j s ≤ 2*size L := by sorry

theorem monomial_good (h : 32 ≤ size L) (hx : |val x| ≤ size L) (hd : 1/2 ≤ val d)
    (hk : k ≤ degree L) (a : ℕ) :
    Good L 12 (monomial L x d k a) (mono (val x) (val d) k a) := by sorry

theorem series_good (h : 32 ≤ size L) (hx : |val x| ≤ size L) (hd : 1/2 ≤ val d)
    (a : ℕ) : Good L 13 (expansion L x d a) (poly (degree L) (val x) (val d) a) := by sorry

theorem prefactor_good (h : 32 ≤ size L) (hx : |val x| ≤ size L) (hd : 1/2 ≤ val d)
    {s : Word L} (hs : |val s| ≤ 1/2) (a : ℕ) :
    Good L 16 (mul (mul s (invWord L d)) (expansion L x d a))
      (val s*(val d)⁻¹ * poly (degree L) (val x) (val d) a) := by sorry

theorem prefactor_small (h : 32 ≤ size L) (hx : |val x| ≤ size L) (hd : 1/2 ≤ val d)
    {s : Word L} (hs : |val s| ≤ 1/2) (a : ℕ) :
    |val s*(val d)⁻¹ * poly (degree L) (val x) (val d) a| ≤ B L^7 := by sorry

end FourierSchur.CBuildFixedTerms

end
end

-- C One Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. A weighted hybrid bound on the exact physical branch amplitudes.
The hypothesis on probabilities is needed only at positive-mass prefixes. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneError
open Model COneTree COneFlow COneRotation Finset

variable {m k L : ℕ}

theorem triangle {ι : Type} [Fintype ι] {f : ι → ℂ} (g : ι → ℂ) {h : ι → ℂ}
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : ∑ i, ‖f i - g i‖^2 ≤ u^2) (h₂ : ∑ i, ‖g i - h i‖^2 ≤ v^2) :
    ∑ i, ‖f i - h i‖^2 ≤ (u+v)^2 := by sorry

def model (u : ℝ) (b : Bool) : ℂ :=
  (Real.sqrt (if b then 1-u else u) : ℂ)

def scale (L : ℕ) := ((2:ℝ)^L)⁻¹^6

theorem scale_pos (L : ℕ) : 0 < scale L := by sorry

theorem scale_square (L : ℕ) : scale L ^ 2 = ((2:ℝ)^L)⁻¹^12 := by sorry

theorem clipped {p : Prob L} {u ξ : ℝ} (hu : u ≤ 1) (h : |val p-u| ≤ ξ) :
    |clip p-u| ≤ ξ := by sorry

theorem local_error {p : Prob L} {u : ℝ} {f : Bool → ℂ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : |val p-u| ≤ ((2:ℝ)^L)⁻¹^12)
    (hf : ∑ b, ‖f b - ideal p b‖^2 ≤ ((2:ℝ)^L)⁻¹^12) :
    ∑ b, ‖f b - model u b‖^2 ≤ ((1 + Real.sqrt 2)*scale L)^2 := by sorry

theorem child_model {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (x : Bits k) (hk : k < m) (b : Bool) :
    (Real.sqrt (mass q (snoc k (x,b))) : ℂ) =
      (Real.sqrt (mass q x) : ℂ) * model (chance q (extend x) ⟨k,hk⟩) b := by sorry

theorem tree_error {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (hsum : ∑ y, q y = 1)
    {f : Bits m → Fin m → Bool → ℂ} (hf : ∀ y i, ∑ b, ‖f y i b‖^2 = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ {j} (x : Bits j) (hj : j < m), 0 < mass q x →
      ∑ b, ‖f (extend x) ⟨j,hj⟩ b - model (chance q (extend x) ⟨j,hj⟩) b‖^2 ≤ δ^2)
    (hk : k ≤ m) :
    ∑ x : Bits k, ‖branch f k x - (Real.sqrt (mass q x) : ℂ)‖^2 ≤ ((k:ℝ)*δ)^2 := by sorry

def Accurate (q : Bits m → ℝ) (p : Bits m → Fin m → Prob L) : Prop :=
  ∀ z i, 0 < (∑ y : Bits m with ∀ j < i, y j = z j, q y) →
    |val (p z i) - chance q z i| ≤ ((2:ℝ)^L)⁻¹^12

theorem approximate {q : Bits m → ℝ} (hq : ∀ y, 0 ≤ q y) (hsum : ∑ y, q y = 1)
    {p : Bits m → Fin m → Prob L} (hp : Accurate q p)
    {f : Prob L → Bool → ℂ} (hf : ∀ v, ∑ b, ‖f v b‖^2 = 1)
    (hrot : ∀ v, ∑ b, ‖f v b - ideal v b‖^2 ≤ ((2:ℝ)^L)⁻¹^12) :
    ∑ z, ‖branch (fun y i => f (p y i)) m z - (Real.sqrt (q z) : ℂ)‖^2 ≤
      ((m:ℝ)*((1 + Real.sqrt 2)*scale L))^2 := by sorry

theorem total {n : ℕ} {q d : Bits m → ℝ} (hm : m ≤ n) (hq : ∀ y, 0 ≤ q y)
    (hsum : ∑ y, q y = 1) {p : Bits m → Fin m → Prob L} (hp : Accurate q p)
    {f : Prob L → Bool → ℂ} (hf : ∀ v, ∑ b, ‖f v b‖^2 = 1)
    (hrot : ∀ v, ∑ b, ‖f v b - ideal v b‖^2 ≤ ((2:ℝ)^L)⁻¹^12)
    (hclose : ∑ z, (Real.sqrt (d z) - Real.sqrt (q z))^2 ≤ ((n:ℝ)*scale L)^2) :
    ∑ z, ‖branch (fun y i => f (p y i)) m z - (Real.sqrt (d z) : ℂ)‖^2 ≤
      (5*(n:ℝ)*scale L)^2 := by sorry

end FourierSchur.COneError

end
end

-- C One Rotation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.1. Coherent binary preparation from a dyadic probability

The probability register is preserved. Equality is vector equality with
all auxiliary wires initialized and restored, even when the probability
is clipped. The first branch fires with certainty at the upper endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.COneRotation
open Model NandCompiler BitCircuit ElementaryFixed ElementarySize Real

def budget (L : ℕ) := (16*angleFee L+1) + (bitsOut L+1)*(384*angleFee L+3)

theorem budget_poly : IsPolynomial budget := by sorry

def amplitude (t : ℝ) (b : Bool) : ℂ :=
  if b then (sin (2*t):ℂ) else (cos (2*t):ℂ)

theorem amplitude_unit (t : ℝ) : (∑ b, ‖amplitude t b‖^2) = 1 := by sorry

theorem amplitude_error {L : ℕ} (x : Word L) (t : ℝ)
    (h : |t - target x| ≤ 4*((2:ℝ)^prec L)⁻¹) :
    (∑ b, ‖amplitude t b - ideal x b‖^2) ≤ ((2:ℝ)^L)⁻¹^12 := by sorry

theorem prepare (L : ℕ) :
    ∃ a : ℕ, a ≤ budget L ∧ ∃ c : Circuit (width (Word L)+1+a),
      c.length ≤ budget L ∧ ∃ coeff : Word L → Bool → ℂ, ∀ p,
        run c (ket (join (join (code p) (zeros 1)) (zeros a))) =
          (∑ b : Bool, coeff p b • ket (join (join (code p) (fun _ : Fin 1 => b)) (zeros a))) ∧
        (∑ b, ‖coeff p b‖^2) = 1 ∧
        (∑ b, ‖coeff p b - ideal p b‖^2) ≤ ((2:ℝ)^L)⁻¹^12 ∧
        (2^(12*L+1) ≤ p.toNat → coeff p false = 1 ∧ coeff p true = 0) := by sorry

end FourierSchur.COneRotation

end
end

-- Query Capacity Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. A physical router for paired columns

Each packed carrier contains a pair of letters with padding flags and any
auxiliary tags. The last scale uses its original power-of-two stride.
Only its first K cells per row are passed to a K-letter interaction.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset Capacity CapacityCircuit CapacityOrder CapacityRouting RoutingRecord
open CapacityPayload CapacityInput PhysicalRouting
variable {M K b : ℕ}

def stride (K : ℕ) : ℕ := 2^Nat.clog 2 K

def bank (hK : K ∈ buckets M) : Fin (scales (2*M)) :=
  ⟨Nat.clog 2 K,Nat.lt_succ_of_le (Nat.clog_mono_right 2
    ((bucket_spec hK).1.trans (show M ≤ 2*M by omega)))⟩

theorem active_iff (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) (i : Fin (2*M)) :
    eligible x (stride K) i = true ↔ i ∈ bucket M x.len K := by sorry

theorem stable (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) {i j : Fin (2*M)}
    (hi : i ∈ bucket M x.len K) (hij : i < j) :
    rank x (stride K) i < rank x (stride K) j := by sorry

theorem index_bound (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) (i : Fin (2*M)) (hi : i ∈ bucket M x.len K) :
    rank x (stride K) i < 4*M/K ∧
    ∀ p, p < stride K → rank x (stride K) i * stride K + p < N (2*M) := by sorry

theorem routed_letter (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) (i : Fin (2*M)) (hi : i ∈ bucket M x.len K)
    (v : Fin (2*M) → ℕ → Word b) (p : ℕ) (hp : p < K) :
    (((replace x v).2 (bank hK)).1
      ⟨rank x (stride K) i * stride K + p,
        (index_bound x hx hK i hi).2 p (hp.trans_le (bucket_spec hK).2.1)⟩) =
      slot (write x v) i p := by sorry

theorem spare (x : Layout (2*M) b) (hx : ∀ i, x.len i ≤ M)
    (hK : K ∈ buckets M) (i : Fin (2*M)) (hi : i ∈ bucket M x.len K)
    (v : Fin (2*M) → ℕ → Word b) (p : ℕ) (hp : K ≤ p) (hp' : p < stride K) :
    (ofLex (ofLex (ofLex (((replace x v).2 (bank hK)).1
      ⟨rank x (stride K) i * stride K + p,
        (index_bound x hx hK i hi).2 p hp'⟩)).2).2).2 = 0 := by sorry

def budget (M b : ℕ) :=
  1010000*(2*M)*(b+Nat.clog 2 (2*(2*M)))*(Nat.clog 2 (2*(2*M)))^3

theorem physical (M b : ℕ) (hM : 0 < M) :
    Reversible
      (fun z : Layout (2*M) b × (Fin (2*M) → ℕ → Word b) => input (write z.1 z.2))
      (fun z => replace z.1 z.2) (budget M b) := by sorry

end FourierSchur.QueryCapacity

end
end

-- Query Physical Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Packed routing with time and inactive reference registers
The payload after the pulse need not be the original one.  Compare bits and
headers of the routing network are restored even on a coherent mixture of
different layouts. -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPhysical
open Model NandCompiler BitCircuit RoutingCircuit
open CapacityCircuit CapacityOrder CapacityInput RoutingRecord

theorem reversible {X A B : Type} [Encoding A] [Encoding B] {input : X → A} {output : X → B}
    {G : ℕ} (r : PhysicalRouting.Reversible input output G) :
    Reach (fun i => ket (code (input i))) (fun i => ket (code (output i)))
      (G+(width A+width B)) := by sorry

abbrev Raw (m b : ℕ) := Fin m → Record m b
abbrev Sorted (m b : ℕ) := (Fin m → Capacity.Header m) ×
    (Fin (scales m) → (Fin (N m) → Capacity.Token m b) × (Fin (Q m) → Bool))
abbrev RecordSet (m b t : ℕ) := Bits t × Capacity.Layout m b × (Fin m → ℕ → Word b)

def routeFee (m b : ℕ) := 2010000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3

variable {m b t : ℕ}

def initial (z : RecordSet m b t) : Bits (t + width (Raw m b)) :=
  join z.1 (code (input (CapacityPayload.write z.2.1 z.2.2)))

def sorted (z : RecordSet m b t) : Bits (t + width (Sorted m b)) :=
  join z.1 (code (CapacityPayload.replace z.2.1 z.2.2))

theorem width_sum (m b : ℕ) (hm : 0 < m) :
    width (Raw m b)+width (Sorted m b) ≤ CapacityCost.bound m b := by sorry

theorem routed (m b t : ℕ) (hm : 0 < m) :
    Reach (fun z : RecordSet m b t => ket (initial z))
      (fun z => ket (sorted z)) (routeFee m b) := by sorry

theorem coherent {X I : Type} [Fintype I] (hm : 0 < m)
    (records : X → I → RecordSet m b t) (α : X → I → ℂ) :
    Reach (fun x => ∑ i, α x i • ket (initial (records x i)))
      (fun x => ∑ i, α x i • ket (sorted (records x i))) (routeFee m b) := by sorry

end FourierSchur.QueryPhysical

end
end

-- Query Capacity Pack Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Host addresses form a valid capacity layout
Only the host of each pair contributes a record. The bound is on the
sum of actual list lengths and requires no divisibility or nonempty
hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit Capacity RoutingRecord
variable {n b : ℕ} {m : Marks n}

def extent (m : Marks n) (j : Fin n) :=
  if (row m j).val = j.val then (len m j).val else 0

abbrev Live (m : Marks n) := Σ j : Fin n, Fin (extent m j)
def name (hm : Valid m) (i : Fin n) : Fin n := ⟨(row m i).val,hm.small i⟩

theorem extent_name (hm : Valid m) (i : Fin n) :
    extent m (name hm i) = (len m i).val := by sorry

def ref (hm : Valid m) (i : Fin n) : Live m :=
  ⟨name hm i,⟨(pos m i).val,by rw [extent_name]; exact hm.bound i⟩⟩

def coord (a : Live m) : Fin n × ℕ := (a.1,a.2.val)

theorem coord_inj (m : Marks n) : Function.Injective (coord (m:=m)) := by sorry

theorem ref_eq (hm : Valid m) (i j : Fin n) :
    ref hm i = ref hm j ↔ row m i = row m j ∧ pos m i = pos m j := by sorry

theorem cover (hm : Valid m) (a : Live m) :
    ∃ i, ref hm i = a ∧ host m i = true := by sorry

def place (hm : Valid m) : Live m ↪ Fin n where
  toFun a := (cover hm a).choose
  inj' := Function.LeftInverse.injective (g:=ref hm) (fun a => (cover hm a).choose_spec.1)

theorem place_ref (hm : Valid m) (i : Fin n) (hi : host m i = true) :
    place hm (ref hm i) = i := by sorry

theorem extent_sum (hm : Valid m) : ∑ i, extent m i ≤ n := by sorry

def payload (hm : Valid m) (x : Letters n b) (j : Fin n) (p : ℕ) :=
  Function.extend (coord (m:=m)) (fun a => pairCode b (column m x (place hm a)))
    (fun _ => 0) (j,p)

theorem payload_at (hm : Valid m) (x : Letters n b) (a : Live m) :
    payload hm x a.1 a.2.val = pairCode b (column m x (place hm a)) := by sorry

def layout (hm : Valid m) (x : Letters n b) : Capacity.Layout n (bits b) :=
  ⟨extent m, payload hm x, extent_sum hm, place hm⟩

theorem idx_round (i : Index n) : idx n i.val = i := by sorry

theorem layout_input (hm : Valid m) (x : Letters n b) :
    CapacityInput.input (layout hm x) = output m x := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Query Capacity Pack Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Boolean circuits for pairing and unpairing

All queries for a given side are batched in one sorted join.
The return direction uses a single join at the host addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingCircuit Capacity RoutingRecord RectMark LabelRankJoin LabelRankBits
variable {n b : ℕ}

theorem encode_cost (b : ℕ) : HasCost (pairCode b) 0 := by sorry

theorem decode_cost (b : ℕ) : HasCost (pairCode b).symm 0 := by sorry

abbrev Src (n b : ℕ) := Marks n × Letters n b
abbrev Dst (n b : ℕ) := Marks n × Raw n b

theorem tags_cost {A X : Type} [Encoding A] {v : X → A} {m : X → Marks n}
    (hm : From v m 0) (c : Bool) :
    From v (fun z i => tag (m z) i c) (n*2) := by sorry

theorem source_cost (n b : ℕ) (c : Bool) :
    From (fun z : Src n b => z) (fun z => source z.1 z.2 c) (n*2) := by sorry

def joinCost (n b : ℕ) := n*2 + LabelRankJoin.cost (width (Key n)) b n n

theorem read_cost (n b : ℕ) (c : Bool) :
    From (fun z : Src n b => z) (fun z => read z.1 z.2 c) (joinCost n b) := by sorry

def forward (n b : ℕ) :=
  (joinCost n b + joinCost n b) + n*(2+width (CapacityInput.Record n (bits b))*3)

theorem output_cost (n b : ℕ) :
    From (fun z : Src n b => z) (fun z => output z.1 z.2) (forward n b) := by sorry

theorem returnTable_cost (n b : ℕ) :
    From (fun z : Dst n b => z) (fun z => returnTable z.1 z.2) (n*2) := by sorry

def backward (n b : ℕ) := joinCost n (bits b) + n*(width (Word b)*3)

theorem unpack_cost (n b : ℕ) :
    From (fun z : Dst n b => z) (fun z => unpack z.1 z.2) (backward n b) := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Decode Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 4.2. Recovering the semistandard label from a refinement

The row-major address sort carries the sorted letters as payload. The
reverse direction needs just the letter sort, even on tied letters.
Thus no copy of the content or of the sorting traces remains. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.DecodeRoute
open Tableaux RoutingCircuit CosetCode
open LabelConversion (Tableau raw Record)
open SchurCode (rowMajor)
open BitCircuit (code)
variable {n d : ℕ}

abbrev Tab (n : ℕ) := Fin n → Fin n × Fin n
abbrev Data (n d : ℕ) := Fin n → Record n d
def tab {s : Shape n} (T : SYT s) : Tab n := fun i => (T.val.symm i).val

structure Live (n d : ℕ) where
  l : Tableau n d
  T : SYT l.1
  support : Refines l.2 T

def src (x : Live n d) := (letters x.l.2, tab x.T)
def dst (x : Live n d) := (raw x.l, tab x.T)
def keyArray (x : Live n d) := (letters x.l.2,fun i => toLex (tab x.T i))

theorem perm (x : Live n d) :
    Tuple.sort (keyArray x).2 = (rowMajor x.l.1).trans x.T.val := by sorry

theorem read_records (x : Live n d) (i : Fin n) :
    (ofLex ((LinearOccupationSort.arrange (keyArray x)).1.2 i),
      (LinearOccupationSort.arrange (keyArray x)).1.1 i) = raw x.l i := by sorry

def bill (n d : ℕ) := LinearOccupationSort.sortBill n
  (2*(4*w n+5)+(4*w n+5)+2) (4*w d+5) (w n+w n) (w d)

theorem forward (hn : 2 ≤ n) (hd : 2 ≤ d) : From (@src n d) dst (bill n d) := by sorry

def payload (t : Tableau n d) := fun i => (raw t i).2

theorem sorted_payload (t : Tableau n d) : (Coset.sort (payload t)).val = letters t.2 := by sorry

theorem backward (hn : 2 ≤ n) (hd : 2 ≤ d) : From (@dst n d) src (2+sortCost n d) := by sorry

theorem bill_le (hn : 2 ≤ n) (d : ℕ) : bill n d ≤ sortCost n d := by sorry

theorem physical (hn : 2 ≤ n) (hd : 2 ≤ d) :
    PhysicalRouting.Reversible (@src n d) dst (1000 * sortCost n d) := by sorry

end FourierSchur.DecodeRoute

end
end

-- Hodge Permute Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma 5.2. Sort records carrying both a column and a row key, with
a payload containing the original position. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HodgePermuteSort
open Coset CosetCode BitCircuit RoutingCircuit RoutingRecord StableRouting
open Primitives (width_clog width_clog_lt sorting_network pad sorter_ordered)

variable {k l : ℕ} {X A B : Type} [Encoding A] [Encoding B] [LinearOrder B]
  [Inhabited B] {u : X → A}

def data (x : Fin k → B) (j : ℕ) :=
  if h : j < k then x ⟨j,h⟩ else default

omit [Encoding B] in
theorem sorted_entry (hk : 2 ≤ k) (x : Fin k → B)
    (σ : Coset.Perm k) (hσ : StrictMono (x ∘ σ)) (i : Fin k) :
    (network k).run (pad k (data x)) i.val = ↑(x (σ i)) := by sorry

def charge (k h b : ℕ) :=
  2*k*2 + (2*k*(w k)^2)*(5*(2*1+h+2+(1+b)*3))

theorem order (hk : 2 ≤ k) (hc : Compare B l)
    (x : X → Fin k → B) (hx : From u x 0)
    (σ : X → Coset.Perm k) (hσ : ∀ z, StrictMono (x z ∘ σ z)) :
    From u (fun z i => x z (σ z i)) (charge k l (width B)) := by sorry

end FourierSchur.HodgePermuteSort

end
end

-- Query Scan Defs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Paired lists in an arbitrary flagged stream -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryScan
open RoutingRecord Capacity Finset
variable {n w : ℕ}

abbrev Input (n w : ℕ) := Fin n → Word w × Bool
abbrev Mark (n : ℕ) := Index n × Bool × Index n × Index n × Bool

def pair (z : Input n w) (i : Fin n) : Fin n :=
  (univ.filter fun j => (z j).1 = (z i).1).min' ⟨i,by simp⟩

theorem pair_mem (z : Input n w) (i : Fin n) : (z (pair z i)).1 = (z i).1 := by sorry

theorem pair_le (z : Input n w) (i : Fin n) : pair z i ≤ i := by sorry

theorem pair_eq_iff (z : Input n w) (i j : Fin n) :
    pair z i = pair z j ↔ (z i).1 = (z j).1 := by sorry

def freq (z : Input n w) (i : Fin n) (b : Bool) :=
  #{j : Fin n | (z j).1 = (z i).1 ∧ (z j).2 = b}

def pos (z : Input n w) (i : Fin n) :=
  #{j : Fin n | j < i ∧ (z j).1 = (z i).1 ∧ (z j).2 = (z i).2}

def len (z : Input n w) (i : Fin n) := max (freq z i false) (freq z i true)

def anchor (z : Input n w) (i : Fin n) :=
  decide ((z i).2 = decide (freq z i false < freq z i true))

def marks (z : Input n w) (i : Fin n) : Mark n :=
  (idx n (pair z i).val, (z i).2, idx n (pos z i), idx n (len z i), anchor z i)

def bits (n : ℕ) := Nat.clog 2 (2*n+1)

def rate (n w : ℕ) := 10000000000*(w+Nat.clog 2 (2*n+1)+1)^3

end FourierSchur.QueryScan

end
end

-- Rect Wire Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Sorting the cell mask without performing division on data
The columns and rows are attached to the record at compile time. Sorting
first by the mask, then by column and row, produces the requested block order.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.RectWire
open BitCircuit RoutingCircuit RoutingRecord StableRouting
open Primitives (width_clog width_clog_lt sorting_network pad sorter_ordered)

variable {N d v : ℕ}

abbrev Row (d v : ℕ) := Bool ×ₗ Fin v ×ₗ Fin d

def sortBill (N : ℕ) := 1000*N*(Nat.clog 2 (N+1)+1)^3

theorem sorting_cost (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N) :
    count N*2+(network N).cost*(5*(2*1+(2*1+
      (2*(4*Nat.clog 2 v+5)+(4*Nat.clog 2 d+5)+2)+2)+2+
      (1+(1+(Nat.clog 2 v+Nat.clog 2 d)))*3)) ≤ sortBill N := by sorry

variable [NeZero d] [NeZero v]

def data (x : Fin N → Row d v) (j : ℕ) :=
  if h : j < N then x ⟨j,h⟩ else default

theorem sorted_entry (hk : 2 ≤ N) (x : Fin N → Row d v)
    (σ : Coset.Perm N) (hσ : StrictMono (x ∘ σ)) (i : Fin N) :
    (network N).run (pad N (data x)) i.val = ↑(x (σ i)) := by sorry

variable {X : Type}

theorem sort_rows (hN : 2 ≤ N) (hd : d ≤ N) (hv : v ≤ N)
    (x : X → Fin N → Row d v) (σ : X → Equiv.Perm (Fin N))
    (hσ : ∀ z, StrictMono (x z ∘ σ z)) :
    From x (fun z i => x z (σ z i)) (sortBill N) := by sorry

end FourierSchur.RectWire

end
end

-- Tensor Stable
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. Stable row routing with the original row stream retained

Only the letter register travels with the stable sort. Recomputing the
permutation from the unchanged row register clears every sorting trace.
The inverse uses the sorted list of original positions directly. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.TensorStable
open RoutingCircuit BitCircuit NandCompiler
open CosetCode (sortCost w)
open CosetRoute (small route_on)

variable {l a : ℕ}

abbrev Pair (l a : ℕ) := (Fin l → Fin (a+1)) × (Fin l → Fin a)
def move (z : Pair l a) : Pair l a := (z.1,Coset.move (Coset.sorter z.1) z.2)
def undo (z : Pair l a) : Pair l a := (z.1,Coset.move (Coset.sorter z.1)⁻¹ z.2)

def cost (l a : ℕ) := 2000 * sortCost l (a+1)

theorem undo_move (z : Pair l a) : undo (move z) = z := by sorry

theorem move_undo (z : Pair l a) : move (undo z) = z := by sorry

theorem move_letter (z : Pair l a) (i : Fin l) :
    (move z).2 i = z.2 (Tuple.sort z.1 i) := by sorry

theorem stable (z : Pair l a) (i j : Fin l) (hij : i < j) :
    z.1 (Tuple.sort z.1 i) < z.1 (Tuple.sort z.1 j) ∨
      z.1 (Tuple.sort z.1 i) = z.1 (Tuple.sort z.1 j) ∧ Tuple.sort z.1 i < Tuple.sort z.1 j := by sorry

theorem positions (hl : 2 ≤ l) (ha : 1 ≤ a) :
    From (fun z : Pair l a => z) (fun z => small (Coset.sorter z.1)⁻¹)
      (2+sortCost l (a+1)) := by sorry

theorem route (hl : 2 ≤ l) (ha : 1 ≤ a)
    {g : Pair l a → Coset.Perm l} {s : ℕ}
    (h : From (fun z : Pair l a => z) (fun z => small (g z)) s) :
    From (fun z => z) (fun z => (z.1,Coset.move (g z) z.2)) (s+sortCost l (a+1)) := by sorry

theorem build (hl : 2 ≤ l) (ha : 1 ≤ a) :
    From (fun z : Pair l a => z) move (4+3*sortCost l (a+1)) := by sorry

theorem recover (hl : 2 ≤ l) (ha : 1 ≤ a) :
    From (@move l a) (fun z => z) (2+2*sortCost l (a+1)) := by sorry

theorem bill (hl : 2 ≤ l) (a : ℕ) :
    192*((4+3*sortCost l (a+1))+(2+2*sortCost l (a+1)))+
       3*(width (Pair l a)+width (Pair l a)) ≤ cost l a := by sorry

theorem trivial_case (h : l ≤ 1 ∨ a = 0) (z : Pair l a) : move z = z := by sorry

theorem forward (l a : ℕ) :
    Reach (fun z : Pair l a => ket (code z)) (fun z => ket (code (move z))) (cost l a) := by sorry

theorem backward (l a : ℕ) :
    Reach (fun z : Pair l a => ket (code (move z))) (fun z => ket (code z)) (cost l a) := by sorry

theorem inverse (l a : ℕ) :
    Reach (fun z : Pair l a => ket (code z)) (fun z => ket (code (undo z))) (cost l a) := by sorry

/-- No normalization or injectivity of the list of words is required. -/
theorem coherent (l a : ℕ) :
    ∃ t, t ≤ cost l a ∧ ∃ c : Model.Circuit (width (Pair l a)+t), c.length ≤ cost l a ∧
      ∀ (I : Type) [Fintype I] (z : I → Pair l a) (α : I → ℂ),
      let s := Model.clean _ t (∑ i, α i • ket (code (z i)))
      let w := Model.clean _ t (∑ i, α i • ket (code (move (z i))))
      Model.run c s = w ∧ Model.run (Model.dagger c) w = s := by sorry

theorem cost_le (hl : l ≤ a^2) : cost l a ≤ 24000000000*l*(w a+1)^3 := by sorry

end FourierSchur.TensorStable

end
end

-- Tensor Call Key
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. The shape, original standard tableau, and row-reading label -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open Tableaux
open LabelConversion (Packed)
open scoped Classical

variable {l a : ℕ}

abbrev Key (l : ℕ) := Σ k : Fin (l+1), Σ s : Shape k.val, SYT s
abbrev Header (l : ℕ) :=
  Fin (l+1) × Packed l (Fin l × Fin l) × Packed l (Fin l × Fin l)

def key (x : SchurTrim.Label l a) : Key l := ⟨x.1,x.2.1,x.2.2.2⟩

def rowLabel (x : SchurTrim.Label l a) : SchurTrim.Label l a :=
  ⟨x.1,x.2.1,x.2.2.1,Bypass.rowTableau x.2.1⟩

theorem fits (r : Key l) : r.1.val ≤ l := by sorry

def major [NeZero l] (r : Key l) (i : Fin l) : Fin l × Fin l :=
  if h : i.val < r.1.val then
    SchurTrim.keep (fits r) (SchurCode.rowMajor r.2.1 ⟨i,h⟩).val
  else (0,0)

def positions [NeZero l] (r : Key l) (i : Fin l) : Fin l × Fin l :=
  if h : i.val < r.1.val then
    SchurTrim.keep (fits r) (r.2.2.val.symm ⟨i,h⟩).val
  else (0,0)

def header [NeZero l] (r : Key l) : Header l := (r.1,⟨major r⟩,⟨positions r⟩)

def rows (ha : 2 ≤ a) (r : Key l) (i : Fin l) : Fin a :=
  if h : i.val < r.1.val then
    let j := row (SchurCode.rowMajor r.2.1 ⟨i,h⟩)
    if hj : j.val < a then ⟨j,hj⟩ else ⟨0,by omega⟩
  else ⟨0,by omega⟩

def word (ha : 2 ≤ a) (r : Key l) (x : Word r.1.val a) :=
  SchurFront.zeroWord ha r.1 x

def block (x : SchurFront.VariableInput l a) (r : Key l) : Word r.1.val a → ℂ :=
  Bypass.encode (x.val r.1) r.2.2

def encoded [NeZero l] (ha : 2 ≤ a) (x : SchurFront.VariableInput l a) :=
  ∑ r : Key l, ∑ y : Word r.1.val a, block x r y •
    NandCompiler.ket (NandCompiler.join (BitCircuit.code (header r))
      (SchurFront.variableWord ha r.1 y))

end FourierSchur.TensorCall

end
end

-- Shuffle Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4. Retain the sorted input on its original wires -/
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.ShuffleCopy
open FourierSchur.ShuffleWire FourierSchur.ShuffleRow FourierSchur.Control
open FourierSchur.GridFlagAux (turn pack_turn pack_zero)
open FourierSchur.ShuffleLift (slot slot_ket slot_run slot_block)
namespace FourierSchur.ShuffleControl

variable {k d u r a b : ℕ}

theorem replicate (z : Bits a → Bits b) (hz : Window (fun _ : Unit => z))
    (h₀ : z (zeros a) = zeros b) :
    ∃ c : Circuit (a+b), c.length ≤ a ∧
      ∀ x, run c (ket (join x (zeros b))) = ket (join x (z x)) := by sorry

abbrev body (k d u r : ℕ) := base k d u + r
abbrev wires (k d u r : ℕ) := n k d + body k d u r

def padded (k u r : ℕ) (x : Bits a) :=
  join (join (join x (zeros (m k))) (zeros u)) (zeros r)

theorem padded_zero (k u r a : ℕ) : padded k u r (zeros a) = zeros _ := by sorry

theorem padded_window (k u r a : ℕ) : Window (fun _ : Unit => padded (a := a) k u r) := by sorry

def payload (u r : ℕ) (x : Letters k d) : Bits (body k d u r) :=
  padded k u r (code x)

def blank (u r : ℕ) (μ : Contents k d) : Space (wires k d u r) :=
  ket (join (code μ.val) (zeros (body k d u r)))

def uniformRow (u r : ℕ) (μ : Contents k d) : Space (body k d u r) :=
  amp (Orbit μ) • ∑ x : Orbit μ, ket (payload u r x.val)

def saved (u r : ℕ) (μ : Contents k d) : Space (wires k d u r) :=
  amp (Orbit μ) • ∑ x : Orbit μ, ket (join (code μ.val) (payload u r x.val))

theorem initial_basis (u r : ℕ) (μ : Contents k d) :
    clean _ r (initial u (EuclideanSpace.single μ 1)) = ket (payload u r μ.val) := by sorry

theorem result_expansion (u r : ℕ) (ψ : Row k d) :
    clean _ r (result u ψ) = ∑ μ, ψ μ • uniformRow u r μ := by sorry

theorem result_basis (u r : ℕ) (μ : Contents k d) :
    clean _ r (result u (EuclideanSpace.single μ 1)) = uniformRow u r μ := by sorry

def turnBody (k d u r : ℕ) := turn (flat (n k d) (body k d u r))

theorem saved_slot (u r : ℕ) (μ : Contents k d) :
    saved u r μ = slot (turnBody k d u r) (code μ.val) (uniformRow u r μ) := by sorry

def Plain (c : Circuit (body k d u r)) (δ : ℝ) : Prop :=
  ∀ ψ : Row k d, Error c (clean _ r (initial u ψ)) (clean _ r (result u ψ)) (δ * ‖ψ‖)

def Retained (c : Circuit (wires k d u r)) (δ : ℝ) : Prop :=
  ∀ ψ : Row k d, Error c (∑ μ, ψ μ • blank u r μ) (∑ μ, ψ μ • saved u r μ) (δ * ‖ψ‖)

/-- Exact error energy with a retained control, including all work wires. -/
theorem energy {I : Type} [Fintype I] {N : ℕ} (e : Layout N b a)
    (f : I → Bits a) (hf : Function.Injective f) (c : Circuit b)
    (s t : I → Space b) (α : I → ℂ) :
    ‖run (place e c) (∑ i, α i • slot e (f i) (s i)) -
      ∑ i, α i • slot e (f i) (t i)‖^2 =
    ∑ i, ‖run c (s i) - t i‖^2 * ‖α i‖^2 := by sorry

theorem retain {δ : ℝ} (hδ : 0 ≤ δ) (c : Circuit (body k d u r)) (hc : Plain c δ) :
    ∃ C : Circuit (wires k d u r), C.length ≤ c.length + n k d ∧ Retained C δ := by sorry

end FourierSchur.ShuffleControl

end
end

-- Shuffle Sorted
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4. Recover the missing control by coherent sorting -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.NandCompiler
open FourierSchur.ShuffleCopy FourierSchur.ShuffleRow
namespace FourierSchur.ShuffleSorted

variable {A B X : Type} [Encoding A] [Encoding B] {s t : ℕ}

theorem prepend {f : X → A} {g : X → B} (h : From f g s)
    (p : Wires (width A) t) (z : X → Bits t) (hz : ∀ x, z x ∘ p = code (f x)) :
    ∃ u, u ≤ 16*s ∧ ∃ c : Circuit (width B+t+u), c.length ≤ 192*s+width B ∧
      ∀ x, run c (ket (join (join (zeros (width B)) (z x)) (zeros u))) =
        ket (join (join (code (g x)) (z x)) (zeros u)) := by sorry

def sortNodes (k d : ℕ) := if k ≤ 1 then 0 else 2+sortCost k d

theorem sorting (k d : ℕ) (hd : 2 ≤ d) :
    From (fun x : Letters k d => x) (fun x => (sort x).val) (sortNodes k d) := by sorry

def rowBits (u r : ℕ) {k d : ℕ} (x : Letters k d) := join (inCode u x) (zeros r)

theorem recover (k d u r : ℕ) (hd : 2 ≤ d) :
    ∃ t, t ≤ 16*sortNodes k d ∧ ∃ c : Circuit (n k d+(base k d u+r)+t),
      c.length ≤ 192*sortNodes k d+n k d ∧
      ∀ (μ : Contents k d) (x : Orbit μ),
        run c (ket (join (join (zeros (n k d)) (rowBits u r x.val)) (zeros t))) =
          ket (join (join (code μ.val) (rowBits u r x.val)) (zeros t)) := by sorry

end FourierSchur.ShuffleSorted

end
end

-- Shuffle Orders Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4. A uniform padded permutation next to every input content -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open FourierSchur.Model FourierSchur.Coset FourierSchur.CosetCode
open FourierSchur.BitCircuit FourierSchur.NandCompiler FourierSchur.ShuffleCopy
open FourierSchur.ShuffleWire FourierSchur.ShuffleOrder FourierSchur.ShuffleRow
namespace FourierSchur.ShuffleOrdersCircuit

variable {k d u t a : ℕ}

def label (k : ℕ) : Fisher.Labels (w k) := ⟨start k,boundaries k⟩

theorem append_join {r s : ℕ} (x : Bits r) (y : Bits s) :
    Fin.append x y = join x y := by sorry

theorem basis_window (k t a : ℕ) :
    Window (fun _ : Unit => Fisher.basisBits t a (start k)) := by sorry

def frame (u : ℕ) (μ : Contents k d) (x : Bits (m k)) :=
  join (join (code μ.val) x) (zeros u)

theorem frame_window (k d u : ℕ) : Window (frame (k := k) (d := d) u) := by sorry

theorem frame_inj (k d u : ℕ) :
    Function.Injective (fun μ : Contents k d => frame u μ (zeros (m k))) := by sorry

theorem target_eq (hk : 0 < k) (t a : ℕ) :
    Fisher.target t a (label k) =
      amp (Perm k) • ∑ g : Perm k, ket (Fisher.basisBits t a (start k) (code (images g))) := by sorry

theorem place_orders (hk : 0 < k) (d u : ℕ) {ε : ℝ}
    (c : Circuit (Fisher.wires (w k) t a))
    (hc : Error c (Fisher.source t a (label k)) (Fisher.target t a (label k)) ε) :
    ∃ C : Circuit (base k d u + Fisher.wires (w k) t a),
      C.length ≤ c.length + 2*Fisher.wires (w k) t a ∧ ∀ ψ : Row k d,
      Error C (clean _ _ (initial u ψ)) (clean _ _ (mixed u ψ)) (ε * ‖ψ‖) := by sorry

theorem compose_orders (hk : 0 < k) {ε η : ℝ}
    (c : Circuit (Fisher.wires (w k) t a))
    (hc : Error c (Fisher.source t a (label k)) (Fisher.target t a (label k)) ε)
    (j : Circuit (base k d u)) (hj : Emits j η) :
    ∃ C : Circuit (base k d u + Fisher.wires (w k) t a),
      C.length ≤ j.length + c.length + 2*Fisher.wires (w k) t a ∧ ∀ ψ : Row k d,
      Error C (clean _ _ (initial u ψ)) (clean _ _ (result u ψ)) ((ε+η) * ‖ψ‖) := by sorry

end FourierSchur.ShuffleOrdersCircuit

end
end

-- Small Probability Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Computing a branching probability in fixed precision

For a target corner i, the jth removable corner is paired with the
jth addable corner if j < i and the next addable corner otherwise.
Interlacing will put every resulting ratio in the unit interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1536
noncomputable section
namespace FourierSchur.SmallProbability
open Finset Tableaux SmallFourier SmallCorner SmallCornersBits
open scoped Classical
variable {k p : ℕ}

abbrev Word (p : ℕ) := BitVec (p+1)

def prob (s : Shape k) (i : Fin (cap k)) : ℝ :=
  if h : i ∈ Set.range (up s) then probability s h.choose.val else 0

theorem prob_up (s : Shape k) (u : Up s) : prob s (up s u) = probability s u.val := by sorry

theorem prob_else (s : Shape k) (i : Fin (cap k)) (h : i ∉ Set.range (up s)) :
    prob s i = 0 := by sorry

def rate (k p : ℕ) := 100000000*(Nat.clog 2 (k+1)+p+1)^6

def width (k : ℕ) := Nat.clog 2 (k+1)+3

def delta (a b : Item k) : BitVec (width k) :=
  BitVec.ofInt _ (value a - value b)

def quotient (p : ℕ) (a b c : Item k) : Word p :=
  (ElementaryRatio.division p (delta a b,delta a c)).2.setWidth (p+1)

def unit (p : ℕ) : Word p := BitVec.ofNat _ (2^p)

def mul (p : ℕ) (a b : Word p) : Word p :=
  BitVec.ofNat _ (a.toNat*b.toNat / 2^p)

def skip (i j : Fin (cap k)) : Fin (cap k) :=
  if j < i then j else if h : j.val+1 < cap k then ⟨j.val+1,h⟩ else j

def term (p : ℕ) (z : Data k) (i j : Fin (cap k)) : Word p :=
  if (z.2 j).1 then quotient p (z.1 i) (z.2 j) (z.1 (skip i j)) else unit p

def fold {A : Type} (p : ℕ) (f : A → Word p) : List A → Word p
  | [] => unit p
  | j :: js => mul p (f j) (fold p f js)

def out (k p : ℕ) (z : Data k) (i : Fin (cap k)) : Word p :=
  if (z.1 i).1 then fold p (term p z i) univ.toList else 0

theorem invalid (s : Shape k) (p : ℕ) (i : Fin (cap k)) (h : i ∉ Set.range (up s)) :
    out k p (book s) i = 0 := by sorry

theorem total (s : Shape k) : ∑ i, prob s i = 1 := by sorry

theorem nonneg (s : Shape k) (i : Fin (cap k)) : 0 ≤ prob s i := by sorry

end FourierSchur.SmallProbability

end
end

-- Tensor Rows DAG
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. Boolean DAGs for the two predecessor joins, the parallel
differences and the shared prefix scan used in occupation conversion. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open BitCircuit RoutingCircuit RoutingRecord LabelConversion

variable {l m w : ℕ} {X : Type}

def entries (w : ℕ) (x : Stream l m) : Tape l w := fun i => num w (x i).val
def totals (w : ℕ) (x : Stream l m) : Fin m → BitVec w :=
  fun j => BitVec.ofNat w (freq x j)

theorem update_circuit (w l m : ℕ) :
    From (entries (l:=l) (m:=m) w) (updates w) ((l+1)*2) := by sorry

theorem last_circuit (x : X → Stream l m) (hx : ∀ i, Monotone (x i)) (hm : m < 2^w) :
    From (fun i => entries w (x i)) (fun i => ends w (x i))
      ((l+1)*2 + 2 + joinNodes w w (l+1) m) := by sorry

def diffCost (w : ℕ) := 4+16*(w+1)^3+8*(w+1)^2

theorem difference_circuit (m : ℕ) (hl : l < 2^w) :
    From (ends (l:=l) (m:=m) w) (totals w) (m*diffCost w) := by sorry

theorem scan_circuit (l m w : ℕ) :
    From (totals (l:=l) (m:=m) w) (starts w) (2+m*(6*w+2)) := by sorry

theorem restore_circuit (x : X → Stream l m) (hx : ∀ i, Monotone (x i))
    (hl : l < 2^w) (p : Tape (m+1) w) :
    From (fun i => totals w (x i)) (fun i => p ∘ x i)
      ((2+m*(6*w+2)) + ((m+1)*2+2+joinNodes w w (m+1) l)) := by sorry

end FourierSchur.TensorRows

end
end

-- Tensor Rows Entry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. Encoding a pair (row,letter) into a single address.
A distinct sentinel represents all positions after the retained length. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit RoutingCircuit RoutingRecord Finset

variable {l a w : ℕ} {A X : Type} [Encoding A]

def address (y : Source l a) : Stream l (a*a) := fun i =>
  if i.val < y.1.val then (slot (y.2.1 i) (y.2.2 i)).castSucc else Fin.last (a*a)

theorem address_mono {y : Source l a} (hy : Valid y) : Monotone (address y) := by sorry

theorem address_freq (y : Source l a) (r j : Fin a) :
    freq (address y) (slot r j) = count y j r := by sorry

def payload (ha : 2 ≤ a) (u : Fin a × Fin a → Fin a) (j : Fin (a*a+1)) : Fin a :=
  if h : j.val < a*a then u (coord ⟨j.val,h⟩) else ⟨0,by omega⟩

theorem read_payload (ha : 2 ≤ a) {y : Source l a} (hy : Valid y)
    (u : Fin a × Fin a → Fin a) (hu : u (⟨0,by omega⟩,⟨0,by omega⟩) = ⟨0,by omega⟩) (i : Fin l) :
    payload ha u (address y i) = u (y.2.1 i,y.2.2 i) := by sorry

theorem cast (a w : ℕ) : HasCost (fun i : Fin a => BitVec.ofNat w i.val) (w*2) := by sorry

def addressCost (l w : ℕ) := 4*digits l+13+7*w+16*(w+1)^3+8*(w+1)^2

theorem address_cost (l a w : ℕ) :
    From (fun y : Source l a => y) (fun y i => num w (address y i).val) (l*addressCost l w) := by sorry

def trimPrice (a : ℕ) := digits a*2 + digits a*(4*digits a+8)

theorem trim_word (ha : 2 ≤ a) (hw : a ≤ 2^w) {f : X → A} {i : X → Fin a}
    (h : From f (fun x => num w (i x).val) 0) : From f i (trimPrice a) := by sorry

theorem decode_word (ha : 2 ≤ a) (hw : a ≤ 2^w)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) (u : Fin a × Fin a → Fin a)
    (hu : u (⟨0,by omega⟩,⟨0,by omega⟩) = ⟨0,by omega⟩) :
    From (fun x i => num w (payload ha u (address (y x) i)).val)
      (fun x i => u ((y x).2.1 i,(y x).2.2 i)) (l*trimPrice a) := by sorry

end FourierSchur.TensorRows

end
end

-- Height Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The transposition field of the gate-bound recursion -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HeightBudget
open Model GateBounds SignComplete
variable {n : ℕ} {ε : ℝ}

theorem binary : (1:ℝ)/2 ≤ Real.log 2 := by sorry

theorem scale (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) :
    2 ≤ Real.log (2*n/ε) ∧
    (Nat.clog 2 (n+1):ℝ) + 1 ≤ 3 * Real.log (2*n/ε) := by sorry

theorem budget (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) {c : ℝ} (hc : 43 ≤ c) :
    (cost n : ℝ) ≤ n * Real.log (2*n/ε)^c := by sorry

theorem transpose (hn : 2 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/10) {c : ℝ} (hc : 43 ≤ c) :
    ∀ v g, 1 ≤ v → (narrow Main.data n v).has g (ε/3) →
      (short Main.data n v).has (g + n * Real.log (2*n/ε)^c) (ε/3) := by sorry

end FourierSchur.HeightBudget

end
end

-- Label Conversion Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.5. Both directions of the packed label conversion

Only the alphabet routines inspect the d-ary letters. All rank records,
row offsets and cells in the two sorted joins use widths depending on n.
The R by R grid is stored in row-major order.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.LabelConversion

open BitCircuit RoutingCircuit RoutingRecord

variable {n d : ℕ}

abbrev AlphabetEntry (d : ℕ) := Bool × Word (Nat.clog 2 d)

abbrev GT (n d : ℕ) :=
  Packed (min n d) (AlphabetEntry d) × Packed (min n d * min n d) (Index n)

def occupied (t : Tableau n d) : Fin (min n d) → AlphabetEntry d :=
  LabelRank.alphabet (symbols t)

def augmented (t : Tableau n d) := (occupied t,(actual t).ranked)

def logical (t : Tableau n d) := (occupied t,(actual t).grid)

def output (t : Tableau n d) : GT n d := (⟨occupied t⟩,⟨(actual t).grid⟩)

def fullOutput (l : Tableaux.SchurLabel n d) := (output (tableau l),standard l)

theorem actual_ranked (t : Tableau n d) :
    (actual t).ranked = (coordinates t,LabelRank.rank (symbols t)) := by sorry

theorem augment (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@splitInput n d) (@augmented n d) (2*LabelRank.budget n d) := by sorry

theorem letters (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@augmented n d) (@splitInput n d) (LabelRank.budget n d) := by sorry

theorem collect_grid (n d : ℕ) :
    From (@augmented n d) (@logical n d) (Layout.forwardNodes n (min n d)) := by sorry

theorem recover_cells (n d : ℕ) :
    From (@logical n d) (@augmented n d) (Layout.backwardNodes n (min n d)) := by sorry

theorem pack_grid (n d : ℕ) : From (@logical n d) (@output n d) 0 := by sorry

theorem unpack_grid (n d : ℕ) : From (@output n d) (@logical n d) 0 := by sorry

def toGT (n d : ℕ) := splitNodes n + 2*LabelRank.budget n d + Layout.forwardNodes n (min n d)

def fromGT (n d : ℕ) := Layout.backwardNodes n (min n d) + LabelRank.budget n d + fuseNodes n

theorem forward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@cellInput n d) (@output n d) (toGT n d) := by sorry

theorem backward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@output n d) (@cellInput n d) (fromGT n d) := by sorry

theorem full_forward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@fullInput n d) (@fullOutput n d) (toGT n d) := by sorry

theorem full_backward (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    From (@fullOutput n d) (@fullInput n d) (fromGT n d) := by sorry

end FourierSchur.LabelConversion

end
end

-- Pulse Route Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Stable within-group positions from one all-group sorting network

A single inclusive scan resets at key changes. Unsorting the counts gives
the zero-based occurrence number at each original position. In particular
an extra query appended for a group receives the entire group length.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.StableRouting FourierSchur.RestoreRouting
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
namespace FourierSchur.PulseRoute

variable {p n : ℕ}

def earlier (x : Fin n → Word p) (i : Fin n) :=
  Finset.univ.filter fun j => j < i ∧ x j = x i

def widthN (n : ℕ) := Nat.clog 2 (n+1)

theorem room (n : ℕ) : n < 2^widthN n := by sorry

theorem earlier_le (x : Fin n → Word p) (i : Fin n) : (earlier x i).card ≤ n := by sorry

def rank (x : Fin n → Word p) (i : Fin n) : Word (widthN n) :=
  ⟨(earlier x i).card,(earlier_le x i).trans_lt (room n)⟩

theorem rank_perm (x : Fin n → Word p) (σ : Equiv.Perm (Fin n))
    (hs : ∀ i j, i ≤ j → x (σ i) = x (σ j) → σ i ≤ σ j) (i : Fin n) :
    rank x (σ i) = rank (x ∘ σ) i := by sorry

theorem rank_start (x : Fin n → Word p) (i : Fin n) (hi : i.val = 0) :
    (rank x i).val = 0 := by sorry

theorem rank_step (x : Fin n → Word p) (ho : Monotone x)
    (i j : Fin n) (hs : i.val + 1 = j.val) :
    (rank x j).val = if x i < x j then 0 else (rank x i).val + 1 := by sorry

def data (x : Fin n → Word p) : Data p 0 n := fun i => (x i,0)

def run (x : Data p 0 n) : ℕ → BitVec (widthN n)
  | 0 => 0
  | i+1 => if decide (LabelRankScan.read x i < LabelRankScan.read x (i+1)) then 0
    else run x i + 1

theorem run_exact (x : Fin n → Word p) (σ : Equiv.Perm (Fin n))
    (hr : ∀ i : Fin n, LabelRankScan.read (data x) i.val = x (σ i))
    (ho : Monotone (x ∘ σ)) (i : ℕ) (hi : i < n) :
    (run (data x) i).toNat = (rank (x ∘ σ) ⟨i,hi⟩).val := by sorry

theorem rank_exact (x : Fin n → Word p) (i : Fin n) :
    LabelRankBits.toWord (restore (data x) (run (data x)) i) = rank x i := by sorry

def stepCost (p n : ℕ) := 4*p + 9*widthN n + 15

theorem run_cost (p n : ℕ) :
    From (fun x : Data p 0 n => result x) (fun x => take (count n) (run x))
      (2 + count n * stepCost p n) := by sorry

def rankCost (p n : ℕ) := n*2 + (SortedJoin.nodes p (widthN n) n +
  (2 + count n * stepCost p n))

theorem rank_cost (p n : ℕ) :
    From (fun x : Fin n → Word p => x) rank (rankCost p n) := by sorry

end FourierSchur.PulseRoute

end
end

-- Pulse Sparse Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# A clean two-way circuit for the H.1 auxiliary table

The circuit is shared across all occupied sets and sparse mode vectors.
Overflow selects the old table and sets a bypass flag. Both the address
register and the table are available to downstream controlled operations.
The adjoint drops the flag, reconstructing it from the recomputed union.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
namespace FourierSchur.PulseSparse

variable {p b m K : ℕ}

structure Frame (p b m K : ℕ) where
  x : Modes p b
  q : Requests p K
  bound : (support x).card ≤ m

abbrev Book (p b m K : ℕ) := Table p b m × (Fin K → Word (p+1))

def stored (z : Frame p b m K) : Book p b m K :=
  (rows m z.x (support z.x),codeQ z.q)

def blocked (z : Frame p b m K) := decide (m < (domain z.x z.q).card)

def visible (z : Frame p b m K) :=
  if blocked z then support z.x else domain z.x z.q

def opened (z : Frame p b m K) : Bool × Book p b m K :=
  (blocked z,rows m z.x (visible z),codeQ z.q)

theorem visible_ok (z : Frame p b m K) :
    support z.x ⊆ visible z ∧ (visible z).card ≤ m := by sorry

theorem opened_rep (z : Frame p b m K) :
    Rep z.x (visible z) (opened z).2.1 := by sorry

theorem insert_zero (z : Frame p b m K) (h : blocked z = false) (a : Word p)
    (ha : a ∈ occupied z.q) (hz : z.x a = 0) :
    ∃ i, (opened z).2.1 i = (key a,0) := by sorry

theorem overflow_bypass (z : Frame p b m K) (h : m < (domain z.x z.q).card) :
    opened z = (true,stored z) := by sorry

theorem recover (z : Frame p b m K) :
    (compress (opened z).2.1,(opened z).2.2) = stored z := by sorry

theorem addr_inj : Function.Injective (addr (p := p)) := by sorry

theorem stored_inj : Function.Injective (stored (p := p) (b := b) (m := m) (K := K)) := by sorry

theorem opened_inj : Function.Injective (opened (p := p) (b := b) (m := m) (K := K)) := by sorry

def workspace (z : Frame p b m K) := (expand (stored z).1 z.q,stored z)

theorem workspace_exact (z : Frame p b m K) :
    (workspace z).1 = rows (m+K) z.x (domain z.x z.q) := by sorry

theorem flag_exact (z : Frame p b m K) :
    overflow m K (workspace z).1 = blocked z := by sorry

def forwardCost (p b m K : ℕ) := expandCost p b m K +
  ((4*(p+1)+7) + ((4*(p+1)+7) + m*(p+1+b)*3))

theorem forward (p b m K : ℕ) :
    From (stored (p := p) (b := b) (m := m) (K := K)) opened (forwardCost p b m K) := by sorry

theorem backward (p b m K : ℕ) :
    From (opened (p := p) (b := b) (m := m) (K := K)) stored (compressCost p b m) := by sorry

def bookWidth (p b m K : ℕ) := m*(p+1+b)+K*(p+1)

theorem book_width (p b m K : ℕ) : width (Book p b m K) = bookWidth p b m K := by sorry

def price (p b m K : ℕ) :=
  192*(forwardCost p b m K + compressCost p b m) + 3*(bookWidth p b m K+(1+bookWidth p b m K))

theorem physical (p b m K : ℕ) :
    PhysicalRouting.Reversible (stored (p := p) (b := b) (m := m) (K := K)) opened
      (price p b m K) := by sorry

theorem circuit (p b m K : ℕ) :
    Reach (fun z : Frame p b m K => NandCompiler.ket (code (stored z)))
      (fun z => NandCompiler.ket (code (opened z))) (price p b m K) := by sorry

end FourierSchur.PulseSparse

end
end

-- Small Valid Bundle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Reversible simultaneous validation of the two paths. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section
namespace FourierSchur.SmallValid
open BitCircuit SmallBatch
open scoped Classical
variable {k r m : ℕ} (c : Chunks k r m)

theorem read_cost (a : Bool) (k : ℕ) : HasCost (read (k:=k) a) 0 := by sorry

def responses (i : Fin (7*r)) (j : Fin r) (z : Raw k) : Fin m → Bool :=
  let t := (groups r i).1
  result c (mode t) (decode (read (side false t) z)) (decode (read (side true t) z))
    (groups r i).2 j

def merge (m : ℕ) (i : Fin (7*r)) : (Fin r → Fin m → Bool) → Bool :=
  combine (mode (groups r i).1)

theorem combine_accepted (hc : Covers c) (z : Raw k) :
    checkAll (fun i => merge m i (fun j => responses c i j z)) = accepted z := by sorry

def scratch (k r m : ℕ) :=
  work (7*r) r m (flagPrice k m) (m*(r+3)+2) (7*r+2)

def gates (k r m : ℕ) :=
  cost (7*r) r m (flagPrice k m) (m*(r+3)+2) (7*r+2)

theorem validate (hc : Covers c) (hm : 0 < m) (hm' : m ≤ k) :
    Realizes (accepted (k:=k)) (scratch k r m) (gates k r m) := by sorry

end FourierSchur.SmallValid

end
end

-- Small Rows Match
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Chunked stable lookup for nondecreasing payloads at equal keys.
Repeated final records in the last chunk are allowed. Zero is returned
for every missing query, including queries between two occupied keys. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section
namespace FourierSchur.SmallRows
open BitCircuit RoutingCircuit RoutingRecord SparseLookup Finset
open SmallValid (chunks blocks spanSize)
open scoped Classical
variable {k w m n : ℕ}

def answer (d : Table w m) (q : Arr w n) (i : Fin n) : Word w :=
  let v := SmallValid.fetch d q i
  if v.1 then v.2 else 0

def Ordered (d : Table w m) : Prop :=
  ∀ i j, i ≤ j → (d i).1 = (d j).1 → (d i).2 ≤ (d j).2

def Match (d : Table w m) (q y : Word w) : Prop :=
  (∀ j, (d j).1 = q → (d j).2 ≤ y) ∧
    (y ≠ 0 → ∃ j, (d j).1 = q ∧ (d j).2 = y)

theorem zero_le (x : Word w) : 0 ≤ x := by sorry

theorem answer_le (d : Table w m) (q : Arr w n) (i : Fin n) (y : Word w)
    (h : ∀ j, (d j).1 = q i → (d j).2 ≤ y) : answer d q i ≤ y := by sorry

theorem payload_le (d : Table w m) (hd : Ordered d) (q : Arr w n) (i : Fin n)
    (j : Fin m) (h : (d j).1 = q i) : (d j).2 ≤ answer d q i := by sorry

theorem chunk_order (hk : 0 < k) (d : Table w k) (hd : Ordered d) (a : Fin (blocks k)) :
    Ordered (d ∘ chunks hk a) := by sorry

def reports (hk : 0 < k) (d : Table w k) (q : Arr w n)
    (a : Fin (blocks k)) (i : Fin n) := answer (d ∘ chunks hk a) q i

def aggregate {r : ℕ} (f : Fin r → Arr w n) (i : Fin n) :=
  univ.sup (fun a => f a i)

theorem aggregate_eq (hk : 0 < k) (d : Table w k) (hd : Ordered d)
    (q y : Arr w n) (h : ∀ i, Match d (q i) (y i)) :
    aggregate (reports hk d q) = y := by sorry

end FourierSchur.SmallRows

end
end

-- Fisher Conversion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 4.3. Reversible conversion between image lists and digit registers

A single circuit implements this conversion both before and after the
parallel digit preparation. Its inverse restores the boundary map and
removes every flag and digit from the output.
-/

set_option autoImplicit false
noncomputable section
open FourierSchur.RoutingRecord FourierSchur.BitCircuit FourierSchur.RoutingCircuit
open FourierSchur.FisherParallel FourierSchur.NandCompiler FourierSchur.Model
open FourierSchur.PhysicalRouting
namespace FourierSchur.Fisher
open scoped InnerProductSpace Classical

variable {w m : ℕ} {X : Type}

def ordered (s y : Vec w) : Vec w × Vec w := (s,fun i => block (reflect y) 0 (2^w) i)

def packed (m : ℕ) (s y : Vec w) : Bundle w m := pack m (reflect s) y

def conversionCost (w : ℕ) :=
  2*(2^w*(20*w+17)) + SparseFisher.budget w + 2^w*(w*(4*w+8)+2)

def price (w m : ℕ) := 384*conversionCost w + 2*(2^w*w) + 2^w*(w+w+w+m)

theorem reflected_valid (y : Vec w) : Valid (reflect y) := by sorry

theorem ordered_zero (s : Vec w) : ordered s (fun _ => 0) = (s,id) := by sorry

theorem images_from (m : ℕ) (s y : X → Vec w) (hs : ∀ x, Valid (s x)) :
    From (fun x => packed m (s x) (y x)) (fun x => ordered (s x) (y x))
      (conversionCost w) := by sorry

theorem digits_from (m : ℕ) (s y : X → Vec w) (hy : ∀ x, Valid (y x)) :
    From (fun x => ordered (s x) (y x)) (fun x => packed m (s x) (y x))
      (conversionCost w) := by sorry

theorem conversion (m : ℕ) (s y : X → Vec w) (hs : ∀ x, Valid (s x)) (hy : ∀ x, Valid (y x)) :
    Reversible (fun x => ordered (s x) (y x)) (fun x => packed m (s x) (y x)) (price w m) := by sorry

def entry (m u : ℕ) (s y : Vec w) :=
  join (join (code (ordered s y)) (zeros (width (Bundle w m)))) (zeros u)

theorem ket_inner {n : ℕ} (x : Bits n) (ψ : Space n) : ⟪ket x,ψ⟫_ℂ = ψ x := by sorry

theorem array_coefficients (w m : ℕ) (c : Circuit (w+w+w+m)) :
    ∃ u, u ≤ price w m ∧ ∃ C : Circuit (width (Vec w × Vec w)+width (Bundle w m)+u),
      C.length ≤ 2*price w m+2^w*c.length ∧
        ∀ (s y r z : Vec w), Valid s → Valid y → Valid r → Valid z →
        run C (ket (entry m u s y)) (entry m u r z) =
          ∏ i, run c (ket ((packed m s y i).val)) (packed m r z i).val := by sorry

end FourierSchur.Fisher

end
end

-- Design Final
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Balanced entry designs from independent nearest-neighbour gates -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DesignFinal
open Model (UnitaryOn difference)
open DesignWalk (design Comparison qubit)
open DesignSize (steps rate overlap)
open DesignLocal (letter)
open scoped Classical

/-- No algebraicity condition is needed. The rate of convergence is
obtained from finite precision approximation on two qubits. -/
theorem lemma_7_3 {I : Type} [Fintype I] [Nonempty I] (S : I → UnitaryOn 2)
    (hdet : ∀ i, LinearMap.det (S i).toLinearEquiv.toLinearMap = 1)
    (hinv : ∀ i, ∃ j, S j = (S i)⁻¹)
    (hdense : ∀ V : UnitaryOn 2, LinearMap.det V.toLinearEquiv.toLinearMap = 1 →
      ∀ δ : ℝ, 0 < δ → ∃ w : List I, ‖difference V (w.map S).prod‖ ≤ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b T : ℕ, ∀ δ : ℝ, ∀ hb : 2 ≤ b, 1 ≤ T → 0 < δ → δ < 1 →
      letI : NeZero (b-1) := ⟨by omega⟩
      ∃ n : ℕ, (n:ℝ) ≤ 2*((b:ℝ)^3*(C*(T:ℝ)^4044)+1)*(b*Fintype.card I:ℕ)*
        Real.log (1/δ)+1 ∧ (design (letter S b) n).Good T δ := by sorry

end FourierSchur.DesignFinal

end
end

-- Effective Library Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-time multiplication of arbitrary binary integers
The iterative state consists of unprocessed multiplier bits, the
multiplicand, and a possibly padded accumulator. The padding grows
by at most the multiplicand's length plus two per multiplier bit.
-/
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.EffectiveLibraryMultiply
open Computability EffectiveLibraryBits EffectiveLibraryCarry
open FlipTM (value)
open Polynomial

abbrev Registers := Digits × Digits × Digits

def update (b : Bool) (m acc : Digits) : Digits :=
  if b then plus (false::acc,m) else false::acc

def step (w : Registers) : Registers :=
  (w.1.tail,w.2.1,update (head w.1) w.2.1 w.2.2)

theorem step_fast : Fast step := by sorry

theorem update_size (b : Bool) (m acc : Digits) :
    (update b m acc).length ≤ acc.length + (m.length+2) := by sorry

theorem step_size (w : Registers) (n : ℕ) :
    size (step^[n] w) ≤ size w + n*(w.2.1.length+2) := by sorry

theorem update_value (b : Bool) (m acc : Digits) :
    value (update b m acc) = 2 * value acc + b.toNat * value m := by sorry

theorem step_value (a m z : Digits) (xs : Digits) :
    let r := step^[a.length] (a.reverse ++ xs,m,z)
    r.1 = xs ∧ r.2.1 = m ∧
    value r.2.2 = 2^a.length * value z + value a * value m := by sorry

def product (v : Digits × Digits) : Digits :=
  (step^[v.1.length] (v.1.reverse,v.2,[])).2.2

theorem product_fast : Fast product := by sorry

theorem product_value (a b : Digits) : value (product (a,b)) = value a * value b := by sorry

end FourierSchur.EffectiveLibraryMultiply

end

/-! # Ordinary signed binary integers without a magnitude restriction -/
noncomputable section
namespace FourierSchur.EffectiveLibraryBinary
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryBits
open EffectiveLibraryCarry EffectiveLibraryMultiply
open FlipTM (value)

theorem bits : Fast encodeNat := by sorry

theorem from_bits : Fast value := by sorry

theorem value_encode (n : ℕ) : value (encodeNat n) = n := by sorry

theorem nat_add : Fast (fun x : ℕ × ℕ => x.1 + x.2) := by sorry

theorem nat_sub : Fast (fun x : ℕ × ℕ => x.1 - x.2) := by sorry

theorem nat_lt : Fast (fun x : ℕ × ℕ => decide (x.1 < x.2)) := by sorry

theorem nat_mul : Fast (fun x : ℕ × ℕ => x.1 * x.2) := by sorry

theorem nat_le : Fast (fun z : ℕ × ℕ => decide (z.1 ≤ z.2)) := by sorry

theorem nat_eq : Fast (fun z : ℕ × ℕ => decide (z.1 = z.2)) := by sorry

theorem sign : Fast (fun z : ℤ => decide (z < 0)) := by sorry

theorem magnitude : Fast Int.natAbs := by sorry

theorem restore {α : Type} [Data α] {f : α → ℤ}
    (hs : Fast (fun a => decide (f a < 0))) (hm : Fast (fun a => (f a).natAbs)) :
    Fast f := by sorry

def posPart (z : ℤ) : ℕ := if z < 0 then 0 else z.natAbs
def negPart (z : ℤ) : ℕ := if z < 0 then z.natAbs else 0

theorem positive : Fast posPart := by sorry

theorem negative : Fast negPart := by sorry

theorem parts (z : ℤ) : (posPart z : ℤ) - negPart z = z := by sorry

theorem difference : Fast (fun t : ℕ × ℕ => (t.1 : ℤ) - t.2) := by sorry

theorem nat_cast : Fast (fun n : ℕ => (n:ℤ)) := by sorry

theorem int_abs : Fast (fun z : ℤ => |z|) := by sorry

theorem int_neg : Fast (fun z : ℤ => -z) := by sorry

theorem int_add : Fast (fun z : ℤ × ℤ => z.1 + z.2) := by sorry

theorem int_sub : Fast (fun z : ℤ × ℤ => z.1 - z.2) := by sorry

theorem int_lt : Fast (fun z : ℤ × ℤ => decide (z.1 < z.2)) := by sorry

theorem int_le : Fast (fun z : ℤ × ℤ => decide (z.1 ≤ z.2)) := by sorry

theorem int_eq : Fast (fun z : ℤ × ℤ => decide (z.1 = z.2)) := by sorry

theorem int_mul : Fast (fun z : ℤ × ℤ => z.1 * z.2) := by sorry

end FourierSchur.EffectiveLibraryBinary

end
end

-- TM Eval Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. The working precision and final shift are polynomial-time unary outputs -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMEval
open Computability Model Model.Generation SKEvaluate EffectiveLibraryBits EffectiveLibraryLoop
open EffectiveLibraryTime

variable {α : Type} [Data α]

theorem unary_const (n : ℕ) : Writes (size : α → ℕ) code (fun _ => unary n) := by sorry

theorem fast_precision {x y : α → List Bool} (hx : Fast x) (hy : Fast y) :
    Fast (fun a => List.replicate (precision (x a).length (y a).length) false) := by sorry

theorem fast_shift {q m : α → List Bool} (hq : Fast q) (hm : Fast m) :
    Fast (fun a => List.replicate (((q a).length + 6)*(m a).length) false) := by sorry

end FourierSchur.TMEval

end
end
