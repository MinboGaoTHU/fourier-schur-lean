import Reference.Interactions.ApproximateDesigns
import Reference.ExteriorPowers.MomentEstimates
import Reference.Fourier.RestrictedTransform
import Reference.CircuitPrimitives.DyadicFlag
import Reference.CircuitPrimitives.CapacityInput
import Reference.Uniformity.GeneratedCircuits
import Reference.Fourier.CosetCircuits
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.Discretization.GridGroverInput
import Reference.Hecke.InitialState
import Reference.Interactions.CommutatorIdentity
import Reference.CircuitPrimitives.WidthSubset
import Reference.SchurTransform.TrimmingCost
import Reference.MainResults.TransformDefinitions
import Reference.SchurTransform.TrimmingCircuit
import Reference.Uniformity.LetterEncoding
import Reference.Arithmetic.ModularOperations
import Reference.Interactions.PhaseLogarithm
import Reference.CircuitPrimitives.ElementarySeries
import Reference.Foundations.RegisterBlocks
import Reference.CircuitPrimitives.SmallAmplify
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.Hecke.SuccessiveMeasurements

-- C Build Fixed Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∑ k ∈ range (degree L), ∑ a ∈ range (k+2), term A i t s k a := by sorry

theorem unit_good (x : evalInput L)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val)
    {a : ℕ} (ha : a ≤ degree L) :
    Good L 3 (x.2.2 (index L a)) (CFourLog.unit A i t a) := by sorry

theorem terms_good {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val)
    (hr : rank t.1 (rep A t.1 i t.2) < rank t.1 i) :
    Good L 20 (∑ k ∈ range (degree L), ∑ a ∈ range (k+2), summand L x k a)
      (∑ k ∈ range (degree L), ∑ a ∈ range (k+2), term A i t s k a) := by sorry

theorem eval_good {s : ℝ} (hs : |s| ≤ 1/2) (x : evalInput L)
    (hl : val x.1 = lower A t.1 i (rep A t.1 i t.2))
    (hd : val x.2.1 = gap A t.1 i (rep A t.1 i t.2) s)
    (hu : ∀ a : Deg L, val (x.2.2 a) = CFourLog.unit A i t a.val)
    (hr : rank t.1 (rep A t.1 i t.2) < rank t.1 i) :
    Good L 21 (evaluate L x) (CFourLog.evaluate A i s t) := by sorry

theorem final_product (h : 32 ≤ size L) {e z : Word L} {a b : ℝ}
    (he : |val e - a| ≤ B L^82 * ulp L) (ha : |a| ≤ 3*size L)
    (hz : Good L 16 z b) (hb : |b| ≤ B L^7) :
    |val (mul e z) - a*b| ≤ B L^90 * ulp L := by sorry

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
    |val (evaluate L x) - CFourLog.evaluate A i s t| ≤ ((2:ℝ)^(2000*L^2))⁻¹ := by sorry

theorem raw_error {m L : ℕ} (A : Sites m L) (i : Fin m) (c b : Bool) {j : Fin m}
    (hj : rank b j < rank b i) (a : Deg L) (x : rawInput L)
    (he : |val x.1 - Real.exp (logSum A i (scale L c))| ≤ ((2:ℝ)^(900*L^2))⁻¹)
    (hs : val x.2.1 = scale L c * signed 1 b)
    (hl : val x.2.2.1 = lower A b i j)
    (hd : val x.2.2.2 = gap A b i j (scale L c)) :
    |val (raw L a x) - CFourCoeff.raw A i c b j a| ≤ ((2:ℝ)^(500*L^2))⁻¹ := by sorry

end FourierSchur.CBuildFixed

end
end

-- Refine Accum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    lift f g (extend n h (K,z)) = f K * g K z := by sorry

theorem lift_unit (f : Keys n h → ℂ) (g : Keys n h → Bits n → ℂ)
    (hf : ∑ K, ‖f K‖^2 = 1) (hg : ∀ K, ∑ z, ‖g K z‖^2 = 1) :
    ∑ Q, ‖lift f g Q‖^2 = 1 := by sorry

theorem row_unit (A : Sites n d) (K : Keys n h) :
    ∑ z, ‖(Real.sqrt (layer A K z) : ℂ)‖^2 = 1 := by sorry

theorem lift_row_error (f : Keys n h → ℂ) (g u : Keys n h → Bits n → ℂ)
    (hf : ∑ K, ‖f K‖^2 = 1) {δ : ℝ} (hg : ∀ K, ∑ z, ‖g K z - u K z‖^2 ≤ δ^2) :
    ∑ Q, ‖lift f g Q - lift f u Q‖^2 ≤ δ^2 := by sorry

theorem lift_isometry (f v : Keys n h → ℂ) (u : Keys n h → Bits n → ℂ)
    (hu : ∀ K, ∑ z, ‖u K z‖^2 = 1) :
    ∑ Q, ‖lift f u Q - lift v u Q‖^2 = ∑ K, ‖f K - v K‖^2 := by sorry

theorem exact_layer (A : Sites n d) :
    (fun Q : Keys n (h+1) => (Real.sqrt (weight A Q):ℂ)) =
      lift (fun K => (Real.sqrt (weight A K):ℂ)) (fun K z => (Real.sqrt (layer A K z):ℂ)) := by sorry

theorem lift_error (A : Sites n d) (f : Keys n h → ℂ) (g : Keys n h → Bits n → ℂ)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hf : ∑ K, ‖f K‖^2 = 1)
    (herr : ∑ K, ‖f K - (Real.sqrt (weight A K):ℂ)‖^2 ≤ ε^2)
    (hg : ∀ K, ∑ z, ‖g K z - (Real.sqrt (layer A K z):ℂ)‖^2 ≤ δ^2) :
    ∑ Q, ‖lift f g Q - (Real.sqrt (weight A Q):ℂ)‖^2 ≤ (ε+δ)^2 := by sorry

end FourierSchur.RefineAccum

end
end

-- C One Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. Physical gate and ancilla counts, including history cleanup. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneCost
open Model NandCompiler BitCircuit COneFlow COneMachine COneTree COneError
open ElementarySize

variable {X I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m n L s t G : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}

def per (G L : ℕ) := 1200 * G + 2 * (12*L+2) + COneRotation.budget L

theorem per_poly {g : ℕ → ℕ} (h : IsPolynomial g) : IsPolynomial (fun L => per (g L) L) := by sorry

theorem usage {a b r w : ℕ}
    (hs : s ≤ (m+1)*G) (ht : t ≤ G) (hb : b ≤ (m+1)*G) (hw : w ≤ G)
    (ha : a ≤ COneRotation.budget L) (hr : r ≤ COneRotation.budget L) :
    b+((m+1)*w+((12*L+2)+(16*(s+t)+a))) ≤ (m+1)*per G L ∧
    2*(192*s+b+w)+m*(2*(192*t+(12*L+2))+r+2*(192*t+w)) ≤ (m+1)*per G L := by sorry

theorem branch_blank {f : Bits m → Fin m → Bool → ℂ}
    (i : Fin m) (hf : ∀ z, f z i true = 0) {k : ℕ} (hk : k ≤ m) (z : Bits k)
    (hz : extend z i = true) : branch f k z = 0 := by sorry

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
      ∀ x i, (∀ z, 2^(12*L+1) ≤ (out x z i).toNat) → ∀ z, z i = true → f x z = 0 := by sorry

end FourierSchur.COneCost

end
end

-- C One Rotation Reflect
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      run c (line (plain u x) θ) = line (plain u x) (θ + 2*val (f x)) := by sorry

def entry (a : Bool → ℂ) (b i : Bool) : ℂ :=
  if b then (if i then -a false else a true) else a i

theorem entry_error (a z : Bool → ℂ) (b : Bool) :
    (∑ i, ‖entry a b i - entry z b i‖^2) = ∑ i, ‖a i - z i‖^2 := by sorry

theorem entry_unit (t : ℝ) (b : Bool) :
    (∑ i, ‖entry (amplitude t) b i‖^2) = 1 := by sorry

theorem reflect (f : BitVec n → W p) (hf : HasCost f s) (hu : 16*s+1 ≤ u) :
    ∃ c : Circuit (n+1+u), c.length ≤ 1+(2*p+4+1)*(384*s+3) ∧
      ∀ (x : BitVec n) (b : Bool), run c (ket (plain u x b)) =
        ∑ i, entry (amplitude (val (f x))) b i • ket (plain u x i) := by sorry

end FourierSchur.COneRotation

end
end

-- Young Rotation Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem cos_range (x : BitVec w) : cosine x ∈ Set.Icc (0:ℝ) 1 := by sorry

def work (L : ℕ) := 4*L+2*frac L+3

def data (L : ℕ) (x : BitVec w) : Pair (work L) :=
  (BitVec.ofInt _ ((2:ℤ)^(2*frac L)),BitVec.ofInt _ ((x.toNat:ℤ)^4))

def probability (L : ℕ) (x : BitVec w) : Word L :=
  root (12*L+2) (data L x)

def wordCost (L : ℕ) :=
  let n := work L
  let s := n*2+n*2 + 16*(n+1)^3
  2 + (s+s+16*(n+1)^3) + charge (12*L+2) (cmpCost n (12*L+2))

theorem word_poly : IsPolynomial wordCost := by sorry

theorem word_cost (w L : ℕ) : HasCost (fun x : BitVec w => probability L x) (wordCost L) := by sorry

theorem values (hw : w ≤ L) (x : BitVec w) :
    (data L x).1.toInt = 2^(2*frac L) ∧ (data L x).2.toInt = (x.toNat:ℤ)^4 := by sorry

theorem clipped_zero (hw : w ≤ L) (x : BitVec w) (hx : x.toNat = 0) :
    clip (probability L x) = 1 := by sorry

theorem clipped_pos (hw : w ≤ L) (x : BitVec w) (hx : 1 ≤ x.toNat) :
    (probability L x).toNat = ⌊cosine x ^ 2 * 2^frac L⌋₊ := by sorry

theorem clip_error (hw : w ≤ L) (x : BitVec w) :
    |clip (probability L x) - cosine x ^ 2| ≤ ((2:ℝ)^frac L)⁻¹ := by sorry

end FourierSchur.YoungRotation

end
end

-- Decode Wiring
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem field_zero (x : FourierLabel n) : field x 0 = toBits (Fin.last n) := by sorry

theorem field_eq (x : FourierLabel n) (i : Fin n) (j : Fin 4) :
    (field x (slot i j)).toFin = expand (FourierCode.coords x i j) := by sorry

theorem frame_code (x : FourierLabel n) :
    code (frame x) = (FourierCode.code n).output ⟨Fin.last n,x⟩ := by sorry

def fee (n : ℕ) := digits n*(4*digits n+8)

theorem read (hn : 0 < n) (i : Fin n) (j : Fin 4) :
    From (@frame n) (fun x => FourierCode.coords x i j) (fee n) := by sorry

theorem forward (hn : 0 < n) :
    From (@frame n) coords (4*n*fee n) := by sorry

theorem write (i : Fin n) (j : Fin 4) :
    From (@coords n) (fun x => field x (slot i j)) (digits n*2) := by sorry

theorem backward (n : ℕ) :
    From (@coords n) frame ((n*4+1)*(digits n*2+2)) := by sorry

end FourierSchur.DecodeWiring

end
end

-- Hodge Permute Word
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    StrictMono (key (CosetPad.pad hk m) (CosetPad.pad hk x)) := by sorry

theorem item_strict (m : Letters N v) (x : Letters N d) (p : Perm N)
    (hm : m ∘ p = m) (hx : StrictMono (key m x)) :
    StrictMono (item m (x ∘ p) ∘ (p⁻¹ : Perm N)) := by sorry

def orderCost (N d v : ℕ) :=
  2 + HodgePermuteSort.charge N (2*(2*(4*w v+5)+(4*w d+5)+2)+(4*w N+5)+2)
    ((w v+w d)+w N)

variable {X : Type}

theorem ordered [NeZero d] [NeZero v] (hN : 2 ≤ N)
    (m : X → Letters N v) (x : X → Letters N d) (p : X → Perm N)
    (hm : ∀ z, m z ∘ p z = m z) (hx : ∀ z, StrictMono (key (m z) (x z))) :
    From (fun z => (m z,x z ∘ p z)) (fun z => (x z,small (p z)⁻¹)) (orderCost N d v) := by sorry

end FourierSchur.HodgePermute

end
end

-- Query Capacity Pack Marks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 6.1. Stable ranks give exactly one host per live column -/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacityPack
open Capacity Finset QueryScan
variable {n w : ℕ}

def rank (S : Finset (Fin n)) (i : Fin n) := (S.filter (· < i)).card

theorem rank_bound {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    rank S i < S.card := by sorry

theorem rank_lt {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hij : i < j) :
    rank S i < rank S j := by sorry

theorem rank_inj {S : Finset (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (h : rank S i = rank S j) : i = j := by sorry

theorem rank_filled (S : Finset (Fin n)) (p : ℕ) (hp : p < S.card) :
    ∃ i ∈ S, rank S i = p := by sorry

variable (z : Input n w)

def strand (i : Fin n) (b : Bool) :=
  univ.filter fun j : Fin n => (z j).1 = (z i).1 ∧ (z j).2 = b

theorem mem_strand (i j : Fin n) (b : Bool) :
    j ∈ strand z i b ↔ (z j).1 = (z i).1 ∧ (z j).2 = b := by sorry

theorem strand_rank {i j : Fin n} {b : Bool} (h : j ∈ strand z i b) :
    rank (strand z i b) j = QueryScan.pos z j := by sorry

theorem pos_lt (i : Fin n) : QueryScan.pos z i < QueryScan.len z i := by sorry

theorem len_le (i : Fin n) : QueryScan.len z i ≤ n := by sorry

theorem row_iff (i j : Fin n) :
    row (marks z) i = row (marks z) j ↔ (z i).1 = (z j).1 := by sorry

theorem row_val (i : Fin n) :
    (row (marks z) i).val = (pair z i).val := by sorry

theorem pos_val (i : Fin n) : (pos (marks z) i).val = QueryScan.pos z i := by sorry

theorem len_val (i : Fin n) : (len (marks z) i).val = QueryScan.len z i := by sorry

theorem anchor_iff (i : Fin n) :
    host (marks z) i = true ↔ (z i).2 = decide (freq z i false < freq z i true) := by sorry

theorem same_freq {i j : Fin n} (h : row (marks z) i = row (marks z) j) :
    freq z i = freq z j := by sorry

theorem same_rank {i j : Fin n} (h : row (marks z) i = row (marks z) j)
    (p : pos (marks z) i = pos (marks z) j) (g : (z i).2 = (z j).2) :
    i = j := by sorry

def chosen (i : Fin n) := decide (freq z i false < freq z i true)

theorem chosen_len (i : Fin n) :
    (strand z i (chosen z i)).card = QueryScan.len z i := by sorry

theorem valid : Valid (marks z) := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Query Scan Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem through_le (i : Fin n) (b : Bool) : through z i b ≤ n := by sorry

theorem freq_le (i : Fin n) (b : Bool) : freq z i b ≤ n := by sorry

theorem add (i : Fin n) (b : Bool) :
    through z i b = before z i b + (if (z i).2 = b then 1 else 0) := by sorry

theorem sorted : Monotone (here z) := by sorry

theorem earlier {i j : Fin n} (he : here z i = here z j) :
    perm z i < perm z j ↔ i < j := by sorry

theorem earlier_key {i j : Fin n} (he : (z j).1 = here z i) :
    j < perm z i ↔ (perm z).symm j < i := by sorry

theorem later_key {i j : Fin n} (he : (z j).1 = here z i) :
    perm z i < j ↔ i < (perm z).symm j := by sorry

def First (i : Fin n) := ∀ j : Fin n, j < i → here z j < here z i
def Last (i : Fin n) := ∀ j : Fin n, i < j → here z i < here z j

theorem first_spec {i : Fin n} (hi : First z i) :
    pair z (perm z i) = perm z i ∧ ∀ b, before z (perm z i) b = 0 := by sorry

theorem last_spec {i : Fin n} (hi : Last z i) (b : Bool) :
    freq z (perm z i) b = through z (perm z i) b := by sorry

theorem next_spec {i j : Fin n} (h : i.val+1 = j.val) (he : here z i = here z j) (b : Bool) :
    before z (perm z j) b = through z (perm z i) b := by sorry

theorem restart {i j : Fin n} (h : i.val+1 = j.val) (he : here z i < here z j) :
    Last z i ∧ First z j := by sorry

theorem piece {i j : Fin n} (h : i.val+1 = j.val) :
    pair z (perm z j) =
      (if here z i < here z j then perm z j else pair z (perm z i)) ∧
    (∀ b, before z (perm z j) b =
      (if here z i < here z j then 0 else through z (perm z i) b)) ∧
    ∀ b, freq z (perm z i) b =
      (if here z i < here z j then through z (perm z i) b else freq z (perm z j) b) := by sorry

end FourierSchur.QueryScan

end
end

-- Tensor Reframe
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      (fun p => ket (code (p.1.1,p.2,p.1.2))) (price A l a) := by sorry

theorem hold {U V W : Type} [Encoding U] [Encoding V]
    {x : W → U} {y : W → V} {C : ℕ}
    (z : W → A) (h : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) C) :
    Reach (fun i => ket (code (z i,x i))) (fun i => ket (code (z i,y i))) C := by sorry

theorem stable (A : Type) [Encoding A] (l a : ℕ) :
    Reach (fun p : (A × Data l a) × RowWord l a => ket (code p))
      (fun p => ket (code (p.1.1,TensorStable.undo (p.2,p.1.2)))) (price A l a+TensorStable.cost l a) := by sorry

end FourierSchur.TensorReframe

end
end

-- Schur Rewrite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem rows (x : Label l a) : first (out x) = LabelConversion.Packed.mk (major (key x)) := by sorry

theorem field_eq (x : Label l a) : save (out x) = (header (key x),out (rowLabel x)) := by sorry

theorem bits_eq (x : Label l a) :
    code (save (out x)) = join (code (header (key x))) (code (out (rowLabel x))) := by sorry

theorem substitute (l a : ℕ) [NeZero l] [NeZero a] :
    Reach (fun x : Label l a => ket (code (out x)))
      (fun x => ket (join (code (header (key x))) (code (out (rowLabel x)))))
      (100*l*(bits (l+1) + bits a)) := by sorry

theorem restore (l a : ℕ) [NeZero l] [NeZero a] :
    Reach (fun x : Label l a => ket (join (code (header (key x))) (code (out (rowLabel x)))))
      (fun x => ket (code (out x)))
      (100*l*(bits (l+1) + bits a)) := by sorry

end FourierSchur.SchurRewrite

end
end

-- Tensor Call Blocks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Orthogonal branches indexed by the saved tableau -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open Tableaux
open SchurFront (VariableInput)
open scoped Classical

variable {l a : ℕ}

theorem header_injective [NeZero l] : Function.Injective (@header l _) := by sorry

theorem block_mass (x : VariableInput l a) (k : Fin (l+1)) :
    (∑ s : Shape k.val, ∑ P : SYT s, ∑ y, ‖block x ⟨k,s,P⟩ y‖^2) =
      ∑ y, ‖x.val k y‖^2 := by sorry

theorem block_norm (x : VariableInput l a) :
    (∑ r : Key l, ∑ y, ‖block x r y‖^2) = 1 := by sorry

theorem block_height (x : VariableInput l a) (r : Key l) (h : block x r ≠ 0) :
    height r.2.1 ≤ a := by sorry

theorem block_action (x y : VariableInput l a) (U : Matrix (Fin a) (Fin a) ℂ)
    (hu : ∀ k, y.val k = SlotBlocks.tensor k.val U (x.val k)) (r : Key l) :
    SlotBlocks.tensor r.1.val U (block x r) = block y r := by sorry

theorem row_at (ha : 2 ≤ a) (r : Key l) (hr : height r.2.1 ≤ a) (i : Fin l)
    (hi : i.val < r.1.val) :
    (rows ha r i).val = (row (SchurCode.rowMajor r.2.1 ⟨i,hi⟩)).val := by sorry

theorem row_unused (ha : 2 ≤ a) (r : Key l) (i : Fin l) (hi : r.1.val ≤ i.val) :
    (rows ha r i).val = 0 := by sorry

theorem rows_mono (ha : 2 ≤ a) (r : Key l) (hr : height r.2.1 ≤ a) (i j : Fin l)
    (hij : i ≤ j) (hj : j.val < r.1.val) :
    rows ha r i ≤ rows ha r j := by sorry

theorem block_fixed (x : VariableInput l a) (r : Key l) (ha : 2 ≤ a)
    (i j : Fin r.1.val) (h : i.val + 1 = j.val)
    (he : rows ha r (Fin.castLE (fits r) i) = rows ha r (Fin.castLE (fits r) j)) :
    SlotBlocks.slots (Equiv.swap i j) (block x r) = block x r := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Call Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Extracting the row identifier stream from the saved shape -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorCall
open BitCircuit RoutingCircuit GateBounds
open Tableaux (Word)
open SchurTrim (clip)
variable {l a : ℕ} [NeZero l]

theorem major_row [NeZero a] (ha : 2 ≤ a) (r : Key l) (i : Fin l) :
    clip a l (Fin.castLE (Nat.le_add_left l a) (major r i).1) = rows ha r i := by sorry

theorem rows_from (ha : 2 ≤ a) :
    From (@header l _) (rows ha) (l*(9*bits (a+l)+9)) := by sorry

omit [NeZero l] in
theorem word_unused (ha : 2 ≤ a) (r : Key l) (x : Word r.1.val a) (i : Fin l)
    (hi : r.1.val ≤ i.val) : (word ha r x i).val = 0 := by sorry

omit [NeZero l] in
theorem word_at (ha : 2 ≤ a) (r : Key l) (x : Word r.1.val a) (i : Fin l)
    (hi : i.val < r.1.val) : word ha r x i = x ⟨i.val,hi⟩ := by sorry

end FourierSchur.TensorCall

end
end

-- Shuffle Recovery
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
          ‖run D v - z‖ ≤ δ * ‖ψ‖ ∧ ‖run (dagger D) z - v‖ ≤ δ * ‖ψ‖ := by sorry

theorem overhead (k d : ℕ) : 192*sortNodes k d ≤ 100000*sortCost k d := by sorry

end FourierSchur.ShuffleRecovery

end
end

-- Small Probability Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      if (down s j).val < (up s i).val then (down s j).val else (down s j).val+1 := by sorry

theorem has_mate (i : Up s) (j : Down s) :
    skip (up s i) (down s j) ∈ Set.range (up s) := by sorry

def mate (i : Up s) (j : Down s) : Up s := (has_mate i j).choose

theorem mate_pos (i : Up s) (j : Down s) :
    up s (mate i j) = skip (up s i) (down s j) := by sorry

theorem mate_ne (i : Up s) (j : Down s) : mate i j ≠ i := by sorry

theorem mate_injective (i : Up s) : Function.Injective (mate i) := by sorry

theorem mate_image (i : Up s) : univ.image (mate i) = univ.erase i := by sorry

def ratio (i : Up s) (j : Down s) := (x i - y j) / (x i - x (mate i j))

theorem ratio_range (i : Up s) (j : Down s) : 0 ≤ ratio i j ∧ ratio i j ≤ 1 := by sorry

def model (i : Up s) (j : Fin (cap k)) : ℝ :=
  if h : j ∈ Set.range (down s) then ratio i h.choose else 1

theorem model_at (i : Up s) (j : Down s) : model i (down s j) = ratio i j := by sorry

theorem model_else (i : Up s) (j : Fin (cap k)) (h : j ∉ Set.range (down s)) :
    model i j = 1 := by sorry

theorem paired (i : Up s) : ∏ j, model i j = probability s i.val := by sorry

end FourierSchur.SmallProbability

end
end

-- Tensor Rows Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem digits_le (hl : l ≤ m) : digits l ≤ D m := by sorry

theorem bits_le (m : ℕ) : bits m ≤ D m := by sorry

theorem power (m : ℕ) {i : ℕ} (h : i ≤ 6) : D m ^ i ≤ D m ^ 6 := by sorry

theorem scalar (m : ℕ) : D m ≤ D m ^ 6 := by sorry

theorem cube (m : ℕ) : (bits m + 1)^3 ≤ 8*D m ^ 6 := by sorry

theorem square (m : ℕ) : (bits m + 1)^2 ≤ 4*D m ^ 6 := by sorry

theorem price_le (ha : a ≤ m) : trimPrice a ≤ 14*D m ^ 6 := by sorry

theorem address_le (hl : l ≤ m) : addressCost l (bits m) ≤ 200*D m ^ 6 := by sorry

theorem diff_le (m : ℕ) : diffCost (bits m) ≤ 200*D m ^ 6 := by sorry

theorem join_le {p q : ℕ} (hp : 0 < p+q) (hq : p+q ≤ 3*m) :
    joinNodes (bits m) (bits m) p q ≤ 20000000*(m*D m^6) := by sorry

theorem costs (hm : 0 < m) (hl : l ≤ m) (ha : a ≤ m) :
    forward l m (bits m) ≤ 1000000000000*m*D m^6 ∧
    2*backward l m (bits m) a ≤ 1000000000000*m*D m^6 := by sorry

end FourierSchur.TensorRows

end
end

-- Tensor Rows Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (hj : j.val < y.1.val) : i.val < y.1.val := by sorry

theorem stable (y : Source l a) (i j : Fin l) (h : i < j)
    (he : address y (perm y i) = address y (perm y j)) : perm y i < perm y j := by sorry

theorem perm_active (y : Source l a) (i : Fin l) :
    (perm y i).val < y.1.val ↔ i.val < y.1.val := by sorry

theorem sort_valid (y : Source l a) (hy : Padded y) : Valid (sort y) := by sorry

theorem slot_row {r r' j j' : Fin a} (h : slot r j ≤ slot r' j') : r ≤ r' := by sorry

theorem sort_rows (y : Source l a) (hy : Padded y) (hr : Rows y) :
    (sort y).2.1 = y.2.1 := by sorry

theorem sort_count (y : Source l a) (j r : Fin a) : count (sort y) j r = count y j r := by sorry

theorem sort_counts (y : Source l a) : counts (sort y) = counts y := by sorry

theorem sort_fixed (y : Source l a) (hy : Valid y) : sort y = y := by sorry

end FourierSchur.TensorRows

end
end

-- Label Conversion Fields
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    ((output t).1.data k).1 = true ↔ k.val < (LabelRank.letters (symbols t)).card := by sorry

theorem sorted_alphabet (t : Tableau n d) (k j : Fin (min n d)) (h : k < j)
    (hj : ((output t).1.data j).1 = true) :
    ((output t).1.data k).2 < ((output t).1.data j).2 := by sorry

theorem alphabet_complete (t : Tableau n d) (i : Fin n) :
    let k := (actual t).level i
    ((output t).1.data k).1 = true ∧
      ((output t).1.data k).2.val = (raw t i).2.val := by sorry

theorem alphabet_padding (t : Tableau n d) (k : Fin (min n d))
    (hk : ((output t).1.data k).1 = false) : (output t).1.data k = (false,0) := by sorry

theorem read_length (t : Tableau n d) (r k : Fin (min n d)) :
    ((output t).2.data (slot r k)).val = (actual t).length r k := by sorry

theorem active_shape (t : Tableau n d) (r k : Fin (min n d))
    (hk : ((output t).1.data k).1 = true) :
    ((output t).2.data (slot r k)).val =
      ((gt t.2 (((output t).1.data k).2.val + 1)).filter fun c => (row c).val = r.val).card := by sorry

theorem terminal_shape (t : Tableau n d) (r k : Fin (min n d))
    (hk : ((output t).1.data k).1 = false) :
    ((output t).2.data (slot r k)).val = #{c : Cell t.1 | (row c).val = r.val} := by sorry

theorem empty_row (t : Tableau n d) (r k : Fin (min n d)) (hr : height t.1 ≤ r.val) :
    ((output t).2.data (slot r k)).val = 0 := by sorry

end FourierSchur.LabelConversion

end
end

-- Label Conversion Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      121000000 * work n d := by sorry

theorem conversion_nodes (hn : 2 ≤ n) (hd : 2 ≤ d) :
    toGT n d + fromGT n d ≤ 722000000 * work n d := by sorry

abbrev Cells (n d : ℕ) := Packed n (Record n d)
abbrev Standard (n : ℕ) := Packed n (Fin n × Fin n)

theorem input_width (n d : ℕ) :
    width (Cells n d) = n*(Nat.clog 2 n+Nat.clog 2 n+Nat.clog 2 d) := by sorry

theorem output_width (n d : ℕ) :
    width (GT n d) = min n d*(1+Nat.clog 2 d) + min n d*min n d*digits n := by sorry

theorem wire_bound (hn : 2 ≤ n) (hd : 2 ≤ d) :
    width (Cells n d) + width (GT n d) + 2*width (Standard n) ≤ 20*work n d := by sorry

theorem physical_budget (hn : 2 ≤ n) (hd : 2 ≤ d) :
    192*(toGT n d+fromGT n d) +
      width (Cells n d × Standard n) + width (GT n d × Standard n) ≤ budget n d := by sorry

/-- Lemma 4.5 on just the semistandard tableau. -/
theorem physical (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reversible (@cellInput n d) (@output n d) (budget n d) := by sorry

/-- Lemma 4.5 with the standard tableau block retained. -/
theorem full_physical (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    Reversible (@fullInput n d) (@fullOutput n d) (budget n d) := by sorry

theorem polylog (hn : 2 ≤ n) (d : ℕ) :
    budget n d ≤ 16000000000000 *
      ((min n d)^2 + n*Nat.clog 2 d) * (Nat.clog 2 n)^4 := by sorry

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
        run c src = dst ∧ run (dagger c) dst = src := by sorry

end FourierSchur.LabelConversion

end
end

-- Small Valid Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Chunk sizes keep the validator's work linear up to an additive
polynomial in the bit length. No sorting network for all k keys is stored. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
namespace FourierSchur.SmallValid
open SmallBatch SparseLookup
variable {k r m : ℕ}

theorem chunk_bound (k m : ℕ) :
    flagPrice k m ≤ 200000000 * (blocks k * m) := by sorry

theorem chunks_space (k : ℕ) :
    scratch k (blocks k) (spanSize k) ≤ 4000000000 * (k + blocks k) := by sorry

theorem chunks_cost (k : ℕ) :
    gates k (blocks k) (spanSize k) ≤
      2000000000000 * blocks k ^ 2 * (k + blocks k) := by sorry

theorem circuit (hk : 0 < k) :
    ∃ t G, t ≤ 4000000000 * (k + blocks k) ∧
      G ≤ 2000000000000 * blocks k ^ 2 * (k + blocks k) ∧
      Realizes (accepted (k:=k)) t G := by sorry

end FourierSchur.SmallValid

end
end

-- Small Rows Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (maxPrice w) := by sorry

theorem max_all (w r n : ℕ) (i : Fin n) (s : Finset (Fin r)) :
    HasCost (fun x : Fin r → Arr w n => s.sup (fun a => x a i)) (2+s.card*maxPrice w) := by sorry

theorem aggregate_cost (r w n : ℕ) : HasCost (@aggregate w n r) (n*(2+r*maxPrice w)) := by sorry

def answerPrice (w m n : ℕ) := (m+n)*rate w + n*(2+w*3)

theorem answer_cost (w m n : ℕ) (hn : 0 < n) (hs : m+n ≤ 8*2^w) :
    HasCost (fun z : Table w m × Arr w n => answer z.1 z.2) (answerPrice w m n) := by sorry

end FourierSchur.SmallRows

end
end

-- Small Rows Rank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem prior_le (s : Shape k) (i : ℕ) : (prior s i).card ≤ k := by sorry

theorem prior_initial (s : Shape k) : (prior s 0).card = 0 := by sorry

theorem prior_step (s : Shape k) (i : Fin k) :
    (prior s (i.val+1)).card = (prior s i.val).card +
      if lengths s (i.val+1) < lengths s i.val then 1 else 0 := by sorry

theorem prior_addr (s : Shape k) (j : Down s) :
    (prior s j.val.val).card = (down s j).val := by sorry

end FourierSchur.SmallRows

end
end

-- Fisher Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
        (∑ p : ListOrders s.val, ket (dest m u s ((listEquiv s.val).symm p))) := by sorry

theorem dest_distance (m u : ℕ) (s : Labels w) (y : Distances s.val) :
    dest m u s (permute s.val s.property y) = entry m u s.val (fun i => (y i).val) := by sorry

theorem zero_entry (m u : ℕ) (s : Labels w) :
    entry m u s.val (fun _ => 0) = basisBits m u s.val (code (id : Vec w)) := by sorry

theorem column_product {c : Circuit (size w m)} {a : Word w → ℝ}
    (hc : CleanCols c) (ha : FlatCols c a) (s r : Labels w) (y : Distances r.val) :
    (∏ i, run c (ket (packed m s.val (fun _ => 0) i).val)
      (packed m r.val (fun i => (y i).val) i).val) =
        if r = s then ∏ i, (a (reflect r.val i) : ℂ) else 0 := by sorry

theorem placed_columns (w m : ℕ) (c : Circuit (size w m)) (a : Word w → ℝ)
    (hc : CleanCols c) (ha : FlatCols c a) :
    ∃ u, u ≤ price w m ∧ ∃ C : Circuit (wires w m u),
      C.length ≤ wires w m u + 2*price w m + 2^w*c.length ∧
        ∀ r s : Labels w, ⟪target m u r,run C (source m u s)⟫_ℂ =
          if r = s then (weight a r : ℂ) else 0 := by sorry

/-- A degree-fourteen polynomial in b = log₂ N. -/
def rate (w m : ℕ) :=
  384 * (2*(20*w+17) + 100000000*(w+1)^5 + (w*(4*w+8)+2)) + 2*w + (w+w+w+m)

def polynomial (b : ℕ) := 2*(4*rate b (16*b+1)+UniformDigit.cost b b)

theorem price_rate (w m : ℕ) : price w m = 2^w * rate w m := by sorry

theorem wires_le_price (hu : u ≤ price w m) : wires w m u ≤ 2*price w m := by sorry

theorem bounded_cost (n b : ℕ) (hn : 2 ≤ n) (hb : 32*n ≤ 2^b) :
    4*price (Nat.clog 2 n) (UniformDigit.steps b) +
      2^Nat.clog 2 n * UniformDigit.cost (Nat.clog 2 n) b ≤ n*polynomial b := by sorry

/-- Lemma 4.3. Set b = log₂ N. Padding to 2^w addresses is by singleton
lists. The stronger statement allows every partition of the padded array. -/
theorem uniform_orders (n b : ℕ) (hn : 2 ≤ n) (hb : 32*n ≤ 2^b) :
    ∃ u, ∃ C : Circuit (wires (Nat.clog 2 n) (UniformDigit.steps b) u),
      wires (Nat.clog 2 n) (UniformDigit.steps b) u ≤ n*polynomial b ∧
      C.length ≤ n*polynomial b ∧ ∀ β : Labels (Nat.clog 2 n) → ℂ,
        ‖run C (∑ s, β s • source (UniformDigit.steps b) u s) -
          ∑ s, β s • target (UniformDigit.steps b) u s‖ ≤
            2*(n:ℝ)/((2:ℝ)^b)^2 * ‖WithLp.toLp 2 β‖ := by sorry

theorem single_order (n b : ℕ) (hn : 2 ≤ n) (hb : 32*n ≤ 2^b) :
    ∃ u, ∃ C : Circuit (wires (Nat.clog 2 n) (UniformDigit.steps b) u),
      wires (Nat.clog 2 n) (UniformDigit.steps b) u ≤ n*polynomial b ∧
      C.length ≤ n*polynomial b ∧ ∀ s : Labels (Nat.clog 2 n),
        ‖run C (source (UniformDigit.steps b) u s) - target (UniformDigit.steps b) u s‖ ≤
          2*(n:ℝ)/((2:ℝ)^b)^2 := by sorry

end FourierSchur.Fisher

end
end

-- Original Alphabet Design Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    DesignSK.special (normalizedPair G i) := by sorry

theorem pair_inverse (G : Finset (UnitaryOn 2)) : DesignSK.closed (normalizedPair G) := by sorry

theorem normalized_list (G : Finset (UnitaryOn 2)) (l : List (UnitaryOn 2))
    (hl : ∀ g ∈ l, g ∈ G) :
    ∃ (w : List (Option (↥G × Bool))) (z : ℂ), ‖z‖ = 1 ∧
      ∀ x, DesignSK.value (normalizedPair G) w x = z • l.prod x := by sorry

theorem normalized_dense (G : Finset (UnitaryOn 2))
    (h : ∀ (U : UnitaryOn 2) (ε : ℝ), 0 < ε →
      ∃ l : List (UnitaryOn 2), (∀ g ∈ l, g ∈ G) ∧ Near l.prod U ε) :
    DesignSK.dense (normalizedPair G) := by sorry

theorem enumerate_pair {I : Type} [Fintype I] [Nonempty I] (S : I → UnitaryOn 2)
    (hs : ∀ i, DesignSK.special (S i)) (hi : DesignSK.closed S) (hd : DesignSK.dense S) :
    ∃ m : ℕ, ∃ T : Fin (m+1) → UnitaryOn 2,
      (∀ i, DesignSK.special (T i)) ∧ DesignSK.closed T ∧ DesignSK.dense T := by sorry

theorem fixed_pair_exists :
    ∃ m : ℕ, ∃ S : Fin (m+1) → UnitaryOn 2,
      (∀ i, DesignSK.special (S i)) ∧ DesignSK.closed S ∧ DesignSK.dense S := by sorry

end FourierSchur.OriginalAlphabet

end
end

-- Effective Library Integer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Arithmetic on the integer record syntax used by the circuit generator -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.EffectiveLibraryInteger
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryBits EffectiveLibraryBinary Polynomial

def strip (a : Γ') : Tape := if a = .comma then [] else [a]

theorem strip_bits (xs : Digits) : (xs.map Γ'.bit ++ [Γ'.comma]).flatMap strip =
    xs.map Γ'.bit := by sorry

theorem strip_signed (z : ℤ) : (signed z).flatMap strip = code z := by sorry

theorem strip_unsigned (n : ℕ) : (unsigned n).flatMap strip = code n := by sorry

theorem append_signed (z : ℤ) : code z ++ [.comma] = signed z := by sorry

theorem append_unsigned (n : ℕ) : code n ++ [.comma] = unsigned n := by sorry

variable {ι : Type} {w : ι → ℕ} {x : ι → Tape} {u v : ι → ℤ} {p q : ι → ℕ}

theorem signed_iff :
    Writes w x (fun i => signed (u i)) ↔ Writes w x (fun i => code (u i)) := by sorry

theorem unsigned_iff :
    Writes w x (fun i => unsigned (p i)) ↔ Writes w x (fun i => code (p i)) := by sorry

theorem tuple {α β : Type} [Data α] [Data β] {f : ι → α} {g : ι → β}
    (hf : Writes w x (fun i => code (f i))) (hg : Writes w x (fun i => code (g i))) :
    Writes w x (fun i => code (f i,g i)) := by sorry

theorem signed_pair (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => code (u i,v i)) := by sorry

theorem unsigned_pair (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => code (p i,q i)) := by sorry

theorem signed_neg (hu : Writes w x (fun i => signed (u i))) :
    Writes w x (fun i => signed (-u i)) := by sorry

theorem signed_add (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => signed (u i + v i)) := by sorry

theorem signed_sub (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => signed (u i - v i)) := by sorry

theorem signed_mul (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => signed (u i * v i)) := by sorry

theorem signed_lt (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => [Γ'.bit (decide (u i < v i))]) := by sorry

theorem signed_le (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => [Γ'.bit (decide (u i ≤ v i))]) := by sorry

theorem signed_eq (hu : Writes w x (fun i => signed (u i)))
    (hv : Writes w x (fun i => signed (v i))) :
    Writes w x (fun i => [Γ'.bit (decide (u i = v i))]) := by sorry

theorem unsigned_add (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => unsigned (p i + q i)) := by sorry

theorem unsigned_sub (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => unsigned (p i - q i)) := by sorry

theorem unsigned_mul (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => unsigned (p i * q i)) := by sorry

theorem unsigned_lt (hp : Writes w x (fun i => unsigned (p i)))
    (hq : Writes w x (fun i => unsigned (q i))) :
    Writes w x (fun i => [Γ'.bit (decide (p i < q i))]) := by sorry

/-- First and second fields of a pair of comma-terminated integer records.
The first output retains its terminating comma. -/
def chooseRecord (b : Bool) : Reader Bool where
  initial := false
  next s x := s || decide (x = Γ'.comma)
  emit s x := if s = b then [x] else []
  finish _ := []

theorem select_record (b : Bool) (xs : Digits) (ys : Tape) :
    read (chooseRecord b) (xs.map Γ'.bit ++ Γ'.comma :: ys) =
    if b then ys else xs.map Γ'.bit ++ [.comma] := by sorry

theorem select_signed (b : Bool) (z t : ℤ) :
    read (chooseRecord b) (signed z ++ signed t) = if b then signed t else signed z := by sorry

def source (v : ℤ × ℤ) : Tape := signed v.1 ++ signed v.2

def cost (v : ℤ × ℤ) : ℕ := (source v).length

theorem read_pair (b : Bool) :
    Writes cost source (fun v => if b then signed v.2 else signed v.1) := by sorry

theorem add : Writes cost source (fun v => signed (v.1 + v.2)) := by sorry

theorem subtract : Writes cost source (fun v => signed (v.1 - v.2)) := by sorry

theorem multiply : Writes cost source (fun v => signed (v.1 * v.2)) := by sorry

theorem less : Writes cost source (fun v => [Γ'.bit (decide (v.1 < v.2))]) := by sorry

theorem less_eq : Writes cost source (fun v => [Γ'.bit (decide (v.1 ≤ v.2))]) := by sorry

theorem equal : Writes cost source (fun v => [Γ'.bit (decide (v.1 = v.2))]) := by sorry

end FourierSchur.EffectiveLibraryInteger

end
end

-- TM List Access
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Polynomial-time field access and unary indexing of tagged lists -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMList
open Computability Model.Generation EffectiveLibraryTime EffectiveLibraryScan
open EffectiveLibraryFrame EffectiveLibraryLoop EffectiveLibraryBits
open Polynomial

variable {ι α β : Type} {w : ι → ℕ} {x y z : ι → Tape}

theorem store_map (e : β → Tape) (f : α → β) (xs : List α) :
    store e (xs.map f) = xs.flatMap (fun a => pack (e (f a)) []) := by sorry

theorem store_flatMap (e : β → Tape) (f : α → List β) (xs : List α) :
    store e (xs.flatMap f) = xs.flatMap (fun a => store e (f a)) := by sorry

theorem pack_length (a b : Tape) : (pack a b).length = 2*a.length+1+b.length := by sorry

theorem count_le (e : α → Tape) (xs : List α) : xs.length ≤ (store e xs).length := by sorry

theorem item_le (e : α → Tape) {a : α} {xs : List α} (ha : a ∈ xs) :
    (e a).length ≤ (store e xs).length := by sorry

theorem drop_le (e : α → Tape) (xs : List α) (j : ℕ) :
    (store e (xs.drop j)).length ≤ (store e xs).length := by sorry

theorem writes_pack (ha : Writes w x y) (hb : Writes w x z) :
    Writes w x (fun i => pack (y i) (z i)) := by sorry

theorem writes_fst (h : Writes w x (fun i => pack (y i) (z i))) : Writes w x y := by sorry

theorem writes_snd (h : Writes w x (fun i => pack (y i) (z i))) : Writes w x z := by sorry

theorem writes_if {p : ι → Bool} (hp : Writes w x (fun i => [Γ'.bit (p i)]))
    (ha : Writes w x y) (hb : Writes w x z) :
    Writes w x (fun i => if p i then y i else z i) := by sorry

def counter : Reader Bool where
  initial := false
  next b a := if b then false else decide (a ≠ .comma)
  emit b a := if !b && decide (a = .comma) then [.bit false] else []
  finish _ := []

theorem count_pack (a b : Tape) :
    read counter (pack a b) = Γ'.bit false :: read counter b := by sorry

theorem count_store (e : α → Tape) (xs : List α) :
    read counter (store e xs) = unary xs.length := by sorry

theorem writes_length {e : α → Tape} {xs : ι → List α}
    (h : Writes w x (fun i => store e (xs i))) :
    Writes w x (fun i => unary (xs i).length) := by sorry

theorem field_tail (e : α → Tape) (xs : List α) :
    read (field true) (store e xs) = store e xs.tail := by sorry

theorem field_drop (e : α → Tape) (xs : List α) (j : ℕ) :
    (read (field true))^[j] (store e xs) = store e (xs.drop j) := by sorry

theorem writes_drop {e : α → Tape} {xs : ι → List α} {j : ι → ℕ}
    (h : Writes w x (fun i => store e (xs i))) (hj : Writes w x (fun i => unary (j i))) :
    Writes w x (fun i => store e ((xs i).drop (j i))) := by sorry

def present : Reader Bool where
  initial := false
  next _ _ := true
  emit _ _ := []
  finish b := [.bit b]

theorem present_true (t : Tape) : scan present true t = [.bit true] := by sorry

theorem present_store (e : α → Tape) (xs : List α) :
    read present (store e xs) = [Γ'.bit (!xs.isEmpty)] := by sorry

theorem writes_head {e : α → Tape} {xs : ι → List α} (d : α)
    (h : Writes w x (fun i => store e (xs i))) :
    Writes w x (fun i => e ((xs i).head?.getD d)) := by sorry

theorem writes_get {e : α → Tape} {xs : ι → List α} {j : ι → ℕ} (d : α)
    (h : Writes w x (fun i => store e (xs i))) (hj : Writes w x (fun i => unary (j i))) :
    Writes w x (fun i => e ((xs i)[j i]?.getD d)) := by sorry

theorem unary_code (k : ℕ) : code (List.replicate k false) = unary k := by sorry

theorem fast_length [Data α] : Fast (fun z : Rows α => List.replicate z.vals.length false) := by sorry

theorem fast_get [Data β] (d : β) :
    Fast (fun z : Rows β × List Bool => z.1.vals[z.2.length]?.getD d) := by sorry

theorem fast_drop [Data β] :
    Fast (fun z : Rows β × List Bool => Rows.mk (z.1.vals.drop z.2.length)) := by sorry

end FourierSchur.TMList

end
end

-- TM Multiply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.6. Turing-machine implementations of the exact matrix step and final rounding

This compiles each operation used in the evaluation sweep, for each fixed wire
count. The magnitudes, signs and requested precisions are input data. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.TMMultiply
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryBinary
open SKEvaluateCore (Gaussian)

theorem fast_power_of_two : Fast (fun z : List Bool => (2:ℤ)^z.length) := by sorry

/-- For negative numbers take the predecessor before dropping low digits.
This implements flooring even when the shift is longer than the number. -/
theorem shift_formula (z : ℤ) (k : ℕ) :
    z >>> k = if decide (z < 0) then
      (↑(0:ℕ):ℤ) - (((z.natAbs-1) >>> k)+1:ℕ)
      else ((z.natAbs >>> k:ℕ):ℤ) := by sorry

theorem fast_shift : Fast (fun z : List Bool × ℤ => z.2 >>> z.1.length) := by sorry

theorem floor_division : Fast (fun z : List Bool × ℤ => z.2 / (2:ℤ)^z.1.length) := by sorry

theorem fast_nearest : Fast (fun z : List Bool × ℤ => SKEvaluate.nearest z.1.length z.2) := by sorry

theorem fast_rounded : Fast
    (fun z : List Bool × Gaussian => SKEvaluate.rounded (z.1.length+1) z.2) := by sorry

theorem fast_gaussian_add : Fast (fun z : Gaussian × Gaussian => z.1 + z.2) := by sorry

theorem fast_gaussian_mul : Fast (fun z : Gaussian × Gaussian => SKEvaluateCore.mul z.1 z.2) := by sorry

theorem fast_sum {α ι : Type} [Data α] (s : Finset ι) (f : α → ι → Gaussian)
    (hf : ∀ i, Fast (fun a => f a i)) :
    Fast (fun a => ∑ i ∈ s, f a i) := by sorry

theorem fast_entry {n : ℕ} (i j : Bits n) :
    Fast (fun A : Numerators n => A i j) := by sorry

theorem fast_place {n k a : ℕ} (e : Layout n k a) : Fast (SKEvaluateCore.place e) := by sorry

theorem fast_multiply (n : ℕ) :
    Fast (fun z : Numerators n × Numerators n => SKEvaluateCore.multiply z.1 z.2) := by sorry

theorem fast_round (n : ℕ) :
    Fast (fun z : List Bool × Numerators n => fun i j =>
      SKEvaluate.rounded (z.1.length+1) (z.2 i j)) := by sorry

end FourierSchur.TMMultiply

end
end

-- Holomorphic Sectors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    Carries T P := by sorry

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
      ).toContinuousLinearMap‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.HolomorphicSectors

end
end

-- Prefix Tableau
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Classical adjacent action on the paired tableau basis -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.PrefixTableau
open Tableaux HeckeTensor HeckeEncoding PhaseLogHecke PhaseLogImage PhaseLogRigidity
open PhaseLogJucys PhaseLogSectors Matrix

variable {k d : ℕ} {s : Shape k} {i j : Fin k}

theorem left_unit (B : HeckeForm.Blocks k) (P Q : SYT s) :
    B * unit P Q = ∑ U : SYT s, B s U P • unit U Q := by sorry

theorem right_unit (B : HeckeForm.Blocks k) (P Q : SYT s) :
    unit P Q * B = ∑ U : SYT s, B s Q U • unit P U := by sorry

def replace (b : Bool) (x : Labels k d) (U : SYT x.1.val) : Labels k d :=
  if b then ⟨x.1,x.2.1,U⟩ else ⟨x.1,U,x.2.2⟩

def entry (b : Bool) (u : ℕ) (x : Labels k d) (U : SYT x.1.val) : ℂ :=
  let H := HeckeForm.family 1 k u x.1.val
  if b then H x.2.2 U else H U x.2.1

def col (T : Realization k d) (x : Labels k d) : Register k d → ℂ :=
  fun i => atParameter T 0 i x

theorem col_eq (T : Realization k d) (x : Labels k d) :
    col T x = (Real.sqrt (Z x.1.val (principal 1 d)) : ℂ)⁻¹ •
      Hecke.vec (T.L 1 (unit x.2.1 x.2.2)) := by sorry

theorem expand (T : Realization k d) (b : Bool) (u : ℕ) (x : Labels k d) :
    side b (family 1 k d u) *ᵥ col T x =
      ∑ U : SYT x.1.val, entry b u x U • col T (replace b x U) := by sorry

def cells (n : ℕ) (P : SYT s) : Finset (Fin k × Fin k) :=
  (Finset.univ.filter (fun i : Fin k => i.val < n)).image (fun i => (P.val.symm i).val)

theorem swapped {n : ℕ} (hi : i.val < n) (hj : j.val < n)
    (P Q : SYT s) (h : Q.val = P.val.trans (Equiv.swap i j)) :
    cells n Q = cells n P := by sorry

theorem family_cells {n : ℕ} (hij : i.val+1 = j.val) (hj : j.val < n)
    (P Q : SYT s) (h : HeckeForm.family 1 k i.val s Q P ≠ 0) :
    cells n Q = cells n P := by sorry

theorem support {n : ℕ} (b : Bool) (hij : i.val+1 = j.val) (hj : j.val < n)
    (x : Labels k d) (U : SYT x.1.val) (h : entry b i.val x U ≠ 0) :
    diagram b n (replace b x U) = diagram b n x := by sorry

end FourierSchur.PrefixTableau

end
end

-- Hecke Bottom
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (row a).val = d ↔ k ≤ (P.val a).val := by sorry

theorem late_time {P : SYT s} (hP : last d P) (hn : lengths s d = n)
    (Q : SYT s) (a : Cell s) (ha : (row a).val = d) :
    (Q.val a).val ≤ (P.val a).val := by sorry

theorem same_tail (hn : lengths s d = n) {P Q : SYT s} (hP : last d P) (hQ : last d Q) :
    Tail k n P Q := by sorry

theorem prefix_lengths (hs : height s ≤ d+1) (hn : lengths s d = n)
    {P : SYT s} (hP : last d P) :
    lengths (YoungPrefix.shape (Nat.le_add_right k n) P) =
      RowCut.pad (RowCut.trunc d (lengths s)) := by sorry

theorem shape_ext {a b : Shape k} (he : lengths a = lengths b) : a = b := by sorry

theorem prefix_height (hs : height s ≤ d+1) (hn : lengths s d = n)
    {P : SYT s} (hP : last d P) :
    height (YoungPrefix.shape (Nat.le_add_right k n) P) ≤ d := by sorry

theorem prefix_equal (hs : height s ≤ d+1) (hn : lengths s d = n)
    {P Q : SYT s} (hP : last d P) (hQ : last d Q) :
    ∃ r : Shape k, height r ≤ d ∧ ∃ T V : SYT r, Starts P T ∧ Starts Q V := by sorry

/-- The full normalized initial amplitude, including its sign and its
factorization into one factor for each higher row. -/
theorem sorted (ht : 1 < t) (hs : height s ≤ d+1) (hr : height r ≤ d)
    (hn : lengths s d = n) {P Q : SYT s} {T V : SYT r}
    (hp : Starts P T) (hq : Starts Q V) (hP : last d P) (hQ : last d Q) :
    0 < gamma d n t s r ∧
    gamma d n t s r ^ 2 = (∏ i ∈ Finset.range d,
      RowCut.initialPair (t⁻¹^2) (d-i) (lengths s i) (lengths s d)) ∧
    ∀ x y : Word k d, AlphabetRestriction.column t (principal t (d+1)) hs P Q (J n x) (J n y) =
      (gamma d n t s r : ℂ) * AlphabetRestriction.column t (principal t d) hr T V x y := by sorry

end FourierSchur.HeckeBottom

end
end

-- Hodge Code
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (readAt i x).getLsbD j.val = x (wire i j) := by sorry

theorem read_cost (i : Fin N) : HasCost (readAt i) 0 := by sorry

theorem read_keys (N : ℕ) :
    From (fun p : Tableaux.Perm N => code (images p)) keys 0 := by sorry

theorem parity_sign (p : Tableaux.Perm N) :
    (if SignSort.parity (keys p) then (-1:ℂ) else 1) = RectSpec.sign p := by sorry

def cost (N : ℕ) := 384 * SignSort.cost N (w N) + 3

theorem reach (N : ℕ) :
    Reach (fun p : Tableaux.Perm N => ket (code (images p)))
      (fun p => RectSpec.sign p • ket (code (images p))) (cost N) := by sorry

theorem cost_le (N : ℕ) :
    cost N ≤ 100000000*(N+1)*(Nat.clog 2 N+1)^3 := by sorry

end FourierSchur.HodgeParity

end
end
