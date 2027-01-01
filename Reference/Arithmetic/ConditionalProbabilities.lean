import Reference.SchurTransform.LabelConversion
import Reference.CircuitPrimitives.CountPhase
import Reference.Uniformity.LetterEncoding
import Reference.Fourier.RestrictedTransform
import Reference.ExteriorPowers.MomentEstimates
import Reference.Hecke.InitialState
import Reference.SchurTransform.TrimmingCost
import Reference.Interactions.CommutatorIdentity
import Reference.Uniformity.GeneratedCircuits
import Reference.QueryCircuits.QueryCapacityPackBase
import Reference.CircuitPrimitives.CapacityInput
import Reference.CircuitPrimitives.UniformDigitPhase
import Mathlib.NumberTheory.Niven
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Nat.Log
import Reference.Interactions.PhaseLogarithm
import Reference.Encodings.RectCorner
import Reference.SchurTransform.TrimmingCircuit

-- C One Result
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    epsilon n L = 5*(n:ℝ)/((↑(2^L : ℕ) : ℝ)^6) := by sorry

theorem epsilon_nonneg (n L : ℕ) : 0 ≤ epsilon n L := by sorry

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
    Prepared input d active δ K := by sorry

theorem Prepared.weaken (h : Prepared input d active δ K) (hK : K ≤ K') :
    Prepared input d active δ K' := by sorry

theorem no_bits (input : X → I) (d : X → Bits 0 → ℝ) (active : X → Bits 0)
    (hs : ∀ x, ∑ z, d x z = 1) (hδ : 0 ≤ δ) :
    Prepared input d active δ K := by sorry

end FourierSchur.COne

end
end

-- Small Prepare Law
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem spread_at (d : Fin N → ℝ) (i : Fin N) : spread d (code i) = d i := by sorry

theorem spread_nonneg {d : Fin N → ℝ} (hd : ∀ j, 0 ≤ d j) (y : Addr N) : 0 ≤ spread d y := by sorry

theorem spread_mono {d e : Fin N → ℝ} (hd : ∀ j, d j ≤ e j) (y : Addr N) :
    spread d y ≤ spread e y := by sorry

theorem spread_sum (d : Fin N → ℝ) : ∑ y, spread d y = ∑ j, d j := by sorry

theorem spread_filter (d : Fin N → ℝ) (P : Addr N → Prop) [DecidablePred P] :
    ∑ y with P y, spread d y = ∑ j, if P (code j) then d j else 0 := by sorry

def weight (x : Scores N L) (j : Fin N) : ℝ := ((x j).toNat:ℝ) / 2^precision L
def mass (x : Scores N L) : ℝ := ∑ j, weight x j
def law (x : Scores N L) (y : Addr N) : ℝ := spread (weight x) y / mass x

theorem weight_nonneg (x : Scores N L) (j : Fin N) : 0 ≤ weight x j := by sorry

theorem law_nonneg (x : Scores N L) (y : Addr N) : 0 ≤ law x y := by sorry

theorem law_sum (x : Scores N L) (hx : 0 < mass x) : ∑ y, law x y = 1 := by sorry

def Estimate (x : Scores N L) (d : Fin N → ℝ) : Prop :=
  ∀ j, 0 ≤ d j - weight x j ∧ d j - weight x j ≤ 2*(N:ℝ) / 2^precision L

theorem gap (x : Scores N L) (d : Fin N → ℝ) (hs : ∑ j, d j = 1) (he : Estimate x d) :
    0 ≤ 1 - mass x ∧ 1 - mass x ≤ ((N:ℝ)*scale L)^2 / 4 := by sorry

theorem mass_pos (hN : N ≤ 2^L) (x : Scores N L) (d : Fin N → ℝ)
    (hs : ∑ j, d j = 1) (he : Estimate x d) : 0 < mass x := by sorry

theorem sqrt_bound {u v w : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hw : u ≤ w) :
    (Real.sqrt v - Real.sqrt w)^2 ≤ v+w-2*u := by sorry

theorem close (x : Scores N L) (d : Fin N → ℝ)
    (hs : ∑ j, d j = 1) (he : Estimate x d) (hx : 0 < mass x) :
    ∑ y, (Real.sqrt (spread d y) - Real.sqrt (law x y))^2 ≤ ((N:ℝ)*scale L)^2 := by sorry

end FourierSchur.SmallPrepare

end
end

-- Small Young Model
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    sine (mag q) = Real.sqrt (1 - ((ax q : ℝ)⁻¹)^2) := by sorry

theorem column_eq (h : i.val+1 = j.val) (r : Shape k) (T Q : SYT r) :
    (∑ P : SYT r, (generator r i j P T : ℂ) •
      ket (code (label (k:=k) ⟨r,P,Q⟩))) = column i j cosine sine ⟨r,T,Q⟩ := by sorry

theorem action_eq (h : i.val+1 = j.val) (z : FourierLabel k → ℂ) :
    input (SmallFourier.action (Equiv.swap i j) z) = image i j cosine sine z := by sorry

end FourierSchur.SmallYoung

end
end

-- Young Rotation Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.7. Entrywise error for the two columns of Young's reflection -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.YoungRotation
open Real COneRotation
variable {L w p : ℕ}

theorem square_root {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (he : |x-y| ≤ u^2) : |√x-√y| ≤ u := by sorry

def radius (L : ℕ) := (((2:ℝ)^L)⁻¹)^6

theorem radius_sq (L : ℕ) : radius L ^ 2 = ((2:ℝ)^L)⁻¹^12 := by sorry

theorem shrink (hp : p+1 ≤ L) : radius L + radius L ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem root_error (hw : w ≤ L) (x : BitVec w) :
    |√(clip (probability L x)) - cosine x| ≤ radius L ∧
    |√(1 - clip (probability L x)) - sine x| ≤ radius L := by sorry

theorem entry_error (x : Word L) (t : ℝ)
    (h : |t - target x| ≤ 4*((2:ℝ)^prec L)⁻¹) :
    |Real.cos (2*t) - √(clip x)| ≤ radius L ∧
    |Real.sin (2*t) - √(1-clip x)| ≤ radius L := by sorry

theorem accuracy (hw : w ≤ L) (hp : p+1 ≤ L) (x : BitVec w) (t : ℝ)
    (h : |t - target (probability L x)| ≤ 4*((2:ℝ)^prec L)⁻¹) :
    |Real.cos (2*t) - cosine x| ≤ ((2:ℝ)^p)⁻¹ ∧
    |Real.sin (2*t) - sine x| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.YoungRotation

end
end

-- Schur Pad Scan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    code (frame p) = (FourierCode.code n).output p := by sorry

theorem raw_live (p : Pairs n) (i : Fin n) (z : Fin 4) (hi : i.val < p.1.val) :
    (raw p (slot i z)).toNat = (FourierCode.coords p.2 ⟨i.val,hi⟩ z).val := by sorry

def running (p : Pairs n) : ℕ → ℕ
  | 0 => 0
  | i+1 => if h : i < p.1.val then
      max (running p i) ((col (p.2.2.1.val.symm ⟨i,h⟩)).val + 1)
    else running p i + 1

theorem column_lt (p : Pairs n) (i : Fin p.1.val) :
    (col (p.2.2.1.val.symm i)).val < Tableaux.width p.2.1 := by sorry

theorem width_limit (p : Pairs n) : Tableaux.width p.2.1 ≤ p.1.val := by sorry

theorem running_upper (p : Pairs n) (i : ℕ) (hi : i ≤ p.1.val) :
    running p i ≤ Tableaux.width p.2.1 := by sorry

theorem running_lower (p : Pairs n) (i : ℕ) (hi : i ≤ p.1.val)
    (j : Fin p.1.val) (hj : j.val < i) :
    (col (p.2.2.1.val.symm j)).val < running p i := by sorry

theorem running_length (p : Pairs n) : running p p.1.val = Tableaux.width p.2.1 := by sorry

theorem running_tail (p : Pairs n) (i : ℕ) (h : p.1.val ≤ i) :
    running p i = Tableaux.width p.2.1 + (i-p.1.val) := by sorry

theorem running_le (p : Pairs n) (i : ℕ) (hi : i ≤ n) : running p i ≤ n := by sorry

def state (p : Pairs n) (i : ℕ) : Digit n := BitVec.ofNat _ (running p i)

theorem digit_bound (n : ℕ) : n < 2^digits n := by sorry

theorem state_val (p : Pairs n) (i : Fin n) : (state p i.val).toNat = running p i.val := by sorry

end FourierSchur.SchurPad

end
end

-- Hodge Permute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    From (fun z => (m z,x z,images (p z))) (fun z => (m z,x z ∘ p z)) (forwardCost N d) := by sorry

theorem backward [NeZero d] [NeZero v] (hN : 2 ≤ N)
    (m : X → Letters N v) (x : X → Letters N d) (p : X → Perm N)
    (hm : ∀ z, m z ∘ p z = m z) (hx : ∀ z, StrictMono (key (m z) (x z))) :
    From (fun z => (m z,x z ∘ p z)) (fun z => (m z,x z,images (p z)))
      (backwardCost N d v) := by sorry

def budget (N d v : ℕ) :=
  10000000000*N*(w (d+N) + w (v+N) + w N + 1)^3

theorem width_pair (N d v : ℕ) :
    width (In N d v) + width (Out N d v) =
      N*w v + (N*w d+2^w N*w N) + (N*w v+N*w d) := by sorry

theorem budget_bound (hN : 2 ≤ N) (d v : ℕ) :
    192*(forwardCost N d+backwardCost N d v)+3*(width (In N d v)+width (Out N d v)) ≤
    10000000000*N*(w d + w v + w N + 1)^3 := by sorry

theorem reach (hN : 2 ≤ N) (k : X → ℕ) (hk : ∀ z, k z ≤ N)
    (m : ∀ z, Tableaux.Word (k z) v) (x : ∀ z, Tableaux.Word (k z) d)
    (p : ∀ z, RectSpec.Stab (m z)) (hm : ∀ z, Monotone (m z))
    (hx : ∀ z i j, i < j → m z i = m z j → x z i < x z j) :
    Reach (fun z => ket (code (CosetPad.pad (hk z) (m z),CosetPad.pad (hk z) (x z),
        images (CosetPad.perm (hk z) (p z).val))))
      (fun z => ket (code (CosetPad.pad (hk z) (m z),
        CosetPad.pad (hk z) (x z ∘ (p z).val)))) (budget N d v) := by sorry

end FourierSchur.HodgePermute

end
end

-- Query Scan Bounded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    From a v (2+n*q) := by sorry

theorem backwards (a : X → A) (v : X → Fin n → B) (seed : B) (q : ℕ)
    (h₀ : ∀ i : Fin n, i.val+1 = n → From a (fun x => v x i) q)
    (hs : ∀ i j : Fin n, i.val+1 = j.val →
      From (fun x => (a x,v x j)) (fun x => v x i) q) :
    From a v (2+n*q) := by sorry

def stepCost (n w : ℕ) := 100*(w + bits n + 1)
def charge (n w : ℕ) := 2 + n*stepCost n w
def side (z : Input n w) (i : Fin n) := (z i).2
def frame (z : Input n w) :=
  (here z,side z ∘ perm z,CosetRoute.small (perm z))
def names (z : Input n w) (i : Fin n) := address (pair z (perm z i))

def seen (b : Bool) (z : Input n w) (i : Fin n) := idx n (before z (perm z i) b)
def full (b : Bool) (z : Input n w) (i : Fin n) := idx n (freq z (perm z i) b)
def partials (b : Bool) (z : Input n w) := (frame z,seen b z)

theorem key_cmp (w : ℕ) : Compare (Word w) (4*w+5) := by sorry

theorem address_width (n : ℕ) : width (Addr n) ≤ bits n := by sorry

theorem names_cost (n w : ℕ) :
    From (@frame n w) names (charge n w) := by sorry

theorem plus_cost {u : Input n w → A} (i : Fin n) (b : Bool)
    (hc : From u (fun z => seen b z i) 0)
    (hs : From u (fun z => side z (perm z i)) 0) :
    From u (fun z => idx n (through z (perm z i) b)) (20*bits n+20) := by sorry

theorem seen_cost (n w : ℕ) (b : Bool) :
    From (@frame n w) (seen b) (charge n w) := by sorry

theorem full_cost (n w : ℕ) (b : Bool) :
    From (@partials n w b) (full b) (charge n w) := by sorry

theorem both_cost (n w : ℕ) (b : Bool) :
    From (@frame n w) (full b) (2*charge n w) := by sorry

end FourierSchur.QueryScan

end
end

-- Tensor Call Control
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (μ : I → ℂ) : ‖controlled p v μ‖^2 = ∑ i, ‖μ i‖^2 * ‖v i‖^2 := by sorry

theorem controlled_branch {P : I → Mat a → Prop} (w : Data l a I P) (i : I)
    (hi : w.weight i ≠ 0) (r : Key l) :
    SlotBlocks.tensor r.1.val (w.U i) (block (w.src i) r) = block (w.dst i) r := by sorry

theorem controlled_error (p : I → Bits t) (hp : Function.Injective p)
    (c : Circuit N) (hx : n ≤ N) (hy : m ≤ N) (hδ : 0 ≤ δ)
    (u : I → Space n) (v : I → Space m) (μ : I → ℂ)
    (hμ : ∑ i, ‖μ i‖^2 = 1)
    (h : ∀ i, μ i ≠ 0 → ‖run c (ReachPad hx (u i)) - ReachPad hy (v i)‖ ≤ δ) :
    ‖run (place (turn (flat t N)) c)
        (ReachPad (Nat.add_le_add_left hx t) (controlled p u μ)) -
        ReachPad (Nat.add_le_add_left hy t) (controlled p v μ)‖ ≤ δ := by sorry

theorem controlled_circuit (p : I → Bits t) (hp : Function.Injective p)
    (u : X → Space n) (v : X → Space m) (hδ : 0 ≤ δ)
    (h : RoutedBoth u v B δ) :
    ∃ N, ∃ hx : t+n ≤ N, ∃ hy : t+m ≤ N, ∃ c : Circuit N, (c.length:ℝ) ≤ B ∧
    ∀ (x : I → X) (μ : I → ℂ), (∑ i, ‖μ i‖^2 = 1) →
      ‖run c (ReachPad hx (controlled p (u ∘ x) μ)) -
        ReachPad hy (controlled p (v ∘ x) μ)‖ ≤ δ := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (tag ha t).val i = (rows ha t.val i).castSucc := by sorry

theorem tag_unused (ha : 2 ≤ a) (t : T l a) (i : Fin l) (hi : t.val.1.val ≤ i.val) :
    (tag ha t).val i = Fin.last a := by sorry

theorem tag_lt (ha : 2 ≤ a) (t : T l a) (i : Fin l) :
    ((tag ha t).val i).val < a ↔ i.val < t.val.1.val := by sorry

variable [NeZero a]

def pad (t : T l a) (z : Word t.val.1.val a) : Word l a :=
  fun i => if h : i.val < t.val.1.val then z ⟨i.val,h⟩ else 0

theorem pad_eq (ha : 2 ≤ a) (t : T l a) (z : Word t.val.1.val a) :
    pad t z = TensorCall.word ha t.val z := by sorry

theorem pad_at (t : T l a) (z : Word t.val.1.val a) (i : Fin t.val.1.val) :
    pad t z (Fin.castLE (fits t.val) i) = z i := by sorry

theorem pad_injective (t : T l a) : Function.Injective (pad t) := by sorry

def f (x : VariableInput l a) (t : T l a) : Word l a → ℂ :=
  Function.extend (pad t) (block x t.val) (fun _ => 0)

theorem f_pad (x : VariableInput l a) (t : T l a) (z : Word t.val.1.val a) :
    f x t (pad t z) = block x t.val z := by sorry

theorem f_off (x : VariableInput l a) (t : T l a) (z : Word l a) (hz : z ∉ Set.range (pad t)) :
    f x t z = 0 := by sorry

/-! ## Restrict the padded row stabilizer to the active prefix -/
open TensorOrbit (index)
open Coset (move Perm)

omit [NeZero a] in
theorem restrict_perm (ha : 2 ≤ a) (t : T l a) (g : Perm l)
    (hg : move g (tag ha t).val = (tag ha t).val) :
    ∃ σ : Perm t.val.1.val,
      (∀ i, g⁻¹ (Fin.castLE (fits t.val) i) = Fin.castLE (fits t.val) (σ i)) ∧
      move σ (index t.val.2.1) = index t.val.2.1 ∧
      ∀ i, (g⁻¹ i).val < t.val.1.val ↔ i.val < t.val.1.val := by sorry

theorem move_pad (t : T l a) (g : Perm l) (σ : Perm t.val.1.val)
    (hs : ∀ i, g⁻¹ (Fin.castLE (fits t.val) i) = Fin.castLE (fits t.val) (σ i))
    (hlt : ∀ i, (g⁻¹ i).val < t.val.1.val ↔ i.val < t.val.1.val)
    (z : Word t.val.1.val a) :
    move g (pad t z) = pad t (z ∘ σ) := by sorry

theorem fixed (ha : 2 ≤ a) (x : VariableInput l a) (t : T l a) :
    TensorFiber.Fixed (tag ha t) (f x t) := by sorry

/-! ## Coherent expansion on full-length words -/
open TensorCall (header)
open NandCompiler BitCircuit

theorem sum_pad {V : Type} [AddCommMonoid V] (x : VariableInput l a)
    (H : (r : Key l) → Word r.1.val a → ℂ → V) (G : T l a → Word l a → ℂ → V)
    (hh : ∀ r z, H r z 0 = 0) (hg : ∀ t y, G t y 0 = 0)
    (he : ∀ (t : T l a) z u, H t.val z u = G t (pad t z) u) :
    (∑ r : Key l, ∑ z, H r z (block x r z)) = ∑ t, ∑ y, G t y (f x t y) := by sorry

theorem norm_f (x : VariableInput l a) : ∑ t, ∑ y, ‖f x t y‖^2 = 1 := by sorry

theorem encoded [NeZero l] (ha : 2 ≤ a) (x : VariableInput l a) :
    TensorCall.encoded ha x = ∑ t : T l a, ∑ y, f x t y •
      ket (join (code (header t.val)) (join (code t.val.1) (code y))) := by sorry

end FourierSchur.TensorPad

end
end

-- Small Probability Quotient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (division p z).2.toNat = ⌊|(z.1.toInt:ℝ)/z.2.toInt| * 2^p⌋₊ := by sorry

theorem delta_int (a b : Item k) : (delta a b).toInt = value a - value b := by sorry

theorem ratio_floor (p : ℕ) (i : Up s) (j : Down s) :
    (quotient p ((book s).1 (up s i)) ((book s).2 (down s j))
      ((book s).1 (up s (mate i j)))).toNat = ⌊ratio i j * 2^p⌋₊ := by sorry

end FourierSchur.SmallProbability

end
end

-- Tensor Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Section 8. A single clean reversible conversion across all lengths,
from sorted row/letter pairs to occupation counts and back. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.TensorRows
open LabelConversion BitCircuit RoutingCircuit NandCompiler

variable {X : Type} {l a : ℕ}

theorem pack :
    From (fun y : Source l a => totals (bits (a*a)) (address y)) counts 0 := by sorry

theorem unpack :
    From (counts (l:=l) (a:=a)) (fun y => totals (bits (a*a)) (address y)) 0 := by sorry

theorem encode (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    From y (fun x => ((y x).1,counts (y x))) (budget a) := by sorry

theorem decode (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    From (fun x => ((y x).1,counts (y x))) y (budget a) := by sorry

theorem width_bound (ha : 2 ≤ a) (hl : l ≤ a^2) :
    width (Source l a) + width (Fin (l+1) × Counts a) ≤ budget a := by sorry

theorem physical (ha : 2 ≤ a) (hl : l ≤ a^2)
    (y : X → Source l a) (hy : ∀ x, Valid (y x)) :
    Reach (fun x => ket (code (y x))) (fun x => ket (code ((y x).1,counts (y x))))
      (400*budget a) := by sorry

end FourierSchur.TensorRows

end
end

-- Small Rows Batch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    HasCost (fun d : Table w k => reports hk d q a) (2 + answerPrice w (spanSize k) n) := by sorry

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
    Realizes (query hk q) (scratch k w n) (price k w n) := by sorry

theorem queries (hk : 0 < k) (q : Fin r → Arr w n)
    (hn : 0 < n) (hs : spanSize k+n ≤ 8*2^w) :
    Realizes (fun d => fun i => query hk (q i) d) (scratch k w n) (r * price k w n) := by sorry

theorem kept_eq (k w n : ℕ) : kept k w n = blocks k * (n*w) := by sorry

end FourierSchur.SmallRows

end
end

-- Coset Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
      ∀ x, run c (front (code (f x)) (width B) G) = back (code (g x)) (width A) G := by sorry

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
      (stage r v) 4 ∧ From (stage (k:=k) (d:=d) r v) (fun x => x) 0 := by sorry

theorem stage_code (r v : ℕ) (x : Letters k d) (s y : Fisher.Vec (w k)) :
    code (stage r v (x,s,y)) = join (code x) (Fisher.basisBits r v s (code y)) := by sorry

def here (k d r v G : ℕ) : Layout (N k d r v G) (span k r v) (n k d+G+P k d) :=
  nest (turn (flat (P k d) (Q k d r v+G)))
    (nest (flat (Q k d r v) G) (turn (flat (n k d) (span k r v))))

def held (G : ℕ) (x : Letters k d) :=
  join (join (code x) (zeros G)) (zeros (P k d))

theorem held_injective (k d G : ℕ) : Function.Injective (held (k:=k) (d:=d) G) := by sorry

theorem stage_slot (r v G : ℕ) (x : Letters k d) (s y : Fisher.Vec (w k)) :
    back (code (stage r v (x,s,y))) (P k d) G =
    slot (here k d r v G) (held G x) (ket (Fisher.basisBits r v s (code y))) := by sorry

theorem code_zero (k : ℕ) : code (fun _ : Addr k => (0 : Addr k)) = zeros (m k) := by sorry

theorem inj_in (k d u : ℕ) : Function.Injective (inCode (k:=k) (d:=d) u) := by sorry

theorem controlled {I : Type} [Fintype I] {a : ℕ} (e : Layout p q a)
    (f : I → Bits a) (hf : Function.Injective f) (c : Circuit q) (s t : I → Space q)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ x, ‖run c (s x) - t x‖ ≤ δ) (α : I → ℂ) :
    ‖run (place e c) (∑ i, α i • slot e (f i) (s i)) -
      ∑ i, α i • slot e (f i) (t i)‖ ≤ δ * ‖WithLp.toLp 2 α‖ := by sorry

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
    fee k d + 4 ≤ 10*sortCost k d ∧ n k d + m k ≤ sortCost k d := by sorry

theorem arithmetic (hk : 2 ≤ k) (hw : span k r v ≤ k*Fisher.polynomial b) :
    192*((fee k d + 4)+fee k d)+P k d+Q k d r v ≤ cost k d b ∧
    Q k d r v + cost k d b ≤ budget k d b ∧
    2*cost k d b+k*Fisher.polynomial b ≤ budget k d b := by sorry

def lead (r v : ℕ) (x : Letters k d) := stage r v (start x)
def tail (r v : ℕ) (x : Index k d) := stage r v (finish x)

theorem forward (hk : 2 ≤ k) (hd : 2 ≤ d) (hw : span k r v ≤ k*Fisher.polynomial b) :
    ∃ c : Circuit (N k d r v (cost k d b)), c.length ≤ cost k d b ∧
      ∀ x : Letters k d,
        run c (ket (inCode (Q k d r v+cost k d b) x)) =
        slot (here k d r v (cost k d b)) (held (cost k d b) x)
          (Fisher.source r v (label (Coset.sort x))) := by sorry

theorem backward (hk : 2 ≤ k) (hd : 2 ≤ d) (hw : span k r v ≤ k*Fisher.polynomial b) :
    ∃ c : Circuit (N k d r v (cost k d b)), c.length ≤ cost k d b ∧
      ∀ x : Letters k d, ∀ h : Stabilizer (Coset.sort x),
        run c (ket (outCode (Q k d r v+cost k d b) (Coset.sort x)
          (h.val * sorter x))) =
        slot (here k d r v (cost k d b)) (held (cost k d b) x)
          (ket (Fisher.dest r v (label (Coset.sort x)) (equiv (Coset.sort x) h))) := by sorry

theorem reindex (c : Circuit (N k d r v G)) (h : ∀ x : Letters k d,
    ∀ p : Stabilizer (Coset.sort x),
    run c (ket (outCode (Q k d r v+G) (Coset.sort x) (p.val * sorter x))) =
      slot (here k d r v G) (held G x)
        (ket (Fisher.dest r v (label (Coset.sort x)) (equiv (Coset.sort x) p))))
    (a : Letters k d → ℂ) :
    run c (∑ μ : Sorted k (Fin d), ∑ g : Perm k,
      (amp (Stabilizer μ) * a (recover μ g).val) • ket (outCode (Q k d r v+G) μ g)) =
    ∑ x, a x • slot (here k d r v G) (held G x) (Fisher.target r v (label (Coset.sort x))) := by sorry

set_option maxHeartbeats 600000 in
theorem prepare (k d b : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (hb : 32*k ≤ 2^b) :
    ∃ u, u ≤ budget k d b ∧ ∃ c : Circuit (n k d + m k + u),
      c.length ≤ budget k d b ∧ ∀ a : Letters k d → ℂ,
      ‖run c (∑ x, a x • ket (inCode u x)) -
        ∑ μ : Sorted k (Fin d), ∑ g : Perm k,
          (amp (Stabilizer μ)*a (recover μ g).val) • ket (outCode u μ g)‖ ≤
        2*(k:ℝ)/((2:ℝ)^b)^2 * ‖∑ x, a x • ket (inCode u x)‖ := by sorry

end FourierSchur.CosetFirst

end
end

-- Shuffle Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 4.4. Precision, gate count and the size of all work registers -/
set_option autoImplicit false
noncomputable section
open FourierSchur.Coset FourierSchur.CosetCode FourierSchur.BitCircuit
namespace FourierSchur.ShuffleCost

def logBudget (k : ℕ) (δ : ℝ) := Nat.clog 2 ⌈((k : ℝ) + 2) / δ⌉₊ + 6

theorem precision (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/10) :
    ∃ b, w k ≤ b ∧ b ≤ logBudget k δ ∧ 32*k ≤ 2^b ∧
      2*(k:ℝ)/((2:ℝ)^b)^2 + 2*(k:ℝ)/((2:ℝ)^b)^2 ≤ δ := by sorry

theorem word_width (k d : ℕ) : n k d = k*w d := by sorry

theorem image_width (k : ℕ) : m k ≤ 2*k*w k := by sorry

def extra (b : ℕ) := 3 * Fisher.polynomial b + 2*b + 2

theorem overhead (k d b : ℕ) (hd : 2 ≤ d) (hb : w k ≤ b) :
    3*(k*Fisher.polynomial b) + m k + 2*n k d ≤ k*w d*extra b := by sorry

theorem extra_mono : Monotone extra := by sorry

end FourierSchur.ShuffleCost

end
end

-- Original Alphabet Ray
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by sorry

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by sorry

theorem phase_0 : phase 0 = 1 := by sorry

theorem phase_neg (s : ℝ) : phase (-s) = star (phase s) := by sorry

theorem angle_value : phase angle = (3/5 : ℂ) + (4/5 : ℂ) * Complex.I := by sorry

theorem phase_four : phase (4*angle) = (phase angle)^4 := by sorry

theorem angle_ratio : Irrational (4 * angle / (2 * Real.pi)) := by sorry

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

theorem spin_add (R : Ray ι) (s t : ℝ) : spin R (s+t) = spin R s * spin R t := by sorry

theorem spin_zero (R : Ray ι) : spin R 0 = 1 := by sorry

theorem spin_star (R : Ray ι) (t : ℝ) : star (spin R t) = spin R (-t) := by sorry

def rotate (R : Ray ι) (t : ℝ) : GroupU ι :=
  ⟨spin R t,by
    constructor
    · rw [spin_star,← spin_add,neg_add_cancel,spin_zero]
    · rw [spin_star,← spin_add,add_neg_cancel,spin_zero]⟩

theorem rotate_zero (R : Ray ι) : rotate R 0 = 1 := by sorry

theorem rotate_add (R : Ray ι) (s t : ℝ) :
    rotate R (s+t) = rotate R s * rotate R t := by sorry

theorem rotate_neg (R : Ray ι) (s : ℝ) : rotate R (-s) = (rotate R s)⁻¹ := by sorry

theorem rotate_continuous (R : Ray ι) : Continuous (rotate R) := by sorry

theorem rotate_all (H : Subgroup (GroupU ι)) (hc : IsClosed (H : Set (GroupU ι)))
    (R : Ray ι) (hs : rotate R (4 * angle) ∈ H) (t : ℝ) : rotate R t ∈ H := by sorry

theorem attained_rotation (H : Subgroup (GroupU ι)) (R : Ray ι)
    (h : ∀ t, rotate R t ∈ H) (c : Mat ι →L[ℝ] ℝ) :
    Attained H (c.smulRight (Complex.I • R.P)) := by sorry

end FourierSchur.OriginalAlphabet.RationalPair

end
end

-- Original Alphabet Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem library_exists : Nonempty PairLibrary := by sorry

def fixedLibrary := Classical.choice library_exists

namespace PairLibrary

variable (G : PairLibrary) {b T q n : ℕ}

def Calibrated (R : ℕ) : Prop :=
  ∀ b T : ℕ, 2 ≤ b → ∀ t : ℕ, 1 ≤ t → t ≤ T →
    Comparison (qubit t b) (letter G.gate b) (rate R b T)

theorem calibration : ∃ R : ℕ, 1 ≤ R ∧ G.Calibrated R := by sorry

def constant : ℕ := G.calibration.choose

theorem constant_pos : 1 ≤ G.constant := by sorry

theorem calibrated : G.Calibrated G.constant := by sorry

def choices (b : ℕ) := (b-1)*(G.count+1)

def steps (b T q : ℕ) :=
  2*(b^3*(G.constant*T^4044)+1)*G.choices b*q

theorem exact_length (b T q : ℕ) :
    (G.steps b T q : ℝ) = 2*rate G.constant b T*
      Fintype.card (Fin (b-1) × Fin (G.count+1)) * Real.log (1/Real.exp (-(q:ℝ))) := by sorry

def distribution (b T q : ℕ) (hb : 2 ≤ b) : Haar.Design (2^b) :=
  letI : NeZero (b-1) := ⟨by omega⟩
  design (letter G.gate b) (G.steps b T q)

theorem distribution_good (b T q : ℕ) (hb : 2 ≤ b) :
    (G.distribution b T q hb).Good T (Real.exp (-(q:ℝ))) := by sorry

theorem distribution_size (b T q : ℕ) (hb : 2 ≤ b) :
    (G.distribution b T q hb).n = (G.choices b)^(G.steps b T q) := by sorry

theorem distribution_weight (b T q : ℕ) (hb : 2 ≤ b)
    (z : Fin (G.distribution b T q hb).n) :
    (G.distribution b T q hb).p z = ((G.distribution b T q hb).n:ℝ)⁻¹ := by sorry

end PairLibrary
end FourierSchur.OriginalAlphabet

end
end

-- TM Request
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem size_nat (n : ℕ) : size n = (encodeNat n).length := by sorry

theorem size_int (n : ℤ) : size n = size n.natAbs + 1 := by sorry

theorem value_lt (n : ℕ) : n < 2^size n := by sorry

theorem size_bound (n k : ℕ) (h : n < 2^k) : size n ≤ k := by sorry

theorem size_mono {m n : ℕ} (h : m ≤ n) : size m ≤ size n := by sorry

theorem tail_length (n : ℕ) : (encodeNat n).tail.length = Nat.log 2 n := by sorry

theorem fast_log : Fast (fun n : ℕ => List.replicate (Nat.log 2 n) false) := by sorry

theorem fast_budget :
    Fast (fun z : ℕ × ℕ => List.replicate (Nat.log 2 (z.1*(z.2+3))) false) := by sorry

theorem budget {ι : Type} {w : ι → ℕ} {x : ι → Tape} {T r : ι → ℕ}
    (hT : Writes w x (fun i => code (T i))) (hr : Writes w x (fun i => code (r i))) :
    Writes w x (fun i => unary (Nat.log 2 (T i*(r i+3)))) := by sorry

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
    if b then ys.map Γ'.bit else xs.map Γ'.bit := by sorry

open EffectiveLibraryInteger (chooseRecord strip strip_bits select_record)
variable {ι : Type} (params : Encoding ι Bool) {width : ι → ℕ}
  (D : ∀ t : ι × ℕ, Circuit (width t.1+1))

theorem precision : Writes (charge (requests params) D) (query (requests params))
    (fun t => unary t.2) := by sorry

theorem encoded : Writes (charge (requests params) D) (query (requests params))
    (fun t => (pairBits (params.encode t.1.1) (encodeNat t.1.2)).map Γ'.bit) := by sorry

theorem reciprocal : Writes (charge (requests params) D) (query (requests params))
    (fun t => code t.1.2) := by sorry

theorem original : Writes (charge (requests params) D) (query (requests params))
    (fun t => (params.encode t.1.1).map Γ'.bit) := by sorry

end FourierSchur.TMRequest

end
end

-- TM List Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (s.flatMap g).length ≤ s.length*k := by sorry

theorem state_bound (e : α → Tape) (a : Tape) (s : List α) (g : α → Tape)
    (u v k : ℕ) (ha : a.length ≤ u) (hs : (store e s).length ≤ v)
    (h : ∀ b ∈ s, (g b).length ≤ k) (j : ℕ) :
    (state e a s g j).length ≤ 2*u + 1 + (2*v + 1 + v*k) := by sorry

theorem state_readable
    (ha : Writes w x aux) (hl : Writes w x (fun i => store e (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) (e t.val.2)) (fun t => f t.val.1 t.val.2)) :
    let y := fun j : Steps xs => state e (aux j.val.1) (xs j.val.1) (f j.val.1) j.val.2
    Writes (fun j : Steps xs => w j.val.1) y y := by sorry

theorem writes_congr (h : Writes w x aux) {v : ι → Tape} (he : ∀ i, aux i = v i) :
    Writes w x v := by sorry

theorem state_next
    (ha : Writes w x aux) (hl : Writes w x (fun i => store e (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) (e t.val.2)) (fun t => f t.val.1 t.val.2)) :
    Writes (fun j : Steps xs => w j.val.1)
      (fun j => state e (aux j.val.1) (xs j.val.1) (f j.val.1) j.val.2)
      (fun j => state e (aux j.val.1) (xs j.val.1) (f j.val.1) (j.val.2+1)) := by sorry

theorem traverse
    (ha : Writes w x aux) (hl : Writes w x (fun i => store e (xs i)))
    (hf : Writes (fun t : Items xs => w t.val.1)
      (fun t => pack (aux t.val.1) (e t.val.2)) (fun t => f t.val.1 t.val.2)) :
    Writes w x (fun i => (xs i).flatMap (f i)) := by sorry

end FourierSchur.TMList

end
end

-- TM Word Reverse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem move_fast (d : α) : Fast (move d) := by sorry

omit [Data α] in
theorem move_run (d : α) (xs ys : List α) :
    (move d)^[xs.length] (⟨xs⟩,⟨ys⟩) = (⟨[]⟩,⟨xs.reverse ++ ys⟩) := by sorry

theorem row_size (xs : List α) :
    size (Rows.mk xs) = (store code xs).length := by sorry

theorem move_size (d : α) (xs ys : List α) (j : ℕ) (hj : j ≤ xs.length) :
    size ((move d)^[j] (⟨xs⟩,⟨ys⟩)) ≤ size (Rows.mk xs,Rows.mk ys) := by sorry

theorem fast_reverse : Fast (fun x : Rows α => Rows.mk x.vals.reverse) := by sorry

end FourierSchur.TMWord

end
end

-- Holomorphic Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem length (L : List (ℝ → O k d)) : (convert L).length = L.length := by sorry

theorem product_eq (L : List (ℝ → O k d)) (h : ℝ) :
    product (convert L) h = toRegister k d (product L h) := by sorry

theorem matrix_eq (L : List (ℝ → O k d)) (h : ℝ) :
    matrix (convert L) h = (op k d).symm (product L h) := by sorry

theorem factors (hf : ∀ F ∈ L, Factor K F) : ∀ F ∈ convert L, Factor K F := by sorry

theorem carries {T : Realization k d} (hk : 2 ≤ K) (hn : (L.length:ℝ) ≤ K)
    (hf : ∀ F ∈ L, Factor K F)
    (hw : ∀ a ∈ Icc (-1:ℝ) 0, Seed (Real.exp (-Real.pi*a))
      ((op k d).symm (product L a) * atParameter T 0))
    (hg : ∀ a ∈ Icc (-1:ℝ) 0, Sectors (Real.exp (-Real.pi*a))
      ((op k d).symm (product L a) * atParameter T 0)) :
    Carries T (convert L) := by sorry

end FourierSchur.HolomorphicPrefix

end
end

-- Interaction Layer Width Stride
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common static slot address for all lengths in one dyadic layer.
Padding changes the two masks but not the address or the letter offset. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace FourierSchur.InteractionLayerAddress
open Finset QueryCapacity PrefixCoordinates
variable {k M u j a b : ℕ}

theorem scale_mem (M u : ℕ) : scale M u ∈ buckets M := by sorry

theorem slot_lt (ha : a < M) (hj : 2*j ≤ a / 2^u) :
    j < 4*M / scale M u := by sorry

theorem offset_lt (ha : a < M) : a % 2^u < scale M u := by sorry

def lane (M u : ℕ) (hk : k ≤ M) (s : Sites k) : Fin (scale M u) :=
  ⟨s.2.val % 2^u,offset_lt (s.2.isLt.trans_le hk)⟩

theorem recover (s : Sites k) (hk : k ≤ M) :
    (lane M u hk s).val + 2^u * (s.2.val / 2^u) = s.2.val := by sorry

theorem fits_capacity (hk : k ≤ M) (X : Finset (Sites k)) (c : Bool) (q : ℕ)
    (h : ∀ s ∈ X, s.1 = c ∧ s.2.val / 2^u = q) : X.card ≤ scale M u := by sorry

end FourierSchur.InteractionLayerAddress

end
end

-- Seed Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (wrap l).leaves = l.map (Prod.mk false) ++ l.reverse.map (Prod.mk true) := by sorry

theorem support (x : Sites k) : x ∈ (wrap l).support ↔ x.2 ∈ l := by sorry

theorem valid (hl : l.Nodup) : (wrap l).Valid := by sorry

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
    fix r f i j x = if x (false,r) = i ∧ x (true,r) = j then f x else 0 := by sorry

theorem state_apply (l : List (Fin k)) (a : Fin d → ℂ) (f : V k d)
    (x : Sites k → Fin d) :
    state l a f x = (∏ r ∈ l.toFinset, pair a x r) * f x := by sorry

variable {f : V k d}

theorem free_tail (hf : Spectator f (r::l)) : Spectator f l := by sorry

theorem spectator_fix (hr : r ∉ l) (hf : Spectator f l) (i j : Fin d) :
    Spectator (fix r f i j) l := by sorry

theorem free_state (a : Fin d → ℂ) (hr : r ∉ l) (hf : Free f r) :
    Free (state l a f) r := by sorry

theorem swap_fix (l : List (Fin k)) (r : Fin k) (a : Fin d → ℂ) (f : V k d)
    (i j : Fin d) :
    state l a (fix r f i j) = fix r (state l a f) i j := by sorry

theorem state_cons (hr : r ∉ l) (a : Fin d → ℂ) (f : V k d) :
    state (r::l) a f = ∑ j : Fin d, a j • state l a (fix r f j j) := by sorry

theorem local_frame (hf : Free f r) :
    Frame Prod.fst {(false,r)} {(true,r)} false true (fix r f) := by sorry

end FourierSchur.SeedFrame

end
end

-- Two Groups Projector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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

theorem ext {M N : O k d} (he : ∀ w, M (e w) = N (e w)) : M = N := by sorry

theorem G_quad (ht : 0 < t) (d : ℕ) (b : Bool) (hij : i.val+1 = j.val) :
    G t k d b i.val * G t k d b i.val =
      ((t:ℂ) - (t:ℂ)⁻¹) • G t k d b i.val + 1 := by sorry

theorem shift_quad (ht : 0 < t) (d : ℕ) (b : Bool) (hij : i.val+1 = j.val) :
    shift t k d b i.val * shift t k d b i.val =
      traceValue t • shift t k d b i.val := by sorry

theorem shift_star (t : ℝ) (k d : ℕ) (b : Bool) (u : ℕ) :
    star (shift t k d b u) = shift t k d b u := by sorry

theorem shift_single (t : ℝ) (b : Bool) (hij : i.val+1 = j.val) (w : Sites k → Fin d) :
    shift t k d b i.val (e w) =
      e (w ∘ Equiv.swap (b,i) (b,j)) +
        (Hecke.diagonal t (w (b,i)) (w (b,j)) + (t:ℂ)⁻¹) • e w := by sorry

theorem shift_one (b : Bool) (hij : i.val+1 = j.val) (w : Sites k → Fin d) :
    shift 1 k d b i.val (e w) = e (w ∘ Equiv.swap (b,i) (b,j)) + e w := by sorry

def Lines (W : O k d) (b : Bool) (u : ℕ) (t : ℝ) :=
  ∀ w, ∃ c : ℂ, c ≠ 0 ∧ W (shift 1 k d b u (e w)) = c • shift t k d b u (e w)

theorem intertwine {W : O k d} (hw : W ∈ unitary (O k d))
    (ht : 0 < t) (hij : i.val+1 = j.val) (hl : Lines W b i.val t) :
    (2:ℂ) • (shift t k d b i.val * W) =
      traceValue t • (W * shift 1 k d b i.val) := by sorry

end FourierSchur.TwoGroupsProjector

end
end

-- Prefix Projection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (P T b n x)ᴴ = P T b n x := by sorry

theorem P_at (b : Bool) (n : ℕ) (x : Labels k d) :
    P T b n x * atParameter T 0 = atParameter T 0 * D b n x := by sorry

theorem at_P (b : Bool) (n : ℕ) (x : Labels k d) :
    (atParameter T 0)ᴴ * P T b n x = D b n x * (atParameter T 0)ᴴ := by sorry

theorem P_col (b : Bool) (n : ℕ) (x y : Labels k d) :
    P T b n x *ᵥ PrefixTableau.col T y = select b n x y • PrefixTableau.col T y := by sorry

theorem preserve (b : Bool) (hij : i.val+1 = j.val) (hj : j.val < n)
    (x y : Labels k d) (hy : diagram b n y = diagram b n x) :
    P T b n x *ᵥ (side b (family 1 k d i.val) *ᵥ PrefixTableau.col T y) =
      side b (family 1 k d i.val) *ᵥ PrefixTableau.col T y := by sorry

theorem compatible (b : Bool) (hij : i.val+1 = j.val) (hj : j.val < n)
    (x : Labels k d) : Commute (side b (family 1 k d i.val)) (P T b n x) := by sorry

theorem compress {M : Matrix (Register k d) (Register k d) ℂ}
    (h : ∀ x : Labels k d, Commute M (P T b n x)) :
    ∃ C : Matrix (Labels k d) (Labels k d) ℂ,
      M * atParameter T 0 = atParameter T 0 * C ∧
      ∀ x y, diagram b n x ≠ diagram b n y → C x y = 0 := by sorry

end FourierSchur.PrefixProjection

end
end

-- Hodge Code Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    read M x l = Coset.ip (Canonical.basis l) (fun y => M x y) := by sorry

theorem coefficient (P C : SYT r) (hd : height r ≤ d) (x : Word k d) (l : SchurLabel k d) :
    read (W1 P C hd) x l =
      (∑ G : SSYT r d, Canonical.basis ⟨r,G,P⟩ x *
        (if l = ⟨r,G,C⟩ then 1 else 0)) / (Real.sqrt (Fintype.card (SSYT r d)) : ℂ) := by sorry

theorem support (P C : SYT r) (hd : height r ≤ d) (x : Word k d) (l : SchurLabel k d)
    (hl : ∀ G : SSYT r d, l ≠ ⟨r,G,C⟩) : read (W1 P C hd) x l = 0 := by sorry

theorem on_column (P C : SYT r) (hd : height r ≤ d) (x : Word k d) (G : SSYT r d) :
    read (W1 P C hd) x ⟨r,G,C⟩ =
      Canonical.basis ⟨r,G,P⟩ x / (Real.sqrt (Fintype.card (SSYT r d)) : ℂ) := by sorry

theorem replace (P C Q : SYT r) (hd : height r ≤ d) :
    change C Q (W1 P C hd) = W1 P Q hd := by sorry

end FourierSchur.RectChange

end
end

-- Hodge Orbit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Decomposition of an alternating function into sorted orbits -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HodgeOrbit
open Tableaux RectSpec HodgeCode
variable {k d v : ℕ} {m : Word k v} {x y : Word k d}

def pair (m : Word k v) (x : Word k d) (i : Fin k) : Fin v ×ₗ Fin d :=
  toLex (m i,x i)

theorem strict (hm : Monotone m) (hx : ordered m x) : StrictMono (pair m x) := by sorry

theorem representative (hm : Monotone m) (hx : Function.Injective (fun i => (m i,x i))) :
    ∃ y : Word k d, ordered m y ∧ ∃ p : Stab m, x = y ∘ p.val := by sorry

def act (q : {x : Word k d // ordered m x} × Stab m) : Word k d :=
  q.1.val ∘ q.2.val

theorem unsort (a : {x : Word k d // ordered m x}) (p : Stab m) :
    pair m (act (a,p)) ∘ p.val.symm = pair m a.val := by sorry

theorem injective (d : ℕ) (hm : Monotone m) : Function.Injective (act (m:=m) (d:=d)) := by sorry

theorem expand {E : Type*} [AddCommMonoid E] [Module ℂ E] (hm : Monotone m)
    {f : Word k d → ℂ} (ha : alt m f) (G : Word k d → E) :
    ∑ x, f x • G x =
      ∑ x : {x : Word k d // ordered m x}, ∑ p : Stab m,
        (sign p.val * f x.val) • G (x.val ∘ p.val) := by sorry

end FourierSchur.HodgeOrbit

end
end

-- Rect Hodge Signs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # D.3. Transformation laws and support of the signed complementary kernel -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open scoped Classical
namespace FourierSchur.RectHodge
open RectSpec Tableaux
variable {k n d v : ℕ} {m : Word k v} {u : Word n v} {a y : Word k d} {b z : Word n d}

theorem sign_one : sign (1 : Perm k) = 1 := by sorry

theorem sign_mul (g h : Perm k) : sign (g*h) = sign g * sign h := by sorry

theorem sign_square (g : Perm k) : sign g * sign g = 1 := by sorry

theorem sign_abs (g : Perm k) : ‖sign g‖ = 1 := by sorry

theorem permuted (g : Perm k) (hg : m ∘ g = m) : full m (y ∘ g) ↔ full m y := by sorry

theorem signed_zero (hf : full m a) (h : ¬ full m y) : signed m a y = 0 := by sorry

theorem signed_abs (hf : full m a) (h : full m y) : ‖signed m a y‖ = 1 := by sorry

theorem signed_covariant (hf : full m a) : alt m (signed m a) := by sorry

def block (p : Perm k) (q : Perm n) : Perm (k+n) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr p q)

theorem block_sign (p : Perm k) (q : Perm n) :
    sign (block p q) = sign p * sign q := by sorry

theorem append_block (x : Word k d) (w : Word n d) (p : Perm k) (q : Perm n) :
    Fin.append x w ∘ block p q = Fin.append (x ∘ p) (w ∘ q) := by sorry

theorem kernel_covariant (hf : fills m u a b) (p : Stab m) (q : Stab u)
    (y : Word k d) (z : Word n d) :
    kernel m u a b (y ∘ p.val) (z ∘ q.val) =
      sign p.val * sign q.val * kernel m u a b y z := by sorry

theorem kernel_right (hf : fills m u a b) (y : Word k d) (z : Word n d) (q : Stab u) :
    kernel m u a b y (z ∘ q.val) = sign q.val * kernel m u a b y z := by sorry

theorem kernel_left (hf : fills m u a b) (y : Word k d) (z : Word n d) (p : Stab m) :
    kernel m u a b (y ∘ p.val) z = sign p.val * kernel m u a b y z := by sorry

theorem kernel_zero (hf : fills m u a b) (h : ¬ fills m u y z) :
    kernel m u a b y z = 0 := by sorry

theorem kernel_abs (hf : fills m u a b) (h : fills m u y z) :
    ‖kernel m u a b y z‖ = 1 := by sorry

theorem kernel_diagonal (hf : fills m u a b) : kernel m u a b a b = 1 := by sorry

end FourierSchur.RectHodge

end
end

-- Rect Layout Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    (number hf he x).val = rank f x := by sorry

def key (x : Cell r) := (col x).val * k + (row x).val

theorem key_lt {x y : Cell r} (h : col x < col y) : key x < key y := by sorry

theorem key_inj (r : Shape k) : Function.Injective (key (r:=r)) := by sorry

theorem key_strict (r : Shape k) : StrictMono (key (r:=r)) := by sorry

theorem column_tableau (r : Shape k) :
    ∃ C : SYT r, Monotone (fun i => col (C.val.symm i)) := by sorry

def assigned (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) (x : Fin d × Fin v) : ℕ :=
  if h : x ∈ included hd hv then (P.val (((included_mem hd hv x).mp h).choose)).val else 0

theorem assigned_loc (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) (x : Cell r) :
    assigned P hd hv (loc hd hv x) = (P.val x).val := by sorry

def priority (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) :=
  completionKey (included hd hv) (assigned P hd hv)

theorem priority_spec (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v) :
    Function.Injective (priority P hd hv) ∧ StrictMono (rank (priority P hd hv)) ∧
    (∀ x : Cell r, rank (priority P hd hv) (loc hd hv x) = (P.val x).val) ∧
    (∀ x ∉ included hd hv, ∀ y ∉ included hd hv, x.2 < y.2 →
      rank (priority P hd hv) x < rank (priority P hd hv) y) := by sorry

theorem completion {R : Shape (k+n)} (P : SYT r) (hd : height r ≤ d) (hv : width r ≤ v)
    (he : k+n = d*v) (hr : height R ≤ d) (wr : width R ≤ v) :
    ∃ S : SYT R, (∀ i : Fin k,
      loc hr wr (S.val.symm (Fin.castAdd n i)) = loc hd hv (P.val.symm i)) ∧
      Monotone (suffix (k:=k) (n:=n) (cols S wr)) := by sorry

end FourierSchur.RectLayout

end
end

-- Threshold Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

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
    encode k d t (orient b x y) p = amplitude t (turn b p) x y := by sorry

def shape (h : m ≤ k) (b : Bool) (p : Labels k d) : Fin d → ℕ :=
  shapeWeight (YoungPrefix.shape h (turn b p).2.1) d

theorem select_column (ht : 0 < t) (h : m ≤ k) (p : Labels k d) (a : Fin d → ℕ)
    (x y : Word k d) :
    ∑ u : Word m d, lift m d t (select m a) (x ∘ Fin.castLE h) u *
      amplitude t p (BottomPrefix.insert x u) y =
    if shapeWeight (YoungPrefix.shape h p.2.1) d = a then amplitude t p x y else 0 := by sorry

theorem select_orient (ht : 0 < t) (h : m ≤ k) (b : Bool) (p : Labels k d)
    (a : Fin d → ℕ) (x y : Word k d) :
    (∑ u : Word m d, lift m d t (select m a) (x ∘ Fin.castLE h) u *
      encode k d t (orient b (BottomPrefix.insert x u) y) p) =
      if shape h b p = a then encode k d t (orient b x y) p else 0 := by sorry

end FourierSchur.ThresholdBasis

end
end
