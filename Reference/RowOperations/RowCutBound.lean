import Reference.SchurTransform.RefinementCircuit
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.MatrixMultiplication.RationalRank
import Reference.Synthesis.UniformSynthesis
import Reference.CircuitPrimitives.CBuildPadding
import Reference.Interactions.ApproximateDesigns
import Reference.Encodings.RectCreateRoute
import Reference.Hecke.PhaseCorrection
import Reference.RepresentationTheory.CharacterIsomorphism
import Reference.Encodings.RectCorner
import Reference.Arithmetic.ConditionalProbabilities
import Reference.RepresentationTheory.YoungClassification
import Reference.QueryCircuits.QueryScanSort
import Reference.ExteriorPowers.MomentEstimates
import Reference.Hecke.InitialState
import Reference.SchurTransform.MultisetShuffles
import Reference.Foundations.CircuitModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Reference.RowOperations.RowsRealize
import Reference.QueryCircuits.QueryKeyCost
import Reference.AlphabetCircuits.DensePair
import Reference.Interactions.TwistSites
import Reference.Interactions.PhaseLogCalls

-- A2 TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.2. Uniform polynomial-time elementary functions

Precision, fractional bits and the permitted radius are unary. The
input and output numerators are signed binary integers. The same
machines handle all bit widths, requested precisions and radii.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.A2TM
open EffectiveLibraryBits EffectiveLibraryBinary

theorem request_size (d p R w : ℕ) (x : ℤ) (h : x.natAbs < 2^w) :
    size (request d p R x) ≤ 4*d + 4*p + 2*R + w + 6 := by sorry

open EffectiveLibraryFrame
open EffectiveLibraryOutput (poly_mono extend_time)

theorem Computes.clock {f : ℝ → ℝ} {valid : ℕ → ℝ → Prop} (h : Computes f valid) :
    ∃ (M : Machine) (P : Polynomial ℕ), (∀ j, Finite (M.tm.Γ j)) ∧
      ∀ d p R w x, Int.natAbs x < 2^w →
      ∃ z : ℤ, Prints M (code (request d p R x)) (code z) (P.eval (w+d+p+R)) ∧
        (valid R (dyad d x) → |dyad (p+1) z - f (dyad d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
        (¬ valid R (dyad d x) → z = 0) := by sorry

theorem sqrt_machine : Computes Real.sqrt (fun _ x => 0 ≤ x) := by sorry

def arithmetic (z : ℤ × ℤ) : ℤ × ℤ × ℤ := (z.1+z.2,z.1-z.2,z.1*z.2)

theorem fast_arithmetic : Fast arithmetic := by sorry

theorem arithmetic_value (d : ℕ) (x y : ℤ) :
    dyad d (arithmetic (x,y)).1 = dyad d x + dyad d y ∧
    dyad d (arithmetic (x,y)).2.1 = dyad d x - dyad d y ∧
    dyad (2*d) (arithmetic (x,y)).2.2 = dyad d x * dyad d y := by sorry

def quotient (p : ℕ) (x y : ℤ) : ℤ := quantize p ((x:ℝ)/y)

theorem fast_quotient :
    Fast (fun a : Ix × ℤ × ℤ => quotient a.1.val a.2.1 a.2.2) := by sorry

theorem quotient_value (d p : ℕ) (x y : ℤ) :
    |dyad (p+1) (quotient p x y) - dyad d x / dyad d y| ≤ ((2:ℝ)^p)⁻¹ ∧
      (y = 0 → quotient p x y = 0) := by sorry

theorem lemma_A_2 :
    Fast arithmetic ∧
    (∀ d x y, dyad d (arithmetic (x,y)).1 = dyad d x + dyad d y ∧
      dyad d (arithmetic (x,y)).2.1 = dyad d x - dyad d y ∧
      dyad (2*d) (arithmetic (x,y)).2.2 = dyad d x * dyad d y) ∧
    Fast (fun a : Ix × ℤ × ℤ => quotient a.1.val a.2.1 a.2.2) ∧
    (∀ d p x y, |dyad (p+1) (quotient p x y) - dyad d x / dyad d y| ≤ ((2:ℝ)^p)⁻¹ ∧
      (y = 0 → quotient p x y = 0)) ∧
    Computes Real.sqrt (fun _ x => 0 ≤ x) ∧
    Computes Real.log (fun _ x => 0 < x) ∧
    Computes Real.exp radius ∧ Computes Real.sin radius ∧
    Computes Real.cos radius ∧ Computes Real.arctan radius := by sorry

end FourierSchur.A2TM

end
end

-- Discrete Gaussian Arithmetic Taylor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rational coefficients of the signed Gaussian cell integral, before normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.DiscreteGaussianArithmetic
open A2TM EffectiveLibraryBits GridGaussian Finset Polynomial

def term (c j : ℕ) (θ : ℝ) : ℝ :=
  (-θ / 2^(2*c))^j / ((j.factorial:ℝ) * (2*j+1:ℕ))

def shape (c : ℕ) (θ : ℝ) : Polynomial ℝ :=
  ∑ j ∈ range (terms (c+4) 0), C (term c j θ) * ((X+1)^(2*j+1) - X^(2*j+1))

theorem shape_eval (c : ℕ) (θ x : ℝ) : (shape c θ).eval x =
    ∑ j ∈ range (terms (c+4) 0), term c j θ * ((x+1)^(2*j+1) - x^(2*j+1)) := by sorry

theorem degree (c : ℕ) (θ : ℝ) : (shape c θ).natDegree < 2*terms (c+4) 0 + 1 := by sorry

end FourierSchur.DiscreteGaussianArithmetic

end
end

-- Query Cut Level Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Fixed rows with alphabet levels and two admissible sizes -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.QueryCutLevelRows
open Finset PrefixCoordinates
open QueryCapacity (Rect Wire)
open QueryCutTemplate (Matches)
variable {k d : ℕ}

abbrev Strip (k d : ℕ) := Rect (Sites k) (Fin d) × Finset (Fin d)

def Cuts (xs : List (Strip k d)) : Prop :=
  QuerySegmentsStatic.Regular Prod.fst xs ∧
  (∃ n ≤ Nat.clog 2 d, QueryCutLevel.Level n xs) ∧
  ∃ (B : Finset ℕ) (ys : List (Wire (Sites k) (Fin d))), B.card ≤ 2 ∧
    List.Forall₂ (Matches Prod.fst 0) xs ys ∧ QueryCut.Batch Prod.fst 0 univ univ B ys

theorem Cuts.sizes {xs : List (Strip k d)} (hx : Cuts xs) :
    ∃ B : Finset ℕ, B.card ≤ 2 ∧ ∀ x ∈ xs, x.1.I.card ∈ B := by sorry

theorem cut_rows {rows : List (List (Strip k d))}
    {zs : List (List (Wire (Sites k) (Fin d)))} {bs : List (Finset ℕ)}
    (hm : List.Forall₂ (List.Forall₂ (Matches Prod.fst 0)) rows zs)
    (hb : List.Forall₂ (QueryCut.Batch Prod.fst 0 univ univ) bs zs)
    (hs : ∀ b ∈ bs, b.card ≤ 2)
    (hl : ∀ row ∈ rows, ∃ n ≤ Nat.clog 2 d, QueryCutLevel.Level n row) :
    ∀ xs ∈ rows, Cuts xs := by sorry

end FourierSchur.QueryCutLevelRows

end
end

-- Query Key Counts
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Occupancies and positions for the dynamic query records -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.QueryKey
open Finset QueryCapacity QueryCutLevel PrefixCoordinates
open scoped Classical
variable {n d k : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {row : Layer S d} {r : Item S d}
  (e : Fin n ≃ S) (x : Fin n → Fin d) (i : Fin n)

omit [Fintype S] in
theorem reindex_count (A : Finset S) (I : Finset (Fin d)) :
    #{j | e j ∈ A ∧ x j ∈ I} = #{s ∈ A | x (e.symm s) ∈ I} := by sorry

theorem freq_false (hl : Level k row) (hs : Static row) (hr : r ∈ row)
    (hi : Hit e x i r) :
    QueryScan.freq (encode e row k x) i false =
      #{s ∈ r.1.A | x (e.symm s) ∈ r.1.I} := by sorry

theorem freq_true (hl : Level k row) (hs : Static row) (hr : r ∈ row)
    (hi : Hit e x i r) :
    QueryScan.freq (encode e row k x) i true =
      #{s ∈ r.1.B | x (e.symm s) ∈ r.1.I} := by sorry

theorem singleton (hl : Level k row) (hs : Static row)
    (hi : ¬∃ r ∈ row, Hit e x i r) :
    QueryScan.len (encode e row k x) i = 1 := by sorry

theorem encode_same (y : Fin n → Fin d) (hl : Level k row) (hs : Static row)
    (he : ∀ j, ∀ r ∈ row, Hit e x j r ↔ Hit e y j r) :
    encode e row k x = encode e row k y := by sorry

section
variable {m : ℕ} {rs : Layer (Sites m) d} {z : Item (Sites m) d}
  (p : Fin n ≃ Sites m) (u : Sites m → Fin d)

theorem side_count {A : Finset (Sites m)} {a : Bool} (I : Finset (Fin d))
    (ha : ∀ s ∈ A, s.1 = a) :
    #{s ∈ A | (u ∘ p) (p.symm s) ∈ I} = (QueryCapacity.side u a I A).card := by sorry

theorem length_eq (hl : Level k rs) (hs : Static rs) (hr : z ∈ rs)
    (hi : Hit p (u ∘ p) i z) {a b : Bool}
    (ha : ∀ s ∈ z.1.A, s.1 = a) (hb : ∀ s ∈ z.1.B, s.1 = b) :
    QueryScan.len (encode p rs k (u ∘ p)) i = QueryCapacity.occupied u a b z.1 := by sorry

end

end FourierSchur.QueryKey

end
end

-- Rect Encoder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.2. Encoding a rectangle

The reusable Fourier circuit is invoked at most three times. The one-letter
alphabet is handled by direct reversible coding. In every other case the
controlled complement has the same error budget as one Fourier call.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.RectEncoder
open Model NandCompiler RectShift
open GateBounds (narrow)
variable {N d v : ℕ} {g δ : ℝ}

def fee (N d v : ℕ) (δ : ℝ) :=
  RectBudget.static N d v + (if d = 1 then 0 else RectPrecision.fee N d v δ)

theorem raw (he : N = d*v) (hd : 1 ≤ d) (hv : 1 ≤ v)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (f : (narrow Main.data N v).has g (δ/8)) :
    Move (fun q : Label N d v => ket (input q)) (output hd)
      (3*g+↑(fee N d v δ)) δ := by sorry

theorem bound : ∃ C c : ℕ, ∀ {N d v : ℕ} {δ : ℝ}, N = d*v → 1 ≤ d → 1 ≤ v →
    0 < δ → δ ≤ 1 → fee N d v δ ≤ C*N*(Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊+1)^c := by sorry

/-- The operator bound holds simultaneously for all shapes and lengths, and
can be extended by an arbitrary mask register via `masks`. -/
theorem encode : ∃ C c : ℕ, ∀ {N d v : ℕ} {δ g : ℝ}, N = d*v → ∀ hd : 1 ≤ d,
    1 ≤ v → 0 < δ → δ ≤ 1/2 → (narrow Main.data N v).has g (δ/8) →
      Move (fun q : Label N d v => ket (input q)) (output hd)
        (3*g+↑(C*N*(Nat.clog 2 ⌈((N:ℝ)+2)/δ⌉₊+1)^c)) δ := by sorry

end FourierSchur.RectEncoder

namespace FourierSchur.RectEncoder
open Model NandCompiler RectShift
open GateBounds (narrow)

theorem depth {N : ℕ} {A B L : ℝ} (hn : 1 ≤ N) (hN : (N:ℝ) ≤ Real.exp (B*L))
    (hL : 1 ≤ L) (hA : 0 < A) :
    (RectPrecision.depth N (Real.exp (-(A*L))/10) : ℝ) ≤
      8*(Real.log 40 + B + A)*L := by sorry

/-- The exponential-precision and exponential-capacity form of Lemma 5.2. -/
theorem exponential (A B : ℝ) (hA : 0 < A) : ∃ C : ℝ, ∃ c : ℕ,
    ∀ {N d v : ℕ} {L g : ℝ}, N = d*v → ∀ hd : 1 ≤ d, 1 ≤ v →
    1 ≤ L → (N:ℝ) ≤ Real.exp (B*L) →
    (narrow Main.data N v).has g (Real.exp (-(A*L))/80) →
      Move (fun q : Label N d v => ket (input q)) (output hd)
        (3*g+C*N*L^c) (Real.exp (-(A*L))) := by sorry

end FourierSchur.RectEncoder

namespace FourierSchur.RectEncoder
open Model NandCompiler RectShift
variable {N d v : ℕ} {g δ : ℝ}

abbrev WithMask (N d v t : ℕ) :=
  {a : EuclideanSpace ℂ (Bits t × Label N d v) // ‖a‖ = 1}

/-- A single physical circuit works on all entangled masks and valid labels.
The input and both output words retain the active size. -/
theorem normalized (hd : 1 ≤ d) (hδ : 0 ≤ δ)
    (h : Move (fun q : Label N d v => ket (input q)) (output hd) g δ) (t : ℕ) :
    Routed (fun a : WithMask N d v t => ∑ p, a.val p • ket (join p.1 (input p.2)))
      (fun a => ∑ p, a.val p • front p.1 (output hd p.2)) g δ := by sorry

end FourierSchur.RectEncoder

end
end

-- Exterior Power Wire State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coefficients of the actual set-1 alternating register of a single group. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec RectHodge HodgeData Finset
variable {r : ℕ}

def amp (r : ℕ) : Word (r*r) (r+r) → ℂ :=
  fun z => Coset.amp (Stab (copies r)) * signed (copies r) (high r) z

theorem amp_live {z : Word (r*r) (r+r)} (hz : amp r z ≠ 0) :
    ∃ q : Stab (copies r), z = high r ∘ q.val := by sorry

theorem orbit_inj (r : ℕ) :
    Function.Injective (fun q : Stab (copies r) => high r ∘ q.val) := by sorry

theorem amp_at (p : Stab (copies r)) :
    amp r (high r ∘ p.val) = Coset.amp (Stab (copies r)) * sign p.val := by sorry

theorem amp_alt (r : ℕ) : alt (copies r) (amp r) := by sorry

theorem amp_one (r : ℕ) : ∑ z, ‖amp r z‖^2 = 1 := by sorry

theorem synthesize {E : Type} [AddCommMonoid E] [Module ℂ E] (G : Word (r*r) (r+r) → E) :
    ∑ z, amp r z • G z = wedge (copies r) (high r) G := by sorry

end FourierSchur.ExteriorPowerWire

end
end

-- Cut Insert
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The upper cut followed by reinsertion is an isometry. Its weighted
Gram matrix gives the marginal law on every shortened prefix. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
namespace FourierSchur.CutInsert
open HeckeEncoding HeckeSplit AlphabetMask CutRatioDelete CutLaw
open HeckeFactor (U)
open ThresholdProject (chosenMask)
open AlphabetRestriction (lengths)
open Finset
variable {k m n r d : ℕ} {t : ℝ}

open CutRatioUnique

theorem V_iso (ht : 1 < t) (_hd : 0 < d) (k r : ℕ) :
    (V k r d t)ᴴ * V k r d t = 1 := by sorry

set_option maxHeartbeats 800000 in
theorem gram (ht : 1 < t) (_hd : 0 < d) (g : ℕ → ℝ)
    (f : ℕ) (b : Bool) (i : ℕ) (hi : i < d) (p q : Labels k (r+d+1))
    {a : Labels m (r+d)} {e : Bool → Fin m → Fin k} (ha : Deletes (r+d) p a e) :
    ((V k r d t)ᴴ * Matrix.diagonal (fun z : Residual k r (d+1) => (g (output f b z i):ℂ)) * V k r d t) p q =
      if p = q then (expect (t⁻¹^2) d (fun u => g (u i)) r (input (trim f b p) b a) : ℂ)
      else 0 := by sorry

theorem preserves_interlacing (k r d : ℕ) (A : Family r d)
    (hs : ∀ m ≤ k, ∀ a z, A m z a ≠ 0 → Interlaces a z)
    (p : Labels k (r+d+1)) (y : Residual k r (d+1))
    (h : V_of_A k r d A y p ≠ 0) : Interlaces (d := d+1) (r := r) p y := by sorry

theorem support (ht : 1 < t) (p : Labels k (r+d+1)) (y : Residual k r (d+1))
    (h : V k r d t y p ≠ 0) : Interlaces (d := d+1) (r := r) p y := by sorry

end FourierSchur.CutInsert

end
end

-- Append Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.2. Controlled insertion on the successful branch -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.AppendRoute
open BitCircuit NandCompiler Model Control
variable {r d c M : ℕ}

abbrev Pair (M : ℕ) := Reg M × Reg M

/-- The overflow branch is untouched on the entire physical Hilbert space.
The good branch supports arbitrary coherent sums of valid records. -/
theorem controlled (hM : 0 < M) (hd : d ≤ c) (hc : r+c ≤ 2*M) :
    ∃ N, ∃ hx : width (Pair M × Pair M) ≤ N, ∃ hy : width (Pair M) ≤ N,
      N ≤ width (Pair M × Pair M) + fee M ∧ N ≤ width (Pair M) + fee M ∧
      ∃ g : Circuit (N+1), g.length ≤ 22*fee M ∧
        (∀ (ψ : Space (N+1)) (v : Bits 1), v 0 = true →
          split (flat N 1) (run g ψ) v = split (flat N 1) ψ v) ∧
        ∀ (ψ : Space (N+1)) (v : Bits 1), v 0 = false →
        ∀ (J : Type) [Fintype J] (f : J → Entry M r d c) (α : J → ℂ),
          split (flat N 1) ψ v =
            ReachPad hx (∑ j, α j • ket (code (residual M (f j).z, lower M (r+d) (f j).p))) →
          split (flat N 1) (run g ψ) v =
            ReachPad hy (∑ j, α j • ket (code (residual M (f j).y))) := by sorry

end FourierSchur.AppendRoute

end
end

-- Row Recursion Split
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.2, lines 3 and 7. Stable compaction of one word.
The packed input uses 1,...,d for residual letters and d+1,...,d+r for
retained letters, with zero reserved for unused positions. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AppendRoute AlphabetMask BitCircuit NandCompiler RoutingCircuit
variable {M r d k m : ℕ}

def marks (M d : ℕ) (a : Mask k r m) : Reg M :=
  fun i => if h : i.val < k then
    Sum.elim (fun x : Fin r => digit M (d+x.val+1)) (fun _ => 0) (a.val ⟨i.val,h⟩)
  else 0

def spin (r d : ℕ) (x : Fin (r+d)) : ℕ :=
  if x.val < r then d + x.val else x.val - r

theorem spin_lt (x : Fin (r+d)) : spin r d x < r+d := by sorry

def whole (M : ℕ) (a : Mask k r m) (x : Word m d) : Reg M :=
  encoded M (fun i => spin r d (Sum.elim (Fin.castAdd d) (Fin.natAdd r ∘ x) (a.val i)))

def compact (M : ℕ) (x : Word m d) : Reg M := encoded M (fun i => (x i).val)

theorem aligned (a : Mask k r m) (x : Word m d) (hk : k ≤ M) (hd : r+d ≤ 2*M) :
    Aligned (digit M d) (compact M x) (marks M d a) (whole M a x) := by sorry

end FourierSchur.RowRecursionSplit

end
end

-- Init Suffix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Padding each inactive slot with a distinct large letter -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InitSuffix
open Model BitCircuit RoutingCircuit NandCompiler InitLayout InitPacking InitUniform InitArray
open Tableaux (Word)
open FisherParallel (Raw)
open GateBounds (bits)
open SchurFront (field choose_field recordCost)

variable {M d e : ℕ}

abbrev Rows (M e : ℕ) := Data M × (Fin M → Raw (bits e))

def rows (z : Data M) (v : Word M e) : Rows M e :=
  (z,fun i => field (v i))

theorem row_code (z : Data M) (v : Word M e) :
    code (rows z v) = code (z,v) := by sorry

theorem low (q : Sample M d) (i : Fin M) (hi : i.val < q.1.1.val) :
    ((digits q).2 i).val = ((padded q).2 i).val := by sorry

def dataRow (q : Sample M d) := rows (data q.1) (digits q).2
def padRow (q : Sample M d) := rows (data q.1) (padded q).2

theorem forward (M d : ℕ) :
    From (@dataRow M d) padRow (M * recordCost M (bits (d+M))) := by sorry

theorem backward (M d : ℕ) :
    From (@padRow M d) dataRow (M * recordCost M (bits (2^w d))) := by sorry

def cost (M d : ℕ) := 192 * (M * recordCost M (bits (d+M)) +
  M * recordCost M (bits (2^w d))) + 3 * (width (Rows M (2^w d)) + width (Rows M (d+M)))

theorem route (M d : ℕ) :
    Reach (fun q : Sample M d => ket (code (digits q)))
      (fun q => ket (code (padded q))) (cost M d) := by sorry

end FourierSchur.InitSuffix

end
end

-- Init Masks
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. External occupancy bits for both words -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.InitMasks
open Model BitCircuit RoutingCircuit NandCompiler
open GateBounds (bits)
open InitPacking (Out)
open InitFlatten (Output)
open SchurFront (from_const)

variable {M d b : ℕ}

abbrev Layout (M d : ℕ) := Output M d × (Fin M → Bool) × (Fin M → Bool)

def mask (k : Fin (M+1)) (i : Fin M) := decide (i.castSucc < k)

@[simp] theorem mask_iff (k : Fin (M+1)) (i : Fin M) :
    mask k i = true ↔ i.val < k.val := by sorry

def frame (hd : 2 ≤ d) (z : Out M d) : Layout M d :=
  (InitFlatten.frame hd z,mask z.1,mask z.1)

def enc (M d : ℕ) (hd : 2 ≤ d) : Out M d ↪ Bits (width (Layout M d)) :=
  ⟨fun z => code (frame hd z), fun _ _ h =>
    InitFlatten.frame_injective hd (congrArg Prod.fst (Encoding.inj h))⟩

def cost (M : ℕ) := M*(2 + (4*bits (M+1)+5))

theorem forward (M : ℕ) (hd : 2 ≤ d) :
    From (@InitFlatten.frame M d hd) (frame hd) (cost M + cost M) := by sorry

def budget (M d : ℕ) := 192*(cost M + cost M) +
  3*(width (Output M d) + width (Layout M d))

theorem add (M : ℕ) (hd : 2 ≤ d) :
    Reach (fun z => ket (InitFlatten.encoding M d hd z))
      (fun z => ket (enc M d hd z)) (budget M d) := by sorry

theorem charge (hm : 2 ≤ M) (hd : 2 ≤ d) (hb : d+M ≤ 2^b) :
    budget M d ≤ 100000*M*(b+1) := by sorry

end FourierSchur.InitMasks

end
end

-- Tensor Call State
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Occupation amplitudes jointly indexed by H and the saved labels -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.TensorCall
open ShearGatesWords (Block)
open ShearEndJoint (State)
open TensorPad (T)
open TensorAction (compress active)
open SchurFront (VariableInput)
open scoped Classical ShearGatesPhysical Matrix.Norms.L2Operator

abbrev Sample (l a p d : ℕ) := Data l a (Block a p) (ShearGates.Hamiltonian d)

variable {l a p d : ℕ}

def state (ha : 2 ≤ a) (μ : Block a p → ℂ) (x : Block a p → VariableInput l a) :
    State (T l a) a p l :=
  WithLp.toLp 2 fun t => WithLp.toLp 2 fun h =>
    μ h • compress (fits t.val) (active ha t) (block (x h) t.val)

theorem state_apply (ha : 2 ≤ a) (μ : Block a p → ℂ) (x : Block a p → VariableInput l a)
    (t : T l a) (h : Block a p) :
    state ha μ x t h = μ h • compress (fits t.val) (active ha t) (block (x h) t.val) := by sorry

theorem state_promise (ha : 2 ≤ a) (w : Sample l a p d) (t : T l a) (h : Block a p)
    (hn : state ha w.weight w.src t h ≠ 0) : ShearGates.Hamiltonian d h (w.U h) := by sorry

theorem promised_unitary [NeZero a] {h : Block a p} {U : Mat a}
    (hp : ShearGates.Hamiltonian d h U) : U ∈ Matrix.unitaryGroup (Fin a) ℂ := by sorry

end FourierSchur.TensorCall

end
end

-- Tensor Match Tag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. From stable pairs to letter-major occupation registers
The dummy row is discarded only after restriction to the active prefix.
For padded inputs it contains only copies of the zero letter. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.TensorMatch
open Tableaux (Word)
open TensorBundle (row val put)
open TensorPad (T Pairs tag pad)
open TensorAction (tagcount count_apply)
open TensorCall (rows fits)
open ShearEndAction (cutoff)
open Finset
open scoped Classical
variable {k l a : ℕ}

theorem tag_iff (hk : k ≤ l) (r z w : Word k a) :
    tagcount hk r z = tagcount hk r w ↔
      ∃ σ : Coset.Perm k, Coset.move σ r = r ∧ Coset.move σ z = w := by sorry

theorem signal_ext {u v : ↥(cutoff a l)}
    (h : ∀ i j : Fin a, u.val (Sum.inl (i,j)) = v.val (Sum.inl (i,j))) : u = v := by sorry

def data (t : T l a) (μ : Pairs l a) : Word t.val.1.val a :=
  (val ∘ μ.val) ∘ Fin.castLE (fits t.val)

def occupation (ha : 2 ≤ a) (t : T l a) (μ : Pairs l a) : ↥(cutoff a l) :=
  tagcount (fits t.val) (TensorAction.active ha t) (data t μ)

theorem trim (ha : 2 ≤ a) (t : T l a) (y : Word l a) (i j : Fin a) :
    (tagcount (fits t.val) (TensorAction.active ha t) (y ∘ Fin.castLE (fits t.val))).val (Sum.inl (i,j)) =
      TensorRows.count (t.val.1,rows ha t.val,y) j i := by sorry

theorem labels (ha : 2 ≤ a) (t : T l a) (μ : Pairs l a) :
    TensorRows.flat (TensorRows.counts (t.val.1,rows ha t.val,val ∘ μ.val)) =
      TensorShear.label (occupation ha t μ) := by sorry

theorem joint (ha : 2 ≤ a) (t : T l a) (y : Word l a) (i j : Fin a) :
    (tagcount (fits t.val) (TensorAction.active ha t) (y ∘ Fin.castLE (fits t.val))).val (Sum.inl (i,j)) =
      #{b : Fin l | (tag ha t).val b = i.castSucc ∧ y b = j} := by sorry

theorem sorted_tag (ha : 2 ≤ a) (t : T l a) (y : Word l a) :
    row ∘ (Coset.sort (put (tag ha t).val y)).val = (tag ha t).val := by sorry

theorem occupation_sort (ha : 2 ≤ a) (t : T l a) (y : Word l a) :
    occupation ha t (Coset.sort (put (tag ha t).val y)) =
      tagcount (fits t.val) (TensorAction.active ha t) (y ∘ Fin.castLE (fits t.val)) := by sorry

variable [NeZero a]

def pairs (ha : 2 ≤ a) (t : T l a) (z : Word t.val.1.val a) : Pairs l a :=
  Coset.sort (put (tag ha t).val (pad t z))

theorem recover (t : T l a) (z : Word t.val.1.val a) :
    pad t z ∘ Fin.castLE (fits t.val) = z := by sorry

theorem occupation_pairs (ha : 2 ≤ a) (t : T l a) (z : Word t.val.1.val a) :
    occupation ha t (pairs ha t z) = tagcount (fits t.val) (TensorAction.active ha t) z := by sorry

theorem pairs_iff (ha : 2 ≤ a) (t : T l a) (z w : Word t.val.1.val a) :
    pairs ha t z = pairs ha t w ↔
      tagcount (fits t.val) (TensorAction.active ha t) z = tagcount (fits t.val) (TensorAction.active ha t) w := by sorry

theorem pairs_orbit (ha : 2 ≤ a) (t : T l a) (z w : Word t.val.1.val a) :
    pairs ha t z = pairs ha t w ↔
    ∃ σ : Coset.Perm t.val.1.val, Coset.move σ (TensorAction.active ha t) = TensorAction.active ha t ∧
      Coset.move σ z = w := by sorry

end FourierSchur.TensorMatch

end
end

-- Tensor Shear Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.3. The joint occupation encoding as a sum of physical basis states -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.TensorShear
open scoped ShearGatesPhysical
open Model Control NandCompiler BitCircuit
open GridFlagAux (branch branch_at branch_ket)
open FisherParallel (Raw)
open ShearGatesWords (Block)
open ShearEndWires (modes controlWidth)
open ShearEndAction (cutoff)
open ShearEndAggregate ShearEndJoint
open LinearOccupationArray (N B)

variable {a l p κ t b : ℕ} {R : Type}

def inside (κ t b : ℕ) (h : Block a p) (u : ↥(cutoff a l)) :=
  ((((⟨zeros _⟩ : Raw (N (modes a) κ + t)),ShearEndWires.label u.val),h),
    (⟨zeros _⟩ : Raw b))

theorem register_sum (v : State R a p l) (r : R) (κ t : ℕ) :
    register κ t (cutoff a l) (fun _ : Block a p => (1 : ℂ))
      (fun h => ShearEndUnitary.coefs a l (v r h)) =
    ∑ h : Block a p, branch (code h)
      (start κ t (cutoff a l) (ShearEndUnitary.coefs a l (v r h))) := by sorry

theorem start_sum (y : ShearEndUnitary.Occupation a l) (κ t : ℕ) :
    start κ t (cutoff a l) (ShearEndUnitary.coefs a l y) =
    ∑ u : ↥(cutoff a l), y u •
      ket (join (zeros (N (modes a) κ+t)) (code (ShearEndWires.label u.val))) := by sorry

theorem code_join {X Y : Type} [Encoding X] [Encoding Y] (x : X) (y : Y) :
    code (x,y) = join (code x) (code y) := by sorry

theorem expand (v : State R a p l) (r : R) (κ t b : ℕ) :
    ShearEndJoint.encode κ t b v r =
      ∑ h : Block a p, ∑ u : ↥(cutoff a l), v r h u • ket (code (inside κ t b h u)) := by sorry

end FourierSchur.TensorShear

/-! # Lemma 3.3. Clean two-way wiring around the shear simulator -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical
namespace FourierSchur.TensorShear
open scoped ShearGatesPhysical
open Model Control NandCompiler BitCircuit RoutingCircuit
open FisherParallel (Raw)
open ShearGatesWords (Block)
open ShearEndWires (modes)
open ShearEndAction (cutoff)
open ShearEndAggregate (widthAll)
open ShearEndJoint (State)
open TensorCall (Header header)
open TensorPad (T)
open LinearOccupationArray (N)

variable {a p l κ t b : ℕ} [NeZero l]

abbrev Index (l a p : ℕ) := Block a p × T l a × ↥(cutoff a l)

def start (x : Index l a p) := (x.1, header x.2.1.val,label x.2.2)

def finish (κ t b : ℕ) (x : Index l a p) :=
  (header x.2.1.val,inside κ t b x.1 x.2.2)

theorem send (κ t b : ℕ)
    (hf : From (label (a:=a) (l:=l)) (fun u => ShearEndWires.label u.val) (fee a)) :
    From (start (l:=l) (a:=a) (p:=p)) (finish κ t b) (fee a+4) := by sorry

theorem receive (κ t b : ℕ)
    (hg : From (fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val) (label (a:=a) (l:=l)) (fee a)) :
    From (finish (l:=l) (a:=a) (p:=p) κ t b) start (fee a) := by sorry

def charge (l a p κ t b : ℕ) :=
  192*((fee a+4)+fee a)+3*(widthOut l a p+(width (Header l)+(widthAll a p κ t+b)))

theorem wire (κ t b : ℕ)
    (hf : From (label (a:=a) (l:=l)) (fun u => ShearEndWires.label u.val) (fee a))
    (hg : From (fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val) (label (a:=a) (l:=l)) (fee a)) :
    Reach (fun i : Index l a p => ket (code (start i)))
      (fun i => ket (code (finish κ t b i))) (charge l a p κ t b) := by sorry

theorem embed_expand (v : State (T l a) a p l) (κ t b : ℕ) :
    embed (ShearEndJoint.encode κ t b v) =
      ∑ h : Block a p, ∑ r : T l a, ∑ u : ↥(cutoff a l),
        v r h u • ket (code (finish κ t b (h,r,u))) := by sorry

theorem route (κ t b : ℕ)
    (hf : From (label (a:=a) (l:=l)) (fun u => ShearEndWires.label u.val) (fee a))
    (hg : From (fun u : ↥(ShearEndAction.cutoff a l) => ShearEndWires.label u.val) (label (a:=a) (l:=l)) (fee a)) :
    Reach (fun v : State (T l a) a p l => encode v)
      (fun v => embed (ShearEndJoint.encode κ t b v)) (charge l a p κ t b) := by sorry

end FourierSchur.TensorShear

/-! # Lemma 3.3. The full charge for the two register changes and the controlled shear -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace FourierSchur.TensorShear
open BitCircuit
open ShearGatesBudget (parameter)
open ShearEndBudget (bound labels_bits)
open ShearEndWires (modes controlWidth)
open ShearEndAggregate (widthAll)
open TensorCall (Header)
open LinearOccupationSort (bits)
open LinearOccupationParallel (Labels)

variable {l a p κ t b : ℕ} {K τ : ℝ}

theorem header_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (p κ : ℕ) :
    width (Header l) ≤ 10*a^2*parameter a p κ := by sorry

theorem labels_bound (a p κ : ℕ) :
    width (Labels (a*a)) ≤ 2*a^2*parameter a p κ ∧
      fee a ≤ 12*a^2*parameter a p κ := by sorry

theorem charge_bound (ha : 2 ≤ a) (hl : l ≤ a^2) :
    charge l a p κ t b ≤ 6000*a^2*parameter a p κ + 6*(widthAll a p κ t+b) := by sorry

theorem gate_bound (ha : 2 ≤ a) (hl : l ≤ a^2) (hτ : Rank.omega < τ)
    (hw : ((widthAll a p κ t+b : ℕ):ℝ) ≤ bound K τ a p κ) :
    (charge l a p κ t b : ℝ) + bound K τ a p κ + (charge l a p κ t b : ℝ)
      ≤ bound (12000 + 13*K) τ a p κ := by sorry

end FourierSchur.TensorShear

end
end

-- Interaction Layer Price Orient
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every orientation uses the same paid circuit up to conjugation
and reversal. Repeating a query repeats its complete transcript. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.InteractionLayerPrice
open PrefixCoordinates QueryPhysical QueryPulse Model
open PhaseLogCalls PhaseLogRetained QuerySegmentsFlags
open QuerySegmentsConjugate (bar clean_bar run_bar bar_sub bar_norm bar_twice)
variable {k d n m B F : ℕ} {X J : Type} {δ H : ℝ} {lib : QueryPhysical.Library}

theorem pad_bar (hm : n ≤ m) (v : Space n) :
    ReachPad hm (bar v) = bar (ReachPad hm v) := by sorry

theorem Paid.conjugated {u : X → Space n} {v : X → Space m} (h : Paid lib u v B F H δ) :
    Paid lib (fun x => bar (u x)) (fun x => bar (v x)) B F H δ := by sorry

variable [Fintype J] (P : PiLp 2 (fun _ : J => U k d) →ₗᵢ[ℂ] Model.Space n)

theorem mirrored_io (hP : RealEncoding P) (b : Bool) (x y : X → J → U k d)
    (h : Paid lib (fun i => pack P (fun j => mirror b (x i j)))
      (fun i => pack P (fun j => mirror b (y i j))) B F H δ) :
    Paid lib (fun i => pack P (x i)) (fun i => pack P (y i)) B F H δ := by sorry

theorem oriented (hP : RealEncoding P) (c b : Bool) (q : J → Query)
    (hc : ∀ j, (q j).conjugate = c) (hb : ∀ j, (q j).inverse = b)
    (S : ℝ → Mat k d) (hs : ∀ j, S (q j).parameter ∈ unitary (Mat k d))
    (v : X → J → U k d)
    (h : Paid lib (fun x => pack P (fun j => start (q j) S (v x j)))
      (fun x => pack P (fun j => op k d (S (q j).parameter)
        (start (q j) S (v x j)))) B F H δ) :
    Paid lib (fun x => pack P (v x))
      (fun x => pack P (fun j => op k d (PhaseLogCalls.gate S (q j)) (v x j))) B F H δ := by sorry

theorem program (h : J → ℝ) (S : ℝ → Mat k d) (hP : RealEncoding P) (l : List Query)
    (hs : ∀ q ∈ l, ∀ j, S (branch h q j).parameter ∈ unitary (Mat k d))
    {domain : Query → (X → J → U k d) → Prop}
    (hc : ∀ q ∈ l, ∀ v, domain q v →
      Paid lib (fun x => pack P (v x)) (fun x => pack P (fun j =>
        op k d (S (branch h q j).parameter) (v x j))) B F H δ)
    (v : X → J → U k d) (hr : Ready h S domain l v) :
    Paid lib (fun x => pack P (v x))
      (fun x => pack P (fun j => op k d (PhaseLogCalls.run S (l.map (scale (-(h j))))) (v x j)))
      (l.length * B) (l.length * F) H (l.length * δ) := by sorry

end FourierSchur.InteractionLayerPrice

end
end

-- Interaction Layer Layout Slots
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Extend an addressed sublist of pulses to all occurrences of a
rectangular bank. Live pulses may act on different wires and on entangled
states. All other occurrences share a single clean physical register. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerLayout
open Model Control QueryPhysical QueryCapacity BitCircuit ShuffleLift
open GridFlagAux (turn)
open NandCompiler (zeros ket)
variable {p K j D n a M r : ℕ} {X : Type} {q l : List (ℕ × ℕ)}
  {x y : X → Space n} {sizes : Finset ℕ}

theorem split_tail (u : Space n) (s : Bits n) (a : ℕ) :
    split (turn (flat n a)) (clean n a u) s = u s • ket (zeros a) := by sorry

theorem step_pad (h : Step p K j D x y) (hsize : n ≤ a) :
    Step p K j D (fun i => ReachPad hsize (x i)) (fun i => ReachPad hsize (y i)) := by sorry

theorem step_idle (p K D : ℕ) (hj : 0 < j) (x : X → Space n)
    (hsize : wiresCount p K j ≤ a) :
    Step p K j D (fun i => clean n a (x i)) (fun i => clean n a (x i)) := by sorry

theorem wire_count (p K j : ℕ) :
    wiresCount p K j = 2*p+4 + (1+(K+K)) + (K+K)*Nat.clog 2 j := by sorry

theorem wires_le (p : ℕ) (hk : K ≤ M) (hj : j ≤ r) :
    wiresCount p K j ≤ wiresCount p M r := by sorry

theorem pad_schedule (h : Schedule p D q x y) (hs : q.Sublist l)
    (hh : Suitable M r l) :
    Schedule p D l (fun i => clean n (wiresCount p M r) (x i))
      (fun i => clean n (wiresCount p M r) (y i)) := by sorry

theorem active_slots (h : Schedule p D q x y) (hs : q.Sublist (requests M sizes))
    (hM : 0 < M) (hj : ∀ j ∈ sizes, 0 < j ∧ j ≤ r) :
    Schedule p D (requests M sizes) (fun i => clean n (wiresCount p M r) (x i))
      (fun i => clean n (wiresCount p M r) (y i)) := by sorry

theorem single_slot (h : Step p K j D x y) (hk : K ∈ buckets M) (hj : j ∈ sizes)
    (hM : 0 < M) (hh : ∀ j ∈ sizes, 0 < j ∧ j ≤ r) :
    Schedule p D (requests M sizes) (fun i => clean n (wiresCount p M r) (x i))
      (fun i => clean n (wiresCount p M r) (y i)) := by sorry

end FourierSchur.InteractionLayerLayout

end
end

-- Query Segments Tables
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Digital time tables, clean input/output, and the ancilla-inclusive pulse bill -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.QuerySegmentsBank
open QueryPulse QuerySegments QueryPhysical Model Duhamel ElementaryFixed

variable {J X E U : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] {q k n p M r D b f : ℕ}
    {Y : Fin q → End E} (F : Flow Y) (e : E →ₗᵢ[ℂ] U)
    (P : PiLp 2 (fun _ : J => U) →ₗᵢ[ℂ] Space n)

def input (v : J → E) := pack P (fun j => e (v j))

theorem input_norm (v : J → E) : ‖input e P v‖ = Real.sqrt (square v) := by sorry

theorem input_eq (v w : J → E) (hh : ∀ j, ‖v j‖ = ‖w j‖) :
    ‖input e P v‖ = ‖input e P w‖ := by sorry

def Fits (X : Type) (p M r D b f : ℕ) (z : J → RegisterWord q k) : Prop :=
  ∀ (i : Fin q) (t : J → W k), Tables z i t → (∀ j, |val (t j)| ≤ 1) →
    ∀ v : X → J → E, (∀ x, ‖input e P (v x)‖ ≤ 1) →
      Layout p M r D b f (fun x => input e P (v x))
        (fun x => input e P (fun j => F.P i (val (t j)) (v x j)))

theorem fits_trace (l : List (Fin q)) (z : J → RegisterWord q k)
    (hs : ∀ j, (z j).map Prod.fst = l) (ha : ∀ j, ∀ a ∈ z j, |val a.2| ≤ 1)
    (ht : Fits F e P X p M r D b f z) (v : X → J → E)
    (hv : ∀ x, ‖input e P (v x)‖ ≤ 1) : Trace F p M r D b f (input e P) l.length z v := by sorry

end FourierSchur.QuerySegmentsBank

end
end

-- Schur Direct
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1, fixed-length circuit and its adjoint, in the encoding of 1.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurDirect
open Model GateBounds SchurReduction

theorem fixed_length :
    ∃ c : ℕ, ∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ d → 0 < ε → ε ≤ 1/10 →
      ∀ g : ℝ, (short Main.data n d).has g (ε/3) →
      (schur Main.data n d).both
        (g+n*(bits d:ℝ)*Real.log (2*n/ε)^c) ε := by sorry

end FourierSchur.SchurDirect

end
end

-- Small Layer Tests
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Use the two physical predicates in the reflections at any common
width, so that the workspace of the induction circuit is checked as well. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace FourierSchur.SmallLayer
open BitCircuit Model NandCompiler SmallReflection SmallBatch Control
open SmallCycleControl (Digit bits registers off wires)
open SmallValid (label Label)
open GridFlagAux
open scoped Classical
variable {k n : ℕ}

def pathRoom (k : ℕ) := 4000000000 * (k + SmallValid.blocks k)
def pathCost (k : ℕ) := 2000000000000 * SmallValid.blocks k ^ 2 * (k + SmallValid.blocks k)

theorem label_circuit (hk : 0 < k) :
    Realizes (isWord (code ∘ (label (k:=k)))) (pathRoom k) (pathCost k) := by sorry

def firstRoom (k n : ℕ) := room (room (digitRoom k) (pathRoom k)) (16*(2*n+2))
def firstCost (k n : ℕ) := price (price (digitPrice k) (pathCost k)) (192*(2*n+2)+1)
def goalRoom (k n : ℕ) :=
  room (room (16*(2*registers k+2)) (pathRoom (k+1))) (16*(2*n+2))
def goalCost (k n : ℕ) :=
  price (price (192*(2*registers k+2)+1) (pathCost (k+1))) (192*(2*n+2)+1)

theorem first_test (hk : 0 < k) (h : before k ≤ n) :
    Realizes (isWord (extend h ∘ pair)) (firstRoom k n) (firstCost k n) := by sorry

theorem goal_test (h : wires k ≤ n) :
    Realizes (isWord (extend h ∘ destination)) (goalRoom k n) (goalCost k n) := by sorry

end FourierSchur.SmallLayer

end
end

-- Small Rows Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Realize the mathematical book directly from the wires carrying
the path. Each intermediate array is returned to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
noncomputable section
namespace FourierSchur.SmallRows
open SmallCornersBits BitCircuit RoutingCircuit RoutingRecord SparseLookup
open LabelConversion (digits Index)
open SmallBatch (Realizes of_cost)
open scoped Classical
variable {k : ℕ}

def clipPrice (k : ℕ) := digits k * (4*digits k+8)
def unpackPrice (k : ℕ) := (2+(4*digits k+5)) + (clipPrice k+clipPrice k)
def renderPrice (k : ℕ) := cap k * unpackPrice k + cap k * unpackPrice k

theorem get_word (k : ℕ) (a : Fin 4) (j : Fin (cap k)) :
    HasCost (fun v : Bundle k => v a j) 0 := by sorry

theorem unpack_cost (b : Bool) (i : Fin (cap k)) :
    HasCost (fun v : Bundle k => unpack v b i) (unpackPrice k) := by sorry

theorem render_cost (k : ℕ) : HasCost (@render k) (renderPrice k) := by sorry

def diagramRoom (k : ℕ) := width (Profile k) +
  (rowRoom k + (width (Bundle k) + (fieldRoom k + 16*renderPrice k)))

def diagramPrice (k : ℕ) := 2*rowPrice k +
  (2*(4*(fieldPrice k + width (Arr (digits k) (cap k)))) +
    (192*renderPrice k + width (SmallCornersBits.Data k)))

theorem diagram_circuit (hk : 0 < k) :
    Realizes (diagram hk) (diagramRoom k) (diagramPrice k) := by sorry

end FourierSchur.SmallRows

end
end

-- TM Real
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Passing from the single generator to every real tolerance in Lemma A.6 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TMReal
open Model Generation Library EffectiveLibrary Computability

theorem uniform_synthesis {G : Alphabet} (hG : Good G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ι : Type) (params : Encoding ι Bool) (width : ι → ℕ)
      (C : ∀ i, Circuit (width i)), Generation.Uniform params width C →
    ∃ D : ∀ t : ι × ℕ, Circuit (width t.1+1),
      Generation.Uniform (requests params) (fun t => width t.1+1) D ∧
      ∀ i (ε : ℝ), 0 < ε → ε < 1/2 →
      ∃ r : ℕ, Allowed G (D (i,r)) ∧ (C i).length ≤ (D (i,r)).length ∧
        ((D (i,r)).length:ℝ) ≤ K * (C i).length * Real.log (((C i).length:ℝ) / ε)^26 ∧
        Implements (D (i,r)) (clean _ 1) ((clean _ 1).comp (run (C i)).toLinearIsometry) ε := by sorry

end FourierSchur.TMReal

end
end

-- Small Erase TM Real
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Numerical subroutines for the erasure gate printer

The precision is a unary counter built on the same finite-alphabet TM2
input as the gate parameters. Intermediate rational approximants are
printed as signed integer pairs. Only the final rounding fixes the
denominator at the one required by Definition 2.1.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallEraseTM
open EffectiveLibraryBits A2TM
variable {α : Type} [Data α] {f g : α → ℝ} {p m d : α → ℕ}

def err (p : ℕ) : ℝ := ((2:ℝ)^p)⁻¹

theorem err_one (p : ℕ) : err p ≤ 1 := by sorry

theorem err_add (p : ℕ) : err (p+1) + err (p+1) = err p := by sorry

theorem err_double (p : ℕ) : err (p*2) = err p ^ 2 := by sorry

/-- The exact rational returned for a given counter is allowed to depend
on that counter. The underlying real function is fixed. -/
def Printable (f : α → ℝ) : Prop :=
  ∀ {p : α → ℕ}, Small p → ∃ y : α → ℝ, Exact y ∧ ∀ i, |y i - f i| ≤ err (p i)

theorem printable_exact (h : Exact f) : Printable f := by sorry

theorem Printable.dyadic (hf : Printable f) (hp : Small p) :
    ∃ z : α → ℤ, Fast z ∧ ∀ i, |dyad (p i+1) (z i) - f i| ≤ err (p i) := by sorry

theorem Printable.sub (hf : Printable f) (hg : Printable g) :
    Printable (fun i => f i - g i) := by sorry

theorem Printable.divide (hf : Printable f) (hg : Exact g) (h : ∀ i, 1 ≤ g i) :
    Printable (fun i => f i / g i) := by sorry

theorem product_error {x y u v B e : ℝ} (hb : 1 ≤ B) (he : e ≤ 1)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hu : |u-x| ≤ e) (hv : |v-y| ≤ e) :
    |u*v-x*y| ≤ 4*B*e := by sorry

theorem Printable.mul (hf : Printable f) (hg : Printable g) (hm : Small m)
    (h : ∀ i, |f i| ≤ 2^m i) (k : ∀ i, |g i| ≤ 2^m i) :
    Printable (fun i => f i * g i) := by sorry

theorem sqrt_difference {x y t : ℝ} (ht : 0 ≤ t) (hxy : x-y ≤ t^2) :
    Real.sqrt x - Real.sqrt y ≤ t := by sorry

theorem Printable.sqrt (hf : Printable f) : Printable (fun i => Real.sqrt (f i)) := by sorry

theorem fast_call {F : Request → ℤ} (hF : Fast F) (hd : Small d) (hp : Small p)
    (R : ℕ) {z : α → ℤ} (hz : Fast z) :
    Fast (fun i => F (request (d i) (p i) R (z i))) := by sorry

theorem printable_pi : Printable (fun _ : α => Real.pi) := by sorry

theorem Printable.sine (hf : Printable f) (hb : ∀ i, |f i| ≤ 4) :
    Printable (fun i => Real.sin (f i)) := by sorry

theorem Printable.numerators (hf : Printable f) (hp : Small p) :
    ∃ z : α → ℤ, Fast z ∧ ∀ i, Model.Generation.AccurateReal (f i) (z i) (p i) := by sorry

end FourierSchur.SmallEraseTM

end
end

-- Query Segments Ancestry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Ancestry of the occupied site blocks in the alphabet schedule -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QuerySegmentsAncestry
open Finset TwistTree QueryCutLevel
open QueryCutTemplate (Matches)
open QueryCapacity (Rect Wire InBox agenda plan)
open QueryCut (Fixed Solid Arms Aligned Batch)
open HilbertConnection MixedConnection
variable {S : Type} [DecidableEq S] {k d n m : ℕ}
  {s : Site S} {A B C D : Finset S}

/-- A child block at a prescribed depth of the site tree. -/
def At : Site S → ℕ → Finset S → Prop
  | .empty, _, _ | .leaf _, _, _ => False
  | .node l r, 0, x => x = l.support ∨ x = r.support
  | .node l r, n+1, x => At l n x ∨ At r n x

theorem support (ha : At s n A) : A ⊆ s.support := by sorry

def Refines (A B : Finset S) := Disjoint A B ∨ B ⊆ A

theorem nesting (hs : s.Valid) (ha : At s n A) (hb : At s m B) (hn : n ≤ m) :
    Refines A B := by sorry

def Covers (g z : Entry S d) :=
  ∀ A, (A = g.1.A ∨ A = g.1.B) → ∀ B, (B = z.1.A ∨ B = z.1.B) → Refines A B

def Later (rows : List (Row S d)) :=
  rows.Pairwise (fun xs ys => ∀ g ∈ xs, ∀ z ∈ ys, Covers g z)

def Path (s : Site S) (n : ℕ) (g : Entry S d) :=
  At s n g.1.A ∧ At s n g.1.B

theorem chronological {rows : List (Row S d)} (hs : s.Valid)
    (hpath : ∀ i (hi : i < rows.length), ∀ g ∈ rows[i], Path s (i / k) g) : Later rows := by sorry

variable [Fintype S] {o : S → Bool} {I : Finset (Fin d)}
  {Q : Rule S (Fin d)} {P : Rect S (Fin d) → Prop}
  {bs : List (Finset ℕ)} {X : ℝ → Op (Space S (Fin d))}

theorem attach (hx : Track Q P o A I n bs X) :
    Track (fun i xs => Q i xs ∧ ∀ g ∈ xs, P g.1) (fun _ => True) o A I n bs X := by sorry

end FourierSchur.QuerySegmentsAncestry

end
end

-- Query Capacity Pack Level
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Actual alphabet layers and the packed pulse interface -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.QueryCapacityPack
open BitCircuit RoutingCircuit Model NandCompiler QueryPhysical
variable {n d k t M : ℕ} {S : Type} [Fintype S] [DecidableEq S]
  {X I : Type} [Fintype I]

def layerFee (n d : ℕ) := n * (300000000000000*(QueryKey.size n d)^3)

theorem layer_bound (hn : 0 < n) (d : ℕ) :
    fee n d (QueryKey.keyBits n d) (n * (100*(QueryKey.size n d)^3)) ≤ layerFee n d := by sorry

def state (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) (x : X) :=
  ∑ i, β x i • ket (join (time x i) (code (u x i)))

def layer (e : Fin n ≃ S) (r : QueryKey.Layer S d) (k : ℕ)
    (time : X → I → Bits t) (u : X → I → Seq n d) (x : X) (i : I) :=
  records (QueryKey.encode e r k) (time x i) (u x i)

section
open QueryKey QueryCutLevel PrefixCoordinates
variable {rs : Layer (Sites M) d} (p : Fin (2*M) ≃ Sites M) (u : Sites M → Fin d)

theorem occupied_bound (hl : Level k rs) (hs : Static rs)
    (h : ∀ z ∈ rs, ∃ a b : Bool, (∀ s ∈ z.1.A, s.1 = a) ∧ (∀ s ∈ z.1.B, s.1 = b))
    (i : Fin (2*M)) : QueryScan.len (encode p rs k (u ∘ p)) i ≤ M := by sorry

theorem live_bucket (hl : Level k rs) (hs : Static rs) (τ : Bits t) (i : Fin (2*M))
    {z : Item (Sites M) d} (hz : z ∈ rs) (hi : Hit p (u ∘ p) i z)
    {a b : Bool} (ha : ∀ s ∈ z.1.A, s.1 = a) (hb : ∀ s ∈ z.1.B, s.1 = b) :
    let K := QueryCapacity.cap M (QueryCapacity.occupied u a b z.1)
    K ∈ QueryCapacity.buckets M ∧ QueryScan.pair (encode p rs k (u ∘ p)) i ∈
      QueryCapacity.bucket M (records (encode p rs k) τ (u ∘ p)).2.1.len K := by sorry

end

theorem layer_reach (e : Fin n ≃ S) (r : QueryKey.Layer S d) (hn : 0 < n) (hd : 0 < d)
    (hk : k ≤ Nat.clog 2 d) (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (state time u β) (packedState (layer e r k time u) β) (layerFee n d) := by sorry

theorem sorted_reach (e : Fin n ≃ S) (r : QueryKey.Layer S d) (hn : 0 < n) (hd : 0 < d)
    (hk : k ≤ Nat.clog 2 d) (time : X → I → Bits t) (u : X → I → Seq n d) (β : X → I → ℂ) :
    Reach (state time u β) (sortedState (layer e r k time u) β)
      (layerFee n d + routeFee n (bits (Nat.clog 2 d))) := by sorry

theorem pulse_layout {p a D : ℕ} (e : Fin (2*M) ≃ S) (r : QueryKey.Layer S d)
    (hM : 0 < M) (hd : 0 < d) (hk : k ≤ Nat.clog 2 d)
    (time : X → I → Bits t) (u v : X → I → Seq (2*M) d) (β γ : X → I → ℂ)
    {sizes : Finset ℕ} (hs : sizes.card ≤ 2) (ha : ∀ j ∈ sizes, 0 < j ∧ j ≤ a)
    (h : Schedule p D (QueryCapacity.requests M sizes)
      (sortedState (layer e r k time u) β) (sortedState (layer e r k time v) γ)) :
    QuerySegmentsBank.Layout p M a D (bits (Nat.clog 2 d)) (layerFee (2*M) d)
      (state time u β) (state time v γ) := by sorry

end FourierSchur.QueryCapacityPack

end
end

-- Exterior Power Moment High
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Vacuum boundary conditions for the actual array of normalized physical
alternating tensors, before any occupation-basis identification. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Tableaux RectSpec ExteriorPowerWire Finset
open scoped Classical
variable {r : ℕ}

def filled (r : ℕ) : Finset (Fin (r+r)) := univ.image (Fin.natAdd r)

theorem high_live {x : Word (r*r) (r+r)} (h : amp r x ≠ 0) (p : Fin (r*r)) :
    x p ∈ filled r := by sorry

theorem high_range {x : Word (r*r) (r+r)} (h : ∀ p, x p ∈ filled r) :
    ∃ y : Word (r*r) r, x = Fin.natAdd r ∘ y := by sorry

theorem block_empty {j : Fin (r+r)} (h : j ∉ filled r) (i : Fin (r+r))
    (x : Word (r*r) (r+r)) : ExteriorPowerWire.total i j (amp r) x = 0 := by sorry

theorem block_filled {i : Fin (r+r)} (hi : i ∈ filled r) (j : Fin (r+r))
    (x : Word (r*r) (r+r)) :
    ExteriorPowerWire.total i j (amp r) x = if i = j then (r : ℂ) * amp r x else 0 := by sorry

end FourierSchur.ExteriorPowerMoment.Physical

end

/-! Physical auxiliary arrays and the normalized sum of their transposed
matrix units. The mode g packages both the array label and group index. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Tableaux ExteriorPowerWire Finset HilbertConnection
open scoped Classical
abbrev Sites (G : Type) (r : ℕ) := G × Fin (r*r)
abbrev Basis (G : Type) (r : ℕ) := Sites G r → Fin (r+r)
abbrev H (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) :=
  MixedConnection.Space (Sites G r) (Fin (r+r))

variable {G : Type} [Fintype G] [DecidableEq G] {r : ℕ}

def ψ (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) : H G r :=
  WithLp.toLp 2 fun x => ∏ g, amp r (fun p => x (g,p))

theorem ψ_apply (x : Basis G r) :
    ψ G r x = ∏ g, amp r (fun p => x (g,p)) := by sorry

theorem ψ_norm (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) : ‖ψ G r‖ ^ 2 = 1 := by sorry

def rest (x : Basis G r) (g : G) : ℂ :=
  ∏ h ∈ univ.erase g, amp r (fun p => x (h,p))

theorem ψ_split (x : Basis G r) (g : G) :
    ψ G r x = amp r (fun p => x (g,p)) * rest x g := by sorry

theorem ψ_update (x : Basis G r) (g : G) (p : Fin (r*r)) (j : Fin (r+r)) :
    ψ G r (Function.update x (g,p) j) =
      amp r (Function.update (fun q => x (g,q)) p j) * rest x g := by sorry

def row (r : ℕ) (g : G) : Finset (Sites G r) := univ.image fun p => (g,p)

def B (r : ℕ) (g : G) (i j : Fin (r+r)) : Op (H G r) :=
  MixedConnection.block (fun _ => false) (row r g) i j

theorem B_apply (g : G) (i j : Fin (r+r)) (x : Basis G r) :
    B r g i j (ψ G r) x = ExteriorPowerWire.total i j (amp r) (fun p => x (g,p)) * rest x g := by sorry

theorem B_star (g : G) (i j : Fin (r+r)) :
    star (B r g i j) = B r g j i := by sorry

theorem B_empty (g : G) (i : Fin (r+r)) {j : Fin (r+r)} (hj : j ∉ filled r) :
    B r g i j (ψ G r) = 0 := by sorry

theorem B_filled (g : G) {i : Fin (r+r)} (hi : i ∈ filled r) (j : Fin (r+r)) :
    B r g i j (ψ G r) = if i = j then (r : ℂ) • ψ G r else 0 := by sorry

def C (r : ℕ) (g : G) (i j : Fin (r+r)) : Op (H G r) := (r : ℂ)⁻¹ • B r g j i

theorem C_star (g : G) (i j : Fin (r+r)) :
    star (C r g i j) = C r g j i := by sorry

theorem C_empty (g : G) {i : Fin (r+r)} (hi : i ∉ filled r) (j : Fin (r+r)) :
    C r g i j (ψ G r) = 0 := by sorry

theorem C_filled (hr : 0 < r) (g : G) {i : Fin (r+r)} (hi : i ∈ filled r) (j : Fin (r+r)) :
    C r g j i (ψ G r) = if i = j then ψ G r else 0 := by sorry

theorem B_lie (g h : G) (u v a b : Fin (r+r)) :
    B r g v u * B r h b a - B r h b a * B r g v u =
      (if g = h ∧ u = b then B r h v a else 0) -
        (if g = h ∧ a = v then B r h b u else 0) := by sorry

theorem C_lie (g h : G) (u v a b : Fin (r+r)) :
    C r g u v * C r h a b - C r h a b * C r g u v =
      (r : ℂ)⁻¹ • ((if g = h ∧ u = b then C r h a v else 0) -
        (if g = h ∧ a = v then C r h u b else 0)) := by sorry

end FourierSchur.ExteriorPowerMoment.Physical

end

/-! I.1, ordered moments of the actual alternating input on r² physical
sites per array and group. The indicator extracts the matching of both
set bits and positions and the equality of the array/group names. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Tableaux ExteriorPowerWire Finset HilbertConnection HaarOrder
open scoped Classical
variable {G : Type} [Fintype G] [DecidableEq G] {r : ℕ}

theorem C_left (hr : 0 < r) (g : G) (u v : Fin (r+r)) (h : v ∉ filled r ∨ u ∈ filled r)
    (z : H G r) : inner ℂ (ψ G r) (C r g u v z) =
      if u = v ∧ v ∈ filled r then inner ℂ (ψ G r) z else 0 := by sorry

def model (G : Type) [Fintype G] [DecidableEq G] (hr : 0 < r) :
    Model G (Op (H G r)) r (filled r) where
  op := C r
  ev := {
    toFun := fun A => inner ℂ (ψ G r) (A (ψ G r))
    map_add' := by intros; simp [inner_add_right]
    map_smul' := by intros; simp [inner_smul_right] }
  unit := by
    change inner ℂ (ψ G r) (ψ G r) = 1
    rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,ψ_norm,RCLike.ofReal_one]
  bracket := C_lie
  left := fun g u v h B => C_left hr g u v h (B (ψ G r))
  right := by
    intro g u v h B
    change inner ℂ (ψ G r) (B (C r g u v (ψ G r))) = 0
    rw [C_empty g h,map_zero,inner_zero_right]

def endpoint (b : Bool) (x : Fin r) : Fin (r+r) :=
  if b then Fin.natAdd r x else Fin.castAdd r x

theorem endpoint_eq (a b : Bool) (x y : Fin r) :
    endpoint a x = endpoint b y ↔ a = b ∧ x = y := by sorry

theorem endpoint_mem (a : Bool) (x : Fin r) :
    endpoint a x ∈ filled r ↔ a = true := by sorry

theorem occupancy {v : ℕ} (a : Fin v → Bool) (x : Fin v → Fin r) :
    occ (filled r) (fun i => endpoint (a i) (x i)) = a := by sorry

theorem physical_moment (G : Type) [Fintype G] [DecidableEq G] (hr : 0 < r)
    (v : ℕ) (a b : Fin v → Bool) :
    ∃ n, n ≤ (2*v)^v ∧ ∃ p : Fin n → Equiv.Perm (Fin v), ∃ c : Fin n → ℂ,
      (∀ z, ‖c z‖ * (r:ℝ)^distance (p z) ≤ 1) ∧
      ∀ (g : Fin v → G) (x y : Fin v → Fin r),
        inner ℂ (ψ G r) ((List.ofFn fun i => C r (g i) (endpoint (a i) (x i))
          (endpoint (b i) (y i))).prod (ψ G r)) =
          ∑ z, if ∀ i, g i = g (p z i) ∧ a i = b (p z i) ∧ x i = y (p z i)
            then c z else 0 := by sorry

end FourierSchur.ExteriorPowerMoment.Physical

end

/-! Agreement of the physical ordered products with the multivariate
squarefree coefficients of products of principal-block determinants. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.ExteriorPowerMoment.Physical
open Tableaux ExteriorPowerWire Finset HilbertConnection HaarOrder
open scoped Classical
variable {G : Type} [Fintype G] [DecidableEq G] {r : ℕ}

def scale (r : ℕ) := Coset.amp (RectSpec.Stab (copies r))

theorem prepared_vacuum (G : Type) [Fintype G] [DecidableEq G] (r : ℕ) :
    Minor.prepared (scale r) (Minor.first r) (Fin.natAdd r ∘ Minor.second r)
      (1 : G → Minor.Mat (r+r)) = ψ G r := by sorry

def generator (e : Minor.Label G (r+r)) : Op (H G r) := C r e.1 e.2.2 e.2.1

theorem entries (r : ℕ) :
    Minor.Entries (r : ℂ)⁻¹ (generator (G:=G) (r:=r)) := by sorry

theorem determinant (r : ℕ) (L : List (Minor.Label G (r+r))) :
    Minor.mixed (r : ℂ)⁻¹ L (Minor.character (Fin.natAdd r : Fin r → Fin (r+r))) 1 =
      inner ℂ (ψ G r) ((L.map (generator (r:=r))).prod (ψ G r)) := by sorry

end FourierSchur.ExteriorPowerMoment.Physical

end
end

-- Exterior Power Wire Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One common circuit prepares the r copies of the alternating set-1 word.
The complement acts on all unit alternating tensors in the same registers.
Both statements use padded physical kets and bound the clean, coherent error. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Tableaux RectSpec HodgeData HodgeCircuit Model NandCompiler RoutingCircuit BitCircuit
open HodgeCode (reg)
open CosetPad (pad)
variable {N d r : ℕ} {δ : ℝ}

def singleValues (c : Config N d r) (f : Word c.n d → ℂ) (i : Config N d r) :
    Word i.n d → ℂ := if h : c = i then h ▸ f else 0

theorem single_self (c : Config N d r) (f : Word c.n d → ℂ) :
    singleValues c f c = f := by sorry

theorem single_else (c : Config N d r) (f : Word c.n d → ℂ) {i : Config N d r} (h : i ≠ c) :
    singleValues c f i = 0 := by sorry

abbrev UnitAlt (c : Config N d r) := {f : Word c.n d → ℂ //
  alt c.u f ∧ ∑ z, ‖f z‖^2 = 1}

def singleInput (c : Config N d r) (f : UnitAlt c) : Input N d r :=
  ⟨singleValues c f.val, by
    constructor
    · intro i
      by_cases h : i = c
      · subst i; rw [single_self]; exact f.property.1
      · rw [single_else _ _ h]
        intro g _ y
        simp
    · rw [Finset.sum_eq_single c,single_self]
      · exact f.property.2
      · intro i _ hi; simp [single_else c _ hi]
      · simp⟩

theorem left_single (c : Config N d r) (f : UnitAlt c) :
    leftPacked (singleInput c f) =
      ∑ z, f.val z • ket (code (c.C,pad c.hn z)) := by sorry

theorem right_single (c : Config N d r) (f : UnitAlt c) :
    rightPacked (singleInput c f) =
      ∑ z, hodge c.m c.u c.a c.b f.val z • ket (code (c.C,pad c.hk z)) := by sorry

def basis (r : ℕ) (z : Word (r*r) (r+r)) :=
  ket (code ((frame r).C,pad (frame r).hn z))

def encode (r : ℕ) (f : Word (r*r) (r+r) → ℂ) := ∑ z, f z • basis r z

def complement (r : ℕ) := hodge (copies r) (copies r) (low r) (high r)

def input (r : ℕ) (_ : Unit) := basis r (high r)
def vacuum (r : ℕ) (_ : Unit) := wedge (copies r) (high r) (basis r)

theorem prepare (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (input r) (vacuum r) (spreadBill (capacity r) (r+r) r δ) δ := by sorry

theorem signed_complement (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (fun f : UnitAlt (frame r) => encode r f.val)
      (fun f => encode r (complement r f.val)) (cost (capacity r) (r+r) r δ) δ := by sorry

theorem vacuum_complement (r : ℕ) :
    wedge (copies r) (high r)
      (HodgeBasis.column (copies r) (copies r) (low r) (high r) (basis r)) =
      wedge (copies r) (low r) (basis r) := by sorry

theorem prepare_physical (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (input r) (fun _ : Unit => encode r (amp r)) (spreadBill (capacity r) (r+r) r δ) δ := by sorry

theorem vacuum_output (r : ℕ) :
    encode r (complement r (amp r)) = wedge (copies r) (low r) (basis r) := by sorry

theorem signed_vacuum (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10) :
    Close (vacuum r) (fun _ : Unit => wedge (copies r) (low r) (basis r))
      (cost (capacity r) (r+r) r δ) δ := by sorry

theorem square_cost (hr : 0 < r) (δ : ℝ) :
    cost (capacity r) (r+r) r δ ≤
      (capacity r+1)*(Nat.clog 2 (capacity r+1)+1)^3 *
      (100000000000000 + 2*CosetFirst.polynomial (SchurFront.prec (capacity r) (δ/2))) := by sorry

end FourierSchur.ExteriorPowerWire
end

/-! The physical signed complement on arbitrary entangled input sectors.
There is no error factor from the number of spectator strings. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
open scoped Classical
namespace FourierSchur.ExteriorPowerWire
open Model Control GridFlagAux ShuffleLift HodgeLift HodgeData
open Tableaux RectSpec
variable {r t B m n : ℕ} {δ : ℝ} {I X Y : Type} [Fintype I]

def joinState (e : I → Bits t) (v : I → Space n) :=
  ∑ i, slot (turn (flat t n)) (e i) (v i)

theorem slices {u : X → Space n} {v : X → Space m}
    (h : Close u v B δ) (hδ : 0 ≤ δ) (e : I → Bits t) (he : Function.Injective e)
    (a : Y → I → ℂ) (ha : ∀ y, ∑ i, ‖a y i‖^2 = 1) (f : Y → I → X) :
    Close (fun y => joinState e (fun i => a y i • u (f y i)))
      (fun y => joinState e (fun i => a y i • v (f y i))) B δ := by sorry

theorem normalize (f : Word (r*r) (r+r) → ℂ) (hf : alt (copies r) f) :
    ∃ a : ℂ, ∃ g : UnitAlt (frame r), (∑ z, ‖f z‖^2) = ‖a‖^2 ∧
      ∀ z, f z = a * g.val z := by sorry

theorem entangled (hr : 0 < r) (hδ : 0 < δ) (ht : δ ≤ 1/10)
    (e : I → Bits t) (he : Function.Injective e)
    (f : Y → I → Word (r*r) (r+r) → ℂ)
    (hf : ∀ y i, alt (copies r) (f y i)) (hu : ∀ y, ∑ i, ∑ z, ‖f y i z‖^2 = 1) :
    Close (fun y => joinState e (fun i => encode r (f y i)))
      (fun y => joinState e (fun i => encode r (complement r (f y i))))
      (HodgeCircuit.cost (capacity r) (r+r) r δ) δ := by sorry

end FourierSchur.ExteriorPowerWire

end
end

-- Cut Law Theorem
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.6. Row-cut estimate (5.7) -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutLaw
open HeckeEncoding (Labels)
open HeckeSplit (Residual)
open HeckeFactor (U)
open AlphabetMask (low)
open CutInsert (Interlaces V)
variable {k r d Δ M u s : ℕ} {t : ℝ}

set_option maxHeartbeats 800000 in
theorem trimmed_law (ht : 1 < t) (hd : 0 < d) (k r : ℕ) : Trimmed k r d t := by sorry

theorem inserted_filter (ht : 1 < t) (hd : Δ ≤ d) (hd' : 0 < d) (k r j : ℕ) :
    ‖RowCut.filters (first k r d Δ) (second k r d Δ) j (act (V k r d t)) -
      RowCut.filters (first k r d Δ) (second k r d Δ) (j+1) (act (V k r d t))‖^2 ≤ tail t r Δ := by sorry

theorem uniform_steps (ht : 1 < t) (hΔ : 0 < Δ) (r M : ℕ) : Uniform t r Δ M := by sorry

theorem append_support (ht : 1 < t) (h : ℕ) (p : Labels k (r+(d+h)))
    (y : Residual k r (d+h)) (hy : append t r d h k y p ≠ 0) : Interlaces p y := by sorry

/-- The component of the iterated insertion at the next height is
uniquely determined by the deleted positions and a supported coefficient. -/
theorem append_unique (ht : 1 < t) {m h : ℕ}
    {p : Labels k (r+(d+h)+1)} {a : Labels m (r+(d+h))}
    {e : Bool → Fin m → Fin k} {z : Residual m r (d+h)}
    (ha : CutRatioDelete.Deletes (r+(d+h)) p a e) (hz : append t r d h m z a ≠ 0) :
    ∃! y : Residual k r (d+h+1), CutRatioDelete.Inserts p y a z ∧
      append t r d (h+1) k y p = append t r d h m z a := by sorry

theorem cut_indices (hΔ : 8*Δ ≤ u) (hus : u < s) :
    u-2*Δ + 2*Δ = u ∧ u-2*Δ + (2*Δ + (s-u)) = s := by sorry

/-- Equation (5.7) on all pairs of width at most w and all lengths at
most M. The input alphabets use the displayed equalities in cut_indices.
The residual width threshold is min(w, ceil(2M/u)). -/
theorem lemma_5_6 (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ u)
    (hus : u < s) (hs : s ≤ 2*M) (w : ℕ) :
    ‖full M w (u-2*Δ) (2*Δ) (s-u) t - inserted M w (u-2*Δ) (2*Δ) (s-u) t‖ +
      ‖CutWidth.component (low (u-2*Δ) (2*Δ)) M w t‖ ≤
        (polynomial M:ℝ) * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2) := by sorry

theorem polynomial_expansion (M : ℕ) :
    polynomial M = 32*M^4 + 96*M^3 + 72*M^2 + 9*M + 1 := by sorry

theorem polynomial_le (hM : 1 ≤ M) : polynomial M ≤ 210*M^4 := by sorry

theorem lemma_5_6_quartic (ht : 1 < t) (hΔ : 1 ≤ Δ) (hu : 8*Δ ≤ u)
    (hus : u < s) (hs : s ≤ 2*M) (w : ℕ) :
    ‖full M w (u-2*Δ) (2*Δ) (s-u) t - inserted M w (u-2*Δ) (2*Δ) (s-u) t‖ +
      ‖CutWidth.component (low (u-2*Δ) (2*Δ)) M w t‖ ≤
        210 * (M:ℝ)^4 * (t⁻¹)^Δ / Real.sqrt (1-t⁻¹^2) := by sorry

end FourierSchur.CutLaw

end
end

-- Row Recursion Split Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Width-changing conditional translations of the active letters.
Only the mathematical output is required to lie within the destination range. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.RowRecursionSplit
open AppendRoute BitCircuit RoutingCircuit LabelRankBits
variable {X D : Type} [BitCircuit.Encoding D] {src : X → D}
  {M n m r d : ℕ}

theorem of_vectors {y : X → Fin m} (hm : 0 < m) {s : ℕ}
    (h : From src (fun i => BitVec.ofNat (Nat.clog 2 m) (y i).val) s) :
    From src y (s + (7*Nat.clog 2 m+9)) := by sorry

def unitPrice (M : ℕ) := 200 * (size M + 1)^2

theorem moveDigit {k : X → Fin (M+1)} {x : X → Fin n} {y : X → Fin m}
    {f : X → Bool} {s : ℕ} (hs : s ≤ 4*size M+7)
    (hm : 0 < m) (hm' : m ≤ 2*M+1)
    (hk : From src k 0) (hx : From src x 0) (hf : From src f s)
    (i : Fin M) (a b c d : ℕ)
    (hyes : ∀ j, i.val < (k j).val → f j = true → (x j).val+a = (y j).val+b)
    (hno : ∀ j, i.val < (k j).val → f j = false → (x j).val+c = (y j).val+d)
    (hz : ∀ j, (k j).val ≤ i.val → (y j).val = 0) :
    From src y (unitPrice M) := by sorry

def Rotate (r d : ℕ) (x y : ℕ) := if x < r then y = d+x+1 else y = x-r+1

structure Coded (r d : ℕ) (k : Fin (M+1)) (x : Fin M → Fin n) (y : Reg M) : Prop where
  live : ∀ i : Fin M, i.val < k.val → Rotate r d (x i).val (y i).val
  tail : ∀ i : Fin M, k.val ≤ i.val → (x i).val = 0 ∧ (y i).val = 0

variable {k : X → Fin (M+1)} {x : X → Fin M → Fin n} {y : X → Reg M}

theorem pack_digits (hc : ∀ z, Coded r d (k z) (x z) (y z))
    (hr : r < n) (hn : n ≤ 2*M) :
    From (fun z => (k z,x z)) y (M * unitPrice M) := by sorry

theorem unpack_digits (hc : ∀ z, Coded r d (k z) (x z) (y z))
    (ht : r+d=n) (hp : 0 < n) (hn : n ≤ 2*M) :
    From (fun z => (k z,y z)) x (M * unitPrice M) := by sorry

end FourierSchur.RowRecursionSplit

end
end
