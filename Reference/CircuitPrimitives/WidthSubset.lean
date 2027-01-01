import Reference.HarmonicAnalysis.PieriSpectrum
import Reference.CircuitPrimitives.CapacityInput
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Reference.Hecke.InitialState
import Reference.RepresentationTheory.PieriRule
import Reference.QueryCircuits.QueryKeyBase
import Reference.SchurTransform.TrimmingCost
import Reference.SchurTransform.TrimmingCircuit
import Reference.MainResults.TransformDefinitions
import Reference.CircuitPrimitives.SmallAmplify
import Reference.Synthesis.DenseLibrary
import Reference.Uniformity.GeneratedCircuits
import Reference.ExteriorPowers.MomentEstimates
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.Interactions.CommutatorIdentity
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Foundations.GateBounds
import Reference.CircuitPrimitives.DyadicFlag
import Reference.Fourier.RestrictedTransform
import Reference.Hecke.SuccessiveMeasurements
import Reference.Uniformity.ReversibleEvaluation

-- Width Subset
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Width of an occupied block passes to any smaller set of positions. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.WidthSubset
open Tableaux WordCasimir SiteWidth SiteRestriction BlockWidth
open scoped Classical

variable {k d w : ℕ} {s t : Finset (Fin k)} {v : V k d}

theorem probe_slice (s : Finset (Fin k)) (v : V k d) (r : Fin k → Fin d → ℂ) :
    probe r v = ∑ z : Outside s d,
      (∏ b : ↥(sᶜ : Finset (Fin k)), r b.val (z b)) *
        probe (fun a => r (s.orderIsoOfFin rfl a).val) (subword s v z) := by sorry

def index (h : t ⊆ s) (a : Fin t.card) : Fin s.card :=
  (s.orderIsoOfFin rfl).symm ⟨(t.orderIsoOfFin rfl a).val,h (t.orderIsoOfFin rfl a).property⟩

theorem index_val (h : t ⊆ s) (a : Fin t.card) :
    (s.orderIsoOfFin rfl (index h a)).val = (t.orderIsoOfFin rfl a).val := by sorry

theorem index_injective (h : t ⊆ s) : Function.Injective (index h) := by sorry

theorem subset (hv : Bound s w v) (h : t ⊆ s) : Bound t w v := by sorry

end FourierSchur.WidthSubset

end
end

-- Init Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 5.3. Initialization with the collision flag and retained permutation -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical
namespace FourierSchur.InitFlag
open Tableaux Matrix InitSlots
open AlphabetMask (Pair)

variable {k d : ℕ}

abbrev Register (k d : ℕ) := Pair k d ⊕ (Perm k × Pair k d)

def label (g : Perm k) (x : Word k d) : Register k d :=
  if Function.Injective x then Sum.inl (move g x,x)
  else Sum.inr (g,move g x,x)

theorem label_eq (g h : Perm k) (x y : Word k d) :
    label g x = label h y ↔ g = h ∧ x = y := by sorry

def amplitude (k d : ℕ) : ℂ := ((Real.sqrt ((d : ℝ)^k)) : ℂ)⁻¹

def J (k d : ℕ) : Matrix (Register k d) (Perm k) ℂ :=
  Matrix.of fun i g => ∑ x : Word k d, if label g x = i then amplitude k d else 0

theorem J_adjoint {I : Type} (A : Matrix (Register k d) I ℂ) (g : Perm k) (i : I) :
    ((J k d)ᴴ * A) g i = ∑ x : Word k d, amplitude k d * A (label g x) i := by sorry

theorem J_valid (g h : Perm k) (x : Word k d) :
    J k d (label g x) h = if h = g then amplitude k d else 0 := by sorry

theorem J_iso (k : ℕ) (hd : 0 < d) : (J k d)ᴴ * J k d = 1 := by sorry

def clean {I : Type} (A : Matrix (Pair k d) I ℂ) : Matrix (Register k d) I ℂ :=
  Matrix.of fun i l => Sum.elim (fun p => A p l) (fun _ => 0) i

theorem clean_gram {I : Type} (A : Matrix (Pair k d) I ℂ) :
    (clean A)ᴴ * clean A = Aᴴ * A := by sorry

theorem clean_mul {I K : Type} [Fintype I] (A : Matrix (Pair k d) I ℂ)
    (B : Matrix I K ℂ) : clean (A * B) = clean A * B := by sorry

theorem clean_at {I : Type} (A : Matrix (Pair k d) I ℂ) (g : Perm k)
    (x : Word k d) (i : I) :
    clean A (label g x) i = if Function.Injective x then A (move g x,x) i else 0 := by sorry

theorem count (k d : ℕ) (z : ℂ) :
    (∑ x : Word k d, if Function.Injective x then z else 0) =
      ((k.factorial : ℂ) * d.choose k) * z := by sorry

theorem constant_column {I : Type} (A : Matrix (Pair k d) I ℂ) (g : Perm k)
    (i : I) (z : ℂ) (h : ∀ x : Word k d, Function.Injective x → A (move g x,x) i = z) :
    ((J k d)ᴴ * clean A) g i =
      ((k.factorial : ℂ) * d.choose k) * (amplitude k d * z) := by sorry

end FourierSchur.InitFlag

end
end

-- Hecke Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! D.5. The compression coefficient depends only on the suffix paths.
Adjacent prefix exchanges can be lifted without changing their coefficients,
and such exchanges connect any two tableaux of the same prefix shape. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeUniform
open Tableaux HeckeTensor HeckeCharacter Matrix
open HeckeInitial (J)
open YoungIrrep (colVal)
variable {k n d : ℕ} {t : ℝ}
variable {s : Shape (k+n)} {r : Shape k}

/-- The prefix path is U. -/
def Starts (P : SYT s) (U : SYT r) : Prop :=
  PrefixContents.initial k n ⟨s,P⟩ = ⟨r,U⟩

/-- The suffixes have the same ordered sequence of cell contents. -/
def Tail (k n : ℕ) {s : Shape (k+n)} (P Q : SYT s) : Prop :=
  ∀ i : Fin n, colVal P (Fin.natAdd k i) = colVal Q (Fin.natAdd k i)

theorem starts_iff (P : SYT s) (U : SYT r) :
    Starts P U ↔ ∀ i : Fin k, colVal P (Fin.castAdd n i) = colVal U i := by sorry

theorem unique {P Q : SYT s} {U : SYT r}
    (hp : Starts P U) (hq : Starts Q U) (he : Tail k n P Q) : P = Q := by sorry

theorem axial_eq {P : SYT s} {T : SYT r} (h : Starts P T) (i j : Fin k) :
    axial P (Fin.castAdd n i) (Fin.castAdd n j) = axial T i j := by sorry

theorem color_swap {m : ℕ} {a : Shape m} (T U : SYT a) (i j : Fin m)
    (he : U.val = T.val.trans (Equiv.swap i j)) (z : Fin m) :
    colVal U z = colVal T (Equiv.swap i j z) := by sorry

theorem cast_swap (n : ℕ) (i j z : Fin k) :
    Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j) (Fin.castAdd n z) =
      Fin.castAdd n (Equiv.swap i j z) := by sorry

theorem lift_swap {P : SYT s} {T U : SYT r} {i j : Fin k} (hp : Starts P T)
    (h : i.val+1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j)) :
    ∃ R : SYT s, Starts R U ∧ Tail k n P R ∧
      R.val = P.val.trans (Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j)) := by sorry

theorem generator_unit {m : ℕ} {a : Shape m} (T U V : SYT a) {i j : Fin m}
    (h : i.val+1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j)) (t : ℝ) :
    HeckeForm.family t m i.val * unit T V =
      (Hecke.p t (axial T i j) : ℂ) • unit T V +
      (Hecke.offDiag t (axial T i j) : ℂ) • unit U V := by sorry

theorem generator_column (ht : 0 < t) {m : ℕ} {a : Shape m} (T U V : SYT a)
    {i j : Fin m} (h : i.val+1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j)) (d : ℕ) :
    family t m d i.val * lift m d t (unit T V) =
      (Hecke.p t (axial T i j) : ℂ) • lift m d t (unit T V) +
      (Hecke.offDiag t (axial T i j) : ℂ) • lift m d t (unit U V) := by sorry

def Coefficient (d : ℕ) (t : ℝ) (P Q : SYT s) (T V : SYT r) (α : ℂ) : Prop :=
  (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) = α • lift k d t (unit T V)

theorem Coefficient.adjoint {P Q : SYT s} {T V : SYT r} {α : ℂ} (ht : 0 < t)
    (hc : Coefficient d t P Q T V α) : Coefficient d t Q P V T (star α) := by sorry

theorem Coefficient.step {P Q R : SYT s} {T U V : SYT r} {α : ℂ} (ht : 0 < t)
    (hc : Coefficient d t P Q T V α) (hp : Starts P T)
    {i j : Fin k} (h : i.val+1 = j.val) (he : U.val = T.val.trans (Equiv.swap i j))
    (hf : R.val = P.val.trans (Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j))) :
    Coefficient d t R Q U V α := by sorry

theorem Coefficient.left {P Q R : SYT s} {T U V : SYT r} {α : ℂ} (ht : 0 < t)
    (hc : Coefficient d t P Q T V α) (hp : Starts P T) (hr : Starts R U)
    (he : Tail k n P R) : Coefficient d t R Q U V α := by sorry

theorem Coefficient.right {P Q R : SYT s} {T U V : SYT r} {α : ℂ} (ht : 0 < t)
    (hc : Coefficient d t P Q T V α) (hq : Starts Q V) (hr : Starts R U)
    (he : Tail k n Q R) : Coefficient d t P R T U α := by sorry

/-- One scalar works simultaneously for all pairs of paths with fixed
suffixes and with the same shape at the cut. -/
theorem uniform (ht : 0 < t) (d : ℕ) (P Q : SYT s) (T V : SYT r)
    (hp : Starts P T) (hq : Starts Q V) :
    ∃ α : ℂ, ∀ (A B : SYT s) (U W : SYT r), Starts A U → Starts B W →
      Tail k n P A → Tail k n Q B →
      (lift (k+n) (d+1) t (unit A B)).submatrix (J n) (J n) =
        α • lift k d t (unit U W) := by sorry

/-- In particular a scalar evaluated from a diagonal trace determines
the cross term with the same suffix. -/
theorem from_diagonal (ht : 0 < t) (P Q : SYT s) (T V : SYT r)
    (hp : Starts P T) (hq : Starts Q V) (he : Tail k n P Q)
    {α : ℂ} (hα : (lift (k+n) (d+1) t (unit P P)).submatrix (J n) (J n) =
      α • lift k d t (unit T T)) :
    (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) =
      α • lift k d t (unit T V) := by sorry

end FourierSchur.HeckeUniform

end
end

-- Bottom Support
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Minimum number of largest letters

Extract the weight coefficients of a primitive projection. The missing
weights have zero trace and hence all associated rows vanish. Transport
this support condition to prefixes by the content equations.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.BottomSupport
open Tableaux HeckeTensor HeckeCharacter SchurIndependent Matrix
open AlphabetRestriction (lengths)

variable {k d n : ℕ} {t : ℝ} {s : Shape k}

def count (x : Word k d) (i : Fin d) : ℕ := (Finset.univ.filter fun j => x j = i).card

theorem character_coeffs (ht : 0 < t) (P : SYT s) (d : ℕ) :
    (∑ x : Word k d, Finsupp.single (count x) (lift k d t (unit P P) x x)) =
      ∑ G : SSYT s d, Finsupp.single (HighestWeight.weight G) (1:ℂ) := by sorry

theorem last_weight (G : SSYT s (d+1)) :
    lengths s d ≤ HighestWeight.weight G (Fin.last d) := by sorry

theorem missing (ht : 0 < t) (P : SYT s) (w : Fin (d+1) → ℕ)
    (hw : w (Fin.last d) < lengths s d) :
    ∑ x : Word k (d+1), (if count x = w then lift k (d+1) t (unit P P) x x else 0) = 0 := by sorry

theorem diag_pos (ht : 0 < t) (P : SYT s) (x : Word k d) :
    0 ≤ (lift k d t (unit P P) x x).re := by sorry

theorem missing_diag (ht : 0 < t) (P : SYT s) (x : Word k (d+1))
    (h : count x (Fin.last d) < lengths s d) :
    (lift k (d+1) t (unit P P) x x).re = 0 := by sorry

theorem minimum (ht : 0 < t) (P Q : SYT s) (x y : Word k (d+1))
    (h : (Finset.univ.filter fun i => x i = Fin.last d).card < lengths s d) :
    lift k (d+1) t (unit P Q) x y = 0 := by sorry

theorem forced_suffix {s : Shape (k+n)} (ht : 0 < t) (P : SYT s) (hn : lengths s d = n)
    (x : Word (k+n) (d+1)) (hp : ∀ i : Fin k, x (Fin.castAdd n i) ≠ Fin.last d)
    (hy : ∃ j : Fin n, x (Fin.natAdd k j) ≠ Fin.last d) :
    lift (k+n) (d+1) t (unit P P) x x = 0 := by sorry

end FourierSchur.BottomSupport

end
end

-- Residual Prefixes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma D.4

The residual-shape projector is measured after fixing the mask on a
prefix of either output word. The off-diagonal entries vanish on the
full paired-tableau input space. The diagonal is an interlacing law.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ResidualPrefixes
open Tableaux HeckeEncoding PathMarginals ResidualLaw Matrix
open ResidualTrace (measure)
open HighestWeight (shapeWeight)
open AlphabetRestriction (lengths lengths_mono lengths_zero)

variable {d : ℕ} {t : ℝ}

def pullback (C : AlphabetMask.Cut 1 d (d+1)) (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ) :
    Matrix (Labels (k+n) (d+1)) (Labels (k+n) (d+1)) ℂ :=
  Matrix.of fun p r => measure C t a (marginal k n t b r p)

def smallProb {k : ℕ} (q : ℝ) (s : Shape k) (a : Fin d → ℕ) : ℝ :=
  if a ∈ Branching.below (shapeWeight s (d+1)) then
    RowCut.prob d q (lengths s) (RowCut.pad a) else 0

def largeProb {k : ℕ} (q : ℝ) (s : Shape k) (a : Fin d → ℕ) : ℝ :=
  if a ∈ Branching.below (shapeWeight s (d+1)) then
    RowCut.largeProb d q (lengths s) (RowCut.pad a) else 0

theorem params (ht : 1 < t) : 0 < t ∧ 0 < t⁻¹^2 ∧ t⁻¹^2 < 1 := by sorry

theorem smallest_pullback (ht : 1 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (ha : Antitone a) :
    pullback (smallest d) k n t b a =
    diagonal (fun p => (smallProb (t⁻¹^2) (prefixPath k n b p).1 a : ℂ)) := by sorry

theorem smallest_at (ht : 1 < t) (k n : ℕ) (b : Bool) (p : Labels (k+n) (d+1))
    {a : RowCut.Shape} (ha : a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1)) :
    pullback (smallest d) k n t b (RowCut.trunc d a) p p =
      (RowCut.prob d (t⁻¹^2) (lengths (prefixPath k n b p).1) a : ℂ) := by sorry

theorem largest_pullback (ht : 1 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (ha : Antitone a) :
    pullback (largest d) k n t b a =
    diagonal (fun p => (largeProb (t⁻¹^2) (prefixPath k n b p).1 a : ℂ)) := by sorry

theorem largest_at (ht : 1 < t) (k n : ℕ) (b : Bool) (p : Labels (k+n) (d+1))
    {a : RowCut.Shape} (ha : a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1)) :
    pullback (largest d) k n t b (RowCut.trunc d a) p p =
      (RowCut.largeProb d (t⁻¹^2) (lengths (prefixPath k n b p).1) a : ℂ) := by sorry

theorem residual_tail (ht : 1 < t) (k n : ℕ) (b : Bool) (p : Labels (k+n) (d+1))
    (i : Fin d) :
    (∑ a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1) with
      lengths (prefixPath k n b p).1 (i.val+1) < a i.val,
      (pullback (smallest d) k n t b (RowCut.trunc d a) p p).re) ≤
      (t⁻¹^2) ^ (i.val+1) / (1 - t⁻¹^2) := by sorry

theorem normalized (ht : 1 < t) (k n : ℕ) (b : Bool) (p : Labels (k+n) (d+1)) :
    (∑ a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1),
      pullback (smallest d) k n t b (RowCut.trunc d a) p p) = 1 ∧
    (∑ a ∈ RowCut.supportSet d (lengths (prefixPath k n b p).1),
      pullback (largest d) k n t b (RowCut.trunc d a) p p) = 1 := by sorry

end FourierSchur.ResidualPrefixes

end
end

-- Threshold Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Residual projectors for an arbitrary alphabet threshold

The retained letters keep their original weights. Varying the residual
weights independently extracts each residual central projection, so
only the total trace and the original shape are relevant.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.ThresholdTrace
open Tableaux HeckeTensor HeckeCharacter Matrix
open AlphabetMask (Mask)
open HighestWeight (shapeWeight shapeWeight_antitone)
open Branching (schur)
open ResidualTrace (Good select trace_all trace_select)
open ResidualLaw (Supported)

variable {k r d c : ℕ} {t : ℝ}
variable (C : AlphabetMask.Cut r d c)

def joinLetters : Fin r ⊕ Fin d ≃ Fin c :=
  Equiv.ofBijective (Sum.elim C.l C.r) (by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (C.hl h)
      · exact (C.sep.ne i j h).elim
      · exact (C.sep.ne j i h.symm).elim
      · exact congrArg Sum.inr (C.hr.injective h)
    · intro x
      rcases C.covers x with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩)

def placed (v : Fin d → ℂ) (z : Fin r → ℂ) : Fin c → ℂ :=
  Sum.elim z v ∘ (joinLetters C).symm

theorem placed_left (v : Fin d → ℂ) (z : Fin r → ℂ) : placed C v z ∘ C.l = z := by sorry

theorem placed_right (v : Fin d → ℂ) (z : Fin r → ℂ) : placed C v z ∘ C.r = v := by sorry

theorem placed_eq (w : Fin c → ℂ) : placed C (w ∘ C.r) (w ∘ C.l) = w := by sorry

abbrev Slot (k r : ℕ) := Σ m : Fin (k+1), Mask k r m.val
abbrev Index (k r d : ℕ) := Σ w : Slot k r, Good w.1.val d

def compress (w : Slot k r) (M : Mat k c) : Mat w.1.val d :=
  let f := Hecke.fill C.l C.r w.2.val
  M.submatrix f f

theorem compress_mem (ht : 0 < t) (A : Blocks k) (w : Slot k r) :
    ∃ B : Blocks w.1.val, compress C w (lift k c t A) = lift w.1.val d t B := by sorry

def preimage (ht : 0 < t) (A : Blocks k) (w : Slot k r) : Blocks w.1.val :=
  (compress_mem C ht A w).choose

theorem compress_eq (ht : 0 < t) (A : Blocks k) (w : Slot k r) :
    compress C w (lift k c t A) = lift w.1.val d t (preimage C ht A w) := by sorry

theorem trace_decomposition (M : Mat k c) :
    M.trace = ∑ w : Slot k r, (compress C w M).trace := by sorry

def retained (z : Fin r → ℂ) (w : Slot k r) : ℂ :=
  ∏ i, Sum.elim z (fun _ => (1:ℂ)) (w.2.val i)

theorem compress_weight (v : Fin d → ℂ) (z : Fin r → ℂ) (w : Slot k r) (M : Mat k c) :
    compress C w (D k (placed C v z) * M) =
      retained z w • (D w.1.val v * compress C w M) := by sorry

def label (i : Index k r d) : Fin d → ℕ := shapeWeight i.2.val d

def coeff (ht : 0 < t) (A : Blocks k) (z : Fin r → ℂ) (i : Index k r d) : ℂ :=
  retained z i.1 * (preimage C ht A i.1 i.2.val).trace

theorem trace_expand (ht : 0 < t) (A : Blocks k) (v : Fin d → ℂ) (z : Fin r → ℂ) :
    (D k (placed C v z) * lift k c t A).trace =
      ∑ i : Index k r d, coeff C ht A z i * schur (label i) v := by sorry

/-- Measure the residual central projection on a density or cross density.
The unobserved letter mask is traced out. -/
def measure (t : ℝ) (a : Fin d → ℕ) (M : Mat k c) : ℂ :=
  ∑ w : Slot k r, (lift w.1.val d t (select w.1.val a) * compress C w M).trace

theorem measure_smul (t : ℝ) (a : Fin d → ℕ) (M : Mat k c) (z : ℂ) :
    measure C t a (z • M) = z * measure C t a M := by sorry

theorem measure_expand (ht : 0 < t) (A : Blocks k) (v : Fin d → ℂ) (z : Fin r → ℂ) (a : Fin d → ℕ) :
    measure C t a (D k (placed C v z) * lift k c t A) =
      (∑ i : Index k r d, if label i = a then coeff C ht A z i else 0) * schur a v := by sorry

theorem measure_congr (ht : 0 < t) (A B : Blocks k)
    (h : ∀ w : Fin c → ℂ, (D k w * lift k c t A).trace =
      (D k w * lift k c t B).trace) (w : Fin c → ℂ) (a : Fin d → ℕ) (ha : Antitone a) :
    measure C t a (D k w * lift k c t A) = measure C t a (D k w * lift k c t B) := by sorry

/-- A shape-dependent scalar, independent of both paths and the other word. -/
def law (t : ℝ) (w : Fin c → ℂ) (a : Fin d → ℕ) (s : Shape k) : ℂ :=
  let P := Classical.choice (YoungIrrep.nonempty_syt s)
  measure C t a (D k w * lift k c t (unit P P)) / schur (shapeWeight s c) w

theorem measure_supported (ht : 0 < t) (s : Shape k) (hs : height s ≤ c)
    (w : Fin c → ℂ) (M : Mat k c) (hM : Supported t (shapeWeight s c) w M)
    (hn : schur (shapeWeight s c) w ≠ 0) (a : Fin d → ℕ) (ha : Antitone a) :
    measure C t a M = M.trace * law C t w a s := by sorry

open HeckeEncoding (Labels)
open PathMarginals (prefixPath marginal marginal_supported marginal_trace prefix_height)

def pullback (k n : ℕ) (t : ℝ) (b : Bool) (a : Fin d → ℕ) :
    Matrix (Labels (k+n) c) (Labels (k+n) c) ℂ :=
  Matrix.of fun p u => measure C t a (marginal k n t b u p)

theorem diagonal_pullback (ht : 1 < t) (k n : ℕ) (b : Bool) (a : Fin d → ℕ)
    (ha : Antitone a) :
    pullback C k n t b a =
      diagonal (fun p => law C t (ResidualLaw.weights (t⁻¹^2) c) a (prefixPath k n b p).1) := by sorry

end FourierSchur.ThresholdTrace

end
end

-- Small Dimension
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.7. Explicit content-difference formula for the induction amplitudes -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallDimension
open Finset Tableaux SmallFourier SmallCorner
open scoped Classical
variable {k : ℕ} {μ : Shape k}

theorem reciprocal (μ : Shape k) (j : Down μ) :
    ∑ i : Up μ, probability μ i.val / (x i - y j) = 0 := by sorry

theorem probability_eq (μ : Shape k) (i : Up μ) :
    probability μ i.val = (∏ j : Down μ, (x i - y j)) /
      ∏ t ∈ univ.erase i, (x i - x t) := by sorry

theorem number_bound (μ : Shape k) : Fintype.card (Down μ) ≤ Nat.sqrt (2*k) := by sorry

def top (i : Up μ) := numerator (xZ (μ:=μ)) (yZ (μ:=μ)) i
def bottom (i : Up μ) := denominator (xZ (μ:=μ)) i

theorem probability_nat (i : Up μ) :
    probability μ i.val = (top i : ℝ) / (bottom i : ℝ) := by sorry

theorem coefficient_nat (i : Up μ) :
    coefficient μ i.val = Real.sqrt ((top i : ℝ) / (bottom i : ℝ)) := by sorry

theorem positive (i : Up μ) : 0 < top i ∧ 0 < bottom i := by sorry

theorem fits (i : Up μ) : top i < 2^precision k ∧ bottom i < 2^precision k := by sorry

theorem ratio_bounds (i : Up μ) :
    0 < top i ∧ top i ≤ bottom i ∧ bottom i < 2^precision k := by sorry

end FourierSchur.SmallDimension

end
end

-- Linear Occupation Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The binary midpoint and the two constants retained for all iterations. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Real
namespace FourierSchur.LinearOccupationInput
open FourierSchur.ElementaryFixed FourierSchur.LinearOccupationError
open FourierSchur.LinearOccupationEval FourierSchur.LinearOccupationDAG
open FourierSchur.LinearOccupation FourierSchur.GridGaussian FourierSchur.GridCenters
open FourierSchur.GridWindow

variable {n p b : ℕ}

def coord (x : BitVec n) := 2*(x.toNat:ℝ) - (2^n-1)
def point (x : Point n) := Complex.mk (coord x.1) (coord x.2)
def ratio (h : ℝ) (u : ℕ) := h / (2 * radius u)
def gridValue (h : ℝ) (u : ℕ) (x : Point n) :=
  wave u (mid h (GridWindow.index (2^n/2) x.1.toNat),
    mid h (GridWindow.index (2^n/2) x.2.toNat))

def aux (p : ℕ) (h r : ℝ) (u : ℕ) : Aux p :=
  (quant p (ratio h u), LinearOccupationError.round p ((r:ℂ)*coeff u))

theorem coord_bound (x : BitVec n) : |coord x| ≤ 2^n := by sorry

theorem point_bound (x : Point n) : ‖point x‖ ≤ 2^(n+1) := by sorry

theorem digit_exact (hn : n ≤ p) (x : BitVec n) : val (digit p x) = coord x := by sorry

theorem digits_exact (hn : n ≤ p) (x : Point n) : cv (digits p x) = point x := by sorry

theorem mid_eq (hn : 0 < n) (h : ℝ) (x : BitVec n) :
    mid h (GridWindow.index (2^n/2) x.toNat) = coord x * (h/2) := by sorry

theorem formula (hn : 0 < n) (h : ℝ) (u : ℕ) (x : Point n) :
    gridValue h u x = coeff u * radial (point x * ratio h u) * base (point x * ratio h u) ^ u := by sorry

theorem ratio_bound {h : ℝ} (u : ℕ) (hh : 0 ≤ h) (hh' : h ≤ 1) : |ratio h u| ≤ 1 := by sorry

theorem real_near {B : ℝ} (s : Sized B p) {r : ℝ} (hr : |r| ≤ 1) :
    Near B 255 (quant p r,0) (r:ℂ) := by sorry

theorem near_input {B : ℝ} (s : Sized B p) (hn : n ≤ p) (hB : (2:ℝ)^(n+1) ≤ B)
    (x : Point n) {r : ℝ} (hr : |r| ≤ 1) :
    Near B 240 (cmul (digits p x) (quant p r,0)) (point x * r) := by sorry

theorem program_error {B : ℝ} {l : ℕ} (s : Sized B p)
    (hl : B^16 = 2^l) (hb : (2:ℝ)^(4*b) ≤ B) (hn : n ≤ p) (hn' : 0 < n)
    (hB : (2:ℝ)^(n+1) ≤ B) (x : Point n) (u : BitVec b)
    {h r : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (hr : |r| ≤ 1/4) :
    ‖cv (program l (x,u,aux p h r u.toNat)) - (r:ℂ) * gridValue h u.toNat x‖ ≤ err B 3 ∧
      ‖cv (program l (x,u,aux p h r u.toNat))‖ ≤ 1 := by sorry

end FourierSchur.LinearOccupationInput

end
end

-- Small Reflection
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Reflections about full code subspaces using a clean, reversible
validity test. The compiled reflection and its inverse restore the
predicate workspace on every input, including the rejected ones. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.SmallReflection
open Model BitCircuit NandCompiler Control SmallBatch SmallAmplify
open scoped InnerProductSpace
variable {n t G : ℕ} {f : Bits n → Bool} {E : Type} {X : E → Space n}

def weight (b flag : Bool) : ℂ := if b = flag then -1 else 1

theorem weight_norm (b flag : Bool) : ‖weight b flag‖ = 1 := by sorry

def phase (f : Bits n → Bool) (flag : Bool) : UnitaryOn n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun x => scalar (weight (f x) flag) (weight_norm _ _)

theorem phase_apply (f : Bits n → Bool) (flag : Bool) (v : Space n) (x : Bits n) :
    phase f flag v x = weight (f x) flag * v x := by sorry

theorem phase_ket (f : Bits n → Bool) (flag : Bool) (x : Bits n) :
    phase f flag (ket x) = weight (f x) flag • ket x := by sorry

structure Range (X : E → Space n) (f : Bits n → Bool) : Prop where
  support : ∀ v i, f i = false → X v i = 0
  basis : ∀ i, f i = true → ∃ v, X v = ket i

theorem Range.orthogonal (h : Range X f) (z : Space n)
    (hz : ∀ v, ⟪X v,z⟫_ℂ = 0) (i : Bits n) (hi : f i = true) : z i = 0 := by sorry

theorem Range.positive (h : Range X f) : Reflects (phase f false) X := by sorry

theorem Range.negative (h : Range X f) : Marks (phase f true) X := by sorry

def ImplementsOn (U : UnitaryOn n) (a B : ℕ) : Prop :=
  ∃ c : Circuit (n+a), c.length ≤ B ∧ ∀ x, run c (clean n a x) = clean n a (U x)

theorem compile (flag : Bool) (h : Realizes f t G) :
    ImplementsOn (phase f flag) (1+t) (2*G+1) := by sorry

end FourierSchur.SmallReflection

end
end

-- Krovi Compose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A before-and-after pair of circuits. Their layouts, widths and gates
are chosen before the subroutine is given. The middle expression is a single
wire placement of that subroutine. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.Krovi
open Model Control
variable {I : Type} {n k m N M p q : ℕ} {δ : ℝ}

theorem put (h : m ≤ N) :
    ∃ r, ∃ e : Layout N m r, ∀ (c : Circuit m) (v : Space m),
      run (place e c) (ReachPad h v) = ReachPad h (run c v) := by sorry

theorem extend_error {c : Circuit M} {d : Circuit N} {u : Space n} {v : Space k}
    (hn : n ≤ M) (hk : k ≤ M) (h : M ≤ N)
    (hd : ∀ x, run d (ReachPad h x) = ReachPad h (run c x))
    (he : ‖run c (ReachPad hn u) - ReachPad hk v‖ ≤ δ) :
    ‖run d (ReachPad (hn.trans h) u) - ReachPad (hk.trans h) v‖ ≤ δ := by sorry

theorem error_add {c d : Circuit N} {u v w : Space N} {η : ℝ}
    (hc : ‖run c u - v‖ ≤ δ) (hd : ‖run d v - w‖ ≤ η) :
    ‖run (c ++ d) u - w‖ ≤ δ + η := by sorry

theorem wrap {x w : I → Space n} {y z : I → Space k} (hk : k ≤ m)
    (h₁ : Close x y p δ) (h₃ : Close z w q δ) :
    ∃ b r, ∃ e : Layout (n+b) m r, ∃ u v : Circuit (n+b),
      u.length + v.length ≤ p+q ∧
      ∀ c : Circuit m,
        (∀ i, ‖run c (ReachPad hk (y i)) - ReachPad hk (z i)‖ ≤ δ) →
        ∀ i, ‖run (u ++ place e c ++ v) (clean n b (x i)) -
          clean n b (w i)‖ ≤ δ+δ+δ := by sorry

end FourierSchur.Krovi

end
end

-- Schur Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical length-n block of the coherent height-d transform -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SchurSlice
open scoped Classical
open Model Tableaux GateBounds NandCompiler
variable {n d t : ℕ}

def slice {A : Fin (n+1) → Type} (x : A (Fin.last n) → ℂ)
    (j : Σ i, A i) : ℂ := if h : j.1 = Fin.last n then x (h ▸ j.2) else 0

theorem slice_load {A : Fin (n+1) → Type} [∀ i, Fintype (A i)] (E : (Σ i, A i) ↪ Bits t)
    (x : A (Fin.last n) → ℂ) :
    load E (slice x) = ∑ i, x i • ket (E ⟨Fin.last n,i⟩) := by sorry

abbrev Sorted (n d : ℕ) := Coset.Sorted n (Fin d)
abbrev W (n : ℕ) := (FourierCode.code n).wires

def src (x : Word n d → ℂ) (μ : Sorted n d) : Space (W n) :=
  ∑ g : Perm n, Coset.fullJ x μ g • ket ((FourierCode.code n).input ⟨Fin.last n,g⟩)

def dst (x : Word n d → ℂ) (μ : Sorted n d) : Space (W n) :=
  ∑ L : FourierLabel n, CosetJoint.image x μ L.1 L.2.1 L.2.2 •
    ket ((FourierCode.code n).output ⟨Fin.last n,L⟩)

def block (x : Word n d → ℂ) (μ : Sorted n d) : Images n → ℂ :=
  slice (A := fun i : Fin (n+1) => Perm i.val) (Coset.fullJ x μ)

theorem block_qft (x : Word n d → ℂ) (μ : Sorted n d) :
    qft YoungForm.young (block x μ) =
    slice (A:=fun i : Fin (n+1) => FourierLabel i.val) (SchurBasis.pack (CosetJoint.image x μ)) := by sorry

theorem valid (x : Word n d → ℂ) (μ : Sorted n d) :
    (short Main.data n d).valid (src x μ) (dst x μ) := by sorry

theorem block_norm (x : Word n d → ℂ) (μ : Sorted n d) :
    ‖src x μ‖^2 = ∑ g, ‖Coset.fullJ x μ g‖^2 := by sorry

theorem norm_sq (x : Word n d → ℂ) :
    (∑ μ : Sorted n d, ‖src x μ‖^2) = ‖load (SchurCode.code n d).input x‖^2 := by sorry

end FourierSchur.SchurSlice

end
end

-- Schur Variable Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The physical variable-length blocks of the coherent height-d transform -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SchurVariableSlice
open scoped Classical
open Model Tableaux GateBounds NandCompiler
variable {n d t : ℕ} (k : Fin (n+1))

def slice {A : Fin (n+1) → Type} (x : A k → ℂ)
    (j : Σ i, A i) : ℂ := if h : j.1 = k then x (h ▸ j.2) else 0

theorem slice_load {A : Fin (n+1) → Type} [∀ i, Fintype (A i)] (E : (Σ i, A i) ↪ Bits t)
    (x : A k → ℂ) :
    load E (slice k x) = ∑ i, x i • ket (E ⟨k,i⟩) := by sorry

abbrev Sorted (k : Fin (n+1)) (d : ℕ) := Coset.Sorted k.val (Fin d)
abbrev W (n : ℕ) := (FourierCode.code n).wires

def src (x : Word k.val d → ℂ) (μ : Sorted k d) : Space (W n) :=
  ∑ g : Perm k.val, Coset.fullJ x μ g • ket ((FourierCode.code n).input ⟨k,g⟩)

def dst (x : Word k.val d → ℂ) (μ : Sorted k d) : Space (W n) :=
  ∑ L : FourierLabel k.val, CosetJoint.image x μ L.1 L.2.1 L.2.2 •
    ket ((FourierCode.code n).output ⟨k,L⟩)

def block (x : Word k.val d → ℂ) (μ : Sorted k d) : Images n → ℂ :=
  slice k (A := fun i : Fin (n+1) => Perm i.val) (Coset.fullJ x μ)

theorem block_qft (x : Word k.val d → ℂ) (μ : Sorted k d) :
    qft YoungForm.young (block k x μ) =
    slice k (A:=fun i : Fin (n+1) => FourierLabel i.val) (SchurBasis.pack (CosetJoint.image x μ)) := by sorry

theorem valid (x : Word k.val d → ℂ) (μ : Sorted k d) :
    (short Main.data n d).valid (src k x μ) (dst k x μ) := by sorry

theorem block_norm (x : Word k.val d → ℂ) (μ : Sorted k d) :
    ‖src k x μ‖^2 = ∑ g, ‖Coset.fullJ x μ g‖^2 := by sorry

theorem norm_sq (x : Word k.val d → ℂ) :
    (∑ μ : Sorted k d, ‖src k x μ‖^2) = ‖load (SchurCode.code k.val d).input x‖^2 := by sorry

end FourierSchur.SchurVariableSlice

end
end

-- Small Convert Bridge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Enclose a norm-approximate circuit in two exact changes of encoding
without increasing its error. Circuit length is independent of padding. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace FourierSchur.SmallConvert
open Model NandCompiler
variable {X : Type} {n m k N p q : ℕ}
variable {x y : X → Space n} {u : X → Space m} {v : X → Space k}

theorem enclose (s : Reach x u p) (t : Reach v y q)
    (a : m ≤ N) (b : k ≤ N) (c : Circuit N) (err : X → ℝ)
    (he : ∀ i, ‖run c (ReachPad a (u i))-ReachPad b (v i)‖ ≤ err i) :
    ∃ z, ∃ d : Circuit (n+z), d.length ≤ p+c.length+q ∧
      ∀ i, ‖run d (clean _ z (x i))-clean _ z (y i)‖ ≤ err i := by sorry

end FourierSchur.SmallConvert

end
end

-- Small Digits Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Serial composition with independent gate and width accounting, and
an error proportional to the norm of the original input. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section
namespace FourierSchur.SmallDigits
open Model
variable {n m t N M G H : ℕ} {δ ε : ℝ} {X : Type}
  {x : X → Space n} {y : X → Space m} {z : X → Space t} {r : X → ℝ}

def Runs (x : X → Space n) (y : X → Space m) (r : X → ℝ) (N G : ℕ) (δ : ℝ) : Prop :=
  ∃ hi : n ≤ N, ∃ ho : m ≤ N, ∃ c : Circuit N, c.length ≤ G ∧
    ∀ v, ‖run c (ReachPad hi (x v)) - ReachPad ho (y v)‖ ≤ δ * r v

theorem Runs.pad (h : Runs x y r N G δ) (hN : N ≤ M) : Runs x y r M G δ := by sorry

theorem Runs.thenRun (h : Runs x y r N G δ) (g : Runs y z r M H ε) :
    Runs x z r (max N M) (G+H) (δ+ε) := by sorry

theorem Runs.exactEnd (h : Runs x y r N G δ) (ht : t ≤ N)
    (d : Circuit N) (hd : d.length ≤ H)
    (ed : ∀ (hm : m ≤ N) v, run d (ReachPad hm (y v)) = ReachPad ht (z v)) :
    Runs x z r N (G+H) δ := by sorry

theorem Runs.inverse (h : Runs x y r N G δ) : Runs y x r N G δ := by sorry

end FourierSchur.SmallDigits

end
end

-- Small Layer Compose
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Serial composition of two approximate circuits and a final exact
clean-up, sharing a common work register of prescribed width. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section
namespace FourierSchur.SmallLayer
open Model
variable {m n t : ℕ} {δ ε : ℝ} {I : Type}

theorem compose_layer (r : I → ℝ) (X : I → Space n)
    (Z Y : I → Space m) (hy : m ≤ n) (hc : m+t ≤ n)
    (b : Circuit n) (a : Circuit (m+t)) (e : Circuit m)
    (hb : ∀ x, ‖run b (X x) - ReachPad hy (Z x)‖ ≤ δ * r x)
    (ha : ∀ x, ‖run a (clean m t (Z x)) - clean m t (Y x)‖ ≤ ε * r x) :
    ∃ c : Circuit n, c.length = b.length + a.length + e.length ∧
      ∀ x, ‖run c (X x) - ReachPad hy (run e (Y x))‖ ≤ (δ + ε) * r x := by sorry

end FourierSchur.SmallLayer

end
end

-- Coset Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. Reversible conversion of permutation image lists

The coset circuit stores images up to the next power of two and fixes
every unused point. The Fourier input holds n genuine images in a frame
with a leading length register and three extra fields per record.
Both directions need only constant bits and static wiring.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.CosetFrame
open Model BitCircuit RoutingCircuit FisherParallel
open NandCompiler (ket)
open Coset (Perm)
open CosetCode (Addr address images w m)
open GateBounds (bits)

variable {n : ℕ}

def source (g : Perm n) : Bits (m n) := code (images g)

def target (g : Perm n) : Bits (FourierCode.code n).wires :=
  (FourierCode.code n).input ⟨Fin.last n,g⟩

theorem wire {X : Type} {a b : ℕ} (x : X → Bits a) (y : X → Bits b)
    (h : ∀ k, (∃ c, ∀ i, y i k = c) ∨ (∃ j, ∀ i, y i k = x i j)) :
    From (fun i => Raw.mk (x i)) (fun i => Raw.mk (y i)) (b*2) := by sorry

theorem source_bit (g : Perm n) (i : Addr n) (j : Fin (width (Addr n))) :
    source g (loc (Addr n) (width (Addr n)) (i,j)) = (images g i).val.testBit j.val := by sorry

theorem target_bit (g : Perm n) (p : Fin (n*4+1)) (j : Fin (bits (n+1))) :
    target g (finProdFinEquiv (p,j)) =
      (FourierCode.fields (FourierCode.images (n:=n) ⟨Fin.last n,g⟩) p).val.testBit j.val := by sorry

theorem slot (g : Perm n) (i : Fin n) (z : Fin 4) (j : Fin (bits (n+1))) :
    target g (finProdFinEquiv ((finProdFinEquiv (i,z)).succ,j)) =
      (if z = 0 then (g i).val else 0).testBit j.val := by sorry

theorem forward (n : ℕ) :
    From (fun g : Perm n => Raw.mk (source g)) (fun g => Raw.mk (target g))
      ((FourierCode.code n).wires * 2) := by sorry

theorem backward (n : ℕ) :
    From (fun g : Perm n => Raw.mk (target g)) (fun g => Raw.mk (source g))
      (m n * 2) := by sorry

theorem source_width (n : ℕ) : m n ≤ 2*n*bits (n+1) := by sorry

theorem target_width (n : ℕ) : (FourierCode.code n).wires ≤ 5*n*bits (n+1) := by sorry

theorem convert (n : ℕ) :
    Reach (fun g : Perm n => ket (code (images g)))
      (fun g => ket ((FourierCode.code n).input ⟨Fin.last n,g⟩))
      (2709*n*Nat.clog 2 (n+1)) := by sorry

theorem inverse (n : ℕ) :
    Reach (fun g : Perm n => ket ((FourierCode.code n).input ⟨Fin.last n,g⟩))
      (fun g => ket (code (images g))) (2709*n*Nat.clog 2 (n+1)) := by sorry

end FourierSchur.CosetFrame

end
end

-- Interaction Layer Evolve Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Static copies, projections and constant bits realized using a single
pair of shared constants in each direction. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.InteractionLayerEvolve
open Model BitCircuit RoutingCircuit
open NandCompiler (ket join left right join_left join_right)

variable {X : Type} {n m k : ℕ} {x : X → Bits n} {y : X → Bits m} {z : X → Bits k}

def Copies (x : X → Bits n) (y : X → Bits m) :=
  ∀ j, (∃ i, ∀ a, y a j = x a i) ∨ (∃ b, ∀ a, y a j = b)

namespace Copies

theorem refl (x : X → Bits n) : Copies x x := by sorry

theorem const (x : X → Bits n) (b : Bits m) : Copies x (fun _ => b) := by sorry

theorem trans (hy : Copies x y) (hz : Copies y z) : Copies x z := by sorry

theorem fst (x : X → Bits n) (y : X → Bits m) : Copies (fun a => join (x a) (y a)) x := by sorry

theorem snd (x : X → Bits n) (y : X → Bits m) : Copies (fun a => join (x a) (y a)) y := by sorry

theorem pair (hy : Copies x y) (hz : Copies x z) : Copies x (fun a => join (y a) (z a)) := by sorry

variable {ι A : Type} [Fintype ι] [Encoding A]

theorem get (f : X → ι → A) (i : ι) :
    Copies (fun a => code (f a)) (fun a => code (f a i)) := by sorry

theorem tab (f : X → ι → A) (h : ∀ i, Copies x (fun a => code (f a i))) :
    Copies x (fun a => code (f a)) := by sorry

structure Reg (n : ℕ) where
  bits : Bits n

instance : Encoding (Reg n) where
  width := n
  code := Reg.bits
  inj := by rintro ⟨a⟩ ⟨b⟩ rfl; rfl

theorem assemble (h : Copies x y) :
    From (fun a => Reg.mk (x a)) (fun a => Reg.mk (y a)) 2 := by sorry

theorem reach (h : Copies x y) (g : Copies y x) :
    Reach (fun a => ket (x a)) (fun a => ket (y a)) (768 + 3 * (n+m)) := by sorry

end Copies
end FourierSchur.InteractionLayerEvolve

end
end

-- Schur Front Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 3.1. Converting the physical input to the packed coset data -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurFront
open Model NandCompiler GateBounds BitCircuit RoutingCircuit
open LabelConversion (Packed)
open Tableaux (Word)
open scoped Classical

variable {n d : ℕ}

abbrev UnitInput (n d : ℕ) :=
  {x : Word n d → ℂ // ‖load (SchurCode.code n d).input x‖ = 1}

def letters (a : Word n d → ℂ) : Space (CosetCode.n n d) :=
  ∑ x, a x • ket (code x)

theorem packed_input (x : Word n d) :
    (SchurCode.code n d).input x =
      Reach.leading (SchurCode.code n d).wires (code (Packed.mk x)) := by sorry

theorem trim (n d : ℕ) :
    Reach (fun x : Word n d => ket ((SchurCode.code n d).input x))
      (fun x => ket (code (Packed.mk x))) (4*n*bits n) := by sorry

theorem repack (n d : ℕ) :
    Reach (fun x : Word n d => ket (code (Packed.mk x)))
      (fun x => ket (code x)) (6*n*bits d) := by sorry

theorem word (n d : ℕ) :
    Reach (fun x : Word n d => ket ((SchurCode.code n d).input x))
      (fun x => ket (code x)) (4*n*bits n+6*n*bits d) := by sorry

theorem input_expansion (a : Word n d → ℂ) :
    load (SchurCode.code n d).input a =
      ∑ i, a i • ket ((SchurCode.code n d).input i) := by sorry

theorem input (n d : ℕ) :
    Reach (fun a : UnitInput n d => load (SchurCode.code n d).input a.val)
      (fun a => letters a.val) (4*n*bits n+6*n*bits d) := by sorry

theorem letters_norm (a : UnitInput n d) : ‖letters a.val‖ = 1 := by sorry

end FourierSchur.SchurFront

end
end

-- Schur Rewrite Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. A reversible rearrangement of variable-length Schur labels -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SchurRewrite
open BitCircuit RoutingCircuit
open LabelConversion (Packed pack_cost_zero unpack_cost_zero)
open SchurTrim (Layout)
open GateBounds (bits)
variable {l a : ℕ}

abbrev Cells (l : ℕ) := Packed l (Fin l × Fin l)
abbrev Header (l : ℕ) := Fin (l+1) × Cells l × Cells l

def first (x : Layout l a) : Cells l := ⟨fun i => (x.2.1.data i).1⟩

def save (x : Layout l a) : Header l × Layout l a :=
  ((x.1, first x, x.2.2), (x.1, x.2.1, first x))

theorem first_wires : From (fun x : Layout l a => x) first 0 := by sorry

theorem save_wires : From (fun x : Layout l a => x) save 0 := by sorry

theorem undo_wires : From (@save l a) (fun x => x) 0 := by sorry

theorem price (l a : ℕ) [NeZero l] :
    192*(0+0)+3*(width (Layout l a)+width (Header l × Layout l a)) ≤
      100*l*(bits (l+1)+bits a) := by sorry

theorem rearrange (l a : ℕ) [NeZero l] :
    Reach (fun x : Layout l a => NandCompiler.ket (code x))
      (fun x => NandCompiler.ket (code (save x))) (100*l*(bits (l+1)+bits a)) := by sorry

end FourierSchur.SchurRewrite

end
end

-- Schur Trim
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 3.1. A single clean circuit removes capacity padding -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
namespace FourierSchur.SchurTrim
open Model NandCompiler BitCircuit
variable {n d : ℕ}

theorem padded_code (x : Label n d) :
    code (padded x) = join (code x.1)
      ((SchurCode.code n (d+n)).output
        (SchurPadLabel.extend (Nat.le_of_lt_succ x.1.isLt) x.2)) := by sorry

variable [NeZero n] [NeZero d]

theorem trim (hn : 2 ≤ n) (_hd : 2 ≤ d) :
    Reach (fun x : Label n d => ket (join (code x.1)
      ((SchurCode.code n (d+n)).output
        (SchurPadLabel.extend (Nat.le_of_lt_succ x.1.isLt) x.2))))
      (fun x => ket (code (out x))) (budget n d) := by sorry

end FourierSchur.SchurTrim

end
end

-- Small Young Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Resolve the two-cell support of a Young generator into an
unordered pair, a nonnegative axial distance and an orientation bit. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallYoung

open Model NandCompiler BitCircuit RoutingCircuit
open GateBounds (bits)
variable {k : ℕ}

abbrev Coord (k : ℕ) := Fin k × Fin k
abbrev Pair (k : ℕ) := Coord k × Coord k
abbrev w (k : ℕ) := bits k + 2

def ax (q : Pair k) : ℤ :=
  ((q.2.2.val : ℤ) - q.2.1.val) - ((q.1.2.val : ℤ) - q.1.1.val)

def wide (i : Fin k) : BitVec (w k) := (toBits i).setWidth (w k)
def plus (q : Pair k) := wide q.2.2 + wide q.1.1
def side (q : Pair k) := (plus q).ult (plus q.swap)
def mag (q : Pair k) :=
  if side q then plus q.swap - plus q else plus q - plus q.swap
def order (q : Pair k) := if side q then q.swap else q
def frame (q : Pair k) := (order q,mag q,side q)

theorem plus_val (q : Pair k) : (plus q).toNat = q.2.2.val + q.1.1.val := by sorry

theorem negative (q : Pair k) : side q = true ↔ ax q < 0 := by sorry

theorem mag_val (q : Pair k) : (mag q).toNat = (ax q).natAbs := by sorry

theorem ax_swap (q : Pair k) : ax q.swap = -ax q := by sorry

theorem frame_swap (q : Pair k) (h : ax q ≠ 0) :
    frame q.swap = (order q,mag q,!side q) := by sorry

theorem wide_cost (k : ℕ) : HasCost (@wide k) (w k*2) := by sorry

set_option maxHeartbeats 550000 in
theorem frame_cost (k : ℕ) :
    From (fun q : Pair k => q) frame (1000*(bits k+3)^3) := by sorry

theorem unframe_cost (k : ℕ) :
    From frame (fun q : Pair k => q) (width (Pair k)*3) := by sorry

def preprocessing (k : ℕ) := 1000000*(bits k+3)^3

theorem prepare (k : ℕ) :
    Reach (fun q : Pair k => ket (code q))
      (fun q => ket (code (frame q))) (preprocessing k) := by sorry

end FourierSchur.SmallYoung

end
end

-- Tensor Pair Wire Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Apply a fixed finite table to a whole register at once -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
namespace FourierSchur.TensorPairWire
open BitCircuit RoutingCircuit
open RoutingRecord (Word)
open SortedJoin (width_word code_word)
variable {l m w : ℕ} {A B : Type} [Encoding A] [Encoding B]

def digits (w : ℕ) (x : A) : Model.Bits w :=
  fun i => if h : i.val < width A then code x ⟨i.val,h⟩ else false

def encode (w : ℕ) (x : A) : Word w := ((RefineSort.packed w).symm (digits w x)).toFin

theorem bit (x : A) (j : Fin (width (Word w))) :
    code (encode w x) j = if h : j.val < width A then code x ⟨j.val,h⟩ else false := by sorry

theorem small_bit (h : width A ≤ w) (x : A) (j : Fin (width A)) :
    code (encode w x) (Fin.castLE (h.trans_eq (width_word w).symm) j) = code x j := by sorry

theorem encode_inj (h : width A ≤ w) : Function.Injective (encode w (A:=A)) := by sorry

theorem encode_cost (w : ℕ) (A : Type) [Encoding A] :
    HasCost (encode w (A:=A)) (w*2) := by sorry

def lookup (f : A → B) (v : Word w) :=
  if h : ∃ x : A, encode w x = v then encode w (f h.choose) else v

theorem hit (f : A → B) (ha : width A ≤ w) (x : A) :
    lookup f (encode w x) = encode w (f x) := by sorry

def charge (m l w : ℕ) := 2 + l*(w*2) + (m+l)*SparseLookup.rate w

def rows (w : ℕ) (e : Fin m ≃ A) (f : A → B) : SparseLookup.Table w m :=
  fun i => (encode w (e i), encode w (f (e i)))

theorem table (e : Fin m ≃ A) (f : A → B) (ha : width A ≤ w) (hs : m+l ≤ 8*2^w) :
    HasCost (fun x : Fin l → A => fun i => encode w (f (x i))) (charge m l w) := by sorry

theorem evaluate (e : Fin m ≃ A) (f : A → B)
    (ha : width A ≤ w) (hb : width B ≤ w) (hs : m+l ≤ 8*2^w) :
    HasCost (fun x : Fin l → A => fun i => f (x i)) (charge m l w) := by sorry

end FourierSchur.TensorPairWire

end
end

-- Query Physical Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A local query with charged tensor powers and entangled spectators
A tensor-power library is a predicate on the actual subcircuits, including
their embedding and inverse variants. Its physical cost may be charged
separately from that of the slot compiler. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPhysical
open Model Control GridFlagAux

variable {n a k t G R : ℕ} {δ : ℝ}

abbrev Library := ∀ n : ℕ, ℕ → Circuit n → Prop

def Priced (lib : Library) (R : ℕ) : Prop :=
  ∀ n b c, lib n b c → c.length ≤ b^2*R

/-- The transcript covers every gate. A library call is charged at its
own dimension, including uncomputation. -/
inductive Billed (lib : Library) {n : ℕ} : Circuit n → ℕ → List ℕ → Prop
  | gates (c : Circuit n) : Billed lib c c.length []
  | call {b : ℕ} {c : Circuit n} (hc : lib n b c) : Billed lib c 0 [b]
  | seq {c d : Circuit n} {g h : ℕ} {l m : List ℕ} (hc : Billed lib c g l)
      (hd : Billed lib d h m) : Billed lib (c++d) (g+h) (l++m)

def squares (l : List ℕ) := (l.map fun b => b^2).sum

theorem squares_append (l m : List ℕ) : squares (l++m) = squares l + squares m := by sorry

theorem priced {lib : Library} (hr : Priced lib R) {c : Circuit n} {l : List ℕ}
    (hc : Billed lib c G l) : c.length ≤ G + squares l * R := by sorry

def wires (e : Layout n k t) (a : ℕ) : Layout (n+a) (k+a) t :=
  promote (nest (flat n a) e) (turn (flat t a))

theorem split_wires (e : Layout n k t) (x : Space (n+a)) (u : Bits t) (v : Bits a) :
    split (flat k a) (split (wires e a) x u) v =
      split e (split (flat n a) x v) u := by sorry

theorem split_clean (e : Layout n k t) (x : Space n) (u : Bits t) :
    split (wires e a) (clean n a x) u = clean k a (split e x u) := by sorry

theorem lift_bound (e : Layout n k t) (x y : Space n) (c : Circuit (k+a))
    (hδ : 0 ≤ δ)
    (h : ∀ z, ‖run c (clean k a (split e x z)) - clean k a (split e y z)‖ ≤
      δ * ‖split e x z‖) :
    ‖run (place (wires e a) c) (clean n a x) - clean n a y‖ ≤ δ * ‖x‖ := by sorry

/-- A slot compiler is required only on the designated local vector pairs. -/
def Compiles (lib : Library) (spec : Space k → Space k → Prop)
    (B : ℕ) (D : ℝ) (δ : ℝ) : Prop :=
  ∃ a ≤ B, ∃ c : Circuit (k+a), ∃ g ≤ B, ∃ l : List ℕ, squares l ≤ B ∧
    (∀ b ∈ l, (b:ℝ) ≤ D) ∧ Billed lib c g l ∧
    ∀ x y, spec x y → ‖run c (clean k a x) - clean k a y‖ ≤ δ * ‖x‖

theorem lift {lib : Library} (hr : Priced lib R) (hδ : 0 ≤ δ)
    {spec : Space k → Space k → Prop} {D : ℝ} (hc : Compiles lib spec G D δ)
    (e : Layout n k t) {X : Type} {x y : X → Space n} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hp : ∀ i z, spec (split e (x i) z) (split e (y i) z)) :
    ∃ l : List ℕ, squares l ≤ G ∧ (∀ b ∈ l, (b:ℝ) ≤ D) ∧ Close x y (G + squares l*R) δ := by sorry

end FourierSchur.QueryPhysical

end
end

-- Refine End Back
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2, the sorted-key branch with a spectator tableau -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.RefineEnd
open RefineCode Model BitCircuit RoutingCircuit NandCompiler Control
open FisherParallel (Raw)
open GridFlagAux (turn pack_turn code_pair)
open ShuffleLift (slot slot_ket)
open Tableaux (SYT)
open scoped Classical
variable {n d h b : ℕ} {X I J : Type} [Encoding I] [Encoding J]

theorem prefix_code (x : I) (y : J) :
    slot (turn (flat (width I) (width J))) (code x) (ket (code y)) = ket (code (x,y)) := by sorry

theorem zero_end :
    Reach (source (n:=n) (d:=d)) (fun l => ket (code (data l)))
      (384 + 3*(width (Data n d)+width (Tab n)+width (Data n d))) := by sorry

theorem cycle (l : X → Label n d) (T : X → Tab n) (K : X → Keys n h) :
    Reach (fun x => ket (code (T x,data (l x),K x)))
      (fun x => ket (code (data (l x),K x,T x)))
      (3*(width (Tab n)+(width (Data n d)+width (Keys n h))+
        (width (Data n d)+(width (Keys n h)+width (Tab n))))) := by sorry

theorem flip (l : X → Label n d) (T : X → Tab n) :
    Reach (fun x => ket (join (code (data (l x))) (code (T x))))
      (fun x => ket (code (T x,data (l x))))
      (3*(width (Data n d)+width (Tab n)+(width (Tab n)+width (Data n d)))) := by sorry

abbrev Entry (n d : ℕ) := Σ l : Label n d, SYT l.1

theorem backward (g : Label n d → Keys n h → ℂ)
    (hg : Reach (fun l => ket (code (data l))) (fun l => ∑ K, g l K • ket (code (data l,K))) b) :
    Reach target (fun l => ∑ T : SYT l.1, ((Canonical.vectors l.1 l.2).coeff T:ℂ) •
      ∑ K, g l K • ket (code (data l,K,tab T))) (b+fee n d h) := by sorry

end FourierSchur.RefineEnd

end
end

-- Routed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate charges with unrestricted clean workspace -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open Model NandCompiler Control GridFlagAux ShuffleLift
variable {X : Type} {n m l N t k : ℕ} {δ ε B C : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space l}

def Routed (x : X → Space n) (y : X → Space m) (B δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, (c.length : ℝ) ≤ B ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem Close.routed (h : Close x y k δ) : Routed x y k δ := by sorry

namespace Routed

theorem trans (h : Routed x y B δ) (h' : Routed y z C ε) : Routed x z (B+C) (δ+ε) := by sorry

theorem extract {w : X → Space n} (h : Routed x w B δ) :
    ∃ a, ∃ c : Circuit (n+a), (c.length:ℝ) ≤ B ∧
      ∀ i, ‖run c (clean n a (x i)) - clean n a (w i)‖ ≤ δ := by sorry

end Routed
end FourierSchur

end
end

-- Small Young Place
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Lifting a local operation to noncontiguous wires without
permuting the inactive registers or allocating any extra copies. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallYoung
open Model Control GridFlagAux ShuffleLift NandCompiler
variable {N n t B : ℕ} {I : Type}

def grow (e : Layout N n t) (a : ℕ) : Layout (N+a) (n+a) t :=
  promote (nest (flat N a) e) (turn (flat t a))

theorem grow_pack (e : Layout N n t) (a : ℕ) (z : Bits t) (x : Bits n) (p : Bits a) :
    pack (grow e a) z (join x p) = join (pack e z x) p := by sorry

theorem grow_pad (e : Layout N n t) (a : ℕ) (z : Bits t) (v : Space n) :
    clean N a (slot e z v) = slot (grow e a) z (clean n a v) := by sorry

theorem place_local {x y : I → Space n} (h : Reach x y B)
    (e : Layout N n t) (z : I → Bits t) :
    Reach (fun i => slot e (z i) (x i)) (fun i => slot e (z i) (y i)) B := by sorry

end FourierSchur.SmallYoung

end
end

-- Count Coordinates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. The bit-level permutation acts on the two initialized modes
with the scalar phase and the shear error measured in the physical norm. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CountCoordinates
open Model Control BitCircuit CountGate CountScalar
open OccupationSigned GridFlagAux ShearGatesPhysical ShearGatesNumbers ShearGatesDigits
open BinaryQFT (label label_val)
open CountVacuum (at_pack)
open NandCompiler (quantum)
open scoped Matrix.Norms.L2Operator

variable {q : ℕ}

theorem binary (x : BitVec q) : label q (code x) = toMod q x := by sorry

theorem scalar_at (u : ℕ) (x : Word q) :
    signedState q u (code x) =
      CountCells.one u (grid 1 q (lift q x) (0,0)) := by sorry

def state (q u : ℕ) := CountVacuum.tensor (signedState q u) (signedState q 0)

theorem state_at (u : ℕ) (k : Label 1 q) :
    state q u (CountGate.index q k) = pair u k := by sorry

theorem phase (hq : 2 ≤ q) {z : ℂ} (hz : ‖z‖ = 1) {A : Mat 1}
    (ha : ‖A - op z‖ ≤ Grid.spacing (2^q) ^ 2) (u l : ℕ) (hu : u ≤ l) :
    ‖quantum (perm A q) (state q u) - z^u • state q u‖ ^ 2 ≤
      FiniteShears.squaredBound 1 l (Grid.spacing (2^q)) := by sorry

end FourierSchur.CountCoordinates

end
end

-- Shear Gates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma E.3 at gate level

One circuit works for all strings. Correctness on promised inputs holds
for every finite reference, control superposition, cutoff and conditional
wave. The exact inverse is the reversed gate list with adjoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.ShearGates

open Model Matrix ShearGatesWords ShearGatesNumbers ShearGatesPhysical
open ShearGatesBudget ShearGatesAccuracy ShearGatesHorner ShearGatesReference
open scoped Matrix.Norms.L2Operator

variable {τ B : ℝ} {n p κ d : ℕ}

/-- A single physical gate list and its clean action. The promise applies
only to controls with nonzero weight. -/
def Certified (κ : ℕ) (F : Block n p → Mat n)
    (valid : Block n p → Mat n → Prop) (B : ℝ) : Prop :=
  ∃ a : ℕ, (a:ℝ) ≤ B ∧ ∃ c : Circuit (size n p (2*κ) + a),
    (c.length:ℝ) ≤ B ∧ ((dagger c).length:ℝ) ≤ B ∧
    Bennett.BothWays c (bitPerm F (2*κ)) ∧
    ∀ (R : Type) [Fintype R] (U : Block n p → Mat n)
      (s : Finset (Levels n)) (l : ℕ), (∀ u ∈ s, ∑ i, u i ≤ l) →
    ∀ (α : R → Block n p → ℂ), (∑ r, ∑ h, ‖α r h‖ ^ 2 = 1) →
    ∀ (x : R → Block n p → Levels n → ℂ),
      (∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖ ^ 2 = 1) →
      (∀ r h, α r h ≠ 0 → valid h (U h)) →
    ∑ r, ‖run c (clean _ a (prepared (2*κ) s α x r)) -
      clean _ a (transformed (2*κ) s α x U r)‖ ^ 2 ≤
        FiniteShears.squaredBound n l (Grid.spacing (2^(2*κ)))

def Supplied (κ d : ℕ) (x : Block n p) (U : Mat n) : Prop :=
  U ∈ unitaryGroup (Fin n) ℂ ∧ ‖decode d x - U‖ ≤ Grid.spacing (2^(2*κ)) ^ 2

def Hamiltonian (d : ℕ) (x : Block n p) (U : Mat n) : Prop :=
  IsSelfAdjoint (decode d x) ∧ ‖decode d x‖ ≤ 1 ∧ U = target d x

theorem certify (hk : 2 ≤ κ) {F : Block n p → Mat n} {valid : Block n p → Mat n → Prop}
    (h : Physical (2*κ) F B)
    (ha : ∀ x U, valid x U → U ∈ unitaryGroup (Fin n) ℂ ∧
      ‖F x - U‖ ≤ Grid.spacing (2^(2*κ)) ^ 2) :
    Certified κ F valid B := by sorry

theorem supplied (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
      Certified (n:=n) (p:=p) κ (decode d) (Supplied κ d) (budget C τ n p κ) := by sorry

theorem lemma_E_3 (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
      Certified (n:=n) (p:=p) κ (control κ d (work p κ d)) (Hamiltonian d)
        (budget C τ n p κ) := by sorry

end FourierSchur.ShearGates

end
end

-- Shear End Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3, occupation action on the finite degree cutoff

Closure is proved using the coordinate raising formula. The three
continuous shears give exact preservation of the coefficient norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearEndAction

open Finset Matrix MeasureTheory Shears ShearGradient ShearTranslation ShearCells
open ThreeModular FiniteShears ShearGatesReference ShearGatesNumbers ShearGatesFactors
open scoped Classical InnerProductSpace

variable {n l : ℕ}

abbrev Z (n : ℕ) := Signals (Fin n) → ℂ
abbrev Coeff (n : ℕ) := Levels n → ℂ

def cutoff (n l : ℕ) : Finset (Levels n) :=
  (Fintype.piFinset (fun _ => range (l+1))).filter
    (fun u => (∑ i, u i) ≤ l ∧ ∀ i, u (Sum.inr i) = 0)

theorem mem {u : Levels n} :
    u ∈ cutoff n l ↔ (∑ i, u i) ≤ l ∧ ∀ i, u (Sum.inr i) = 0 := by sorry

theorem aux (n l : ℕ) : EmptyAux (cutoff n l) := by sorry

theorem degree (u : Levels n) (hu : u ∈ cutoff n l) : ∑ i, u i ≤ l := by sorry

def space (n l : ℕ) : Submodule ℂ (Z n → ℂ) where
  carrier := {f | ∃ x : Coeff n, wave (cutoff n l) x = f}
  zero_mem' := by
    refine ⟨0, ?_⟩
    funext z
    simp [wave]
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨x+y, ?_⟩
    funext z
    simp only [wave, Pi.add_apply, add_mul, sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    refine ⟨c • x, ?_⟩
    funext z
    simp only [wave, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem basis (u : Levels n) (hu : u ∈ cutoff n l) : array u ∈ space n l := by sorry

theorem linear_combination {s : Finset (Levels n)} (x : Coeff n) (T : Z n → Z n)
    (h : ∀ u ∈ s, (array u ∘ T) ∈ space n l) : wave s x ∘ T ∈ space n l := by sorry

theorem raised (i : Coordinate n) {u : Levels n} (hu : u ∈ cutoff n l) :
    raiseAt (Sum.inl i) u ∈ cutoff n (l+1) := by sorry

theorem multiplied (i : Coordinate n) {f : Z n → ℂ} (hf : f ∈ space n l) :
    (fun z : Z n => z (Sum.inl i) * f z) ∈ space n (l+1) := by sorry

def exactMap (U : Mat n) : ThreeModular.Map (Signals (Fin n)) :=
  chain (rows (-(U.map star))) (rows Uᵀ)

theorem coordinates {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (z : Z n) (i : Coordinate n) :
    exactMap U z (Sum.inl i) = ∑ j, U j i.2 * z (Sum.inl (i.1,j)) := by sorry

theorem joined (z : Z n) : join (ShearTranslation.split z) = z := by sorry

theorem vacuum_fixed {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) :
    vacuum ∘ exactMap U = (vacuum : Z n → ℂ) := by sorry

theorem decompose {u : Levels n} (hu : u ∈ cutoff n l) (hz : u ≠ 0) :
    ∃ i : Coordinate n, ∃ v : Levels n, u = raiseAt (Sum.inl i) v ∧
      v ∈ cutoff n (l-1) ∧ 0 < l := by sorry

theorem raised_image {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ)
    (i : Coordinate n) (v : Levels n) (h : array v ∘ exactMap U ∈ space n l) :
    array (raiseAt (Sum.inl i) v) ∘ exactMap U ∈ space n (l+1) := by sorry

theorem image_basis {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ)
    (u : Levels n) (h : u ∈ cutoff n l) : array u ∘ exactMap U ∈ space n l := by sorry

open CellPermutation

theorem wave_norm (s : Finset (Levels n)) (x : Coeff n) :
    MemLp (wave s x) 2 volume ∧ (∫ z, energy (wave s x) z) = ∑ u ∈ s, ‖x u‖ ^ 2 := by sorry

theorem preserving {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (exactMap U) volume volume := by sorry

theorem equality {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ)
    {s : Finset (Levels n)} {x y : Coeff n} (he : wave s y = wave s x ∘ exactMap U) :
    input s y = ideal U s x ∧ ∑ u ∈ s, ‖y u‖^2 = ∑ u ∈ s, ‖x u‖^2 := by sorry

theorem action {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (l : ℕ) (x : Coeff n) :
    ∃ y : Coeff n, input (cutoff n l) y = ideal U (cutoff n l) x ∧
      ∑ u ∈ cutoff n l, ‖y u‖^2 = ∑ u ∈ cutoff n l, ‖x u‖^2 := by sorry

theorem unique {s : Finset (Levels n)} {x y : Coeff n} (h : input s x = input s y) :
    ∀ u ∈ s, x u = y u := by sorry

end FourierSchur.ShearEndAction

end
end

-- Shear Gates Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Packing the two arrays with a reference

The reference and retained control are indexed together with the
occupied array. The vacuum is a separate factor. Tensoring and adding
clean arithmetic workspace preserves the product of the two norms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.ShearGatesTensor

open Finset Model Matrix ShearGatesWords ShearGatesNumbers ShearGatesPhysical
open ShearGatesReference ShearGatesFactors

variable {R : Type} [Fintype R] {n p q a : ℕ}

abbrev Joint (R : Type) (b : ℕ) := PiLp 2 (fun _ : R => Space b)
abbrev Data (R : Type) (n p q : ℕ) := EuclideanSpace ℂ (R × Block n p × GridCode n q)

def tensor (a : ℕ) (y : Data R n p q) (v : ArrayState n q) :
    Joint R (size n p q + a) :=
  WithLp.toLp 2 (fun r => clean (size n p q) a (vector (p:=p) (q:=q)
    (fun h z => y (r,h,z.1) * v z.2)))

omit [Fintype R] in
theorem tensor_apply (y : Data R n p q) (v : ArrayState n q) (r : R) :
    tensor a y v r = clean (size n p q) a (vector (p:=p) (q:=q)
      (fun h z => y (r,h,z.1) * v z.2)) := by sorry

theorem tensor_norm (a : ℕ) (y : Data R n p q) (v : ArrayState n q) :
    ‖tensor a y v‖ = ‖y‖ * ‖v‖ := by sorry

theorem tensor_difference (a : ℕ) (y z : Data R n p q) (v w : ArrayState n q) :
    tensor a z v - tensor a y w = tensor a z (v - w) + tensor a (z - y) w := by sorry

theorem tensor_bound (a : ℕ) (y z : Data R n p q) (v w : ArrayState n q) {δ : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hy : ‖z - y‖ ≤ δ) (hv : ‖v - w‖ ≤ δ) :
    ‖tensor a z v - tensor a y w‖ ≤ 2*δ := by sorry

def data (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) : Data R n p q :=
  WithLp.toLp 2 (fun z => α z.1 z.2.1 * average q (occupied s (x z.1 z.2.1)) z.2.2)

def desired (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (U : Block n p → Mat n) : Data R n p q :=
  WithLp.toLp 2 (fun z => α z.1 z.2.1 *
    average q (occupied s (x z.1 z.2.1) ∘ FiniteShears.rows (U z.2.1)ᵀ) z.2.2)

theorem pack_input {s : Finset (Levels n)} (hs : EmptyAux s) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (r : R) :
    tensor a (data q s α x) (empty n q) r = clean _ a (prepared q s α x r) := by sorry

theorem pack_output {s : Finset (Levels n)} (hs : EmptyAux s) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (U : Block n p → Mat n)
    (hu : ∀ r h, α r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ) (r : R) :
    tensor a (desired q s α x U) (empty n q) r = clean _ a (transformed q s α x U r) := by sorry

end FourierSchur.ShearGatesTensor

end
end

-- C Two Output
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The inverse block read before using the current bit -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoOutput
open CTwoBase CTwoRow CTwoStability CTwoSystem CTwoSweep CTwoPrecision Finset
open CTwoRound (Kernel decode)
variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (K : Kernel ι (precision L)) (T : Data m ι (precision L)) (p : Fin m → Bool)

/-- At the meeting site both roundings are charged. Other sites have only one. -/
def total (i j : Fin m) : Block ι :=
  (if j ≤ i then debt K T p false j else 0) + (if i ≤ j then debt K T p true j else 0)

def center (i : Fin m) : Block ι :=
  decode (diag T i none) - decode (corr K T p false i) - decode (corr K T p true i)

theorem total_small (h : Stable (band T) L) (hs : Size m ι L) (i : Fin m) :
    Small L (total K T p i) univ := by sorry

theorem off_center (d : Bool) {i j : Fin m} (h : pos d j < pos d i) :
    diagonal (band T) p (Ici i) j + total K T p i j =
      decode (diag T j (select d p j)) + debt K T p d j := by sorry

theorem solve (h : Stable (band T) L) (hs : Size m ι L) (i : Fin m) :
    IsUnit (center K T p i).det ∧
    ∀ a b, |(center K T p i)⁻¹ a b / 2 - output (band T) p i a b| ≤ 2/((scale L)^2)^4 := by sorry

end FourierSchur.CTwoOutput

end
end

-- C Build Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Reorder the interval equations site by site. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBand
open Interpolation CFourKernel CFourPrincipal CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer CBuildBase CBuildModel
variable {m L : ℕ}

abbrev v : Lane L := .inl ()
abbrev u (c : Bool) : Lane L := .inr (.inl c)
abbrev w (b : Bool) (s : Code L) (a : Deg L) : Lane L := .inr (.inr (b,s,a))

def fiber (J : Finset (Fin m)) : (J × Lane L) ≃ CFour.Vars J L where
  toFun
    | (i,.inl _) => .inl i
    | (i,.inr (.inl c)) => .inr (.inl (i,c))
    | (i,.inr (.inr t)) => .inr (.inr (i,t))
  invFun
    | .inl i => (i,v)
    | .inr (.inl (i,c)) => (i,u c)
    | .inr (.inr (i,t)) => (i,.inr (.inr t))
  left_inv := by rintro ⟨i,(_|c|t)⟩ <;> rfl
  right_inv := by rintro (i|⟨i,c⟩|⟨i,t⟩) <;> rfl

variable (A : Sites m L) (f : Weights m L)

def localEntry (i : Fin m) (h : Option Bool) : Lane L → Lane L → ℝ
  | .inl _, .inr (.inl c) => if h = none then 1/2 else if h = some c then 1 else 0
  | .inr (.inl c), .inl _ => -f.diag i c
  | .inr (.inl c), .inr (.inl d) => if c = d then 1 else 0
  | .inr (.inl c), .inr (.inr (b,s,a)) => -f.tap i c b s a
  | .inr (.inr (b,s,a)), .inl _ => -(if s = none then power A b i a else 0)
  | .inr (.inr t), .inr (.inr t') => if t = t' then 1 else 0
  | _, _ => 0

def nearEntry (i j : Fin m) : Lane L → Lane L → ℝ
  | .inr (.inr (b,s,a)), .inr (.inr (c,t,d)) =>
    -(if (b = c ∧ (s = send A c i j t ∧ a = d)) ∧ rank c i = rank c j + 1 then 1 else 0)
  | _, _ => 0

def band : CTwoSystem.Band m (Lane L) where
  diag i h := of (localEntry A f i h)
  lo i := if h : 0 < i.val then of (nearEntry A i ⟨i.val-1,by omega⟩) else 0
  hi i := if h : i.val+1 < m then of (nearEntry A i ⟨i.val+1,h⟩) else 0

variable (J : Finset (Fin m)) (p : Bits m) (U : Finset (Fin m))

theorem same (i : J) (x y : Lane L) :
    CTwoSystem.diagonal (band A f) p U i.val x y =
    matrix A f J p U (fiber J (i,x)) (fiber J (i,y)) := by sorry

theorem distinct (i j : J) (hne : i ≠ j) (x y : Lane L) :
    nearEntry A i.val j.val x y =
    matrix A f J p U (fiber J (i,x)) (fiber J (j,y)) := by sorry

theorem layout :
    CTwoSystem.full (band A f) p U J = (matrix A f J p U).submatrix (fiber J) (fiber J) := by sorry

local instance (J : Finset (Fin m)) (L : ℕ) : DecidableEq (CFour.Vars J L) :=
  CFour.blockDecEq J (Memory J L)

theorem bounds (hf : Valid A f) (h : Interval J) :
    CBuildBlank.Bounds (CTwoSystem.full (band A f) p U J) (CTwoSystem.scale L) := by sorry

theorem stable (hf : Valid A f) : CTwoSystem.Stable (band A f) L := by sorry

end FourierSchur.CBuildBand

end
end
