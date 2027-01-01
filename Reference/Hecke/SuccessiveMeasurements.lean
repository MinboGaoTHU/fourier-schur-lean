import Reference.SchurTransform.TrimmingCost
import Reference.Fourier.RestrictedTransform
import Reference.Interactions.CommutatorIdentity
import Reference.Arithmetic.ModularOperations
import Reference.CircuitPrimitives.DyadicFlag
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.CircuitPrimitives.ElementarySeries
import Reference.CircuitPrimitives.SmallAmplify
import Reference.CircuitPrimitives.CountPhase
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Foundations.FreeWords
import Reference.HarmonicAnalysis.FockExpansion
import Reference.Interactions.TwistSites
import Reference.ExteriorPowers.MomentEstimates
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Data.Rat.Floor
import Reference.MainResults.TransformDefinitions

-- Hecke Successive
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Successive cuts as an equality of matrices, including zero rows
with unmatched intermediate lengths. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeSuccessive
open AlphabetMask AlphabetJoin HeckeEncoding HeckeSplit HeckeFactor Matrix

variable {a b c d f k m n : ℕ} {t : ℝ}

abbrev Nested (k a c n : ℕ) := Σ j : Fin (k+1), Mask k a j.val × Mask j.val c n

def flatten (x : Nested k a c n) : Mask k (a+c) n :=
  fuse x.2.1 x.2.2

theorem flatten_injective : Function.Injective (flatten (k := k) (a := a) (c := c) (n := n)) := by sorry

theorem flatten_surjective (n : Fin (k+1)) :
    Function.Surjective (flatten (k := k) (a := a) (c := c) (n := n.val)) := by sorry

abbrev Stages (k a c : ℕ) := Σ z : Tag k a, Tag z.1.val c

def collect (s : Stages k a c) : Tag k (a+c) := combineTag s.1 s.2

theorem collect_injective : Function.Injective (collect (k := k) (a := a) (c := c)) := by sorry

theorem unmatched (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (w : Tag k (a+c)) (hw : w ∉ Set.range (collect (k := k) (a := a) (c := c)))
    (r : Pair w.1.val f) :
    mergePair (combine C E h) ⟨w,r⟩ ∉ Set.range (mergePair C) := by sorry

theorem unmatched_zero (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (w : Tag k (a+c)) (hw : w ∉ Set.range (collect (k := k) (a := a) (c := c)))
    (ht : 0 < t) : slice (combine C E h) w t = 0 := by sorry

abbrev StageOutput (k a c f : ℕ) := Σ z : Tag k a, Residual z.1.val c f

def combineRow (w : StageOutput k a c f) : Residual k (a+c) f :=
  ⟨combineTag w.1 w.2.1, w.2.2⟩

theorem successive_matrix (C : Cut a b d) (E : Cut c f b) (h : Aligned C E)
    (k : ℕ) (ht : 0 < t) :
    blockDiagonal' (fun z : Tag k a => U E z.1.val t) * U C k t =
      (U (combine C E h) k t).submatrix (combineRow (a := a) (c := c)) id := by sorry

end FourierSchur.HeckeSuccessive

end
end

-- Small Fourier Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. The induction step for arbitrary coherent input.
Products of permutations act right to left.  The freshly inserted digit acts
on the left tableau.  Projecting that digit onto its uniform superposition
therefore divides the full Fourier transform by the square root of its size. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset YoungForm
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

def transform (x : Perm k → ℂ) (L : FourierLabel k) : ℂ :=
  ∑ g, (Tableaux.fourier (young k) L g : ℂ) * x g

def prepare (x : Perm (k+1) → ℂ) (i : Fin (k+1)) : FourierLabel (k+1) → ℂ :=
  action (cycle i) (branch (transform (fun g => x (cycle i * lift g))))

theorem matrix_entry (h : Covers μ s) (r : Perm (k+1)) (g : Perm k)
    (P : SYT s) (Q : SYT μ) :
    Tableaux.fourier (young (k+1)) ⟨s,P,grow h Q⟩ (r * lift g) =
      ∑ T : SYT μ, (young (k+1)).rho s r P (grow h T) *
        (coefficient μ s * Tableaux.fourier (young k) ⟨μ,T,Q⟩ g) := by sorry

theorem one_digit (r : Perm (k+1)) (x : Perm k → ℂ) (L : FourierLabel (k+1)) :
    action r (branch (transform x)) L =
      ∑ g, (Tableaux.fourier (young (k+1)) L (r * lift g) : ℂ) * x g := by sorry

theorem induction_step (x : Perm (k+1) → ℂ) (L : FourierLabel (k+1)) :
    (∑ i, prepare x i L) = transform x L := by sorry

def uniform (k : ℕ) : ℝ := (Real.sqrt (k+1:ℝ))⁻¹

def project (z : Fin (k+1) → FourierLabel (k+1) → ℂ) (L : FourierLabel (k+1)) : ℂ :=
  ∑ i, (uniform k : ℂ) * z i L

theorem projected (x : Perm (k+1) → ℂ) (L : FourierLabel (k+1)) :
    project (prepare x) L = (uniform k : ℂ) * transform x L := by sorry

end FourierSchur.SmallFourier

end
end

-- Grid Grover Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Combining a grid oracle with a clean address lookup and Grover rounds
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverAssemble
open Model Control ExactThree MPSControl BitCircuit ElementaryFixed
open GridFlagAux (bitvec code_bitvec)

variable {I : Type} [Encoding I] {n b d p t B : ℕ}

def decode (x : Bits (n+n)) : BitVec n × BitVec n :=
  (bitvec n (splitBits (flat n n) x).2,bitvec n (splitBits (flat n n) x).1)

theorem code_decode (x : Bits (n+n)) : code (decode x) = x := by sorry

def low (j : Bits (b+width I)) : Bits b := (splitBits (flat b (width I)) j).2

def key (aux : Bits b → I) (i : Bits b) : Bits (b+width I) :=
  pack (flat b (width I)) (code (aux i)) i

theorem low_key (aux : Bits b → I) (i : Bits b) : low (I:=I) (key aux i) = i := by sorry

theorem key_code (aux : Bits b → I) (i : Bits b) :
    code (bitvec b i,aux i) = key aux i := by sorry

theorem assemble (ht : 0 < t) (hp : 1 ≤ p)
    (f : (BitVec n × BitVec n) × (BitVec b × I) → C d) (aux : Bits b → I)
    (c : Circuit (n+n)) (ψ : Space (n+n)) (hc : run c (ket (zeroBits (n+n))) = ψ)
    (v z : Bits b → Space (n+n)) (δ ε : ℝ) (hε : 0 ≤ ε)
    (hflag : ∀ i : Bits b, ∀ x : BitVec n × BitVec n, ‖cv (f (x,bitvec b i,aux i))‖ ≤ 1)
    (hs : ∀ i : Bits b, ∀ x : BitVec n × BitVec n,
      ψ (code x) * (cv (f (x,bitvec b i,aux i))/2) =
        (Real.sin (GridAmplification.angle p):ℂ) * v i (code x))
    (hd : ∀ i, ‖v i-z i‖ ≤ δ) (he : ∀ i, (4*Real.pi+1)*(δ+|1-‖z i‖|)+δ ≤ ε)
    (A : Circuit (n+n+t+(b+width I))) (U : Bits (b+width I) → UnitaryOn (n+n+t))
    (hB : A.length ≤ B) (hA : run A = multiplex (flat (n+n+t) (b+width I)) U)
    (hU : ∀ x i, ‖cv (f (x,i))‖ ≤ 1 →
      split (flat (n+n) t)
        (U (code i) (ket (pack (flat (n+n) t) (zeroBits t) (code x))))
        (zeroBits t) = (cv (f (x,i))/2) • ket (code x)) :
    ∃ G : Circuit (n+n+t+(b+width I)),
      G.length ≤ (2*p+1)*(c.length+B+9*(n+n+t)^4) + 2*(2^b*(18*(b+2)^4*width I)) ∧
      ∀ α : Space b, ‖run G (start (n+n+t) (clean b (width I) α)) -
        loaded (fun j => clean (n+n) t (z ((splitBits (flat b (width I)) j).2)))
          (clean b (width I) α)‖ ≤ ε*‖α‖ := by sorry

end FourierSchur.GridGroverAssemble

end
end

-- Linear Occupation Eval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Two fixed-point powering ladders evaluate the radial Gaussian and the
complex monomial without computing logarithms or phases. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open scoped Real ComplexConjugate
namespace FourierSchur.LinearOccupationEval
open FourierSchur.ElementaryFixed FourierSchur.LinearOccupationError
open FourierSchur.LinearOccupation
open FourierSchur.ElementaryPower (cpow one)

variable {p b : ℕ}

def rep (l : ℕ) : BitVec (l+1) := BitVec.ofNat (l+1) (2^l)

theorem rep_value (l : ℕ) : (rep l).toNat = 2^l := by sorry

def factor (l : ℕ) : ℂ := ((1 / (2 * (2:ℝ)^l) : ℝ) : ℂ)

def seed (l : ℕ) (x : C p) : C p :=
  csub (one p) (cmul (cmul x (starWord x)) (LinearOccupationError.round p (factor l)))

def gaussian (l : ℕ) (x : C p) : C p := cpow (seed l x) (rep l)

def evaluate (l : ℕ) (x gamma : C p) (u : BitVec b) : C p :=
  let g := gaussian l x
  let y := cmul (cmul x (LinearOccupationError.round p unit)) g
  cmul (cmul gamma g) (cpow y u)

theorem factor_bound (l : ℕ) : ‖factor l‖ ≤ 1 := by sorry

theorem exact_seed (l : ℕ) (z : ℂ) :
    1 - z * conj z * factor l = (euler (2^l) (‖z‖^2/2) : ℂ) := by sorry

variable {B : ℝ} {l : ℕ} {x gamma : C p} {q c : ℂ}

theorem near_seed (s : Sized B p) (l : ℕ) (hq : ‖q‖ ≤ B) (hx : Near B 240 x q) :
    Near B 234 (seed l x) (euler (2^l) (‖q‖^2/2) : ℂ) := by sorry

theorem near_gaussian (s : Sized B p) (hl : B^16 = 2^l)
    (hq : ‖q‖ ≤ B) (hx : Near B 240 x q) :
    Near B 11 (gaussian l x) (radial q) := by sorry

theorem evaluate_error (s : Sized B p) (hl : B^16 = 2^l) (hb : (2:ℝ)^(4*b) ≤ B)
    (hq : ‖q‖ ≤ B) (hx : Near B 240 x q) (hc : ‖c‖ ≤ 1) (hg : Near B 255 gamma c)
    (u : BitVec b) :
    Near B 3 (evaluate l x gamma u) (c * radial q * base q ^ u.toNat) := by sorry

end FourierSchur.LinearOccupationEval

end
end

-- Linear Occupation Sampling
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.1. Cost and accuracy of a dyadic success amplitude -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Real
namespace FourierSchur.LinearOccupationSampling
open FourierSchur.Model FourierSchur.GridGaussian FourierSchur.GridCenters
open FourierSchur.GridWindow FourierSchur.GridSampling FourierSchur.GridAmplification
open FourierSchur.OccupationPreparation FourierSchur.GaussianPreparation
open FourierSchur.MPSCoordinates FourierSchur.LinearOccupationUniform

def count (κ b : ℕ) := 64 * κ * 2^b
def window (κ b : ℕ) := width κ (2^b) (step κ)
def midNo (κ : ℕ) := 2^(2*κ)/2
def gain (κ b : ℕ) := 4 * (window κ b:ℝ) * step κ * Real.sin (angle (count κ b))
def error (κ b : ℕ) := (80 + 16 * (κ:ℝ)*(2:ℝ)^b*2^b) * step κ
def signal (κ b : ℕ) (f : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (step κ:ℂ) / gain κ b * mask (window κ b) (midNo κ) j k * f j k

variable {κ b : ℕ}

theorem count_pos (hκ : 2 ≤ κ) (b : ℕ) : 1 ≤ count κ b := by sorry

theorem size_bound (hκ : 2 ≤ κ) (b : ℕ) :
    (κ:ℝ) * (2:ℝ)^b ≤ window κ b * step κ ∧
    (window κ b:ℝ) * step κ ≤ 2 * (κ:ℝ) * 2^b := by sorry

theorem gain_bound (hκ : 2 ≤ κ) (b : ℕ) :
    1/64 ≤ gain κ b ∧ gain κ b ≤ 1/4 := by sorry

theorem midpoint_error (hκ : 2 ≤ κ) {u : ℕ} (hu : u+1 ≤ 2^b) :
    ‖occupationState κ u - plane (2*κ) (fun j k =>
      (step κ:ℂ) * planeAt u (window κ b) (midNo κ) (step κ) j k)‖ ≤
      (16*(κ:ℝ)*2^b*2^b + 6) * step κ := by sorry

theorem sample_error (hκ : 2 ≤ κ) {u : ℕ} (hu : u+1 ≤ 2^b) (f : ℕ → ℕ → ℂ)
    (hf : ∀ j < 2^(2*κ), ∀ k < 2^(2*κ),
      ‖f j k - (gain κ b:ℂ) * wave u (mid (step κ) (GridWindow.index (midNo κ) j),
        mid (step κ) (GridWindow.index (midNo κ) k))‖ ≤ ((2:ℝ)^(2*κ))⁻¹) :
    ‖plane (2*κ) (signal κ b f) - occupationState κ u‖ ≤ error κ b := by sorry

end FourierSchur.LinearOccupationSampling

end
end

-- Small Amplify Robust
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Perturbation of just the successful block of a unitary.

The actual circuit is allowed arbitrary behaviour outside the promised
subspace. Both reflection errors follow from the same compressed block
estimate. In particular there is no assumption on a unitary completion
of the ideal induction step. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallAmplify
open Model Real GridAmplification
open scoped InnerProductSpace

variable {n p : ℕ} {δ : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {X Y : E →ₗᵢ[ℂ] Space n} {U S D : UnitaryOn n}

def Accuracy (U : UnitaryOn n) (X Y : E →ₗᵢ[ℂ] Space n) (p : ℕ) (δ : ℝ) : Prop :=
  ∀ v x, ‖⟪Y v,U (X x)⟫_ℂ - (sin (angle p):ℂ) * ⟪v,x⟫_ℂ‖ ≤ ‖v‖ * (δ*‖x‖)

theorem Accuracy.symm (h : Accuracy U X Y p δ) : Accuracy U.symm Y X p δ := by sorry

variable [CompleteSpace E]

theorem Accuracy.project (hd : 0 ≤ δ) (h : Accuracy U X Y p δ) (x : E) :
    ∃ z : E, (∀ v, ⟪Y v, U (X x) - Y z⟫_ℂ = 0) ∧
      ‖Y z - (sin (angle p):ℂ) • Y x‖ ≤ δ * ‖x‖ := by sorry

theorem Accuracy.mark (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hs : Marks S Y) (x : E) :
    ‖S (U (X x)) - (U (X x) - (2*(sin (angle p):ℂ)) • Y x)‖ ≤ 2*δ*‖x‖ := by sorry

theorem Accuracy.reflect (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hr : Reflects D X) (x : E) :
    ‖D (U.symm (Y x)) - ((2*(sin (angle p):ℂ)) • X x - U.symm (Y x))‖ ≤
      2*δ*‖x‖ := by sorry

end FourierSchur.SmallAmplify

end
end

-- Count Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Preparation and erasure use disjoint scratch on the same
data and count registers. A coherent input may be supported on a
proper subset of labels. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountAssembly
open Model Control GridFlagAux CountLayout
open ExactThree (zeroBits ket)
open scoped Classical

variable {n a t r b : ℕ} {X : Type}

def layout (n b : ℕ) (s : Layout a t r) : Layout (n+a+b) (n+t+b) r :=
  promote (nest (flat (n+a) b) (promote (flat n a) s)) (turn (flat r b))

theorem split_layout (s : Layout a t r) (v : Space (n+a+b)) (j : Bits b) (y : Bits r) :
    split (flat (n+t) b) (split (layout n b s) v y) j =
    split (promote (flat n a) s) (split (flat (n+a) b) v j) y := by sorry

theorem embed_control (s : Layout a t r) (v : Space n) (i : Bits b) :
    embed (layout n b s) (branch i (clean n t v)) = branch i (clean n a v) := by sorry

theorem ket_clean (n t : ℕ) : clean n t (ket (zeroBits n)) = ket (zeroBits (n+t)) := by sorry

theorem compose (S : Finset X) (f : X → Bits b) (v : X → Space n)
    (G : Circuit (n+t+b)) (D : Circuit (n+r+b)) (δ ε : ℝ)
    (hg : ∀ α : X → ℂ, ‖run G (∑ x ∈ S, α x • branch (f x) (ket (zeroBits (n+t)))) -
      ∑ x ∈ S, α x • branch (f x) (clean n t (v x))‖ ≤ δ * Real.sqrt (∑ x ∈ S, ‖α x‖^2))
    (hd : ∀ α : X → ℂ, ‖run D (∑ x ∈ S, α x • branch (f x) (clean n r (v x))) -
      ∑ x ∈ S, α x • branch (zeroBits b) (clean n r (v x))‖ ≤ ε * Real.sqrt (∑ x ∈ S, ‖α x‖^2)) :
    ∃ H : Circuit (n+(t+r)+b), H.length = G.length+D.length ∧ ∀ α : X → ℂ,
      ‖run H (∑ x ∈ S, α x • branch (f x) (ket (zeroBits (n+(t+r))))) -
        branch (zeroBits b) (clean n (t+r) (∑ x ∈ S, α x • v x))‖ ≤
          (δ+ε) * Real.sqrt (∑ x ∈ S, ‖α x‖^2) := by sorry

end FourierSchur.CountAssembly

end
end

-- Reach Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Promised transformations with different input and output widths -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open Model NandCompiler Control
variable {X : Type} {n m N : ℕ}

def widthCast (e : n = m) : Space n ≃ₗᵢ[ℂ] Space m := by
  subst m
  exact LinearIsometryEquiv.refl _ _

def ReachPad (h : n ≤ N) : Space n →ₗᵢ[ℂ] Space N :=
  (widthCast (Nat.add_sub_of_le h)).toLinearIsometry.comp (clean n (N-n))

def Reach (x : X → Space n) (y : X → Space m) (B : ℕ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, N ≤ n+B ∧ N ≤ m+B ∧
    ∃ c : Circuit N, c.length ≤ B ∧ ∀ i, run c (ReachPad hn (x i)) = ReachPad hm (y i)

def Close (x : X → Space n) (y : X → Space m) (B : ℕ) (δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, N ≤ n+B ∧ N ≤ m+B ∧
    ∃ c : Circuit N, c.length ≤ B ∧ ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem ReachPad_add (a : ℕ) : ReachPad (Nat.le_add_right n a) = clean n a := by sorry

theorem ReachPad_ket (h : n ≤ N) (x : Bits n) :
    ReachPad h (ket x) = ket (fun i => if hi : i.val < n then x ⟨i,hi⟩ else false) := by sorry

end FourierSchur

end
end

-- Shear End Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.3, insertion of the clean shear between preparation and decoding

Logical wires are relabeled statically. The occupation encoder's former
scratch and count wires are spectators, so the shear and its adjoint
incur no gates for this change of layout.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ShearEndLayout

open Model Control CountLayout GridFlagAux NandCompiler
open ExactThree (zeroBits)

variable {n m d t b w a : ℕ}

def rearrange (e : Fin n ≃ Fin m) : Space n ≃ₗᵢ[ℂ] Space m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr e (Equiv.refl Bool))

theorem rearrange_apply (e : Fin n ≃ Fin m) (x : Space n) (i : Bits m) :
    rearrange e x i = x (i ∘ e) := by sorry

def adjust (L : Layout n m b) (e : Fin d ≃ Fin m) : Layout n d b :=
  (Equiv.sumCongr e (Equiv.refl _)).trans L

theorem adjust_pack (L : Layout n m b) (e : Fin d ≃ Fin m) (y : Bits b) (i : Bits m) :
    pack L y i = pack (adjust L e) y (i ∘ e) := by sorry

theorem adjust_embed (L : Layout n m b) (e : Fin d ≃ Fin m) (x : Space d) :
    embed (adjust L e) x = embed L (rearrange e x) := by sorry

def combined (d t b w : ℕ) : Layout (d+t+b+w) (d+w) (t+b) :=
  promote (nest (flat (d+t+b) w) (nest (flat (d+t) b) (flat d t))) (turn (flat (t+b) w))

theorem split_combined (v : Space (d+t+b+w)) (i : Bits w) (y : Bits b) (z : Bits t) :
    split (flat d w) (split (combined d t b w) v (pack (flat t b) y z)) i =
      split (flat d t) (split (flat (d+t) b) (split (flat (d+t+b) w) v i) y) z := by sorry

theorem pack_zeros (y : Bits b) (z : Bits t) :
    pack (flat t b) y z = zeroBits (t+b) ↔ y = zeroBits b ∧ z = zeroBits t := by sorry

theorem extract (v : Space (d+w)) (i : Bits w) :
    split (flat (d+t+b) w) (embed (combined d t b w) v) i =
      branch (zeroBits b) (clean d t (split (flat d w) v i)) := by sorry

theorem outer (e : Layout n m b) (x : Space m) :
    embed (nest (flat n a) e) x = clean n a (embed e x) := by sorry

abbrev Sites (d t b w : ℕ) := d+t+b+w

def logical (e : Fin n ≃ Fin (d+w)) (t b a : ℕ) :
    Layout (Sites d t b w + a) n (t+b+a) :=
  nest (flat (Sites d t b w) a) (adjust (combined d t b w) e)

def insert (w a : ℕ) (J : Circuit (d+t+b)) : Circuit (Sites d t b w + a) :=
  place (flat _ a) (place (flat _ w) J)

theorem insert_length (w a : ℕ) (J : Circuit (d+t+b)) :
    (insert (d:=d) (t:=t) (b:=b) w a J).length = J.length := by sorry

theorem insert_bound (e : Fin n ≃ Fin (d+w)) (J : Circuit (d+t+b)) (x : Space n)
    (y : Space (Sites d t b w)) :
    ‖run (insert w a J) (clean _ a y) - embed (logical e t b a) x‖ ^ 2 =
      ∑ i : Bits w, ‖run J (split (flat (d+t+b) w) y i) -
        branch (zeroBits b) (clean d t (split (flat d w) (rearrange e x) i))‖ ^ 2 := by sorry

end FourierSchur.ShearEndLayout

end
end

-- Sign Room
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean workspace extension on a promised subspace -/
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace FourierSchur.SignRoom
open Model GateBounds SignReduction Control Tableaux
variable {n a b : ℕ}

theorem enlarge (C : Circuit (n+a)) (hab : a ≤ b) :
    ∃ D : Circuit (n+b), D.length = C.length ∧
      ∀ x y, ‖run D (clean n b x) - clean n b y‖ =
        ‖run C (clean n a x) - clean n a y‖ := by sorry

theorem exact_on {ι : Type} {u v : ι → Space n} (C : Circuit (n+a)) (hab : a ≤ b)
    (h : ∀ i, run C (clean n a (u i)) = clean n a (v i)) :
    ∃ D : Circuit (n+b), D.length = C.length ∧
      ∀ i, run D (clean n b (u i)) = clean n b (v i) := by sorry

def Pair (E : Code (Images n) (Pairs n)) (k : ℕ) : Prop :=
  ∃ a : ℕ, a ≤ k ∧ ∃ A B : Circuit (E.wires + a),
    A.length + B.length ≤ k ∧
    (∀ x, run A (clean E.wires a (load E.input x)) = clean _ a (load E.input (pre x))) ∧
    (∀ y, run B (clean E.wires a (load E.output y)) = clean _ a (load E.output (post y)))

theorem compose {E : Code (Images n) (Pairs n)} {p q : ℕ}
    (ha : ∃ a : ℕ, a ≤ p ∧ ∃ A : Circuit (E.wires + a), A.length ≤ p ∧
      ∀ x, run A (clean E.wires a (load E.input x)) = clean _ a (load E.input (pre x)))
    (hb : ∃ b : ℕ, b ≤ q ∧ ∃ B : Circuit (E.wires + b), B.length ≤ q ∧
      ∀ y, run B (clean E.wires b (load E.output y)) = clean _ b (load E.output (post y))) :
    Pair E (p+q) := by sorry

theorem transfer {D : Data} {w k : ℕ} {g ε : ℝ} (hs : Pair (D.F n) k)
    (h : (narrow D n w).has g ε) : (short D n w).both (g + k) ε := by sorry

end FourierSchur.SignRoom

end
end

-- Grid Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma G.3 and formal accuracy for positive-degree seed expansions

The grid exponent H is called B in Algorithm G.1. For seed profile
bounds L^c, D ≥ 2c+12 and H ≥ max(D+5,4c+41) suffice. The choice is
uniform in ν. Every target is the solution of the given Dyson equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords Pulse GridPrimitive DuhamelPower

variable {ι : Type} {A : ℕ → Field ι} {Y : ℝ → Series ι} {S : Seed ι}
  {L k c D H : ℕ} {ν : ℝ}

def ExactSeed (L k : ℕ) (ν : ℝ) (S : Seed ι) (A : ℕ → Field ι) : Prop :=
  ∀ t θ w : ℝ, (↑(run (pulseUnit L) (S t θ (a ν+w) w)) : Jet ι L) =
    1 + ((w^k*(a ν+w):ℝ):ℂ) • total L A t θ w

def Result (L k c D H : ℕ) (ν : ℝ) (Y : ℝ → Series ι) (S : Seed ι) : Prop :=
  ∃ hρ : 0 < ((L:ℝ)^D)⁻¹,
    (∃ U, Dyson L hρ Y U) ∧
    ∀ U, Dyson L hρ Y U →
      GridConclusion L k ν ((L:ℝ)^H)⁻¹ ((L:ℝ)^D)⁻¹ 2
        (2*(growth L c)^(2*L)) S (U 1) ∧
      weight L ((L:ℝ)^D)⁻¹ (series (pulseWord S L k ν ((L:ℝ)^H)⁻¹).reverse - U 1) ≤
        ((L:ℝ)^(2*L))⁻¹

theorem expansion (hL : 4 ≤ L) (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hD : 2*c+12 ≤ D) (hH : D+5 ≤ H) (hc : 4*c+41 ≤ H)
    (ha : SeedBounds L ((L:ℝ)^c) A)
    (hs : ExactSeed L k ν S A) (ho : Origin L ν A Y) :
    Result L k c D H ν Y S := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed Estimate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. The full seed coefficient estimate -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords DuhamelPower Pulse PowerSeries
variable {ι : Type*} {N n : ℕ} {B C D G a : ℝ}

theorem amplitude_price (hn : 0 < n) (hd : 0 < D) {M K : ℝ}
    (hm : M ≤ D^n) (hk : 0 ≤ K)
    (hB : ((N:ℝ)+1)*D*K ≤ B) :
    ((N:ℝ)+1)*1*(M*K^n) ≤ B^n := by sorry

variable (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (ha : |a| ≤ 1) (hB : 0 ≤ B) (hG : 1 ≤ G) (hC : 1 ≤ C)
    (hgc : ∀ i, Bound N B 1 True (markedCost N G C)
      (fun t θ _ => factor g c t θ i • letter i))
include ha hB hG hC hgc

theorem bound_reduced (P : Poly (Tag ι)) (hp : DuhamelDynkin.Pure n P) :
    Bound N B n True (mass P*budget N G C ^ n)
      (fun t θ w => reduced (profile g c t θ) ((a:ℂ)+w) P) := by sorry

theorem bound_amplitude (k : ℕ) (v : Word (Tag ι))
    (hd : 0 < D) (hv : 8*charge id v ≤ D)
    (hlim : ((N:ℝ)+1)*D*budget N G C ≤ B)
    (n : ℕ) (hn : 0 < n) :
    Bound N B n True (B^n) (coeff n (amplitude k a g c v)) := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Graded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Word-graded expansion in Lemma G.3

The projection onto words of a prescribed length is contractive and
commutes with convolution by the homogeneous seed. Therefore applying
it to the constructed family preserves all estimates, the characteristic
equation and the local translation bounds.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords DuhamelDynkin PowerSeries Finset GridPrimitive
variable {ι : Type} {A E : ℕ → Field ι} {L n k : ℕ} {B M C ν r : ℝ}

theorem select_other {u : Poly ι} (h : Pure n u) {m : ℕ} (hm : m ≠ n) :
    coeff m (grade u) = 0 := by sorry

theorem select_mul {u : Poly ι} (h : Pure n u) (m : ℕ) (v : Poly ι) :
    select (n+m) (u*v) = u * select m v := by sorry

def projectField (n : ℕ) (F : Field ι) : Field ι := fun t θ w => select n (F t θ w)

def wordPart (E : ℕ → Field ι) (n : ℕ) := projectField n (E n)

def Graded (L : ℕ) (A : ℕ → Field ι) := ∀ n ≤ L, ∀ t θ w, Pure n (A n t θ w)

theorem graded_wordPart (L : ℕ) (E : ℕ → Field ι) : Graded L (wordPart E) := by sorry

theorem source_wordPart (ha : Graded L A) (hn : n ≤ L) :
    source A (wordPart E) n = projectField n (source A E n) := by sorry

theorem Expansion.project {F : Field ι} (h : Expansion (4*L) B r n True C F) :
    Expansion (4*L) B r n True C (projectField n F) := by sorry

theorem Constructed.pure_part (h : Constructed L L k ν B r M A E) (ha : Graded L A) :
    Constructed L L k ν B r M A (wordPart E) := by sorry

end FourierSchur.GridSymbol

end
end

-- Shear Gates Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Gate and ancillary-space estimates for simultaneous shears

Uniform constants depend only on the chosen matrix multiplication
exponent. All logarithms in the size estimates are binary.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearGatesBound

open BitCircuit IntegerGates ShearGatesNumbers ShearGatesWords ShearGatesCost ShearGatesPhysical

variable {τ C : ℝ} {n w p q b s u T : ℕ}

def scale (τ : ℝ) (n w : ℕ) : ℝ := (n:ℝ)^τ * ((w:ℝ) + 1 + (Nat.clog 2 n:ℝ))^3

theorem charge (hn : 1 ≤ n) (hτ : Rank.omega < τ) (hC : 0 < C)
    (hs : (s:ℝ) ≤ C * (n:ℝ)^τ * ((w:ℝ) + (Nat.clog 2 n:ℝ))^3) :
    (unitCost n w s:ℝ) ≤ (C + 20) * scale τ n w := by sorry

theorem unit_bound (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n w : ℕ, 1 ≤ n → 1 ≤ w →
      ∃ s : ℕ, HasCost (ModularProduct.product (n:=n) (p:=w)) s ∧
        (unitCost n w s:ℝ) ≤ C * scale τ n w := by sorry

theorem register_bound (hp : p ≤ w) (hq : q ≤ w) :
    width (Reg n p q) ≤ 6 * unitCost n w s := by sorry

theorem with_control (hp : p ≤ w) (hu : 1 ≤ u) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (ModularProduct.product (n:=n) (p:=w)) s)
    {g : Block n p → Block n u} (hg : HasCost g (T * unitCost n w s))
    (hc : (unitCost n w s:ℝ) ≤ C * scale τ n w) :
    Physical q (decode b ∘ g)
      ((384*(T:ℝ)+22000)*C * scale τ n w) := by sorry

theorem dyadic (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p q b : ℕ, 1 ≤ n → 1 ≤ p → 1 ≤ q →
      Physical (n:=n) (p:=p) q (decode b) (C * scale τ n (p+b+1+q)) := by sorry

end FourierSchur.ShearGatesBound

end
end

-- Shear Gates Reference
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Reference-stable approximation for the physical gate list

A finite reference is written in an arbitrary orthonormal basis. The
control and reference may each be entangled with the input. The weights
are the norms, with optional phases, of the conditional vectors. The
degree and control promises are needed only on their support.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearGatesReference

open BitCircuit Model NandCompiler Finset Matrix
open ShearGatesWords ShearGatesNumbers ShearGatesCost ShearGatesPhysical
open ShearCells FiniteShears
open scoped Matrix.Norms.L2Operator

variable {n q p a l : ℕ}

abbrev size (n p q : ℕ) := width (Reg n p q)
abbrev Levels (n : ℕ) := Signals (Fin n) → ℕ

def index (n p q : ℕ) : Block n p × Label n q ≃ Bits (size n p q) :=
  (Equiv.prodCongr (Equiv.refl _) (identify n q).symm).trans (codes n p q)

def vector (v : Block n p → Label n q → ℂ) : Space (size n p q) :=
  WithLp.toLp 2 (fun i => v ((index n p q).symm i).1 ((index n p q).symm i).2)

theorem at_index (v : Block n p → Label n q → ℂ) (x : Block n p) (r : Label n q) :
    vector v (index n p q (x,r)) = v x r := by sorry

theorem inverse_index (F : Block n p → Mat n) (x : Block n p) (r : Label n q) :
    (bitPerm F q).symm (index n p q (x,r)) =
      index n p q (x,(finitePermutation (2^q) (F x)).symm r) := by sorry

theorem vector_error (F : Block n p → Mat n) (v w : Block n p → Label n q → ℂ)
    {c : Circuit (size n p q + a)} (hc : Bennett.BothWays c (bitPerm F q)) :
    ‖run c (clean _ a (vector v)) - clean _ a (vector w)‖ ^ 2 =
      ∑ x, ∑ r, ‖v x ((finitePermutation (2^q) (F x)).symm r) - w x r‖ ^ 2 := by sorry

variable {R : Type*} [Fintype R]

def prepared (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (r : R) : Space (size n p q) :=
  vector (q:=q) fun h j => α r h * amplitude j (input s (x r h))

def transformed (q : ℕ) (s : Finset (Levels n)) (α : R → Block n p → ℂ)
    (x : R → Block n p → Levels n → ℂ) (U : Block n p → Mat n) (r : R) :
    Space (size n p q) :=
  vector (q:=q) fun h j => α r h * amplitude j (ideal (U h) s (x r h))

theorem reference (hq : 2 ≤ q)
    (F U : Block n p → Mat n)
    {c : Circuit (size n p q + a)} (hc : Bennett.BothWays c (bitPerm F q))
    (s : Finset (Levels n)) (hl : ∀ u ∈ s, ∑ i, u i ≤ l)
    (α : R → Block n p → ℂ) (hα : ∑ r, ∑ h, ‖α r h‖ ^ 2 = 1)
    (x : R → Block n p → Levels n → ℂ)
    (hx : ∀ r h, α r h ≠ 0 → ∑ u ∈ s, ‖x r h u‖ ^ 2 = 1)
    (hu : ∀ r h, α r h ≠ 0 → U h ∈ unitaryGroup (Fin n) ℂ)
    (hf : ∀ r h, α r h ≠ 0 → ‖F h - U h‖ ≤ Grid.spacing (2^q) ^ 2) :
    ∑ r, ‖run c (clean _ a (prepared q s α x r)) -
      clean _ a (transformed q s α x U r)‖ ^ 2 ≤
        squaredBound n l (Grid.spacing (2^q)) := by sorry

end FourierSchur.ShearGatesReference

end
end

-- Holomorphic Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4. Products and their matrix realizations

The estimates give the explicit dimension-independent operator bound
exp(3000 K^3) for the product, and hence exp(6000 K^3) for the squared
Euclidean norm in Lemma 6.4.  The product may contain inverses.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicProduct

open Set
open FourierSchur.ModeDecomposition FourierSchur.HolomorphicConnection
open FourierSchur.HolomorphicContinuation FourierSchur.HolomorphicLimit
open FourierSchur.HilbertConnection FourierSchur.Collective FourierSchur.SiteConnection
open FourierSchur.Transport (Ω)

variable {A : Type*} [CStarAlgebra A] {K : ℝ} {F : ℝ → A}

inductive Factor (K : ℝ) : (ℝ → A) → Prop
  | phi {F : ℝ → A} {H D : A} (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
      (hnH : ‖H‖ ≤ K) (hnD : ‖D‖ ≤ K) (hf : Phi H D F) : Factor K F
  | twist {F : ℝ → A} {d : ℕ} {E : Fin d → A} {n : Fin d → ℤ} {H : A}
      (hE : Resolution E) (hlog : Real.log d ≤ K) (hH : IsSelfAdjoint H) (hnH : ‖H‖ ≤ K)
      (hnN : ‖number E n‖ ≤ K) (hnB : ‖mode E n H 0‖ ≤ K)
      (hf : Twist H (number E n) (mode E n H 0) F) : Factor K F
  | adjoint {F : ℝ → A} (hf : Factor K F) : Factor K (fun h => star (F h))

theorem factor_phi {I : Type*} {X Y Z : I → I → A} (hx : AdjointUnits X)
    (hy : AdjointUnits Y) (hz : AdjointUnits Z) (hxy : Independent X Y) (hyz : Independent Y Z)
    (s : Finset I) (h₁ : ‖omega X Y s‖ ≤ K) (h₂ : ‖omega Y Z s‖ ≤ K)
    (hf : Phi (omega X Y s) (omega Y Z s) F) : Factor K F := by sorry

theorem factor_twist {I V : Type*} [DecidableEq I] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V] {G : ℝ → Op V}
    {X Y : I → I → Op V} (hy : UnitsLaw Y) (hxy : Independent X Y) (ha : AdjointUnits X)
    (hb : AdjointUnits Y) (s t : Finset I) (hN : IntegerSpectrum (SiteConnection.count Y t))
    (hd : Real.log (Module.finrank ℂ V) ≤ K) (h₁ : ‖omega X Y s‖ ≤ K)
    (h₂ : ‖SiteConnection.count Y t‖ ≤ K)
    (hf : Twist (omega X Y s) (SiteConnection.count Y t)
      (omega X Y (s.filter fun u => u ∉ t) + omega X Y (s.filter fun u => u ∈ t)) G) :
    Factor K G := by sorry

open FourierSchur.MixedConnection in
theorem phi_words {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    (d : S → Bool) {X Y Z : Finset S} (hxy : Disjoint X Y) (hyz : Disjoint Y Z)
    (s : Finset I) {G : ℝ → Op (Space S I)} (h₁ : ‖coupling d X Y s‖ ≤ K)
    (h₂ : ‖coupling d Y Z s‖ ≤ K) (hf : Phi (coupling d X Y s) (coupling d Y Z s) G) :
    Factor K G := by sorry

open FourierSchur.MixedConnection in
theorem twist_words {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
    (d : S → Bool) {X Y : Finset S} (hxy : Disjoint X Y) (s t : Finset I)
    {G : ℝ → Op (Space S I)} (hd : Real.log (Module.finrank ℂ (Space S I)) ≤ K)
    (h₁ : ‖coupling d X Y s‖ ≤ K) (h₂ : ‖numberOp d Y t‖ ≤ K)
    (hf : Twist (coupling d X Y s) (numberOp d Y t)
      (coupling d X Y (s.filter fun u => u ∉ t) + coupling d X Y (s.filter fun u => u ∈ t)) G) :
    Factor K G := by sorry

theorem dimension {d : ℕ} (h : Real.log d ≤ K) :
    (Fintype.card (Fin d):ℝ) ≤ Real.exp K := by sorry

variable [FiniteDimensional ℂ A]

theorem Factor.extend (hK : 2 ≤ K) (hf : Factor K F) : Extends K (3000*K^2) F := by sorry

def product (L : List (ℝ → A)) (h : ℝ) : A := (L.map fun F => F h).prod

theorem extend_product (hK : 2 ≤ K) (L : List (ℝ → A)) (hL : ∀ F ∈ L, Factor K F) :
    Extends K ((L.length:ℝ) * (3000*K^2)) (product L) := by sorry

theorem lemma_F_4 (hK : 2 ≤ K) (L : List (ℝ → A)) (hl : (L.length:ℝ) ≤ K)
    (hL : ∀ F ∈ L, Factor K F) :
    ∃ S : ℂ → A, DifferentiableOn ℂ S (Ω K) ∧
      (∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (3000*K^3)) ∧
      (∀ h ∈ Ioo (-2:ℝ) 2, S h = product L h ∧ S h ∈ unitary A) ∧ S 0 = 1 := by sorry

theorem analytic_path {ι : Type*} [Fintype ι] [DecidableEq ι] (hK : 2 ≤ K)
    (L : List (ℝ → Op (EuclideanSpace ℂ ι))) (hl : (L.length:ℝ) ≤ K)
    (hL : ∀ F ∈ L, Factor K F) :
    ∃ S : ℂ → Matrix ι ι ℂ, PhaseLogLine.AnalyticPath K (6000*K^3) S ∧
      ∀ h ∈ Ioo (-2:ℝ) 2, S h = (Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)).symm (product L h) := by sorry

open scoped Matrix.Norms.L2Operator
open Matrix

theorem matrix_F_4 {ι : Type*} [Fintype ι] [DecidableEq ι] (hK : 2 ≤ K)
    (L : List (ℝ → Op (EuclideanSpace ℂ ι))) (hl : (L.length:ℝ) ≤ K)
    (hL : ∀ F ∈ L, Factor K F) :
    ∃ S : ℂ → Matrix ι ι ℂ, DifferentiableOn ℂ S (Ω K) ∧
      (∀ z ∈ Ω K, ‖S z‖ ≤ Real.exp (3000*K^3)) ∧
      (∀ h ∈ Ioo (-2:ℝ) 2, S h = (Matrix.toEuclideanCLM (n:=ι) (𝕜:=ℂ)).symm (product L h) ∧
        (S h)ᴴ * S h = 1) ∧ S 0 = 1 := by sorry

end FourierSchur.HolomorphicProduct

end
end

-- Twist Tree Moves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix F. Reassociation paths between site trees

A move is witnessed by actual two-pole connections. Each rotation acts
on three consecutive subtrees, and may occur inside either child.
The right comb gives connectivity even with empty padding leaves.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites ConnectionCommute
variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

inductive Motion (d : S → Bool) (I : Finset α) (h : ℝ) (E : Finset S) :
    Op (Space S α) → Prop where
  | one : Motion d I h E 1
  | atom {A B D : Finset S} {F} (hab : Disjoint A B) (had : Disjoint A D)
      (hbd : Disjoint B D) (hs : A ∪ B ∪ D ⊆ E) (hf : reassociate d A B D I h F) :
      Motion d I h E F
  | rev {X} : Motion d I h E X → Motion d I h E (star X)
  | mul {X Y} : Motion d I h E X → Motion d I h E Y → Motion d I h E (X * Y)

inductive Move (d : S → Bool) (I : Finset α) (h : ℝ) :
    Site S → Site S → Op (Space S α) → Prop where
  | refl (a : Site S) : Move d I h a a 1
  | blankL (a : Site S) : Move d I h (.node .empty a) a 1
  | blankR (a : Site S) : Move d I h (.node a .empty) a 1
  | rotate {a b c : Site S} {F}
      (hf : reassociate d a.support b.support c.support I h F) :
      Move d I h ((a.node b).node c) (a.node (b.node c)) F
  | rev {a b X} : Move d I h a b X → Move d I h b a (star X)
  | trans {a b c X Y} : Move d I h a b X → Move d I h b c Y → Move d I h a c (Y*X)
  | left {a b X} (m : Move d I h a b X) (c : Site S) : Move d I h (a.node c) (b.node c) X
  | right {a b X} (m : Move d I h a b X) (c : Site S) : Move d I h (c.node a) (c.node b) X

variable {d : S → Bool} {I : Finset α} {h : ℝ}
  {E E' : Finset S} {a b c : Site S} {X Y : Op (Space S α)}

theorem Motion.unitary (hm : Motion d I h E X) : X ∈ _root_.unitary _ := by sorry

theorem Motion.mono (hm : Motion d I h E X) (hs : E ⊆ E') : Motion d I h E' X := by sorry

theorem Motion.commutes (hm : Motion d I h E X)
    (hc : ∀ {A B D : Finset S} {F}, Disjoint A B → Disjoint A D → Disjoint B D →
      A ∪ B ∪ D ⊆ E → reassociate d A B D I h F → Commute F Y) : Commute X Y := by sorry

theorem Move.leaves (hm : Move d I h a b X) : a.leaves = b.leaves := by sorry

theorem Move.support (hm : Move d I h a b X) : a.support = b.support := by sorry

theorem Move.valid (hm : Move d I h a b X) (ha : a.Valid) : b.Valid := by sorry

theorem Move.motion (hm : Move d I h a b X) (ha : a.Valid) : Motion d I h a.support X := by sorry

variable [Nonempty α] (d : S → Bool) (I : Finset α) (h : ℝ)

theorem append_comb (xs ys : List S) (hd : (xs ++ ys).Nodup) :
    ∃ X, Move d I h (.node (.comb xs) (.comb ys)) (.comb (xs ++ ys)) X := by sorry

theorem normalize (a : Site S) (ha : a.Valid) : ∃ X, Move d I h a (.comb a.leaves) X := by sorry

theorem connected (ha : a.Valid) (he : a.leaves = b.leaves) :
    ∃ X, Move d I h a b X := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Global bounds for the exact operators of Definition 6.2

No promise on restricted width is needed for analytic continuation.
Each individual letter operator is a partial isometry.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsBounds
open Finset TwistTree MixedConnection SiteConnection

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]

theorem letter_le (a : S) (u v : α) : ‖letter a u v‖ ≤ 1 := by sorry

theorem block_le (o : S → Bool) (A : Finset S) (u v : α) :
    ‖block o A u v‖ ≤ Fintype.card S := by sorry

theorem number_le (o : S → Bool) (A : Finset S) (I : Finset α) :
    ‖numberOp o A I‖ ≤ (Fintype.card α:ℝ) * Fintype.card S := by sorry

theorem coupling_le (o : S → Bool) (A B : Finset S) (I : Finset α) :
    ‖coupling o A B I‖ ≤ ((Fintype.card α:ℝ) * Fintype.card S)^2 := by sorry

theorem log_dimension (S α : Type*) [Fintype S] [Fintype α] [DecidableEq S] :
    Real.log (Module.finrank ℂ (Space S α)) ≤ (Fintype.card α:ℝ) * Fintype.card S := by sorry

end FourierSchur.TwoGroupsBounds

end
end

-- Twist Tree Commute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix F. Locality of products and invariance of ancestor splits -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites SiteConnection
open Connection ConnectionCommute

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B D A' B' D' : Finset S} {I I' J : Finset α} {h h' : ℝ}
  {U V : Op (Space S α)} {t : Tree I} {s : Tree I'}

theorem lift_left (hu : Product d A B h t U)
    (hl : ∀ {K J : Finset α} {X}, K ⊆ I → C d A B K J h X → Commute X V) :
    Commute U V := by sorry

theorem product_disjoint (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hu : Product d A B h t U) (hv : Product d A' B' h' s V)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B')) : Commute U V := by sorry

theorem product_nested (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hu : C d A B I J h U) (hv : Product d A' B' h' s V)
    (hs : A ∪ B ⊆ A' ∨ A ∪ B ⊆ B') (hi : I' ⊆ left I J ∨ I' ⊆ right I J) :
    Commute U V := by sorry

theorem product_phi (hab : Disjoint A B) (hu : Product d A B h t U)
    (hv : reassociate d A' B' D' I' h' V)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B' ∪ D')) : Commute U V := by sorry

theorem pole_total (d : S → Bool) (hab : Disjoint A B) (hs : A ∪ B ⊆ D)
    (h : ℝ) {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
    Commute (pole d A B I h) (block d D i j) := by sorry

theorem phi_inside (hab : Disjoint A B) (hbd : Disjoint B D)
    (hv : reassociate d A B D I h V) (hs : A ∪ B ∪ D ⊆ A')
    {i j : α} (hi : i ∈ I) (hj : j ∈ I) : Commute V (block d A' i j) := by sorry

theorem phi_outside (hv : reassociate d A B D I h V)
    (hs : Disjoint (A ∪ B ∪ D) A') (i j : α) : Commute V (block d A' i j) := by sorry

theorem ancestor (hab : Disjoint A B) (hbd : Disjoint B D) (hab' : Disjoint A' B')
    (hv : reassociate d A B D I h V) (hu : Product d A' B' h' s U)
    (hs : A ∪ B ∪ D ⊆ A' ∨ A ∪ B ∪ D ⊆ B') (hi : I' ⊆ I) : Commute U V := by sorry

end FourierSchur.TwistTree

end
end

-- Twist Tree Ordered
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Ordered bisection and the number of alphabet levels

The right mask is a terminal segment of the sorted current interval.
The two children receive the floor and ceiling of half its cardinality.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Finset TwistSites TwoGroupsSibling

variable {α : Type*} [LinearOrder α] {I : Finset α}

def depth {K : Finset α} : Tree K → ℕ
  | .leaf _ => 0
  | .branch _ l r => max (depth l) (depth r) + 1

def Balanced {K : Finset α} : Tree K → Prop
  | .leaf _ => True
  | .branch J l r => 1 < K.card ∧ (left K J).card = K.card / 2 ∧
      (right K J).card = (K.card+1) / 2 ∧ Balanced l ∧ Balanced r

theorem ordered_halves (I : Finset α) : ∃ J : Finset α,
    (∀ i ∈ left I J, ∀ j ∈ right I J, i < j) ∧
    (left I J).card = I.card / 2 ∧ (right I J).card = (I.card+1) / 2 := by sorry

theorem ordered_bound (n : ℕ) (I : Finset α) (hI : I.card ≤ 2^n) :
    ∃ t : Tree I, Ordered t ∧ Balanced t ∧ depth t ≤ n := by sorry

theorem ordered_tree (I : Finset α) :
    ∃ t : Tree I, Ordered t ∧ depth t ≤ Nat.clog 2 I.card := by sorry

theorem depth_bound (t : Tree I) : I.card ≤ 2^depth t := by sorry

theorem balanced_tree (I : Finset α) :
    ∃ t : Tree I, Ordered t ∧ Balanced t ∧ depth t = Nat.clog 2 I.card := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Weights
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Telescoping down an arbitrary ordered alphabet tree

The two child sizes need not be equal. At each cut the denominator
Gamma factor cancels the numerator of the corresponding child, while
the real exponents count letters strictly below and above the output.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsWeights
open Finset TwistSites HilbertConnection MixedConnection TwistTree
open TwoGroupsFrameSites TwoGroupsCup TwoGroupsSibling TwoGroupsAsymptotic
open TwoGroupsAbel Complex

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {o : S → Bool} {A D : Finset S} {X : α → α → Space S α}
  {K J : Finset α} {h : ℝ} {W : Op (Space S α)}

def score (K : Finset α) (j : α) : ℝ :=
  ∑ i ∈ K, if i < j then (1:ℝ) else if j < i then -1 else 0

def weight (K : Finset α) (h : ℝ) (j : α) := amp h K.card 1 (score K j)

def coloured (X : α → α → Space S α) (K : Finset α) (h : ℝ) : Space S α :=
  ∑ j ∈ K, weight K h j • X j j

theorem telescope (h : ℝ) (p m : ℕ) (x y : ℝ) :
    amp h p m x * amp h m 1 y = amp h p 1 (x+y) := by sorry

omit [Fintype α] in
theorem score_sum (K J : Finset α) (j : α) :
    score K j = score (left K J) j + score (right K J) j := by sorry

omit [Fintype α] in
theorem left_weight (hs : ∀ i ∈ left K J, ∀ j ∈ right K J, i < j)
    {i : α} (hi : i ∈ left K J) (h : ℝ) :
    weight K h i =
      amp h K.card (left K J).card (-(right K J).card : ℝ) * weight (left K J) h i := by sorry

omit [Fintype α] in
theorem right_weight (hs : ∀ i ∈ left K J, ∀ j ∈ right K J, i < j)
    {i : α} (hi : i ∈ right K J) (h : ℝ) :
    weight K h i =
      amp h K.card (right K J).card (left K J).card * weight (right K J) h i := by sorry

theorem branch (X : α → α → Space S α)
    (hs : ∀ i ∈ left K J, ∀ j ∈ right K J, i < j) (h : ℝ) :
    coloured X K h =
      amp h K.card (left K J).card (-(right K J).card : ℝ) • coloured X (left K J) h +
      amp h K.card (right K J).card (left K J).card • coloured X (right K J) h := by sorry

theorem untouched (hx : Frame o A D false true X) (had : Disjoint A D)
    {t : TwistTree.Tree K} (hw : Product o A D h t W) {j : α} (hj : j ∉ K) :
    W (X j j) = X j j := by sorry

theorem descend (hx : Frame o A D false true X) (had : Disjoint A D)
    {t : TwistTree.Tree K} (hw : Product o A D h t W) (ht : Ordered t) :
    W (cup X K) = coloured X K h := by sorry

variable {d : ℕ}

theorem score_fin (i : Fin d) : score univ i = 1 - (d:ℝ) + 2 * i.val := by sorry

def scalar (h : ℝ) (d : ℕ) := amp h d 1 (1-(d:ℝ))

theorem scalar_ne (h : ℝ) (d : ℕ) : scalar h d ≠ 0 := by sorry

theorem weight_fin (h : ℝ) (j : Fin d) :
    weight univ h j = scalar h d * ((Real.exp (-Real.pi*h) : ℂ)⁻¹)^j.val := by sorry

theorem complete {X : Fin d → Fin d → Space S (Fin d)} {W : Op (Space S (Fin d))}
    (hx : Frame o A D false true X) (had : Disjoint A D)
    {t : TwistTree.Tree (Finset.univ : Finset (Fin d))} (hw : Product o A D h t W)
    (ht : Ordered t) : W (∑ j, X j j) =
      scalar h d • ∑ j, ((Real.exp (-Real.pi*h) : ℂ)⁻¹)^j.val • X j j := by sorry

end FourierSchur.TwoGroupsWeights

end
end

-- C Two Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact absorption of all errors into receiving diagonal blocks -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoSweep
open CTwoBase CTwoRow CTwoStability CTwoSystem
open CTwoRound (Kernel decode)
variable {m w : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem solved {X Y : Block ι} (h : X * Y = 1) :
    IsUnit X.det ∧ X⁻¹ = Y := by sorry

variable (K : Kernel ι w) (T : Data m ι w) (p : Fin m → Bool)

def pivot (d : Bool) (i : Fin m) : Block ι :=
  decode (diag T i (select d p i)) - decode (corr K T p d i)

def exactAt (d : Bool) (i : Fin m) : Block ι :=
  if h : 0 < (pos d i).val then
    let j := prev d i h
    decode (side T d i) * (pivot K T p d j)⁻¹ * decode (side T (!d) j)
  else 0

def debt (d : Bool) (i : Fin m) : Block ι :=
  exactAt K T p d i - decode (corr K T p d i)

theorem exact_adj (d : Bool) {i j : Fin m} (h : (pos d j).val+1 = (pos d i).val) :
    exactAt K T p d i = decode (side T d i) * (pivot K T p d j)⁻¹ * decode (side T (!d) j) := by sorry

theorem unroll (d : Bool) (j : Fin m) (X : Fin m → Block ι)
    (h : link T d j X = -(exactAt K T p d j * X j)) :
    pivot K T p d j * X j =
      (decode (diag T j (select d p j)) + debt K T p d j) * X j + link T d j X := by sorry

theorem propagate (d : Bool) (i : Fin m) (X : Fin m → Block ι)
    (hu : ∀ j, pos d j < pos d i → IsUnit (pivot K T p d j).det)
    (hx : ∀ j, pos d j < pos d i →
      (decode (diag T j (select d p j)) + debt K T p d j) * X j +
        link T d j X + link T (!d) j X = 0) :
    link T d i X = -(exactAt K T p d i * X i) := by sorry

def observed (d : Bool) : Finset (Fin m) := if d then Finset.univ else ∅

omit [Fintype ι] [DecidableEq ι] in
theorem initial_diag (d : Bool) (j : Fin m) :
    diagonal (band T) p (observed d) j = decode (diag T j (select d p j)) := by sorry

omit [DecidableEq ι] in
theorem missing_side (d : Bool) (i : Fin m) (X : Fin m → Block ι)
    (hx : ∀ j ∉ initial d i, X j = 0) : link T (!d) i X = 0 := by sorry

def point (d : Bool) (i : Fin m) : ↑(initial d i) := ⟨i,(initial_iff d i i).mpr le_rfl⟩

theorem one_sided (d : Bool) (i : Fin m)
    (hu : ∀ j, pos d j < pos d i → IsUnit (pivot K T p d j).det)
    (hv : IsUnit (perturbed (band T) p (observed d) (initial d i) (debt K T p d)).det) :
    IsUnit (pivot K T p d i).det ∧
    ∀ a b, (pivot K T p d i)⁻¹ a b =
      (perturbed (band T) p (observed d) (initial d i) (debt K T p d))⁻¹
        (point d i,a) (point d i,b) := by sorry

end FourierSchur.CTwoSweep

end
end

-- C Two Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Matrix inverse updates and the terminal dyadic probability

The determinant circuit and adjugate share the same integer scale.
All subsequent arithmetic is exact up to a single integer division. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.CTwoRound
open BitCircuit CTwoRoundMatrix CTwoRoundScalar CTwoRoundWords
open ElementaryRatio (division div_cost)
variable {I : Type} [Fintype I] {w : ℕ}

def entry (i j : I) (z : State I w) : W w :=
  signed w (division w (ratio i j z))

def read (p : ℕ) (i j : I) (z : CTwoRoundWords.Inv I w) : BitVec (p+1) :=
  clip (size I w) p (division p (half i j z))

theorem entry_cost (w : ℕ) (i j : I) :
    HasCost (entry (w:=w) i j) (scalarCost (Fintype.card I) w 0) := by sorry

theorem read_cost (w L : ℕ) (i j : I) :
    HasCost (read (w:=w) (12*L+1) i j) (scalarCost (Fintype.card I) w L) := by sorry

variable [DecidableEq I]

def product (z : Data I w) : M I w := fun i j =>
  entry i j (z,CTwoDet.compute (pair z.1 z.2.1))

def finish (L : ℕ) (i j : I) (z : Last I w) : BitVec (12*L+2) :=
  read (12*L+1) i j (CTwoDet.compute (triple z.1 z.2.1 z.2.2))

theorem product_cost (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) :
    HasCost (product (I:=I) (w:=w)) (cost (Fintype.card I) w 0) := by sorry

theorem finish_cost (w L : ℕ) (i j : I) :
    HasCost (finish (w:=w) L i j) (cost (Fintype.card I) w L) := by sorry

theorem product_error (D F A B : M I w) (h : IsUnit (decode D - decode F).det)
    (i j : I) (ht : |(decode A * (decode D - decode F)⁻¹ * decode B) i j| ≤ (2:ℝ)^w) :
    |decode (product (D,F,A,B)) i j - (decode A * (decode D - decode F)⁻¹ * decode B) i j| ≤
      ((2:ℝ)^w)⁻¹ := by sorry

theorem finish_error (D F G : M I w) (h : IsUnit (decode D - decode F - decode G).det)
    (L : ℕ) (i j : I) :
    |((finish L i j (D,F,G)).toNat:ℝ)/2^(12*L+1) -
      min 1 (max 0 (((decode D - decode F - decode G)⁻¹ i j)/2))| ≤
      ((2:ℝ)^(12*L+1))⁻¹ := by sorry

theorem finish_bound (L : ℕ) (i j : I) (z : Last I w) :
    (finish L i j z).toNat ≤ 2^(12*L+1) := by sorry

def kernel (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) : Kernel I w where
  product := product
  finish := finish
  product_cost := product_cost I w
  finish_cost := finish_cost w
  product_error := product_error
  finish_error := finish_error
  finish_bound := finish_bound

end FourierSchur.CTwoRound

end
end

-- A2 TM Log Coeff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. A finite rational formula for every quantized logarithm coefficient -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.A2TMLog
open Polynomial Finset
open ElementaryFunctions (rescale)

theorem coeff_binomial (a : ℝ) (r i : ℕ) :
    ((1 - C a * X)^r).coeff i = (r.choose i:ℝ) * (-a)^i := by sorry

/-- The expression used for a hardwired entry. All operations up to
quantization are on rational numbers, including the constant term. -/
def coefficient (p d k i : ℕ) : ℚ :=
  (if i = 0 then ((k:ℚ)+1-d) *
    ∑ j ∈ range (p+k+d+5), ((2:ℚ)⁻¹)^(j+1) / ((j:ℚ)+1) else 0) -
  ∑ j ∈ range (p+2),
    ((j+1).choose i : ℚ) * (-((2:ℚ)^(k+1))⁻¹)^i / ((j:ℚ)+1)

theorem coefficient_real (p d k i : ℕ) :
    (rescale d (logPoly p d k)).coeff i =
      (if i = 0 then ((k:ℝ)+1-d) * two (p+k+d+5) else 0) -
      ∑ j ∈ range (p+2), ((j+1).choose i:ℝ) * (-((2:ℝ)^(k+1))⁻¹)^i / ((j:ℝ)+1) := by sorry

theorem coefficient_eq (p d k i : ℕ) :
    (rescale d (logPoly p d k)).coeff i = (coefficient p d k i : ℝ) := by sorry

def rounded (p d k b i : ℕ) : ℤ :=
  ⌊coefficient p d k i * 2^b⌋

theorem rounded_eq (p d k b i : ℕ) :
    ⌊(rescale d (logPoly p d k)).coeff i * 2^b⌋ = rounded p d k b i := by sorry

end FourierSchur.A2TMLog

end
end

-- C Build Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. The finite words and the block layout of the coefficient generator. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildBase
open CFourSlots CFourCoeff ElementaryFixed

abbrev Tick (L : ℕ) := BitVec (L+2)
abbrev Time (L : ℕ) := Tick L × Tick L
abbrev Power (L : ℕ) := BitVec (500*L^2+2)
abbrev Powers (L : ℕ) := Deg L → Power L
abbrev SlotState (L : ℕ) := Code L → Bool × Tick L × Powers L
abbrev SiteInfo (L : ℕ) := Tick L × Powers L
abbrev Lane (L : ℕ) := Unit ⊕ Bool ⊕ (Bool × Code L × Deg L)
abbrev RawInput (m L : ℕ) := Fin m → (Bool → Tick L) × (Bool → Bool)
abbrev Scalar (L : ℕ) := CBuildFixed.Word L
abbrev Band (m L : ℕ) := Fin m → Fin 3 → Lane L → Lane L → Scalar L

end FourierSchur.CBuildBase

end
end

-- C Build Fixed Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Joint magnitude and absolute error bounds on fixed-point values -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildFixedBound
open CBuildFixed ElementaryFixed CFourNumeric CFourKernel
open Finset hiding val

def B (L : ℕ) := (2:ℝ)^(50*L^2)
def ulp (L : ℕ) := ((2:ℝ)^(p L))⁻¹

variable {L e f : ℕ} {x y : Word L} {a b : ℝ}

theorem B_eq (L : ℕ) : B L = size L ^ (50*L) := by sorry

theorem digits (L e : ℕ) : B L ^ e = (2:ℝ)^((50*e)*L^2) := by sorry

theorem scale_eq (L : ℕ) : B L ^ 100 = (2:ℝ)^(p L) := by sorry

theorem base_small (h : 32 ≤ size L) : size L ≤ B L := by sorry

theorem big (h : 32 ≤ size L) : 32 ≤ B L := by sorry

theorem oneB (L : ℕ) : 1 ≤ B L := by sorry

theorem up (L : ℕ) (h : e ≤ f) : B L ^ e ≤ B L ^ f := by sorry

theorem one_power (L e : ℕ) : 1 ≤ B L ^ e := by sorry

theorem ulp_pos (L : ℕ) : 0 < ulp L := by sorry

theorem ulp_le (L : ℕ) : ulp L ≤ 1 := by sorry

theorem ulp_power (L : ℕ) {n k : ℕ} (h : n+k = 100) :
    B L ^ n * ulp L = ((2:ℝ)^((50*k)*L^2))⁻¹ := by sorry

theorem range_bound (L : ℕ) (h : e ≤ 100) : B L ^ e ≤ 2^(p L) := by sorry

def Good (L e : ℕ) (x : Word L) (a : ℝ) : Prop :=
  |a| ≤ B L ^ e ∧ |val x - a| ≤ B L ^ e * ulp L

theorem Good.raise (hx : Good L e x a) (h : e ≤ f) : Good L f x a := by sorry

theorem Good.bound (hx : Good L e x a) : |val x| ≤ 2 * B L ^ e := by sorry

theorem Good.exact (hx : val x = a) (ha : |a| ≤ B L ^ e) : Good L e x a := by sorry

theorem Good.quantize (ha : |a| ≤ B L ^ e) (h : e ≤ 100) :
    Good L e (quant (p L) a) a := by sorry

theorem Good.mul (h : 32 ≤ size L) (hx : Good L e x a) (hy : Good L f y b)
    (he : e + f + 1 ≤ 100) : Good L (e+f+1) (ElementaryFixed.mul x y) (a*b) := by sorry

theorem Good.sub (h : 32 ≤ size L) (hx : Good L e x a) (hy : Good L e y b)
    (he : e+1 ≤ 100) : Good L (e+1) (x-y) (a-b) := by sorry

theorem val_sum {ι : Type} (s : Finset ι) (z : ι → Word L)
    (h : |∑ i ∈ s, val (z i)| ≤ 4 * 2^(p L)) :
    val (∑ i ∈ s, z i) = ∑ i ∈ s, val (z i) := by sorry

theorem Good.sum {ι : Type} (s : Finset ι) (z : ι → Word L) (v : ι → ℝ)
    (hc : (s.card:ℝ) ≤ B L) (he : e+1 ≤ 100)
    (hz : ∀ i ∈ s, Good L e (z i) (v i)) :
    Good L (e+1) (∑ i ∈ s, z i) (∑ i ∈ s, v i) := by sorry

end FourierSchur.CBuildFixedBound

end
end

-- C Build Fixed Operations
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Scalar evaluation programs on the common grid -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildFixed
open ElementaryFixed CFourCoeff CFourNumeric
open Finset hiding val

def w (L : ℕ) := 2*p L+4

def radius (L : ℕ) := 2*L+4

def invWord (L : ℕ) (x : Word L) : Word L :=
  (ElementaryRatio.division (p L) (quant (p L) 1,x)).2.setWidth (w L)

def logWord (L : ℕ) (x : Word L) : Word L :=
  ElementaryArithmetic.shorten _ (p L)
    ((Elementary.logarithm (w L) (p L) (p L) (by unfold w; omega)).choose x)

def diagonal (L : ℕ) (y : Word L) : Word L :=
  ElementaryArithmetic.shorten _ (p L)
    ((Elementary.exponential (w L) (p L) (p L) (radius L) (by unfold w; omega)).choose y)

def powerWord (L : ℕ) (x : Word L) : ℕ → Word L
  | 0 => quant (p L) 1
  | k+1 => mul (powerWord L x k) x

def monomial (L : ℕ) (x d : Word L) (k a : ℕ) : Word L :=
  mul (mul (powerWord L (0-x) (k-a)) (quant (p L) (k.choose a)))
    (powerWord L (invWord L d) k)

def expansion (L : ℕ) (x d : Word L) (a : ℕ) : Word L :=
  ∑ k ∈ range (degree L+1), monomial L x d k a

def raw (L : ℕ) (a : Deg L) (x : rawInput L) : Word L :=
  mul x.1 (mul (mul x.2.1 (invWord L x.2.2.2))
    (expansion L x.2.2.1 x.2.2.2 a.val))

def index (L a : ℕ) : Deg L :=
  ⟨min a (degree L),Nat.lt_succ_of_le (min_le_right _ _)⟩

def summand (L : ℕ) (x : evalInput L) (k a : ℕ) : Word L :=
  mul (monomial L x.1 x.2.1 (k+1) a)
    (mul (x.2.2 (index L a)) (quant (p L) (1/((k:ℝ)+1))))

def evaluate (L : ℕ) (x : evalInput L) : Word L :=
  mul (logWord L x.2.1) (x.2.2 (index L 0)) -
    ∑ k ∈ range (degree L), ∑ a ∈ range (k+2), summand L x k a

theorem evaluate_zero {L : ℕ} (x : evalInput L) (hu : ∀ a, val (x.2.2 a) = 0) :
    val (evaluate L x) = 0 := by sorry

end FourierSchur.CBuildFixed

end
end

-- C One Rotation Arithmetic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Computing a binary half angle with two square roots and a ratio -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.COneRotation
open BitCircuit ElementaryArithmetic ElementaryRatio ElementarySize
open ElementaryFixed (W val)
open ElementaryFunctions (input boundedCost)
open ElementarySeries (arcLength)

variable {d p n m L : ℕ}

def unit (d w : ℕ) : BitVec w := BitVec.ofInt _ (2^d)

theorem unit_decode (d w : ℕ) (hw : d+2 ≤ w) : decode d (unit d w) = 1 := by sorry

theorem widen (x : BitVec n) (h : n < m) : (x.setWidth m).toInt = (x.toNat:ℤ) := by sorry

def leftRoot (p : ℕ) (x : BitVec (d+1)) :=
  sqrtWord d p (minus (x.setWidth (d+2),0))

def rightRoot (p : ℕ) (x : BitVec (d+1)) :=
  sqrtWord d p (minus (unit d (d+2),x.setWidth (d+2)))

abbrev rootWidth (d p : ℕ) := d+2+3+p+1

def pair (p : ℕ) (x : BitVec (d+1)) : Pair (rootWidth d p+1+3) :=
  (plus (0,(rightRoot p x).setWidth (rootWidth d p+1)),
   plus (unit p (rootWidth d p+1),(leftRoot p x).setWidth (rootWidth d p+1)))

def mag (p : ℕ) (x : BitVec n) : ℝ := (x.toNat : ℝ) / 2^p

theorem mag_nonneg (p : ℕ) (x : BitVec n) : 0 ≤ mag p x := by sorry

theorem mag_le {x : BitVec (d+1)} (hx : x.toNat < 2^d) : mag d x ≤ 1 := by sorry

theorem root_error (p : ℕ) (x : BitVec n) (hx : 0 ≤ decode d x) :
    |mag p (sqrtWord d p x) - Real.sqrt (decode d x)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem roots (p : ℕ) (x : BitVec (d+1)) (hx : x.toNat < 2^d) :
    |mag p (leftRoot p x) - Real.sqrt (mag d x)| ≤ ((2:ℝ)^p)⁻¹ ∧
    |mag p (rightRoot p x) - Real.sqrt (1-mag d x)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

abbrev pairWidth (d p : ℕ) := rootWidth d p+1+3
abbrev ratioWidth (d p : ℕ) := pairWidth d p+p+1+1

def ratio (p : ℕ) (x : BitVec (d+1)) : BitVec (ratioWidth d p) :=
  (division p (pair p x)).2.setWidth _

theorem pair_value (p : ℕ) (x : BitVec (d+1)) :
    decode p (pair p x).1 = mag p (rightRoot p x) ∧
    decode p (pair p x).2 = 1+mag p (leftRoot p x) := by sorry

theorem ratio_accuracy (p : ℕ) (x : BitVec (d+1)) (hx : x.toNat < 2^d) :
    |input p (ratio p x) - slope (mag d x)| ≤ 3*((2:ℝ)^p)⁻¹ := by sorry

def rootFee (d p : ℕ) := 2+(d+2)*2+(2+16*(d+2+4)^3+8*(d+2+4)^2)+sqrtCharge (d+2+3) d p

def partFee (d p : ℕ) :=
  2+(rootFee d p+(rootWidth d p+1)*2)+8*(rootWidth d p+1+4)^2

def ratioFee (d p : ℕ) :=
  partFee d p+partFee d p+divCharge (pairWidth d p) p+ratioWidth d p*2

theorem roots_cost (d p : ℕ) :
    HasCost (fun x : BitVec (d+1) => leftRoot p x) (rootFee d p) ∧
    HasCost (fun x : BitVec (d+1) => rightRoot p x) (rootFee d p) := by sorry

theorem ratio_cost (d p : ℕ) : HasCost (fun x : BitVec (d+1) => ratio p x) (ratioFee d p) := by sorry

theorem ratio_fee_poly {f g : ℕ → ℕ} (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun i => ratioFee (f i) (g i)) := by sorry

end FourierSchur.COneRotation

end
end
