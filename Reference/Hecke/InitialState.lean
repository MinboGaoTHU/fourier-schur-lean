import Reference.Hecke.Prefix
import Reference.Hecke.SuccessiveMeasurements
import Reference.RepresentationTheory.SchurEncoding
import Reference.CircuitPrimitives.SmallAmplify
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.Fourier.RestrictedTransform
import Reference.Interactions.CommutatorIdentity
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Reference.SchurTransform.TrimmingCost
import Mathlib.Data.BitVec
import Reference.ExteriorPowers.MomentEstimates
import Reference.Interactions.PhaseLogBounds
import Reference.CircuitPrimitives.CapacityInput

-- Hecke Initial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! D.5. The compression obtained by appending copies of the largest
letter is supported on the two prescribed prefix paths. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HeckeInitial
open Tableaux HeckeTensor HeckeCharacter Matrix
open HeckeUnits (Path)
open AlphabetMask (high Mask)
variable {k n d : ℕ} {t : ℝ}

def mask (k n : ℕ) : Mask (k+n) 1 k :=
  ⟨fun i => if h : i.val < k then Sum.inr ⟨i.val,h⟩ else Sum.inl 0, by
    constructor
    · intro i j a b h ha hb
      split at ha <;> try contradiction
      split at hb <;> try contradiction
      rw [← Sum.inr.inj ha, ← Sum.inr.inj hb]
      exact h
    · intro a
      exact ⟨Fin.castAdd n a, dif_pos a.isLt⟩⟩

theorem mask_slot (n : ℕ) (i : Fin k) :
    (mask k n).val (Fin.castAdd n i) = Sum.inr i := by sorry

/-- Append n copies of the largest letter. -/
def J (n : ℕ) (x : Word k d) : Word (k+n) (d+1) :=
  Hecke.fill (high 1 d).l (high 1 d).r (mask k n).val x

theorem J_slot (n : ℕ) (x : Word k d) (i : Fin k) :
    J n x (Fin.castAdd n i) = (x i).castSucc := by sorry

theorem J_last (n : ℕ) (x : Word k d) (j : Fin n) :
    J n x (Fin.natAdd k j) = Fin.last d := by sorry

theorem J_exchange (n : ℕ) (x : Word k d) (i j : Fin k) :
    Hecke.exchange (Fin.castAdd n i) (Fin.castAdd n j) (J n x) =
      J n (Hecke.exchange i j x) := by sorry

theorem compress_mem (ht : 0 < t) (k n d : ℕ) (A : Blocks (k+n)) :
    ∃ B : Blocks k, (lift (k+n) (d+1) t A).submatrix (J n) (J n) = lift k d t B := by sorry

/-- The restriction of every row action to words ending in the fixed suffix. -/
def Acts (n : ℕ) (A : Mat (k+n) (d+1)) (B : Mat k d) : Prop :=
  ∀ f : Word (k+n) (d+1) → ℂ, (A *ᵥ f) ∘ J n = B *ᵥ (f ∘ J n)

theorem Acts.add {A B : Mat (k+n) (d+1)} {U V : Mat k d} (ha : Acts n A U)
    (hb : Acts n B V) : Acts n (A+B) (U+V) := by sorry

theorem Acts.mul {A B : Mat (k+n) (d+1)} {U V : Mat k d} (ha : Acts n A U)
    (hb : Acts n B V) : Acts n (A*B) (U*V) := by sorry

theorem Acts.compress {A : Mat (k+n) (d+1)} {U : Mat k d} (ha : Acts n A U)
    (M : Mat (k+n) (d+1)) :
    (A*M).submatrix (J n) (J n) = U * M.submatrix (J n) (J n) := by sorry

theorem acts_family (n d : ℕ) (t : ℝ) {i j : Fin k} (h : i.val+1 = j.val) :
    Acts n (family t (k+n) (d+1) i.val) (family t k d i.val) := by sorry

theorem acts_J (ht : 0 < t) (n d : ℕ) (i : Fin k) :
    Acts n (PrefixContents.J (d+1) t (Fin.castAdd n i)) (PrefixContents.J d t i) := by sorry

theorem compress_left (ht : 0 < t) (k n d : ℕ) {s : Shape (k+n)} (P Q : SYT s) :
    PrefixContents.projector d t (PrefixContents.initial k n ⟨s,P⟩) *
      (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) =
      (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) := by sorry

theorem compress_right (ht : 0 < t) (k n d : ℕ) {s : Shape (k+n)} (P Q : SYT s) :
    (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) *
      PrefixContents.projector d t (PrefixContents.initial k n ⟨s,Q⟩) =
      (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) := by sorry

theorem sandwich {r : Shape k} (P Q : SYT r) (B : Blocks k) :
    unit P P * B * unit Q Q = B r P Q • unit P Q := by sorry

theorem initial (ht : 0 < t) {s : Shape (k+n)} {r : Shape k}
    (P Q : SYT s) (P' Q' : SYT r)
    (hP : PrefixContents.initial k n ⟨s,P⟩ = ⟨r,P'⟩)
    (hQ : PrefixContents.initial k n ⟨s,Q⟩ = ⟨r,Q'⟩) :
    ∃ α : ℂ, (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) =
      α • lift k d t (unit P' Q') := by sorry

theorem initial_different (ht : 0 < t) (k n d : ℕ) {s : Shape (k+n)}
    (P Q : SYT s) (h : YoungPrefix.shape (Nat.le_add_right k n) P ≠
      YoungPrefix.shape (Nat.le_add_right k n) Q) :
    (lift (k+n) (d+1) t (unit P Q)).submatrix (J n) (J n) = 0 := by sorry

end FourierSchur.HeckeInitial

end
end

-- Cut Width Cartan
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The component of highest weight a + b

An alternant coefficient computes the highest summand in the product
of two Schur characters. This proof works directly at every deformation
parameter and also supplies the auxiliary joint support in Lemma 5.6. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CutWidthCartan
open Tableaux SchurIndependent Branching HeckeTensor HeckeCharacter ResidualTrace Matrix
open HighestWeight (shapeWeight shapeWeight_antitone weight highest)
variable {d k n : ℕ} {a : Fin d → ℕ} {b : Shape n} {t : ℝ}

theorem leading (ha : Antitone a) (hb : height b ≤ d)
    (σ : Equiv.Perm (Fin d)) (G : SSYT b d) :
    (shifted a ∘ σ.symm) + weight G = shifted (a + shapeWeight b d) ↔
      σ = 1 ∧ G = highest b hb := by sorry

def cartanPoly (a : Fin d → ℕ) (b : Shape n) : (Fin d → ℕ) →₀ ℂ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ G : SSYT b d,
    Finsupp.single ((shifted a ∘ σ.symm) + weight G) ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem cartan_coeff (ha : Antitone a) (hb : height b ≤ d) :
    (Finsupp.lapply (R := ℂ) (shifted (a + shapeWeight b d))) (cartanPoly a b) = 1 := by sorry

theorem cartan_eval (a : Fin d → ℕ) (b : Shape n) (x : Fin d → ℂ) :
    evalPoly d (cartanPoly a b) x = alternant a x * character b x := by sorry

theorem cartan_sum (ht : 0 < t) (ha : Antitone a) (hb : height b ≤ d)
    (A : Blocks k)
    (hA : ∀ x : Fin d → ℂ, (D k x * lift k d t A).trace = schur a x * character b x) :
    (∑ r : Good k d, if shapeWeight r.val d = a + shapeWeight b d then
      (A r.val).trace else 0) = 1 := by sorry

end FourierSchur.CutWidthCartan

end
end

-- Small Fourier
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. Normalization and the inverse-content moment without using
a hook-length formula. Take the same inverse Fourier row on two translated
copies of the subgroup. Their inner product is one for the identity and
zero for distinct cosets. Evaluate it again in the extended tableau basis. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset YoungForm
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

theorem rows (L M : FourierLabel k) :
    (∑ g, Tableaux.fourier (young k) L g * Tableaux.fourier (young k) M g) =
      if L = M then 1 else 0 := by sorry

theorem columns (g t : Perm k) :
    (∑ L, Tableaux.fourier (young k) L g * Tableaux.fourier (young k) L t) =
      if g = t then 1 else 0 := by sorry

def slice (r : Perm (k+1)) (L : FourierLabel k) (M : FourierLabel (k+1)) : ℝ :=
  ∑ g, Tableaux.fourier (young (k+1)) M (r * lift g) * Tableaux.fourier (young k) L g

theorem slice_entry (h : Covers μ s) (r : Perm (k+1)) (L : FourierLabel k)
    (U : SYT s) (T : SYT μ) :
    slice r L ⟨s,U,grow h T⟩ =
      ∑ P : SYT μ, ((young (k+1)).rho s r U (grow h P) * coefficient μ s) *
        (if (⟨μ,P,T⟩ : FourierLabel k) = L then 1 else 0) := by sorry

theorem slice_at (h : Covers μ s) (r : Perm (k+1)) (U : SYT s) (P Q : SYT μ) :
    slice r ⟨μ,P,Q⟩ ⟨s,U,grow h Q⟩ = (young (k+1)).rho s r U (grow h P) * coefficient μ s := by sorry

theorem slice_support (L : FourierLabel k) (M : FourierLabel (k+1))
    (hoff : ∀ t : Up L.1, M ≠ pair ⟨L,t⟩) : slice 1 L M = 0 := by sorry

def overlap (r : Perm (k+1)) (L : FourierLabel k) : ℝ :=
  ∑ M, slice 1 L M * slice r L M

theorem overlap_tableaux (r : Perm (k+1)) (P Q : SYT μ) :
    overlap r ⟨μ,P,Q⟩ =
      ∑ t : Up μ, probability μ t.val *
        (young (k+1)).rho t.val r (grow t.property P) (grow t.property P) := by sorry

theorem overlap_group (r : Perm (k+1)) (L : FourierLabel k) :
    overlap r L = ∑ g, Tableaux.fourier (young k) L g *
      ∑ t, (if lift g = r * lift t then 1 else 0) * Tableaux.fourier (young k) L t := by sorry

theorem overlap_one (L : FourierLabel k) : overlap 1 L = 1 := by sorry

theorem overlap_off (r : Perm (k+1)) (hr : r (Fin.last k) ≠ Fin.last k)
    (L : FourierLabel k) : overlap r L = 0 := by sorry

theorem total (μ : Shape k) : ∑ t : Up μ, probability μ t.val = 1 := by sorry

theorem normalization (μ : Shape k) : ∑ t : Up μ, (coefficient μ t.val)^2 = 1 := by sorry

theorem generation_diagonal (s : Shape k) (T : SYT s) (i j : Fin k) (h : i ≠ j) :
    generator s i j T T = (axial T i j : ℝ)⁻¹ := by sorry

theorem moment {μ : Shape (k+1)} (P : SYT μ) :
    ∑ t : Up μ, probability μ t.val /
      ((content (extra t.property) - content (P.val.symm (Fin.last k)) : ℤ) : ℝ) = 0 := by sorry

end FourierSchur.SmallFourier

end
end

-- Small Fourier Layer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. The preceding Fourier transform is applied once, outside
the layer destined for amplitude amplification. Prove uniform overlap for
two independent vectors, not just the success probability on basis inputs. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset YoungForm WithLp
open scoped Classical Matrix
variable {k : ℕ}

theorem transform_eq (x : Perm k → ℂ) :
    transform x = Coherent.block (Fin.last k) *ᵥ x := by sorry

theorem transform_norm (x : Perm k → ℂ) :
    ∑ L, ‖transform x L‖^2 = ∑ g, ‖x g‖^2 := by sorry

theorem transform_surjective (k : ℕ) : Function.Surjective (transform (k := k)) := by sorry

def source (x : Perm (k+1) → ℂ) (i : Fin (k+1)) : FourierLabel k → ℂ :=
  transform (fun g => x (cycle i * lift g))

def target (x : Perm (k+1) → ℂ) (_ : Fin (k+1)) (L : FourierLabel (k+1)) : ℂ :=
  (uniform k : ℂ) * transform x L

def layer (z : Fin (k+1) → FourierLabel k → ℂ) (i : Fin (k+1)) : FourierLabel (k+1) → ℂ :=
  action (cycle i) (branch (z i))

theorem layer_source (x : Perm (k+1) → ℂ) : layer (source x) = prepare x := by sorry

theorem source_norm (x : Perm (k+1) → ℂ) :
    ∑ i, ∑ L, ‖source x i L‖^2 = ∑ g, ‖x g‖^2 := by sorry

theorem uniform_sq (k : ℕ) : uniform k ^ 2 = (k+1:ℝ)⁻¹ := by sorry

theorem uniform_mass (k : ℕ) : ∑ _ : Fin (k+1), uniform k ^ 2 = 1 := by sorry

theorem target_norm (x : Perm (k+1) → ℂ) :
    ∑ i, ∑ L, ‖target x i L‖^2 = ∑ g, ‖x g‖^2 := by sorry

theorem layer_norm (z : Fin (k+1) → FourierLabel k → ℂ) :
    ∑ i, ∑ L, ‖layer z i L‖^2 = ∑ i, ∑ L, ‖z i L‖^2 := by sorry

theorem prepare_norm (x : Perm (k+1) → ℂ) :
    ∑ i, ∑ L, ‖prepare x i L‖^2 = ∑ g, ‖x g‖^2 := by sorry

theorem project_norm (x : Perm (k+1) → ℂ) :
    ∑ L, ‖project (prepare x) L‖^2 = (k+1:ℝ)⁻¹ * ∑ g, ‖x g‖^2 := by sorry

theorem success (x y : Perm (k+1) → ℂ) :
    ∑ i, ∑ L, star (target x i L) * prepare y i L =
      (uniform k : ℂ) * ∑ i, ∑ L, star (target x i L) * target y i L := by sorry

end FourierSchur.SmallFourier

end
end

-- Grid Grover Pipeline
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma E.1, physical synthesis of the flagged amplitude-amplification procedure -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverPipeline
open Model Control ExactThree MPSControl BitCircuit ElementaryFixed

theorem compile {I : Type} [Encoding I] {n b d K p : ℕ}
    (hp : 1 ≤ p)
    (f : (BitVec n × BitVec n) × (BitVec b × I) → C d) (hf : HasCost f K)
    (aux : Bits b → I) (c : Circuit (n+n)) (ψ : Space (n+n))
    (hc : run c (ket (zeroBits (n+n))) = ψ)
    (v z : Bits b → Space (n+n)) (δ ε : ℝ) (hε : 0 ≤ ε)
    (hflag : ∀ i : Bits b, ∀ x : BitVec n × BitVec n,
      ‖cv (f (x,GridFlagAux.bitvec b i,aux i))‖ ≤ 1)
    (hs : ∀ i : Bits b, ∀ x : BitVec n × BitVec n,
      ψ (code x) * (cv (f (x,GridFlagAux.bitvec b i,aux i))/2) =
        (Real.sin (GridAmplification.angle p):ℂ) * v i (code x))
    (hd : ∀ i, ‖v i-z i‖ ≤ δ)
    (he : ∀ i, (4*Real.pi+1)*(δ+|1-‖z i‖|)+δ ≤ ε) :
    ∃ t, t ≤ GridFlag.cost (n+n) (b+width I) d K ∧
      ∃ A : Circuit (n+n+t+(b+width I)),
        A.length ≤ (2*p+1)*(c.length+GridFlag.cost (n+n) (b+width I) d K+9*(n+n+t)^4)
          + 2*(2^b*(18*(b+2)^4*width I)) ∧
        ∀ α : Space b, ‖run A (start (n+n+t) (clean b (width I) α)) -
          loaded (fun j => clean (n+n) t (z ((splitBits (flat b (width I)) j).2)))
            (clean b (width I) α)‖ ≤ ε*‖α‖ := by sorry

end FourierSchur.GridGroverPipeline

end
end

-- Linear Occupation DAG
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # E.1. A fan-in two circuit for the sampled occupation wave -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.LinearOccupationDAG
open FourierSchur.BitCircuit FourierSchur.ElementaryFixed FourierSchur.ElementaryPower
open FourierSchur.LinearOccupationError FourierSchur.LinearOccupationEval
open FourierSchur.LinearOccupation (unit)

variable {n p b l : ℕ}

abbrev Point (n : ℕ) := BitVec n × BitVec n
abbrev Aux (p : ℕ) := W p × C p
abbrev Label (b p : ℕ) := BitVec b × Aux p
abbrev Input (n b p : ℕ) := Point n × Label b p

def digit (p : ℕ) (x : BitVec n) : W p :=
  ofNatWord p x + ofNatWord p x - ofNatWord p (BitVec.ofNat n (2^n-1))

def digits (p : ℕ) (x : Point n) : C p := (digit p x.1,digit p x.2)

def program (l : ℕ) (z : Input n b p) : C p :=
  evaluate l (cmul (digits p z.1) (z.2.2.1,0)) z.2.2.2 z.2.1

def budget (p b l : ℕ) := 200 * (cost p + powerCost p b + powerCost p (l+1) + 1)

theorem digit_cost (hn : n ≤ p) :
    HasCost (fun x : BitVec n => digit p x) (5*cost p + 2) := by sorry

theorem digits_cost (hn : n ≤ p) : HasCost (digits (n := n) p) (10*cost p + 4) := by sorry

theorem star_cost (p : ℕ) : HasCost (starWord (p := p)) (cost p + 2) := by sorry

theorem sub_cost_pair (p : ℕ) :
    HasCost (fun x : C p × C p => csub x.1 x.2) (2*cost p) := by sorry

theorem seed_cost (p l : ℕ) :
    HasCost (seed (p := p) l) (5*cost p + 6) := by sorry

theorem gaussian_cost (p l : ℕ) :
    HasCost (gaussian (p := p) l) (5*cost p + powerCost p (l+1) + 8) := by sorry

theorem evaluate_cost (p b l : ℕ) :
    HasCost (fun z : C p × (C p × BitVec b) => evaluate l z.1 z.2.1 z.2.2)
      (14*cost p + 2*powerCost p (l+1) + powerCost p b + 18) := by sorry

theorem program_cost (b l : ℕ) (hn : n ≤ p) :
    HasCost (program (n := n) (p := p) (b := b) l) (budget p b l) := by sorry

end FourierSchur.LinearOccupationDAG

end
end

-- Small Amplify Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.7. Walk stability with error only on the projected block. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.SmallAmplify
open Model Real GridAmplification
open scoped InnerProductSpace

variable {n p : ℕ} {δ : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {X Y : E →ₗᵢ[ℂ] Space n} {U S D : UnitaryOn n} [CompleteSpace E]

theorem Accuracy.evolve (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hs : Marks S Y) (hr : Reflects D X) (x : E) (a : ℝ) :
    let θ := angle p
    ‖step U S D ((cos a:ℂ) • U (X x) + (sin (a-θ):ℂ) • Y x) -
      ((cos (a+θ+θ):ℂ) • U (X x) + (sin (a+θ):ℂ) • Y x)‖ ≤ 4*δ*‖x‖ := by sorry

theorem Accuracy.iterate (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hs : Marks S Y) (hr : Reflects D X) (x : E) (k : ℕ) :
    let θ := angle p
    ‖(cos θ:ℂ) • (step U S D)^[k] (U (X x)) -
      ((cos ((2*k+1)*θ):ℂ) • U (X x) + (sin ((2*k+1)*θ-θ):ℂ) • Y x)‖ ≤
      4*k*δ*‖x‖ := by sorry

theorem Accuracy.amplify (hd : 0 ≤ δ) (h : Accuracy U X Y p δ)
    (hs : Marks S Y) (hr : Reflects D X) (hp : 1 ≤ p) (x : E) :
    ‖(step U S D)^[p] (U (X x)) - Y x‖ ≤ 8*p*δ*‖x‖ := by sorry

theorem Accuracy.circuit {a s d : Circuit n} (hd : 0 ≤ δ)
    (h : Accuracy (run a) X Y p δ) (hs : Marks (run s) Y) (hr : Reflects (run d) X)
    (hp : 1 ≤ p) :
    ∃ c : Circuit n, c.length = (2*p+1)*a.length+p*(s.length+d.length) ∧
      (∀ x, ‖run c (X x) - Y x‖ ≤ 8*p*δ*‖x‖) ∧
      (∀ x, ‖run (dagger c) (Y x) - X x‖ ≤ 8*p*δ*‖x‖) := by sorry

end FourierSchur.SmallAmplify

end
end

-- Reach
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Composition, inversion and coherent linear extension across register widths -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur
open Model NandCompiler Control
variable {X Y : Type} {n m l N M B C a : ℕ} {δ ε : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space l}

theorem ReachPad_self (v : Space n) : ReachPad (le_refl n) v = v := by sorry

theorem ReachPad_comp (h : n ≤ m) (k : m ≤ N) (v : Space n) :
    ReachPad k (ReachPad h v) = ReachPad (h.trans k) v := by sorry

theorem ReachPad_place (h : N ≤ M) (c : Circuit N) :
    ∃ d : Circuit M, d.length = c.length ∧ ∀ v, run d (ReachPad h v) = ReachPad h (run c v) := by sorry

namespace Close

theorem symm (h : Close x y B δ) : Close y x B δ := by sorry

theorem mono (h : Close x y B δ) (hb : B ≤ C) (he : δ ≤ ε) : Close x y C ε := by sorry

theorem trans (h : Close x y B δ) (h' : Close y z C ε) : Close x z (B+C) (δ+ε) := by sorry

theorem reindex (h : Close x y B δ) (f : Y → X) :
    Close (fun i => x (f i)) (fun i => y (f i)) B δ := by sorry

theorem of_norm {w : X → Space n} (h : ∀ i, ‖x i - w i‖ ≤ δ) :
    Close x w 0 δ := by sorry

theorem extract {w : X → Space n} (h : Close x w B δ) :
    ∃ a, a ≤ B ∧ ∃ c : Circuit (n+a), c.length ≤ B ∧
      ∀ i, ‖run c (clean n a (x i)) - clean n a (w i)‖ ≤ δ := by sorry

theorem of_circuit {w : X → Space n} (c : Circuit (n+a)) (ha : a ≤ B)
    (hc : c.length ≤ B) (h : ∀ i, ‖run c (clean n a (x i)) - clean n a (w i)‖ ≤ δ) :
    Close x w B δ := by sorry

theorem exact_iff : Close x y B 0 ↔ Reach x y B := by sorry

end Close

namespace Reach

theorem close (h : Reach x y B) : Close x y B 0 := by sorry

theorem symm (h : Reach x y B) : Reach y x B := by sorry

theorem mono (h : Reach x y B) (hb : B ≤ C) : Reach x y C := by sorry

theorem trans (h : Reach x y B) (h' : Reach y z C) : Reach x z (B+C) := by sorry

theorem reindex (h : Reach x y B) (f : Y → X) :
    Reach (fun i => x (f i)) (fun i => y (f i)) B := by sorry

theorem refl (x : X → Space n) : Reach x x 0 := by sorry

theorem of_circuit {w : X → Space n} (c : Circuit (n+a)) (ha : a ≤ B)
    (hc : c.length ≤ B) (h : ∀ i, run c (clean n a (x i)) = clean n a (w i)) :
    Reach x w B := by sorry

theorem extract {w : X → Space n} (h : Reach x w B) :
    ∃ a, a ≤ B ∧ ∃ c : Circuit (n+a), c.length ≤ B ∧
      ∀ i, run c (clean n a (x i)) = clean n a (w i) := by sorry

theorem sum {J : X → Type} [∀ i, Fintype (J i)]
    {u : (Σ i, J i) → Space n} {v : (Σ i, J i) → Space m}
    (h : Reach u v B) (f : ∀ i, J i → ℂ) :
    Reach (fun i => ∑ j, f i j • u ⟨i,j⟩) (fun i => ∑ j, f i j • v ⟨i,j⟩) B := by sorry

end Reach
end FourierSchur

end
end

-- Reach From
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Route a reversible embedding back to the leading physical wires.
All output, input and work registers are charged explicitly. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Reach
open Model NandCompiler BitCircuit RoutingCircuit

theorem swap (n m : ℕ) :
    ∃ C : Circuit (n+m), C.length ≤ n+m ∧ ∀ (x : Bits n) (y : Bits m),
      run C (ket (join x y)) = ReachPad (show m+n ≤ n+m by omega) (ket (join y x)) := by sorry

theorem of_from {X A B : Type} [Encoding A] [Encoding B] {input : X → A} {output : X → B}
    {s t : ℕ} (f : From input output s) (g : From output input t) :
    Reach (fun i => ket (code (input i))) (fun i => ket (code (output i)))
      (192*(s+t)+3*(width A+width B)) := by sorry

end FourierSchur.Reach

end
end

-- Reach Left
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Passive bit registers for padded circuit witnesses
When a fixed register follows the active data, the circuit's extra wires
begin after the passive register. The layout accounts for this gap exactly.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.Reach
open Model NandCompiler Control GridFlagAux ShuffleLift
variable {X : Type} {t n m N B : ℕ} {δ : ℝ}

def zeroFill (N : ℕ) (x : Bits n) : Bits N :=
  fun i => if hi : i.val < n then x ⟨i,hi⟩ else false

theorem zeroFill_front (N : ℕ) (z : Bits t) (x : Bits n) :
    zeroFill (t+N) (pack (turn (flat t n)) z x) =
      pack (turn (flat t N)) z (zeroFill N x) := by sorry

def gapAddr (h : n ≤ N) (t : ℕ) : Fin N ⊕ Fin t → Fin (N+t)
  | .inl i => ⟨if i.val < n then i.val else i.val + t,by split <;> omega⟩
  | .inr i => ⟨n+i.val,by omega⟩

theorem gapAddr_injective (h : n ≤ N) (t : ℕ) : Function.Injective (gapAddr h t) := by sorry

def gapLayout (h : n ≤ N) (t : ℕ) : Layout (N+t) N t :=
  Equiv.ofBijective (gapAddr h t)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gapAddr_injective h t,by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
        Fintype.card_fin]⟩)

theorem zeroFill_back (h : n ≤ N) (z : Bits t) (x : Bits n) :
    zeroFill (N+t) (pack (flat n t) z x) =
      pack (gapLayout h t) z (zeroFill N x) := by sorry

theorem pad_slot {a A : ℕ} (h : n ≤ N) (ha : a ≤ A)
    (e : Layout a n t) (f : Layout A N t) (z : Bits t)
    (hk : ∀ x : Bits n, zeroFill A (pack e z x) = pack f z (zeroFill N x)) (v : Space n) :
    ReachPad ha (slot e z v) = slot f z (ReachPad h v) := by sorry

theorem pad_front (h : n ≤ N) (z : Bits t) (v : Space n) :
    ReachPad (Nat.add_le_add_left h t) (slot (turn (flat t n)) z v) =
      slot (turn (flat t N)) z (ReachPad h v) := by sorry

theorem pad_back (h : n ≤ N) (z : Bits t) (v : Space n) :
    ReachPad (Nat.add_le_add_right h t) (slot (flat n t) z v) =
      slot (gapLayout h t) z (ReachPad h v) := by sorry

theorem left {x : X → Space n} {y : X → Space m} (h : Reach x y B) (z : X → Bits t) :
    Reach (fun i => slot (turn (flat t n)) (z i) (x i))
      (fun i => slot (turn (flat t m)) (z i) (y i)) B := by sorry

theorem right {x y : X → Space n} (h : Reach x y B) (z : X → Bits t) :
    Reach (fun i => slot (flat n t) (z i) (x i))
      (fun i => slot (flat n t) (z i) (y i)) B := by sorry

end FourierSchur.Reach

namespace FourierSchur.Close
open Model NandCompiler Control GridFlagAux ShuffleLift Reach
variable {X : Type} {t n m B : ℕ} {δ : ℝ}

theorem left {x : X → Space n} {y : X → Space m} (h : Close x y B δ) (z : X → Bits t) :
    Close (fun i => slot (turn (flat t n)) (z i) (x i))
      (fun i => slot (turn (flat t m)) (z i) (y i)) B δ := by sorry

theorem right {x y : X → Space n} (h : Close x y B δ) (z : X → Bits t) :
    Close (fun i => slot (flat n t) (z i) (x i))
      (fun i => slot (flat n t) (z i) (y i)) B δ := by sorry

end FourierSchur.Close

end
end

-- Grid Domain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Dependence on the physical time interval

The recurrence is solved using global smooth representatives. Only
values in the interval [−1,1] enter the schedule. The result is
independent of all choices made elsewhere.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol

open Pulse FreeWords DuhamelPower

variable {ι : Type} {S T : Seed ι} {Y Z U : ℝ → Series ι}
  {L k c D H : ℕ} {ν z ρ : ℝ}

def SameSeed (S T : Seed ι) : Prop := ∀ t ∈ Set.Icc (-1:ℝ) 1, S t = T t

theorem SameSeed.grid (h : SameSeed S T) (hν : 0 ≤ ν) (hz : 0 ≤ z)
    (L k : ℕ) {e : ℝ} (he : e ≤ 1) :
    table S L k ν z e = table T L k ν z e := by sorry

theorem Dyson.replace {hρ : 0 < ρ} (h : Dyson L hρ Y U)
    (hz : Set.EqOn Y Z (Set.Ico 0 1)) : Dyson L hρ Z U := by sorry

theorem Result.congr (h : Result L k c D H ν Y S) (hν : 0 ≤ ν)
    (hz : Set.EqOn Y Z (Set.Ico 0 1)) (hs : SameSeed S T) : Result L k c D H ν Z T := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Actual seed bounds for both cases of (G.1) -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords Pulse PowerSeries
variable {ι : Type*} {L : ℕ} {a B M P : ℝ}

theorem linear_charge (l : List ι) : charge id (linear l) = (l.length:ℝ) := by sorry

def seedBase (L : ℕ) (D P : ℝ) :=
  max (max ((L:ℝ)^4) P) (((4*L:ℕ)+1:ℝ)*D*budget (4*L) ((L:ℝ)^4) (3*P))

theorem linear_bound (hL : 4 ≤ L) (ha : |a| ≤ 1) (l : List ι)
    (hP : 1 ≤ P) (hB : seedBase L (8*l.length+1) P ≤ B)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Finset.Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f i m))
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Finset.Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Finset.Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv p (f i m) t‖ ≤ P^(p+1)) (n : ℕ) (hn : 0 < n) :
    Bound (4*L) B n True (B^n) (coeff n (linearA a (GridCutoff.g L) c l)) := by sorry

theorem quartic_bound (hL : 4 ≤ L) (ha : |a| ≤ 1) (l : List (ℝ × Pulse.Tree ι))
    (hl : ∀ r ∈ l, leaves r.2 = 4) (hM : 1 ≤ M) (hb : ∀ r ∈ l, |r.1| ≤ M)
    (hB : seedBase L (512*l.length*M+1) 1 ≤ B) (n : ℕ) (hn : 0 < n) :
    Bound (4*L) B n True (B^n) (coeff n (quarticA a (GridCutoff.g L) l)) := by sorry

end FourierSchur.GridSeed

end
end

-- Count Gate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Specialization of the shear circuit to two complex coordinates.
The scalar is a compile-time constant and requires no input register.
Each coordinate has the same real and imaginary wire order as in E.1. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.CountGate
open Model BitCircuit ShearGatesWords ShearGatesNumbers ShearGatesCost ShearGatesPhysical
open FiniteShears
open scoped ShearGatesPhysical

variable {q p w s u b : ℕ}

abbrev Word (q : ℕ) := BitVec q × BitVec q
abbrev Data (q : ℕ) := Word q × Word q
abbrev size (q : ℕ) := q+q+(q+q)

def lift (q : ℕ) : Word q ≃ Block 1 q where
  toFun x := (fun _ _ => x.1, fun _ _ => x.2)
  invFun y := (y.1 0 0, y.2 0 0)
  left_inv _ := rfl
  right_inv x := by
    apply Prod.ext <;> funext i j <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
      first | rfl | exact Fin.elim0 (by assumption)

def expand (q : ℕ) : Data q ≃ Plane 1 q := Equiv.prodCongr (lift q) (lift q)

def labels (q : ℕ) := (expand q).trans (identify 1 q)

def action (A : Mat 1) (q : ℕ) : Equiv.Perm (Data q) :=
  ((labels q).trans (finitePermutation (2^q) A)).trans (labels q).symm

theorem lift_cost (q : ℕ) : HasCost (lift q) 0 := by sorry

theorem drop_cost (q : ℕ) : HasCost (lift q).symm 0 := by sorry

theorem expand_cost (q : ℕ) : HasCost (expand q) 0 := by sorry

theorem contract_cost (q : ℕ) : HasCost (expand q).symm 0 := by sorry

theorem forward (y : Block 1 p) (q b : ℕ) :
    (action (decode b y) q : Data q → Data q) =
      fun z => (expand q).symm (relative (decode b) q (y,expand q z)).2 := by sorry

theorem backward (y : Block 1 p) (q b : ℕ) :
    ((action (decode b y) q).symm : Data q → Data q) =
      fun z => (expand q).symm ((relative (decode b) q).symm (y,expand q z)).2 := by sorry

theorem action_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (ModularProduct.product (n:=1) (p:=w)) s) (y : Block 1 p) :
    HasCost (action (decode b y) q) (2+57*unitCost 1 w s) ∧
    HasCost (action (decode b y) q).symm (2+57*unitCost 1 w s) := by sorry

def bits (q : ℕ) : Data q ≃ Bits (size q) :=
  Equiv.ofBijective code (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj, ?_⟩
    have h : Fintype.card (BitVec q) = 2^q := by
      simpa using Fintype.card_congr (BitVec.equivFin (m:=q)).toEquiv
    simp only [Data, Word, Bits, size, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, pow_add, h])

def index (q : ℕ) : Label 1 q ≃ Bits (size q) := (labels q).symm.trans (bits q)

def perm (A : Mat 1) (q : ℕ) : Equiv.Perm (Bits (size q)) :=
  ((bits q).symm.trans (action A q)).trans (bits q)

theorem inverse (A : Mat 1) (y : Label 1 q) :
    (perm A q).symm (index q y) = index q ((finitePermutation (2^q) A).symm y) := by sorry

theorem compile {A : Mat 1} (hf : HasCost (action A q) u)
    (hr : HasCost (action A q).symm u) :
    ∃ a, a ≤ size q + 32*u ∧ ∃ c : Circuit (size q+a), c.length ≤ 384*u+4*size q ∧
      Bennett.BothWays c (perm A q) := by sorry

end FourierSchur.CountGate

end
end

-- Shear Gates Budget
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The combined circuit budget

The retained control has a signed real and imaginary word of width p
per entry. The binary point is fixed, anywhere from zero to p. Each
grid index has 2κ bits. Constants depend only on τ.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.ShearGatesBudget

open BitCircuit ShearGatesNumbers ShearGatesWords ShearGatesTaylor ShearGatesCost
open ShearGatesPhysical ShearGatesBound ShearGatesHorner

variable {τ C B D : ℝ} {n w p κ d : ℕ}

def work (p κ d : ℕ) := p + precision κ d + 3 + 2*κ

def parameter (n p κ : ℕ) := p + κ + Nat.clog 2 n + 2

def budget (C τ : ℝ) (n p κ : ℕ) := C * (n:ℝ)^τ * (parameter n p κ:ℝ)^7

theorem enlarge {F : Block n p → Mat n} {q : ℕ} (h : Physical q F B) (hd : B ≤ D) :
    Physical q F D := by sorry

theorem work_bound (hd : d ≤ p) :
    work p κ d + 1 + Nat.clog 2 n ≤ 10 * parameter n p κ ^ 2 := by sorry

theorem factor_bound (n p κ : ℕ) :
    384 * (1 + 11*depth κ) + 22000 ≤ 40000 * parameter n p κ := by sorry

theorem estimate (hc : 0 < C) (hd : d ≤ p) :
    (384*((1+11*depth κ:ℕ):ℝ)+22000)*C * scale τ n (work p κ d) ≤
      budget (40000000*C) τ n p κ := by sorry

theorem supplied_estimate (hc : 0 < C) (hd : d ≤ p) :
    C * scale τ n (p+d+1+2*κ) ≤ budget (8*C) τ n p κ := by sorry

theorem with_exponential (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
      Physical (n:=n) (p:=p) (2*κ) (control κ d (work p κ d)) (budget C τ n p κ) := by sorry

theorem with_supplied (hτ : Rank.omega < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n p κ d : ℕ, 1 ≤ n → 1 ≤ p → 2 ≤ κ → d ≤ p →
      Physical (n:=n) (p:=p) (2*κ) (decode d) (budget C τ n p κ) := by sorry

end FourierSchur.ShearGatesBudget

end
end

-- Shear Gates Factors
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Occupied and vacuum arrays in the finite grid

Both comparison states factor through the same cell-averaged vacuum.
Cell averaging of the vacuum is contractive.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.ShearGatesFactors

open Matrix MeasureTheory Shears ShearGradient ShearTranslation ShearCells FiniteShears
open ShearGatesWords ShearGatesNumbers ShearGatesReference CellPermutation

variable {n q : ℕ}

abbrev Coordinate (n : ℕ) := Fin n × Fin n
abbrev Field (n : ℕ) := Coordinate n → ℂ
abbrev ArrayState (n q : ℕ) := EuclideanSpace ℂ (GridCode n q)

def EmptyAux (s : Finset (Levels n)) := ∀ u ∈ s, ∀ i, u (Sum.inr i) = 0

def occupied (s : Finset (Levels n)) (x : Levels n → ℂ) (z : Field n) :=
  ∑ u ∈ s, x u * array (u ∘ Sum.inl) z

def average (q : ℕ) (f : Field n → ℂ) (k : GridCode n q) :=
  sample ((Grid.spacing (2^q))^Fintype.card (Coordinate n)) (boxC k) f

def empty (n q : ℕ) : ArrayState n q :=
  WithLp.toLp 2 (average q vacuum)

theorem input_factor {s : Finset (Levels n)} (hs : EmptyAux s) (x : Levels n → ℂ)
    (p : Pair (Coordinate n)) : input s x p = occupied s x p.1 * vacuum p.2 := by sorry

theorem ideal_factor {s : Finset (Levels n)} (hs : EmptyAux s) (x : Levels n → ℂ)
    {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (p : Pair (Coordinate n)) :
    ideal U s x p = occupied s x (rows Uᵀ p.1) * vacuum p.2 := by sorry

theorem average_product (f g : Field n → ℂ) (j k : GridCode n q) :
    amplitude (j,k) (fun p => f p.1 * g p.2) = average q f j * average q g k := by sorry

theorem input_average {s : Finset (Levels n)} (hs : EmptyAux s) (x : Levels n → ℂ)
    (j k : GridCode n q) :
    amplitude (j,k) (input s x) = average q (occupied s x) j * empty n q k := by sorry

theorem ideal_average {s : Finset (Levels n)} (hs : EmptyAux s) (x : Levels n → ℂ)
    {U : Mat n} (hu : U ∈ unitaryGroup (Fin n) ℂ) (j k : GridCode n q) :
    amplitude (j,k) (ideal U s x) = average q (occupied s x ∘ rows Uᵀ) j * empty n q k := by sorry

theorem contraction (q : ℕ) (f : Field n → ℂ) (hf : MemLp f 2 volume) :
    ∑ k, ‖average q f k‖^2 ≤ ∫ z, ‖f z‖^2 := by sorry

theorem empty_norm (n q : ℕ) : ‖empty n q‖ ≤ 1 := by sorry

end FourierSchur.ShearGatesFactors

end
end

-- Holomorphic Map
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.4. Moving regularized factors through star algebra equivalences -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicMap

open Set Filter Topology
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.HolomorphicConnection FourierSchur.HolomorphicProduct

variable {A B ι : Type*} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B)
  {H D N M : A} {F V : ℝ → A} {K t : ℝ}

theorem real_smul (x : ℝ) (X : A) : e (x • X) = x • e X := by sorry

theorem exp (X : A) : e (NormedSpace.exp X) = NormedSpace.exp (e X) := by sorry

theorem unit {X : A} (h : X ∈ unitary A) : e X ∈ unitary B := by sorry

theorem deriv {X : A} (h : HasDerivAt V X t) :
    HasDerivAt (fun r => e (V r)) (e X) t := by sorry

theorem phi_map (hf : Phi H D F) : Phi (e H) (e D) (fun h => e (F h)) := by sorry

theorem twist_map (hf : Twist H N M F) : Twist (e H) (e N) (e M) (fun h => e (F h)) := by sorry

theorem resolution [Fintype ι] {E : ι → A} (hE : Resolution E) :
    Resolution (fun i => e (E i)) := by sorry

theorem numbers [Fintype ι] (E : ι → A) (n : ι → ℤ) :
    e (number E n) = number (fun i => e (E i)) n := by sorry

theorem modes [Fintype ι] (E : ι → A) (n : ι → ℤ) (X : A) (m : ℤ) :
    e (mode E n X m) = mode (fun i => e (E i)) n (e X) m := by sorry

theorem sa (hH : IsSelfAdjoint H) : IsSelfAdjoint (e H) := by sorry

theorem bound (hH : ‖H‖ ≤ K) : ‖e H‖ ≤ K := by sorry

theorem factor (hf : Factor K F) : Factor K (fun h => e (F h)) := by sorry

end FourierSchur.HolomorphicMap

end
end

-- Holomorphic Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma 6.4 from real regularized products

Only the action on the Hecke lines from Lemma 6.3 and the numerical
parameters of Lemma F.4 are inputs.  All queries in the conclusion use the
prescribed real product.  The complex continuation is local to the proof.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.HolomorphicPhase

open Set Matrix
open FourierSchur.HolomorphicProduct FourierSchur.HilbertConnection
open FourierSchur.HeckeEncoding FourierSchur.HeckeTensor FourierSchur.PhaseLogHecke
open FourierSchur.PhaseLogCalls FourierSchur.PhaseLogResult FourierSchur.PhaseLogRetained
open FourierSchur.PhaseLogComplete (Accurate)
open FourierSchur.Transport (cis)

abbrev Connections (k d : ℕ) := List (ℝ → Op (EuclideanSpace ℂ (Register k d)))

def matrix {k d : ℕ} (L : Connections k d) (h : ℝ) :
    Matrix (Register k d) (Register k d) ℂ :=
  (Matrix.toEuclideanCLM (n:=Register k d) (𝕜:=ℂ)).symm (product L h)

def Carries {k d : ℕ} (T : Realization k d) (L : Connections k d) : Prop :=
  ∀ h ∈ Icc (-1:ℝ) 0, ∀ x : Labels k d, ∃ r : ℝ,
    matrix L h *ᵥ (fun i => atParameter T 0 i x) = cis r • (fun i => atParameter T h i x)

theorem run_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : ℝ → Matrix ι ι ℂ}
    {h : ℝ} (hs : ∀ a ∈ Icc h 0, S a = T a) {l : List Query} (hl : Inside h l) :
    run S l = run T l := by sorry

theorem lemma_6_4 {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧ ∀ K : ℝ, 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ n : ℕ, ∀ h ∈ Icc (-1:ℝ) 0,
          program n p h = (program n p (-1)).map (scale (-h)) ∧
          Inside h (program n p h) ∧ ((program n p h).length : ℝ) ≤ B*L^2 ∧
          ∀ (k d : ℕ) (T : Realization k d) (P : Connections k d),
            (P.length:ℝ) ≤ K → (∀ F ∈ P, Factor K F) → Carries T P →
            (run (matrix P) (program n p h))ᴴ * run (matrix P) (program n p h) = 1 ∧
            Accurate T (run (matrix P) (program n p h)) h (Real.exp (-A*L)) := by sorry

end FourierSchur.HolomorphicPhase

end
end

-- Two Groups Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Actual connection products for arbitrary site and alphabet trees

The leaf counts here are not asymptotic estimates. A bisection appears
once for each pair of internal nodes of the two trees.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsProduct
open Finset TwistTree MixedConnection SiteConnection TwistSites HilbertConnection
open Connection ConnectionCommute ModeDecomposition HolomorphicProduct
open TwoGroupsBounds

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {A B : Finset S} {I J : Finset α} {K : ℝ}

def letters {α : Type*} [DecidableEq α] {I : Finset α} : TwistTree.Tree I → ℕ
  | .leaf _ => 0
  | .branch _ l r => letters r + letters l + 1

def sites {S : Type*} : Site S → ℕ
  | .empty | .leaf _ => 0
  | .node l r => sites r + sites l + 1

def size (S α : Type*) [Fintype S] [Fintype α] : ℝ :=
  let m := (Fintype.card α:ℝ) * Fintype.card S
  2 + m + m^2

theorem lower (S α : Type*) [Fintype S] [Fintype α] : 2 ≤ size S α := by sorry

theorem factor (hab : Disjoint A B) (hk : size S α ≤ K) {F : ℝ → Op (Space S α)}
    (hf : ∀ h, C o A B I J h (F h)) : Factor K F := by sorry

def Program {R : Type*} [CStarAlgebra R] (K : ℝ) (n : ℕ) (F : ℝ → R) : Prop :=
  ∃ L : List (ℝ → R), L.length = n ∧ (∀ f ∈ L, Factor K f) ∧ ∀ h, product L h = F h

theorem empty {R : Type*} [CStarAlgebra R] (K : ℝ) :
    Program K 0 (fun _ => (1:R)) := by sorry

theorem singleton {R : Type*} [CStarAlgebra R] {F : ℝ → R} (hf : Factor K F) :
    Program K 1 F := by sorry

theorem Program.mul {R : Type*} [CStarAlgebra R] {n m : ℕ} {F G : ℝ → R}
    (hf : Program K n F) (hg : Program K m G) : Program K (n+m) (fun h => F h * G h) := by sorry

variable [Nonempty α]

theorem cut_program (o : S → Bool) (hk : size S α ≤ K) (hab : Disjoint A B)
    (t : TwistTree.Tree I) : Program K (letters t) (fun h => cut o h t A B) := by sorry

theorem eval_program (o : S → Bool) (hk : size S α ≤ K) (t : TwistTree.Tree I)
    {s : Site S} (hs : s.Valid) :
    Program K (sites s * letters t) (fun h => eval o h t s) := by sorry

end FourierSchur.TwoGroupsProduct

end
end

-- Twist Tree Alphabet
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Pushing an associator through a complete alphabet tree

The mixed-site identity F.2 supplies the two smaller associators.
Nested commutation groups corresponding child operations, so each
smaller associator disappears by induction down to singletons.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites ConnectionCommute

theorem zip {M : Type*} [Monoid M] {x y z u v w : M}
    (hzu : Commute z u) (hzv : Commute z v) (hyu : Commute y u) :
    x*y*z * (u*v*w) = x*u * (y*v) * (z*w) := by sorry

theorem descend {M : Type*} [Monoid M] {a b c d f g h l r x y : M}
    (hx : a*b*f = g*h*c*d) (hl : l*g = x) (hr : r*h = y)
    (hgh : Commute g h) (hlh : Commute l h) :
    r*l*(a*b)*f = y*x*(c*d) := by sorry

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B D A' B' : Finset S} {I J : Finset α} {h : ℝ}
  {F G H U V W T X Y : Op (Space S α)}

theorem zip_children {l : Tree (left I J)} {r : Tree (right I J)}
    (hab : Disjoint A B) (hab' : Disjoint A' B') (hs : A ∪ B ⊆ A' ∨ A ∪ B ⊆ B')
    (hl : Product d A B h l Y) (hz : C d A B I J h U)
    (hu : Product d A' B' h r V) (hv : Product d A' B' h l W) :
    X*Y*U * (V*W*T) = X*V * (Y*W) * (U*T) := by sorry

theorem child_phi_commute (hg : reassociate d A B D (left I J) h G)
    (hh : reassociate d A B D (right I J) h H) : Commute G H := by sorry

theorem alphabet [Nonempty α] (hab : Disjoint A B) (had : Disjoint A D)
    (hbd : Disjoint B D) {t : Tree I}
    (hf : reassociate d A B D I h F)
    (hu : Product d A B h t U) (hv : Product d B D h t V)
    (hw : Product d A (B ∪ D) h t W) (ht : Product d (A ∪ B) D h t T) :
    V * W * F = U * T := by sorry

end FourierSchur.TwistTree

end
end

-- Twist Tree Widths
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. At most two alphabet interval sizes per level -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Finset
variable {α : Type*} [LinearOrder α] {I : Finset α}

def widths {K : Finset α} : Tree K → ℕ → Finset ℕ
  | _, 0 => {K.card}
  | .leaf _, _+1 => ∅
  | .branch _ l r, n+1 => widths l n ∪ widths r n

theorem width_bounds {t : Tree I} (ht : Balanced t) {m n x : ℕ} (hm : m ≤ I.card)
    (hI : I.card ≤ m+1) (hx : x ∈ widths t n) : m / 2^n ≤ x ∧ x ≤ m / 2^n + 1 := by sorry

theorem two_sizes {t : Tree I} (ht : Balanced t) (n : ℕ) : (widths t n).card ≤ 2 := by sorry

end FourierSchur.TwistTree

end
end

-- C Two Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm C.1 before rounding, including invertibility at every step -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoExact
open CTwoBase CTwoRow CTwoStability CTwoSystem Finset
open CTwoRound (decode)
open CTwoSweep (solved observed initial_diag missing_side point)
variable {m w L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (T : Data m ι w) (p : Fin m → Bool)

/-- The exact corrections in elimination order. -/
def correction (d : Bool) (i : Fin m) : Block ι :=
  if h : 0 < (pos d i).val then
    let j := prev d i h
    decode (side T d i) *
      (decode (diag T j (select d p j)) - correction d j)⁻¹ *
        decode (side T (!d) j)
  else 0
termination_by (pos d i).val
decreasing_by
  have he := prev_eq d i h
  omega

def pivot (d : Bool) (i : Fin m) : Block ι :=
  decode (diag T i (select d p i)) - correction T p d i

theorem step (d : Bool) {i j : Fin m} (h : (pos d j).val+1 = (pos d i).val) :
    correction T p d i = decode (side T d i) * (pivot T p d j)⁻¹ * decode (side T (!d) j) := by sorry

theorem propagate (d : Bool) (i : Fin m) (X : Fin m → Block ι)
    (hu : ∀ j, pos d j < pos d i → IsUnit (pivot T p d j).det)
    (hx : ∀ j, pos d j < pos d i →
      decode (diag T j (select d p j)) * X j + link T d j X + link T (!d) j X = 0) :
    link T d i X = -(correction T p d i * X i) := by sorry

omit [Fintype ι] [DecidableEq ι] in
theorem zero_error (U J : Finset (Fin m)) :
    perturbed (band T) p U J 0 = full (band T) p U J := by sorry

theorem unit (h : Stable (band T) L) (d : Bool) (i : Fin m) :
    IsUnit (pivot T p d i).det := by sorry

def center (i : Fin m) : Block ι :=
  decode (diag T i none) - correction T p false i - correction T p true i

theorem inverse (h : Stable (band T) L) (i : Fin m) :
    IsUnit (center T p i).det ∧ ∀ a b, (center T p i)⁻¹ a b =
      (full (band T) p (Ici i) univ)⁻¹ (idx i a) (idx i b) := by sorry

end FourierSchur.CTwoExact

end
end

-- C Two Precision
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Every computed pivot is the corner of a perturbed interval inverse -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoPrecision
open CTwoBase CTwoRow CTwoStability CTwoSystem CTwoSweep
open CTwoRound (Kernel decode)
variable {m L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (K : Kernel ι (precision L)) (T : Data m ι (precision L)) (p : Fin m → Bool)

structure Good (d : Bool) (i : Fin m) : Prop where
  small : ∀ a b, |debt K T p d i a b| ≤ ((2:ℝ)^precision L)⁻¹
  unit : IsUnit (pivot K T p d i).det
  bound : ∀ a b, |(pivot K T p d i)⁻¹ a b| ≤ 2*(scale L)^2

theorem side_bound (h : Stable (band T) L) (d : Bool) {i j : Fin m}
    (he : (pos d j).val+1 = (pos d i).val) (a b : ι) :
    |decode (side T d i) a b| ≤ scale L := by sorry

theorem step_small (h : Stable (band T) L) (hs : Size m ι L) (d : Bool) (i : Fin m)
    (ih : ∀ j, pos d j < pos d i → Good K T p d j) (a b : ι) :
    |debt K T p d i a b| ≤ ((2:ℝ)^precision L)⁻¹ := by sorry

theorem good (h : Stable (band T) L) (hs : Size m ι L) (d : Bool) (i : Fin m) :
    Good K T p d i := by sorry

end FourierSchur.CTwoPrecision

end
end

-- C Build Model
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Interval systems on whole sites, with arbitrary auxiliary right
sides and a uniform bound 2^(7500 L²). -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildModel
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem CFourTransfer
variable {m L : ℕ}

structure Weights (m L : ℕ) where
  diag : Fin m → Bool → ℝ
  tap : Fin m → Bool → Bool → Code L → Deg L → ℝ

structure Valid (A : Sites m L) (f : Weights m L) : Prop where
  exp : ∀ i c, |f.diag i c - Real.exp (logSum A i (scale L c))| ≤ 1 / budget L
  off : ∀ i c b j, rank b j < rank b i → ∀ a,
    |f.tap i c b (slot A b i j) a - raw A i c b j a| ≤ 1 / budget L
  empty : ∀ i c b s, (∀ j, rank b j < rank b i → slot A b i j ≠ s) → ∀ a, f.tap i c b s a = 0

variable (A : Sites m L) (f : Weights m L) (J : Finset (Fin m))

def output : Output m := of fun i j => if j = i.1 then f.diag i.1 i.2 else
  ∑ a, f.tap i.1 i.2 (dir i.1 j) (slot A (dir i.1 j) i.1 j) a * power A (dir i.1 j) j a

def diag : Matrix (Out J) J ℝ :=
  of fun i j => if j = i.1 then f.diag i.1.val i.2 else 0

def taps : Matrix (Out J) (Memory J L) ℝ :=
  of fun i t => if i.1 = t.1 then f.tap i.1.val i.2 t.2.1 t.2.2.1 t.2.2.2 else 0

theorem bound_perturb {q x y : ℝ} (h : 2 ≤ q) (he : |x-y| ≤ 1/q) (hy : |y| ≤ q/2) :
    |x| ≤ q := by sorry

theorem diag_bound (hf : Valid A f) : Bound (budget L) 1 (diag f J) := by sorry

theorem tap_bound (hf : Valid A f) : Bound (budget L) 1 (taps f J) := by sorry

theorem tap_own (hf : Valid A f) (i : Fin m) (c b : Bool) (a : Deg L) :
    f.tap i c b none a = 0 := by sorry

theorem approx (hf : Valid A f) (i : Fin m × Bool) (j : Fin m) :
    |output A f i j - ideal A i j| ≤ 1/size L^90 := by sorry

theorem contribution (hf : Valid A f) (i : J) (c : Bool) (j : J) (b : Bool) :
    (∑ s : Code L, ∑ a : Deg L, taps f J (i,c) (i,b,s,a) *
      (P (plan A (Deg L)) J * inject A J) (i,b,s,a) j) =
      if rank b j.val < rank b i.val then
        ∑ a, f.tap i.val c b (slot A b i.val j.val) a * power A b j.val a else 0 := by sorry

theorem shortened (hf : Valid A f) (i : J) (c : Bool) (j : J) :
    (taps f J * P (plan A (Deg L)) J * inject A J) (i,c) j =
      if j = i then 0 else
        ∑ a, f.tap i.val c (dir i.val j.val) (slot A (dir i.val j.val) i.val j.val) a * power A (dir i.val j.val) j.val a := by sorry

theorem response (hf : Valid A f) : diag f J + taps f J * P (plan A (Deg L)) J * inject A J =
    rowsOn J (output A f) := by sorry

def matrix (p : Bits m) (U : Finset (Fin m)) : Matrix (CFour.Vars J L) (CFour.Vars J L) ℝ :=
  system J (taps f J) (inject A J) (diag f J) (Z (plan A (Deg L)) J) p U

local instance (J : Finset (Fin m)) (L : ℕ) : DecidableEq (CFour.Vars J L) :=
  CFour.blockDecEq J (Memory J L)

set_option maxHeartbeats 800000 in
theorem interval_bound (hf : Valid A f) (h : Interval J) (p : Bits m) (U : Finset (Fin m)) :
    IsUnit (matrix A f J p U).det ∧
    EuclideanLE (matrix A f J p U) ((2:ℝ)^(7500*L^2)) ∧
    EuclideanLE (matrix A f J p U)⁻¹ ((2:ℝ)^(7500*L^2)) := by sorry

/-- With zero auxiliary right sides, the lower block equations hold for the exact
moment and output columns. The upper block picks or averages each pair of rows. -/
theorem column_equations (hf : Valid A f) (h : Interval J) (p : Bits m) (U : Finset (Fin m)) :
    matrix A f J p U *
      fromRows (1 : Matrix J J ℝ) (fromRows (rowsOn J (output A f))
        (P (plan A (Deg L)) J * inject A J)) =
      fromRows (restricted (selected p U (output A f)) J) 0 := by sorry

end FourierSchur.CBuildModel

end
end

-- C Build Scan Defs
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Directional moment and representative registers -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildScan
open CBuildBase CFourKernel CFourSlots CFourCoeff CFourLog Finset
open scoped Classical

variable {m L : ℕ}

abbrev Input (L : ℕ) := SlotState L × SiteInfo L

def tile (L : ℕ) (p : Time L) : Code L → Bool
  | none => false
  | some (e,a) => decide (e.val = Interpolation.level L p.1.toNat p.2.toNat) &&
      decide (p.1.toNat / 2^e.val = p.2.toNat / 2^e.val + (a.val+1))

def route (L : ℕ) (x : Input L) (s : Code L) : Code L → Bool :=
  tile L (x.2.1,(x.1 s).2.1)

def hit (L : ℕ) (x : Input L) (t s : Code L) : Bool :=
  (x.1 s).1 && route L x s t

def pick (L : ℕ) (x : Input L) (t : Code L) : List (Code L) → Bool × Tick L
  | [] => (false,x.2.1)
  | s::l => if hit L x t s then (true,(x.1 s).2.1) else pick L x t l

def total (L : ℕ) (x : Input L) (t : Code L) (a : Deg L) : Power L :=
  ∑ s, if hit L x t s then (x.1 s).2.2 a else 0

def first (L : ℕ) (z : SiteInfo L) : SlotState L :=
  fun t => if t = none then (true,z) else (false,z.1,fun _ => 0)

def step (L : ℕ) (x : Input L) : SlotState L :=
  fun t => if t = none then (true,x.2) else
    let p := pick L x t univ.toList
    (p.1,p.2,total L x t)

def bucket (A : Sites m L) (b : Bool) (i : Fin m) (s : Code L) : Finset (Fin m) :=
  univ.filter fun j => rank b j ≤ rank b i ∧ slot A b i j = s

structure Good (A : Sites m L) (b : Bool) (i : Fin m) (q : SlotState L) : Prop where
  active : ∀ s, (q s).1 = true ↔ (bucket A b i s).Nonempty
  witness : ∀ s, ∃ j, rank b j ≤ rank b i ∧ A.tick b j = (q s).2.1.toNat ∧
    (if (q s).1 then slot A b i j = s else j = i)
  values : ∀ s a, ((q s).2.2 a).toNat = ∑ j ∈ bucket A b i s, A.tick b j ^ a.val

end FourierSchur.CBuildScan

end
end

-- C Two Pack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2 and C.4. Five blocks for each site

The inputs are the coefficients for unset, false, and true bits, in that
order. The two off-diagonal blocks come from the unset system.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
noncomputable section
namespace FourierSchur.CTwoPack
open BitCircuit CBuildBase CTwoPackFixed RoutingCircuit
open CTwoSystem (precision)
open CTwoRound (M decode)
open Polynomial (X)
variable {m L : ℕ}

abbrev Input (m L : ℕ) := Band m L × Band m L × Band m L
abbrev Output (m L : ℕ) := CTwoBase.Data m (Lane L) (precision L)

def block (b : Band m L) (i : Fin m) (k : Fin 3) : M (Lane L) (precision L) :=
  fun a c => promote (precision L) (b i k a c)

def pack (z : Input m L) : Output m L :=
  fun i => (block z.1 i 1,block z.2.1 i 1,block z.2.2 i 1,block z.1 i 0,block z.1 i 2)

def choose (z : Input m L) : Option Bool → Band m L
  | none => z.1
  | some false => z.2.1
  | some true => z.2.2

theorem decode_block (b : Band m L) (i : Fin m) (k : Fin 3) :
    decode (block b i k) = decode (b i k) := by sorry

theorem diag (z : Input m L) (i : Fin m) (q : Option Bool) :
    (CTwoBase.band (pack z)).diag i q = decode (choose z q i 1) := by sorry

theorem lo (z : Input m L) (i : Fin m) :
    (CTwoBase.band (pack z)).lo i = decode (z.1 i 0) := by sorry

theorem hi (z : Input m L) (i : Fin m) :
    (CTwoBase.band (pack z)).hi i = decode (z.1 i 2) := by sorry

theorem card_lane (L : ℕ) : Fintype.card (Lane L) = CFour.width L := by sorry

def budget : Polynomial ℕ :=
  let r : Polynomial ℕ := 3 + 2*((X+1)*3+1)*(100*X+1)
  5 * (r*(r*((2*(200000*X^2)+4)*2)))

def blockCost (L : ℕ) := Fintype.card (Lane L) *
  (Fintype.card (Lane L) * ((2*precision L+4)*2))

theorem eval_budget (L : ℕ) : budget.eval L = 5 * blockCost L := by sorry

theorem block_cost {A : Type} [Encoding A] {b : A → Band m L}
    (hb : HasCost b 0) (i : Fin m) (k : Fin 3) :
    HasCost (fun x => block (b x) i k) (blockCost L) := by sorry

theorem pack_cost (m L : ℕ) : HasCost (@pack m L) (m*budget.eval L) := by sorry

theorem pack_from {A X : Type} [Encoding A] {a : X → A}
    {u v w : X → Band m L} {s t r : ℕ}
    (hu : From a u s) (hv : From a v t) (hw : From a w r) :
    From a (fun x => pack (u x,v x,w x)) (s+(t+r)+m*budget.eval L) := by sorry

end FourierSchur.CTwoPack

end
end

-- C Two Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. The explicit C.4 lane count fits the rounded-sweep stability budget -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoSize
open CFourNumeric CBuildBase

theorem lane_count (L : ℕ) : Fintype.card (Lane L) = CFour.width L := by sorry

theorem size {m n L : ℕ} (hn : 0 < n) (hm : m ≤ n) (hN : 32*n ≤ 2^L) :
    CTwoStability.Size m (Lane L) L := by sorry

end FourierSchur.CTwoSize

end
end

-- C Build Fixed Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Polynomial Boolean cost of a grouped coefficient evaluation

A scalar charge is large enough for any one fixed-point operation.
An individual term uses a linear number of operations in the expansion
degree. A logarithmic bucket uses two finite summations of those terms. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace FourierSchur.CBuildFixedCost
open CBuildFixed ElementaryFixed BitCircuit ElementarySize
open CFourCoeff (Deg)
open CFourNumeric (degree)
open ElementaryFunctions (logNode boundedCost)
open ElementarySeries (expTerms)
open Finset hiding val

def inverse (L : ℕ) := 2 + ElementaryRatio.divCharge (w L) (p L) + w L*2
def logs (L : ℕ) := 2+w L*logNode (w L) (p L) (p L+1)
def exps (L : ℕ) := boundedCost (w L) (p L) (p L+1) (radius L)
  (expTerms (p L+1) (radius L)) (2*radius L)

def scalar (L : ℕ) := 2 + cost (p L) + IntegerGates.wordCost (w L) +
  inverse L + logs L + exps L

theorem scalar_poly : IsPolynomial scalar := by sorry

variable {L : ℕ} {α β γ : Type} [Encoding α] [Encoding β] [Encoding γ]
variable {s t : ℕ} {f : α → β} {g : α → γ}

def Charge (L : ℕ) (f : α → β) (s : ℕ) : Prop := HasCost f (s * scalar L)

theorem Charge.base (hf : HasCost f 0) : Charge L f 0 := by sorry

theorem Charge.fix (x : β) : Charge L (fun _ : α => x) 1 := by sorry

theorem Charge.raise (hf : Charge L f s) (h : s ≤ t) : Charge L f t := by sorry

theorem Charge.pair (hf : Charge L f s) (hg : Charge L g t) :
    Charge L (fun a => (f a,g a)) (s+t) := by sorry

theorem Charge.op {h : β → γ} (hf : Charge L f s) (hh : HasCost h (scalar L)) :
    Charge L (fun a => h (f a)) (s+1) := by sorry

theorem Charge.mul {x y : α → Word L} (hx : Charge L x s) (hy : Charge L y t) :
    Charge L (fun a => ElementaryFixed.mul (x a) (y a)) (s+t+1) := by sorry

theorem Charge.sub {x y : α → Word L} (hx : Charge L x s) (hy : Charge L y t) :
    Charge L (fun a => x a - y a) (s+t+1) := by sorry

theorem Charge.sum {ι : Type} (S : Finset ι) (d : ℕ) (x : ι → α → Word L)
    (hd : S.card ≤ d) (hx : ∀ i ∈ S, Charge L (x i) s) :
    Charge L (fun a => ∑ i ∈ S, x i a) (1 + d*(s+1)) := by sorry

theorem inv_cost (L : ℕ) : HasCost (invWord L) (scalar L) := by sorry

theorem log_cost (L : ℕ) : HasCost (logWord L) (scalar L) := by sorry

theorem exp_cost (L : ℕ) : HasCost (diagonal L) (scalar L) := by sorry

theorem power_cost (L k : ℕ) :
    Charge L (fun x : Word L => powerWord L x k) (1+k) := by sorry

theorem powered {x : α → Word L} (hx : Charge L x s) {k : ℕ} (hk : k ≤ degree L) :
    Charge L (fun a => powerWord L (x a) k) (s+(1+degree L)) := by sorry

def monoWeight (L : ℕ) := 2*degree L+8
def seriesWeight (L : ℕ) := 1+(degree L+1)*(monoWeight L+1)
def rowWeight (L : ℕ) := 1+(degree L+1)*(monoWeight L+4)
def evalWeight (L : ℕ) := 2+(1+degree L*(rowWeight L+1))+1
def rawWeight (L : ℕ) := 0+(2+seriesWeight L+1)+1

theorem mono_cost {x d : α → Word L} (hx : HasCost x 0) (hd : HasCost d 0)
    (k a : ℕ) (hk : k ≤ degree L) :
    Charge L (fun z => monomial L (x z) (d z) k a) (monoWeight L) := by sorry

theorem raw_cost (L : ℕ) (a : Deg L) : Charge L (raw L a) (rawWeight L) := by sorry

theorem evaluate_cost (L : ℕ) : Charge L (evaluate L) (evalWeight L) := by sorry

def total (L : ℕ) := (evalWeight L+rawWeight L+1)*scalar L

theorem total_poly : IsPolynomial total := by sorry

end FourierSchur.CBuildFixedCost

namespace FourierSchur.CBuildFixed
open CFourCoeff (Deg)
open BitCircuit

def budget : Polynomial ℕ := CBuildFixedCost.total_poly.choose

theorem budget_eval (L : ℕ) : budget.eval L = CBuildFixedCost.total L := by sorry

theorem evaluate_cost (L : ℕ) : HasCost (evaluate L) (budget.eval L) := by sorry

theorem raw_cost (L : ℕ) (a : Deg L) : HasCost (raw L a) (budget.eval L) := by sorry

theorem diagonal_cost (L : ℕ) : HasCost (diagonal L) (budget.eval L) := by sorry

end FourierSchur.CBuildFixed

end
end

-- C Build Fixed Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Repeated products of the cell endpoints and inverse gaps -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CBuildFixedPower
open CBuildFixed CBuildFixedBound ElementaryFixed CFourNumeric CFourKernel CFourPolynomial

variable {L k : ℕ} {x y : Word L} {a b : ℝ}

theorem degree_scale (L : ℕ) : size L ^ degree L = B L ^ 2 := by sorry

theorem degree_budget (L : ℕ) (hk : k ≤ degree L) : size L ^ k ≤ B L ^ 2 := by sorry

theorem product_step (h : 32 ≤ size L) {Z : ℝ} (hz : 1 ≤ Z) (ha : |a| ≤ Z)
    (hb : |b| ≤ size L) (hx : |val x-a| ≤ Z*ulp L) (hy : |val y-b| ≤ ulp L)
    (hu : Z*size L^2 ≤ 2^(p L)) :
    |val (mul x y)-a*b| ≤ (Z*size L^2)*ulp L := by sorry

theorem power_error (h : 32 ≤ size L) (ha : |a| ≤ size L) (hx : |val x-a| ≤ ulp L)
    (hk : k ≤ degree L) :
    |val (powerWord L x k) - a^k| ≤ size L^(2*k)*ulp L := by sorry

theorem power_good (h : 32 ≤ size L) (ha : |a| ≤ size L) (hx : |val x-a| ≤ ulp L)
    (hk : k ≤ degree L) : Good L 4 (powerWord L x k) (a^k) := by sorry

theorem inv_error (_h : 32 ≤ size L) (hx : 1/2 ≤ val x) :
    |val (invWord L x) - (val x)⁻¹| ≤ ulp L := by sorry

end FourierSchur.CBuildFixedPower

end
end

-- C One Rotation Eval
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A bounded-size Boolean computation of the clipped angle -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.COneRotation
open BitCircuit ElementaryFixed ElementarySize Real
open ElementaryFunctions (input boundedCost)
open ElementarySeries (arcLength)
variable {L : ℕ}

abbrev frac (L : ℕ) := 12*L+1
abbrev Word (L : ℕ) := BitVec (12*L+2)
abbrev digits (L : ℕ) := prec L+1+1
abbrev bitsOut (L : ℕ) := 2*digits L+4

def clip (x : Word L) := min 1 ((x.toNat:ℝ)/2^(12*L+1))

def ideal (x : Word L) (b : Bool) : ℂ := (√(if b then 1-clip x else clip x):ℂ)

def target (x : Word L) : ℝ := arctan (slope (clip x))

def angleFee (L : ℕ) :=
  let d := frac L
  let p := prec L
  ratioFee d p + boundedCost (ratioWidth d p) p (p+1) 4 (arcLength (p+1) 4*2+2) 1 +
    2 + bitsOut L*3

theorem prec_poly : IsPolynomial prec := by sorry

theorem frac_poly : IsPolynomial frac := by sorry

theorem bitsOut_poly : IsPolynomial bitsOut := by sorry

theorem angleFee_poly : IsPolynomial angleFee := by sorry

theorem clip_range (x : Word L) : clip x ∈ Set.Icc (0:ℝ) 1 := by sorry

theorem clip_high (x : Word L) (h : 2^frac L ≤ x.toNat) : clip x = 1 := by sorry

theorem upper (x : Word L) : x.msb = true ↔ 2^frac L ≤ x.toNat := by sorry

theorem half_angle (L : ℕ) :
    ∃ f : Word L → W (digits L), HasCost f (angleFee L) ∧
      ∀ x, |val (f x) - target x| ≤ 4*((2:ℝ)^prec L)⁻¹ ∧
        (2^frac L ≤ x.toNat → val (f x) = 0) := by sorry

end FourierSchur.COneRotation

end
end

-- Capacity Payload
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Payloads may change between routing and its inverse. A strictly
increasing expansion of a payload-independent skeleton proves that the
stored comparison bits and keys are unaffected. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.CapacityOrder FourierSchur.CapacityCircuit
open FourierSchur.CapacityInput FourierSchur.RoutingRecord FourierSchur.StableRouting
open FourierSchur.Primitives
namespace FourierSchur.CapacityPayload

variable {A B : Type} [LinearOrder A] [LinearOrder B] {m b n : ℕ}

theorem map_run (t : Net n) (f : A → B) (hf : StrictMono f) (x : ℕ → A) :
    t.run (fun i => f (x i)) = fun i => f (t.run x i) := by sorry

theorem map_trace (t : Net n) (f : A → B) (hf : StrictMono f) (x : ℕ → A) :
    t.trace (fun i => f (x i)) = t.trace x := by sorry

abbrev Shape (m : ℕ) := Bool ×ₗ (Index m ×ₗ Index m)

def key (z : Token m b) : Shape m :=
  toLex ((ofLex z).1,toLex ((ofLex (ofLex z).2).1,(ofLex (ofLex (ofLex z).2).2).1))

def payload (x : Layout m b) (dead : Bool) (i p : Index m) : Word b :=
  if hi : i.val < m then
    if dead = false ∧ p.val < x.len ⟨i.val,hi⟩ then x.value ⟨i.val,hi⟩ p.val else 0
  else 0

def inflate (x : Layout m b) (z : Shape m) : Token m b :=
  let d := (ofLex z).1
  let i := (ofLex (ofLex z).2).1
  let p := (ofLex (ofLex z).2).2
  toLex (d,toLex (i,toLex (p,payload x d i p)))

theorem inflate_strict (x : Layout m b) : StrictMono (inflate x) := by sorry

theorem dead_zero (x : Layout m b) (i p : Index m) : payload x true i p = 0 := by sorry

theorem value_at (x : Layout m b) (d : Bool) (i : Fin m) (p : ℕ) (hp : p ≤ 2*m) :
    payload x d (idx m i.val) (idx m p) =
      if d = false ∧ p < x.len i then x.value i p else 0 := by sorry

theorem reentry (x : Layout m b) (u : ℕ) (d : Bool) (i : Fin m) (p : Fin (x.len i)) :
    inflate x (key (token u d (entry x i p.val))) = token u d (entry x i p.val) := by sorry

theorem reblank (x : Layout m b) (u : ℕ) (d : Bool) :
    inflate x (key (token u d (blank m b))) = token u d (blank m b) := by sorry

theorem unkey (x : Layout m b) (u : ℕ) (d : Bool) (i : Fin m) :
    inflate x (key (token u d (packed x i))) = token u d (packed x i) := by sorry

def skeleton (u : ℕ) (x : Layout m b) (r : ℕ) := key (stream u x r)

theorem as_expansion (x : Layout m b) (u : ℕ) :
    stream u x = (fun i => inflate x (skeleton u x i)) := by sorry

def write (x : Layout m b) (v : Fin m → ℕ → Word b) : Layout m b :=
  { x with value := v }

theorem header_same (x : Layout m b) (v : Fin m → ℕ → Word b) (i : Fin m) :
    (packed (write x v) i).1 = (packed x i).1 := by sorry

theorem skeleton_same (x : Layout m b) (v : Fin m → ℕ → Word b) (u : ℕ) :
    skeleton u (write x v) = skeleton u x := by sorry

theorem unchanged_trace (x : Layout m b) (v : Fin m → ℕ → Word b) (u : ℕ) :
    (sorted u (write x v)).2 = (sorted u x).2 := by sorry

theorem rewritten (x : Layout m b) (v : Fin m → ℕ → Word b) (u r : ℕ) :
    output u (write x v) r = inflate (write x v) (key (output u x r)) := by sorry

def replace (x : Layout m b) (v : Fin m → ℕ → Word b) :=
  ((routing x).1,fun k : Fin (scales m) =>
    ((fun i : Fin (N m) => inflate (write x v) (key (((routing x).2 k).1 i))),
      ((routing x).2 k).2))

/-- Replacing only the active payloads produces a valid output of the
same physical circuit. The adjoint can now return the modified values. -/
theorem routed_write (x : Layout m b) (v : Fin m → ℕ → Word b) :
    routing (write x v) = replace x v := by sorry

/-- The adjoint routes all modified words back, for arbitrary coherent
superpositions of layouts and replacement data at once. -/
theorem physical (m b : ℕ) (hm : 0 < m) :
    PhysicalRouting.Reversible
      (fun z : Layout m b × (Fin m → ℕ → Word b) => input (write z.1 z.2))
      (fun z => replace z.1 z.2)
      (1010000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3) := by sorry

end FourierSchur.CapacityPayload

end
end
