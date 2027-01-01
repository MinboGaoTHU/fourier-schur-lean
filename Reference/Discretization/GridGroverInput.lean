import Reference.QueryCircuits.QueryKeyBase
import Reference.Synthesis.DenseLibrary
import Reference.Uniformity.GeneratedCircuits
import Reference.Fourier.CosetCircuits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Liouville
import Reference.RepresentationTheory.SchurEncoding
import Reference.MatrixMultiplication.RationalRank
import Reference.CircuitPrimitives.ElementarySeries
import Reference.Foundations.PulseOperations
import Reference.HarmonicAnalysis.Oscillator
import Mathlib.Algebra.Module.End
import Mathlib.Tactic.FinCases
import Reference.Interactions.PhaseLogCalls

-- Grid Grover Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Success amplitudes after a coherent center-state preparation
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverInput
open Model Control ExactThree

variable {n t a : ℕ}

theorem padded_ket (x : Bits n) (t : ℕ) :
    clean n t (ket x) = ket (pack (flat n t) (zeroBits t) x) := by sorry

theorem padded_zero (n t : ℕ) :
    clean n t (ket (zeroBits n)) = ket (zeroBits (n+t)) := by sorry

theorem expansion (ψ : Space n) : (∑ x, ψ x • ket x) = ψ := by sorry

theorem projected (U : UnitaryOn (n+t)) (ψ v : Space n) (lam : ℂ) (f : Bits n → ℂ)
    (h : ∀ x, split (flat n t) (U (ket (pack (flat n t) (zeroBits t) x))) (zeroBits t) =
      f x • ket x)
    (hv : ∀ x, ψ x * f x = lam * v x) :
    split (flat n t) (U (clean n t ψ)) (zeroBits t) = lam • v := by sorry

theorem prepend (A : Circuit (n+t+a)) (U : Bits a → UnitaryOn (n+t)) (c : Circuit n)
    (hA : run A = multiplex (flat (n+t) a) U) :
    run (place (flat (n+t) a) (place (flat n t) c) ++ A) =
      multiplex (flat (n+t) a) (fun i => (extend (flat n t) (run c)).trans (U i)) := by sorry

end FourierSchur.GridGroverInput

end
end

-- Multiplex
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Exact coherent selection of a family of circuits

The controls label sectors in a direct sum. Each step promotes one
spectator to a control wire, so the construction acts coherently and
does not require clean workspace.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.Multiplex
open FourierSchur.Model FourierSchur.Control
open FourierSchur.ExactThree (label label_iff)
variable {a n N K : ℕ}

theorem binary (c : Bits 1 → Circuit n) (hc : ∀ i, (c i).length ≤ K) :
    ∃ d : Circuit (n+1), d.length ≤ 44*K ∧
      ∀ (ψ : Space (n+1)) (t : Bits 1),
        split (flat n 1) (run d ψ) t = run (c t) (split (flat n 1) ψ t) := by sorry

theorem compile_at (e : Layout N n a) (c : Bits a → Circuit n)
    (hc : ∀ i, (c i).length ≤ K) :
    ∃ d : Circuit N, d.length ≤ 44^a*K ∧
      ∀ (ψ : Space N) (t : Bits a), split e (run d ψ) t = run (c t) (split e ψ t) := by sorry

theorem compile (c : Bits a → Circuit n) (hc : ∀ i, (c i).length ≤ K) :
    ∃ d : Circuit (n+a), d.length ≤ 44^a*K ∧
      run d = multiplex (flat n a) (fun i => run (c i)) := by sorry

end FourierSchur.Multiplex

end
end

-- Tensor Bundle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Section 8. Permuting data according to a shuffled row key -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TensorBundle
open Coset TensorFiber WithLp
open scoped Classical
variable {l a : ℕ}

abbrev RowWord (l a : ℕ) := Word l (Fin (a+1))
abbrev Data (l a : ℕ) := Word l (Fin a)
abbrev PairWord (l a : ℕ) := Word l (Fin ((a+1)*a))
abbrev Tags (l a : ℕ) := Sorted l (Fin (a+1))

def row (b : Fin ((a+1)*a)) := (finProdFinEquiv.symm b : Fin (a+1) × Fin a).1
def val (b : Fin ((a+1)*a)) := (finProdFinEquiv.symm b : Fin (a+1) × Fin a).2
def put (w : RowWord l a) (x : Data l a) : PairWord l a := fun i => finProdFinEquiv (w i,x i)

theorem row_put (w : RowWord l a) (x : Data l a) : row ∘ put w x = w := by sorry

theorem val_put (w : RowWord l a) (x : Data l a) : val ∘ put w x = x := by sorry

theorem put_split (z : PairWord l a) : put (row ∘ z) (val ∘ z) = z := by sorry

def scatter (x : Data l a) (w : RowWord l a) := put w (move (sorter w)⁻¹ x)

def layout (l a : ℕ) : Data l a × RowWord l a ≃ PairWord l a where
  toFun z := scatter z.1 z.2
  invFun z := (move (sorter (row ∘ z)) (val ∘ z),row ∘ z)
  left_inv := by
    intro z
    simp only [scatter,row_put,val_put,← move_mul,mul_inv_cancel,move_one]
  right_inv := by
    intro z
    simp only [scatter,move_cancel,put_split]

def basis (m : Tags l a) (c : ℂ) : State (Tags l a) :=
  toLp 2 fun u => if u = m then c else 0

theorem basis_norm (m : Tags l a) (c : ℂ) : ‖basis m c‖^2 = ‖c‖^2 := by sorry

variable {m : Tags l a} {f : Data l a → ℂ}

theorem amplitude (hf : Fixed m f) (x : Data l a) (w : RowWord l a) :
    symmetric l (Fin ((a+1)*a)) (compress row val m f) (scatter x w) =
      symmetric l (Fin (a+1)) (basis m (f x)) w := by sorry

theorem mass (hf : Fixed m f) :
    ‖compress row val m f‖^2 = ∑ x, ‖f x‖^2 := by sorry

end FourierSchur.TensorBundle

end
end

-- Recursion Node Geometry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Validity and total capped area of the explicit procedure in Algorithm 5.1.
The root conversion and both conversions at each transposition are charged.
The bound on the local divisor applies to (5.4) before any tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FourierSchur.RecursionNode
variable {L m W : ℕ}

def factor (L : ℕ) := 5185*L^2

theorem schedule (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L) :
    (∀ q ∈ program L m W, Site.Valid L m W q) ∧
    load m (program L m W) ≤ factor L * m := by sorry

theorem geometry (q : Site) (h : q.Valid L m W) :
    1 ≤ q.divisor m ∧ q.cap m ≤ m ∧ q.cap m ≤ q.divisor m * W ∧
    q.cap m ≤ 3*(q.divisor m)^2 ∧ 1 ≤ q.cap m := by sorry

end FourierSchur.RecursionNode

end

-- Design Walk Decay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Geometric decay and explicit independent walk length -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open scoped InnerProductSpace

variable {G E I : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Nonempty I] [CompleteSpace E]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : I → G) {C δ : ℝ}

theorem projected_norm (x : E) : ‖x - (fixed ρ).starProjection x‖ ≤ ‖x‖ := by sorry

theorem power_perp_bound (hC : 1 ≤ C) (h : Comparison ρ S C) {x : E}
    (hx : x ∈ (fixed ρ)ᗮ) (n : ℕ) :
    ‖(step ρ S ^ n) x‖ ≤ rate C (Fintype.card I)^n * ‖x‖ := by sorry

theorem power_bound (hC : 1 ≤ C) (h : Comparison ρ S C) (x : E) (n : ℕ) :
    ‖(step ρ S ^ n) x - (fixed ρ).starProjection x‖ ≤ rate C (Fintype.card I)^n * ‖x‖ := by sorry

theorem rate_bound (hC : 1 ≤ C) {m n : ℕ} (hm : 0 < m) (hd : 0 < δ)
    (hn : 2*C*m*Real.log (1/δ) ≤ n) : rate C m ^ n ≤ δ := by sorry

theorem coefficient_bound (hC : 1 ≤ C) (h : Comparison ρ S C) (n : ℕ) (hd : 0 < δ)
    (hn : 2*C*Fintype.card I * Real.log (1/δ) ≤ n)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪y,(step ρ S ^ n) x⟫_ℂ - ⟪y,(fixed ρ).starProjection x⟫_ℂ‖ ≤ δ := by sorry

end FourierSchur.DesignWalk

end
end

-- Design Walk Spectrum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Real spectrum for a uniformly sampled inverse-closed set -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DesignWalk
open scoped InnerProductSpace

variable {G E I : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I]
variable (ρ : G →* (E ≃ₗᵢ[ℂ] E)) (S : I → G)

theorem inverse_order (hinv : InverseClosed S) (hi : Function.Injective S) :
    ∃ e : Equiv.Perm I, ∀ i, S (e i) = (S i)⁻¹ := by sorry

theorem symmetric (hinv : InverseClosed S) (hi : Function.Injective S) (x y : E) :
    ⟪step ρ S x,y⟫_ℂ = ⟪x,step ρ S y⟫_ℂ := by sorry

variable [CompleteSpace E] [Nonempty I] {K : ℕ}

theorem absolute_eigenvalue (h : EvenNet ρ S K) (hinv : InverseClosed S) (hk : 0 < K)
    {x : E} (hx : x ∈ (fixed ρ)ᗮ) (hz : x ≠ 0) {z : ℂ} (he : step ρ S x = z • x) :
    ‖z‖ ≤ 1-1/(32*(Fintype.card I:ℝ)*(K:ℝ)^2) := by sorry

end FourierSchur.DesignWalk

end
end

-- Design Product
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. Overlap of product spans with inactive registers -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.DesignOverlap
open Finset
open scoped InnerProductSpace Classical

abbrev Ket (D : Type) := EuclideanSpace ℂ D
variable {A B C R I J : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype I] [Fintype J] [Fintype R]

def tensor (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :
    Embedding (Ket A) (Ket B) (Ket C) (Ket (A × B × C)) where
  run x y z := WithLp.toLp 2 fun q => x q.1 * y q.2.1 * z q.2.2
  factor a b c x y z := by
    simp only [PiLp.inner_apply,Fintype.sum_prod_type,
      RCLike.inner_apply,map_mul]
    simp only [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [sum_mul]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

theorem tensor_apply (x : Ket A) (y : Ket B) (z : Ket C) (q : A × B × C) :
    (tensor A B C).run x y z q = x q.1 * y q.2.1 * z q.2.2 := by sorry

variable (a : I → Ket A) (b : I → Ket B) (c : I → Ket C)
  (x y : Ket (A × B × C))

theorem left (hx : ∀ k, ∃ w : I → ℂ, ∀ i j,
    x (i,j,k) = ∑ p, w p * (a p i * b p j)) :
    ∃ w : I → Ket C, x = ∑ p, (tensor A B C).run (a p) (b p) (w p) := by sorry

theorem right (hy : ∀ i, ∃ w : I → ℂ, ∀ j k,
    y (i,j,k) = ∑ p, w p * (b p j * c p k)) :
    ∃ w : I → Ket A, y = ∑ p, (tensor A B C).run (w p) (b p) (c p) := by sorry

theorem product_angle
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1)
    (hg : ∀ i, ∑ j ∈ univ.erase i, ‖⟪b i,b j⟫_ℂ‖ ≤ 1/16)
    (hx : ∀ k, ∃ w : I → ℂ, ∀ i j, x (i,j,k) = ∑ p, w p * (a p i * b p j))
    (hy : ∀ i, ∃ w : I → ℂ, ∀ j k, y (i,j,k) = ∑ p, w p * (b p j * c p k))
    (hz : ∀ p, ⟪x,(tensor A B C).run (a p) (b p) (c p)⟫_ℂ = 0) :
    ‖⟪x,y⟫_ℂ‖ ≤ (‖x‖^2 + ‖y‖^2)/15 := by sorry

open DesignInterval

theorem outside (e : J ≃ (A × B × C) × R) (u v : Ket J)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hc : ∀ i, ‖c i‖ = 1)
    (hg : ∀ i, ∑ j ∈ univ.erase i, ‖⟪b i,b j⟫_ℂ‖ ≤ 1/16)
    (hx : ∀ r k, ∃ w : I → ℂ, ∀ i j, u (e.symm ((i,j,k),r)) = ∑ p, w p * (a p i * b p j))
    (hy : ∀ r i, ∃ w : I → ℂ, ∀ j k, v (e.symm ((i,j,k),r)) = ∑ p, w p * (b p j * c p k))
    (hz : ∀ p r, ⟪isolate e r ((tensor A B C).run (a p) (b p) (c p)),u⟫_ℂ = 0) :
    ‖⟪u,v⟫_ℂ‖ ≤ (‖u‖^2 + ‖v‖^2)/15 := by sorry

end FourierSchur.DesignOverlap

end
end

-- Duhamel Evaluation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Evaluating homogeneous logarithmic coefficients on the ideal vector -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelEvaluation

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords FourierSchur.DuhamelDynkin Finset

variable {ι R : Type*} [Ring R] [Algebra ℂ R] (X : ι → R)

theorem realize_form {d : ℕ} (P : LieForm ι d) :
    Realizes X d (P.value letter) (P.value X) := by sorry

theorem realize_nest (p : List ι) (j : ι) :
    Realizes X (p.length+1) (nest letter p j) (nest X p j) := by sorry

theorem realize_jet (w : Word ι) (n : ℕ) (p : List ι) (j : ι) :
    Realizes X (n+p.length+1) (jet letter w n p j) (jet X w n p j) := by sorry

theorem realize_log (w : Word ι) (n : ℕ) :
    Realizes X (n+1) (logJet letter w n) (logJet X w n) := by sorry

theorem act_word (p : List ι) (j : ι) :
    action X (MonoidAlgebra.single (FreeMonoid.ofList (p ++ [j])) 1) (0,1) =
      (nest X p j, 0) := by sorry

theorem dynkin_evaluation {d : ℕ} {f : Poly ι} {A : R} (h : Realizes X d f A) :
    (d:ℂ) • A = ∑ w ∈ f.coeff.support,
      f.coeff w • (action X (MonoidAlgebra.single w 1) (0,1)).1 := by sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem dynkin_bound {Y : ι → End E} {d : ℕ} {f : Poly ι} {A : End E}
    (h : Realizes Y (d+1) f A) (v : E) {K : ℝ}
    (hb : ∀ (p : List ι) (j : ι), p.length = d → ‖nest Y p j v‖ ≤ K) :
    ‖A v‖ ≤ K * mass f := by sorry

end FourierSchur.DuhamelEvaluation

end
end

-- Duhamel Quartic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The constant quartic target and its formal logarithmic derivative -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelQuartic

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords PowerSeries Finset

variable {ι : Type*}

def ideal (Y : Poly ι) : Series ι := PowerSeries.mk fun n =>
  if n % 4 = 0 then (factor 1 (n/4) : ℂ) • Y^(n/4) else 0

def radialY (Y : Poly ι) : Series ι := (4:ℂ) • (X^4 * C Y)

def term {R : Type*} [Ring R] [Algebra ℂ R] (Y : R) (n : ℕ) : R :=
  if n = 3 then (4:ℂ) • Y else 0

theorem ideal_constant (Y : Poly ι) : constantCoeff (ideal Y) = 1 := by sorry

theorem radial_coeff (Y : Poly ι) (n : ℕ) :
    coeff n (radialY Y) = if n = 4 then (4:ℂ) • Y else 0 := by sorry

theorem radial_term (Y : Poly ι) (n : ℕ) : coeff (n+1) (radialY Y) = term Y n := by sorry

theorem ratio (k : ℕ) :
    (↑(4*(k+1) : ℕ) : ℂ) * ↑(factor 1 (k+1)) = 4 * ↑(factor 1 k) := by sorry

theorem ideal_degree (Y : Poly ι) (n : ℕ) :
    coeff n (radialY Y * ideal Y) = n • coeff n (ideal Y) := by sorry

theorem radial_weight {L : ℕ} (hL : 4 ≤ L) (ρ : ℝ) (Y : Poly ι) :
    weight L ρ (radialY Y) ≤ 4 * ρ^4 * mass Y := by sorry

theorem weight_radial_control {L : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u d : Series ι)
    (h₀ : constantCoeff u = 1)
    (hd : ∀ n : ℕ, coeff n (d*u) = n • coeff n u)
    (hb : weight L ρ d ≤ 1/3) : weight L ρ (1-u) ≤ 1/2 := by sorry

theorem weight_ideal {L : ℕ} {ρ : ℝ} (hL : 4 ≤ L) (hρ : 0 ≤ ρ) (Y : Poly ι)
    (hb : 4 * ρ^4 * mass Y ≤ 1/3) : weight L ρ (1 - ideal Y) ≤ 1/2 := by sorry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem derivative_sum {L : ℕ} (hL : 4 ≤ L) (Y : End E) (v : E) (u : ℝ) :
    (∑ n ∈ range L, u^n • term Y n v) = (4*u^3) • Y v := by sorry

end FourierSchur.DuhamelQuartic

end
end

-- Duhamel Remainder
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.4. The uniform operator remainder on the prescribed orbit
A single new pulse has a variable endpoint. The fundamental estimate
uses its derivative and the bound one degree lower, on words respecting
both the length and total absolute duration budgets.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelRemainder

open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet Finset

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : ι → End E} {F : Flow X} {L N : ℕ} {u τ W M : ℝ} {v : E}

theorem cost_nonneg (w : Word ι) : 0 ≤ charge id w := by sorry

def Moment (F : Flow X) (L N : ℕ) (τ W M u : ℝ) (v : E) : Prop :=
  ∀ w : Word ι, w.length ≤ N → |u| * charge id w ≤ τ →
    ∀ (p : List ι) (j : ι), p.length ≤ L →
      ‖nest X p j (pull F w u v)‖ ≤ W * M^(p.length+1)

theorem movement {f g : ℝ → E} {b A : ℝ} (hd : ∀ a, HasDerivAt f (g a) a)
    (hb : ∀ a, |a| ≤ |b| → ‖g a‖ ≤ A) : ‖f b‖ ≤ ‖f 0‖ + A*|b| := by sorry

theorem combine {A T b u : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (k : ℕ) :
    A * (|u| * T)^(k+1) + |u| * (A * (|u| * (|b|+T))^k) * |b| ≤
      A * (|u| * (|b|+T))^(k+1) := by sorry

theorem conjugation_error (hW : 0 ≤ W) (hM : 0 ≤ M) (h : Moment F L N τ W M u v)
    (k : ℕ) (w : Word ι) (p : List ι) (j : ι)
    (hp : p.length + k ≤ L) (hw : w.length ≤ N) (ht : |u| * charge id w ≤ τ) :
    ‖conjugate F w u (nest X p j) v - truncation X k w p j u v‖ ≤
      W * M^(p.length+1+k) * (|u| * charge id w)^k := by sorry

theorem log_error (hW : 0 ≤ W) (hM : 0 ≤ M) (h : Moment F L N τ W M u v)
    (w : Word ι) (hw : w.length ≤ N) (ht : |u| * charge id w ≤ τ) :
    ‖logarithm F w u v - approxLog X L w u v‖ ≤
      charge id w * (W * M^(1+L) * (|u| * charge id w)^L) := by sorry

end FourierSchur.DuhamelRemainder

end
end

-- Duhamel Series
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact identities in the free word series
The Euler derivation is used purely coefficientwise, so the identities
also hold after truncation to any prescribed degree.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.DuhamelSeries
open FourierSchur.Pulse FourierSchur.Duhamel FourierSchur.DuhamelJet
open FourierSchur.FreeWords PowerSeries Finset

variable {ι : Type*}

theorem degree_mul (f g : Series ι) : degree (f*g) = degree f*g + f*degree g := by sorry

theorem degree_C (a : Poly ι) : degree (C a) = 0 := by sorry

def collect (f : ℕ → Series ι) : Series ι :=
  PowerSeries.mk fun n => ∑ i ∈ range (n+1), coeff (n-i) (f i)

theorem collect_sum (f : ℕ → Series ι) (n l : ℕ) (hn : n ≤ l) :
    coeff n (collect f) = coeff n (∑ i ∈ range (l+1), X^i * f i) := by sorry

theorem collect_mul (f : ℕ → Series ι) (v : Series ι) :
    collect f * v = collect (fun i => f i * v) := by sorry

theorem mul_collect (f : ℕ → Series ι) (v : Series ι) :
    v * collect f = collect (fun i => v * f i) := by sorry

def pulseSeries (i : ι) (b : ℝ) : Series ι :=
  PowerSeries.mk fun n => (factor b n : ℂ) • (letter i ^ n)

def adjSeries (i : ι) (b : ℝ) (p : List ι) (j : ι) : Series ι :=
  PowerSeries.mk fun n => (factor b n : ℂ) • nest letter (List.replicate n i ++ p) j

def slope (i : ι) (b : ℝ) : Series ι := (b:ℂ) • (X * C (letter i))

theorem step_factor (n : ℕ) (b : ℝ) : (↑(n+1 : ℕ) : ℂ) * ↑(factor b (n+1)) =
    (b:ℂ) * ↑(factor b n) := by sorry

theorem degree_pulse (i : ι) (b : ℝ) :
    degree (pulseSeries i b) = slope i b * pulseSeries i b := by sorry

theorem degree_adj (i : ι) (b : ℝ) (p : List ι) (j : ι) :
    degree (adjSeries i b p j) =
      slope i b * adjSeries i b p j - adjSeries i b p j * slope i b := by sorry

theorem unique {f g : Series ι} (i : ι) (b : ℝ) (hf : degree f = slope i b * f)
    (hg : degree g = slope i b * g) (h₀ : constantCoeff f = constantCoeff g) : f = g := by sorry

theorem adj_pulse (i : ι) (b : ℝ) (p : List ι) (j : ι) :
    adjSeries i b p j * pulseSeries i b = pulseSeries i b * C (nest letter p j) := by sorry

end FourierSchur.DuhamelSeries

end
end

-- Free Words Endpoint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Appendix G. Polynomial endpoint quotients in the word algebra

The w-polynomial E has only positive word lengths away from the constant
empty word. Thus both E and its inverse are polynomials in w. The inverse
uses a geometric sum of length L+1, with no assumption on the w-degree of
the nonconstant terms. The endpoint bounds are transferred to the signed
ratio product uniformly in its w-degree.
-/

set_option autoImplicit false
noncomputable section

namespace FourierSchur.FreeWords

open Finset PowerSeries Pulse

variable {ι R : Type*} [Ring R] {L M N : ℕ}

theorem Bounded.geometric {p : PowerSeries R} (h : Bounded N p) :
    Bounded (L*N) (geometric L p) := by sorry

/-- Coefficientwise word order in the auxiliary formal variable. -/
def AllOrder (m : ℕ) (p : PowerSeries (Jet ι L)) : Prop :=
  ∀ i, Order m (coeff i p)

theorem AllOrder.mul {m n : ℕ} {p q : PowerSeries (Jet ι L)}
    (hp : AllOrder m p) (hq : AllOrder n q) : AllOrder (m+n) (p*q) := by sorry

theorem AllOrder.pow {p : PowerSeries (Jet ι L)} (hp : AllOrder 1 p) (n : ℕ) :
    AllOrder n (p^n) := by sorry

theorem AllOrder.nilpotent {p : PowerSeries (Jet ι L)} (hp : AllOrder 1 p) :
    p^(L+1) = 0 := by sorry

/-- An endpoint and its polynomial inverse. -/
def endpointUnit (p : PowerSeries (Jet ι L)) (hp : AllOrder 1 (1-p)) :
    (PowerSeries (Jet ι L))ˣ where
  val := p
  inv := geometric L p
  val_inv := (geometric_inverse _ hp.nilpotent).2
  inv_val := (geometric_inverse _ hp.nilpotent).1

def ratioUnit (a b : PowerSeries (Jet ι L)) (ha : AllOrder 1 (1-a)) (hb : AllOrder 1 (1-b)) :
    (PowerSeries (Jet ι L))ˣ :=
  endpointUnit a ha * (endpointUnit b hb)⁻¹

def constantUnit (q : (PowerSeries R)ˣ) : Rˣ := Units.map constantCoeff.toMonoidHom q

theorem inverse_constantUnit (q : (PowerSeries R)ˣ) :
    invOfUnit (q : PowerSeries R) (constantUnit q) = ↑q⁻¹ := by sorry

theorem bounded_ratio {a b : PowerSeries (Jet ι L)}
    (ha : AllOrder 1 (1-a)) (hb : AllOrder 1 (1-b)) (h₁ : Bounded N a) (h₀ : Bounded N b) :
    let q := ratioUnit a b ha hb
    Bounded (N+L*N) (q : PowerSeries (Jet ι L)) ∧
      Bounded (N+L*N) (invOfUnit (q : PowerSeries (Jet ι L)) (constantUnit q)) := by sorry

/-- The double coefficient sum in the auxiliary variable (radius r) and
word length (radius ρ). -/
def auxBudget (N : ℕ) (ρ r : ℝ) (p : PowerSeries (Jet ι L)) : ℝ :=
  ∑ i ∈ range (N+1), r^i * jetMass ρ (coeff i p)

theorem endpoint_extrapolate {ρ r : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ ≤ r) {a b : PowerSeries (Jet ι L)}
    (ha : AllOrder 1 (1-a)) (hb : AllOrder 1 (1-b)) (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : auxBudget N ρ r (1-a) ≤ 1/2) (hB : auxBudget N ρ r (1-b) ≤ 1/2) :
    let q := ratioUnit a b ha hb
    let D := N+L*N
    let u := constantUnit q
    jetMass ρ (ordered (fun j => eval D (z * node L (j+1))
      (if (j+1)%2 = 0 then invOfUnit (q : PowerSeries (Jet ι L)) u else ↑q))
        (2*L-1) - (u : Jet ι L)) ≤
      (‖z‖ / r)^L * (3^(2*L-1)+3) := by sorry

/-- A simultaneous bound on the evaluated quotient and inverse throughout
the closed disk. -/
theorem endpoint_values {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ ≤ r) {a b : PowerSeries (Jet ι L)}
    (ha : AllOrder 1 (1-a)) (hb : AllOrder 1 (1-b)) (h₁ : Bounded N a) (h₀ : Bounded N b)
    (hA : auxBudget N ρ r (1-a) ≤ 1/2) (hB : auxBudget N ρ r (1-b) ≤ 1/2) :
    let q := ratioUnit a b ha hb
    let D := N+L*N
    let Q := eval D z (q : PowerSeries (Jet ι L))
    let Q' := eval D z (invOfUnit (q : PowerSeries (Jet ι L)) (constantUnit q))
    Q' * Q = 1 ∧ Q * Q' = 1 ∧ jetMass ρ Q ≤ 3 ∧ jetMass ρ Q' ≤ 3 := by sorry

end FourierSchur.FreeWords

end
end

-- Query Coefficients Deriv
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Uniform derivative control by the real Riccati equation

Both the finite-pole logistic functions and the inverse affine factor
satisfy f' = A f + B f². Differentiating powers bounds every derivative
without complexifying the schedule.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.QueryCoefficients
open Set
variable {N j m : ℕ} {u δ t : ℝ} {p : Profile}
abbrev segment := Icc (-1:ℝ) 1

theorem affine_lower (hd : |δ| ≤ 1/2) (ht : t ∈ segment) : 1/2 ≤ 1 + δ*t := by sorry

theorem logistic_range (u : ℝ) : 0 ≤ logistic u ∧ logistic u ≤ 1 := by sorry

theorem logistic_deriv (u δ t : ℝ) :
    HasDerivAt (fun x => logistic (u+δ*x))
      (δ*logistic (u+δ*t)-δ*logistic (u+δ*t)^2) t := by sorry

theorem base_smooth (hp : Valid p) (N : ℕ) : ContDiffOn ℝ N (base p) segment := by sorry

theorem base_norm (hp : Valid p) (ht : t ∈ segment) : ‖base p t‖ ≤ 2 := by sorry

theorem riccati (hp : Valid p) :
    ∃ A B : ℝ, ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      ∀ t ∈ segment, HasDerivAt (base p) (A*base p t + B*(base p t)^2) t := by sorry

theorem power_bound (hp : Valid p) (ht : t ∈ segment) (hj : m+j ≤ N) :
    ‖iteratedDerivWithin j (fun x => (base p x)^(m+1)) segment t‖ ≤
      2^(m+1) * (3*((N:ℝ)+1))^j := by sorry

theorem base_bound (hp : Valid p) (ht : t ∈ segment) (hj : j ≤ N) :
    ‖iteratedDerivWithin j (base p) segment t‖ ≤ 2*(3*((N:ℝ)+1))^j := by sorry

theorem real_derivative (hp : Valid p) (ht : t ∈ segment) (j : ℕ) :
    iteratedDerivWithin j (fun x => (base p x:ℂ)) segment t =
      Complex.ofReal (iteratedDerivWithin j (base p) segment t) := by sorry

end FourierSchur.QueryCoefficients

end
end

-- Query Coefficients Strip
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. The logistic strip and factorial derivative bound -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCoefficients
open Metric
variable {z : ℂ}

def extension (z : ℂ) : ℂ := (1 + Complex.exp (-z))⁻¹

theorem denominator_le (hz : |z.im| ≤ 1) : 1 ≤ ‖1 + Complex.exp (-z)‖ := by sorry

theorem strip_bound (hz : |z.im| ≤ 1) : ‖extension z‖ ≤ 1 := by sorry

theorem strip_analytic (hz : |z.im| ≤ 1) : AnalyticAt ℂ extension z := by sorry

theorem strip_real (x : ℝ) : extension x = logistic x := by sorry

theorem extension_deriv (p : ℕ) (x : ℝ) :
    AnalyticAt ℂ (iteratedDeriv p extension) (x:ℂ) ∧
    iteratedDeriv p logistic x = (iteratedDeriv p extension (x:ℂ)).re := by sorry

theorem logistic_factorial (p : ℕ) (x : ℝ) :
    ‖iteratedDeriv p logistic x‖ ≤ p.factorial := by sorry

end FourierSchur.QueryCoefficients

end
end

-- Query Segments Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One subdivision size for the two charts and all endpoint frames -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QuerySegments
open Set QueryCoefficients

def cutoff (T : ℝ) := Real.exp (-T)
def edge (T : ℝ) := Real.log (Real.exp T - 1)
def stretch (T : ℝ) (n : ℕ) := Real.exp (T/n) - 1

variable {T δ : ℝ} {n : ℕ}

structure Mesh (T δ : ℝ) (n : ℕ) : Prop where
  long : 1 ≤ T
  pos : 0 < δ
  short : δ ≤ 1/2
  nonzero : 0 < n
  count : 2*T ≤ n*δ

theorem Mesh.cut (h : Mesh T δ n) : cutoff T ∈ Ioc (0 : ℝ) (1/2) := by sorry

theorem Mesh.edge_bounds (h : Mesh T δ n) : edge T ∈ Icc (0:ℝ) T := by sorry

theorem edge_left (h : Mesh T δ n) : logistic (-edge T) = cutoff T := by sorry

theorem edge_right (h : Mesh T δ n) : logistic (edge T) = 1-cutoff T := by sorry

theorem Mesh.log_cut (h : Mesh T δ n) : |Real.log (cutoff T) / n| ≤ δ := by sorry

theorem Mesh.step (h : Mesh T δ n) : |2*edge T / n| ≤ δ := by sorry

theorem Mesh.stretch_bounds (h : Mesh T δ n) : stretch T n ∈ Icc (0:ℝ) δ := by sorry

theorem stretch_end (h : Mesh T δ n) :
    cutoff T * (1+stretch T n)^(2*n) = (cutoff T)⁻¹ := by sorry

end FourierSchur.QuerySegments

end
end

-- Recursion Node Tensor Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! List form of the entire local bill. Each tensor entry supplies
one slot per complete segment and one for the remainder. A zero
remainder has an overhead reserve but no child calls. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion

variable {m W s a : ℕ} {B X : ℝ}

def rowsFor (s a : ℕ) := (segmentList s (a^2)).map (fun l => (a,l))

def tensorRows (s : ℕ) (tensors : List ℕ) := tensors.flatMap (rowsFor s)

def reserve (B p : ℝ) (g : ℕ → ℕ → ℝ) (z : ℕ × ℕ) :=
  invoice g (fourierList z.2) + B*(z.1:ℝ)^(2+p)

theorem row_bill (s a : ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) :
    ((rowsFor s a).map (reserve B p g)).sum =
      invoice g (tensorCalls s a) + residueCost p s a * B := by sorry

theorem rows_bill (s : ℕ) (tensors : List ℕ) (B p : ℝ) (g : ℕ → ℕ → ℝ) :
    ((tensorRows s tensors).map (reserve B p g)).sum =
      invoice g (tensors.flatMap (tensorCalls s)) +
      (tensors.map (residueCost p s)).sum * B := by sorry

theorem node_bill (D : Node m W B) (p X : ℝ) (g : ℕ → ℕ → ℝ)
    {calls tensors : List ℕ} (hc : List.ofFn D.d = calls) (ht : List.ofFn D.a = tensors) :
    m*B + invoice g (calls.map (fun c => (c,min W c))) +
      ((tensorRows (segmentSize (radius m W) X) tensors).map (reserve B p g)).sum =
      D.work p X + D.children X g := by sorry

theorem row_mem {tensors : List ℕ} {z : ℕ × ℕ} (hz : z ∈ tensorRows s tensors) :
    z.1 ∈ tensors ∧ z.2 ∈ segmentList s (z.1^2) := by sorry

theorem row_slot {tensors : List ℕ} {z : ℕ × ℕ} (hz : z ∈ tensorRows s tensors)
    (h : 2 ≤ z.2) (calls : List ℕ) (W : ℕ) :
    (z.2,z.2) ∈ childList W s calls tensors := by sorry

theorem row_dims (D : Node m W B) (X : ℝ) {tensors : List ℕ}
    (ht : List.ofFn D.a = tensors) {z : ℕ × ℕ}
    (hz : z ∈ tensorRows (segmentSize (radius m W) X) tensors) :
    z.2 ≤ segmentSize (radius m W) X ∧ z.2 ≤ z.1^2 ∧
      (z.1:ℝ) ≤ radius m W * B := by sorry

end FourierSchur.RecursionNode

end
end

-- Refinement Pad Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Theorem 3.1. Addresses in the first row of a row-major record

Every column of the diagram meets the top row. Those cells occupy the
initial interval of the address array, in unbroken column order. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.RefinementPad
open Tableaux SchurCode
variable {k : ℕ}

theorem rowMajor_top (s : Shape k) (i : Fin k) (hi : i.val < width s) :
    (row (rowMajor s i)).val = 0 ∧ col (rowMajor s i) = i := by sorry

theorem rowMajor_first (s : Shape k) (i : Fin k) :
    (row (SchurCode.rowMajor s i)).val = 0 ↔ i.val < width s := by sorry

theorem rowMajor_first_col (s : Shape k) (i : Fin k) (hi : i.val < width s) :
    (col (SchurCode.rowMajor s i)).val = i.val := by sorry

end FourierSchur.RefinementPad

end
end

-- Grid Cutoff Join
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix G. Joining the Taylor extension at zero -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridCutoff
open Set Filter
open scoped Topology
variable {E : Type}
variable {f h : ℝ → E} {n p L : ℕ} {P t : ℝ}

def patch (h f : ℝ → E) (t : ℝ) : E := if t < 0 then h t else f t

theorem patch_left (he : h 0 = f 0) (ht : t ≤ 0) : patch h f t = h t := by sorry

theorem patch_right (h f : ℝ → E) (ht : 0 ≤ t) : patch h f t = f t := by sorry

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem patch_continuous (hh : Continuous h) (hf : ContinuousOn f (Icc 0 1))
    (he : h 0 = f 0) : ContinuousOn (patch h f) (Icc (-1) 1) := by sorry

theorem patch_deriv (hh : Differentiable ℝ h) (hf : DifferentiableOn ℝ f (Icc 0 1))
    (he : h 0 = f 0) (hd : deriv h 0 = derivWithin f (Icc 0 1) 0) (ht : t ∈ Icc (-1) 1) :
    HasDerivWithinAt (patch h f) (patch (deriv h) (derivWithin f (Icc 0 1)) t) (Icc (-1) 1) t := by sorry

theorem patch_iter (hh : ContDiff ℝ n h) (hf : ContDiffOn ℝ n f (Icc 0 1))
    (he : ∀ j ≤ n, iteratedDeriv j h 0 = iteratedDerivWithin j f (Icc 0 1) 0) (hp : p ≤ n) :
    EqOn (iteratedDerivWithin p (patch h f) (Icc (-1) 1))
      (patch (iteratedDeriv p h) (iteratedDerivWithin p f (Icc 0 1))) (Icc (-1) 1) := by sorry

theorem patch_smooth (hh : ContDiff ℝ n h) (hf : ContDiffOn ℝ n f (Icc 0 1))
    (he : ∀ j ≤ n, iteratedDeriv j h 0 = iteratedDerivWithin j f (Icc 0 1) 0) :
    ContDiffOn ℝ n (patch h f) (Icc (-1) 1) := by sorry

def extend (L : ℕ) (P : ℝ) (f : ℝ → E) := patch (tail L P f) f

theorem extend_eq (L : ℕ) (P : ℝ) (f : ℝ → E) (ht : 0 ≤ t) :
    extend L P f t = f t := by sorry

theorem extend_smooth (hP : 0 < P) (hf : ContDiffOn ℝ (4*L:ℕ) f (Icc 0 1)) :
    ContDiffOn ℝ (4*L:ℕ) (extend L P f) (Icc (-1) 1) := by sorry

end FourierSchur.GridCutoff

end
end

-- Grid Primitive Commute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Time derivatives commute with all coefficients of the primitive -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridPrimitive
variable {f : ℝ → ℂ} {p : ℕ}

theorem J_commute (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ 1 f)
    (hz : ∀ t ≤ -1, f t = 0) :
    deriv (J ν m j f) = J ν m j (deriv f) := by sorry

theorem J_iterated (ν : ℝ) (m : ℤ) (j : ℕ) (hf : ContDiff ℝ p f)
    (hz : ∀ t ≤ -1, f t = 0) :
    iteratedDeriv p (J ν m j f) = J ν m j (iteratedDeriv p f) := by sorry

end FourierSchur.GridPrimitive

end
end

-- Grid Primitive Profile
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Cost of the primitive on Fourier profiles in Lemma G.3 -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.GridPrimitive

theorem factorial_shift {N p k q : ℕ} (hq : q ≤ p+k) (hp : p+k ≤ N) :
    (q.factorial : ℝ) ≤ p.factorial * (N:ℝ)^k := by sorry

end FourierSchur.GridPrimitive

namespace FourierSchur.GridSymbol
open GridPrimitive

theorem Profile.J {N : ℕ} {B C ν : ℝ} {f : ℝ → ℂ} (hf : Profile N B True C f)
    (hB : 1 ≤ B) (hν : 0 ≤ ν) (m : ℤ) (j : ℕ) (hj : 2*j ≤ N) :
    Profile (N-2*j) B True (12^(j+1)*C*((N:ℝ)*B)^(2*j)) (GridPrimitive.J ν m j f) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Direction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Directional differentiation under a grid step

For a mode m times the jth grid power, a directional derivative costs
one derivative of its profile and increases the grid power by at least k.
The mode and the noncommutative factor are unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSymbol

open GridPrimitive FreeWords

variable {B C D ν : ℝ} {N L n j k : ℕ} {m : ℤ} {f g : ℝ → ℂ}

theorem phase_norm (m : ℤ) (θ : ℝ) : ‖phase m θ‖ = 1 := by sorry

theorem Profile.raise (hf : Profile N B True C f) (hB : 0 ≤ B) (h : C ≤ D) :
    Profile N B True D f := by sorry

theorem Profile.add (hf : Profile N B True C f) (hg : Profile N B True D g) :
    Profile N B True (C+D) (f+g) := by sorry

theorem Profile.differentiate (hf : Profile N B True C f) (hB : 0 ≤ B)
    (hp : n+1 ≤ N) (hN : N ≤ 4*L) :
    Profile n B True ((↑(4*L:ℕ)*B)*C) (deriv f) := by sorry

def stepD (ν : ℝ) (m : ℤ) (f : ℝ → ℂ) :=
  (fun t => (a ν : ℂ) * deriv f t) + (fun t => ((m:ℂ)*Complex.I*(b ν:ℂ)) * f t)

theorem a_nonneg (hν : 0 ≤ ν) : 0 ≤ a ν := by sorry

theorem a_le (hν : 0 ≤ ν) : a ν ≤ 1 := by sorry

theorem b_nonneg (hν : 0 ≤ ν) : 0 ≤ b ν := by sorry

theorem b_le (hν : 0 ≤ ν) : b ν ≤ 1 := by sorry

theorem Profile.direction (hf : Profile N B True C f) (hB : 1 ≤ B)
    (hp : n+1 ≤ N) (hN : N ≤ 4*L) (hν : 0 ≤ ν) (hm : m.natAbs ≤ L) :
    Profile n B True (2*(↑(4*L:ℕ)*B)*C) (stepD ν m f) := by sorry

abbrev Scalar := ℝ → ℝ → ℝ → ℂ

def ray (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) (f : ℝ → ℂ) (t θ w s : ℝ) :=
  (w:ℂ)^j * phase m (θ+s*w^k*b ν) * f (t+s*w^k*(a ν+w))

def observe (P : Probe) (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) (f : ℝ → ℂ) : Scalar :=
  fun t θ w => P.read (ray ν k m j f t θ w)

theorem ray_cont (hf : Continuous f) (ν : ℝ) (k : ℕ) (m : ℤ)
    (j : ℕ) (t θ w : ℝ) : Continuous (ray ν k m j f t θ w) := by sorry

theorem ray_derivative (hf : ContDiff ℝ 1 f) (ν : ℝ) (k : ℕ) (m : ℤ)
    (j : ℕ) (t θ w s : ℝ) :
    HasDerivAt (ray ν k m j f t θ w)
      ((ray ν k m (j+k) (stepD ν m f) t θ w +
        ray ν k m (j+k+1) (deriv f) t θ w) s) s := by sorry

theorem observe_eq (P : Probe) (hf : ContDiff ℝ 1 f) (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) :
    observe P ν k m j f =
      P.c • observe Probe.mean ν k m j f +
        (2:ℂ) • (observe P.nextProbe ν k m (j+k) (stepD ν m f) +
          observe P.nextProbe ν k m (j+k+1) (deriv f)) := by sorry

theorem observe_mean (_hf : Continuous f) (ν : ℝ) (k : ℕ) (m : ℤ) (j : ℕ) (t θ w : ℝ) :
    observe Probe.mean ν k m j f t θ w = (w:ℂ)^j * ∫ s : ℝ in 0..1,
      phase m (θ+s*w^k*b ν) * f (t+s*w^k*(a ν+w)) := by sorry

end FourierSchur.GridSymbol

/-!
# Solving a scalar transport equation to the required order

Only the value at zero grid spacing is differentiated along the
unperturbed characteristic. At nonzero spacing the assertion controls
the actual translated values, including the initial cutoff crossing.
-/

set_option autoImplicit false

namespace FourierSchur.GridSymbol

open GridPrimitive FreeWords

variable {ι : Type*} {B C D C' D' ν r : ℝ} {N L n j k : ℕ} {m : ℤ} {f : ℝ → ℂ}
  {u : Poly ι} {F G : Scalar}

/-- Parameters shared by the scalar equations. -/
structure Params (L k : ℕ) (ν B r : ℝ) : Prop where
  large : 4 ≤ L
  pos : 0 < k
  freq : 0 ≤ ν
  base : 1 ≤ B
  radius : 0 < r
  small : 64 * (↑(4*L:ℕ)*B)^2 * r ≤ 1

theorem Params.W (h : Params L k ν B r) : 1 ≤ ↑(4*L:ℕ)*B := by sorry

theorem Params.le_one (h : Params L k ν B r) : r ≤ 1 := by sorry

def ScalarSolve (L k n : ℕ) (ν B r C D : ℝ) (u : Poly ι) (F : Scalar) : Prop :=
  ∃ H : ℝ → ℝ → ℂ → ℂ,
    Expansion (4*L) B r n True C (fun t θ w => H t θ w • u) ∧
    (∀ t, HasDerivAt (fun x => H x (ν*x) 0) (F t (ν*t) 0) t) ∧
    ∀ (t θ w : ℝ), 0 < w → w ≤ r → t + w^k * (a ν+w) ≤ 1 →
      ‖H (t+w^k*(a ν+w)) (θ+w^k*b ν) w - H t θ w -
        ((w^k*(a ν+w):ℝ):ℂ) * F t θ w‖ ≤ D*(w/r)^(2*L)

theorem ScalarSolve.weaken (h : ScalarSolve L k n ν B r C D u F)
    (hc : C ≤ C') (hd : D ≤ D') : ScalarSolve L k n ν B r C' D' u F := by sorry

theorem ScalarSolve.add (h : ScalarSolve L k n ν B r C D u F)
    (h' : ScalarSolve L k n ν B r C' D' u G) :
    ScalarSolve L k n ν B r (C+C') (D+D') u (F+G) := by sorry

theorem ScalarSolve.smul (h : ScalarSolve L k n ν B r C D u F) (z : ℂ) :
    ScalarSolve L k n ν B r (‖z‖*C) (‖z‖*D) u (z • F) := by sorry

theorem observe_norm (P : Probe) (hν : 0 ≤ ν)
    (hf : Profile N B True C f) (m : ℤ) (t θ w : ℝ)
    (hw : 0 ≤ w) (ht : t+w^k*(a ν+w) ≤ 1) :
    ‖observe P ν k m j f t θ w‖ ≤ C*w^j := by sorry

theorem solve_high (h : Params L k ν B r) (P : Probe) (hj : 2*L ≤ j)
    (hf : Profile (4*L-2*j) B True C f) (m : ℤ) (n : ℕ) (u : Poly ι) :
    ScalarSolve L k n ν B r (48*(C*r^j)) (4*(C*r^j)) u (observe P ν k m j f) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Averages
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Integrated error estimates on one- and two-dimensional finite grids. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Finset Polynomial
open scoped Real
namespace FourierSchur.GridAverages
open FourierSchur.Grid FourierSchur.GridGaussian FourierSchur.GridWindow

section General
variable {α : Type*} [MeasureSpace α] {s : Set α} {f g : α → ℂ} {w : α → ℝ}

theorem cell_average_error (hs : MeasurableSet s) (hfin : volume s ≠ ⊤)
    {v : ℝ} (hv : 0 < v) (hm : volume.real s = v^2)
    (hf : IntegrableOn f s) (hg : IntegrableOn g s)
    (hw : IntegrableOn w s) (he : ∀ x ∈ s, ‖f x - g x‖^2 ≤ w x) :
    ‖(v:ℂ)⁻¹ * (∫ x in s, f x) - (v:ℂ)⁻¹ * (∫ x in s, g x)‖^2 ≤ ∫ x in s, w x := by sorry

theorem sum_cells {ι : Type*} [Fintype ι] {t : ι → Set α}
    (hm : ∀ i, MeasurableSet (t i)) (hd : Pairwise (Function.onFun Disjoint t))
    (hw : Integrable w) (hp : ∀ x, 0 ≤ w x) :
    ∑ i, (∫ x in t i, w x) ≤ ∫ x, w x := by sorry

end General

theorem line_pairwise (N m : ℕ) {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint (fun j : Fin N => cell h (index m j))) := by sorry

theorem rect_pairwise (N m : ℕ) {h : ℝ} (hh : 0 < h) :
    Pairwise (Function.onFun Disjoint
      (fun ij : Fin N × Fin N => rectangle m h ij.1 ij.2)) := by sorry

theorem rect_measurable (m : ℕ) (h : ℝ) (j k : ℕ) :
    MeasurableSet (rectangle m h j k) := by sorry

theorem rect_finite (m : ℕ) (h : ℝ) (j k : ℕ) :
    volume (rectangle m h j k) ≠ ⊤ := by sorry

theorem rect_volume (m : ℕ) {h : ℝ} (hh : 0 < h) (j k : ℕ) :
    volume.real (rectangle m h j k) = h^2 := by sorry

theorem rect_integrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (hf : Continuous f) (m : ℕ) (h : ℝ) (j k : ℕ) :
    IntegrableOn f (rectangle m h j k) := by sorry

theorem wave_cont (u : ℕ) : Continuous (wave u) := by sorry

theorem planePoly_cont (κ u : ℕ) : Continuous (planePolynomial κ u) := by sorry

def lineApprox (κ m : ℕ) (h : ℝ) (j : ℕ) : ℂ :=
  (√h:ℂ)⁻¹ * ∫ x in cell h (index m j), linePiece κ m h j x

def planeApprox (κ u m : ℕ) (h : ℝ) (j k : ℕ) : ℂ :=
  (h:ℂ)⁻¹ * ∫ p in rectangle m h j k, planePiece κ u m h j k p

theorem line_error (N κ m : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∑ j : Fin N, ‖lineSample m h j - lineApprox κ m h j‖^2 ≤ tolerance κ ^ 2 := by sorry

theorem plane_error (N κ u m : ℕ) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) :
    ∑ ij : Fin N × Fin N, ‖planeSample u m h ij.1 ij.2 -
      planeApprox κ u m h ij.1 ij.2‖^2 ≤ tolerance κ ^ 2 := by sorry

end FourierSchur.GridAverages

end
end

-- Shear Gates Taylor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Dyadic Taylor coefficients

Round the scalar coefficients once and use exact Horner products. This
keeps the circuit uniform on invalid controls. On a contraction the
rounding error is bounded term by term, independently of matrix size.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.ShearGatesTaylor

open Finset NormedSpace Shears RoundedTaylor
open scoped Matrix.Norms.L2Operator

def depth (κ : ℕ) := 2*κ+1+2
def fraction (κ : ℕ) := precision κ 1
def coeff (κ j : ℕ) := round (((j.factorial:ℝ)⁻¹) * 2^fraction κ)
def factor (κ j : ℕ) := (coeff κ j:ℂ) / 2^fraction κ

variable {n : ℕ}

def series (κ j m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i ∈ range m, factor κ (j+i) • X^i

theorem step (κ j m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    series κ j (m+1) X = factor κ j • (1 : Matrix (Fin n) (Fin n) ℂ) +
      X * series κ (j+1) m X := by sorry

theorem coefficient_error (κ j : ℕ) :
    ‖factor κ j - (j.factorial:ℂ)⁻¹‖ ≤ 2 * (1 * ((2:ℝ)^fraction κ)⁻¹) := by sorry

theorem approximation [NeZero n] (κ : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (hX : ‖X‖ ≤ 1) :
    ‖series κ 0 (depth κ) X - exp X‖ ≤ ((2:ℝ)⁻¹ ^ κ)^2 := by sorry

theorem halfwidth (κ : ℕ) : ((2:ℝ)⁻¹ ^ κ)^2 ≤ Grid.spacing (2^(2*κ)) ^ 2 := by sorry

end FourierSchur.ShearGatesTaylor

end
end

-- Exterior Power Moment CAR
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exterior auxiliary moments, Appendix I.1.  The Lie brackets below are
proved directly in the signed occupation basis, in pullback order. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open Transfer Finset
variable {N : ℕ}

abbrev End (V : Type) [AddCommMonoid V] [Module ℂ V] := Module.End ℂ V

def cr (u : Fin N) : End (Test N) where
  toFun := create u
  map_add' f g := by funext I; simp [create,mul_add]; split <;> simp
  map_smul' a f := by funext I; simp [create]; split <;> ring

def an (u : Fin N) : End (Test N) where
  toFun := remove u
  map_add' f g := by funext I; simp [remove,mul_add]; split <;> simp
  map_smul' a f := by funext I; simp [remove]; split <;> ring

def E (u v : Fin N) : End (Test N) := an v * cr u

theorem cr_cr (u v : Fin N) : cr u * cr v = -(cr v * cr u) := by sorry

theorem an_an (u v : Fin N) : an u * an v = -(an v * an u) := by sorry

theorem cr_an (u v : Fin N) :
    cr u * an v = (if u = v then 1 else 0) - an v * cr u := by sorry

theorem lie (u v a b : Fin N) :
    E u v * E a b - E a b * E u v =
      (if u = b then E a v else 0) - (if a = v then E u b else 0) := by sorry

end FourierSchur.ExteriorPowerMoment

end
end

-- Exterior Power Moment Perm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reconnecting an ordered matrix-unit word after one Lie contraction.
Every added edge uses a single transposition. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.ExteriorPowerMoment
open HaarOrder
open scoped Classical
variable {V G X : Type} [DecidableEq V]

def join (i j : V) (s : Bool) (p : Equiv.Perm V) : Equiv.Perm V :=
  if s then Equiv.swap i j * p else p * Equiv.swap i j

def changeX (x : V → X) (i j : V) (s : Bool) : V → X :=
  if s then x else Function.update x j (x i)

def changeY (y : V → X) (i j : V) (s : Bool) : V → X :=
  if s then Function.update y j (y i) else y

def accept (g : V → G) (x y : V → X) (i j : V) (s : Bool) : Prop :=
  g i = g j ∧ (if s then x i = y j else x j = y i)

def Matches (L : List V) (p : Equiv.Perm V) (g : V → G) (x y : V → X) : Prop :=
  ∀ k ∈ L, g k = g (p k) ∧ x k = y (p k)

theorem match_left (g : V → G) (x y : V → X) {p : Equiv.Perm V} {L : List V}
    {i : V} (hi : i ∉ L) (hp : p i = i) (j : V) :
    Matches (i::L) (Equiv.swap i j * p) g x y ↔
      (g i = g j ∧ x i = y j) ∧ Matches L p g x (Function.update y j (y i)) := by sorry

theorem match_right (g : V → G) (x y : V → X) {p : Equiv.Perm V} {L : List V}
    {i j : V} (hi : i ∉ L) (hp : p i = i) (hj : j ∈ i::L) :
    Matches (i::L) (p * Equiv.swap i j) g x y ↔
      (g i = g j ∧ x j = y i) ∧ Matches L p g (Function.update x j (x i)) y := by sorry

theorem match_join (g : V → G) (x y : V → X) {p : Equiv.Perm V} {L : List V}
    {i j : V} (hi : i ∉ L) (hp : p i = i) (hj : j ∈ i::L) (s : Bool) :
    Matches (i::L) (join i j s p) g x y ↔ accept g x y i j s ∧
      Matches L p g (changeX x i j s) (changeY y i j s) := by sorry

theorem join_away {p : Equiv.Perm V} {i j k : V} (s : Bool)
    (h₁ : k ≠ i) (h₂ : k ≠ j) (h : p k = k) : join i j s p k = k := by sorry

theorem join_distance [Fintype V] (p : Equiv.Perm V) (i j : V) (s : Bool) :
    distance (join i j s p) ≤ distance p + 1 := by sorry

end FourierSchur.ExteriorPowerMoment

end
end

-- Sign Post Swap
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.4. Transposing a pair in the physical Fourier encoding

Each four-field record is permuted by (0 1)(2 3). This also works
on the zero padding, so the same wire permutation works for all lengths.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPostSwap
open Model NandCompiler GateBounds FourierCode Tableaux Transpose

variable {m n a : ℕ}

def flip (p : Pairs n) : Pairs n :=
  ⟨p.1,shape p.2.1,tableau _ p.2.2.1,tableau _ p.2.2.2⟩

def exchange : Fin 4 → Fin 4 := ![1,0,3,2]

theorem exchange_twice : Function.Involutive exchange := by sorry

def field (n : ℕ) : Fin (n*4+1) → Fin (n*4+1) :=
  Fin.cases 0 fun j =>
    let p : Fin n × Fin 4 := finProdFinEquiv.symm j
    (finProdFinEquiv (p.1, exchange p.2)).succ

theorem field_at (i : Fin n) (z : Fin 4) :
    field n (finProdFinEquiv (i,z)).succ = (finProdFinEquiv (i,exchange z)).succ := by sorry

theorem field_twice (n : ℕ) : Function.Involutive (field n) := by sorry

def wire (n : ℕ) (p : Fin ((n*4+1)*bits (n+1))) : Fin ((n*4+1)*bits (n+1)) :=
  let z : Fin (n*4+1) × Fin (bits (n+1)) := finProdFinEquiv.symm p
  finProdFinEquiv (field n z.1, z.2)

theorem wire_at (i : Fin (n*4+1)) (j : Fin (bits (n+1))) :
    wire n (finProdFinEquiv (i,j)) = finProdFinEquiv (field n i,j) := by sorry

theorem wire_twice (n : ℕ) : Function.Involutive (wire n) := by sorry

theorem field_flip (p : Pairs n) (j : Fin (n*4+1)) :
    fields (pairs (flip p)) j = fields (pairs p) (field n j) := by sorry

theorem field_bit (x : FourierCode.Frame n) (i : Fin (n*4+1)) (j : Fin (bits (n+1))) :
    pack n _ (fields x) (finProdFinEquiv (i,j)) = (fields x i).val.testBit j.val := by sorry

theorem output_flip (p : Pairs n) : (code n).output (flip p) = (code n).output p ∘ wire n := by sorry

theorem flip_twice (n : ℕ) : Function.Involutive (flip (n:=n)) := by sorry

def flipPerm (n : ℕ) : Equiv.Perm (Pairs n) :=
  ⟨flip,flip,flip_twice n,flip_twice n⟩

theorem rewire (f : Wires m m) (hf : Function.Involutive f) (ha : m ≤ a) :
    ∃ c : Circuit (m+a), c.length ≤ 4*m ∧ ∀ x : Bits m,
      run c (clean m a (ket x)) = clean m a (ket (x ∘ f)) := by sorry

theorem swap (ha : (code n).wires ≤ a) :
    ∃ c : Circuit ((code n).wires+a), c.length ≤ 4*(code n).wires ∧ ∀ p,
      run c (clean _ a (ket ((code n).output p))) =
        clean _ a (ket ((code n).output (flip p))) := by sorry

end FourierSchur.SignPostSwap

end
end
