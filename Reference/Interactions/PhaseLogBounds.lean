import Reference.Interactions.TwoGroupLaplacian
import Reference.CircuitPrimitives.ElementarySeries
import Reference.Interactions.PhaseLogCalls
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Reference.Uniformity.ReversibleEvaluation
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Reference.Synthesis.DenseLibrary
import Reference.Foundations.ErrorBounds
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.HarmonicAnalysis.HermiteState
import Reference.Fourier.BinaryTransform
import Reference.CircuitPrimitives.CFourBlocks

-- Phase Log Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Local polynomial approximation from an analytic eigenvalue

The local Borel–Carathéodory estimate on the disk shrunk by 5/6
costs a factor 10 in the bound. This leaves a Taylor ratio of 4/5
on the segment. For the final bound we use the real-part Fourier
coefficients to obtain the sharper ratio 2/3 on the original disk.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogBounds
open Transport PhaseLog Set Metric
open scoped ComplexConjugate

variable {K M : ℝ} {f L : ℂ → ℂ}

structure Branch (K M : ℝ) (f L : ℂ → ℂ) : Prop where
  zero : L 0 = 0
  diff : DifferentiableOn ℂ L (Ω K)
  value : ∀ z ∈ Ω K, Complex.exp (L z) = f z
  bound : ∀ z ∈ Ω K, |(L z).re| ≤ M
  real : ∀ a ∈ Icc (-1:ℝ) 0, (L a).re = 0

theorem branch (hK : 0 < K) (hf : DifferentiableOn ℂ f (Ω K)) (h0 : f 0 = 1)
    (hu : ∀ a ∈ Icc (-1:ℝ) 0, ‖f a‖ = 1) (hb : ∀ z ∈ Ω K, ‖f z‖ ≤ Real.exp M) :
    ∃ L, Branch K M f L := by sorry

theorem Branch.derivative (h : Branch K M f L) (hf : DifferentiableOn ℂ f (Ω K))
    (z : ℂ) (hz : z ∈ Ω K) : HasDerivAt L (deriv f z / f z) z := by sorry

def phase (L : ℂ → ℂ) (x : ℝ) : ℝ := (L x).im/2

theorem Branch.phase_zero (h : Branch K M f L) : phase L 0 = 0 := by sorry

theorem Branch.phase_continuous (h : Branch K M f L) (hK : 0 < K) :
    ContinuousOn (phase L) (Icc (-1:ℝ) 0) := by sorry

theorem Branch.phase_value (h : Branch K M f L) (hK : 0 < K)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 0) : cis (phase L x)^2 = f x := by sorry

theorem translated_bound {R : ℝ} (hR : 0 < R) (hM : 0 < M) {c : ℂ}
    (hd : DifferentiableOn ℂ L (ball c R)) (hr : (L c).re = 0)
    (hb : ∀ w ∈ ball c R, |(L w).re| ≤ M) (z : ℂ) (hz : z ∈ ball c (5/6*R)) :
    ‖L z - L c‖ ≤ 10*M := by sorry

theorem Branch.local_approx (h : Branch K M f L) (hM : 0 < M)
    {R c a b : ℝ} (hR : 0 < R) (hc : c ∈ Icc (-1:ℝ) 0)
    (hd : ball (c : ℂ) R ⊆ Ω K) (ha : |a-c| ≤ (2/3)*R) (hb : |b-c| ≤ (2/3)*R)
    (p : ℕ) (hp : 0 < p) : LocalApprox (phase L) p (5*(10*M)*(4/5)^p) a b := by sorry

/-- Positive-frequency control from the real part, with no loss in radius. -/
theorem Branch.sharp (h : Branch K M f L) (hM : 0 ≤ M)
    {R c a b : ℝ} (hR : 0 < R) (hd : ball (c : ℂ) R ⊆ Ω K)
    (ha : |a-c| ≤ (2/3)*R) (hb : |b-c| ≤ (2/3)*R)
    (p : ℕ) (hp : 0 < p) : LocalApprox (phase L) p (3*M*(2/3)^p) a b := by sorry

theorem Branch.piece (h : Branch K M f L) (hK : 0 < K) (hM : 0 ≤ M)
    {x y a : ℝ} (ha : a < 0)
    (hs : (x = 0 ∧ y = a ∧ |a| ≤ 1/(32*K)) ∨ (x = a ∧ y = 2*a ∧ |a| ≤ 1/2))
    (p : ℕ) (hp : 0 < p) : LocalApprox (phase L) p (3*M*(2/3)^p) x y := by sorry

end FourierSchur.PhaseLogBounds

end
end

-- Phase Log Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Fixed query layout for a retained parameter

Every angle is a fixed multiple of the input h, even at h = 0. The two
Boolean flags are independent of h. Each individual matrix and the entire
list act unitarily provided S does so on the real segment.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseLogRetained
open Transport PhaseLogCalls PhaseTaylorSchedule Set Matrix

def scale (u : ℝ) (q : Query) : Query := ⟨u*q.parameter,q.conjugate,q.inverse⟩

theorem scale_pair (u a : ℝ) (j : ℕ) :
    (pair j a).map (scale u) = pair j (u*a) := by sorry

theorem scale_node (u a b : ℝ) (p j : ℕ) : u * node a b p j = node (u*a) (u*b) p j := by sorry

theorem map_series (u : ℝ) (f g : ℕ → List Query) (h : ∀ i, (f i).map (scale u) = g i)
    (n : ℕ) : (series f n).map (scale u) = series g n := by sorry

theorem scale_segment (u a b : ℝ) (p : ℕ) :
    (PhaseLogCalls.segment a b p).map (scale u) = PhaseLogCalls.segment (u*a) (u*b) p := by sorry

theorem scale_script (u : ℝ) (t : ℕ → ℝ) (m p : ℕ) :
    (script t m p).map (scale u) = script (fun i => u*t i) m p := by sorry

theorem scale_cuts (h : ℝ) (n : ℕ) :
    (fun i => -h * cuts (-1) n i) = cuts h n := by sorry

theorem retained (h : ℝ) (n p : ℕ) :
    (script (cuts (-1) n) (n+1) p).map (scale (-h)) = script (cuts h n) (n+1) p := by sorry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ℝ → Matrix ι ι ℂ} {h : ℝ}

theorem conjugate_unitary {X : Matrix ι ι ℂ} (hx : Xᴴ * X = 1) :
    (X.map star)ᴴ * X.map star = 1 := by sorry

theorem gate_unitary (hs : ∀ a ∈ Icc h 0, (S a)ᴴ * S a = 1) (q : Query)
    (hq : q.parameter ∈ Icc h 0) : (gate S q)ᴴ * gate S q = 1 := by sorry

theorem run_unitary (hs : ∀ a ∈ Icc h 0, (S a)ᴴ * S a = 1)
    {l : List Query} (hl : Inside h l) : (run S l)ᴴ * run S l = 1 := by sorry

end FourierSchur.PhaseLogRetained

end
end

-- Phase Taylor Pieces
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The paper's Taylor bound on the actual dyadic pieces

The same oriented partition works for every holomorphic function obeying
the given bound on its real part. This gives a uniform phase estimate over
all labels without selecting different interpolation nodes.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PhaseTaylorPieces

open Set Metric Transport PhaseTaylorSchedule PhaseTaylorReal

theorem piece {L : ℂ → ℂ} {K M : ℝ} (hK : 0 < K) (hM : 0 ≤ M)
    (hL : DifferentiableOn ℂ L (Ω K)) (hb : ∀ z ∈ Ω K, |(L z).re| ≤ M)
    {x y a : ℝ} (ha : a < 0)
    (hs : (x = 0 ∧ y = a ∧ |a| ≤ 1/(32*K)) ∨ (x = a ∧ y = 2*a ∧ |a| ≤ 1/2))
    (p : ℕ) (hp : 0 < p) :
    LocalApprox (fun x : ℝ => (L x).im/2) p (3*M*(2/3)^p) x y := by sorry

theorem partition {h K : ℝ} (hh : h ∈ Icc (-1:ℝ) 0) (hK : 2 ≤ K) :
    ∃ m : ℕ, ∃ t : ℕ → ℝ, t 0 = 0 ∧ t m = h ∧ (∀ i, t i ∈ Icc h 0) ∧
      (m:ℝ) ≤ 10 + 2*Real.log K ∧
      ∀ (L : ℂ → ℂ) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ L (Ω K) →
        (∀ z ∈ Ω K, |(L z).re| ≤ M) → L 0 = 0 → ∀ p : ℕ, Odd p →
          |(L h).im/2 + ∑ i ∈ Finset.range m,
            increment (fun x : ℝ => (L x).im/2) (t i) (t (i+1)) p| ≤
              m * (2*p*(3*M*(2/3)^p)) := by sorry

theorem uniform_approx {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 1 ≤ L → ∃ p : ℕ, Odd p ∧ (p:ℝ) ≤ B*L ∧
      ∀ (h K : ℝ), h ∈ Icc (-1:ℝ) 0 → 2 ≤ K → K ≤ Real.exp (C*L) →
        ∃ m : ℕ, ∃ t : ℕ → ℝ, t 0 = 0 ∧ t m = h ∧ (∀ i, t i ∈ Icc h 0) ∧
          2*m*(p:ℝ)+1 ≤ B*L^2 ∧
          ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Ω K) →
            (∀ z ∈ Ω K, |(F z).re| ≤ Real.exp (C*L)) → F 0 = 0 →
              |(F h).im/2 + ∑ i ∈ Finset.range m,
                increment (fun x : ℝ => (F x).im/2) (t i) (t (i+1)) p| ≤
                  Real.exp (-A*L) := by sorry

end FourierSchur.PhaseTaylorPieces

end
end

-- SK Embed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.6. Approximate balanced commutators on any two spectral coordinates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SKEmbed
open Model SKEmbedPair

theorem balanced {n m : ℕ} (b : OrthonormalBasis (Fin m) ℂ (Space n))
    (i j : Fin m) (hij : i ≠ j) (z : ℂ) (hz : ‖z‖ = 1) (δ : ℝ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : ‖z - 1‖ ≤ δ^2) :
    ∃ A B : UnitaryOn n, LinearMap.det A.toLinearEquiv.toLinearMap = 1 ∧
      LinearMap.det B.toLinearEquiv.toLinearMap = 1 ∧
      (∀ x : Space n, ‖x‖ = 1 → ‖A x - x‖ ≤ 4*δ) ∧
      (∀ x : Space n, ‖x‖ = 1 → ‖B x - x‖ ≤ 4*δ) ∧
      ∀ x : Space n, ‖x‖ = 1 → ‖A (B (A.symm (B.symm x))) -
        b.repr.symm (WithLp.toLp 2 (fun k : Fin m =>
          (if k = i then z else if k = j then z⁻¹ else 1) * b.repr x k))‖ ≤ 100*δ^3 := by sorry

end FourierSchur.SKEmbed

end
end

-- Bit Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Finite Boolean circuits on encoded values. Composition preserves sharing,
and all variable lookup in the construction is static wire addressing. -/
set_option autoImplicit false
noncomputable section
open FourierSchur.Model FourierSchur.NandCompiler FourierSchur.FanInTwo
namespace FourierSchur.BitCircuit

class Encoding (A : Type) where
  width : ℕ
  code : A → Bits width
  inj : Function.Injective code

abbrev width (A : Type) [Encoding A] := Encoding.width A
abbrev code {A : Type} [Encoding A] (x : A) := Encoding.code x

instance : Encoding Bool where
  width := 1
  code b _ := b
  inj := fun _ _ h => congrFun h 0

instance (w : ℕ) : Encoding (BitVec w) where
  width := w
  code x i := x.getLsbD i.val
  inj := fun _ _ h => BitVec.eq_of_getLsbD_eq (fun i hi => congrFun h ⟨i,hi⟩)

variable {A B C : Type} [Encoding A] [Encoding B] [Encoding C]
  {ι : Type} [Fintype ι] {n m k t s u w : ℕ}

instance : Encoding (A × B) where
  width := width A + width B
  code x := Fin.append (code x.1) (code x.2)
  inj := by
    intro x y h
    apply Prod.ext
    · apply Encoding.inj
      funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd (width B) i)
    · apply Encoding.inj
      funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd (width A) i)

def loc (ι : Type) [Fintype ι] (n : ℕ) : ι × Fin n ≃ Fin (Fintype.card ι * n) :=
  Fintype.equivFinOfCardEq (by simp)

instance : Encoding (ι → B) where
  width := Fintype.card ι * width B
  code f j := code (f ((loc ι (width B)).symm j).1) ((loc ι (width B)).symm j).2
  inj := by
    intro x y h
    funext i
    apply Encoding.inj
    funext j
    simpa only [Equiv.symm_apply_apply] using congrFun h (loc ι (width B) (i,j))

@[simp] theorem width_bitvec (w : ℕ) : width (BitVec w) = w := by sorry

@[simp] theorem width_product (A B : Type) [Encoding A] [Encoding B] :
    width (A × B) = width A + width B := by sorry

@[simp] theorem width_function (ι B : Type) [Fintype ι] [Encoding B] :
    width (ι → B) = Fintype.card ι * width B := by sorry

theorem code_loc (f : ι → B) (i : ι) (j : Fin (width B)) :
    code f (loc ι (width B) (i,j)) = code (f i) j := by sorry

/-- A bound on the actual number of nodes in a single fan-in two DAG. -/
def HasCost (f : A → B) (s : ℕ) : Prop :=
  ∃ t, t ≤ s ∧ ∃ p : CircuitDAG (width A) (width B) t, ∀ x, p.eval (code x) = code (f x)

def renameGate (a : Wires n k) : Local n → Local k
  | .const b => .const b
  | .gate f i j => .gate f (a i) (a j)

theorem renameGate_eval (a : Wires n k) (g : Local n) (x : Bits k) :
    (renameGate a g).eval x = g.eval (x ∘ a) := by sorry

def pull : {n k m t : ℕ} → Wires n k → CircuitDAG n m t → CircuitDAG k m t
  | _,_,_,_, a, .outputs addr => .outputs (a ∘ addr)
  | _,_,_,_, a, .step g q => .step (renameGate a g) (pull (liftAddr a) q)

theorem pull_eval (a : Wires n k) (p : CircuitDAG n m t) (x : Bits k) :
    (pull a p).eval x = p.eval (x ∘ a) := by sorry

theorem cascade (p : CircuitDAG n m t) (q : CircuitDAG m k u) :
    ∃ r : CircuitDAG n k (u+t), ∀ x, r.eval x = q.eval (p.eval x) := by sorry

theorem retain (a : Wires m n) (q : CircuitDAG n k t) :
    ∃ r : CircuitDAG n (m+k) t, ∀ x, r.eval x = Fin.append (x ∘ a) (q.eval x) := by sorry

theorem parallel (p : CircuitDAG n m t) (q : CircuitDAG n k u) :
    ∃ r : CircuitDAG n (m+k) (u+t), ∀ x, r.eval x = Fin.append (p.eval x) (q.eval x) := by sorry

theorem HasCost.mono {f : A → B} (hf : HasCost f s) (h : s ≤ t) : HasCost f t := by sorry

theorem HasCost.rewire {f : A → B} (a : Wires (width B) (width A))
    (h : ∀ x, code x ∘ a = code (f x)) : HasCost f 0 := by sorry

theorem HasCost.id (A : Type) [Encoding A] : HasCost (fun x : A => x) 0 := by sorry

theorem HasCost.fst (A B : Type) [Encoding A] [Encoding B] :
    HasCost (fun x : A × B => x.1) 0 := by sorry

theorem HasCost.snd (A B : Type) [Encoding A] [Encoding B] :
    HasCost (fun x : A × B => x.2) 0 := by sorry

theorem HasCost.comp {f : A → B} {g : B → C} (hg : HasCost g t) (hf : HasCost f s) :
    HasCost (fun x => g (f x)) (s+t) := by sorry

theorem HasCost.pair {f : A → B} {g : A → C} (hf : HasCost f s) (hg : HasCost g t) :
    HasCost (fun x => (f x,g x)) (s+t) := by sorry

theorem HasCost.bind {f : A → B} {g : A × B → C} (hf : HasCost f s) (hg : HasCost g t) :
    HasCost (fun x => g (x,f x)) (s+t) := by sorry

theorem HasCost.const (A : Type) [Encoding A] (v : B) : HasCost (fun _ : A => v) 2 := by sorry

theorem HasCost.binary (o : Bool → Bool → Bool) :
    HasCost (fun z : Bool × Bool => o z.1 z.2) 1 := by sorry

theorem HasCost.bit {f : A → BitVec w} (hf : HasCost f s) (i : Fin w) :
    HasCost (fun x => (f x).getLsbD i.val) s := by sorry

theorem HasCost.get {f : A → ι → B} (hf : HasCost f s) (i : ι) :
    HasCost (fun x => f x i) s := by sorry

omit [Fintype ι] in
/-- Accumulate the outputs of circuits for a finite subset of indices. The
returned addresses allow arbitrary fixed reordering of the resulting wires. -/
theorem gather {f : ι → A → B} (hf : ∀ i, HasCost (f i) s) (S : Finset ι) :
    ∃ m t, t ≤ S.card * s ∧ ∃ p : CircuitDAG (width A) m t,
      ∀ i ∈ S, ∃ a : Wires (width B) m, ∀ x, p.eval (code x) ∘ a = code (f i x) := by sorry

theorem HasCost.tabulate {f : ι → A → B} (hf : ∀ i, HasCost (f i) s) :
    HasCost (fun x i => f i x) (Fintype.card ι * s) := by sorry

theorem HasCost.ofBits {f : A → BitVec w}
    (h : ∀ i : Fin w, HasCost (fun x => (f x).getLsbD i.val) s) : HasCost f (w*s) := by sorry

theorem HasCost.physical {f : A → B} (hf : HasCost f s) :
    ∃ u, u ≤ 16*s ∧ ∃ c : Circuit (width A+width B+u),
      c.length ≤ 192*s + width B ∧
      ∀ x : A, ∀ y : Bits (width B),
        run c (ket (join (join (code x) y) (zeros u))) =
        ket (join (join (code x) (fun i => y i ^^ code (f x) i)) (zeros u)) := by sorry

theorem HasCost.extract {f : A → BitVec w} (hf : HasCost f s) {shift p : ℕ}
    (h : shift+p ≤ w) : HasCost (fun a => BitVec.extractLsb' shift p (f a)) s := by sorry

theorem HasCost.coherent {f : A → B} (hf : HasCost f s) :
    ∃ g : Bits (width A) → Bits (width B), (∀ x, g (code x) = code (f x)) ∧
    ∃ u, u ≤ 16*s ∧ ∃ c : Circuit (width A+width B+u),
      c.length ≤ 192*s + width B ∧ Bennett.BothWays c (xorPerm g) ∧
      ∀ C : Submodule ℂ (Space (width A+width B)),
        CleanImplements c C ((quantum (xorPerm g)).toLinearIsometry.comp C.subtypeₗᵢ) 0 := by sorry

theorem HasCost.signExtend {p w : ℕ} {f : A → BitVec p} (hp : 1 ≤ p)
    (hf : HasCost f s) : HasCost (fun a => (f a).signExtend w) s := by sorry

end FourierSchur.BitCircuit

end
end

-- MPS Thin
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Binary matricization ranks of interval-truncated polynomial samples

For any cut of the binary digits, translation of the low coordinate preserves
polynomial degree. A contiguous mask has only two possible partial blocks in
addition to its constant blocks. At a cut inside the high coordinate of a
square grid, we also keep the powers of the entire low coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace FourierSchur.MPSThin
open FourierSchur.Model FourierSchur.MPSCore Polynomial

def clip (lower upper x : ℕ) : ℂ :=
  if lower ≤ x ∧ x < upper then 1 else 0

def mask (lower upper B : ℕ) (k : Fin 3) (x : ℕ) : ℂ :=
  if k = 0 then 1 else
  clip lower upper (x + B * (if k = 1 then lower/B else upper/B))

theorem mask_choice (lower upper B j : ℕ) (hB : 0 < B) :
    ∃ (k : Fin 3) (c : ℂ), ∀ x < B,
      clip lower upper (x + B * j) = c * mask lower upper B k x := by sorry

theorem eval_fin {R : Type} [Semiring R] {d : ℕ} (P : R[X]) (hP : P.natDegree ≤ d)
    (x : R) : P.eval x = ∑ i : Fin (d+1), P.coeff i * x ^ (i : ℕ) := by sorry

theorem eval_shift {d : ℕ} (P : ℂ[X]) (hP : P.natDegree ≤ d) (t x : ℕ) :
    P.eval ((x+t : ℕ) : ℂ) =
      ∑ i : Fin (d+1), (P.comp (X+C (t:ℂ))).coeff i * (x : ℂ) ^ (i : ℕ) := by sorry

variable {s : ℕ} {ι : Type} [Fintype ι]

def frame (lower upper B d : ℕ) (z : Bits s → ℕ) (w : ι → Bits s → ℂ)
    (i : (Fin 3 × Fin (d+1)) × ι) : Space s :=
  WithLp.toLp 2 fun x =>
    mask lower upper B i.1.1 (z x) * (z x : ℂ) ^ (i.1.2:ℕ) * w i.2 x

/-- The same subspace works for every translated collection of polynomials. -/
theorem block_space (lower upper B d : ℕ) (hB : 0 < B)
    (z : Bits s → ℕ) (hz : ∀ x, z x < B) (w : ι → Bits s → ℂ) :
    ∃ K : Submodule ℂ (Space s), Module.finrank ℂ K ≤ 3*(d+1)*Fintype.card ι ∧
      ∀ (j : ℕ) (P : ι → ℂ[X]), (∀ i, (P i).natDegree ≤ d) →
      ∀ v : Space s, (∀ x, v x = clip lower upper (z x+B*j) *
        (∑ i, (P i).eval ((z x+B*j : ℕ) : ℂ) * w i x)) → v ∈ K := by sorry

theorem thin_polynomial (lower upper p d : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ d) :
    Thin (fun j : ℕ => if lower ≤ j ∧ j < upper then P.eval (j:ℂ) else 0) p (3*(d+1)) := by sorry

/-- Split the row and column labels when a binary cut separates some
of the low bits of the first coordinate. -/
theorem digits_low (s p j x : ℕ) (hs : s ≤ p) (hx : x < 2^s) :
    (x+2^s*j) % (2^p) = x+2^s*(j % (2^(p-s))) ∧
    (x+2^s*j) / (2^p) = j / (2^(p-s)) := by sorry

theorem digits_high (s p j x : ℕ) (hs : p ≤ s) :
    (x+2^s*j) % (2^p) = x % (2^p) ∧
    (x+2^s*j) / (2^p) = x/(2^p)+2^(s-p)*j := by sorry

theorem eval_slice (P : (ℂ[X])[X]) (x y : ℂ) :
    (P.eval (C x)).eval y = (P.map (evalRingHom y)).eval x := by sorry

theorem eval_bivariate {d : ℕ} (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d) (x y : ℂ) :
    (P.eval (C x)).eval y = ∑ i : Fin (d+1), (P.coeff i).eval y * x ^ (i:ℕ) := by sorry

def sample (lower upper p : ℕ) (P : (ℂ[X])[X]) (m : ℕ) : ℂ :=
  let j := m % (2^p)
  let k := m / (2^p)
  if lower ≤ j ∧ j < upper ∧ lower ≤ k ∧ k < upper then
    (P.eval (C (j:ℂ))).eval (k:ℂ) else 0

theorem first_cut (lower upper p d s : ℕ) (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d)
    (hs : s ≤ p) :
    ∃ K : Submodule ℂ (Space s), Module.finrank ℂ K ≤ 3*(d+1) ∧
      ∀ j, cell (sample lower upper p P) s j ∈ K := by sorry

theorem second_value (lower upper x y d : ℕ) (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d) :
    (if lower ≤ x ∧ x < upper ∧ lower ≤ y ∧ y < upper then
      (P.eval (C (x:ℂ))).eval (y:ℂ) else 0) =
      clip lower upper y * ∑ i : Fin (d+1),
        (P.coeff i).eval (y:ℂ) * (clip lower upper x * (x:ℂ)^(i:ℕ)) := by sorry

theorem second_cut (lower upper p d s : ℕ) (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d)
    (hQ : ∀ i, (P.coeff i).natDegree ≤ d) (hs : p ≤ s) :
    ∃ K : Submodule ℂ (Space s), Module.finrank ℂ K ≤ 3*(d+1)^2 ∧
      ∀ j, cell (sample lower upper p P) s j ∈ K := by sorry

theorem thin_bivariate (lower upper p d : ℕ) (P : (ℂ[X])[X]) (hP : P.natDegree ≤ d)
    (hQ : ∀ i, (P.coeff i).natDegree ≤ d) :
    Thin (fun m : ℕ =>
      let j := m % (2^p)
      let k := m / (2^p)
      if lower ≤ j ∧ j < upper ∧ lower ≤ k ∧ k < upper then
        (P.eval (C (j:ℂ))).eval (k:ℂ) else 0) (p+p) (3*(d+1)^2) := by sorry

end FourierSchur.MPSThin

end
end

-- Grid Grover Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Physical reflections and blockwise amplitude amplification

All address wires are spectators of both reflections. The input reflection
is positive at zero and negative elsewhere, with the global sign supplied
by a one-qubit gate.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGroverCircuit
open Model Control ExactThree Errors

variable {n t a k : ℕ}

theorem negative_identity (hk : 0 < k) :
    ∃ c : Circuit k, c.length = 1 ∧ ∀ ψ : Space k, run c ψ = -ψ := by sorry

theorem input_reflection (hk : 0 < k) :
    ∃ c : Circuit k, c.length ≤ 4*k^4 + 1 ∧
      ∀ ψ : Space k, run c ψ = rayReflection (ket (zeroBits k)) ψ := by sorry

/-- The designated success flag is the entire all-zero workspace. -/
def Marks (n t : ℕ) (S : UnitaryOn (n+t)) : Prop :=
  ∀ (ψ : Space (n+t)) (r : Bits t), split (flat n t) (S ψ) r =
    if r = zeroBits t then -split (flat n t) ψ r else split (flat n t) ψ r

theorem success_reflection (n : ℕ) (ht : 0 < t) :
    ∃ c : Circuit (n+t), c.length ≤ 4*t^4 ∧ Marks n t (run c) := by sorry

def program (A : Circuit (k+a)) (S D : Circuit k) : ℕ → Circuit (k+a)
  | 0 => A
  | m+1 => program A S D m ++ place (flat k a) S ++ dagger A ++ place (flat k a) D ++ A

def dynamics (U S D : UnitaryOn k) : ℕ → UnitaryOn k
  | 0 => U
  | m+1 => (((dynamics U S D m).trans S).trans U.symm).trans (D.trans U)

theorem program_length (A : Circuit (k+a)) (S D : Circuit k) (m : ℕ) :
    (program A S D m).length = (2*m+1)*A.length + m*(S.length + D.length) := by sorry

theorem program_bound (A : Circuit (n+t+a)) (S D : Circuit (n+t)) (m : ℕ)
    (ht : 0 < t) (hs : S.length ≤ 4*t^4) (hd : D.length ≤ 4*(n+t)^4+1) :
    (program A S D m).length ≤ (2*m+1)*(A.length+9*(n+t)^4) := by sorry

theorem block_dagger (A : Circuit (k+a)) (U : Bits a → UnitaryOn k)
    (hA : run A = multiplex (flat k a) U) (ψ : Space (k+a)) (i : Bits a) :
    split (flat k a) (run (dagger A) ψ) i = (U i).symm (split (flat k a) ψ i) := by sorry

theorem program_run (A : Circuit (k+a)) (U : Bits a → UnitaryOn k)
    (hA : run A = multiplex (flat k a) U) (S D : Circuit k) (m : ℕ) :
    run (program A S D m) =
      multiplex (flat k a) (fun i => dynamics (U i) (run S) (run D) m) := by sorry

theorem dynamics_run (U S D : UnitaryOn k)
    (hD : ∀ ψ, D ψ = rayReflection (ket (zeroBits k)) ψ)
    (x y : Space k) (θ : ℝ) (hU : U (ket (zeroBits k)) = superposition x y θ) (m : ℕ) :
    dynamics U S D m (ket (zeroBits k)) =
      (amplificationRound x y θ S.toLinearEquiv.toLinearMap)^[m] (superposition x y θ) := by sorry

end FourierSchur.GridGroverCircuit

end
end

-- Multiplex Linear
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Multiplexing with quasi-linear cost in the number of branches

Select one address at a time. Spectral decomposition reduces a local gate
to at most four selected phases, up to two changes of basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.MultiplexLinear
open FourierSchur.Model FourierSchur.Control FourierSchur.MultiPhase

variable {n k a K : ℕ}

theorem phases (hk : 0 < k) (u : Bits a) (s : Finset (Bits k))
    (z : Bits k → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ c : Circuit (k+a), c.length ≤ 4*(k+a)^4*s.card ∧
      ∀ (ψ : Space (k+a)) (t : Bits a) (x : Bits k),
        split (flat k a) (run c ψ) t x =
          if t = u ∧ x ∈ s then z x * split (flat k a) ψ t x else split (flat k a) ψ t x := by sorry

theorem spectral (U : UnitaryOn k) :
    ∃ (V : UnitaryOn k) (z : Bits k → ℂ), (∀ i, ‖z i‖ = 1) ∧
      ∀ (ψ : Space k) (x : Bits k), V (U ψ) x = z x * V ψ x := by sorry

theorem card_bits (k : ℕ) : Fintype.card (Bits k) = 2^k := by sorry

theorem select_local (u : Bits a) (U : UnitaryOn k) (hk : k = 1 ∨ k = 2) :
    ∃ c : Circuit (k+a), c.length ≤ 18*(a+2)^4 ∧
      ∀ (ψ : Space (k+a)) (t : Bits a), split (flat k a) (run c ψ) t =
        if t = u then U (split (flat k a) ψ t) else split (flat k a) ψ t := by sorry

theorem select_gate (u : Bits a) (g : Gate n) :
    ∃ c : Circuit (n+a), c.length ≤ 18*(a+2)^4 ∧
      ∀ (ψ : Space (n+a)) (t : Bits a), split (flat n a) (run c ψ) t =
        if t = u then g.act (split (flat n a) ψ t) else split (flat n a) ψ t := by sorry

theorem select_circuit (u : Bits a) (c : Circuit n) :
    ∃ d : Circuit (n+a), d.length ≤ 18*(a+2)^4*c.length ∧
      ∀ (ψ : Space (n+a)) (t : Bits a), split (flat n a) (run d ψ) t =
        if t = u then run c (split (flat n a) ψ t) else split (flat n a) ψ t := by sorry

theorem compile_on (c : Bits a → Circuit n) (hc : ∀ i, (c i).length ≤ K)
    (s : Finset (Bits a)) :
    ∃ d : Circuit (n+a), d.length ≤ s.card * (18*(a+2)^4*K) ∧
      ∀ (ψ : Space (n+a)) (t : Bits a), split (flat n a) (run d ψ) t =
        if t ∈ s then run (c t) (split (flat n a) ψ t) else split (flat n a) ψ t := by sorry

/-- Coherent selection of arbitrary gate lists, with no work bits. -/
theorem compile (c : Bits a → Circuit n) (hc : ∀ i, (c i).length ≤ K) :
    ∃ d : Circuit (n+a), d.length ≤ 2^a * (18*(a+2)^4*K) ∧
      run d = multiplex (flat n a) (fun i => run (c i)) := by sorry

end FourierSchur.MultiplexLinear

end
end

-- Pulse Average
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix H.1. Averaging an actual wire comparison over the grid
One measurable bad region may cut across arbitrarily many cells. The
circuits are constant on each cell. Neither the comparison point nor its
good/bad bit appears on the input wires.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace FourierSchur.PulseAverage
open MeasureTheory hiding average
open PulseGrid PulseCoordinate Finset
open scoped Classical
variable {M E F : Type} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {N : ℕ} [NeZero N]

omit [DecidableEq M] in
theorem avg_map (A : E →L[ℂ] F) (v : Field M E) (z : M → ZMod N) :
    A (average v z) = average (fun x => A (v x)) z := by sorry

omit [DecidableEq M] in
theorem cell_cost (A B : E →L[ℂ] F) (v w : Field M E) (z : M → ZMod N)
    {f : (M → ℝ) → ℝ} (hf : Integrable f volume)
    (hb : ∀ᵐ x ∂volume, x ∈ cube z → ‖A (v x) - B (w x)‖^2 ≤ f x) :
    ‖A (average v z) - B (average w z)‖^2 ≤ ∫ x in cube z, f x := by sorry

theorem average_bound (A B : (M → ZMod N) → E →L[ℂ] F) (v w : Field M E)
    {S : Set (M → ℝ)} (hs : MeasurableSet S) (δ : ℝ)
    (ha : ∀ z x, ‖A z x‖ = ‖x‖) (hb : ∀ z x, ‖B z x‖ = ‖x‖)
    (he : ∀ᵐ x ∂volume, ‖w x‖ = ‖v x‖)
    (hgood : ∀ z, ∀ᵐ x ∂volume, x ∈ cube z → x ∉ S →
      ‖A z (v x) - B z (w x)‖^2 ≤ ‖v x‖^2 * δ^2) :
    ∑ z, ‖A z (average v z) - B z (average w z)‖^2 ≤
      ‖v‖^2 * δ^2 + 4 * ‖cutMap hs v‖^2 := by sorry

end FourierSchur.PulseAverage

end
end

-- C Build Blank Pad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identity sites, including intervals with zero active variables.
We permit any finite number of lanes per site. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

variable {X Y : Type} {B : ℝ}

def pad (M : Matrix X X ℝ) (Y : Type) [DecidableEq Y] : Matrix (X ⊕ Y) (X ⊕ Y) ℝ :=
  fromBlocks M 0 0 1

theorem pad_mulVec [Fintype X] (M : Matrix X X ℝ) (Y : Type) [Fintype Y] [DecidableEq Y]
    (v : X ⊕ Y → ℝ) :
    pad M Y *ᵥ v = Sum.elim (M *ᵥ (v ∘ Sum.inl)) (v ∘ Sum.inr) := by sorry

theorem pad_bound [Fintype X] {M : Matrix X X ℝ} (hB : 1 ≤ B)
    (h : EuclideanLE M B) (Y : Type) [Fintype Y] [DecidableEq Y] :
    EuclideanLE (pad M Y) B := by sorry

theorem pad_inverse [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (h : IsUnit M.det) (Y : Type) [Fintype Y] [DecidableEq Y] :
    pad M Y * pad M⁻¹ Y = 1 := by sorry

theorem pad_bounds [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hB : 1 ≤ B) (h : Bounds M B) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Bounds (pad M Y) B := by sorry

variable {ι : Type} (e : Fin m → Fin n)

def active (J : Finset (Fin n)) := univ.filter (fun i => e i ∈ J)

def blanks (J : Finset (Fin n)) := J.filter (fun i => i ∉ Set.range e)

theorem active_mem (J : Finset (Fin n)) (i : Fin m) :
    i ∈ active e J ↔ e i ∈ J := by sorry

theorem active_interval (he : StrictMono e) {J : Finset (Fin n)} (hJ : Interval J) :
    Interval (active e J) := by sorry

def locate (i : Fin n) : Option (Fin m) :=
  if h : i ∈ Set.range e then some h.choose else none

theorem locate_hit (he : Function.Injective e) (i : Fin m) : locate e (e i) = some i := by sorry

theorem locate_miss (J : Finset (Fin n)) (i : blanks e J) : locate e i.val = none := by sorry

def restrict (M : Matrix (Fin m × ι) (Fin m × ι) ℝ) (J : Finset (Fin m)) :
    Matrix (J × ι) (J × ι) ℝ :=
  M.submatrix (fun x => (x.1.val,x.2)) (fun x => (x.1.val,x.2))

def enlarged [DecidableEq ι] (M : Matrix (Fin m × ι) (Fin m × ι) ℝ) :
    Matrix (Fin n × ι) (Fin n × ι) ℝ :=
  Matrix.of fun x y =>
    match locate e x.1,locate e y.1 with
    | some i,some j => M (i,x.2) (j,y.2)
    | none,none => if x = y then 1 else 0
    | _,_ => 0

abbrev PadIndex (J : Finset (Fin n)) (ι : Type) :=
  (↥(active e J) × ι) ⊕ (↥(blanks e J) × ι)

def placePad (J : Finset (Fin n)) : PadIndex e J ι → J × ι
  | .inl x => (⟨e x.1.val,(active_mem e J _).mp x.1.property⟩,x.2)
  | .inr x => (⟨x.1.val,(mem_filter.mp x.1.property).1⟩,x.2)

theorem placePad_bijective (he : Function.Injective e) (J : Finset (Fin n)) :
    Function.Bijective (placePad (ι := ι) e J) := by sorry

def paddedLayout (he : Function.Injective e) (J : Finset (Fin n)) (ι : Type) :
    PadIndex e J ι ≃ J × ι :=
  Equiv.ofBijective _ (placePad_bijective e he J)

theorem padded_restrict [DecidableEq ι] (he : Function.Injective e)
    (M : Matrix (Fin m × ι) (Fin m × ι) ℝ) (J : Finset (Fin n)) :
    (restrict (enlarged e M) J).submatrix (paddedLayout e he J ι) (paddedLayout e he J ι) =
      pad (restrict M (active e J)) (↥(blanks e J) × ι) := by sorry

end FourierSchur.CBuildBlank

end
end

-- C Build Blank Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Independent lists can have different lengths, including empty
intersections with a selected interval. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

variable {K Y : Type} {V : K → Type} {B : ℝ}
variable [Fintype K] [DecidableEq K] [∀ k, Fintype (V k)]

theorem diagonal_action (A : ∀ k, Matrix (V k) (V k) ℝ) (v : (Σ k, V k) → ℝ)
    (k : K) (i : V k) :
    (blockDiagonal' A *ᵥ v) ⟨k,i⟩ = (A k *ᵥ (fun j => v ⟨k,j⟩)) i := by sorry

theorem diagonal_bound (A : ∀ k, Matrix (V k) (V k) ℝ) (hB : 0 ≤ B)
    (h : ∀ k, EuclideanLE (A k) B) : EuclideanLE (blockDiagonal' A) B := by sorry

omit [Fintype K] [∀ k, Fintype (V k)] in
theorem diagonal_pointwise (A : ∀ k, Matrix (V k) (V k) ℝ) (hB : 0 ≤ B)
    (h : ∀ k i j, |A k i j| ≤ B) (i j : Σ k, V k) : |blockDiagonal' A i j| ≤ B := by sorry

variable [∀ k, DecidableEq (V k)] [Fintype Y] [DecidableEq Y]

theorem diagonal_inv (A : ∀ k, Matrix (V k) (V k) ℝ) (h : ∀ k, IsUnit (A k).det) :
    IsUnit (blockDiagonal' A).det ∧
    (blockDiagonal' A)⁻¹ = blockDiagonal' (fun k => (A k)⁻¹) := by sorry

theorem assembled_inv (A : ∀ k, Matrix (V k) (V k) ℝ) (M : Matrix Y Y ℝ)
    (e : (Σ k, V k) ≃ Y) (he : M.submatrix e e = blockDiagonal' A)
    (h : ∀ k, IsUnit (A k).det) :
    IsUnit M.det ∧ (M⁻¹).submatrix e e = blockDiagonal' (fun k => (A k)⁻¹) := by sorry

theorem assembled_bounds (A : ∀ k, Matrix (V k) (V k) ℝ) (M : Matrix Y Y ℝ)
    (e : (Σ k, V k) ≃ Y) (he : M.submatrix e e = blockDiagonal' A)
    (hB : 0 ≤ B) (h : ∀ k, Bounds (A k) B) : Bounds M B := by sorry

end FourierSchur.CBuildBlank

end
end

-- C Four Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Evaluating the truncated logarithms from the same dyadic grouping
at unit input. The expansion uses no power higher than degree 100L. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourLog
open Interpolation CFourKernel CFourSlots CFourNumeric Finset

variable {m L : ℕ} (A : Sites m L)

def key (i j : Fin m) : Bool × Code L := (dir i j,slot A (dir i j) i j)

def members (i : Fin m) (p : Bool × Code L) :=
  (univ.erase i).filter fun j => key A i j = p

def unit (i : Fin m) (p : Bool × Code L) (a : ℕ) :=
  moment (fun j => (A.tick p.1 j:ℝ)) (fun _ => 1) (members A i p) a

def evaluate (i : Fin m) (s : ℝ) (p : Bool × Code L) :=
  let j := rep A p.1 i p.2
  let d := gap A p.1 i j s
  let l := lower A p.1 i j
  Real.log d * unit A i p 0 -
    ∑ k ∈ range (degree L), (∑ a ∈ range (k+2),
      ((-l)^(k+1-a)*((k+1).choose a:ℝ)/d^(k+1))*unit A i p a)/(k+1)

theorem location (i : Fin m) (p : Bool × Code L) {j : Fin m} (hj : j ∈ members A i p) :
    p.1 = dir i j ∧ lower A p.1 i (rep A p.1 i p.2) = lower A p.1 i j := by sorry

theorem bucket_sum (i : Fin m) (s : ℝ) (p : Bool × Code L) :
    evaluate A i s p = ∑ j ∈ members A i p, logarithm A i s j := by sorry

theorem grouped (i : Fin m) (s : ℝ) :
    (∑ p, (evaluate A i s p - evaluate A i 0 p)) = logSum A i s := by sorry

theorem degree_bound {k a : ℕ} (hk : k ∈ range (degree L)) (ha : a ∈ range (k+2)) :
    a ≤ degree L := by sorry

theorem unit_bound (i : Fin m) (p : Bool × Code L) {a : ℕ} (ha : a ≤ degree L) :
    |unit A i p a| ≤ size L^(degree L+1) := by sorry

end FourierSchur.CFourLog

end
end

-- C Build Blank Band
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Packing consecutive independent lists in a single tridiagonal
system. The two outer coefficients of each list are set to zero. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CBuildBlank
open Interpolation CFourRoute Matrix Finset
variable {m n : ℕ}

open COneLaw CTwoSystem
variable {ι : Type} (s : Lists m n)

abbrev Bands (ι : Type) := ∀ b, Band (s.len b) ι

def cut (J : Finset (Fin m)) (b : Fin s.count) :=
  univ.filter (fun i : Fin (s.len b) => s.ix ⟨b,i⟩ ∈ J)

theorem cut_mem (J : Finset (Fin m)) (b : Fin s.count) (i : Fin (s.len b)) :
    i ∈ cut s J b ↔ s.ix ⟨b,i⟩ ∈ J := by sorry

theorem cut_interval {J : Finset (Fin m)} (hJ : Interval J) (b : Fin s.count) :
    Interval (cut s J b) := by sorry

theorem cut_univ (b : Fin s.count) : cut s univ b = univ := by sorry

theorem cut_Ici (b : Fin s.count) (i : Fin (s.len b)) :
    cut s (Ici (s.ix ⟨b,i⟩)) b = Ici i := by sorry

variable (A : Bands s ι)

def fuse : Band m ι where
  diag i := (A (s.ix.symm i).1).diag (s.ix.symm i).2
  lo i := if (s.ix.symm i).2.val = 0 then 0 else (A (s.ix.symm i).1).lo (s.ix.symm i).2
  hi i := if (s.ix.symm i).2.val+1 = s.len (s.ix.symm i).1 then 0
    else (A (s.ix.symm i).1).hi (s.ix.symm i).2

theorem fuse_diag (b : Fin s.count) (i : Fin (s.len b)) (h : Option Bool) :
    (fuse s A).diag (s.ix ⟨b,i⟩) h = (A b).diag i h := by sorry

theorem fuse_lo (b : Fin s.count) (i : Fin (s.len b)) :
    (fuse s A).lo (s.ix ⟨b,i⟩) = if i.val = 0 then 0 else (A b).lo i := by sorry

theorem fuse_hi (b : Fin s.count) (i : Fin (s.len b)) :
    (fuse s A).hi (s.ix ⟨b,i⟩) = if i.val+1 = s.len b then 0 else (A b).hi i := by sorry

theorem entry_same (p : Bits m) (U : Finset (Fin m)) (b : Fin s.count) (i j : Fin (s.len b)) :
    entry (fuse s A) p U (s.ix ⟨b,i⟩) (s.ix ⟨b,j⟩) =
      entry (A b) (s.read p b) (cut s U b) i j := by sorry

theorem entry_diff (p : Bits m) (U : Finset (Fin m)) {b c : Fin s.count} (h : b ≠ c)
    (i : Fin (s.len b)) (j : Fin (s.len c)) :
    entry (fuse s A) p U (s.ix ⟨b,i⟩) (s.ix ⟨c,j⟩) = 0 := by sorry

end FourierSchur.CBuildBlank

end
end

-- C Four Transfer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.4. Injection, transport, and local evaluation of the dyadic interpolation system.
All matrices retain the original site coordinates on restriction. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CFourTransfer
open Interpolation CFourKernel CFourPrincipal CFourPolynomial CFourNumeric Matrix Finset
open CFourCoeff CFourSlots CFourRoute CFourBlocks CFourSystem
variable {m L : ℕ}

abbrev Memory (J : Finset (Fin m)) (L : ℕ) := State J (Code L × Deg L)

variable (A : Sites m L) (J : Finset (Fin m))

def inject : Matrix (Memory J L) J ℝ :=
  of fun t j => if t.1 = j ∧ t.2.2.1 = none then power A t.2.1 j.val t.2.2.2 else 0

def direct : Matrix (Out J) J ℝ :=
  of fun i j => if j = i.1 then CFourCoeff.diagonal A i.1.val i.2 else 0

def read (i : Fin m) (c b : Bool) (s : Code L) (a : Deg L) : ℝ :=
  let j := rep A b i s
  if rank b j < rank b i then coeff A i c b j a else 0

def collect : Matrix (Out J) (Memory J L) ℝ :=
  of fun i t => if i.1 = t.1 then read A i.1.val i.2 t.2.1 t.2.2.1 t.2.2.2 else 0

theorem read_own (i : Fin m) (c b : Bool) (a : Deg L) :
    read A i c b none a = 0 := by sorry

theorem read_previous (i : Fin m) (c b : Bool) {j : Fin m}
    (h : rank b j < rank b i) (a : Deg L) :
    read A i c b (slot A b i j) a = coeff A i c b j a := by sorry

theorem transported (i j : J) (b : Bool) (s : Code L) (a : Deg L) :
    (P (plan A (Deg L)) J * inject A J) (i,b,s,a) j =
      if rank b j.val ≤ rank b i.val ∧ s = slot A b i.val j.val
      then power A b j.val a else 0 := by sorry

theorem contribution (i : J) (c : Bool) (j : J) (b : Bool) :
    (∑ s : Code L, ∑ a : Deg L, collect A J (i,c) (i,b,s,a) *
      (P (plan A (Deg L)) J * inject A J) (i,b,s,a) j) =
      if rank b j.val < rank b i.val then
        ∑ a, coeff A i.val c b j.val a * power A b j.val a else 0 := by sorry

theorem shortened (i : J) (c : Bool) (j : J) :
    (collect A J * P (plan A (Deg L)) J * inject A J) (i,c) j =
      if j = i then 0 else
        ∑ a, coeff A i.val c (dir i.val j.val) j.val a * power A (dir i.val j.val) j.val a := by sorry

theorem response : direct A J + collect A J * P (plan A (Deg L)) J * inject A J =
    rowsOn J (rounded A) := by sorry

end FourierSchur.CFourTransfer

end
end

-- C Two Stability
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Backward error of the two rounded sweeps

A receiving diagonal block incurs at most two entrywise perturbations.
The operator norm here is the maximum absolute row sum. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.Operator Ring
namespace FourierSchur.CTwoStability
open CTwoSystem CFourPrincipal Interpolation Matrix
variable {m L : ℕ} {ι : Type} [Fintype ι]

structure Size (m : ℕ) (ι : Type) [Fintype ι] (L : ℕ) : Prop where
  pos : 0 < L
  card : ((m * Fintype.card ι : ℕ) : ℝ) ≤ scale L

theorem scale_ge (hL : 0 < L) : 2 ≤ scale L := by sorry

theorem precision_ge (L : ℕ) : scale L ^ 13 ≤ (2:ℝ) ^ precision L := by sorry

theorem card_interval (hs : Size m ι L) (J : Finset (Fin m)) :
    (Fintype.card (J × ι) : ℝ) ≤ scale L := by sorry

theorem card_lanes (hs : Size m ι L) (i : Fin m) :
    (Fintype.card ι : ℝ) ≤ scale L := by sorry

theorem perturb_budget (hL : 0 < L) :
    scale L * (2 * ((2:ℝ)^precision L)⁻¹) ≤ 2/(scale L ^ 2)^6 := by sorry

variable [DecidableEq ι]

def adjust (J : Finset (Fin m)) (E : Fin m → Block ι) : Matrix (J × ι) (J × ι) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then E i.1.val i.2 j.2 else 0

def Small (L : ℕ) (E : Fin m → Block ι) (J : Finset (Fin m)) : Prop :=
  ∀ i ∈ J, ∀ a b, |E i a b| ≤ 2*((2:ℝ)^precision L)⁻¹

def perturbed (A : Band m ι) (p : Fin m → Bool) (U J : Finset (Fin m))
    (E : Fin m → Block ι) : Matrix (J × ι) (J × ι) ℝ :=
  full A p U J + adjust J E

theorem invertible {A : Band m ι} (h : Stable A L) (hs : Size m ι L) (p : Fin m → Bool)
    (U J : Finset (Fin m)) (hJ : CFourRoute.Interval J) {E : Fin m → Block ι} (he : Small L E J) :
    let H := perturbed A p U J E
    IsUnit H.det ∧ (∀ i j, |H⁻¹ i j| ≤ 2*(scale L)^2) ∧
    ∀ i j, |H⁻¹ i j - (full A p U J)⁻¹ i j| ≤ 4/((scale L)^2)^4 := by sorry

theorem product_bound (hs : Size m ι L) (i : Fin m) {A P B : Block ι}
    (ha : ∀ u v, |A u v| ≤ scale L)
    (hp : ∀ u v, |P u v| ≤ 2*(scale L)^2)
    (hb : ∀ u v, |B u v| ≤ scale L) (u v : ι) :
    |(A * P * B) u v| ≤ (2:ℝ)^precision L := by sorry

end FourierSchur.CTwoStability

end
end
