import Mathlib.Tactic.Module
import Reference.Arithmetic.FisherSampling
import Reference.Foundations.CircuitModel
import Reference.Synthesis.DenseLibrary
import Reference.ExteriorPowers.MomentEstimates
import Reference.CircuitPrimitives.CountPhase
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.Foundations.FreeWords
import Reference.Fourier.CosetCircuits
import Reference.Discretization.GridGroverInput
import Reference.Uniformity.GeneratedCircuits
import Reference.Interactions.TwoGroupCoupling
import Reference.Synthesis.EffectiveLibrary
import Reference.CircuitPrimitives.ShearGatesDigits
import Reference.Uniformity.ReversibleEvaluation
import Reference.CircuitPrimitives.TwistFlatChart
import Reference.Arithmetic.ModularOperations
import Mathlib.Algebra.Order.Group.MinMax
import Reference.Interactions.CommutatorIdentity
import Reference.CircuitPrimitives.DyadicFlag
import Mathlib.Algebra.Polynomial.Eval.Defs

-- Small Amplify
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix A.7. Oblivious amplification for one induction step

The two reflection identities hold on the input and output subspaces.
No reflection about an unknown input vector is used. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.SmallAmplify
open Model Real GridAmplification
variable {n : ℕ}

def step (U S D : UnitaryOn n) := (S.trans U.symm).trans (D.trans U)

theorem sin_next (a θ : ℝ) :
    sin (a+θ) = 2*cos a*sin θ + sin (a-θ) := by sorry

theorem cos_next (a θ : ℝ) :
    cos (a+θ) = cos (a-θ) - 2*sin a*sin θ := by sorry

/-- The unnormalized two-vector recurrence avoids division by sin θ. -/
theorem evolve (U S D : UnitaryOn n) (x y : Space n) (θ : ℝ)
    (hs : S (U x) = U x - (2*(sin θ:ℂ)) • y)
    (hy : S y = -y)
    (hd : D x = x)
    (hx : D (U.symm y) = (2*(sin θ:ℂ)) • x - U.symm y)
    (a : ℝ) :
    step U S D ((cos a:ℂ) • U x + (sin (a-θ):ℂ) • y) =
      (cos (a+θ+θ):ℂ) • U x + (sin (a+θ):ℂ) • y := by sorry

theorem iterate (U S D : UnitaryOn n) (x y : Space n) (θ : ℝ)
    (hs : S (U x) = U x - (2*(sin θ:ℂ)) • y)
    (hy : S y = -y)
    (hd : D x = x)
    (hx : D (U.symm y) = (2*(sin θ:ℂ)) • x - U.symm y)
    (k : ℕ) :
    (cos θ:ℂ) • (step U S D)^[k] (U x) =
      (cos ((2*k+1)*θ):ℂ) • U x + (sin ((2*k+1)*θ-θ):ℂ) • y := by sorry

theorem exact (U S D : UnitaryOn n) (x y : Space n) {p : ℕ} (hp : 1 ≤ p)
    (hs : S (U x) = U x - (2*(sin (angle p):ℂ)) • y)
    (hy : S y = -y) (hd : D x = x)
    (hx : D (U.symm y) = (2*(sin (angle p):ℂ)) • x - U.symm y) :
    (step U S D)^[p] (U x) = y := by sorry

def program (A S D : Circuit n) : ℕ → Circuit n
  | 0 => A
  | k+1 => program A S D k ++ S ++ dagger A ++ D ++ A

theorem cost (A S D : Circuit n) (k : ℕ) :
    (program A S D k).length = (2*k+1)*A.length + k*(S.length+D.length) := by sorry

theorem run_program (A S D : Circuit n) (x : Space n) (k : ℕ) :
    run (program A S D k) x = (step (run A) (run S) (run D))^[k] (run A x) := by sorry

theorem control (k : ℕ) (hk : 1 ≤ k) :
    let p := ⌈Real.sqrt k⌉₊
    1 ≤ p ∧ (p:ℝ) ≤ 2 * Real.sqrt k ∧
      sin (angle p) * Real.sqrt k ∈ Set.Icc (0:ℝ) 1 := by sorry

end FourierSchur.SmallAmplify

end
end

-- Query Precision Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact one-bit phase at a signed, retained fixed-point time -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryPrecision
open Model BitCircuit Control Finset ElementaryFixed
variable {n p : ℕ}

def signIndex (p : ℕ) : Fin (2*p+4) := ⟨2*p+4-1,by omega⟩

def bitValue (p : ℕ) (i : Fin (2*p+4)) : ℝ :=
  (2*(2:ℝ)^i.val/2^p - if i = signIndex p then 2*2^(2*p+4)/2^p else 0)/2

theorem val_bits (u : W p) :
    (∑ i : Fin (2*p+4), if code u i then bitValue p i else 0) = val u := by sorry

theorem phase_circuit (p : ℕ) (e : Layout n 1 (2*p+4)) (f : Bits 1 → ℝ) :
    ∃ c : Circuit n, c.length = 2*p+4 ∧
      ∀ (ψ : Space n) (u : W p) (b : Bits 1), split e (run c ψ) (code u) b =
        Complex.exp (((f b * val u : ℝ):ℂ) * Complex.I) * split e ψ (code u) b := by sorry

theorem phase_error (p : ℕ) {x : ℝ} (hx : |x| ≤ 1) (a : ℝ) :
    ‖Complex.exp (((a * time p x : ℝ):ℂ) * Complex.I) -
      Complex.exp (((a * x : ℝ):ℂ) * Complex.I)‖ ≤ |a| * ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.QueryPrecision

end
end

-- C One Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. Shared Boolean logic for each branch. A single scratch area serves
both the offline circuit and all subsequent updates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneMachine
open Model NandCompiler BitCircuit RoutingCircuit COneFlow COneAddress

variable {X I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m L s t : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}
  (p : Plan input out s t B S) (a : ℕ)

theorem causal_state (x : X) (z z' : Bits m) (k : ℕ) (hk : k ≤ m)
    (h : ∀ j : Fin m, j.val < k → z j = z' j) : p.state x z k = p.state x z' k := by sorry

include p in
theorem causal_out (x : X) (z z' : Bits m) (i : Fin m)
    (h : ∀ j : Fin m, j < i → z j = z' j) : out x z i = out x z' i := by sorry

abbrev Aux (_ : Plan input out s t B S) (r : ℕ) :=
  Fin (width B) ⊕ ((Fin (m+1) × Fin (width S)) ⊕
     (Fin (width (Prob L)) ⊕ (Fin (16*(s+t)) ⊕ Fin r)))

abbrev Addr (q : Plan input out s t B S) (r : ℕ) :=
  (Fin (width I) ⊕ Fin m) ⊕ Aux q r

abbrev scratch (q : Plan input out s t B S) (r : ℕ) := Fintype.card (Aux q r)

theorem scratch_eq :
    scratch p a = width B + ((m+1)*width S + (width (Prob L) + (16*(s+t)+a))) := by sorry

def layout : Addr p a ≃ Fin (width I + m + scratch p a) :=
  (finSumFinEquiv.sumCongr (Fintype.equivFin _)).trans finSumFinEquiv

def src (i : Fin (width I)) : Addr p a := .inl (.inl i)
def dst (i : Fin m) : Addr p a := .inl (.inr i)
def shared (i : Fin (width B)) : Addr p a := .inr (.inl i)
def hist (k : Fin (m+1)) (i : Fin (width S)) : Addr p a := .inr (.inr (.inl (k,i)))
def pr (i : Fin (width (Prob L))) : Addr p a := .inr (.inr (.inr (.inl i)))
def work (i : Fin (16*(s+t))) : Addr p a := .inr (.inr (.inr (.inr (.inl i))))
def aux (i : Fin a) : Addr p a := .inr (.inr (.inr (.inr (.inr i))))

def blank (x : X) (z : Bits m) : Addr p a → Bool
  | .inl (.inl i) => code (input x) i
  | .inl (.inr i) => z i
  | .inr _ => false

def tape (x : X) (z : Bits m) (k : ℕ) (v : Bits (width (Prob L))) : Addr p a → Bool
  | .inl (.inl i) => code (input x) i
  | .inl (.inr i) => z i
  | .inr (.inl i) => code (p.base x) i
  | .inr (.inr (.inl (j,i))) => if j.val ≤ k then code (p.state x z j.val) i else false
  | .inr (.inr (.inr (.inl i))) => v i
  | .inr (.inr (.inr (.inr _))) => false

def stage (x : X) (z : Bits m) (k : ℕ) := tape p a x z k (zeros _)
def mark (x : X) (z : Bits m) (i : Fin m) := tape p a x z i.val (code (out x z i))

theorem blank_eq (x : X) (z : Bits m) :
    view (layout p a) (blank p a x z) = join (join (code (input x)) z) (zeros (scratch p a)) := by sorry

theorem read_hist (x : X) (z : Bits m) (j : Fin (m+1)) :
    stage p a x z j.val ∘ hist p a j = code (p.state x z j.val) := by sorry

theorem work_inj : Function.Injective (work p a) := by sorry

theorem hist_inj (j : Fin (m+1)) : Function.Injective (hist p a j) := by sorry

theorem start :
    ∃ c : Circuit (width I + m + scratch p a), c.length ≤ 192*s+width B+width S ∧
      ∀ x z, run c (ket (view (layout p a) (blank p a x z))) =
        ket (view (layout p a) (stage p a x z 0)) := by sorry

theorem advance (i : Fin m) :
    ∃ c : Circuit (width I + m + scratch p a), c.length ≤ 192*t+width S ∧
      ∀ x z, run c (ket (view (layout p a) (stage p a x z i.val))) =
        ket (view (layout p a) (stage p a x z (i.val+1))) := by sorry

theorem evaluate (i : Fin m) :
    ∃ c : Circuit (width I + m + scratch p a), c.length ≤ 192*t+width (Prob L) ∧
      ∀ x z, run c (ket (view (layout p a) (stage p a x z i.val))) =
        ket (view (layout p a) (mark p a x z i)) := by sorry

end FourierSchur.COneMachine

end
end

-- Count Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. Supplying and removing a vacuum for the three shears. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountVacuum
open Model Control MPSControl GridFlagAux
open OccupationSigned
open ExactThree (ket zeroBits)

variable {n k a b : ℕ}

def tensor (v : Space n) (w : Space k) := loaded (fun _ => v) w

theorem at_pack (v : Space n) (w : Space k) (x : Bits n) (y : Bits k) :
    tensor v w (pack (flat n k) y x) = v x * w y := by sorry

theorem vacuum_norm (v : Space n) (w z : Space k) :
    ‖tensor v w - tensor v z‖ = ‖v‖ * ‖w-z‖ := by sorry

theorem supply (v : Space n) (c : Circuit k) :
    run (CountErase.high n c) (clean n k v) = tensor v (run c (ket (zeroBits k))) := by sorry

theorem signed_norm (q u : ℕ) (hq : 0 < q) : ‖signedState q u‖ ≤ 1 := by sorry

theorem pad_block (v : Space n) (a b : ℕ) (y : Bits b) :
    split (promote (flat n (a+b)) (flat a b)) (clean n (a+b) v) y =
      if y = zeroBits b then clean n a v else 0 := by sorry

theorem transfer (U : UnitaryOn (n+k)) (v : Space n) (w : Space k)
    (hv : ‖v‖ ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) {δ ε : ℝ}
    (h : ‖U (tensor v w) - z • tensor v w‖ ≤ δ)
    (c : Circuit k) (hc : ‖run c (ket (zeroBits k)) - w‖ ≤ ε) :
    ‖U (run (CountErase.high n c) (clean n k v)) -
      z • run (CountErase.high n c) (clean n k v)‖ ≤ ε + δ + ε := by sorry

end FourierSchur.CountVacuum

end
end

-- Grid Polynomial Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma G.3. The two comparison polynomials have coefficients in A_L

The endpoint jets already belong to the image of the graded word algebra.
The geometric inverse uses only finite sums and products in this subalgebra.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Pulse PowerSeries DuhamelPower
variable {ι : Type*} {L k N D H c : ℕ} {ν ρ K C₀ M z : ℝ}
variable {E : ℕ → Field ι} {S : Seed ι} {U : ℝ → Series ι}

def WordCoeffs (a : PowerSeries (Jet ι L)) : Prop :=
  ∀ j, coeff j a ∈ words ι L

theorem wordCoeffs_one : WordCoeffs (1 : PowerSeries (Jet ι L)) := by sorry

variable {a b : PowerSeries (Jet ι L)}

theorem WordCoeffs.add (ha : WordCoeffs a) (hb : WordCoeffs b) : WordCoeffs (a+b) := by sorry

theorem WordCoeffs.sub (ha : WordCoeffs a) (hb : WordCoeffs b) : WordCoeffs (a-b) := by sorry

theorem WordCoeffs.mul (ha : WordCoeffs a) (hb : WordCoeffs b) : WordCoeffs (a*b) := by sorry

theorem WordCoeffs.pow (ha : WordCoeffs a) (n : ℕ) : WordCoeffs (a^n) := by sorry

theorem WordCoeffs.geometric (ha : WordCoeffs a) : WordCoeffs (geometric L a) := by sorry

/-- The two inverse polynomials, their pointwise bounds on the entire disk,
and the approximation to the actual ordered grid product at each node. -/
def WordConclusion (L k : ℕ) (ν z ρ K C₀ : ℝ) (S : Seed ι) (U : Series ι) : Prop :=
  ∃ (D : ℕ) (Q Q' : PowerSeries (Jet ι L)),
    Bounded D Q ∧ Bounded D Q' ∧ Q' * Q = 1 ∧ Q * Q' = 1 ∧
    FreeWords.eval D 0 Q = cut L U ∧
    (∀ w : ℂ, ‖w‖ ≤ ρ →
      FreeWords.eval D w Q' * FreeWords.eval D w Q = 1 ∧
      FreeWords.eval D w Q * FreeWords.eval D w Q' = 1 ∧
      jetMass ρ (FreeWords.eval D w Q) ≤ 3 ∧ jetMass ρ (FreeWords.eval D w Q') ≤ 3) ∧
    (∀ i < 2*L-1, jetMass ρ
      ((↑(gridUnit k z (table S L k ν z 1) (table S L k ν z 0) i) : Jet ι L) -
        FreeWords.eval D (sampled L z i) Q) ≤ 16 * localError L K C₀ z) ∧
    ∀ j, coeff j Q ∈ words ι L ∧ coeff j Q' ∈ words ι L

theorem Ready.words_conclusion {hρ : 0 < ρ}
    (h : Ready hρ N L k ν z K C₀ M E S U a b)
    (hp : ∀ j, coeff j a ∈ words ι L ∧ coeff j b ∈ words ι L) (hL : 4 ≤ L)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hz : 0 < z) (hz' : z ≤ 1) (hzρ : z ≤ ρ)
    (hM : 0 ≤ M) (hs : ρ*M ≤ 1/8) (hsmall : localError L K C₀ z ≤ 1/4) :
    WordConclusion L k ν z ρ K C₀ S (U 1) := by sorry

theorem Ready.words_threshold {hρ : 0 < ((L:ℝ)^D)⁻¹}
    (h : Ready hρ N L k ν ((L:ℝ)^H)⁻¹ K C₀ M E S U a b)
    (hp : ∀ j, coeff j a ∈ words ι L ∧ coeff j b ∈ words ι L)
    (hL : 4 ≤ L) (hD : D+5 ≤ H) (hc : c+13 ≤ H)
    (hk : k = 1 ∨ (k = 4 ∧ ν = 0)) (hν : 0 ≤ ν)
    (hK : 0 ≤ K) (hC : 0 ≤ C₀) (hm : 4*Real.exp (4*K)*C₀ ≤ (L:ℝ)^(c*L))
    (hM : 0 ≤ M) (hs : ((L:ℝ)^D)⁻¹*M ≤ 1/8) :
    WordConclusion L k ν ((L:ℝ)^H)⁻¹ ((L:ℝ)^D)⁻¹ K C₀ S (U 1) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Recursion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Construction of the grid expansion by positive word degree

The recursion terminates in L steps. Each newly constructed coefficient
uses only coefficients of strictly lower degree since the zero-degree
term of the forcing series vanishes.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.GridSymbol

open FreeWords GridPrimitive Finset

variable {ι : Type} {A E : ℕ → Field ι} {L k n : ℕ} {B M ν r : ℝ}

theorem one_expansion (N : ℕ) (B r : ℝ) (hb : 0 ≤ B) :
    Expansion N B r 0 False 1 (1 : Field ι) := by sorry

structure SeedBounds (L : ℕ) (B : ℝ) (A : ℕ → Field ι) : Prop where
  constant : A 0 = 0
  estimate : ∀ n, 0 < n → n ≤ L → Bound (4*L) B n True (B^n) (A n)

def source (A E : ℕ → Field ι) (n : ℕ) : Field ι :=
  ∑ p ∈ antidiagonal n, A p.1 * E p.2

theorem source_ext {E' : ℕ → Field ι} (hA : A 0 = 0) (h : ∀ i < n, E i = E' i) :
    source A E n = source A E' n := by sorry

theorem source_bound (h : Params L k ν B r) (ha : SeedBounds L B A)
    (hm : B ≤ M) (hn : n ≤ L) (h0 : E 0 = 1)
    (he : ∀ i, 0 < i → i < n → Expansion (4*L) B r i True (M^i) (E i)) :
    Expansion (4*L) B r n True (((L:ℝ)+1) * ((↑(4*L:ℕ)+1) * B * M^(n-1))) (source A E n) := by sorry

structure Constructed (N L k : ℕ) (ν B r M : ℝ) (A E : ℕ → Field ι) : Prop where
  initial : E 0 = 1
  estimate : ∀ i, 0 < i → i ≤ N → Expansion (4*L) B r i True (M^i) (E i)
  ode : ∀ i ≤ N, tangent ν (E i) (source A E i)
  shift : ∀ i ≤ N, Step k L ν r (M^i) (source A E i) (E i)

theorem construct (h : Params L k ν B r) (ha : SeedBounds L B A)
    (hm : B ≤ M) (hm' : 48*((L:ℝ)+1)*(↑(4*L:ℕ)+1)*B ≤ M) (hn : n ≤ L) :
    ∃ E, Constructed n L k ν B r M A E := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Symbol Local
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Local estimates for the actual seed table of Algorithm G.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.GridSymbol
open FreeWords Pulse GridPrimitive Finset
variable {ι : Type} {L k : ℕ} {B ν ρ M z r : ℝ} {E A : ℕ → Field ι} {S : Seed ι}

theorem seed_mass (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8) (h₀ : A 0 = 0)
    (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    {t w : ℝ} (ht : t ≤ 1) (θ : ℝ) (hw : 0 < w) (hw' : w ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    let _ := jetNormedRing ι L hρ
    ‖1 + (x:ℂ) • total L A t θ w‖ ≤ 1 + 2*x := by sorry

theorem localized (hL : 4 ≤ L) (_hk : 0 < k) (hν : 0 ≤ ν)
    (hz : 0 < z) (hzr : z ≤ r) (_hr : r ≤ 1)
    (hρ : 0 < ρ) (hM : 1 ≤ M) (hs : ρ*M ≤ 1/8)
    (h₀ : E 0 = 1) (hA₀ : A 0 = 0)
    (hE : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (E n))
    (hA : ∀ n, 0 < n → n ≤ L → Expansion (4*L) B r n True (M^n) (A n))
    (hseed : ∀ (t θ w : ℝ), (↑(Pulse.run (pulseUnit L) (S t θ (a ν+w) w)) : Jet ι L) =
      1 + ((w^k*(a ν+w):ℝ):ℂ) • total L A t θ w)
    (hlocal : ∀ n ≤ L, ∀ t θ w : ℝ, 0 < w → w ≤ r → t+w^k*(a ν+w) ≤ 1 →
      mass (E n (t+w^k*(a ν+w)) (θ+w^k*b ν) w - E n t θ w -
        ((w^k*(a ν+w):ℝ):ℂ) • ((∑ p ∈ antidiagonal n, A p.1 * E p.2) t θ w)) ≤
        M^n * (w/r)^(2*L)) :
    Localized hρ L k ν z 2 (2*(r⁻¹)^(2*L)) E S := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed Bound
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Derivative and Fourier cost of each marked monomial -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords
variable {ι : Type*} {N n : ℕ} {B C K G a : ℝ}

theorem bound_power (N : ℕ) (hB : 0 ≤ B) (j : ℕ) (P : Poly ι) (hP : mass P ≤ 1) :
    Bound N B 0 False 1 (fun _ _ w => w^j • P) := by sorry

theorem bound_letter (N : ℕ) (hB : 0 ≤ B) (i : ι) :
    Bound N B 0 False 1 (fun _ _ _ => letter i) := by sorry

theorem bound_scale (ι : Type*) (N : ℕ) (hB : 0 ≤ B) (ha : |a| ≤ 1) :
    Bound N B 0 False 2 (fun _ _ w => ((a:ℂ)+w) • (1 : Poly ι)) := by sorry

def markedCost (N : ℕ) (G C : ℝ) := ((N:ℝ)+1)*(((N:ℝ)+1)*G*C)*1
def leafCost (N : ℕ) (G C : ℝ) := ((N:ℝ)+1)*2*markedCost N G C

theorem costs (N : ℕ) (hg : 1 ≤ G) (hc : 1 ≤ C) :
    1 ≤ markedCost N G C ∧ markedCost N G C ≤ leafCost N G C := by sorry

variable (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)

def factor (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (t θ : ℝ) (i : ι) : ℂ := ↑(g t*c i t θ)

theorem bound_marked (hB : 0 ≤ B)
    (hg : Bound N B 0 True G (fun t _ _ => (g t:ℂ) • (1:Poly ι)))
    (hc : ∀ i, Bound N B 1 False C (fun t θ _ => (c i t θ:ℂ) • (1:Poly ι))) (i : ι) :
    Bound N B 1 True (markedCost N G C) (fun t θ _ => factor g c t θ i • letter i) := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Quartic Form
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.1. Homogeneous Lie form of the quartic target -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSymbol
open GridSeed Pulse FreeWords
universe u
variable {ι R : Type*} [Ring R] [Algebra ℂ R] {L p : ℕ}

def treeEval (X : ι → R) : Pulse.Tree ι → R
  | .letter i => X i
  | .fork a b => bracket (treeEval X a) (treeEval X b)

def quarticEval (l : List (ℝ × Pulse.Tree ι)) (X : ι → R) : R :=
  (l.map fun t => (t.1:ℂ) • treeEval X t.2).sum

theorem tree_eval (t : Pulse.Tree ι) (X : ι → R) :
    (treeForm t).value X = treeEval X t := by sorry

theorem quartic_eval_letter (l : List (ℝ × Pulse.Tree ι)) :
    quarticEval l letter = quarticY l := by sorry

/-- The syntax for homogeneous Lie forms needs one generator even to represent zero.
Nonempty lists of trees supply such a generator automatically. -/
theorem quartic_form [Nonempty ι] (l : List (ℝ × Pulse.Tree ι))
    (ht : ∀ r ∈ l, leaves r.2 = 4) :
    ∃ P : LieForm ι 4, P.value letter = quarticY l ∧
      ∀ {R : Type u} [Ring R] [Algebra ℂ R] (X : ι → R), P.value X = quarticEval l X := by sorry

theorem tree_nonempty (t : Pulse.Tree ι) : Nonempty ι := by sorry

theorem quartic_form_or_nil (l : List (ℝ × Pulse.Tree ι)) (ht : ∀ r ∈ l, leaves r.2 = 4) :
    l = [] ∨ ∃ P : LieForm ι 4, P.value letter = quarticY l ∧
      ∀ {R : Type u} [Ring R] [Algebra ℂ R] (X : ι → R), P.value X = quarticEval l X := by sorry

theorem bracket_mass (a b : Poly ι) : mass (bracket a b) ≤ 2*mass a*mass b := by sorry

theorem tree_mass (t : Pulse.Tree ι) :
    mass (treeValue t) ≤ (2:ℝ)^(leaves t-1) := by sorry

theorem quartic_mass_le (l : List (ℝ × Pulse.Tree ι)) (ht : ∀ r ∈ l, leaves r.2 = 4)
    {M : ℝ} (hb : ∀ r ∈ l, |r.1| ≤ M) : mass (quarticY l) ≤ 8*l.length*M := by sorry

theorem quartic_mass (hL : 4 ≤ L) (l : List (ℝ × Pulse.Tree ι))
    (ht : ∀ r ∈ l, leaves r.2 = 4) (hl : (l.length:ℝ) ≤ (L:ℝ)^p)
    (hb : ∀ r ∈ l, |r.1| ≤ (L:ℝ)^p) : mass (quarticY l) ≤ (L:ℝ)^(2*p+2) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed Quartic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Fourth-order signed commutator seeds

A mark on the leftmost leaf multiplies each bracket by the common
factor exactly once. At a zero factor the whole word cancels, including
all pulses from unmarked leaves.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.GridSeed

open Pulse FreeWords DuhamelSeries DuhamelPower DuhamelJet PowerSeries

variable {ι : Type*}

theorem quartic_cons (r : ℝ × Pulse.Tree ι) (l : List (ℝ × Pulse.Tree ι)) :
    quartic (r::l) = compile (paint r.2 true) r.1 1 ++ quartic l := by sorry

theorem realize_paint (p : Pulse.Tree ι) (mark : Bool) (c x w : ℝ) :
    realize (compile (paint p mark) c 1) (fun _ => x) w =
      compile p ((if mark then x else 1)*c) w := by sorry

theorem quartic_realize (l : List (ℝ × Pulse.Tree ι)) (g : ℝ → ℝ) (t θ x w : ℝ) :
    realize (quartic l) (fun _ => x*g t*1) w = bracketSeed g l t θ x w := by sorry

theorem unit_zero (i : ι) : unit i 0 = 1 := by sorry

theorem compile_erase (p : Pulse.Tree ι) (w : ℝ) : run unit (compile p 0 w) = 1 := by sorry

theorem quartic_erase (l : List (ℝ × Pulse.Tree ι)) :
    series (realize (quartic l) (fun _ => 0) 1).reverse = 1 := by sorry

theorem compile_lead (p : Pulse.Tree ι) (c : ℝ) :
    Lead (↑(run unit (compile p c 1)) : Series ι) (leaves p) ((c:ℂ) • treeValue p) := by sorry

theorem paint_leaves (p : Pulse.Tree ι) (m : Bool) : leaves (paint p m) = leaves p := by sorry

theorem paint_value (p : Pulse.Tree ι) (m : Bool) (x : ℝ) :
    subst (fun _ => x) (treeValue (paint p m)) =
      ((if m then x else 1 : ℝ):ℂ) • treeValue p := by sorry

theorem quartic_lead (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4) :
    ∃ P, Lead (series (quartic l).reverse) 4 P ∧
      ∀ x : ℝ, subst (fun _ => x) P = (x:ℂ) • quarticY l := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Seed Amplitude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Polynomial seed amplitude after removing x w^k -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower PowerSeries

variable {ι : Type*} {k : ℕ}

def specialize (A : PowerSeries (GridSymbol.Field ι)) (t θ : ℝ) (w : ℂ) : Series ι :=
  PowerSeries.mk fun n => coeff n A t θ w

def profile (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (t θ : ℝ) (i : ι) : ℂ :=
  ((g t * c i t θ : ℝ) : ℂ)

def amplitude (k : ℕ) (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (v : Word (Tag ι)) :
    PowerSeries (GridSymbol.Field ι) :=
  PowerSeries.mk fun n => if n < k then 0 else
    fun t θ w => w^(n-k) • reduced (profile g c t θ) (a+w) (coeff n (series v.reverse))

variable (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ) (v : Word (Tag ι))
  {P : Poly (Tag ι)}

theorem amplitude_positive (hk : 0 < k) : coeff 0 (amplitude k a g c v) = 0 := by sorry

theorem amplitude_flat (t θ : ℝ) (w : ℂ) (ht : g t = 0) :
    specialize (amplitude k a g c v) t θ w = 0 := by sorry

theorem erase_high (hk : 0 < k)
    (hv : series (realize v (fun _ => 0) 1).reverse = 1)
    {n : ℕ} (hn : k ≤ n) (x t θ : ℝ) :
    (x:ℂ) • reduced (profile g c t θ) x (coeff n (series v.reverse)) =
      subst (fun i => x*g t*c i t θ) (coeff n (series v.reverse)) := by sorry

theorem expansion (hk : 0 < k) (hp : Lead (series v.reverse) k P)
    (hv : series (realize v (fun _ => 0) 1).reverse = 1) (t θ w : ℝ) :
    series (realize v (fun i => (a+w)*g t*c i t θ) w).reverse =
      1 + (((a+w)*w^k : ℝ):ℂ) • specialize (amplitude k a g c v) t θ w := by sorry

theorem expansion_cut (hk : 0 < k) (hp : Lead (series v.reverse) k P)
    (hv : series (realize v (fun _ => 0) 1).reverse = 1) (L : ℕ) (t θ w : ℝ) :
    (↑(run (pulseUnit L) (realize v (fun i => (a+w)*g t*c i t θ) w)) : Jet ι L) =
      1 + (((a+w)*w^k : ℝ):ℂ) • cut L (specialize (amplitude k a g c v) t θ w) := by sorry

theorem constant (hk : 0 < k) (hp : Lead (series v.reverse) k P) (ha : 0 < a)
    (hv : series (realize v (fun _ => 0) 1).reverse = 1) (t θ : ℝ) (y : Poly ι)
    (hy : subst (fun i => a*g t*c i t θ) P = (a:ℂ) • y) :
    specialize (amplitude k a g c v) t θ 0 = C y * X^k := by sorry

end FourierSchur.GridSeed

end
end

-- Count Scalar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Scalar specialization of the three modular shears. The second
coordinate is in the vacuum and the first has occupation u. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountScalar

open FiniteShears ShearCells ShearTranslation Shears ShearGatesNumbers CountCells
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate

abbrev I := Fin 1 × Fin 1
abbrev Level := Signals (Fin 1) → ℕ

def point (u : ℕ) : Level := Sum.elim (fun _ => u) (fun _ => 0)
def op (z : ℂ) : Mat 1 := z • (1 : Mat 1)
def support (u : ℕ) : Finset Level := {point u}

theorem op_apply (z : ℂ) (i j : Fin 1) : op z i j = z := by sorry

theorem unitary {z : ℂ} (hz : ‖z‖ = 1) : op z ∈ unitaryGroup (Fin 1) ℂ := by sorry

theorem input_eq (u : ℕ) :
    input (support u) (fun _ => 1) =
      (fun p => array (fun _ => u) p.1 * array (fun _ => 0) p.2) := by sorry

theorem rotate {z : ℂ} (hz : ‖z‖ = 1) (u : ℕ) :
    ideal (op z) (support u) (fun _ => 1) =
      fun p => z^u * input (support u) (fun _ => 1) p := by sorry

variable {N : ℕ} [NeZero N]

def pair (u : ℕ) (k : Code N I × Code N I) :=
  one u (k.1 (0,0)) * one 0 (k.2 (0,0))

theorem pair_eq (u : ℕ) (k : Code N I × Code N I) :
    amplitude k (input (support u) (fun _ => 1)) = pair u k := by sorry

theorem target_eq {z : ℂ} (hz : ‖z‖ = 1) (u : ℕ) (k : Code N I × Code N I) :
    amplitude k (ideal (op z) (support u) (fun _ => 1)) = z^u * pair u k := by sorry

theorem estimate (hn : 4 ≤ N) (he : Even N) {z : ℂ} (hz : ‖z‖ = 1)
    {A : Mat 1} (ha : ‖A - op z‖ ≤ Grid.spacing N ^ 2) (u l : ℕ) (hu : u ≤ l) :
    ∑ k : Code N I × Code N I,
      ‖pair u ((finitePermutation N A).symm k) - z^u * pair u k‖ ^ 2 ≤
        squaredBound 1 l (Grid.spacing N) := by sorry

end FourierSchur.CountScalar

end
end

-- Shear Gates Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Boolean cost of a controlled shear

The integer matrix product, the doubled cell centers, and the rounding
offset are computed in a shared word width. The output slice is wiring.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ShearGatesCost

open BitCircuit IntegerGates ModularProduct ShearGatesWords ShearGatesDigits ShearGatesNumbers
variable {n q w p b s : ℕ}

theorem unit_mono (n s : ℕ) (h : q ≤ w) :
    unitCost n q 0 ≤ unitCost n w s := by sorry

theorem select_cost (h : b+1+q ≤ w) :
    HasCost (select (w:=w) q b) (2 + wordCost w) := by sorry

theorem slice_part {A : Type} [Encoding A] (h : b+1+q ≤ w)
    {f : A → Words n w} (hf : HasCost f 0) :
    HasCost (fun x i j => select q b (f x i j)) (unitCost n w s) := by sorry

theorem slice_cost (h : b+1+q ≤ w) :
    HasCost (slice (n:=n) (w:=w) q b) (2 * unitCost n w s) := by sorry

theorem transpose_cost (n w : ℕ) :
    HasCost (fun X : Words n w => fun i j => X j i) 0 := by sorry

theorem turned_cost (hp : 1 ≤ p) (t : Bool) :
    HasCost (fun X : Block n p => pack w (turned t (read X))) (unitCost n w s) := by sorry

theorem odd_cost (hq : 1 ≤ q) :
    HasCost (fun X : Block n q => pack w (oddTable X)) (5 * unitCost n w s) := by sorry

theorem shift_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (product (n:=n) (p:=w)) s) (t : Bool) :
    HasCost (fun z : Block n p × Block n q => shiftWords w b t z.1 z.2)
      (15 * unitCost n w s) := by sorry

abbrev Reg (n p q : ℕ) := Block n p × Block n q × Block n q

def pull (w b : ℕ) (t : Bool) (r : Reg n p q) : Reg n p q :=
  (r.1, r.2.2, r.2.1 + shiftWords w b t r.1 r.2.2)

def push (w b : ℕ) (t : Bool) (r : Reg n p q) : Reg n p q :=
  (r.1, r.2.2 - shiftWords w b t r.1 r.2.1, r.2.1)

theorem pull_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (product (n:=n) (p:=w)) s) (t : Bool) :
    HasCost (pull (n:=n) (q:=q) (p:=p) w b t) (19 * unitCost n w s) := by sorry

theorem push_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (product (n:=n) (p:=w)) s) (t : Bool) :
    HasCost (push (n:=n) (q:=q) (p:=p) w b t) (19 * unitCost n w s) := by sorry

def turn (w b : ℕ) (t : Bool) : Equiv.Perm (Reg n p q) where
  toFun := push w b t
  invFun := pull w b t
  left_inv r := by simp [push, pull]
  right_inv r := by simp [push, pull]

def execute (w b : ℕ) : Equiv.Perm (Reg n p q) :=
  ((turn w b false).trans (turn w b true)).trans (turn w b false)

theorem execute_cost (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (product (n:=n) (p:=w)) s) :
    HasCost (execute (n:=n) (q:=q) (p:=p) w b) (57 * unitCost n w s) ∧
    HasCost (execute (n:=n) (q:=q) (p:=p) w b).symm (57 * unitCost n w s) := by sorry

end FourierSchur.ShearGatesCost

end
end

-- Shear Gates Horner
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact Horner evaluation of the rounded polynomial

The low words of each integer matrix operation suffice. All coefficients
are fixed at circuit design time. No division gate is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.ShearGatesHorner

open BitCircuit ShearGatesDigits ShearGatesWords ShearGatesNumbers ShearGatesTaylor
open ModularProduct (Words product)

variable {n p w s : ℕ}

def constant (n : ℕ) (z : ℤ) : ZPair n := (z • (1 : Rank.ZMat n),0)

def timesI (X : ZPair n) : ZPair n := (-X.2,X.1)

def bitsNeeded (κ d m : ℕ) := fraction κ + d*m

def horner (κ d : ℕ) (X : ZPair n) : ℕ → ℕ → ZPair n
  | 0, _ => 0
  | m+1, j => constant n (coeff κ j * 2^(d*(m+1))) +
      zmul (timesI X) (horner κ d X m (j+1))

def precision (κ d : ℕ) := bitsNeeded κ d (depth κ)

def prepare (κ d w : ℕ) (x : Block n p) : Block n w :=
  pack w (horner κ d (read x) (depth κ) 0)

def control (κ d w : ℕ) (x : Block n p) : Mat n := decode (precision κ d) (prepare κ d w x)

theorem gauss_constant (z : ℤ) : gauss (constant n z) = (z:ℂ) • (1 : Mat n) := by sorry

theorem gauss_timesI (d : ℕ) (X : ZPair n) :
    gauss (timesI X) = (2:ℂ)^d • (Complex.I • scaled d X) := by sorry

theorem scalar (κ d m j : ℕ) :
    (↑(coeff κ j * 2^(d*(m+1))) : ℂ) =
      (2:ℂ)^bitsNeeded κ d (m+1) * factor κ j := by sorry

theorem horner_value (κ d : ℕ) (X : ZPair n) (m j : ℕ) :
    gauss (horner κ d X m j) =
      (2:ℂ)^bitsNeeded κ d m • series κ j m (Complex.I • scaled d X) := by sorry

theorem scaled_horner (κ d : ℕ) (X : ZPair n) :
    scaled (precision κ d) (horner κ d X (depth κ) 0) =
      series κ 0 (depth κ) (Complex.I • scaled d X) := by sorry

theorem timesI_cost (hp : 1 ≤ p) :
    HasCost (fun x : Block n p => pack w (timesI (read x))) (unitCost n w s) := by sorry

theorem horner_cost (hp : 1 ≤ p) (hm : HasCost (product (n:=n) (p:=w)) s)
    (κ d m j : ℕ) :
    HasCost (fun x : Block n p => pack w (horner κ d (read x) m j))
      ((1+11*m)*unitCost n w s) := by sorry

theorem prepare_cost (hp : 1 ≤ p) (hm : HasCost (product (n:=n) (p:=w)) s)
    (κ d : ℕ) : HasCost (prepare (n:=n) (p:=p) κ d w)
      ((1+11*depth κ)*unitCost n w s) := by sorry

end FourierSchur.ShearGatesHorner

end
end

-- Design Angle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 7.3. The angle estimate on actual overlapping qubit intervals -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DesignInterval
open DesignGram (e norm_e row_sum)
open scoped Classical

theorem overlap {n t ℓ : ℕ} (h : 128*t^2 ≤ 2^ℓ) : DesignGap.Overlap (U t n) n ℓ := by sorry

end FourierSchur.DesignInterval

end
end

-- Twist Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.2. Binary twist identity on arbitrary mixed words

The truncated transport has two factorizations. A common choice of cutoffs
makes each of the four edge errors vanish. After cancellation of the endpoint
frames the remaining norm is constant, so the two products coincide.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistBinary

open Set Filter Topology
open FourierSchur.TwistData FourierSchur.TwistCommute
open FourierSchur.TwistRectangle FourierSchur.TwistScale

theorem binary (A : Type*) [CStarAlgebra A] : Binary A := by sorry

open FourierSchur.HilbertConnection FourierSchur.MixedConnection FourierSchur.TwistSites

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B D : Finset S} {I J : Finset α} {h : ℝ}
  {F G H U V W T : Op (Space S α)}

/-- The regularized connections on the three blocks of mixed tensor sites. -/
theorem lemma_F_2
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hf : reassociate d A B D I h F)
    (hg : reassociate d A B D (left I J) h G) (hh : reassociate d A B D (right I J) h H)
    (hu : C d A B I J h U) (hv : C d B D I J h V)
    (hw : C d A (B ∪ D) I J h W) (ht : C d (A ∪ B) D I J h T) :
    V * W * F = (G * H) * U * T := by sorry

/-- All seven connections exist and obey the identity for every real parameter. -/
theorem lemma_F_2_exists [Nonempty α]
    (d : S → Bool) (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (I J : Finset α) (h : ℝ) :
    ∃ F G H U V W T : Op (Space S α),
      reassociate d A B D I h F ∧
      reassociate d A B D (left I J) h G ∧ reassociate d A B D (right I J) h H ∧
      C d A B I J h U ∧ C d B D I J h V ∧
      C d A (B ∪ D) I J h W ∧ C d (A ∪ B) D I J h T ∧
      V * W * F = (G * H) * U * T := by sorry

end FourierSchur.TwistBinary

end
end

-- Twist Fixed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Equation (F.5). Flatness at fixed outer endpoints
The transverse transports are defined by their separate regularized limits.
With a and r fixed, the two long-side errors vanish as the transverse cutoff
decreases to zero. This proves the intermediate identity independently of
the simultaneous choice of cutoffs used for the binary identity.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFixed

open Set Filter Topology FourierSchur.TwistData FourierSchur.TwistSignal
open FourierSchur.TwistFlow FourierSchur.TwistNear FourierSchur.TwistRectangle
open FourierSchur.TwistCommute

variable {A : Type*} [CStarAlgebra A] {X Y Z : Signal A}
  {a r : ℝ} {E F : A} {U V : ℝ → A}

theorem Transverse.cut_limit (h : Transverse X Y a E) (ha : 0 < a)
    {W : ℝ → ℝ → A}
    (hw : ∀ᶠ b in 𝓝[>] (0:ℝ), Flow (Icc b (a-b)) (across X Y a) (W b)) :
    Tendsto (fun b => cut X Y (W b) a b) (𝓝[>] 0) (𝓝 E) := by sorry

theorem Transverse.unique (h : Transverse X Y a E) (g : Transverse X Y a F) (ha : 0 < a) :
    E = F := by sorry

variable [Nontrivial A]

/-- (F.5), valid for any fundamental solutions of the two longitudinal ODEs. -/
theorem equation_F_5 (hr : Relations X Y Z) (ha : 0 < a) (har : a ≤ r)
    (hu : Flow (Ioi 0) (combine X Z).coeff U)
    (hv : Flow (Ioi 0) (combine Y Z).coeff V)
    (he : Transverse X Y a E) (hf : Transverse X Y r F) :
    seg U a r * E = F * seg V a r := by sorry

/-- A single family E(x) for all x > 0 together with both longitudinal flows. -/
theorem equation_F_5_exists (hr : Relations X Y Z) :
    ∃ E U V : ℝ → A,
      (∀ x > (0:ℝ), Transverse X Y x (E x)) ∧
      U 1 = 1 ∧ Flow (Ioi 0) (combine X Z).coeff U ∧
      V 1 = 1 ∧ Flow (Ioi 0) (combine Y Z).coeff V ∧
      ∀ a r : ℝ, 0 < a → a ≤ r → seg U a r * E a = E r * seg V a r := by sorry

end FourierSchur.TwistFixed

end
end

-- Holomorphic Infinity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma F.4. Holomorphic outgoing frame for the irregular endpoint -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicInfinity

open Set Filter Topology
open FourierSchur.ModeDecomposition
open FourierSchur.Transport (Ω)
open FourierSchur.HolomorphicResolvent FourierSchur.HolomorphicGauge
open FourierSchur.HolomorphicModes FourierSchur.HolomorphicSeries
open FourierSchur.HolomorphicBudget FourierSchur.HolomorphicStep
open FourierSchur.HolomorphicSpin (spin)

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι] {E : ι → A} {n : ι → ℤ}
variable {K : ℝ} {N B H : A}

def field (N H : A) (s : ℝ) (z : ℂ) : A := -spin N s (Z H z)

structure Partial (K : ℝ) (E : ι → A) (n : ι → ℤ) (B H : A) (p : ℕ)
    (S : ℂ → A) (R : ℝ → ℂ → A) : Prop where
  sd : DifferentiableOn ℂ S (Ω K)
  sb : ∀ z ∈ Ω K, ‖S z‖ ≤ majorant K p
  off : ∀ z ∈ Ω K, P E n (S z) = 0
  diff : ∀ s > 0, DifferentiableOn ℂ (R s) (Ω K)
  start : ∀ z ∈ Ω K, ‖R 1 z‖ ≤ majorant K p
  residual : ∀ s > 0, ∀ z ∈ Ω K,
    HasDerivAt (fun t => R t z) (-(weight p s • spin (number E n) s (S z)) -
      Z B z * R s z - R s z * field (number E n) H s z) s
  vanish : ∀ z ∈ Ω K, Tendsto (fun s => R s z) atTop (𝓝 1)

theorem spin_source (hB : number E n * B = B * number E n) (H : A) (s j : ℝ) (z : ℂ) (W : A) :
    spin (number E n) s (source B H j z W) =
      j • spin (number E n) s W - Z B z * spin (number E n) s W +
      spin (number E n) s W * spin (number E n) s (Z H z) := by sorry

theorem cancellation (a b c j : ℝ) (S T R X Y : A) (hc : b*c = a) :
    (-(a • S) - X*R - R*(-Y)) + (b • (c • S) + (b * -j) • T) =
    -(b • (j • T - X*T + T*Y)) - X*(R+b • T) - (R+b • T)*(-Y) := by sorry

theorem weighted_spin_limit (hN : IsSelfAdjoint N) (p : ℕ) (W : A) :
    Tendsto (fun s => weight (p+1) s • spin N s W) atTop (𝓝 0) := by sorry

theorem start_bound (hK : 2 ≤ K) (hN : IsSelfAdjoint N) {p : ℕ} {R W : A}
    (hs : ‖R‖ ≤ majorant K p) (hw : ‖W‖ ≤ cap K p 16) :
    ‖R + weight (p+1) 1 • spin N 1 W‖ ≤ majorant K (p+1) := by sorry

variable [Nontrivial A]

theorem init (hK : 2 ≤ K) (hE : Resolution E) (hp : P E n H = B)
    (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K) :
    Partial K E n B H 0 (fun z => Z H z - Z B z) (fun _ _ => 1) := by sorry

variable [FiniteDimensional ℂ A]

theorem construct (hK : 2 ≤ K) (hE : Resolution E) (hc : (Fintype.card ι:ℝ) ≤ Real.exp K)
    (hB : IsSelfAdjoint B) (hp : P E n H = B) (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K)
    (p : ℕ) (hi : p ≤ order K) : ∃ S R, Partial K E n B H p S R := by sorry

theorem expansion (hK : 2 ≤ K) (hE : Resolution E) (hc : (Fintype.card ι:ℝ) ≤ Real.exp K)
    (hB : IsSelfAdjoint B) (hp : P E n H = B) (hb : ‖B‖ ≤ K) (hh : ‖H‖ ≤ K) :
    ∃ R, Expansion K (budget K) B (field (number E n) H) R := by sorry

end FourierSchur.HolomorphicInfinity

end
end

-- Twist Tree Scalar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix F. Uniqueness and the degenerate alphabet and site cases -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Set Filter Topology Connection ConnectionCommute
open HilbertConnection MixedConnection SiteConnection TwistSites

theorem split_unique {R : Type*} [CStarAlgebra R] {B P Q W V : R}
    (hW : Split B P Q W) (hV : Split B P Q V) : W = V := by sorry

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B D : Finset S} {I J : Finset α} {h : ℝ}
  {U V W : Op (Space S α)}

theorem C_unique (hab : Disjoint A B) (hu : C d A B I J h U) (hv : C d A B I J h V) :
    U = V := by sorry

theorem product_unique (hab : Disjoint A B) {t : Tree I}
    (hu : Product d A B h t U) (hv : Product d A B h t V) : U = V := by sorry

theorem empty_C (he : A = ∅ ∨ B = ∅) (hu : C d A B I J h U) : U = 1 := by sorry

theorem empty_product (he : A = ∅ ∨ B = ∅) {t : Tree I}
    (hu : Product d A B h t U) : U = 1 := by sorry

theorem leaf_phi (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hi : I.card ≤ 1) (hu : reassociate d A B D I h U) : U = 1 := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Commute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Locality of the exact bisection operators

Projection onto a Fourier mode just selects terms from the coupling.
In particular the mask J may overlap the external alphabet. Only the
support I of the coupling matters.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites SiteConnection ModeDecomposition
open Connection ConnectionCommute TwistData Finset

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B A' B' D' : Finset S} {I J I' J' : Finset α} {h h' : ℝ}
  {U V : Op (Space S α)}

theorem C_invariant (hab : Disjoint A B) (hu : C d A B I J h U)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Commute (block d A i j * block d B j i) V) :
    Commute U V := by sorry

theorem separate (d : S → Bool)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B'))
    {i j u v : α} (hi : i ∈ I) (hj : j ∈ I) (hu : u ∈ I') (hv : v ∈ I') :
    Commute (block d A i j * block d B j i) (block d A' u v * block d B' v u) := by sorry

theorem cc (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hu : C d A B I J h U) (hv : C d A' B' I' J' h' V)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B')) : Commute U V := by sorry

theorem cp (hab : Disjoint A B) (hu : C d A B I J h U)
    (hv : reassociate d A' B' D' I' h' V)
    (hd : Disjoint I I' ∨ Disjoint (A ∪ B) (A' ∪ B' ∪ D')) : Commute U V := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Ket
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Two visible letters on an actual mixed-register basis vector
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsKet
open Finset MixedConnection TwoGroupsFrameSites Function

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {a b : S}

def ket (a b : S) (w : S → α) (i j : α) : Space S α :=
  EuclideanSpace.single (update (update w a i) b j) 1

theorem basic (a : S) (w : S → α) (u v i : α) :
    letter a u v (EuclideanSpace.single (update w a i) 1) =
      if v = i then EuclideanSpace.single (update w a u) 1 else 0 := by sorry

theorem one_site (o : S → Bool) (a : S) (w : S → α) (u v i : α) :
    block o {a} u v (EuclideanSpace.single (update w a i) 1) =
      act (o a) u v (fun z => EuclideanSpace.single (update w a z) 1) i := by sorry

theorem frame (o : S → Bool) (hab : a ≠ b) (w : S → α) :
    Frame o {a} {b} (o a) (o b) (ket a b w) := by sorry

omit [Fintype S] [Fintype α] [DecidableEq α] in
theorem update_pair (hab : a ≠ b) (w : S → α) : update (update w a (w b)) b (w a) =
    w ∘ Equiv.swap a b := by sorry

theorem swap (hab : a ≠ b) (w : S → α) :
    ket a b w (w b) (w a) = EuclideanSpace.single (w ∘ Equiv.swap a b) 1 := by sorry

theorem self (a b : S) (w : S → α) :
    ket a b w (w a) (w b) = EuclideanSpace.single w 1 := by sorry

end FourierSchur.TwoGroupsKet

end
end

-- Two Groups Exchange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The two sibling lines in the same-kind case of Lemma 6.3

For sites in the dual word the ordered pair is reversed. This swaps
the assignments of the two frequencies while preserving the ratio.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsExchange
open Finset TwistSites HilbertConnection MixedConnection
open FourierSchur.Connection TwoGroupsFrameSites TwoGroups TwoGroupsFactor
open TwoGroupsAsymptotic TwoGroupsAbel Complex

theorem coefficient_constant {ι : Type*} [Fintype ι] (d : ι → ℤ) (u : ℝ)
    (he : ∀ j l, d j = d l) (j : ι) :
    coefficient d u j = 1 := by sorry

def factor (h : ℝ) := gamma (2 * -h) / gamma (-h) * Complex.exp ((Real.pi:ℂ)*h/2)

theorem factor_ne (h : ℝ) : factor h ≠ 0 := by sorry

theorem two_levels {d : Bool → ℤ} (he : d false = d true + 1) (h : ℝ) :
    coefficient d (-h) true = factor h ∧
    coefficient d (-h) false = factor h * Real.exp (-Real.pi*h) := by sorry

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {A D : Finset S} {a b : Bool} {X : α → α → Space S α}
  {K J : Finset α} {h : ℝ} {W : Op (Space S α)}

theorem fixed {Y : Space S α} {e : ℤ} {v : ℝ} (had : Disjoint A D)
    (hc : C o A D K J h W)
    (he : numberOp o D J Y = -(e:ℂ) • Y)
    (hh : pole o A D K h Y = (I*v) • Y) : W Y = Y := by sorry

theorem off (hx : Frame o A D b b X) (had : Disjoint A D) (hc : C o A D K J h W)
    {i j : α} (hn : ¬(i ∈ K ∧ j ∈ K)) : W (X i j) = X i j := by sorry

theorem equal (hx : Frame o A D b b X) (had : Disjoint A D) (hc : C o A D K J h W)
    (i : α) : W (X i i) = X i i := by sorry

def pair (b : Bool) (J : Finset α) (i j : α) : Bool → ℤ :=
  fun c => if c then freq b J j else freq b J i

theorem pair_action (hx : Frame o A D b b X) (had : Disjoint A D) (hc : C o A D K J h W)
    {i j : α} (hi : i ∈ K) (hj : j ∈ K) :
    W (X i j + X j i) =
      coefficient (pair b J i j) (-h) true • X i j + coefficient (pair b J i j) (-h) false • X j i := by sorry

end FourierSchur.TwoGroupsExchange

end
end

-- C Two Det
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.2. Exact signed recovery of n! times the adjugate and the determinant.
The common multiplier cancels before division. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.CTwoDet
open Matrix Finset Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ℕ}

theorem adj_col {R : Type} [CommRing R] (M : Matrix ι ι R) (i j : ι) :
    M.adjugate i j = (M.updateCol i (Pi.single j 1)).det := by sorry

theorem last_aux (M : Matrix ι ι ℤ) :
    aux M (Fintype.card ι-1) = M.adjugate := by sorry

theorem numerator_eq (M : Matrix ι ι ℤ) :
    numerator M = ((Fintype.card ι).factorial : ℤ) • M.adjugate := by sorry

theorem exact_values (M : Words ι w) :
    decode (compute M).1 = ((Fintype.card ι).factorial:ℤ) • (decode M).adjugate ∧
    (compute M).2.toInt = ((Fintype.card ι).factorial:ℤ) * (decode M).det := by sorry

theorem correct (M : Words ι w) :
    decode (compute M).1 * decode M = (compute M).2.toInt • (1 : Matrix ι ι ℤ) ∧
      ((decode M).det ≠ 0 → (compute M).2.toInt ≠ 0) := by sorry

end FourierSchur.CTwoDet

end
end

-- C Two Base
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Data movement and diagonal corrections in Algorithm C.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoBase
open CTwoSystem
open CTwoRound (M Kernel decode)
variable {m L w : ℕ} {ι : Type}

abbrev Data (m : ℕ) (ι : Type) (w : ℕ) :=
  Fin m → M ι w × M ι w × M ι w × M ι w × M ι w

def diag (T : Data m ι w) (i : Fin m) (q : Option Bool) : M ι w :=
  match q with
  | none => (T i).1
  | some false => (T i).2.1
  | some true => (T i).2.2.1

def side (T : Data m ι w) (d : Bool) (i : Fin m) : M ι w :=
  if d then (T i).2.2.2.2 else (T i).2.2.2.1

def band (T : Data m ι w) : Band m ι where
  diag i q := decode (diag T i q)
  lo i := decode (side T false i)
  hi i := decode (side T true i)

def pos (d : Bool) (i : Fin m) : Fin m := if d then i.rev else i

theorem invol (d : Bool) (i : Fin m) : pos d (pos d i) = i := by sorry

theorem pos_inj (d : Bool) : Function.Injective (pos (m:=m) d) := by sorry

theorem rev_rel (d : Bool) (i j : Fin m) :
    (pos (!d) i).val + 1 = (pos (!d) j).val ↔ (pos d j).val + 1 = (pos d i).val := by sorry

def prev (d : Bool) (i : Fin m) (h : 0 < (pos d i).val) : Fin m :=
  pos d ⟨(pos d i).val-1, by omega⟩

theorem prev_eq (d : Bool) (i : Fin m) (h : 0 < (pos d i).val) :
    (pos d (prev d i h)).val + 1 = (pos d i).val := by sorry

def initial (d : Bool) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j => pos d j ≤ pos d i)

theorem initial_iff (d : Bool) (i j : Fin m) : j ∈ initial d i ↔ pos d j ≤ pos d i := by sorry

theorem initial_interval (d : Bool) (i : Fin m) : CFourRoute.Interval (initial d i) := by sorry

def zero (ι : Type) (w : ℕ) : M ι w := fun _ _ => 0

theorem zero_decode (ι : Type) (w : ℕ) : decode (zero ι w) = 0 := by sorry

def select (d : Bool) (p : Fin m → Bool) (i : Fin m) : Option Bool :=
  if d then none else some (p i)

variable [Fintype ι] [DecidableEq ι]
variable (K : Kernel ι w) (T : Data m ι w) (p : Fin m → Bool)

def run (d : Bool) : ℕ → M ι w
  | 0 => zero ι w
  | k+1 =>
    if h : k+1 < m then
      let j := pos d ⟨k,by omega⟩
      let i := pos d ⟨k+1,h⟩
      K.product (diag T j (select d p j),run d k,side T d i,side T (!d) j)
    else zero ι w

def corr (d : Bool) (i : Fin m) : M ι w := run K T p d (pos d i).val

theorem corr_zero (d : Bool) (i : Fin m) (h : (pos d i).val = 0) :
    corr K T p d i = zero ι w := by sorry

theorem corr_step (d : Bool) (i j : Fin m) (h : (pos d j).val+1 = (pos d i).val) :
    corr K T p d i =
      K.product (diag T j (select d p j),corr K T p d j,side T d i,side T (!d) j) := by sorry

def guess (L : ℕ) (a b : ι) (i : Fin m) : COneFlow.Prob L :=
  K.finish L a b (diag T i none,corr K T p false i,corr K T p true i)

end FourierSchur.CTwoBase

end
end

-- C Two Round Matrix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Scaling signed matrix words and reading the exact two-sided product -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.CTwoRoundMatrix
open BitCircuit CTwoRound
open CTwoDet (Words)
open ElementaryBits (abs_word exact_cast)
variable {I : Type} {w s : ℕ}

def realWords (X : Words I s) : Matrix I I ℝ :=
  Matrix.of (fun i j => ((X i j).toInt:ℝ))

def pair (D F : M I w) : Words I (wide w) := fun i j =>
  BitVec.ofInt _ ((D i j).toInt - (F i j).toInt)

def triple (D F G : M I w) : Words I (wide w) := fun i j =>
  BitVec.ofInt _ ((D i j).toInt - (F i j).toInt - (G i j).toInt)

theorem pair_word (x y : W w) :
    BitVec.ofInt (wide w) (x.toInt-y.toInt) = x.signExtend (wide w)-y.signExtend (wide w) := by sorry

theorem triple_word (x y z : W w) :
    BitVec.ofInt (wide w) (x.toInt-y.toInt-z.toInt) =
      x.signExtend (wide w)-y.signExtend (wide w)-z.signExtend (wide w) := by sorry

theorem pair_exact (x y : W w) :
    (BitVec.ofInt (wide w) (x.toInt-y.toInt)).toInt = x.toInt-y.toInt := by sorry

theorem triple_exact (x y z : W w) :
    (BitVec.ofInt (wide w) (x.toInt-y.toInt-z.toInt)).toInt = x.toInt-y.toInt-z.toInt := by sorry

theorem pair_real (D F : M I w) :
    realWords (pair D F) = (2:ℝ)^w • (decode D - decode F) := by sorry

theorem triple_real (D F G : M I w) :
    realWords (triple D F G) = (2:ℝ)^w • (decode D - decode F - decode G) := by sorry

variable [Fintype I]

theorem table {X : Type} [Encoding X] {f : X → Words I s} {k : ℕ}
    (h : ∀ i j, HasCost (fun x => f x i j) k) :
    HasCost f (Fintype.card I*(Fintype.card I*k)) := by sorry

abbrev Data (I : Type) (w : ℕ) := M I w × M I w × M I w × M I w
abbrev Last (I : Type) (w : ℕ) := M I w × M I w × M I w

theorem pair_cost (I : Type) [Fintype I] (w : ℕ) :
    HasCost (fun z : Data I w => pair z.1 z.2.1)
      (Fintype.card I*(Fintype.card I*(2*subCost (wide w)))) := by sorry

theorem triple_cost (I : Type) [Fintype I] (w : ℕ) :
    HasCost (fun z : Last I w => triple z.1 z.2.1 z.2.2)
      (Fintype.card I*(Fintype.card I*(2*subCost (wide w)))) := by sorry

variable [DecidableEq I]

theorem real_inverse {d : BitVec s} {X : Words I (wide w)} {Y : Words I s}
    {T : Matrix I I ℝ} (he : realWords X = (2:ℝ)^w • T)
    (h : IsUnit T.det)
    (hc : CTwoDet.decode Y * CTwoDet.decode X = d.toInt • (1 : Matrix I I ℤ) ∧
      ((CTwoDet.decode X).det ≠ 0 → d.toInt ≠ 0)) :
    d.toInt ≠ 0 ∧ T⁻¹ = ((2:ℝ)^w / d.toInt) • realWords Y := by sorry

end FourierSchur.CTwoRoundMatrix

end
end

-- C Two Round Scalar
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Signed and clipped dyadic rounding by integer division -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.CTwoRoundScalar
open BitCircuit ElementaryRatio ElementaryBits CTwoRound
variable {n v p : ℕ}

def signed (p : ℕ) (z : Bool × BitVec n) : W p :=
  if z.1 then 0 - z.2.setWidth (2*p+4) else z.2.setWidth (2*p+4)

def signedInt (z : Bool × BitVec n) : ℤ :=
  if z.1 then -(z.2.toNat:ℤ) else (z.2.toNat:ℤ)

theorem signed_cost (n p : ℕ) :
    HasCost (signed (n:=n) p) (signCost p) := by sorry

theorem signed_int (p : ℕ) (z : Bool × BitVec n) :
    signed p z = BitVec.ofInt _ (signedInt z) := by sorry

theorem val_signed (p : ℕ) (z : Bool × BitVec n) (hz : |signedVal p z| ≤ 4*2^p) :
    ElementaryFixed.val (signed p z) = signedVal p z := by sorry

theorem ratio_error (p : ℕ) (z : Pair v) (hy : z.2.toInt ≠ 0) :
    |signedVal p (division p z) - ((z.1.toInt:ℝ)/z.2.toInt)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem signed_error (p : ℕ) (z : Pair v) (hy : z.2.toInt ≠ 0)
    (hb : |(z.1.toInt:ℝ)/z.2.toInt| ≤ 2^p) :
    |ElementaryFixed.val (signed p (division p z)) - ((z.1.toInt:ℝ)/z.2.toInt)| ≤
      ((2:ℝ)^p)⁻¹ := by sorry

def clip (v p : ℕ) (z : Bool × BitVec (v+p+1)) : BitVec (p+1) :=
  if z.1 then 0 else
    if 2^p < z.2.toNat then BitVec.ofNat _ (2^p) else z.2.setWidth _

theorem pow_fits (v p : ℕ) : 2^p < 2^(v+p+1) := by sorry

theorem clip_cost (v p : ℕ) : HasCost (clip v p) (clipCost v p) := by sorry

theorem clip_nat (v p : ℕ) (z : Bool × BitVec (v+p+1)) :
    (clip v p z).toNat = if z.1 then 0 else min (2^p) z.2.toNat := by sorry

theorem clip_le (v p : ℕ) (z : Bool × BitVec (v+p+1)) :
    (clip v p z).toNat ≤ 2^p := by sorry

theorem clip_real (v p : ℕ) (z : Bool × BitVec (v+p+1)) :
    ((clip v p z).toNat:ℝ)/2^p = min 1 (max 0 (signedVal p z)) := by sorry

theorem clip_error (p : ℕ) (z : Pair v) (hy : z.2.toInt ≠ 0) :
    |((clip v p (division p z)).toNat:ℝ)/2^p -
      min 1 (max 0 ((z.1.toInt:ℝ)/z.2.toInt))| ≤ ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.CTwoRoundScalar

end
end

-- Elementary Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma A.2. Extension of compact exponential evaluation using linear guard precision

This is the scaling and squaring stage. It works for complex arguments and
therefore handles both real exponentials and the pair cosine and sine.
Every square includes the actual fixed-point rounding error. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.ElementaryGuard
open FourierSchur.BitCircuit FourierSchur.ElementaryFixed

def bits (p R : ℕ) := p + 4*R + 3

def loss (b k : ℕ) : ℝ := 8*((2:ℝ)^b)⁻¹ * 2^(2*k)

variable {b : ℕ}

def square : ℕ → C b → C b
  | 0, x => x
  | k+1, x => let y := square k x; cmul y y

theorem square_cost (b k : ℕ) :
    HasCost (square (b:=b) k) (k * cost b) := by sorry

theorem local_error (x : C b) {z : ℂ} {A d : ℝ}
    (hA : 1 ≤ A) (hz : ‖z‖ ≤ A)
    (hd : 4*((2:ℝ)^b)⁻¹ ≤ d) (hb : 4*d*(A*A) ≤ 1)
    (hx : ‖cv x - z‖ ≤ d*A) :
    ‖cv (cmul x x) - z*z‖ ≤ 4*d*(A*A) := by sorry

theorem iterates (k : ℕ) (x : C b) (z : ℂ)
    (hb : loss b k * Real.exp ‖z‖ ≤ 1)
    (hx : ‖cv x - Complex.exp (z / 2^k)‖ ≤ 8*((2:ℝ)^b)⁻¹) :
    ‖cv (square k x) - Complex.exp z‖ ≤ loss b k * Real.exp ‖z‖ := by sorry

theorem scaled_norm {R : ℕ} {z : ℂ} (hz : ‖z‖ ≤ R) : ‖z/2^R‖ ≤ 1 := by sorry

theorem extend (p R : ℕ) (x : C (bits p R)) (z : ℂ) (hz : ‖z‖ ≤ R)
    (hx : ‖cv x - Complex.exp (z/2^R)‖ ≤ 8*((2:ℝ)^(bits p R))⁻¹) :
    ‖cv (square R x) - Complex.exp z‖ ≤ ((2:ℝ)^p)⁻¹ := by sorry

open FourierSchur.ElementaryFunctions (input boundedCost)
open FourierSchur.ElementarySeries (expTerms)
open FourierSchur.Elementary (Compiled compile)

def compactCost (w d q m : ℕ) := boundedCost w d (q+1) 1 (expTerms (q+1) 1) m

theorem compact_input {w d R : ℕ} {x : BitVec w} (hx : |input d x| ≤ R) :
    input (d+R) x = input d x / 2^R ∧ |input (d+R) x| ≤ (↑(1:ℕ):ℝ) := by sorry

theorem scaled_exp (w d p R : ℕ) (hw : 1 ≤ w) :
    ∃ f : BitVec w → C (bits p R), Compiled f
      (compactCost w (d+R) (p+4*R) 2 + 2 + R*cost (bits p R)) ∧
      ∀ x, |input d x| ≤ R → ‖cv (f x) - Complex.exp (input d x)‖ ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem scaled_trig (w d p R : ℕ) (hw : 1 ≤ w) :
    ∃ f : BitVec w → C (bits p R), Compiled f
      (compactCost w (d+R) (p+4*R+2) 0 + compactCost w (d+R) (p+4*R+2) 0 +
        R*cost (bits p R)) ∧
      ∀ x, |input d x| ≤ R →
        ‖cv (f x) - Complex.exp (input d x * Complex.I)‖ ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem fix_invalid {w d R s p : ℕ} (hw : 1 ≤ w) (target : BitVec w → ℂ)
    (h : ∃ f : BitVec w → C b, Compiled f s ∧
      ∀ x, |input d x| ≤ R → ‖cv (f x) - target x‖ ≤ ((2:ℝ)^p)⁻¹) :
    ∃ g : BitVec w → C b,
      Compiled g (ElementaryFunctions.maskCost w d R + 2 + w*3 + s) ∧
      (∀ x, |input d x| ≤ R → ‖cv (g x) - target x‖ ≤ ((2:ℝ)^p)⁻¹) ∧
      (∀ x y, ¬ |input d x| ≤ R → ¬ |input d y| ≤ R → g x = g y) := by sorry

end FourierSchur.ElementaryGuard

end
end

-- Elementary Size
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. Polynomial size of the compiled circuit families -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace FourierSchur.ElementarySize
open Polynomial
open FourierSchur.ElementaryPolynomial FourierSchur.ElementarySeries
open FourierSchur.ElementaryRatio FourierSchur.ElementaryFunctions

def IsPolynomial (f : ℕ → ℕ) : Prop := ∃ P : ℕ[X], ∀ n, P.eval n = f n

theorem const (v : ℕ) : IsPolynomial (fun _ => v) := by sorry

theorem index : IsPolynomial (fun n => n) := by sorry

variable {f g w d p n q R : ℕ → ℕ}

theorem IsPolynomial.add (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun x => f x + g x) := by sorry

theorem IsPolynomial.mul (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun x => f x * g x) := by sorry

theorem IsPolynomial.pow (hf : IsPolynomial f) (k : ℕ) :
    IsPolynomial (fun x => f x ^ k) := by sorry

theorem precision_size (hw : IsPolynomial w) (hn : IsPolynomial n)
    (hp : IsPolynomial p) (hq : IsPolynomial q) :
    IsPolynomial (fun i => precision (w i) (n i) (p i) (q i)) := by sorry

theorem gates_size (hw : IsPolynomial w) (hn : IsPolynomial n)
    (hp : IsPolynomial p) (hq : IsPolynomial q) :
    IsPolynomial (fun i => gates (w i) (n i) (p i) (q i)) := by sorry

theorem bounded_size (hw : IsPolynomial w) (hd : IsPolynomial d)
    (hp : IsPolynomial p) (hr : IsPolynomial R) (hn : IsPolynomial n) (hq : IsPolynomial q) :
    IsPolynomial (fun i => boundedCost (w i) (d i) (p i) (R i) (n i) (q i)) := by sorry

theorem exp_trig_size (hw : IsPolynomial w) (hd : IsPolynomial d)
    (hp : IsPolynomial p) (hr : IsPolynomial R) :
    IsPolynomial (fun i => boundedCost (w i) (d i) (p i+1) (R i)
      (expTerms (p i+1) (R i)) (2*R i)) ∧
    IsPolynomial (fun i => boundedCost (w i) (d i) (p i+1) (R i)
      (expTerms (p i+1) (R i)) 0) := by sorry

theorem arctan_size (hw : IsPolynomial w) (hd : IsPolynomial d)
    (hp : IsPolynomial p) (hr : IsPolynomial R) :
    IsPolynomial (fun i => boundedCost (w i) (d i) (p i+1) (R i)
      (arcLength (p i+1) (R i)*2+2) 1) := by sorry

theorem log_size (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p) :
    IsPolynomial (fun i => 2+w i * logNode (w i) (d i) (p i+1)) := by sorry

theorem root_size (hw : IsPolynomial w) (hn : IsPolynomial n) :
    IsPolynomial (fun i => ElementarySearch.charge (n i) (cmpCost (w i) (n i))) := by sorry

theorem sqrt_size (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p) :
    IsPolynomial (fun i => sqrtCharge (w i) (d i) (p i)) := by sorry

theorem divide_size (hw : IsPolynomial w) (hp : IsPolynomial p) :
    IsPolynomial (fun i => divCharge (w i) (p i)) := by sorry

theorem reversible_size (hf : IsPolynomial f) (hg : IsPolynomial g) :
    IsPolynomial (fun i => 16*f i) ∧ IsPolynomial (fun i => 192*f i+g i) := by sorry

theorem arithmetic_size (hw : IsPolynomial w) :
    IsPolynomial (fun i => 8*(w i+4)^2) ∧
    IsPolynomial (fun i => 2+16*(w i+4)^3+8*(w i+4)^2) ∧
    IsPolynomial (fun i => 16*(2*w i+3)^3) := by sorry

end FourierSchur.ElementarySize

end
end

-- Grid Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.1. Compile the Boolean evaluation and prepare the complex signal.
The control remains in its original high wires on the entire Hilbert space.
The desired amplitude is read on the block in which every scratch bit is zero. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.GridFlag
open Model Control BitCircuit NandCompiler GridFlagAux ElementaryFixed

variable {N n a m q u : ℕ}

def data (n a r : ℕ) : Layout (n+(a+r)) (n+a) r :=
  promote (flat n (a+r)) (flat a r)

theorem data_pack (r : ℕ) (x : Bits n) (i : Bits a) :
    pack (data n a r) (zeros r) (join x i) = join x (join i (zeros r)) := by sorry

theorem sandwich (c : Circuit (N+a)) (h : Bits a → UnitaryOn N)
    (hc : run c = multiplex (flat N a) h) (C D : Circuit N) :
    let e := flat N a
    let w := fun i => (h i).trans (run C)
    let v := c ++ place e C
    run (v ++ place e D ++ dagger v) =
      multiplex e (fun i => (w i).trans ((run D).trans (w i).symm)) := by sorry

theorem signal (n a m u q : ℕ) (g : Bits (n+a) → Bits m) (P : Circuit (n+a+m+u))
    (hp : ∀ x, run P (ket (join (join x (zeros m)) (zeros u))) =
      ket (join (join x (g x)) (zeros u))) (D : Circuit (m+q)) :
    let t := a + scratch m u q
    ∃ (A : Circuit (n+t+a)) (U : Bits a → UnitaryOn (n+t)),
      A.length ≤ 2*a + 2*P.length + D.length ∧ run A = multiplex (flat (n+t) a) U ∧
      ∀ (x : Bits n) (i : Bits a),
        split (flat n t) (U i (ket (join x (zeros t)))) (zeros t) =
          (run D (ket (join (g (join x i)) (zeros q))) (join (g (join x i)) (zeros q))) • ket x := by sorry

def cost (_n a d K : ℕ) : ℕ := 2*a + 500*K + 1000020*(d+1)^3

theorem compile {X I : Type} [Encoding X] [Encoding I] {d K : ℕ}
    (f : X × I → C d) (hf : HasCost f K)
    (q : ℕ) (hq : q ≤ 1000000*(d+1)^3)
    (D : Circuit (width (C d)+q)) (hD : D.length ≤ 1000000*(d+1)^3)
    (hs : ∀ z : C d, ‖cv z‖ ≤ 1 →
      run D (ket (join (code z) (zeros q))) (join (code z) (zeros q)) = cv z / 2) :
    ∃ t, 0 < t ∧ t ≤ cost (width X) (width I) d K ∧
      ∃ (A : Circuit (width X+t+width I)) (U : Bits (width I) → UnitaryOn (width X+t)),
        A.length ≤ cost (width X) (width I) d K ∧
        run A = multiplex (flat (width X+t) (width I)) U ∧
        ∀ x i, ‖cv (f (x,i))‖ ≤ 1 →
          split (flat (width X) t)
            (U (code i) (ExactThree.ket (pack (flat (width X) t) (ExactThree.zeroBits t) (code x))))
            (ExactThree.zeroBits t) = (cv (f (x,i))/2) • ExactThree.ket (code x) := by sorry

theorem prepare {X I : Type} [Encoding X] [Encoding I] {d K : ℕ}
    (f : X × I → C d) (hf : HasCost f K) :
    ∃ t, 0 < t ∧ t ≤ cost (width X) (width I) d K ∧
      ∃ (A : Circuit (width X+t+width I)) (U : Bits (width I) → UnitaryOn (width X+t)),
        A.length ≤ cost (width X) (width I) d K ∧
        run A = multiplex (flat (width X+t) (width I)) U ∧
        ∀ x i, ‖cv (f (x,i))‖ ≤ 1 →
          split (flat (width X) t)
            (U (code i) (ExactThree.ket (pack (flat (width X) t) (ExactThree.zeroBits t) (code x))))
            (ExactThree.zeroBits t) = (cv (f (x,i))/2) • ExactThree.ket (code x) := by sorry

end FourierSchur.GridFlag

end
end

-- Sign Post Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 5.4. Computing a Boolean phase and cleaning its workspace

Use each input bit directly, independently of the implicit ordering
chosen by the Boolean encoding of a function space.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SignPostPhase
open Model NandCompiler BitCircuit

variable {m s u : ℕ} {X : Type}

def readWire (m : ℕ) : Wires (width (Bits m)) m :=
  fun i => ((loc (Fin m) (width Bool)).symm i).1

theorem read_bits (x : Bits m) : x ∘ readWire m = code x := by sorry

theorem program (a : X → Bits m) (b : X → Bool) (h : RoutingCircuit.From a b s) :
    ∃ t, t ≤ 16*s ∧ ∃ p : Program m 1 t, ∀ x, p.eval (a x) 0 = b x := by sorry

theorem phase_with_room (a : X → Bits m) (b : X → Bool) (h : RoutingCircuit.From a b s)
    (hu : 16*s + 1 ≤ u) :
    ∃ c : Circuit (m+u), c.length ≤ 384*s + 3 ∧ ∀ x,
      run c (clean m u (ket (a x))) = (if b x then (-1:ℂ) else 1) • clean m u (ket (a x)) := by sorry

theorem phase (a : X → Bits m) (b : X → Bool) (h : RoutingCircuit.From a b s) :
    ∃ u : ℕ, u ≤ 16*s + 1 ∧ ∃ c : Circuit (m+u), c.length ≤ 384*s + 3 ∧ ∀ x,
      run c (clean m u (ket (a x))) = (if b x then (-1:ℂ) else 1) • clean m u (ket (a x)) := by sorry

end FourierSchur.SignPostPhase

end
end

-- Capacity Routing
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Retrieving carriers across scales and clearing the original
payload register. Only fixed addresses are used in the disassembly. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.CapacityOrder FourierSchur.CapacityCircuit
open FourierSchur.StableRouting FourierSchur.RoutingRecord FourierSchur.PrefixCircuit
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
namespace FourierSchur.CapacityRouting

variable {m b : ℕ}

theorem unique_scale (n k : ℕ) (h : Primitives.inBin (2^k) n = true) :
    Nat.clog 2 n = k := by sorry

theorem scale_bound (hm : 0 < m) (k : Fin (scales m)) : 2^k.val ≤ 2*m := by sorry

def readToken (z : Token m b) : Bool × Word b :=
  (!(ofLex z).1, (ofLex (ofLex (ofLex z).2).2).2)

def channel (x : Layout m b) (i : Fin m) (k : ℕ) :=
  readToken (stream (2^k) x i.val)

theorem read_cost (m b : ℕ) : HasCost (fun z : Token m b => readToken z) 1 := by sorry

theorem channel_cost (i : Fin m) (b : ℕ) :
    From (prior (m := m) (b := b)) (fun x => take (scales m) (channel x i)) (scales m*1) := by sorry

theorem recent_hit {A : Type} (x : ℕ → Bool × A) (z a : A) (n : ℕ)
    (h : ∀ k, (x k).1 = true → (x k).2 = a)
    (ha : a = z ∨ ∃ k, k < n ∧ (x k).1 = true) :
    recent z x n = a := by sorry

theorem recover (x : Layout m b) (i : Fin m) :
    recent 0 (channel x i) (scales m) = (packed x i).2 := by sorry

def collectCost (m b : ℕ) := scales m*1+(2+scales m*(b*3))

theorem get_payload (i : Fin m) (b : ℕ) :
    From (prior (m := m) (b := b)) (fun x => (packed x i).2) (collectCost m b) := by sorry

theorem restore (m b : ℕ) :
    From (routing (m := m) (b := b)) packed (scales m * reverseCost m b + m*collectCost m b) := by sorry

theorem assigned (x : Layout m b) (j : Fin m) (hj : 0 < x.len j) :
    ∃ k : Fin (scales m), eligible x (2^k.val) j = true ∧
      (∀ l : Fin (scales m), eligible x (2^l.val) j = true → l = k) ∧
      rank x (2^k.val) j < 2*m / 2^k.val ∧
      ∀ p, p < 2^k.val →
        output (2^k.val) x (rank x (2^k.val) j * 2^k.val + p) = slot x j p := by sorry

theorem rank_strict (x : Layout m b) {u : ℕ} {i j : Fin m}
    (hi : eligible x u i = true) (hij : i < j) :
    rank x u i < rank x u j := by sorry

theorem vacant (x : Layout m b) (u r : ℕ)
    (hr : slots x u * u ≤ r) (hr' : r < N m) :
    (ofLex (output u x r)).1 = true := by sorry

end FourierSchur.CapacityRouting

end
end

-- Refine End Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2, common budget of the two branches -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RefineEnd
open RefineCode BitCircuit Polynomial
open GateBounds (bits)
variable {n d L : ℕ}

def fee (n d h : ℕ) :=
  384 * RefineSort.cost n d h (h+2*bits n) + 384 +
    48 * (width (Data n d)+width (Tab n)+width (Keys n h))

def tariff : Polynomial ℕ :=
  C 384 * ((C 6 * X + C 2) * C 100000000 * (C 5 * X + 1)^5) + C 384 +
    C 48 * (C 8 * X + 1)

theorem fee_le (hn : 2 ≤ n) (hd : 2 ≤ d) (hN : 32*n ≤ 2^L) :
    fee n d (4*L) ≤ n*(Nat.clog 2 d)*tariff.eval L := by sorry

end FourierSchur.RefineEnd

end
end

-- Refine Sort
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2, route by strip, prefix and column -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace FourierSchur.RefineSort
open RefineCode BitCircuit RoutingCircuit
open RoutingRecord (asLex lex_compare)
open GateBounds (bits)
variable {n d h : ℕ} {X P : Type} [Encoding P]

abbrev Rank (n d h : ℕ) := Fin d ×ₗ (Fin (2^h) ×ₗ Fin n)

theorem rank_compare (n d h : ℕ) : Compare (Rank n d h) (fee n d h) := by sorry

theorem width_rank (n d h : ℕ) : width (Rank n d h) = bits d+(h+bits n) := by sorry

def input (A : X → Sites n d) (q : X → Keys n h) (p : X → Fin n → P) :=
  fun x => ((A x).letter,(A x).col,q x,p x)

theorem layout (A : X → Sites n d) (q : X → Keys n h) (p : X → Fin n → P) :
    From (input A q p) (fun x => (p x,priority (A x) (q x))) 0 := by sorry

theorem reverse_if (rev : Bool) (A : X → Sites n d) (q : X → Keys n h)
    (p : X → Fin n → P) :
    From (input A q p) (fun x => p x ∘
      (if rev then (order (A x) (q x)).symm else order (A x) (q x)))
      (cost n d h (width P)) := by sorry

theorem sort (A : X → Sites n d) (q : X → Keys n h) (p : X → Fin n → P) :
    From (fun x => ((A x).letter,(A x).col,q x,p x))
      (fun x => p x ∘ order (A x) (q x)) (cost n d h (width P)) := by sorry

theorem unsort (A : X → Sites n d) (q : X → Keys n h) (p : X → Fin n → P) :
    From (fun x => ((A x).letter,(A x).col,q x,p x))
      (fun x => p x ∘ (order (A x) (q x)).symm) (cost n d h (width P)) := by sorry

end FourierSchur.RefineSort

end
end
