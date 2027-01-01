import Reference.CircuitPrimitives.DyadicFlag
import Reference.Foundations.GateBounds
import Reference.Interactions.PhaseLogBounds
import Reference.Discretization.GridGroverInput
import Reference.ExteriorPowers.MomentEstimates
import Reference.CircuitPrimitives.SmallAmplify
import Reference.Arithmetic.ModularOperations
import Reference.CircuitPrimitives.CountPhase
import Mathlib.Analysis.Complex.ExponentialBounds
import Reference.Uniformity.GeneratedCircuits
import Reference.CircuitPrimitives.UniformDigitPhase
import Reference.Foundations.FreeWords
import Reference.Interactions.TwoGroupCoupling
import Reference.Uniformity.ReversibleEvaluation
import Reference.CircuitPrimitives.TwistFlatChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Reference.Interactions.CollectiveOperators

-- Small Fourier Branch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Lemma A.7. Synchronous extension of the two tableau labels and left action.
We keep the branches indexed by the original label and the larger shape, so
there is no assumed inverse of a partial encoding. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.SmallFourier
open Tableaux Finset YoungForm
open scoped Classical
variable {k : ℕ} {μ : Shape k} {s : Shape (k+1)}

abbrev Step (k : ℕ) := Σ L : FourierLabel k, Up L.1

def pair (p : Step k) : FourierLabel (k+1) :=
  ⟨p.2.val,grow p.2.property p.1.2.1,grow p.2.property p.1.2.2⟩

theorem pair_eq (h : Covers μ s) (P : SYT s) (Q : SYT μ) (p : Step k)
    (he : pair p = ⟨s,P,grow h Q⟩) :
    ∃ T : SYT μ, p = ⟨⟨μ,T,Q⟩,s,h⟩ ∧ P = grow h T := by sorry

theorem pair_injective (k : ℕ) : Function.Injective (pair (k := k)) := by sorry

def branch (z : FourierLabel k → ℂ) (L : FourierLabel (k+1)) : ℂ :=
  ∑ p : Step k, if pair p = L then (coefficient p.1.1 p.2.val : ℂ) * z p.1 else 0

theorem branch_pair (z : FourierLabel k → ℂ) (p : Step k) :
    branch z (pair p) = (coefficient p.1.1 p.2.val : ℂ) * z p.1 := by sorry

theorem branch_at (h : Covers μ s) (z : FourierLabel k → ℂ) (T Q : SYT μ) :
    branch z ⟨s,grow h T,grow h Q⟩ = (coefficient μ s : ℂ) * z ⟨μ,T,Q⟩ := by sorry

theorem branch_off (h : Covers μ s) (z : FourierLabel k → ℂ) (P : SYT s) (Q : SYT μ)
    (hp : ∀ T, P ≠ grow h T) : branch z ⟨s,P,grow h Q⟩ = 0 := by sorry

def action (r : Perm k) (z : FourierLabel k → ℂ) (L : FourierLabel k) : ℂ :=
  ∑ T : SYT L.1, ((young k).rho L.1 r L.2.1 T : ℂ) * z ⟨L.1,T,L.2.2⟩

theorem action_one (z : FourierLabel k → ℂ) (L : FourierLabel k) : action 1 z L = z L := by sorry

theorem action_branch (h : Covers μ s) (r : Perm (k+1)) (z : FourierLabel k → ℂ)
    (P : SYT s) (Q : SYT μ) :
    action r (branch z) ⟨s,P,grow h Q⟩ =
      ∑ T : SYT μ, ((young (k+1)).rho s r P (grow h T) : ℂ) *
        ((coefficient μ s : ℂ) * z ⟨μ,T,Q⟩) := by sorry

theorem coefficient_scale (μ : Shape k) (s : Shape (k+1)) :
    coefficient μ s * Real.sqrt (Fintype.card (SYT μ) / (k.factorial : ℝ)) =
      Real.sqrt (Fintype.card (SYT s) / ((k+1).factorial : ℝ)) := by sorry

end FourierSchur.SmallFourier

end
end

-- Grid Grover
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Physical, coherently controlled Grover amplification on a grid

The only preparation data used are the circuit itself, its block structure,
and its projected success amplitudes. No assumption about nonzero success or
failure is needed. The error estimate measures all workspace wires.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridGrover
open Model Control ExactThree GridGroverCircuit GridGroverAngle
open scoped InnerProductSpace

variable {n t a p : ℕ}

theorem clean_split (v : Space n) (r : Bits t) :
    split (flat n t) (clean n t v) r = if r = zeroBits t then v else 0 := by sorry

theorem success {S : UnitaryOn (n+t)} (hs : Marks n t S) (v : Space n) :
    S (clean n t v) = -clean n t v := by sorry

theorem failure {S : UnitaryOn (n+t)} (hs : Marks n t S)
    (ψ : Space (n+t)) (hψ : split (flat n t) ψ (zeroBits t) = 0) :
    S ψ = ψ := by sorry

theorem failures_exist (ht : 0 < t) {S : UnitaryOn (n+t)} (hs : Marks n t S) :
    ∃ b : Space (n+t), ‖b‖ = 1 ∧ S b = b := by sorry

theorem block_error (ht : 0 < t) (hp : 1 ≤ p)
    (U S D : UnitaryOn (n+t)) (hS : Marks n t S)
    (hD : ∀ ψ, D ψ = Errors.rayReflection (ket (zeroBits (n+t))) ψ)
    (v z : Space n) (δ : ℝ)
    (hs : split (flat n t) (U (ket (zeroBits (n+t)))) (zeroBits t) =
      (Real.sin (GridAmplification.angle p):ℂ) • v)
    (hd : ‖v - z‖ ≤ δ) :
    ‖dynamics U S D p (ket (zeroBits (n+t))) - clean n t z‖ ≤
      (4*Real.pi+1)*(δ+|1-‖z‖|)+δ := by sorry

theorem physical (ht : 0 < t) (hp : 1 ≤ p) (A : Circuit (n+t+a))
    (U : Bits a → UnitaryOn (n+t)) (P : Bits a → Prop) (v z : Bits a → Space n)
    (δ : Bits a → ℝ) (hA : run A = multiplex (flat (n+t) a) U)
    (hs : ∀ i, P i → split (flat n t) (U i (ket (zeroBits (n+t)))) (zeroBits t) =
      (Real.sin (GridAmplification.angle p):ℂ) • v i)
    (hd : ∀ i, P i → ‖v i - z i‖ ≤ δ i) :
    ∃ (G : Circuit (n+t+a)) (R : Bits a → UnitaryOn (n+t)),
      G.length ≤ (2*p+1)*(A.length+9*(n+t)^4) ∧
      run G = multiplex (flat (n+t) a) R ∧
      ∀ i, P i → ‖R i (ket (zeroBits (n+t))) - clean n t (z i)‖ ≤
        (4*Real.pi+1)*(δ i+|1-‖z i‖|)+δ i := by sorry

theorem uniform (A : Circuit (n+t+a)) (U : Bits a → UnitaryOn (n+t))
    (c : Circuit n) (ψ : Space n) (P : Bits a → Prop) (v : Bits a → Space n)
    (lam : ℂ) (f : Bits a → Bits n → ℂ) (hA : run A = multiplex (flat (n+t) a) U)
    (hc : run c (ket (zeroBits n)) = ψ)
    (h : ∀ i, P i → ∀ x : Bits n, split (flat n t)
      (U i (ket (pack (flat n t) (zeroBits t) x))) (zeroBits t) = f i x • ket x)
    (hv : ∀ i, P i → ∀ x, ψ x * f i x = lam * v i x) :
    ∃ (d : Circuit (n+t+a)) (R : Bits a → UnitaryOn (n+t)),
      d.length ≤ c.length + A.length ∧ run d = multiplex (flat (n+t) a) R ∧
      ∀ i, P i → split (flat n t) (R i (ket (zeroBits (n+t)))) (zeroBits t) = lam • v i := by sorry

end FourierSchur.GridGrover

end
end

-- Linear Occupation Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fixed precision bookkeeping for the two bounded-base powers. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ComplexConjugate
namespace FourierSchur.LinearOccupationError
open FourierSchur.ElementaryFixed FourierSchur.ElementaryPower

def err (B : ℝ) (k : ℕ) := (B^k)⁻¹

def Near {p : ℕ} (B : ℝ) (k : ℕ) (x : C p) (z : ℂ) : Prop :=
  ‖cv x - z‖ ≤ err B k

structure Sized (B : ℝ) (p : ℕ) : Prop where
  lower : 16 ≤ B
  enough : 4 ≤ p
  scale : B^256 = 2^p

def round (p : ℕ) (z : ℂ) : C p := (quant p z.re, quant p z.im)
def csub {p : ℕ} (x y : C p) : C p := (x.1 - y.1, x.2 - y.2)
def starWord {p : ℕ} (x : C p) : C p := (x.1, 0 - x.2)

variable {p k l n : ℕ} {B : ℝ} {x y : C p} {z w : ℂ}

theorem Sized.one (s : Sized B p) : 1 ≤ B := by sorry

theorem Sized.pos (s : Sized B p) : 0 < B := by sorry

theorem Sized.pow (s : Sized B p) (a b : ℕ) (h : a ≤ b) : B^a ≤ B^b := by sorry

theorem Sized.anti (s : Sized B p) (h : k ≤ l) : err B l ≤ err B k := by sorry

theorem Sized.spend (s : Sized B p) (k l : ℕ) : B^l * err B (k+l) = err B k := by sorry

theorem Near.weaken (s : Sized B p) (h : Near B l x z) (hle : k ≤ l) : Near B k x z := by sorry

theorem Near.bound (s : Sized B p) (h : Near B k x z) (hz : ‖z‖ ≤ B^2) :
    ‖cv x‖ ≤ 2*B^2 := by sorry

theorem Sized.cap (s : Sized B p) : B^6 ≤ 2^p := by sorry

theorem Sized.big (s : Sized B p) : B^2 ≤ 2^p := by sorry

theorem Sized.round (s : Sized B p) (hz : ‖z‖ ≤ B^2) :
    Near B 255 (LinearOccupationError.round p z) z := by sorry

theorem Near.star (s : Sized B p) (h : Near B k x z) (hz : ‖z‖ ≤ B^2) :
    Near B k (starWord x) (conj z) := by sorry

theorem Near.mul (s : Sized B p) (h : Near B (k+3) x z) (g : Near B (k+3) y w)
    (hz : ‖z‖ ≤ B^2) (hw : ‖w‖ ≤ B^2) (hk : k+3 ≤ 256) :
    Near B k (cmul x y) (z*w) := by sorry

theorem Near.one_sub (s : Sized B p) (h : Near B k x z) (hz : ‖z‖ ≤ B^2) :
    Near B k (csub (one p) x) (1 - z) := by sorry

theorem Near.power (s : Sized B p) (u : BitVec n) (hz : ‖z‖ ≤ 1)
    (h : Near B (k+(l+1)) x z) (hu : (2:ℝ)^(4*n) ≤ B^l)
    (hk : k+(l+1) ≤ 256) : Near B k (cpow x u) (z^u.toNat) := by sorry

end FourierSchur.LinearOccupationError

end
end

-- Linear Occupation Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform square preparation and its exact amplitude. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.LinearOccupationUniform
open FourierSchur.Model FourierSchur.MPSCoordinates FourierSchur.MPS
open FourierSchur.GridCenters
open FourierSchur.ExactThree (ket zeroBits)

def indicator (w m j : ℕ) : ℝ := if kept w m j then 1 else 0

def mask (w m j k : ℕ) : ℂ := if kept w m j ∧ kept w m k then 1 else 0

def uniform (n w m : ℕ) : Space (n+n) :=
  plane n (fun j k => ((2*(w:ℂ))⁻¹) * mask w m j k)

theorem cardinal (N w m : ℕ) (hw : w ≤ m) (hm : m+w ≤ N) :
    ∑ i : Fin N, indicator w m i = 2*(w:ℝ) := by sorry

theorem mask_sq (w m j k : ℕ) : ‖mask w m j k‖^2 = indicator w m j * indicator w m k := by sorry

theorem norm_mask (n w m : ℕ) (hw : w ≤ m) (hm : m+w ≤ 2^n) :
    ‖plane n (mask w m)‖ = 2*(w:ℝ) := by sorry

theorem prepare (n w m : ℕ) (hn : 0 < n) (hw : w ≤ m) (hm : m+w ≤ 2^n) (hp : 0 < w) :
    ∃ c : Circuit (n+n), c.length ≤ planeCost n 0 ∧
      run c (ket (zeroBits (n+n))) = uniform n w m := by sorry

end FourierSchur.LinearOccupationUniform

end
end

-- Small Amplify Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix A.7. Amplifying a coherent induction isometry with local error -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace FourierSchur.SmallAmplify
open Model Real GridAmplification
open scoped InnerProductSpace
variable {n : ℕ} {E : Type} {p : ℕ}

def Reflects (D : UnitaryOn n) (X : E → Space n) : Prop :=
  (∀ x, D (X x) = X x) ∧ ∀ z, (∀ x, ⟪X x,z⟫_ℂ = 0) → D z = -z

def Marks (S : UnitaryOn n) (Y : E → Space n) : Prop :=
  (∀ y, S (Y y) = -Y y) ∧ ∀ z, (∀ y, ⟪Y y,z⟫_ℂ = 0) → S z = z

def Block (U : UnitaryOn n) (X Y : E → Space n) (p : ℕ) : Prop :=
  ∀ x y, ⟪Y x,U (X y)⟫_ℂ = (sin (angle p):ℂ) * ⟪Y x,Y y⟫_ℂ

theorem amplify (X Y : E → Space n) (h : ∀ x y, ⟪X x,X y⟫_ℂ = ⟪Y x,Y y⟫_ℂ)
    (U S D : UnitaryOn n) (hD : Reflects D X) (hS : Marks S Y)
    (hp : 1 ≤ p) (hU : Block U X Y p) (x : E) :
    (step U S D)^[p] (U (X x)) = Y x := by sorry

variable {δ : ℝ} {A U : UnitaryOn n}

def Near (A U : UnitaryOn n) (δ : ℝ) := ∀ x, ‖A x - U x‖ ≤ δ*‖x‖

theorem Near.inverse (h : Near A U δ) : Near A.symm U.symm δ := by sorry

theorem Near.next (h : Near A U δ) (x y : Space n) :
    ‖A x - U y‖ ≤ ‖x-y‖ + δ*‖y‖ := by sorry

theorem Near.step_bound (h : Near A U δ) (S D : UnitaryOn n) (x y : Space n) :
    ‖step A S D x - step U S D y‖ ≤ ‖x-y‖ + 2*δ*‖y‖ := by sorry

theorem Near.stability (h : Near A U δ) (S D : UnitaryOn n) (x : Space n) (k : ℕ) :
    ‖(step A S D)^[k] (A x) - (step U S D)^[k] (U x)‖ ≤ (2*k+1)*δ*‖x‖ := by sorry

theorem circuit (X Y : E → Space n) (h : ∀ x y, ⟪X x,X y⟫_ℂ = ⟪Y x,Y y⟫_ℂ)
    (a s d : Circuit n) (hD : Reflects (run d) X) (hS : Marks (run s) Y)
    (hp : 1 ≤ p) (hU : Block U X Y p) (ha : Near (run a) U δ) :
    ∃ c : Circuit n, c.length = (2*p+1)*a.length+p*(s.length+d.length) ∧
      ∀ x, ‖run c (X x) - Y x‖ ≤ (2*p+1)*δ*‖X x‖ := by sorry

end FourierSchur.SmallAmplify

end
end

-- C One Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. Lowering a causal plan to one- and two-qubit gates. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneProgram
open Model NandCompiler BitCircuit COneFlow COneAddress COneMachine COneTree

variable {X I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m L s t : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}
  (p : Plan input out s t B S) (a : ℕ)

def coin (i : Fin m) : Fin (width (Prob L)+1+a) → Addr p a :=
  Fin.append (Fin.append (pr p a) (fun _ : Fin 1 => dst p a i)) (aux p a)

theorem coin_inj (i : Fin m) : Function.Injective (coin p a i) := by sorry

theorem read_join {r u : ℕ} (x : Bits r) (y : Bits u) :
    Fin.append x y = join x y := by sorry

theorem coin_read (i : Fin m) (x : X) (z : Bits m) :
    mark p a x z i ∘ coin p a i =
      join (join (code (out x z i)) (fun _ : Fin 1 => z i)) (zeros a) := by sorry

theorem coin_frame (i : Fin m) (x : X) (z : Bits m) (b : Bool)
    (l : Addr p a) (hl : ∀ j, coin p a i j ≠ l) :
    mark p a x (Function.update z i b) i l = mark p a x z i l := by sorry

variable (r : Circuit (width (Prob L)+1+a)) (f : Prob L → Bool → ℂ)

def Rotates : Prop := ∀ v, run r (ket (join (join (code v) (zeros 1)) (zeros a))) =
  ∑ b : Bool, f v b • ket (join (join (code v) (fun _ : Fin 1 => b)) (zeros a))

theorem turn (hr : Rotates a r f) (i : Fin m) :
    ∃ c : Circuit (width I + m + scratch p a), c.length = r.length ∧
      ∀ x z, z i = false → run c (ket (view (layout p a) (mark p a x z i))) =
        ∑ b : Bool, f (out x z i) b •
          ket (view (layout p a) (mark p a x (Function.update z i b) i)) := by sorry

theorem step (hr : Rotates a r f) (i : Fin m) :
    ∃ c : Circuit (width I + m + scratch p a),
      c.length ≤ 2*(192*t+width (Prob L))+r.length+(192*t+width S) ∧
      ∀ x z, z i = false → run c (ket (view (layout p a) (stage p a x z i.val))) =
        ∑ b : Bool, f (out x z i) b •
          ket (view (layout p a) (stage p a x (Function.update z i b) (i.val+1))) := by sorry

theorem history (k : ℕ) (hk : k ≤ m) :
    ∃ c : Circuit (width I + m + scratch p a),
      c.length ≤ (192*s+width B+width S)+k*(192*t+width S) ∧
      ∀ x z, run c (ket (view (layout p a) (blank p a x z))) =
        ket (view (layout p a) (stage p a x z k)) := by sorry

theorem forward (hr : Rotates a r f) (k : ℕ) (hk : k ≤ m) :
    ∃ c : Circuit (width I + m + scratch p a),
      c.length ≤ (192*s+width B+width S)+
        k*(2*(192*t+width (Prob L))+r.length+(192*t+width S)) ∧
      ∀ x, run c (ket (view (layout p a) (blank p a x (zeros m)))) =
        ∑ z : Bits k, branch (fun y i => f (out x y i)) k z •
          ket (view (layout p a) (stage p a x (extend z) k)) := by sorry

theorem compile (hr : Rotates a r f) :
    ∃ c : Circuit (width I + m + scratch p a),
      c.length ≤ 2*(192*s+width B+width S)+
        m*(2*(192*t+width (Prob L))+r.length+2*(192*t+width S)) ∧
      ∀ x, run c (ket (join (join (code (input x)) (zeros m)) (zeros (scratch p a)))) =
        ∑ z : Bits m, branch (fun y i => f (out x y i)) m z •
          ket (join (join (code (input x)) z) (zeros (scratch p a))) := by sorry

end FourierSchur.COneProgram

end
end

-- C Two Circuit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Unrolling the causal computation into one circuit with shared gates -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoCircuit
open BitCircuit RoutingCircuit COneFlow Model
variable {X I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m L s t G : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}

include B S in
theorem unroll (p : Plan input out s t B S) :
    From (fun z : X × Bits m => (input z.1,z.2))
      (fun z => out z.1 z.2) (s+m*t+m*t) := by sorry

theorem fixed {cond : X → Bits m → Fin m → ℝ} (h : CTwoResult input cond L G) :
    ∃ f : (I × Bits m) → Fin m → Prob L,
      HasCost f ((m+1)*(3*G)) ∧
      (∀ x (z z' : Bits m) (i : Fin m), (∀ j, j < i → z j = z' j) → f (input x,z) i = f (input x,z') i) ∧
      ∀ x z i, |val (f (input x,z) i) - cond x z i| ≤ ((2:ℝ)^L)⁻¹ ^ 12 := by sorry

end FourierSchur.CTwoCircuit

end
end

-- Count Layout
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Inserting a subcircuit with local zero scratch into any chosen
layout with a sufficient number of extra wires. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountLayout
open Model Control
open ExactThree (zeroBits)

variable {N n a k b : ℕ}

def embed (e : Layout N n b) : Space n →ₗᵢ[ℂ] Space N :=
  (split e).symm.toLinearIsometry.comp (zeroBlock n b)

theorem block (e : Layout N n b) (v : Space n) (t : Bits b) :
    split e (embed e v) t = if t = zeroBits b then v else 0 := by sorry

theorem promote_block {d : ℕ} (e : Layout N n b) (s : Layout b a d)
    (v : Space n) (y : Bits d) :
    split (promote e s) (embed e v) y =
      if y = zeroBits d then clean n a v else 0 := by sorry

theorem pad (U : UnitaryOn n) (c : Circuit (n+a))
    (h : ∀ v : Space n, run c (clean n a v) = clean n a (U v))
    (e : Layout N n b) (hab : a ≤ b) :
    ∃ d : Circuit N, d.length = c.length ∧ ∀ v : Space n,
      run d (embed e v) = embed e (U v) := by sorry

theorem active (e : Layout N n b) (c : Circuit n) (v : Space n) :
    run (place e c) (embed e v) = embed e (run c v) := by sorry

def append (n k b : ℕ) : Layout (n+(k+b)) (n+k) b :=
  promote (flat n (k+b)) (flat k b)

theorem regroup (v : Space n) (k b : ℕ) :
    clean n (k+b) v = embed (append n k b) (clean n k v) := by sorry

theorem sandwich {z : ℂ} (hz : ‖z‖ = 1)
    (U : UnitaryOn (n+k)) (c : Circuit (n+(k+b)))
    (h : ∀ v : Space (n+k), run c (embed (append n k b) v) = embed (append n k b) (U v))
    (d : Circuit k) (v : Space n) (w : Space k)
    (hv : ‖v‖ ≤ 1) {δ ε : ℝ} (hd : ‖run d (ExactThree.ket (zeroBits k)) - w‖ ≤ ε)
    (he : ‖U (CountVacuum.tensor v w) - z • CountVacuum.tensor v w‖ ≤ δ) :
    let f := place (append n k b) (CountErase.high n d)
    ‖run (f ++ c ++ dagger f) (clean n (k+b) v) -
      z • clean n (k+b) v‖ ≤ ε + δ + ε := by sorry

end FourierSchur.CountLayout

end
end

-- Grid Dyson
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Initial-value normalization in Lemma G.3

The shifted characteristic gives a solution with data at −1. Right
multiplication by its value at zero inverted gives an actual solution
of the truncated Dyson equation. The approximation theorems can also
be applied to any independently constructed solution.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace FourierSchur.GridSymbol

open FreeWords GridPrimitive PowerSeries Set

variable {ι : Type} {A E : ℕ → Field ι} {U Y : ℝ → Series ι}
  {L k : ℕ} {B M ν r ρ : ℝ}

/-- The truncated Dyson equation for an amplitude generator Y. -/
structure Dyson (L : ℕ) (hρ : 0 < ρ) (Y U : ℝ → Series ι) : Prop where
  initial : U 0 = 1
  derivative : let _ := jetNormedRing ι L hρ
               let _ := jetNormedAlgebra ι L hρ
               ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt (fun x => cut L (U x))
                 (cut L (Y t) * cut L (U t)) t
  continuous : let _ := jetNormedRing ι L hρ
               ContinuousOn (fun x => cut L (U x)) (Icc 0 1)

def Origin (L : ℕ) (ν : ℝ) (A : ℕ → Field ι) (Y : ℝ → Series ι) : Prop :=
  ∀ t ∈ Ico (0:ℝ) 1, specialize L A t (ν*t) 0 = cut L (Y t)

theorem Constructed.trajectory (he : Constructed L L k ν B r M A E)
    (hρ : 0 < ρ) (t : ℝ) :
    let _ := jetNormedRing ι L hρ
    let _ := jetNormedAlgebra ι L hρ
    HasDerivAt (fun x => specialize L E x (ν*x) 0)
      (specialize L A t (ν*t) 0 * specialize L E t (ν*t) 0) t := by sorry

theorem Constructed.exists_dyson (he : Constructed L L k ν B r M A E)
    (hρ : 0 < ρ) (ho : Origin L ν A Y) : ∃ U, Dyson L hρ Y U := by sorry

theorem SeedBounds.control (ha : SeedBounds L B A) (h : Params L k ν B r)
    (hm : B ≤ M) (n : ℕ) (hn : 0 < n) (hn' : n ≤ L) :
    Expansion (4*L) B r n True (M^n) (A n) := by sorry

theorem Constructed.dynamics (he : Constructed L L k ν B r M A E)
    (ha : SeedBounds L B A) (h : Params L k ν B r) (hm : B ≤ M)
    {hρ : 0 < ρ} (hs : ρ*M ≤ 1/8) (ho : Origin L ν A Y) (hu : Dyson L hρ Y U) :
    Dynamics hρ L ν E A U := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Parameters
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Explicit polynomial scales for the grid estimate

For seed bound L^c the auxiliary radius is L^(-(2c+10)).
All bounds are independent of the oscillation frequency.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSymbol

variable {L k c D H : ℕ} {ν : ℝ}

def growth (L c : ℕ) : ℝ := (L:ℝ)^(2*c+10)

theorem growth_base (hL : 4 ≤ L) (c : ℕ) :
    (1024:ℝ) * L^2 * ((L:ℝ)^c)^2 ≤ growth L c := by sorry

theorem growth_dominates (hL : 4 ≤ L) (c : ℕ) :
    (L:ℝ)^c ≤ growth L c := by sorry

theorem growth_bound (hL : 4 ≤ L) (c : ℕ) :
    48*((L:ℝ)+1)*(↑(4*L:ℕ)+1)*(L:ℝ)^c ≤ growth L c := by sorry

theorem growth_params (hL : 4 ≤ L) (hk : 0 < k) (hν : 0 ≤ ν) (c : ℕ) :
    Params L k ν ((L:ℝ)^c) (growth L c)⁻¹ := by sorry

theorem growth_small (hL : 4 ≤ L) (hD : 2*c+12 ≤ D) :
    ((L:ℝ)^D)⁻¹ * growth L c ≤ 1/8 := by sorry

theorem growth_grid (hL : 4 ≤ L) (c : ℕ) :
    4*Real.exp (4*2) * (2*((growth L c)⁻¹)⁻¹^(2*L)) ≤ (L:ℝ)^((4*c+28)*L) := by sorry

theorem growth_order (hL : 4 ≤ L) (hD : 2*c+12 ≤ D) (hH : D+5 ≤ H) :
    ((L:ℝ)^H)⁻¹ ≤ (growth L c)⁻¹ := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed Modes
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Cut off input modes before applying the coefficient calculus

Only values of the input derivatives in the interval of (G.1) enter the estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords Finset
variable {ι : Type*} {L : ℕ} {B P : ℝ}

def clipped (L : ℕ) (f : ℝ → ℂ) := (fun t => (GridCutoff.g L t : ℂ)) * f

theorem clipped_profile (hL : 4 ≤ L) (hP : 0 ≤ P) (hB : max ((L:ℝ)^4) P ≤ B)
    (f : ℝ → ℂ) (hs : ContDiff ℝ (4*L:ℕ) f)
    (hb : ∀ p ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖iteratedDeriv p f t‖ ≤ P^(p+1)) :
    Profile (4*L) B True (((4*L:ℕ)+1:ℝ)*(L:ℝ)^4*P) (clipped L f) := by sorry

theorem marked_modes (hL : 4 ≤ L) (hP : 0 ≤ P) (hB : max ((L:ℝ)^4) P ≤ B)
    (c : ι → ℝ → ℝ → ℝ) (f : ι → ℤ → ℝ → ℂ)
    (hs : ∀ i m, m ∈ Icc (-1:ℤ) 1 → ContDiff ℝ (4*L:ℕ) (f i m))
    (hc : ∀ i t θ, (c i t θ:ℂ) = ∑ m ∈ Icc (-1:ℤ) 1, phase m θ * f i m t)
    (hb : ∀ i, ∀ m ∈ Icc (-1:ℤ) 1, ∀ p ≤ 4*L, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖iteratedDeriv p (f i m) t‖ ≤ P^(p+1)) (i : ι) :
    Bound (4*L) B 1 True (markedCost (4*L) ((L:ℝ)^4) (3*P))
      (fun t θ _ => factor (GridCutoff.g L) c t θ i • letter i) := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Seed Monomial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Multiplicative cost of a word with the first marked factor removed -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace FourierSchur.GridSeed
open GridSymbol FreeWords
variable {ι : Type*} {N n : ℕ} {B C G a : ℝ} {f g₁ : GridSymbol.Field ι}

def budget (N : ℕ) (G C : ℝ) := ((N:ℝ)+1)*leafCost N G C

theorem budget_pos (N : ℕ) (hg : 1 ≤ G) (hc : 1 ≤ C) : 0 < budget N G C := by sorry

theorem bound_cons {p q r : Prop} (hB : 0 ≤ B)
    (hf : Bound N B 1 p (leafCost N G C) f)
    (hg : Bound N B n q (budget N G C ^ n) g₁) (hr : r → p ∨ q) :
    Bound N B (n+1) r (budget N G C ^ (n+1)) (f*g₁) := by sorry

variable (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (ha : |a| ≤ 1) (hB : 0 ≤ B) (hG : 1 ≤ G) (hC : 1 ≤ C)
    (hm : ∀ i, Bound N B 1 True (markedCost N G C)
      (fun t θ _ => factor g c t θ i • letter i))

include ha hB hm in
theorem bound_full_marked (i : ι) :
    Bound N B 1 False (leafCost N G C)
      (fun t θ w => (((a:ℂ)+w)*factor g c t θ i) • letter i) := by sorry

include ha hB hG hC hm

theorem bound_body (l : List (Tag ι)) :
    Bound N B l.length False (budget N G C ^ l.length)
      (fun t θ w => body (fun j => ((a:ℂ)+w)*factor g c t θ j) l) := by sorry

theorem bound_delta (l : List (Tag ι)) :
    Bound N B l.length True (budget N G C ^ l.length)
      (fun t θ w => delta (factor g c t θ) ((a:ℂ)+w) l) := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Quartic Operator
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Appendix G. Direct operator estimate for quartic trees, including an empty alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace FourierSchur.GridSymbol
open GridSeed Pulse FreeWords Duhamel DuhamelAllL DuhamelRemainder DuhamelQuartic DuhamelPower Set
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : ι → End E} (F : Flow Y) {L p : ℕ} {s A Z : ℝ}

theorem empty_quartic [IsEmpty ι] (l : List (ℝ × Pulse.Tree ι)) (w : Word ι)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (quarticEval l Y (y (u^4))) (u^4)) :
    evolve F w s (y 0) = y (s^4) := by sorry

theorem quartic_operator (b m d : ℕ) (hL : 4 ≤ L)
    (hs : |s| ≤ ((L:ℝ)^(exponent b m d A Z))⁻¹)
    (w : Word ι) (hw : w.length ≤ L^b) (hc : charge id w ≤ (L:ℝ)^b)
    (l : List (ℝ × Pulse.Tree ι)) (ht : ∀ r ∈ l, leaves r.2 = 4)
    (hm : mass (quarticY l) ≤ (L:ℝ)^b)
    (he : weight L ((L:ℝ)^d)⁻¹ (series w - ideal (quarticY l)) ≤ ((L:ℝ)^(2*L))⁻¹)
    (y : ℝ → E) (hy : ∀ u, |u| ≤ |s| → HasDerivAt y (quarticEval l Y (y (u^4))) (u^4))
    (h : ∀ u, |u| ≤ |s| → Moment F L (L^b) ((L:ℝ)^m)⁻¹
      (Real.exp (Z*L)) ((L:ℝ)^m) u (y (u^4))) :
    ‖evolve F w s (y 0) - y (s^4)‖ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.GridSymbol

end
end

-- Grid Seed Degree
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. Actual word degree of the seed quotient, including at x = 0 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open FreeWords Pulse DuhamelPower PowerSeries
variable {ι : Type*}

theorem body_degree (b : ι → ℂ) (l : List (Tag ι)) :
    DuhamelDynkin.Pure l.length (body b l) := by sorry

theorem delta_degree (b : ι → ℂ) (x : ℂ) (l : List (Tag ι)) :
    DuhamelDynkin.Pure l.length (delta b x l) := by sorry

theorem reduced_degree (b : ι → ℂ) (x : ℂ) {n : ℕ} {P : Poly (Tag ι)}
    (h : DuhamelDynkin.Pure n P) : DuhamelDynkin.Pure n (reduced b x P) := by sorry

theorem amplitude_degree (k : ℕ) (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)
    (v : Word (Tag ι)) (t θ : ℝ) (w : ℂ) :
    Homogeneous (specialize (amplitude k a g c v) t θ w) := by sorry

end FourierSchur.GridSeed

end
end

-- Grid Seed Exact
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # G.3. The actual seeds have the prescribed constant and exact expansion -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.GridSeed
open Pulse FreeWords DuhamelPower PowerSeries

variable {ι : Type*} (a : ℝ) (g : ℝ → ℝ) (c : ι → ℝ → ℝ → ℝ)

def linearA (l : List ι) := amplitude 1 a g c (linear l)

def quarticA (l : List (ℝ × Pulse.Tree ι)) := amplitude 4 a g (fun _ _ _ => 1) (quartic l)

theorem linear_expansion (l : List ι) (L : ℕ) (t θ w : ℝ) :
    (↑(run (pulseUnit L) (linearSeed g c l t θ (a+w) w)) : Jet ι L) =
      1 + (((a+w)*w^1:ℝ):ℂ) • cut L (specialize (linearA a g c l) t θ w) := by sorry

theorem quartic_expansion (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4)
    (L : ℕ) (t θ w : ℝ) :
    (↑(run (pulseUnit L) (bracketSeed g l t θ (a+w) w)) : Jet ι L) =
      1 + (((a+w)*w^4:ℝ):ℂ) • cut L (specialize (quarticA a g l) t θ w) := by sorry

theorem linearY_smul (x : ℝ) (b : ι → ℝ) (l : List ι) :
    linearY l (fun i => x*b i) = (x:ℂ) • linearY l b := by sorry

theorem linear_constant (l : List ι) (ha : 0 < a) (t θ : ℝ) :
    specialize (linearA a g c l) t θ 0 =
      C ((g t:ℂ) • linearY l (fun i => c i t θ)) * X^1 := by sorry

theorem quartic_constant (l : List (ℝ × Pulse.Tree ι)) (hl : ∀ r ∈ l, leaves r.2 = 4)
    (ha : 0 < a) (t θ : ℝ) :
    specialize (quarticA a g l) t θ 0 = C ((g t:ℂ) • quarticY l) * X^4 := by sorry

end FourierSchur.GridSeed

end
end

-- Count Quant
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! E.2. A fixed scalar is addressed by two compile-time words.
The square-grid shear estimate is monotone in its matrix dimension. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CountQuant
open ShearGatesWords ShearGatesNumbers ShearGatesDigits CountScalar
open ElementaryFixed FiniteShears
open scoped Matrix.Norms.L2Operator

def words (q : ℕ) (z : ℂ) : Block 1 (2*q+4) :=
  (fun _ _ => quant q z.re, fun _ _ => quant q z.im)

def rounded (q : ℕ) (z : ℂ) := decode q (words q z)

theorem words_value (q : ℕ) (z : ℂ) :
    rounded q z = cv (quant q z.re,quant q z.im) • (1 : Mat 1) := by sorry

theorem error (q : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rounded q z - op z‖ ≤ Grid.spacing (2^q) ^ 2 := by sorry

theorem mono {n l : ℕ} {h : ℝ} (hh : 0 ≤ h) (hn : 1 ≤ n) :
    squaredBound 1 l h ≤ squaredBound n l h := by sorry

def bound (κ l : ℕ) := (2000:ℝ)*((l:ℝ)+1)^2 / 2^κ

theorem decay (κ l : ℕ) :
    squaredBound 1 l (Grid.spacing (2^(2*κ))) ≤ bound κ l ^ 2 := by sorry

end FourierSchur.CountQuant

end
end

-- Shear Gates Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Exact in-place execution with the control retained

An arbitrary fixed-width control preparation is computed inside both
Boolean DAGs. Bennett's in-place construction runs and uncomputes the
DAGs. The whole ambient bit space is addressed bijectively.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace FourierSchur.ShearGatesPhysical

open BitCircuit ShearGatesNumbers ShearGatesWords ShearGatesCost FiniteShears
open NandCompiler Model

variable {n q p w b s u t : ℕ}

abbrev Plane (n q : ℕ) := Block n q × Block n q
abbrev Label (n q : ℕ) := GridCode n q × GridCode n q

def identify (n q : ℕ) : Plane n q ≃ Label n q :=
  Equiv.prodCongr (grid n q).toEquiv (grid n q).toEquiv

def relative (F : Block n p → Mat n) (q : ℕ) : Equiv.Perm (Reg n p q) where
  toFun z := (z.1, (identify n q).symm (finitePermutation (2^q) (F z.1) (identify n q z.2)))
  invFun z := (z.1, (identify n q).symm ((finitePermutation (2^q) (F z.1)).symm (identify n q z.2)))
  left_inv z := by simp
  right_inv z := by simp

theorem one_inverse (hq : 1 ≤ q) (hw : b+1+q ≤ w) (t : Bool)
    (a : Block n p) (z : Plane n q) :
    identify n q (pull w b t (a,z)).2 =
      ThreeModular.rotate (displacement (2^q) (operator t (decode b a))) (identify n q z) := by sorry

theorem execute_eq (hq : 1 ≤ q) (hw : b+1+q ≤ w) :
    execute (n:=n) (p:=p) (q:=q) w b = relative (decode b) q := by sorry

def retain (g : Block n p → Block n u) (f : Reg n u q → Reg n u q) (z : Reg n p q) :
    Reg n p q := (z.1,(f (g z.1,z.2)).2)

theorem retain_cost {g : Block n p → Block n u} {f : Reg n u q → Reg n u q}
    (hg : HasCost g t) (hf : HasCost f s) :
    HasCost (retain g f) (t + s) := by sorry

theorem forward_retained (g : Block n p → Block n u) (F : Block n u → Mat n) :
    (relative (F ∘ g) q : Reg n p q → Reg n p q) = retain g (relative F q) := by sorry

theorem backward_retained (g : Block n p → Block n u) (F : Block n u → Mat n) :
    ((relative (F ∘ g) q).symm : Reg n p q → Reg n p q) = retain g (relative F q).symm := by sorry

theorem relative_cost (hu : 1 ≤ u) (hq : 1 ≤ q) (hw : b+1+q ≤ w)
    (hm : HasCost (ModularProduct.product (n:=n) (p:=w)) s)
    {g : Block n p → Block n u} (hg : HasCost g t) :
    HasCost (relative (decode b ∘ g) q) (t + 57 * unitCost n w s) ∧
    HasCost (relative (decode b ∘ g) q).symm (t + 57 * unitCost n w s) := by sorry

scoped instance finiteBits (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv _ (BitVec.equivFin (m:=w)).toEquiv.symm

theorem card_block (n w : ℕ) :
    Fintype.card (Block n w) = 2^width (Block n w) := by sorry

def codes (n p q : ℕ) : Reg n p q ≃ Bits (width (Reg n p q)) :=
  Equiv.ofBijective code (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Encoding.inj, ?_⟩
    change Fintype.card (Block n p × (Block n q × Block n q)) =
      Fintype.card (Fin (width (Block n p) + (width (Block n q) + width (Block n q))) → Bool)
    rw [Fintype.card_prod, show Fintype.card (Block n q × Block n q) =
        Fintype.card (Block n q) * Fintype.card (Block n q) from Fintype.card_prod _ _,
      card_block n p, card_block n q, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      pow_add, pow_add])

def bitPerm (F : Block n p → Mat n) (q : ℕ) : Equiv.Perm (Bits (width (Reg n p q))) :=
  ((codes n p q).symm.trans (relative F q)).trans (codes n p q)

theorem bitPerm_code (F : Block n p → Mat n) (x : Reg n p q) :
    bitPerm F q (code x) = code (relative F q x) := by sorry

theorem bitPerm_inverse (F : Block n p → Mat n) (x : Reg n p q) :
    (bitPerm F q).symm (code x) = code ((relative F q).symm x) := by sorry

def Physical (q : ℕ) (F : Block n p → Mat n) (B : ℝ) : Prop :=
  ∃ a : ℕ, (a:ℝ) ≤ B ∧ ∃ c : Circuit (width (Reg n p q) + a),
    (c.length:ℝ) ≤ B ∧ ((dagger c).length:ℝ) ≤ B ∧
    Bennett.BothWays c (bitPerm F q) ∧
    ∀ S : Submodule ℂ (Space (width (Reg n p q))),
      CleanImplements c S ((quantum (bitPerm F q)).toLinearIsometry.comp S.subtypeₗᵢ) 0

theorem compile {F : Block n p → Mat n}
    (h₁ : HasCost (relative F q) t) (h₂ : HasCost (relative F q).symm t)
    {B : ℝ} (h : ((384*t + 4*width (Reg n p q) : ℕ) : ℝ) ≤ B) :
    Physical q F B := by sorry

end FourierSchur.ShearGatesPhysical

end
end

-- Shear Gates Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Correctness of the fixed-width control computation

No range promise is imposed on intermediate integer arithmetic. On
promised inputs the final signed word fits, so decoding recovers the
dyadic polynomial approximation to the controlled unitary.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.ShearGatesAccuracy

open Finset NormedSpace ShearGatesDigits ShearGatesWords ShearGatesNumbers ShearGatesHorner
open ShearGatesTaylor
open scoped Matrix.Norms.L2Operator

variable {n w p b d κ : ℕ}

theorem entry_norm (A : Mat n) (i j : Fin n) : ‖A i j‖ ≤ ‖A‖ := by sorry

theorem integer_bound (X : ZPair n) (h : ‖scaled b X‖ ≤ 2) (i j : Fin n) :
    ‖gauss X i j‖ ≤ (2:ℝ)^b * 2 := by sorry

theorem word_exact (hw : b+3 ≤ w) (z : ℤ) (h : |(z:ℝ)| ≤ (2:ℝ)^b * 2) :
    (BitVec.ofInt w z).toInt = z := by sorry

theorem no_wrap (hw : b+3 ≤ w) (X : ZPair n) (h : ‖scaled b X‖ ≤ 2) :
    decode b (pack w X) = scaled b X := by sorry

def target (d : ℕ) (x : Block n p) : Mat n := exp (Complex.I • decode d x)

theorem control_error [NeZero n] (hw : precision κ d + 3 ≤ w) (x : Block n p)
    (hh : IsSelfAdjoint (decode d x)) (hm : ‖decode d x‖ ≤ 1) :
    target d x ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
    ‖control κ d w x - target d x‖ ≤ ((2:ℝ)⁻¹ ^ κ)^2 := by sorry

end FourierSchur.ShearGatesAccuracy

end
end

-- Twist Fixed Asymptotic
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The transverse limits following (F.5)
An explicit endpoint estimate compares the regularized E(x) to the
truncated transports used in the two comparison arguments.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistFixed

open Set Filter Topology FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.TwistData FourierSchur.TwistSignal FourierSchur.TwistFrame
open FourierSchur.TwistFlow FourierSchur.TwistNear FourierSchur.TwistRectangle
open FourierSchur.TwistScale FourierSchur.ConnectionCommute

variable {A : Type*} [CStarAlgebra A] {X Y : Signal A}
  {x u : ℝ} {V : ℝ → A} {D F G H : A} {E : ℝ → A}

theorem cut_error (hx : 0 < x) (h : Flow (Ioo 0 x) (across X Y x) V)
    (he : Tendsto (cut X Y V x) (𝓝[>] 0) (𝓝 D)) (hu : u ∈ Ioc 0 (x/2)) :
    ‖cut X Y V x u - D‖ ≤ (cost X+cost Y)*(u + 2*(u/x)) := by sorry

theorem track (hE : ∀ x > (0:ℝ), Transverse X Y x (E x)) (s : ℝ → ℝ)
    (hs : ∀ t ≥ (4:ℝ), a t ≤ s t) :
    ∃ U : ℝ → ℝ → A, (∀ᶠ t in atTop, Flow (Icc (b t) (s t-b t)) (across X Y (s t)) (U t)) ∧
      Near (fun t => cut X Y (U t) (s t) (b t)) (fun t => E (s t)) := by sorry

theorem small_limit (hE : ∀ x > (0:ℝ), Transverse X Y x (E x)) (hf : Phi X.value Y.value F) :
    Tendsto (fun x => E x - trim X.value Y.value F x) (𝓝[>] 0) (𝓝 0) := by sorry

theorem large_limit (hE : ∀ x > (0:ℝ), Transverse X Y x (E x))
    (hf : X.limit F) (hh : Y.limit H) (hg : Phi X.b Y.b G) :
    Tendsto (fun x => E x - star H * trim X.b Y.b G x * F) atTop (𝓝 0) := by sorry

end FourierSchur.TwistFixed

end
end

-- Holomorphic Continuation
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Lemma F.4. Holomorphic extension of each connection

Both kinds of regularized transport have the same real-axis orientation:
the outgoing frame times the adjoint of the incoming frame.  On the complex
domain the second factor is the adjoint of the reflected continuation.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.HolomorphicContinuation

open Set Filter Topology
open scoped ComplexConjugate
open FourierSchur.ModeDecomposition FourierSchur.Connection FourierSchur.Infinity
open FourierSchur.HolomorphicGauge FourierSchur.HolomorphicLimit
open FourierSchur.HolomorphicSeries FourierSchur.HolomorphicConnection
open FourierSchur.HolomorphicEndpoint FourierSchur.HolomorphicModes
open FourierSchur.Transport (Ω)

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι] {F G : ℝ → A}
variable {K C M : ℝ} {B H D N : A} {E : ι → A} {n : ι → ℤ}

structure Extends (K M : ℝ) (F : ℝ → A) : Prop where
  continuation : ∃ S : ℂ → A, Bounded K M S ∧ ∀ h ∈ Ioo (-2:ℝ) 2, S h = F h
  unit : ∀ h ∈ Ioo (-2:ℝ) 2, F h ∈ unitary A
  zero : F 0 = 1

theorem Extends.mono (hf : Extends K C F) (h : C ≤ M) : Extends K M F := by sorry

theorem Extends.mul (hf : Extends K C F) (hg : Extends K M G) :
    Extends K (C+M) (fun h => F h * G h) := by sorry

theorem Extends.adjoint (hf : Extends K C F) : Extends K C (fun h => star (F h)) := by sorry

theorem finish {U V : ℂ → A} {R T : ℝ → ℝ → A} {q : ℝ → ℝ}
    (hu : Bounded K M U) (hv : Bounded K M V) (hq : Tendsto q atTop (𝓝[>] 0))
    (hf : ∀ h ∈ Ioo (-2:ℝ) 2, Tendsto (transport (R h) (T h)) (𝓝[>] 0) (𝓝 (F h)))
    (hr : ∀ h ∈ Ioo (-2:ℝ) 2, Tendsto (fun s => R h (q s)) atTop (𝓝 (U h)))
    (ht : ∀ h ∈ Ioo (-2:ℝ) 2, Tendsto (fun s => T h (q s)) atTop (𝓝 (V h)))
    (hunit : ∀ h ∈ Ioo (-2:ℝ) 2, F h ∈ unitary A) (h0 : F 0 = 1) :
    Extends K (M+M) F := by sorry

variable [Nontrivial A]

theorem full_endpoint {G R U : ℝ → ℂ → A} (hK : 2 ≤ K) (hB : IsSelfAdjoint B) (hb : ‖B‖ ≤ K)
    (hr : Expansion K C B G R) (hu : Radial K G U) :
    ∃ F : ℂ → A, Bounded K (C+8*K+1) F ∧ ∀ h ∈ Ioo (-2:ℝ) 2, (∀ s > 0, U s h ∈ unitary A) →
      Tendsto (fun s => anchor B s h * U s h) atTop (𝓝 (F h)) := by sorry

variable [FiniteDimensional ℂ A]

theorem phi_end (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
    (hnH : ‖H‖ ≤ K) (hnD : ‖D‖ ≤ K) :
    ∃ S : ℂ → A, Bounded K (2*K+(budget K+8*K+1)) S ∧
      ∀ h ∈ Ioo (-2:ℝ) 2, ∀ V, PhiODE H D h V →
        Tendsto (fun s => stripped (residue h H) V (Real.exp (-s)/2)) atTop (𝓝 (S h)) := by sorry

theorem extend_phi (hK : 2 ≤ K) (hH : IsSelfAdjoint H) (hD : IsSelfAdjoint D)
    (hnH : ‖H‖ ≤ K) (hnD : ‖D‖ ≤ K) (hf : Phi H D F) : Extends K (3000*K^2) F := by sorry

theorem extend_twist (hK : 2 ≤ K) (hE : Resolution E) (hc : (Fintype.card ι:ℝ) ≤ Real.exp K)
    (hH : IsSelfAdjoint H) (hnH : ‖H‖ ≤ K) (hnN : ‖number E n‖ ≤ K) (hnB : ‖mode E n H 0‖ ≤ K)
    (hf : Twist H (number E n) (mode E n H 0) F) : Extends K (3000*K^2) F := by sorry

end FourierSchur.HolomorphicContinuation

end
end

-- Twist Tree Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.3. Site trees on a fixed mixed word space

The support is computed from the ordered leaves. A blank has no site,
and a valid tree uses each nonblank site at most once.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open Finset HilbertConnection MixedConnection TwistSites

inductive Site (S : Type*) where
  | empty
  | leaf (a : S)
  | node (l r : Site S)

variable {S α : Type*}

def Site.leaves : Site S → List S
  | .empty => []
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

def Site.Valid (t : Site S) := t.leaves.Nodup

variable [DecidableEq S]

def Site.support (t : Site S) : Finset S := t.leaves.toFinset

@[simp] theorem Site.support_node (a b : Site S) :
    (a.node b).support = a.support ∪ b.support := by sorry

@[simp] theorem Site.support_empty : (Site.empty : Site S).support = ∅ := by sorry

@[simp] theorem Site.valid_node {a b : Site S} :
    (a.node b).Valid ↔ a.Valid ∧ b.Valid ∧ Disjoint a.support b.support := by sorry

def Site.comb : List S → Site S
  | [] => .empty
  | a :: xs => .node (.leaf a) (comb xs)

omit [DecidableEq S] in
@[simp] theorem Site.leaves_comb (l : List S) : (Site.comb l).leaves = l := by sorry

variable [Fintype S] [Fintype α] [DecidableEq α] [Nonempty α]
  {I : Finset α} (d : S → Bool) (h : ℝ) (t : Tree I)

def cut (A B : Finset S) : Op (Space S α) :=
  if hab : Disjoint A B then (exists_product d hab h t).choose else 1

theorem cut_product {A B : Finset S} (hab : Disjoint A B) :
    Product d A B h t (cut d h t A B) := by sorry

theorem cut_unique {A B : Finset S} {U : Op (Space S α)} (hab : Disjoint A B)
    (hu : Product d A B h t U) : cut d h t A B = U := by sorry

theorem cut_unitary (A B : Finset S) : cut d h t A B ∈ unitary _ := by sorry

def eval : Site S → Op (Space S α)
  | .empty => 1
  | .leaf _ => 1
  | .node l r => eval r * eval l * cut d h t l.support r.support

theorem eval_unitary (a : Site S) : eval d h t a ∈ unitary _ := by sorry

theorem eval_empty_left (a : Site S) : eval d h t (.node .empty a) = eval d h t a := by sorry

theorem eval_empty_right (a : Site S) : eval d h t (.node a .empty) = eval d h t a := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Nested
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# Total invariance and nested bisections

A simultaneous rotation in either child alphabet commutes with the
signed number and the coupling. The convergence argument uses the
zeroth Fourier mode obtained by averaging two opposite phases.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwistTree
open HilbertConnection MixedConnection TwistSites SiteConnection ModeDecomposition
open Connection ConnectionCommute TwistData TwistCommute TwistSignal Finset Filter Topology

theorem wave_invariant {R : Type*} [CStarAlgebra R] {X : Signal R} {U D : R}
    (hx : X.limit U) (hw : ∀ x, Commute (X.wave x) D) : Commute U D := by sorry

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {d : S → Bool} {A B A' B' : Finset S} {I J I' J' : Finset α} {h h' : ℝ}
  {U V : Op (Space S α)}

theorem C_pole_number (hab : Disjoint A B) (hu : C d A B I J h U)
    (hp : Commute (pole d A B I h) V) (hn : Commute (numberOp d B J) V) :
    Commute U V := by sorry

theorem C_block_far (hab : Disjoint A B) (hu : C d A B I J h U)
    (ha : Disjoint (A ∪ B) A') (i j : α) :
    Commute U (block d A' i j) := by sorry

theorem C_block (hab : Disjoint A B) (hu : C d A B I J h U)
    (hs : A ∪ B ⊆ A') (hc : I' ⊆ left I J ∨ I' ⊆ right I J)
    {i j : α} (hi : i ∈ I') (hj : j ∈ I') :
    Commute U (block d A' i j) := by sorry

theorem cc_nested (hab : Disjoint A B) (hab' : Disjoint A' B')
    (hu : C d A B I J h U) (hv : C d A' B' I' J' h' V)
    (hs : A ∪ B ⊆ A' ∨ A ∪ B ⊆ B') (hi : I' ⊆ left I J ∨ I' ⊆ right I J) :
    Commute U V := by sorry

end FourierSchur.TwistTree

end
end

-- Two Groups Cup
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-!
# The invariant defining and dual pair

The nonzero matrix of the pole on the matched pair has every entry
equal to ih. We keep the absolute Gamma ratios here, so they cancel
literally at the next alphabet division.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsCup
open Finset TwistSites HilbertConnection MixedConnection
open FourierSchur.Connection TwoGroupsFrameSites TwoGroups TwoGroupsFactor
open TwoGroupsAsymptotic TwoGroupsAbel TwoGroupsExchange Complex

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [DecidableEq α]
  {o : S → Bool} {A D : Finset S} {X : α → α → Space S α}
  {K J : Finset α} {h : ℝ} {W : Op (Space S α)}

def cup (X : α → α → Space S α) (K : Finset α) := ∑ j ∈ K, X j j

def amp (h : ℝ) (p m : ℕ) (c : ℝ) :=
  gamma (p*h) / gamma (m*h) * Complex.exp ((Real.pi:ℂ)*h/2*c)

def piece (K J : Finset α) (h : ℝ) (i : α) : ℂ :=
  if i ∈ J then amp h K.card (right K J).card (left K J).card
  else amp h K.card (left K J).card (-(right K J).card : ℝ)

theorem nat_filter {β : Type*} (p : β → Prop) [DecidablePred p] (K : Finset β) :
    (K.filter p).card = ∑ j ∈ K, if p j then 1 else 0 := by sorry

omit [Fintype α] in
theorem count_piece (K J : Finset α) (i : K) :
    mult (fun l : K => freq true J l.val) i =
      if i.val ∈ J then (right K J).card else (left K J).card := by sorry

omit [Fintype α] in
theorem balance_piece (K J : Finset α) (i : K) :
    balance (fun l : K => freq true J l.val) i =
      if i.val ∈ J then ((left K J).card:ℝ) else -((right K J).card:ℝ) := by sorry

omit [Fintype α] in
theorem coefficient_piece (K J : Finset α) (h : ℝ) (i : K) :
    coefficient (fun l : K => freq true J l.val) h i = piece K J h i.val := by sorry

theorem outside (hx : Frame o A D false true X) (had : Disjoint A D)
    (hc : C o A D K J h W) {j : α} (hj : j ∉ K) : W (X j j) = X j j := by sorry

theorem act (hx : Frame o A D false true X) (had : Disjoint A D)
    (hc : C o A D K J h W) : W (cup X K) =
      amp h K.card (left K J).card (-(right K J).card : ℝ) • cup X (left K J) +
      amp h K.card (right K J).card (left K J).card • cup X (right K J) := by sorry

end FourierSchur.TwoGroupsCup

end
end

-- Two Groups Sibling
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Complete alphabet descent at same-kind sibling sites -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.TwoGroupsSibling
open Finset TwistSites HilbertConnection MixedConnection TwistTree
open TwoGroupsFrameSites TwoGroupsExchange

variable {S α : Type*} [Fintype S] [Fintype α] [DecidableEq S] [LinearOrder α]
  {o : S → Bool} {A D : Finset S} {b : Bool} {X : α → α → Space S α}
  {K J : Finset α} {h : ℝ} {W : Op (Space S α)}

def Ordered {I : Finset α} : TwistTree.Tree I → Prop
  | .leaf _ => True
  | .branch J l r => (∀ i ∈ left I J, ∀ j ∈ right I J, i < j) ∧ Ordered l ∧ Ordered r

theorem outside (hx : Frame o A D b b X) (had : Disjoint A D) {t : TwistTree.Tree K}
    (hw : Product o A D h t W) {i j : α} (hn : ¬(i ∈ K ∧ j ∈ K)) :
    W (X i j) = X i j := by sorry

theorem diagonal (hx : Frame o A D b b X) (had : Disjoint A D) {t : TwistTree.Tree K}
    (hw : Product o A D h t W) (i : α) : W (X i i) = X i i := by sorry

theorem same (hx : Frame o A D b b X) (had : Disjoint A D) (hc : C o A D K J h W)
    {i j : α} (hi : i ∈ K) (hj : j ∈ K) (he : i ∈ J ↔ j ∈ J) :
    W (X i j + X j i) = X i j + X j i := by sorry

theorem spectrum (hx : Frame o A D b b X) (had : Disjoint A D)
    {t : TwistTree.Tree K} (hw : Product o A D h t W) (ht : Ordered t)
    {i j : α} (hi : i ∈ K) (hj : j ∈ K) (hij : if b then j < i else i < j) :
    W (X i j + X j i) =
      factor h • (X i j + (Real.exp (-Real.pi*h) : ℂ) • X j i) := by sorry

end FourierSchur.TwoGroupsSibling

end
end

-- C Two Flow
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A fixed causal Boolean circuit for Algorithm C.1 -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CTwoFlow
open BitCircuit RoutingCircuit COneFlow CTwoBase
open CTwoRound (Kernel M cost)
variable {m w L : ℕ} {ι X I : Type} [Fintype ι] [DecidableEq ι] [Encoding I]

abbrev Base (m : ℕ) (ι : Type) (w : ℕ) := Data m ι w × (Fin (m+1) → M ι w)

def step (r w L : ℕ) := cost r w 0 + cost r w L + 3*(r*(r*(2*w+4))) + 2
def init (m r w s : ℕ) := s + (2+m*(cost r w 0+2) + 2)

theorem word_width (ι : Type) [Fintype ι] (w : ℕ) :
    width (M ι w) = Fintype.card ι * (Fintype.card ι * (2*w+4)) := by sorry

theorem base_width (m : ℕ) (ι : Type) [Fintype ι] (w : ℕ) :
    width (Base m ι w) = (6*m+1)*(Fintype.card ι * (Fintype.card ι * (2*w+4))) := by sorry

variable (K : Kernel ι w)

def right (T : Data m ι w) : Fin (m+1) → M ι w :=
  RoutingNetwork.take (m+1) (CTwoBase.run K T (fun _ => false) true)

theorem right_independent (T : Data m ι w) (p : Fin m → Bool) (j : ℕ) :
    CTwoBase.run K T p true j = CTwoBase.run K T (fun _ => false) true j := by sorry

theorem right_cost (m : ℕ) :
    From (fun T : Data m ι w => T) (right K) (2+m*(cost (Fintype.card ι) w 0+2)) := by sorry

def setup (T : Data m ι w) : Base m ι w := (T,right K T)

def memory (T : Data m ι w) (p : Fin m → Bool) (i : ℕ) := CTwoBase.run K T p false i

variable (D : X → Data m ι w)

theorem start {input : X → I} {s : ℕ} (hD : From input D s) :
    From (fun z : X × (Fin m → Bool) => input z.1)
      (fun z => (setup K (D z.1),memory K (D z.1) z.2 0)) (init m (Fintype.card ι) w s) := by sorry

theorem read (L : ℕ) (a b : ι) (i : Fin m) :
    From (fun z : X × (Fin m → Bool) => (setup K (D z.1),memory K (D z.1) z.2 i.val))
      (fun z => guess K (D z.1) z.2 L a b i) (step (Fintype.card ι) w L) := by sorry

theorem next (L : ℕ) (i : Fin m) :
    From (fun z : X × (Fin m → Bool) =>
      (setup K (D z.1),memory K (D z.1) z.2 i.val,z.2 i))
      (fun z => memory K (D z.1) z.2 (i.val+1)) (step (Fintype.card ι) w L) := by sorry

def plan (L : ℕ) (a b : ι) {input : X → I} {s : ℕ} (hD : From input D s) :
    Plan input (fun x p => guess K (D x) p L a b) (init m (Fintype.card ι) w s)
      (step (Fintype.card ι) w L) (Base m ι w) (M ι w) where
  base x := setup K (D x)
  state x := memory K (D x)
  init := start K D hD
  current := read K D L a b
  next := next K D L

end FourierSchur.CTwoFlow

end
end

-- C Two Row
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Row equations of an interval inverse in Algorithm C.1 -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace FourierSchur.CTwoRow
open CTwoBase CTwoStability CTwoSystem Finset
open CTwoRound (decode)
variable {m w : ℕ} {ι : Type} [Fintype ι]
variable (T : Data m ι w) (p : Fin m → Bool) (U J : Finset (Fin m))

def link (d : Bool) (i : Fin m) (X : Fin m → Block ι) : Block ι :=
  if h : 0 < (pos d i).val then decode (side T d i) * X (prev d i h) else 0

theorem link_adj (d : Bool) {i j : Fin m} (h : (pos d j).val+1 = (pos d i).val)
    (X : Fin m → Block ι) : link T d i X = decode (side T d i) * X j := by sorry

theorem link_sum (d : Bool) (i : Fin m) (X : Fin m → Block ι) :
    (∑ j : Fin m, (if (pos d j).val + 1 = (pos d i).val then decode (side T d i) else 0)
       * X j) = link T d i X := by sorry

def pert (E : Fin m → Block ι) (i j : Fin m) : Block ι :=
  entry (band T) p U i j + if i = j then E i else 0

omit [Fintype ι] in
theorem decomposition (E : Fin m → Block ι) (i j : Fin m) :
    pert T p U E i j =
    (if i = j then CTwoSystem.diagonal (band T) p U i + E i else 0) +
    (if (pos false j).val+1 = (pos false i).val then decode (side T false i) else 0) +
    (if (pos true j).val+1 = (pos true i).val then decode (side T true i) else 0) := by sorry

theorem row (E : Fin m → Block ι) (i : Fin m) (X : Fin m → Block ι) :
    ∑ j, pert T p U E i j * X j =
      (CTwoSystem.diagonal (band T) p U i + E i) * X i + link T false i X + link T true i X := by sorry

variable [DecidableEq ι]
variable (E : Fin m → Block ι)

def column (i : J) (k : Fin m) : Block ι :=
  if h : k ∈ J then Matrix.of fun a b =>
    (perturbed (band T) p U J E)⁻¹ ((⟨k,h⟩ : J),a) (i,b) else 0

theorem column_mem (i j : J) (a b : ι) :
    column T p U J E i j.val a b = (perturbed (band T) p U J E)⁻¹ (j,a) (i,b) := by sorry

theorem column_out (i : J) (k : Fin m) (hk : k ∉ J) : column T p U J E i k = 0 := by sorry

omit [Fintype ι] [DecidableEq ι] in
theorem pert_entry (i j : J) (a b : ι) :
    pert T p U E i.val j.val a b = perturbed (band T) p U J E (i,a) (j,b) := by sorry

theorem column_equation (hu : IsUnit (perturbed (band T) p U J E).det) (i : J)
    (j : Fin m) (hj : j ∈ J) :
    let X := column T p U J E i
    (CTwoSystem.diagonal (band T) p U j + E j) * X j + link T false j X + link T true j X =
      if j = i.val then 1 else 0 := by sorry

end FourierSchur.CTwoRow

end
end

-- C Two Round Words
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.2. Exact formation of every numerator and denominator on bounded words -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.CTwoRoundWords
open BitCircuit CTwoRound CTwoRoundMatrix
open CTwoDet (Words)
open ElementaryBits (abs_word exact_cast)

variable {I : Type} [Fintype I] {w r s : ℕ}

abbrev bits (I : Type) [Fintype I] (w : ℕ) := determinantBits (Fintype.card I) w
abbrev size (I : Type) [Fintype I] (w : ℕ) := full (Fintype.card I) w
abbrev Inv (I : Type) [Fintype I] (w : ℕ) := Words I (bits I w) × BitVec (bits I w)
abbrev State (I : Type) [Fintype I] (w : ℕ) := Data I w × Inv I w

def scale (v : ℕ) (c : ℤ) (d : BitVec s) := BitVec.ofInt v (d.toInt*c)

def term (i j : I) (k : I × I) (z : State I w) : ℤ :=
  (z.1.2.2.1 i k.2).toInt * (z.2.1 k.2 k.1).toInt * (z.1.2.2.2 k.1 j).toInt

def num (i j : I) (z : State I w) : BitVec (size I w) :=
  BitVec.ofInt _ (∑ k, term i j k z)

def ratio (i j : I) (z : State I w) : ElementaryRatio.Pair (size I w) :=
  (num i j z,scale _ (2^w) z.2.2)

def half (i j : I) (z : Inv I w) : ElementaryRatio.Pair (size I w) :=
  (scale _ (2^w) (z.1 i j),scale _ 2 z.2)

theorem det_pos (r w : ℕ) : 1 ≤ determinantBits r w := by sorry

theorem size_pos (r w : ℕ) : 1 ≤ full r w := by sorry

theorem scale_exact (x : BitVec (determinantBits r w)) {c : ℤ} (hc : |c| ≤ 2^(w+1)) :
    (scale (full r w) c x).toInt = x.toInt*c := by sorry

theorem scale_pow (x : BitVec (determinantBits r w)) :
    (scale (full r w) (2^w) x).toInt = x.toInt * (2:ℤ)^w := by sorry

theorem scale_two (x : BitVec (determinantBits r w)) :
    (scale (full r w) 2 x).toInt = x.toInt*2 := by sorry

theorem term_bound (i j : I) (k : I × I) (z : State I w) :
    |term i j k z| ≤ (2:ℤ)^(2*(2*w+4)+bits I w) := by sorry

theorem num_exact (i j : I) (z : State I w) :
    (num i j z).toInt = ∑ k, term i j k z := by sorry

theorem ratio_nonzero (i j : I) (z : State I w) (hd : z.2.2.toInt ≠ 0) :
    (ratio i j z).2.toInt ≠ 0 := by sorry

theorem half_nonzero (i j : I) (z : Inv I w) (hd : z.2.toInt ≠ 0) :
    (half i j z).2.toInt ≠ 0 := by sorry

theorem ratio_value (i j : I) (z : State I w) (hd : z.2.2.toInt ≠ 0) :
    ((ratio i j z).1.toInt:ℝ)/(ratio i j z).2.toInt =
      (decode z.1.2.2.1 * (((2:ℝ)^w/z.2.2.toInt) • realWords z.2.1) * decode z.1.2.2.2) i j := by sorry

theorem half_value (i j : I) (z : Inv I w) :
    ((half i j z).1.toInt:ℝ)/(half i j z).2.toInt =
      (((2:ℝ)^w/z.2.toInt) • realWords z.1) i j / 2 := by sorry

theorem scale_cost (v : ℕ) (c : ℤ) (hs : 1 ≤ s) :
    HasCost (fun d : BitVec s => scale v c d) (mulCost v) := by sorry

theorem term_cost (w : ℕ) (i j : I) (k : I × I) :
    HasCost (fun z : State I w => BitVec.ofInt (size I w) (term i j k z))
      (2*(16*(size I w+1)^3)) := by sorry

theorem sum_cost {X J : Type} [Encoding X] {k v : ℕ}
    (f : J → X → ℤ) (h : ∀ j, HasCost (fun x => BitVec.ofInt v (f j x)) k) (S : Finset J) :
    HasCost (fun x => BitVec.ofInt v (∑ j ∈ S, f j x)) (2+S.card*(k+16*(v+1)^3)) := by sorry

theorem num_cost (w : ℕ) (i j : I) :
    HasCost (num (w:=w) i j) (numCost (Fintype.card I) (size I w)) := by sorry

theorem ratio_cost (w : ℕ) (i j : I) :
    HasCost (ratio (w:=w) i j) (numCost (Fintype.card I) (size I w)+mulCost (size I w)) := by sorry

theorem half_cost (w : ℕ) (i j : I) :
    HasCost (half (w:=w) i j) (2*mulCost (size I w)) := by sorry

end FourierSchur.CTwoRoundWords

end
end

-- A2 TM Log
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A.2. A logarithm circuit with rational coefficients

Range reduction introduces a multiple of log 2. Its finite rational
series and the reduced logarithm each consume a quarter of the total
error budget. The coefficient quantization uses the remaining half.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.A2TMLog
open Polynomial Finset BitCircuit
open ElementaryFixed (W val)
open ElementaryPolynomial
open ElementaryFunctions (input rescale rescale_value rescale_degree threshold_cost log_magnitude)

variable {w : ℕ}

def two (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((2:ℝ)⁻¹)^(i+1) / ((i:ℝ)+1)

theorem two_error (n : ℕ) : |two n - Real.log 2| ≤ ((2:ℝ)^n)⁻¹ := by sorry

theorem scale_error (p d k : ℕ) :
    |((k:ℝ)+1-d) * two (p+k+d+5) - Real.log ((2:ℝ)^(k+1)/2^d)| ≤
      ((2:ℝ)^(p+2))⁻¹ := by sorry

def logPoly (p d k : ℕ) : ℝ[X] :=
  C (((k:ℝ)+1-d) * two (p+k+d+5)) -
    ∑ i ∈ range (p+2), C (((i:ℝ)+1)⁻¹) * (1 - C ((2:ℝ)^(k+1)/2^d)⁻¹ * X)^(i+1)

theorem degree_log (p d k : ℕ) : (logPoly p d k).natDegree < p+3 := by sorry

theorem log_error (p d k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((2^(k+1)/2^d)/2) (2^(k+1)/2^d)) :
    |(logPoly p d k).eval x - Real.log x| ≤ ((2:ℝ)^(p+1))⁻¹ := by sorry

def logTable (w d p : ℕ) : ℕ → BitVec w → W (precision w (p+3) p (w+d))
  | 0, _ => 0
  | k+1, x => if x.toInt < 2^k then logTable w d p k x else
      evaluate w (p+3) p (w+d) (rescale d (logPoly p d k)) x

def logNode (w d p : ℕ) :=
  2+(4*(w+2)+7) + gates w (p+3) p (w+d) + (2*precision w (p+3) p (w+d)+4)*3

theorem log_cost (w d p k : ℕ) (hw : 1 ≤ w) (hk : k ≤ w) :
    HasCost (logTable w d p k) (2+k*logNode w d p) := by sorry

theorem log_zero {k : ℕ} (d p : ℕ) (x : BitVec w) (hx : x.toInt ≤ 0) :
    logTable w d p k x = 0 := by sorry

theorem log_accuracy (d p k : ℕ) (x : BitVec w)
    (hx : 0 < x.toInt) (hu : x.toInt < 2^k) :
    |val (logTable w d p k x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem logarithm (w d p : ℕ) (hw : 1 ≤ w) :
    ∃ c : BitVec w → W (precision w (p+3) p (w+d)),
      HasCost c (2+w*logNode w d p) ∧
      (∀ x, 0 < input d x → |val (c x) - Real.log (input d x)| ≤ ((2:ℝ)^p)⁻¹) ∧
      (∀ x, input d x ≤ 0 → c x = 0) := by sorry

open Elementary (Computes compile)
open ElementaryArithmetic (shorten_cost shorten_error)

theorem compiled_logarithm (w d p : ℕ) (hw : 1 ≤ w) :
    Computes (val (p:=p+(w+d)+1)) (fun x : BitVec w => Real.log (input d x))
      (fun x => 0 < input d x) (2+w*logNode w d (p+1)) p := by sorry

open ElementarySize (IsPolynomial const gates_size precision_size)

theorem log_size {w d p : ℕ → ℕ} (hw : IsPolynomial w) (hd : IsPolynomial d) (hp : IsPolynomial p) :
    IsPolynomial (fun i => 2+w i * logNode (w i) (d i) (p i+1)) := by sorry

end FourierSchur.A2TMLog

end
end

-- C Build Fixed Input
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # C.4. Common fixed-point data format for the grouped rows -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.CBuildFixed
open ElementaryFixed CFourCoeff

def p (L : ℕ) := 5000*L^2

abbrev Word (L : ℕ) := W (p L)

abbrev evalInput (L : ℕ) := Word L × Word L × (Deg L → Word L)

abbrev rawInput (L : ℕ) := Word L × Word L × Word L × Word L

end FourierSchur.CBuildFixed

end
end

-- C One Masked
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! C.1. For an offline mask, force a zero output at inactive sites
without introducing additional history or per-step scans. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneMasked
open Model BitCircuit RoutingCircuit COneFlow ElementarySize

variable {X Y I B S : Type} [Encoding I] [Encoding B] [Encoding S] {m L s t G : ℕ}
  {input : X → I} {out : X → Bits m → Fin m → Prob L}
  (p : Plan input out s t B S) (key : Y → X) (mask : Y → Bits m)

def sure (L : ℕ) : Prob L := BitVec.ofNat _ (2^(12*L+1))

theorem sure_toNat (L : ℕ) : (sure L).toNat = 2^(12*L+1) := by sorry

theorem sure_val (L : ℕ) : val (sure L) = 1 := by sorry

def bound (G L : ℕ) := 2*G + 2 + (12*L+2)*3

theorem bound_poly {g : ℕ → ℕ} (h : IsPolynomial g) :
    IsPolynomial (fun L => bound (g L) L) := by sorry

def applyMask (out : X → Bits m → Fin m → Prob L) (y : Y) (z : Bits m) (i : Fin m) : Prob L :=
  if mask y i then out (key y) z i else sure L

def masked : Plan (fun y => (input (key y),mask y)) (applyMask key mask out) (s+s)
    (t+2+width (Prob L)*3) (B × Bits m) S where
  base y := (p.base (key y),mask y)
  state y := p.state (key y)
  init := by
    let q := From.self (fun z : Y × Bits m => (input (key z.1),mask z.1))
    have h := q.fst.trans (p.init.restrict (fun z : Y × Bits m => (key z.1,z.2)))
    exact ((h.fst.pair q.snd).pair h.snd).weaken (by omega)
  current i := by
    let q := From.self (fun z : Y × Bits m =>
      ((p.base (key z.1),mask z.1),p.state (key z.1) z.2 i.val))
    have h := (q.fst.fst.pair q.snd).trans ((p.current i).restrict (fun z : Y × Bits m => (key z.1,z.2)))
    have g := q.map (HasCost.const _ (sure L))
    exact (((q.fst.snd.get i).pair (h.pair g)).map (RoutingCircuit.select _)).weaken (by omega)
  next i := by
    let q := From.self (fun z : Y × Bits m =>
      ((p.base (key z.1),mask z.1),p.state (key z.1) z.2 i.val,z.2 i))
    have h := (q.fst.fst.pair q.snd).trans ((p.next i).restrict (fun z : Y × Bits m => (key z.1,z.2)))
    exact h.weaken (by omega)

theorem estimates (hs : s ≤ (m+1)*G) (ht : t ≤ G)
    (hb : width B ≤ (m+1)*G) (hw : width S ≤ G) :
    s+s ≤ (m+1)*bound G L ∧ t+2+width (Prob L)*3 ≤ bound G L ∧
    width (B × Bits m) ≤ (m+1)*bound G L ∧ width S ≤ bound G L := by sorry

end FourierSchur.COneMasked

end
end

-- C One Rotation Angle
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # A half-angle formula for C.1
The quotient always has denominator at least one. Its approximation
therefore stays in a constant interval, including both endpoints. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.COneRotation
open Real

def slope (u : ℝ) := √(1-u) / (1+√u)

theorem slope_range {u : ℝ} (hu : 0 ≤ u) : slope u ∈ Set.Icc (0:ℝ) 1 := by sorry

theorem slope_exact {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    cos (2*arctan (slope u)) = √u ∧ sin (2*arctan (slope u)) = √(1-u) := by sorry

theorem arc_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x-y| := by sorry

theorem slope_error {u a b z e : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a)
    (ea : |a - √u| ≤ e) (eb : |b - √(1-u)| ≤ e)
    (ez : |z - b/(1+a)| ≤ e) : |z - slope u| ≤ 3*e := by sorry

def prec (L : ℕ) := 6*L+4

theorem angle_error {L : ℕ} {u t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ht : |t - arctan (slope u)| ≤ 4*((2:ℝ)^prec L)⁻¹) :
    (cos (2*t)-√u)^2 + (sin (2*t)-√(1-u))^2 ≤ ((2:ℝ)^L)⁻¹^12 := by sorry

end FourierSchur.COneRotation

end
end

-- Capacity Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A.5. Gate and workspace bounds for the complete dyadic schedule. -/

set_option autoImplicit false
noncomputable section
open FourierSchur.Capacity FourierSchur.CapacityOrder FourierSchur.CapacityCircuit
open FourierSchur.CapacityRouting FourierSchur.StableRouting FourierSchur.RoutingRecord
open FourierSchur.BitCircuit FourierSchur.RoutingCircuit FourierSchur.RoutingNetwork
open FourierSchur.PhysicalRouting
namespace FourierSchur.CapacityCost

def bound (m b : ℕ) := 1000000*m*(b+Nat.clog 2 (2*m))*(Nat.clog 2 (2*m))^3

theorem one_scale (n q w b m D T : ℕ) (hm : m ≤ D) (hn : n ≤ 4*D) (hq : q ≤ 4*D)
    (hw : w ≤ 2*T) (hb : b ≤ T) (hT : 1 ≤ T) :
    192 * ((n*(24*w+3*b+55)+q*(5*((16*w+4*b+33)+(1+2*w+b)*3))) +
      (q*(4*((1+2*w+b)*3))+m*(3+b*3))) +
      m*(4*w+b) + (m*(4*w)+(n*(1+2*w+b)+q)) ≤ 480000*D*T := by sorry

theorem scale_bill (s f r m b w v : ℕ) (hs : 0 < s) :
    192 * (s*f+(s*r+m*(s*1+(2+s*(b*3))))) + m*(4*w+b) + (m*(4*w)+s*v) ≤
      s*(192*(f+(r+m*(3+b*3)))+m*(4*w+b)+(m*(4*w)+v)) := by sorry

theorem size_bound (m b : ℕ) (hm : 0 < m) :
    192 * (scales m * forwardCost m b + (scales m * reverseCost m b + m*collectCost m b)) +
      m*(4*bits m+b) + (m*(4*bits m)+scales m*(N m*(1+2*bits m+b)+Q m)) ≤ bound m b := by sorry

/-- One circuit per capacity and payload width, with arbitrary coherent
lengths and contents. The register 'routing' contains only the carrier
headers, the routed lists in fixed slots, and the comparison traces. -/
theorem physical (m b : ℕ) (hm : 0 < m) :
    Reversible (packed (m := m) (b := b)) routing (bound m b) := by sorry

end FourierSchur.CapacityCost

end
end

-- Query Capacity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Lemma 6.1. Capped dyadic buckets for one simultaneous pulse

The last bucket may have non-power-of-two capacity. Its scale is
still determined uniquely by its capacity. Zero-length pairs use no
bucket and need no slot, even when the ambient length is zero.
-/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.QueryCapacity
open Finset
variable {M m k K D r : ℕ} {ι : Type*} [Fintype ι]

def scale (M k : ℕ) : ℕ := min M (2^k)
def cap (M m : ℕ) : ℕ := scale M (Nat.clog 2 m)
def buckets (M : ℕ) : Finset ℕ := (range (Nat.clog 2 M+1)).image (scale M)
def bucket (M : ℕ) (m : ι → ℕ) (K : ℕ) : Finset ι :=
  univ.filter (fun i => 0 < m i ∧ cap M (m i) = K)

theorem scale_log (hk : k ≤ Nat.clog 2 M) : Nat.clog 2 (scale M k) = k := by sorry

theorem cap_log (hm : m ≤ M) : Nat.clog 2 (cap M m) = Nat.clog 2 m := by sorry

theorem cap_mem (hm : m ≤ M) : cap M m ∈ buckets M := by sorry

theorem bucket_spec (hK : K ∈ buckets M) :
    K ≤ M ∧ K ≤ 2^Nat.clog 2 K ∧ scale M (Nat.clog 2 K) = K := by sorry

theorem bucket_pos (hM : 0 < M) (hK : K ∈ buckets M) : 0 < K := by sorry

theorem bucket_card (M : ℕ) : (buckets M).card = Nat.clog 2 M + 1 := by sorry

theorem cap_bounds (h : 0 < m) (hm : m ≤ M) :
    m ≤ cap M m ∧ cap M m < 2*m ∧ cap M m ≤ M := by sorry

theorem unique (m : ι → ℕ) (hm : ∀ i, m i ≤ M) (i : ι) (hi : 0 < m i) :
    ∃! K, K ∈ buckets M ∧ i ∈ bucket M m K := by sorry

theorem empty (m : ι → ℕ) (i : ι) (hi : m i = 0) (M K : ℕ) : i ∉ bucket M m K := by sorry

theorem slots (m : ι → ℕ) (hm : ∀ i, m i ≤ M) (ht : ∑ i, m i ≤ 2*M) (K : ℕ) :
    (bucket M m K).card ≤ 4*M/K := by sorry

theorem bill (M : ℕ) : ∑ K ∈ buckets M, 4*M/K*K ≤ (Nat.clog 2 M + 1)*(4*M) := by sorry

theorem bill_two (M : ℕ) {sizes : Finset ℕ} (hs : sizes.card ≤ 2) :
    ∑ _i ∈ sizes, ∑ K ∈ buckets M, 4*M/K*K ≤ 2*((Nat.clog 2 M + 1)*(4*M)) := by sorry

theorem ratio (hK : K ∈ buckets M) (hr : 0 < r) (hD : r ≤ D) :
    (K:ℝ) / D ≤ (M:ℝ) / r := by sorry

theorem charge (m : ι → ℕ) (hm : ∀ i, m i ≤ M) (ht : ∑ i, m i ≤ 2*M)
    (hr : 0 < r) (hD : r ≤ D) :
    (∀ i, 0 < m i → ∃! K, K ∈ buckets M ∧ i ∈ bucket M m K) ∧
    (∀ i, m i = 0 → ∀ K, i ∉ bucket M m K) ∧
    (∀ i, 0 < m i → m i ≤ cap M (m i) ∧ cap M (m i) < 2*m i ∧ cap M (m i) ≤ M) ∧
    (∀ K ∈ buckets M, (bucket M m K).card ≤ 4*M/K ∧ (K:ℝ) / D ≤ (M:ℝ) / r) ∧
    ∑ K ∈ buckets M, 4*M/K*K ≤ (Nat.clog 2 M+1)*(4*M) := by sorry

end FourierSchur.QueryCapacity

end
end

-- Refine Sort Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 4.2, final strip sorting and its inverse

A key is always routed together with the address of its cell. Therefore
the cell addresses restore the source even when several keys coincide.
-/
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
namespace FourierSchur.RefineSort
open RefineCode BitCircuit RoutingCircuit
open GateBounds (bits)
open RoutingRecord (asLex lex_compare)
variable {n d h : ℕ} {X : Type}

abbrev Packet (n h : ℕ) := Fin (2^h) × (Fin n × Fin n)

theorem packet_width (n h : ℕ) : width (Packet n h) = h+2*bits n := by sorry

def cells (l : Label n d) (q : Keys n h) : Tab n :=
  Prod.fst ∘ data l ∘ order (sites l) q

theorem restore (l : Label n d) (q : Keys n h) :
    Tuple.sort (fun i => toLex (cells l q i)) = (order (sites l) q).symm := by sorry

def src (l : X → Label n d) (q : X → Keys n h) := fun x => (data (l x),q x)

def dst (l : X → Label n d) (q : X → Keys n h) := fun x =>
  (data (l x),q x ∘ order (sites (l x)) (q x),cells (l x) (q x))

theorem prepend {P T R : Type} [Encoding P] [Encoding T] [Encoding R]
    {x : X → P} {y : X → T} {z : X → R} {s : ℕ} (hy : From x y 0)
    (hz : From y z s) : From x z s := by sorry

theorem retain {P T R : Type} [Encoding P] [Encoding T] [Encoding R]
    {x : X → P} {y : X → T} {z : X → R} {s : ℕ} (hy : From x y 0)
    (hz : From x z s) : From x (fun i => (y i,z i)) s := by sorry

def bundle (l : X → Label n d) (q : X → Keys n h) : X → Fin n → Packet n h :=
  fun x i => (q x i,(data (l x) i).1)

def sortedBundle (l : X → Label n d) (q : X → Keys n h) : X → Fin n → Packet n h :=
  fun x => bundle l q x ∘ order (sites (l x)) (q x)

theorem wire_in (l : X → Label n d) (q : X → Keys n h) :
    From (src l q) (input (sites ∘ l) q (bundle l q)) 0 := by sorry

theorem wire_out (l : X → Label n d) (q : X → Keys n h) {s : ℕ}
    (hv : From (src l q) (sortedBundle l q) s) : From (src l q) (dst l q) s := by sorry

theorem forward (l : X → Label n d) (q : X → Keys n h) :
    From (fun x => (data (l x),q x)) (fun x =>
      (data (l x),q x ∘ order (sites (l x)) (q x),
        Prod.fst ∘ data (l x) ∘ order (sites (l x)) (q x))) (cost n d h (h+2*bits n)) := by sorry

end FourierSchur.RefineSort

end
end
