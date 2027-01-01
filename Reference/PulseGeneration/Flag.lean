import Reference.Interactions.LinkPlan
import Reference.HarmonicAnalysis.HaarFinalTraceGroup
import Reference.CircuitPrimitives.SmallPrepareCircuit
import Reference.Recursion.RecursionNodeBatch
import Reference.HarmonicAnalysis.HaarPolyWeight
import Reference.CircuitPrimitives.ElementarySeries
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Reference.Interactions.SharePulse
import Reference.Interactions.LedgerNarrow
import Reference.CircuitPrimitives.SmallQFTLog
import Reference.Gaussian.Sign
import Reference.HarmonicAnalysis.PulseGridBoxes
import Reference.Uniformity.GeneratedCircuits
import Reference.RowOperations.RowHalvingScaleLayer
import Reference.Gaussian.StatePreparation
import Reference.Arithmetic.ModularOperations
import Reference.Synthesis.EffectiveLibrary
import Reference.HarmonicAnalysis.HermiteState
import Reference.HarmonicAnalysis.PieriSpectrum

-- Digital Pulse Flag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2, length-test bit and its cleanup
The comparator reads the supplied group length. No promise on the
payload is required on any overflowing length.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace FourierSchur.DigitalPulse
open Model Control BitCircuit NandCompiler GridFlagAux RoutingCircuit
open SmallCycleControl ShuffleLift
open scoped Classical Matrix.Norms.L2Operator
variable {n m K b : ℕ} {B δ : ℝ} {X : Type}

def overflowTag (i d : Digit K) : Bits (registers K) :=
  code (d,decide (i < d))

theorem test (i : Digit K) :
    Reach (fun d => ket (off d)) (fun d => ket (overflowTag i d)) (price K) := by sorry

theorem zero_control (i : Digit K) (c : Circuit n) :
    ∃ d : Circuit (registers K+n), d.length ≤ 22*c.length ∧
    ∀ (j : Digit K) (v : Space n), run d (tagged (overflowTag i j) v) =
      tagged (overflowTag i j) (if j ≤ i then run c v else v) := by sorry

def guardedCost (K : ℕ) (B : ℝ) := (price K:ℝ) + 22*B + price K

/-- On a failed length test the payload can be arbitrary. Both length and
    flag are restored by reversing the exact comparison. -/
theorem length_test (i : Digit K) (j : X → Digit K) (v w : X → Space n)
    (hδ : 0 ≤ δ) (h : RoutedBoth (fun x : {x // j x ≤ i} => v x.val)
      (fun x => w x.val) B δ) (ho : ∀ x, i < j x → w x = v x) :
    RoutedBoth (fun x => tagged (off (j x)) (v x))
      (fun x => tagged (off (j x)) (w x)) (guardedCost K B) δ := by sorry

/-- An overflow has no data promise whatsoever, and its length can be
    any retained value above capacity. -/
abbrev FlagInput (X : Type) (K b n : ℕ) :=
  X ⊕ ({j : Digit (K+b^2) // b^2 < j.val} × Space n)

def threshold (K b : ℕ) : Digit (K+b^2) := ⟨b^2,by omega⟩

def lengthCode (d : X → Digit (b^2)) : FlagInput X K b n → Digit (K+b^2)
  | .inl x => ⟨(d x).val,by have := (d x).isLt; omega⟩
  | .inr x => x.1.val

def payload (v : X → Space n) : FlagInput X K b n → Space n
  | .inl x => v x
  | .inr x => x.2

def guarded (K : ℕ) (d : X → Digit (b^2)) (v : X → Space n) (x : FlagInput X K b n) :=
  tagged (off (lengthCode d x)) (payload v x)

theorem guarded_use (K : ℕ) (d : X → Digit (b^2)) (v w : X → Space n)
    (hδ : 0 ≤ δ) (h : RoutedBoth v w B δ) :
    RoutedBoth (guarded K d v) (guarded K d w) (guardedCost (K+b^2) B) δ := by sorry

open HaarDynamics HaarFinalParam HaarTail PulseCoordinate
attribute [local instance] axes_neZero
variable {g r L j D : ℕ} {A a c τ : ℝ}

/-- The length and coordinate cutoffs coincide with those in
    schedule_overflow and schedule_matrix_failure. -/
def Cell.of_chosen (hg : ∃ h : ℕ, g = 2^h) (dual : Bool) (y : PulseChoice)
    (γ : Fin g) (t : ℝ) (hL : 240 ≤ L) (ht : |t| ≤ duration L j)
    (z : Axis g r → ZMod (axes A c L)) (u : Point g r) (hu : u ∈ box z)
    (hz : u ∉ bad (chosen r hg dual y) ((L:ℝ)^degree j))
    (k : ℕ) (hk : k ≤ (capacity r L j)^2) (x : V k (2*r)) (hx : ‖x‖ = 1) :
    Cell g r (capacity r L j) (degree j) A c L where
  p := chosen r hg dual y
  a := γ
  t := t
  z := z
  u := u
  k := ⟨k,Nat.lt_succ_of_le hk⟩
  x := x
  hp := (chosen_allowed r hg dual y).phase
  ht := ht.trans (duration_range hL j).2
  hu := hu
  good := le_of_not_gt (fun h => hz ⟨γ,h⟩)
  hx := hx

theorem capacity_room (r : ℕ) (hL : 240 ≤ L) (j : ℕ) : 2*r ≤ capacity r L j := by sorry

theorem capacity_exp (hg : g = Moments.groupCount K (HaarFinalParam.bits L j D))
    (hr : r = Moments.groupSize K (HaarFinalParam.bits L j D))
    (hL : 240 ≤ L) (ha : (power j:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    (capacity r L j : ℝ) ≤ Real.exp ((a+degree j+2)*L) := by sorry

theorem capacity_two [NeZero r] (hL : 240 ≤ L) (j : ℕ) : 2 ≤ capacity r L j := by sorry

def directCharge (F B : ℝ) (s E b : ℕ) (τ A c L : ℝ) :=
  4*(F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) /
    Real.exp (-(A+c+2+12)*L))^s) + B*(b:ℝ)^τ*L^E

def Stage (K g r b C : ℕ) (A c L : ℝ) (hr : 2*r ≤ b) (hb : 2 ≤ b) (B : ℝ) :=
  ∀ (I : Type) [Fintype I] (t : ℕ) (p : I → Bits t), Function.Injective p →
    RoutedBoth (branches p (guarded K (fun x : Cell g r b C A c L => x.k)
      (fun x => x.src hr hb)))
      (branches p (guarded K (fun x : Cell g r b C A c L => x.k)
        (fun x => x.dst hr hb)))
      (guardedCost (K+b^2) B) (Real.exp (-A*L))

theorem stage_of_group {C : ℕ} {L : ℝ} (K g : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (h : RoutedBoth (fun x : Group (2*r) b (repeats L C) (cellError r (axes A c L)) =>
      x.src hb (precision A c L)) (fun x => x.dst hb (precision A c L)) B (Real.exp (-A*L))) :
    Stage K g r b C A c L hr hb B := by sorry

/-- The controlled repetition stage at the actual capacity (7.2), with
    a direct implementation of the Fourier calls. The supplied length
    register is retained and the additional flag returns to zero. -/
theorem guarded_cells (hτ : Rank.omega < τ) (hA : 0 < A) (ha : (power j:ℝ) ≤ a) :
    let c := a+(degree j:ℝ)+2
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) [NeZero r] (hL : 240 ≤ L),
      g = Moments.groupCount K (HaarFinalParam.bits L j D) →
      r = Moments.groupSize K (HaarFinalParam.bits L j D) →
      (D:ℝ) ≤ Real.exp (a*L) → (A+4*c+2)/Real.log 2 + 4 ≤ L →
      Stage K g r (capacity r L j) (degree j) A c L (capacity_room r hL j)
        (capacity_two hL j) (repeats L (degree j) *
        directCharge F B s E (capacity r L j) τ A c L) := by sorry

end FourierSchur.DigitalPulse

end
end

-- Pulse Coordinate Schedule
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The coordinate promise of Algorithm 7.2 on arbitrary entangled inputs
All seed components and all reference components share one pulse sequence.
The union of failing groups is taken before estimating the norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseCoordinate
open FockUnitary HaarLoops HaarPulse Pulse HaarDynamics HaarFinalParam
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r K D L c h : ℕ} {a C A : ℝ}

theorem schedule_matrix_failure {I : Type*}
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (p : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero (g*r) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (q : PulseChoice) (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen r (chosen_count hg) dual
    let v := fun i => seed (E:=W k l g r) (B:=Waves (States k l g r) g r) (I:=Fin dist.n) (failed k l (op q) ((L:ℝ)^degree c))
      (pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h)
    (Summable fun i => ‖v i‖^2) ∧ Real.sqrt (∑' i, ‖v i‖^2) ≤ Real.exp (-(A*L)) := by sorry

end FourierSchur.PulseCoordinate

end
end

-- Pulse Grid Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # First Cartesian moments on the actual evolved state -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r h : ℕ} {T : ℝ}
open FockFields

def qPoly (k l : ℕ) (q : Bool) (m : Axis g r) : (family k l g r).poly :=
  (Q_ready (States k l g r) q m).op

def qPhysical (k l : ℕ) (q : Bool) (m : Axis g r) :=
  (family k l g r).lift (qPoly k l q m)

theorem oriented (k l : ℕ) (q b : Bool) (m : Mode g r) :
    physicalX k l (q,b,m) = normFactor r •
      (qPhysical k l q (m,false) + phase b • qPhysical k l q (m,true)) := by sorry

theorem component_bound [NeZero r] (q : Bool) (m : Mode g r) (x : W k l g r)
    {C : ℝ} (hb : ∀ b, ‖physicalX k l (q,b,m) x‖ ≤ C) (a : Bool) :
    ‖qPhysical k l q (m,a) x‖ ≤ √(2*(r:ℝ)) * C := by sorry

def spread (g r h : ℕ) (T : ℝ) := √(2*(r:ℝ)) * (2 + h*(3*((g*r:ℕ):ℝ)*T))

theorem actual_component [NeZero g] [NeZero r]
    (p : ℕ → Pulse g r) (t : ℕ → ℝ)
    (hk : k ≤ (g*r)*r) (hl : l ≤ (g*r)*r)
    (ha : ∀ i < h, ‖(p i).phase‖ ≤ 1) (hT : 0 ≤ T) (ht : ∀ i < h, |t i| ≤ T)
    (ψ : States k l g r) (q : Bool) (m : Axis g r) :
    ‖qPhysical k l q m (run p t ((family k l g r).incl (initial g r ψ)) h)‖ ≤
      spread g r h T * ‖ψ‖ := by sorry

end FourierSchur.PulseGrid

end
end

-- Padded Round
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.1. A fixed subdivision for the whole time interval -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open GridSymbol HaarDynamics HaarFinalParam FockUnitary HaarLoops
open FourierSchur.Pulse
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

variable {L g r k l K d : ℕ} {A a C : ℝ}
def repetitions (L : ℕ) (A a : ℝ) := PaddedTime.rounds L countPower (smallPower (A+1) (a+1))

theorem schedule_count (hL : 240 ≤ L) (A a : ℝ) (dual : Bool) (y : ℝ) :
    repetitions L A a * (schedule L dual y).length ≤
      L^(countPower+4+smallPower (A+1) (a+1)*4+countPower) := by sorry

theorem schedule_error (hL : 240 ≤ L)
    (he : (2*(countPower+4+smallPower (A+1) (a+1)*4))^2 ≤ L) :
    (repetitions L A a:ℝ) * Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

theorem time_recovered (hL : 240 ≤ L) (hd : 1 ≤ d)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d)) (A a : ℝ) :
    let N := repetitions L A a
    0 < N ∧ ∀ x : ℝ, |x| ≤ 1 →
      let y := x * ((g*r:ℕ):ℝ) / d
      |PaddedTime.scale y N| ≤ ((L:ℝ)^(smallPower (A+1) (a+1)))⁻¹ ∧
      (N:ℝ) * ((if y < 0 then (-1:ℝ) else 1) * PaddedTime.scale y N ^ 4) = y := by sorry

theorem tests_at_time [NeZero g] [NeZero r] (A : ℝ)
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r)
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hd : 1 ≤ d) (hs : (d:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hD : D.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L))))
    (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r) (hψ : ‖ψ‖ = 1)
    (x : ℝ) (hx : |x| ≤ 1) (i : ℕ) (q : PulseChoice) :
    let op := chosen r (chosen_count hg) dual
    let y := x * ((g*r:ℕ):ℝ) / d
    let σ := PaddedTime.scale y (repetitions L A a)
    let v := Duhamel.evolve (E:=Space k l g r D.n) (flow k l D.n op) ((schedule L dual y).take i) σ
      (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ)
    let Z := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.zMatrix k l (op q))
    let T := (HaarPulse.Pulse.family k l g r).lift.mapMatrix (HaarExpand.tMatrix k l (op q))
    let M := Real.exp ((4*(a+1))*L) * ((L:ℝ)^(degree countPower))^L
    ‖diag (Fin D.n) (Z^(2*L)).trace v‖ ≤ M ∧ ‖diag (Fin D.n) (T^(2*L)).trace v‖ ≤ M := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Padded Vacuum Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
namespace FourierSchur.PaddedPhysical
open GridSymbol HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops FockUnitary
attribute [local instance 9000] space_complete
attribute [local instance 9000] HaarPulse.invariantInner

section Transfer
variable {I E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    (X : I → Module.End ℂ E) (Y : I → Module.End ℂ V)
    (e : E →ₗ[ℂ] V) (he : ∀ i u, Y i (e u) = e (X i u))
include he

theorem tree_intertwine (s : FourierSchur.Pulse.Tree I) (x : E) :
    treeEval Y s (e x) = e (treeEval X s x) := by sorry

theorem quartic_intertwine (v : List (ℝ × FourierSchur.Pulse.Tree I)) (x : E) :
    quarticEval v Y (e x) = e (quarticEval v X x) := by sorry

end Transfer

variable {k l g r n : ℕ} {I : Type}

theorem quartic_incl (p : I → HaarPulse.Pulse g r) (v : List (ℝ × FourierSchur.Pulse.Tree I))
    (x : Pulse.D k l g r) :
    quarticEval v (fun i => (p i).physicalH k l) ((family k l g r).incl x) =
      (family k l g r).incl (quarticEval v (fun i => (-Complex.I) • (p i).H k l) x) := by sorry

theorem quartic_eval_at (p : I → HaarPulse.Pulse g r)
    (v : List (ℝ × FourierSchur.Pulse.Tree I)) (x : Space k l g r n) (z : Fin n) :
    quarticEval v (gen k l n p) x z = quarticEval v (fun i => (p i).physicalH k l) (x z) := by sorry

theorem quartic_on_vacuum (p : I → HaarPulse.Pulse g r) (v : List (ℝ × FourierSchur.Pulse.Tree I))
    (dual : Bool) (D : Haar.Design (g*r)) (ψ : States k l g r) (z : Fin D.n) :
    quarticEval v (gen k l D.n p) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) z =
      (family k l g r).incl (quarticEval v (fun i => (-Complex.I) • (p i).H k l)
        (OpenProduct.physical dual D ψ z)) := by sorry

theorem quartic_on_prepared (hg : ∃ b : ℕ, g = 2^b) (dual : Bool) (y : ℝ)
    (D : Haar.Design (g*r)) (ψ : States k l g r) (z : Fin D.n) :
    let p := chosen r hg dual
    let v := terms (invert dual y)
    quarticEval v (gen k l D.n p) (prepare (k:=k) (l:=l) (g:=g) (r:=r) dual D ψ) z =
      (family k l g r).incl (quarticEval v (fun i => (-Complex.I) • (p i).H k l)
        (OpenProduct.physical dual D ψ z)) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Schedule Reindex
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarDynamics HaarLoops HaarPulse HaarExpand Collective
open scoped Matrix

variable {g r : ℕ}

/-- The clean alphabet is the left summand, i.e. set zero. -/
def sums (g r : ℕ) : FockBasis.Alphabet g r ≃ Alphabet g r where
  toFun := Sum.elim (fun u => (0, u)) (fun u => (1, u))
  invFun := fun u => if u.1 = 0 then Sum.inl u.2 else Sum.inr u.2
  left_inv v := by cases v <;> simp
  right_inv v := by rcases v with ⟨i,u⟩; fin_cases i <;> simp

def full (g r : ℕ) : FockBasis.Alphabet g r ≃ Letter g r :=
  (sums g r).trans (alphabet g r)

/-- The second field puts the position in the row before the letter. -/
def modes (g r : ℕ) : FockCoupling.Entry g r ≃ Mode g r where
  toFun := Sum.elim (fun u => (false,u.1.1,u.1.2,u.2)) (fun u => (true,u.2.1,u.1,u.2.2))
  invFun := fun m => if m.1 then Sum.inr (m.2.2.1,(m.2.1,m.2.2.2))
    else Sum.inl ((m.2.1,m.2.2.1),m.2.2.2)
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨b,u,x,y⟩; cases b <;> rfl

theorem chosen_blocks (hg : ∃ b : ℕ, g = 2^b) (d w a m c : Bool)
    (x y : FockBasis.Alphabet g r) :
    (chosen r hg d (w,a,m,c)).change.val (full g r x) (full g r y) =
    (if a then FockBasis.M₂ ℂ g r else FockBasis.M₁ ℂ g r) x y := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Combine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical requirements at Algorithm 5.1 sites. A row site needs
four scheduled basis changes and one narrow Fourier primitive. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder)
open RowRecursionPrice (Supply tolerance boundary rows width Input)
open RecursionNodeRows (localCost)
open GateBounds (narrow)

structure Prices where
  leaf : ℝ
  leafPower : ℕ
  row : ℝ
  rowPower : ℕ
  smallPower : ℕ

def physical (L m _W : ℕ) (A : ℝ) (k : Prices) : Site → ℝ → Prop
  | .small, g => m*(20*(L:ℝ))^k.smallPower ≤ g
  | .leaf s v, g => k.leaf * (min m (s*v) : ℕ) * (L:ℝ)^k.leafPower ≤ g
  | .extend u s v, g =>
    let M := min m (s*v)
    ∃ G : RowRecursionPrice.Change → ℝ, ∃ f : ℝ,
      Supply L M u s v G (tolerance A L) ∧
      (narrow Main.data (boundary L M u v) v).has f (tolerance A L / 80) ∧
      localCost L M u s v G f k.row k.rowPower ≤ g
  | .perm r v inv, g => Perm m (.perm r v inv) g (Real.exp (-A*L))

def action (L m W : ℕ) (δ : ℝ) : Site → ℝ → Prop
  | .small, g => (narrow Main.data m W).both g δ
  | .leaf s v, g => ∀ hs : 1 ≤ s, Encoder m s v hs g δ
  | .extend u s v, g =>
    let M := min m (s*v)
    ∀ {U E x y : ℝ}, 0 ≤ x → 0 ≤ y →
    (∀ hu : 1 ≤ u, Encoder m u v hu U x) →
    (∀ hp : 1 ≤ rows L u s, Encoder m (rows L u s) (width M u v) hp E y) →
    ∀ hs : 1 ≤ s, Encoder m s v hs (U + g + E) (x + δ + y)
  | .perm r v inv, g => Perm m (.perm r v inv) g δ

theorem realize (A : ℝ) (ha : 0 < A) : ∃ k : Prices,
    ∀ {L m W : ℕ}, 100 ≤ L → 855+(A+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ q ∈ program L m W, ∀ g, physical L m W A k q g →
      action L m W (Real.exp (-A*L)) q g := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Orient Assembly
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Permutation sites of Algorithm 5.1, instantiated with Algorithm 5.3.
The two Fourier primitives in the final row extension are taken from
the same global child list, including individual width clipping. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionChild (cap)
open RowRecursionPrice (boundary)
open RowHalvingScale (base rect calls scale Valid Call Supply tolerance cost)
open InitSchedule (size fits precision)
open GateBounds (narrow)
variable {L m W r v : ℕ} {inv : Bool}

theorem perm_mem (hq : Site.perm r v inv ∈ program L m W)
    (a : ℕ) (ha : a = rect L (cap m r v) r v ∨ a = boundary L (cap m r v) r v) :
    (a,v) ∈ requestList L m W := by sorry

theorem perm_assembly (A : ℝ) (hA : 0 ≤ A) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {L m W r v : ℕ} {inv : Bool},
    100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) → 840+5*2+(A+1+1) ≤ (L:ℝ) →
    Site.perm r v inv ∈ program L m W →
    let M := cap m r v
    let q := precision A L
    ∃ J b : ℕ, (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
      J ≤ b ∧ (b:ℝ)+1 ≤ InitCapacity.factor A 2 * L ∧ size (base L r) J + M ≤ 2^b ∧
      (calls L M r v J).length = 2*J+4 ∧
      (∀ a ∈ calls L M r v J, Valid M r (scale A 2 L) a) ∧
      ∀ (G : Call → ℝ) (F : ℕ → ℕ → ℝ),
      Supply L M r v J G (tolerance A L) →
      (∀ i ∈ fourierChildren L m W,
        (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance A L / 80)) →
      Perm m (.perm r v inv)
        (cost L M r v J b A 2 G (F (rect L M r v) (min W (rect L M r v)))
          (F (boundary L M r v) (min W (boundary L M r v))) K C e c +
          (if inv then signCost M else 0)) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A common node for Algorithm 5.1 and the tensor-power recursion.
Read ordinary gate and tensor receipts in site order, route the promised
widths of the direct Fourier calls, and give every nonempty segment its
two-way implementation. Wiring these pieces into the global inverse QFT
is a separate requirement. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace FourierSchur.RecursionNode
open Recursion GateBounds
open TensorCall (Input exactInput exactOutput)
variable {p A c : ℝ}

theorem split_budget {L : ℝ} (hL : 1 ≤ L) (A : ℝ) :
    Real.exp (-(A+1)*L) + Real.exp (-(A+1)*L) ≤ Real.exp (-A*L) := by sorry

theorem supply (hp : Rank.omega < 2+p) (hA : 0 < A) (hc : 1 ≤ c) :
    ∃ F : ℝ, ∃ E : ℕ, 0 < F ∧
    ∀ {L m W P : ℕ} {xs : List Chunk}, 100 ≤ L → 1 ≤ W → W ≤ m →
      (m:ℝ) ≤ Real.exp L → List.Forall₂ (Receipt m P) (program L m W) xs →
      let B := multiplier L P
      B ≤ Real.exp (c*L) → F*(L:ℝ)^E ≤ B →
      ∃ D : Node m W B,
        List.ofFn D.d = capacities L m W ∧ List.ofFn D.a = xs.flatMap Chunk.tensors ∧
        ∀ X : ℝ, ∀ g : ℕ → ℕ → ℝ,
        let ε := Real.exp (-((A+1+2*c)+12)*L)
        (∀ i, (narrow Main.data (D.d i) (min W (D.d i))).has
          (g (D.d i) (min W (D.d i))) ε) →
        (∀ l, 2 ≤ l → l ≤ segmentSize (radius m W) X →
          (narrow Main.data l l).has (g l l) ε) →
        let zs := liveRows (segmentSize (radius m W) X) (xs.flatMap Chunk.tensors)
        let δ := Real.exp (-(A+1+2*c)*L)
        (∀ i ∈ requestList L m W,
          (narrow Main.data i.1 i.2).has (g i.1 (min W i.1)) ε) ∧
        (∀ z ∈ zs, ∀ ha : 2 ≤ z.1, ∀ b d : ℕ, 1 ≤ b → (b:ℝ) ≤ (L:ℝ)^(2*c) → d ≤ b →
          RoutedBoth (fun x : Input z.2 z.1 b d => exactInput ha x) (fun x => exactOutput ha x)
            (reserve B p g z) δ) ∧
        ((xs.map Chunk.gates).sum:ℝ) + invoice g (fourierChildren L m W) +
          (zs.map (reserve B p g)).sum ≤ D.work p X + D.children X g ∧
        (program L m W).length * Real.exp (-(A+1+4)*L) + zs.length*δ ≤ Real.exp (-A*L) := by sorry

end FourierSchur.RecursionNode

end
end

-- Row Halving Print Calls
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Polynomial-time printing of the entire ordered list of Algorithm 5.3.
Only L and the accuracy exponent use unary inputs. M, r and v use their
ordinary binary encodings. No TM for generating the requests is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open SmallUniform (nplus nprod small_of_cap)
open EffectiveLibraryBinary (nat_eq nat_sub nat_lt)
variable {α : Type} [Data α] {L M r v J A i : α → ℕ}

theorem finishCode_fast (hL : Fast L) (hM : Fast M) (hr : Fast r) (hv : Fast v)
    (hi : Fast i) :
    Fast (fun q => finishCode (L q) (M q) (r q) (v q) (i q)) := by sorry

theorem requestAt_fast (hL : Fast L) (hM : Fast M) (hr : Fast r) (hv : Fast v)
    (hJ : Small J) (hi : Fast i) :
    Fast (fun q => requestAt (L q) (M q) (r q) (v q) (J q) (i q)) := by sorry

theorem callCode_given (hL : Fast L) (hM : Fast M) (hr : Fast r) (hv : Fast v) (hJ : Small J) :
    Fast (fun q => TMList.Rows.mk (callCode (L q) (M q) (r q) (v q) (J q))) := by sorry

theorem callCode_fast (hL : Small L) (hM : Fast M) (hr : Fast r) (hv : Fast v) (hA : Small A) :
    Fast (fun q => TMList.Rows.mk (callCode (L q) (M q) (r q) (v q)
      (explicitJ (L q) (M q) (r q) (A q)))) := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Conjunction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Two tests sharing their scratch bank, followed by one physical conjunction -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

variable {s r H : ℕ}

def fieldAt (hs : s+n ≤ N) (j : Fin n) : Fin N := ⟨s+j.val,by omega⟩
def resultOne (N H : ℕ) (h : 3 ≤ H) : Fin (N+(1+H)) := ⟨N+1,by omega⟩
def resultTwo (N H : ℕ) (h : 3 ≤ H) : Fin (N+(1+H)) := ⟨N+2,by omega⟩

theorem one_zone (N H : ℕ) (h : 3 ≤ H) :
    N ≤ (resultOne N H h).val ∧ (resultOne N H h).val < N+3 := by sorry

theorem two_zone (N H : ℕ) (h : 3 ≤ H) :
    N ≤ (resultTwo N H h).val ∧ (resultTwo N H h).val < N+3 := by sorry

theorem one_two_ne (N H : ℕ) (h : 3 ≤ H) : resultOne N H h ≠ resultTwo N H h := by sorry

theorem one_out_ne (N H : ℕ) (h : 3 ≤ H) : resultOne N H h ≠ wire N H := by sorry

theorem two_out_ne (N H : ℕ) (h : 3 ≤ H) : resultTwo N H h ≠ wire N H := by sorry

theorem zone_space (h : 3+a ≤ H) (N : ℕ) : N+3+(1+a) ≤ N+(1+H) := by sorry

theorem zone_three (h : 3+a ≤ H) : 3 ≤ H := by sorry

def conjunction (hs : s+n ≤ N) (hr : r+m ≤ N) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (T : Circuit (n+(1+a))) (U : Circuit (m+(1+b))) : Circuit (N+(1+H)) :=
  let h := zone_three ha
  probe hs (zone_space ha N) (resultOne N H h) (one_zone N H h) T ++
  probe hr (zone_space hb N) (resultTwo N H h) (two_zone N H h) U ++
  triple (resultOne N H h) (resultTwo N H h) (wire N H)
    (one_two_ne N H h) (one_out_ne N H h) (two_out_ne N H h)

theorem conjunction_length (hs : s+n ≤ N) (hr : r+m ≤ N) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    (T : Circuit (n+(1+a))) (U : Circuit (m+(1+b))) :
    (conjunction hs hr ha hb T U).length = 2*T.length+1+(2*U.length+1)+5 := by sorry

theorem bank_zero (x : Bits N) (i : Fin (N+(1+H))) (hi : N ≤ i.val) :
    join x (zeros (1+H)) i = false := by sorry

theorem bank_read (hs : s+n ≤ N) (x : Bits N) (j : Fin n) (i : Fin (N+(1+H)))
    (hi : i.val = s+j.val) :
    join x (zeros (1+H)) i = (x ∘ fieldAt hs) j := by sorry

theorem conjunction_sets (hs : s+n ≤ N) (hr : r+m ≤ N) (ha : 3+a ≤ H) (hb : 3+b ≤ H)
    {T : Circuit (n+(1+a))} {U : Circuit (m+(1+b))}
    {f : Bits n → Bool} {g : Bits m → Bool} (ht : Sets f T) (hu : Sets g U) :
    Sets (fun x : Bits N => f (x ∘ fieldAt hs) && g (x ∘ fieldAt hr))
      (conjunction hs hr ha hb T U) := by sorry

end FourierSchur.SmallUniform

end
end

-- Digital Pulse Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Algorithm 7.2. Integer arithmetic on actual coordinate words

Input order is empty, which, dual, array, imaginary phase, signed time,
then the two possible r by r arrays of axis pairs for the routed group.
The momentum bit has already selected the coordinate representation.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open ShearGatesWords ShearGatesNumbers ShearGatesDigits
open PulseCoordinate HaarPulse HaarLoops HaarDynamics
open scoped ComplexConjugate Matrix.Norms.L2Operator Classical
variable {g r b q κ f τ : ℕ}

abbrev Params (τ : ℕ) := Bool × Bool × Bool × Bool × Bool × BitVec (τ+2)
abbrev Input (r κ τ : ℕ) := Params τ × Block r κ × Block r κ

def number (x : Input r κ τ) : ℤ := x.1.2.2.2.2.2.toInt
def time (x : Input r κ τ) : ℝ := number x / (2:ℝ)^τ
def reverse (x : Input r κ τ) : Bool := x.1.2.1 && x.1.2.2.1

def axis (x : Input r κ τ) (i j : Fin r) (im : Bool) : BitVec κ :=
  if x.1.2.2.2.1 then
    if im then x.2.2.2 i j else x.2.2.1 i j
  else if im then x.2.1.2 i j else x.2.1.1 i j

def oddAxis (x : Input r κ τ) (i j : Fin r) (im : Bool) : ℤ :=
  2 * (axis x i j im).toInt + 1

def phaseAxis (x : Input r κ τ) (i j : Fin r) (im : Bool) : ℤ :=
  if x.1.2.2.2.2.1 then
    if im then oddAxis x i j false else -oddAxis x i j true
  else oddAxis x i j im

def forwardInt (x : Input r κ τ) (i j : Fin (2*r)) (im : Bool) : ℤ :=
  let a : Fin 2 × Fin r := finProdFinEquiv.symm i
  let b : Fin 2 × Fin r := finProdFinEquiv.symm j
  if (a.1,b.1) = (1,0) then phaseAxis x a.2 b.2 im else 0

def bothInt (x : Input r κ τ) (i j : Fin (2*r)) (im : Bool) : ℤ :=
  forwardInt x i j im + if im then -forwardInt x j i im else forwardInt x j i im

def crop (x : Input r κ τ) (i j : Fin b) (im : Bool) : ℤ :=
  if hi : i.val < 2*r then
    if hj : j.val < 2*r then bothInt x ⟨i.val,hi⟩ ⟨j.val,hj⟩ im else 0
  else 0

def value (z : ℤ) (x : Input r κ τ) (i j : Fin b) (im : Bool) : ℤ :=
  if x.1.1 then 0 else
    (z * number x) * (if reverse x then crop x j i im else -(crop x i j im))

def table (b : ℕ) (z : ℤ) (x : Input r κ τ) : ZPair b :=
  (Matrix.of fun i j => value z x i j false, Matrix.of fun i j => value z x i j true)

def output (b f : ℕ) (z : ℤ) (x : Input r κ τ) : Block b (f+τ+3) :=
  ShearGatesWords.pack (f+τ+3) (table b z x)

/-- Read the two arrays of this group from the actual grid labels. -/
def axesOf (a : Fin g) (w : Axis g r → ZMod (2^κ)) (arr : Bool) : Block r κ :=
  (fun i j => (toMod κ).symm (w ((arr,a,i,j),false)),
   fun i j => (toMod κ).symm (w ((arr,a,i,j),true)))

def register (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ)
    (v : BitVec (τ+2)) (w : Axis g r → ZMod (2^κ)) : Input r κ τ :=
  ((decide (k=0),y.1,dual,y.2.1,y.2.2.2,v),axesOf a w false,axesOf a w true)

theorem axis_register (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ)
    (v : BitVec (τ+2)) (w : Axis g r → ZMod (2^κ)) (i j : Fin r) (im : Bool) :
    toMod κ (axis (register a dual y k v w) i j im) = w ((y.2.1,a,i,j),im) := by sorry

theorem signed_register (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ)
    (v : BitVec (τ+2)) (w : Axis g r → ZMod (2^κ)) (hg : ∃ h, g = 2^h) :
    reverse (register a dual y k v w) =
      ((chosen r hg dual y).which && (chosen r hg dual y).dual) := by sorry

theorem phase_value (x : Input r κ τ) (i j : Fin r) :
    complexInteger (phaseAxis x i j false) (phaseAxis x i j true) =
      (if x.1.2.2.2.2.1 then Complex.I else 1) *
        complexInteger (oddAxis x i j false) (oddAxis x i j true) := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Line
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # One real variable with all other axes already on the grid

The value of the Schwartz function is the entire joint register on the
remaining axes. This construction retains correlations with the data.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 640
open HermiteState SchwartzMap

omit [NeZero N] in
theorem line_integrable (s : Finset (Axis g r)) (m : Axis g r) (x : ℝ)
    (v : Domain V g r) (z : Off m → ZMod N) :
    IntegrableOn (fun u => view s (join m x u) v) (cube z) := by sorry

def lineRaw (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r) (x : ℝ) :
    Domain V g r →ₗ[ℂ] SamplesOn (Off m) N V where
  toFun v := averages N (fun u => view s (join m x u) v)
  map_add' v w := by
    ext z
    simp only [averages,WithLp.ofLp_toLp,average,map_add,integral_add
      (line_integrable s m x v z) (line_integrable s m x w z),smul_add,PiLp.add_apply]
  map_smul' c v := by
    ext z
    simp only [averages,WithLp.ofLp_toLp,average,map_smul,integral_smul,
      PiLp.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

def remainder (N : ℕ) [NeZero N] (m : Axis g r) (v : V) (n : Axis g r → ℕ) :
    SamplesOn (Off m) N V :=
  averages N (fun u => (∏ i : Off m, (wave (n i) (u i) : ℂ)) • v)

theorem lineRaw_atom (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (x : ℝ) (v : V) (n : Axis g r → ℕ) :
    lineRaw N s m x (atom v n) = wave (n m) x • (twist s n • remainder N m v n) := by sorry

theorem line_span (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : Domain V g r) : GaussianSpan (fun x => lineRaw N s m x v) := by sorry

def line (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r) :
    Domain V g r →ₗ[ℂ] 𝓢(ℝ,SamplesOn (Off m) N V) where
  toFun v := (line_span N s m v).schwartz
  map_add' x y := by
    apply SchwartzMap.ext
    exact fun t => (lineRaw N s m t).map_add x y
  map_smul' c x := by
    apply SchwartzMap.ext
    exact fun t => (lineRaw N s m t).map_smul c x

theorem line_apply (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : Domain V g r) (x : ℝ) : line N s m v x = lineRaw N s m x v := by sorry

theorem line_atom (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : V) (n : Axis g r → ℕ) :
    line N s m (atom v n) = level (n m) (twist s n • remainder N m v n) := by sorry

theorem line_fourier [CompleteSpace V] (N : ℕ) [NeZero N]
    (s : Finset (Axis g r)) (m : Axis g r) (hm : m ∉ s) (v : Domain V g r) :
    Errors.radianFourier _ (line N s m v) = line N (insert m s) m v := by sorry

end FourierSchur.PulseGrid

end
end

-- Padded Covariance
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The paired basis change commutes with the set-zero interaction

Both words are in the simultaneous width filtration.  The second
representation is contragredient in the contraction case.  We sum
the operator products in their original order, including the sign
of the dual representation, before applying the two column identities. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarTrace Finset Collective
open scoped Matrix.Norms.L2Operator
variable {k l s : ℕ}

abbrev PairIndex (s : ℕ) := Fin s × Fin s

theorem two_columns (U : Haar.Group s) (x y : PairIndex s) :
    (∑ i : PairIndex s, Haar.weight U i.1 i.2 x * Haar.weight U i.2 i.1 y) =
      if x.swap = y then 1 else 0 := by sorry

def localEntry (k l s : ℕ) (dual which : Bool) (i : PairIndex s) :
    Op (PairSpace k l s) := single k l s dual which 0 0 i.1 i.2

def pairedSum (k l s : ℕ) (dual : Bool) : Op (PairSpace k l s) :=
  ∑ i : PairIndex s, localEntry k l s dual false i * localEntry k l s dual true i.swap

theorem entry_move (dual which : Bool) (U : Haar.Group s) (i : PairIndex s)
    (x : PairSpace k l s) :
    localEntry k l s dual which i (basisChange k l dual U x) =
      ∑ j : PairIndex s, Haar.weight U i.1 i.2 j •
        basisChange k l dual U (localEntry k l s dual which j x) := by sorry

theorem paired_sum_move (dual : Bool) (U : Haar.Group s) (x : PairSpace k l s) :
    pairedSum k l s dual (basisChange k l dual U x) =
      basisChange k l dual U (pairedSum k l s dual x) := by sorry

def zeroLetter (i : Fin s) : Fin (2*s) := finProdFinEquiv ((0 : Fin 2),i)
def blockEntry (k l s : ℕ) (which : Bool) (i j : Fin s) : Op (PairSpace k l s) :=
  ops k l (2*s) s which (zeroLetter i) (zeroLetter j)

def blockHamiltonian (k l s : ℕ) (dual : Bool) : Op (PairSpace k l s) :=
  if dual then contractSum (blockEntry k l s false) (blockEntry k l s true)
  else swapSum (blockEntry k l s false) (blockEntry k l s true)

theorem block_eq (k l s : ℕ) (dual : Bool) :
    blockHamiltonian k l s dual =
      if dual then -pairedSum k l s dual else pairedSum k l s dual := by sorry

theorem block_move (dual : Bool) (U : Haar.Group s) :
    Commute (blockHamiltonian k l s dual) (basisChange k l dual U) := by sorry

theorem block_star (k l s : ℕ) (which : Bool) (i j : Fin s) :
    star (blockEntry k l s which i j) = blockEntry k l s which j i := by sorry

theorem paired_self {R : Type*} [Ring R] [StarRing R]
    (B : Bool → Fin s → Fin s → R) (h : ∀ w i j, star (B w i j) = B w j i)
    (hi : Independent (B false) (B true)) (d : Bool) :
    let H := if d then contractSum (B false) (B true) else swapSum (B false) (B true)
    star H = H := by sorry

theorem block_self (k l s : ℕ) (dual : Bool) :
    star (blockHamiltonian k l s dual) = blockHamiltonian k l s dual := by sorry

def skewBlock (k l s : ℕ) (dual : Bool) (y : ℝ) : Op (PairSpace k l s) :=
  ((-Complex.I)*polarity y*(s:ℂ)⁻¹) • blockHamiltonian k l s dual

theorem skewBlock_star (k l s : ℕ) (dual : Bool) (y : ℝ) :
    star (skewBlock k l s dual y) = -skewBlock k l s dual y := by sorry

def orbit (dual : Bool) (y : ℝ) (x : PairSpace k l s) (t : ℝ) : PairSpace k l s :=
  QueryFlow.pulse (skewBlock k l s dual y) t x

theorem orbit_norm (dual : Bool) (y : ℝ) (x : PairSpace k l s) (t : ℝ) :
    ‖orbit dual y x t‖ = ‖x‖ := by sorry

theorem orbit_deriv (dual : Bool) (y : ℝ) (x : PairSpace k l s) (t : ℝ) :
    HasDerivAt (orbit dual y x) (skewBlock k l s dual y (orbit dual y x t)) t := by sorry

theorem pulse_commute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : E →L[ℂ] E} (h : Commute A B) (x : E) (t : ℝ) :
    QueryFlow.pulse A t (B x) = B (QueryFlow.pulse A t x) := by sorry

theorem orbit_move (dual : Bool) (y : ℝ) (U : Haar.Group s) (x : PairSpace k l s) (t : ℝ) :
    orbit dual y (basisChange k l dual U x) t = basisChange k l dual U (orbit dual y x t) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Schedule Tensor
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse Fock FockCoupling Collective
open scoped TensorProduct

abbrev Sites (k l : ℕ) := Fin k ⊕ Fin l
abbrev Coord (g r : ℕ) := FockCoupling.Entry g r × Bool
abbrev HCoord (g r : ℕ) := HaarLoops.Mode g r × Bool
abbrev Raw (k l g r : ℕ) := HaarPair.Joint k l (2*(g*r))
abbrev JointWord (k l g r : ℕ) := Tableaux.Word k (2*(g*r)) × Tableaux.Word l (2*(g*r))
abbrev DataWord (k l g r : ℕ) := FockCoupling.Data (Sites k l) g r
abbrev Archive (k l g r : ℕ) := FockCoupling.Register (Sites k l) g r

def coord (g r : ℕ) : Coord g r ≃ HCoord g r :=
  (modes g r).prodCongr (Equiv.refl _)

def occ (g r : ℕ) : HaarLoops.Joint g r ≃ Occupation g r :=
  (Equiv.uniqueProd _ _).trans ((coord g r).symm.arrowCongr (Equiv.refl _))

def joined (k l g r : ℕ) : JointWord k l g r ≃ DataWord k l g r :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    ((Equiv.refl _).arrowCongr (full g r).symm)

def flatten (k l g r : ℕ) : Raw k l g r ≃ₗ[ℂ] Vec (JointWord k l g r) :=
  (WithLp.linearEquiv 2 ℂ _).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ _).symm

def package (k l g r : ℕ) : Raw k l g r ≃ₗ[ℂ] Vec (DataWord k l g r) :=
  (flatten k l g r).trans (Finsupp.domLCongr (joined k l g r))

def wordsIn (k l g r : ℕ) : States k l g r →ₗ[ℂ] Vec (DataWord k l g r) :=
  (package k l g r).toLinearMap.comp (HaarPair.space k l (2*(g*r)) (g*r)).subtype

def fockIn (g r : ℕ) : FockDomain.domain (HaarLoops.Joint g r) ≃ₗ[ℂ] Vec (Occupation g r) :=
  (FockDomain.ontoDomain _).symm.trans (Finsupp.domLCongr (occ g r))

def merge (k l g r : ℕ) : Pulse.D k l g r →ₗ[ℂ] Vec (Archive k l g r) :=
  (finsuppTensorFinsupp' ℂ _ _).toLinearMap.comp
    (TensorProduct.map (wordsIn k l g r) (fockIn g r).toLinearMap)

variable {k l g r : ℕ}

theorem merge_injective (k l g r : ℕ) : Function.Injective (merge k l g r) := by sorry

theorem merge_tmul (ψ : States k l g r) (v : Vec (HaarLoops.Joint g r)) :
    merge k l g r (ψ ⊗ₜ[ℂ] (FockDomain.ontoDomain _ v)) =
      finsuppTensorFinsupp' ℂ _ _ (wordsIn k l g r ψ ⊗ₜ[ℂ] Finsupp.domLCongr (R:=ℂ) (occ g r) v) := by sorry

theorem merge_initial (ψ : States k l g r) :
    merge k l g r (initial g r ψ) =
      finsuppTensorFinsupp' ℂ _ _ (wordsIn k l g r ψ ⊗ₜ[ℂ] basis (0 : Occupation g r)) := by sorry

theorem pack_single (x : JointWord k l g r) :
    package k l g r ((flatten k l g r).symm (basis x)) = basis (joined k l g r x) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Execute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Perform the entire recursion on an actual plan. Each occurrence
of each site contributes exactly once, including repeated conversions.
The length test variant only uses the promised input space. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowRecursionChild (Encoder)
open GateBounds (narrow)
variable {L m W d s v a : ℕ} {g : Site → ℝ} {δ : ℝ}

theorem convert_actions (h : ∀ q ∈ convertPair s v, action L m W δ q (g q)) :
    ∀ q ∈ convertPair s v, Perm m q (g q) δ := by sorry

theorem encode (hl : 2 ≤ L) (hd : 0 ≤ δ) (plan : Encoding.Plan (L^5) m W d s v a)
    (h : ∀ q ∈ sites L m d s v, action L m W δ q (g q)) :
    ∀ hs : 1 ≤ s, Encoder m s v hs ((sites L m d s v).map g).sum
      ((sites L m d s v).length*δ) := by sorry

theorem execute (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hd : 0 ≤ δ) (h : ∀ q ∈ program L m W, action L m W δ q (g q)) :
    (narrow Main.data m W).both ((program L m W).map g).sum
      ((program L m W).length*δ) := by sorry

/-- Both directions, including the direct branch, the complete
recursive body and the final root permutation. -/
theorem compile_program (A : ℝ) (ha : 0 < A) : ∃ k : Prices,
    ∀ {L m W : ℕ}, 100 ≤ L → 855+(A+4+1) ≤ (L:ℝ) → (m:ℝ) ≤ Real.exp L →
    1 ≤ W → W ≤ m → m ≤ 4^L →
    ∀ g : Site → ℝ, (∀ q ∈ program L m W, physical L m W (A+4) k q (g q)) →
      (narrow Main.data m W).both ((program L m W).map g).sum (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNode

end
end

-- Recursion Node Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The large rectangular branch of Algorithm 5.1. Both recursive
encoders use the fixed cap m, but the extension's width is computed
at M. No separate extension circuit is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNodeRows
open GateBounds (narrow)
open RowRecursionChild (Encoder)
open RowRecursionPrice (Input rows width Change tolerance cost Supply dimensions boundary)

theorem large (A B : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, ∃ c : ℕ, ∀ {L m M u s w : ℕ} {U E g : ℝ} {G : Change → ℝ},
    M = min m (s*w) → Input L M u s w → ((s*w:ℕ):ℝ) ≤ Real.exp (B*L) →
    7 ≤ (L:ℝ) → 840+5*B+(A+1+1) ≤ (L:ℝ) →
    (∀ hx : 1 ≤ u, Encoder m u w hx U (tolerance A L)) →
    Supply L M u s w G (tolerance (A+1) L) →
    (∀ hp : 1 ≤ rows L u s,
      Encoder m (rows L u s) (width M u w) hp E (tolerance (A+1) L)) →
    (narrow Main.data (boundary L M u w) w).has g (tolerance (A+1) L/80) →
    ∀ hs : 1 ≤ s, Encoder m s w hs
      (charge M u w U (cost L M u s w G E g C c)) (Real.exp (-A*L)) := by sorry

end FourierSchur.RecursionNodeRows

end
end

-- Recursion Node Trace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Check that the executable recursion never relies on fuel exhaustion.
Every internal rectangle contributes exactly one extension, both child
branches survive, and increasing the depth changes no site or direction. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace FourierSchur.RecursionNode
variable {L m W s v d a : ℕ}

def isRect : Site → ℕ
  | .leaf _ _ => 1
  | _ => 0

def isRows : Site → ℕ
  | .extend _ _ _ => 1
  | _ => 0

theorem converted_counts (s v : ℕ) :
    ((convertPair s v).map isRect).sum = 0 ∧
    ((convertPair s v).map isRows).sum = 0 := by sorry

theorem complete (h : Encoding.Plan (L^5) m W d s v a) (extra : ℕ) :
    sites L m (d+extra) s v = sites L m d s v ∧
    ((sites L m d s v).map isRect).sum = ((sites L m d s v).map isRows).sum + 1 := by sorry

theorem no_truncation (hL : 4 ≤ L) (hw : 1 ≤ W) (hw' : W ≤ m) (hm : m ≤ 4^L)
    (hbig : (L^5)^4 < m) (extra : ℕ) :
    program L m W = sites L m (12*L+extra) m W ++ [.perm m W true] ∧
    ((program L m W).map isRect).sum = ((program L m W).map isRows).sum + 1 := by sorry

end FourierSchur.RecursionNode

end

-- Row Halving Paid Execute
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3 on the actual printed schedule. Use the least fitted
alphabet, perform each paid change in order, reverse the charged linear
extension, then remove the prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RowHalvingPaid
open RowHalvingScale
open RowHalvingPrint (explicitJ explicitJ_eq callCode callCode_eq decode)
open RowRecursionPrice (boundary)
open InitLaunch (Domain)
open InitCapacity (factor)
open InitSchedule (size)
open GateBounds (narrow)
open RowHalving (permutation)
open QueryPhysical (Library)

def printed (L M r v A : ℕ) := callCode L M r v (explicitJ L M r A)

theorem execute (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K C : ℝ, ∃ e c : ℕ, ∀ {lib : Library} {L M r v : ℕ}, ∀ h : Input L M r v,
    ((r*v:ℕ):ℝ) ≤ Real.exp (B*L) →
    16*(factor A B + 1) ≤ (L:ℝ) → 840+5*B+((A:ℝ)+1+1+1) ≤ (L:ℝ) →
    let J := explicitJ L M r A
    let codes := printed L M r v A
    ∃ b : ℕ, J ≤ b ∧ (b:ℝ)+1 ≤ factor A B * L ∧ size (base L r) J + M ≤ 2^b ∧
      codes.length = 2*J+4 ∧ codes.map decode = calls L M r v J ∧
      ∀ {Q F : ℕ} {H g g' : ℝ} {T : Call → List ℕ},
      Compiled lib L M r v J Q F H (allot A L) T →
      (narrow Main.data (rect L M r v) v).has g (allot A L / 80) →
      (narrow Main.data (boundary L M r v) v).has g' (allot A L / 80) →
      Certificate lib (fun x : Domain M r v => InitWires.src x.val) (permutation (data h).2.2.1)
        (budget M L J Q A B g g' K C e c) (Real.exp (-(A:ℝ)*L))
        ((2*J+4)*F) H ((codes.map decode).flatMap (emit T)) := by sorry

end FourierSchur.RowHalvingPaid

end
end

-- Row Halving Print Digits
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 5.3. Compute each deformation parameter, including its
signed register at the common precision of the whole halving procedure.
The exact rational is retained for subsequent arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.RowHalvingPrint
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_cast magnitude)
open ElementaryFixed (quant val)
open RowHalvingScale (calls digits Call)
variable {α : Type} [Data α] {p L M r v J : α → ℕ}

theorem exact_z {a : α → Token} (ha : Fast a) :
    Exact (fun i => (decode (a i)).z) := by sorry

def clock (p : ℕ) (a : Token) := (quant p (decode a).z).toNat

theorem clock_fast {a : α → Token} (ha : Fast a) (hp : Small p) :
    Fast (fun i => clock (p i) (a i)) := by sorry

abbrev Digital := Token × ℕ

def digitize (p : ℕ) (a : Token) : Digital :=
  (a,clock p a)

def printDigit (p : ℕ) (a : Call) : Call × ℕ :=
  (a,(quant p a.z).toNat)

def tape (p L M r v J : ℕ) :=
  (callCode L M r v J).map (digitize p)

theorem tape_eq (p L M r v J : ℕ) :
    (tape p L M r v J).map (fun x => (decode x.1,x.2)) =
      (calls L M r v J).map (printDigit p) := by sorry

theorem mapped_fast {β γ : Type} [Data β] [Data γ] {l : α → List β} {f : α → β → γ}
    (hl : Fast (fun a => TMList.Rows.mk (l a)))
    (hf : Fast (fun x : α × β => f x.1 x.2)) :
    Fast (fun a => TMList.Rows.mk ((l a).map (f a))) := by sorry

theorem digitize_fast {a : α → Token} (ha : Fast a) (hp : Small p) :
    Fast (fun i => digitize (p i) (a i)) := by sorry

theorem tape_fast (hp : Small p) (hL : Fast L) (hM : Fast M) (hr : Fast r)
    (hv : Fast v) (hJ : Small J) :
    Fast (fun i => TMList.Rows.mk (tape (p i) (L i) (M i) (r i) (v i) (J i))) := by sorry

theorem clock_error_of_bound (p : ℕ) {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 0) :
    |val (p:=p) (BitVec.ofNat (2*p+4) (quant p x).toNat) - x| ≤
      ((2:ℝ)^p)⁻¹ := by sorry

theorem clock_error {N M r p : ℕ} {a : Token}
    (ha : RowHalvingScale.Valid M r N (decode a)) :
    |val (p:=p) (BitVec.ofNat (2*p+4) (digitize p a).2) - (decode a).z| ≤
      ((2:ℝ)^p)⁻¹ := by sorry

end FourierSchur.RowHalvingPrint

end
end

-- Small Uniform Conjunction TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Definition 2.1 for two actual predicates on a shared, counted register -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
noncomputable section
namespace FourierSchur.SmallUniform
open Model Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM Computability
open TMPlaceCore (cat fast_unsigned)
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallEraseTM Toffoli
open NandCompiler (ket join zeros left right join_left join_right bits_ext)
open BinaryQFT (oneWire pair localGate layout_active)
open scoped Classical
variable {n m N p : ℕ}

open Control (place place_length pack_left pack_right)
open ShuffleLift (slot slot_run slot_ket)
open SmallReflectionTM (Sets wire)
open NandCompiler (separate)
variable {a k t u b : ℕ}

open SmallLayer (isWord)
open SmallBatch (word_iff)
variable {s r N' n' m' A B H : ℕ → ℕ}
  {T : ∀ q, Circuit (n' q+(1+A q))} {U : ∀ q, Circuit (m' q+(1+B q))}

theorem uniform_conjunction
    (hT : Uniform parameters (fun q => n' q+(1+A q)) T)
    (hU : Uniform parameters (fun q => m' q+(1+B q)) U)
    (fs : Fast s) (fr : Fast r) (fn' : Fast n') (fm : Fast m') (fN : Fast N') (fH : Fast H)
    (hs : ∀ q, s q+n' q ≤ N' q) (hr : ∀ q, r q+m' q ≤ N' q)
    (ha : ∀ q, 3+A q ≤ H q) (hb : ∀ q, 3+B q ≤ H q) :
    Uniform parameters (fun q => N' q+(1+H q))
      (fun q => conjunction (hs q) (hr q) (ha q) (hb q) (T q) (U q)) := by sorry

theorem room_fast {α : Type} [Data α] {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => SmallBatch.room (f x) (g x)) := by sorry

theorem pair_left (n m : ℕ) : 0+n ≤ n+m := by sorry

theorem output_price {G F : ℕ} {T : Circuit (n+(1+a))} {U : Circuit (m+(1+b))}
    (ht : T.length ≤ G) (hu : U.length ≤ F) (i : ℕ)
    {s r H : ℕ} (hs : s+n ≤ i) (hr : r+m ≤ i) (ha : 3+a ≤ H) (hb : 3+b ≤ H) :
    (conjunction hs hr ha hb T U).length ≤ SmallBatch.price G F := by sorry

theorem pair_sets {X Y : Type} {x : X → Bits n} {y : Y → Bits m}
    {T : Circuit (n+(1+a))} {U : Circuit (m+(1+b))} {h : ℕ}
    (ha : 3+a ≤ h) (hb : 3+b ≤ h)
    (hx : Sets (isWord x) T) (hy : Sets (isWord y) U) :
    Sets (isWord (fun z : X × Y => join (x z.1) (y z.2)))
      (conjunction (pair_left n m) le_rfl ha hb T U) := by sorry

end FourierSchur.SmallUniform

end
end

-- Digital Pulse Encoded
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Identifying the integer output with the physical coordinate pulse
No rounded real comparison occurs in the implementation. The identification
with pad uses idempotence at points of the output lattice.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open ShearGatesWords ShearGatesNumbers ShearGatesDigits
open PulseCoordinate HaarPulse HaarDynamics HaarQuadrature FockFields
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Classical Real
variable {g r b q κ f τ : ℕ}

def centerScale (r κ : ℕ) : ℝ := Grid.spacing (2^κ) / 2 / √(2*(r:ℝ))

section
variable (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ)
    (v : BitVec (τ+2)) (w : Axis g r → ZMod (2^κ))
    (hg : ∃ h, g = 2^h) (hk : 1 ≤ κ)

include hk in
theorem center_axis (i j : Fin r) :
    axisEntry (PulseCoordinate.midpoint w) false (mode y.2.1 false a i j) =
      (centerScale r κ : ℂ) * complexInteger
        (oddAxis (register a dual y k v w) i j false)
        (oddAxis (register a dual y k v w) i j true) := by sorry

include hk in
theorem center_forward (i j : Fin (2*r)) :
    forward (chosen r hg dual y) (PulseCoordinate.midpoint w) (letter r a i) (letter r a j) =
      (centerScale r κ : ℂ) * complexInteger
        (forwardInt (register a dual y k v w) i j false)
        (forwardInt (register a dual y k v w) i j true) := by sorry

include hk in
theorem center_both (i j : Fin (2*r)) :
    block (chosen r hg dual y) a (PulseCoordinate.midpoint w) i j =
      (centerScale r κ : ℂ) * complexInteger
        (bothInt (register a dual y k v w) i j false)
        (bothInt (register a dual y k v w) i j true) := by sorry

end
theorem range_crop (hr : 2*r ≤ b) (i : Fin b) (h : ¬i.val < 2*r) :
    i ∉ Set.range (Fin.castLEEmb hr) := by sorry

theorem extend_crop (hr : 2*r ≤ b) (x : Input r κ τ) (M : Mat (2*r)) (α : ℂ)
    (h : ∀ i j, M i j = α * complexInteger (bothInt x i j false) (bothInt x i j true))
    (i j : Fin b) :
    extend (Fin.castLEEmb hr) M i j =
      α * complexInteger (crop x i j false) (crop x i j true) := by sorry

theorem extend_swap {u : ℕ} (e : Fin u ↪ Fin b) (M : Mat u) :
    extend e Mᵀ = (extend e M)ᵀ := by sorry

theorem extend_signed {u : ℕ} (e : Fin u ↪ Fin b) (M : Mat u) (dual : Bool) (α : ℝ) :
    extend e (signedMatrix dual (α • M)) = α • signedMatrix dual (extend e M) := by sorry

theorem scaled_formula (x : Input r κ τ) (hx : x.1.1 = false)
    (hr : 2*r ≤ b) (hr' : 0 < r) (hq : 0 < q)
    (M : Mat (2*r)) (h : ∀ i j, M i j = (centerScale r κ : ℂ) *
      complexInteger (bothInt x i j false) (bothInt x i j true))
    (f : ℕ) (z : ℤ) :
    scaled (f+τ) (table b z x) =
      pulse (Fin.castLEEmb hr) (reverse x) (time x) q (gain r q κ f z • M) := by sorry

theorem lattice_numerator (d : ℕ) (x : ℤ) :
    numerator d ((x:ℝ) / 2^d) = x := by sorry

theorem lattice_table (d : ℕ) (X : ZPair b) :
    integerTable d (scaled d X) = X := by sorry

theorem controls_eq (hr : 2*r ≤ b) (hr' : 0 < r) (hq : 0 < q) (hk : 1 ≤ κ)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (k : ℕ) (v : BitVec (τ+2))
    (w : Axis g r → ZMod (2^κ)) (hg : ∃ h, g = 2^h) (f : ℕ) (z : ℤ) :
    let x := register a dual y k v w
    let p := chosen r hg dual y
    output b f z x = pad (Fin.castLEEmb hr) (p.which && p.dual) (time x) q (f+τ) k
      (gain r q κ f z • block p a (PulseCoordinate.midpoint w)) := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Digital Pulse Wires
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Clean reversible synthesis of the signed integer tensor controls
Each output component uses a constant number of multiplications,
additions and bit selectors. No numerical branch is chosen by comparing
a real value against a rounding boundary.
-/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic
open BitCircuit IntegerGates RoutingCircuit Model NandCompiler
open ShearGatesWords
variable {A B : Type} [Encoding A] [Encoding B]
variable {r κ τ b f w i j k : ℕ}

theorem from_id {v : A → B} (h : From (fun x => x) v i) : HasCost v i := by sorry

def Enc (w : ℕ) (v : A → ℤ) (i : ℕ) := HasCost (fun x => BitVec.ofInt w (v x)) i

namespace Enc
variable {u v : A → ℤ}

theorem widen (h : Enc w u i) (hi : i ≤ j) : Enc w u j := by sorry

theorem const (A : Type) [Encoding A] (w : ℕ) (x : ℤ) :
    Enc w (fun _ : A => x) 2 := by sorry

theorem word {p : ℕ} {x : A → BitVec p} (hp : 1 ≤ p) (hx : HasCost x i) :
    Enc w (fun a => (x a).toInt) i := by sorry

theorem add (h : Enc w u i) (g : Enc w v j) :
    Enc w (fun x => u x + v x) (i+j+wordCost w) := by sorry

theorem mul (h : Enc w u i) (g : Enc w v j) :
    Enc w (fun x => u x * v x) (i+j+wordCost w) := by sorry

theorem neg (h : Enc w u i) : Enc w (fun x => -(u x)) (2+i+wordCost w) := by sorry

theorem choose {a : A → Bool} (hc : HasCost a k) (h : Enc w u i) (g : Enc w v j) :
    Enc w (fun x => if a x then u x else v x) (k+(i+j)+w*3) := by sorry

end Enc

theorem axis_wires (i j : Fin r) (im : Bool) :
    HasCost (fun x : Input r κ τ => axis x i j im) (κ*3) := by sorry

def unit (κ w : ℕ) := 4+κ*3+w*3+wordCost w

theorem odd_wires (hk : 1 ≤ κ) (i j : Fin r) (im : Bool) :
    Enc w (fun x : Input r κ τ => oddAxis x i j im) (2*unit κ w) := by sorry

theorem phase_wires (hk : 1 ≤ κ) (i j : Fin r) (im : Bool) :
    Enc w (fun x : Input r κ τ => phaseAxis x i j im) (6*unit κ w) := by sorry

theorem forward_wires (hk : 1 ≤ κ) (i j : Fin (2*r)) (im : Bool) :
    Enc w (fun x : Input r κ τ => forwardInt x i j im) (6*unit κ w) := by sorry

theorem both_wires (hk : 1 ≤ κ) (i j : Fin (2*r)) (im : Bool) :
    Enc w (fun x : Input r κ τ => bothInt x i j im) (15*unit κ w) := by sorry

theorem crop_wires (hk : 1 ≤ κ) (i j : Fin b) (im : Bool) :
    Enc w (fun x : Input r κ τ => crop x i j im) (15*unit κ w) := by sorry

theorem value_wires (hk : 1 ≤ κ) (z : ℤ) (i j : Fin b) (im : Bool) :
    Enc w (fun x : Input r κ τ => value z x i j im) (40*unit κ w) := by sorry

def budget (b κ τ f : ℕ) :=
  b^2 * (40*unit κ (f+τ+3)) + b^2 * (40*unit κ (f+τ+3))

theorem output_cost (r b τ f : ℕ) (z : ℤ) (hk : 1 ≤ κ) :
    HasCost (output (r:=r) (κ:=κ) (τ:=τ) b f z) (budget b κ τ f) := by sorry

theorem reversible (r b τ f : ℕ) (z : ℤ) (hk : 1 ≤ κ) :
    ∃ F : Bits (width (Input r κ τ)) → Bits (width (Block b (f+τ+3))),
      (∀ x, F (code x) = code (output b f z (x : Input r κ τ))) ∧
      ∃ u, u ≤ 16*budget b κ τ f ∧
      ∃ c : Circuit (width (Input r κ τ)+width (Block b (f+τ+3))+u),
        c.length ≤ 192*budget b κ τ f + width (Block b (f+τ+3)) ∧
        Bennett.BothWays c (xorPerm F) ∧
        ∀ S : Submodule ℂ (Space (width (Input r κ τ)+width (Block b (f+τ+3)))),
          CleanImplements c S ((quantum (xorPerm F)).toLinearIsometry.comp S.subtypeₗᵢ) 0 := by sorry

end FourierSchur.DigitalPulse.Arithmetic

end
end

-- Pulse Grid Pack
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # Norm and exact reindexing of the partially digitized axis -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 210000
noncomputable section
namespace FourierSchur.PulseGrid
open FockUnitary HaarLoops HaarPulse Pulse HaarQuadrature PulseCoordinate HaarDynamics
open scoped Classical Real TensorProduct InnerProductSpace
open HaarLoops Fock FockDomain FockCoordinate Finset MeasureTheory
variable {g r N : ℕ} [NeZero N] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
set_option synthInstance.maxSize 640
open HermiteState SchwartzMap GridOperators
variable [CompleteSpace V]

theorem line_norm (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : Domain V g r) : ‖(line N s m v).toLp 2 volume‖ ≤ ‖v‖ := by sorry

omit [CompleteSpace V] in
def pack {M : Type} [Fintype M] [DecidableEq M] (N : ℕ) [NeZero N]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (m : M) :
    SamplesOn M N V ≃ₗᵢ[ℂ] Samples N (SamplesOn (Off m) N V) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ V ((Equiv.funSplitAt m (ZMod N)).trans
    (Equiv.sigmaEquivProd _ _).symm)).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ _ => V))

omit [CompleteSpace V] in
theorem pack_apply {M : Type} [Fintype M] [DecidableEq M] (m : M) (u : SamplesOn M N V)
    (x : ZMod N) (z : Off m → ZMod N) : pack N V m u x z = u (join m x z) := by sorry

theorem pack_line (N : ℕ) [NeZero N] (s : Finset (Axis g r)) (m : Axis g r)
    (v : Domain V g r) :
    pack N V m (averages N (fun u => view s u v)) =
      E N _ ((line N s m v).toLp 2 volume) := by sorry

end FourierSchur.PulseGrid

end
end

-- Schwartz Bounds Fourier Unitary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Plancherel extension on the original product measure identifies the two
physical quadratures on every Hilbert-space vector. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace FourierSchur.SchwartzBounds
open MeasureTheory SchwartzMap FourierTransform WithLp
open HaarLoops HaarPulse Pulse FockUnitary PulseCoordinate HaarDynamics UniformSpace
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l g r : ℕ}

theorem basis_angular (v : W k l g r) :
    basisMap k l g r true v =
      angular (Axis g r) (States k l g r) (basisMap k l g r false v) := by sorry

end FourierSchur.SchwartzBounds

end
end

-- Padded Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! # The input subspace for the vacuum identity

The simultaneous Schur filtration alone does not impose the set-zero
condition. Characterise this additional support restriction by annihilation
by all set-one matrix units. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarPair HaarTrace Collective Tableaux WordCasimir Finset
variable {k l s d : ℕ}

def oneLetter (i : Fin s) : Fin (2*s) := finProdFinEquiv ((1 : Fin 2),i)

def SetZero (x : PairSpace k l s) : Prop :=
  ∀ a b, x.val (a,b) ≠ 0 →
    (∀ i j, a i ≠ oneLetter j) ∧ (∀ i j, b i ≠ oneLetter j)

def inactive (k l s : ℕ) (w : Bool) (i j : Fin s) : Op (PairSpace k l s) :=
  ops k l (2*s) s w (oneLetter i) (oneLetter j)

theorem kills_absent (v : V k d) (i j : Fin d)
    (h : ∀ a, vec k d v a ≠ 0 → ∀ z, a z ≠ j) : E k i j v = 0 := by sorry

theorem absent_of_kills (v : V k d) (j : Fin d) (h : E k j j v = 0)
    (a : Word k d) (ha : vec k d v a ≠ 0) (z : Fin k) : a z ≠ j := by sorry

theorem setZero_iff (x : PairSpace k l s) :
    SetZero x ↔ ∀ w i j, inactive k l s w i j x = 0 := by sorry

theorem inactive_block (k l s : ℕ) (w u : Bool) (i j a b : Fin s) :
    Commute (inactive k l s w i j) (blockEntry k l s u a b) := by sorry

theorem inactive_H (k l s : ℕ) (d w : Bool) (i j : Fin s) :
    Commute (inactive k l s w i j) (blockHamiltonian k l s d) := by sorry

theorem SetZero.orbit {x : PairSpace k l s} (hx : SetZero x) (dual : Bool) (y t : ℝ) :
    SetZero (PaddedPhysical.orbit dual y x t) := by sorry

theorem setZero_oriented (x : PairSpace k l s) (d : Bool) :
    SetZero x ↔ ∀ w i j, single k l s d w 1 1 i j x = 0 := by sorry

theorem SetZero.basis {x : PairSpace k l s} (hx : SetZero x)
    (dual : Bool) (U : Haar.Group s) : SetZero (basisChange k l dual U x) := by sorry

theorem SetZero.smul {x : PairSpace k l s} (hx : SetZero x) (c : ℂ) :
    SetZero (c • x) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Schedule Osc
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace FourierSchur.PaddedPhysical
open HaarLoops HaarPulse Fock FockCoupling Oscillator HaarQuadrature
open scoped TensorProduct

variable {k l g r : ℕ}

theorem basis_ind {X : Type} (P : Vec X → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ c : ℂ, ∀ x, P x → P (c • x)) (hb : ∀ i, P (basis i)) (v : Vec X) : P v := by sorry

def injectAux (v : Vec (DataWord k l g r)) (u : Vec (HaarLoops.Joint g r)) :
    Vec (Archive k l g r) :=
  finsuppTensorFinsupp' ℂ _ _ (v ⊗ₜ[ℂ] Finsupp.domLCongr (R:=ℂ) (occ g r) u)

theorem injectAux_basis (a : DataWord k l g r) (n : HCoord g r → ℕ) :
    injectAux (basis a) (basis ((),n)) = basis (a, n ∘ coord g r) := by sorry

theorem rename_update (n : HCoord g r → ℕ) (i : Coord g r) (v : ℕ) :
    Function.update n (coord g r i) v ∘ coord g r = Function.update (n ∘ coord g r) i v := by sorry

theorem injectAux_ladder (v : Vec (DataWord k l g r)) (u : Vec (HaarLoops.Joint g r))
    (i : Coord g r) :
    injectAux v (act (create (coord g r i)) u) = act (create i) (injectAux v u) ∧
    injectAux v (act (star (create (coord g r i))) u) =
      act (star (create i)) (injectAux v u) := by sorry

theorem merge_ladder (i : Coord g r) (x : Pulse.D k l g r) :
    merge k l g r (fockMap _ g r (create (coord g r i)) x) =
      act (create i) (merge k l g r x) ∧
    merge k l g r (fockMap _ g r (star (create (coord g r i))) x) =
      act (star (create i)) (merge k l g r x) := by sorry

theorem merge_Q (i : Coord g r) (q : Bool) (x : Pulse.D k l g r) :
    merge k l g r (fockMap _ g r (Q q (coord g r i)) x) = act (Q q i) (merge k l g r x) := by sorry

theorem merge_entry (i : Entry g r) (q t : Bool) (x : Pulse.D k l g r) :
    merge k l g r (fockMap _ g r (entry r q t (modes g r i)) x) =
      act (entry r q t i) (merge k l g r x) := by sorry

end FourierSchur.PaddedPhysical

end
end

-- Recursion Node Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An explicit request table for the recursive encoder. The table is
selected using only precision and geometry, before receiving any
basis changes or recursive Fourier circuits. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace FourierSchur.RecursionNode
open RowHalvingScale (Call tolerance calls base rect Valid scale)
open RowRecursionPrice (changes deformation boundary)
open GateBounds (narrow)
open RowRecursionChild (cap)
open InitSchedule (size fits precision)
variable {L m W u s v : ℕ}

def row (L u s v : ℕ) (a : RowRecursionPrice.Change) : Call :=
  ⟨a,s+v,deformation L u⟩

def batch (L m : ℕ) (J : ℕ) : Site → List Call
  | .small | .leaf _ _ => []
  | .extend u s v => (changes L (cap m s v) u s v).map (row L u s v)
  | .perm r v _ => calls L (cap m r v) r v J

def feed (L m : ℕ) (J : ℕ) (q : Site) (G : Call → ℝ) (δ : ℝ) : Prop :=
  ∀ a ∈ batch L m J q, ∀ h : 1 ≤ a.change.alphabet,
    AppendPort.Change a.change.cap a.change.alphabet a.change.limit h
      (Real.exp (-Real.pi*a.z)) (G a) δ

structure Rates where
  node : Prices
  K : ℝ
  C : ℝ
  e : ℕ
  c : ℕ

def bill (L m W : ℕ) (A : ℝ) (k : Rates) (J b : ℕ)
    (G : Call → ℝ) (F : ℕ → ℕ → ℝ) : Site → ℝ
  | .small => m*(20*(L:ℝ))^k.node.smallPower
  | .leaf s v => k.node.leaf * (cap m s v : ℕ) * (L:ℝ)^k.node.leafPower
  | .extend u s v =>
    let M := cap m s v
    let z := boundary L M u v
    RecursionNodeRows.localCost L M u s v (fun a => G (row L u s v a))
      (F z (min W z)) k.node.row k.node.rowPower
  | .perm r v inv =>
    let M := cap m r v
    let z := rect L M r v
    let y := boundary L M r v
    RowHalvingScale.cost L M r v J b A 2 G (F z (min W z)) (F y (min W y))
      k.K k.C k.e k.c + (if inv then signCost M else 0)

def timed (L m : ℕ) (A : ℝ) (J b : ℕ) : Site → Prop
  | .perm r v _ =>
    let M := cap m r v
    let q := precision A L
    (∀ j < J, ¬ fits M q (size (base L r) j)) ∧ fits M q (size (base L r) J) ∧
    J ≤ b ∧ (b:ℝ)+1 ≤ InitCapacity.factor A 2 * L ∧ size (base L r) J + M ≤ 2^b ∧
    (calls L M r v J).length = 2*J+4 ∧
    (∀ a ∈ calls L M r v J, Valid M r (scale A 2 L) a)
  | _ => J = 0 ∧ b = 0

theorem row_fourier_mem (h : Site.extend u s v ∈ program L m W) :
    (boundary L (cap m s v) u v,v) ∈ requestList L m W := by sorry

theorem threshold_le (A : ℝ) (L : ℕ) :
    tolerance A L ≤ RowRecursionPrice.tolerance A L := by sorry

theorem instantiate (A : ℝ) (ha : 0 ≤ A) (p : Prices) :
    ∃ k : Rates, k.node = p ∧
    ∀ {L m W : ℕ}, 100 ≤ L → 1 ≤ W → W ≤ m → m ≤ 4^L → (m:ℝ) ≤ Real.exp L →
    16*(InitCapacity.factor A 2 + 1) ≤ (L:ℝ) → 855+(A+1) ≤ (L:ℝ) →
    ∀ q ∈ program L m W, ∃ J b : ℕ, timed L m A J b q ∧
    ∀ (G : Call → ℝ) (F : ℕ → ℕ → ℝ),
    feed L m J q G (tolerance A L) →
    (∀ i ∈ fourierChildren L m W,
      (narrow Main.data i.1 i.2).has (F i.1 i.2) (tolerance A L / 80)) →
    physical L m W A k.node q (bill L m W A k J b G F q) := by sorry

end FourierSchur.RecursionNode

end
end
