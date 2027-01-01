import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.AlphabetCircuits.GridSurround
import Reference.PulseCircuits.VariableSites
import Reference.SparsePulses.PlaceProgram
import Reference.PulseGeneration.EdgePhysical
import Reference.AlphabetCircuits.HotControl
import Reference.SparsePulses.Resources

-- Pulse Slot Variable Vacuum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The Gaussian vacuum identity is independent of how the paired words
are stored. In particular, the two masks need not be known to the circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Grid GridGaussian GridOperators GaussianDeficit GridFourier
open ExactThree (ket zeroBits)
open GaussianPreparation (realCost gaussian_signed)

def prepareAt (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (d : Bool)
    (v : W k l g r) := onGrid g r κ J (encodeBasis (2^κ) k l g r d v)

theorem vacuum_at (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (d : Bool) (v : States k l g r) :
    prepareAt κ J d ((family k l g r).incl (initial g r v)) =
      withSeed (bank κ g r) (J v) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Iterate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Iterate a seeded isometric encoding of any physical width. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open PulseGrid
open Finset PulseCompact PulseCoordinate FockUnitary HaarLoops HaarPulse HaarTail
open HaarDynamics HaarFinalParam HaarQuadrature PaddedPhysical
open Model (run Circuit)
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {I : Type*} {k l g r h L c D K κ n : ℕ} {A a C ε : ℝ}
variable {y u : ℝ}

variable {N m : ℕ}

theorem iterate (dual : Bool) (encode : States k l g r → Fin n → Model.Space κ)
    (U : Circuit N) (hw : κ ≤ N)
    (y : ℝ) (m : ℕ) (hm : 0 < m) (x : I → States k l g r)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (he : ∀ w : I → States k l g r, (∀ i, SetZero (w i)) →
      HasSum (fun i => ‖w i‖^2) 1 →
      CoherentBound (fun i z => defect U hw
        (encode (w i) z)
        (encode
          (orbit dual y (w i) (PaddedTime.scale y m ^ 4)) z)) ε) :
    CoherentBound (fun i z => defect (repetition U m) hw
      (encode (x i) z)
      (encode
        (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i)) z))
      (m*ε) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Excite
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preparing the Gaussian factors for any isometric embedding, sharing
the same physical gate list over all choices of the embedding. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Grid GridGaussian GridOperators GaussianDeficit GridFourier
open ExactThree (ket zeroBits)
open GaussianPreparation (realCost gaussian_signed)

open Control (flat place)
def readyState (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (dual : Bool)
    (dist : Haar.Design (g*r)) (x : States k l g r) (z : Fin dist.n) :=
  prepareAt κ J false ((PaddedPhysical.preparation k l g r dual dist x) z)

def blankData (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (dual : Bool) (dist : Haar.Design (g*r)) (v : States k l g r)
    (z : Fin dist.n) :=
  withSeed (ket (zeroBits (gridBits g r κ)))
    (J (seededData dual dist v z))

def excite (κ n : ℕ) (c : Circuit (gridBits g r κ)) :=
  place (flat (gridBits g r κ) (n)) c

theorem excite_length (κ n : ℕ) (c : Circuit (gridBits g r κ)) :
    (excite (g:=g) (r:=r) κ n c).length = c.length := by sorry

theorem excite_at (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (c : Circuit (gridBits g r κ)) (dual : Bool)
    (dist : Haar.Design (g*r)) (v : States k l g r) (z : Fin dist.n) :
    ‖Model.run (excite (g:=g) (r:=r) κ n c) (blankData κ J dual dist v z) -
      readyState κ J dual dist v z‖ =
      ‖Model.run c (ket (zeroBits _)) - bank κ g r‖ * ‖seededData dual dist v z‖ := by sorry

theorem excite_reference {I : Type*} (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (c : Circuit (gridBits g r κ)) (dual : Bool)
    (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) :
    CircuitBound (excite (g:=g) (r:=r) κ n c)
      (fun i => blankData κ J dual dist (x i))
      (fun i => readyState κ J dual dist (x i))
      ‖Model.run c (ket (zeroBits _)) - bank κ g r‖ := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Ends
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Execute the same front and back Gaussian preparation for all active
lengths. The bound is on the whole family of reference vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open Grid GridGaussian GridOperators GaussianDeficit GridFourier
open ExactThree (ket zeroBits)
open GaussianPreparation (realCost gaussian_signed)

open HaarFinalParam
variable {L c D K : ℕ} {a A : ℝ}

theorem endpoints (n : ℕ)
    (hg : g = Moments.groupCount K (bits L c D)) (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (a*L)) :
    let p := clockDepth a A L c
    let κ := 2*p
    ∃ C : Circuit (gridBits g r κ + n),
      C.length ≤ prepPrice p g r ∧ (dagger C).length = C.length ∧
      ∀ {k l : ℕ} (J : States k l g r →ₗᵢ[ℂ] Model.Space n) {I : Type*} (dual : Bool) (dist : Haar.Design (g*r)) (x : I → States k l g r),
        HasSum (fun i => ‖x i‖^2) 1 →
        let y := fun i => blankData κ J dual dist (x i)
        let z := fun i => readyState κ J dual dist (x i)
        CircuitBound C y z (Real.exp (-(A*L))) ∧
          CircuitBound (dagger C) z y (Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Surround
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The charging of the two preparation passes on an arbitrary data layout. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open RationalPair (library)
open PaddedPhysical (countPower)
open Control (place flat)
open GridFlagAux (turn)
variable {N L d : ℕ} {ε δ : ℝ}
variable {I : Type*}

theorem vacuum_steps (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (dual : Bool) (D : Haar.Design (g*r))
    (h : gridBits g r κ + n ≤ N)
    (C : Circuit (gridBits g r κ + n)) (U : Circuit N)
    (x y : I → States k l g r)
    (h₁ : CircuitBound C (fun i => blankData κ J dual D (x i))
      (fun i => readyState κ J dual D (x i)) δ)
    (h₂ : CoherentBound (fun i z => defect U h
      (readyState κ J dual D (x i) z)
      (readyState κ J dual D (y i) z)) ε)
    (h₃ : CircuitBound C (fun i => blankData κ J dual D (y i))
      (fun i => readyState κ J dual D (y i)) δ) :
    CoherentBound (fun i z => defect (surround h C U) h
      (blankData κ J dual D (x i) z) (blankData κ J dual D (y i) z)) (δ+ε+δ) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord NandCompiler
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic
open Finset
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

def tableBits (q : Requests p m) (t : Fin m) (b : ℕ) (S : Signals (2^w) κ τ)
    (x : Source p w k) (v : Source p w l) :=
  code ((d.fill v,c.rest q t (b^2) x),S,(c.out q (b^2) x).2.2 t)

theorem sliced_bits (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (b : ℕ)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : Distribution k l (2^w) a)
    (u : Source p w l) (j : Packed k (letters (2^w) a)) :
    let i := attach b u j
    let s := part m hk dual y v z x i
    concat (spectator c d q t (b^2) i)
      (code (ports ((s.row j.2.2).src b (cap_letters w) (by positivity)))) =
    tableBits c d q t b (signals a dual y v z) (order k (letters (2^w) a) j) u := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Identity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord NandCompiler
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic SmallCycleControl HaarTail
open Finset
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

def tableState (q : Requests p m) (t : Fin m) (b : ℕ) (S : Signals (2^w) κ τ)
    (x : PairWords k l (2^p) (2^w) → ℂ) :=
  ∑ u, x u • ket (tableBits c d q t b S u.1 u.2)

theorem table_eq (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (b : ℕ)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x : PairWords k l (2^p) (2^w) → ℂ) :
    routedInput c d hk q t b dual y v z (readRow a x) =
      tableState c d q t b (signals a dual y v z) x := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Simulate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

theorem table_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (z : Axis (2^p) (2^w) → ZMod (2^κ)) (x x' : PairWords k l (2^p) (2^w) → ℂ) :
    let n := idleWidth K p w m b t
    let f := tableState c d q t b (signals a dual y v z)
    let L := width (Labels k l (2^p) (2^w))
    let g := assembled hr hb hk (address (k:=k) (l:=l) (r:=2^w) (a:=a)) dual y v z
    ‖defect (beside n V) (Nat.add_le_add_left e n) (f x) (f x')‖^2 =
      ‖defect (beside L U) (Nat.add_le_add_left h L) (g (readRow a x)) (g (readRow a x'))‖^2 := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Grid
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

def inputGrid (q : Requests p m) (t : Fin m) (b : ℕ)
    (a : Word p) (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2))
    (x : GridAmplitudes k l p w κ) :=
  allCells (fun z => tableState c d q t b (signals a dual y v z) (x z))

theorem table_grid_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (x x' : GridAmplitudes k l p w κ) :
    let n := idleWidth K p w m b t
    let f := inputGrid (κ:=κ) c d q t b a dual y v
    let L := width (Labels k l (2^p) (2^w))
    let g := idealGrid (l:=l) (κ:=κ) hk hr hb a dual y v
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j) (f x) (f x')‖ =
      ‖defect (beside j (beside L U)) (Nat.add_le_add_left (Nat.add_le_add_left h L) j) (g x) (g x')‖ := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Sample
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

theorem sampleLeft_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := fun ψ => inputGrid c d q t b a dual y (clockWord τ sample)
      (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y ψ)
    let n := idleWidth K p w m b t
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f v) (f (guardedBlock k l op b u a v))‖ =
      PulseCompact.Program.costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample u v := by sorry

theorem sampleRight_error (hk : l ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := fun ψ => inputGrid d c q t b a dual y (clockWord τ sample)
      (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y ψ)
    let n := idleWidth K p w m b t
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f v) (f (guardedBlock k l op b u a v))‖ =
      PulseCompact.Program.costRight (k:=k) (l:=l) hr hb h U hg a dual y hk sample u v := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Wave
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

theorem wavesLeft_error (hk : k ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (u : ℝ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := fun ψ => inputGrid c d q t b a dual y (clockWord τ u)
      (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y ψ)
    let n := idleWidth K p w m b t
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f v) (f (guardedBlock k l op b u a v))‖ =
      costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk u v := by sorry

theorem wavesRight_error (hk : l ≤ K) (q : Requests p m) (hq : PulseRoute.Unique q)
    (t : Fin m) (ht : q t = some a) (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b)
    (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K m b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (u : ℝ)
    (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := fun ψ => inputGrid d c q t b a dual y (clockWord τ u)
      (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y ψ)
    let n := idleWidth K p w m b t
    let j := gridBits (2^p) (2^w) κ
    ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f v) (f (guardedBlock k l op b u a v))‖ =
      costRight (k:=k) (l:=l) hr hb h U hg a dual y hk u v := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Placed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail
open scoped Classical
variable {K k l p w m b N κ τ M : ℕ}
variable (c : Frame p w K k) (d : Frame p w K l)

abbrev wide (K p w b κ τ M : ℕ) := width (After K p w b κ τ) +
  (M-rowWidth K (2^p) b w κ τ)

def put (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (t : Word p) :
    Circuit (wide K p w b κ τ M) :=
  callOn (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) t e V

theorem put_length (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (t : Word p) :
    (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V t).length = V.length := by sorry

theorem inputGrid_eq (t : Word p) (b : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (τ+2)) (x : GridAmplitudes k l p w κ) :
    PulseRoutePlace.tableGrid t (fun z => spread (controls dual y v z)) (payload c d b) x =
      inputGrid c d (allGroups p) t b t dual y v x := by sorry

theorem place_error (t : Word p) (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (x x' : GridAmplitudes k l p w κ) :
    let n := idleWidth K p w (2^p) b t
    let j := gridBits (2^p) (2^w) κ
    let f := inputGrid (κ:=κ) c d (allGroups p) t b t dual y v
    let W := put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V t
    ‖defect W (Nat.le_add_right _ _) (batch c d b dual y v x) (batch c d b dual y v x')‖ =
      ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f x) (f x')‖ := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Step
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

def stageLeft (b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (v : W k l (2^p) (2^w)) :=
  batch c d b dual y (clockWord τ u) (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)

theorem stepLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageLeft c d b κ τ hg dual y u
    ‖defect (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      groupCost hr hb h U hg j dual y hk hl u v := by sorry

def stageRight (b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (v : W k l (2^p) (2^w)) :=
  batch d c b dual y (clockWord τ u) (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)

theorem stepRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageRight c d b κ τ hg dual y u
    ‖defect (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      groupCost hr hb h U hg j dual y hk hl u v := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Play
section
/- Frozen Comparator reference only. Never imported by the solution. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}
variable (c : Frame p w K k) (d : Frame p w K l)

theorem playLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageLeft c d b κ τ hg dual y sample
    ‖defect (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v := by sorry

theorem playRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageRight c d b κ τ hg dual y sample
    ‖defect (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Before
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Clock insertion and removal for the two orientations before a shared scan. -/
set_option autoImplicit false
set_option maxHeartbeats 3750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

def preLeft (b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (x : Bundle p w K) :=
  batch x.c x.d b dual y (clockWord τ u)
    (wavesLeft (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state)

theorem beforeLeft (K b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) :
    Reach (source (K:=K) (w:=w) κ hg dual y)
      (preLeft b κ τ hg dual y u) (loadCost (Pair p w K) K p w b κ τ) := by sorry

def preRight (b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (x : Bundle p w K) :=
  batch x.d x.c b dual y (clockWord τ u)
    (wavesRight (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state)

theorem beforeRight (K b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) :
    Reach (source (K:=K) (w:=w) κ hg dual y)
      (preRight b κ τ hg dual y u) (loadCost (Pair p w K) K p w b κ τ) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Embed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Isometric representation on physical mask registers for each summand.
No renormalization occurs when passing to the finite grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open PulseGrid
abbrev Width (K p w κ : ℕ) := gridBits (2^p) (2^w) κ + width (Pair p w K)

def padData (c : Frame p w K k) (f : Frame p w K l) :
    States k l (2^p) (2^w) →ₗᵢ[ℂ] Space (width (Pair p w K)) where
  toFun v := registerPair c f v
  map_add' v x := by
    simp only [registerPair,Submodule.coe_add,PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [registerPair,SetLike.val_smul,PiLp.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum]
  norm_map' v := by
    exact ShuffleLift.norm_basis (fun i => code (paired c f i))
      (fun _ _ he => paired_inj c f (Encoding.inj he)) (fun i => v.val i)

def initial (κ : ℕ) (q : Bool) (x : Bundle p w K) : Space (Width K p w κ) :=
  onGrid (2^p) (2^w) κ (padData x.c x.d)
    (encodeBasis (2^κ) x.k x.l (2^p) (2^w) q x.state)

theorem contraction (κ : ℕ) (q : Bool) (x : Bundle p w K)
    (v w' : W x.k x.l (2^p) (2^w)) :
    ‖initial κ q { x with state := v } - initial κ q { x with state := w' }‖ ≤ ‖v-w'‖ := by sorry

theorem source_eq (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (x : Bundle p w K) :
    source κ hg dual y x =
      allCells (κ:=κ) (fun z => registerPair x.c x.d
        (routeBasis x.k x.l (chosen (2^w) hg dual y)
        (encodeBasis (2^κ) x.k x.l (2^p) (2^w) y.2.2.1 x.state z))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Trig
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Controlling a site on both the mask bit and the same design seed. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open OriginalAlphabet
variable {I : Type} {a b : ℕ} {key : I → Bits a}

theorem trig (i : Fin K) {C : Circuit (b+a)} {U : I → Circuit b}
    (hC : Branches key C (fun z => run (U z))) :
    ∃ E : Circuit (width (Bits K)+b+a), E.length ≤ 22*C.length ∧
      ∀ z, ∃ F : Circuit (width (Bits K)+b),
        (∀ ψ, Model.split (flat _ a) (run E ψ) (key z) =
          run F (Model.split (flat _ a) ψ (key z))) ∧
        ∀ ψ s, Model.split (splitAt K b) (run F ψ) s =
          if onBit K s i then run (U z) (Model.split (splitAt K b) ψ s)
          else Model.split (splitAt K b) ψ s := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Sector
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A finite orthogonal decomposition indexed by each pair of occupation
masks and all assignments outside the masks. No choice of active length
appears in the type of the physical input. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open SiteWidth (wordEquiv)
abbrev Sector (p w K : ℕ) := Σ s : Bits K, Spare p w s
abbrev Sectors (p w K : ℕ) := Sector p w K × Sector p w K

def extract (u : Initial p w K) : Sector p w K :=
  ⟨u.1,(wordEquiv (occupied u.1) u.2).1⟩

def mark (u : Initial p w K) : Initial p w K := (separate u).1
def label (s : Sector p w K) : Initial p w K := mark (s.1,live s.1 s.2 (fun _ => 0))

theorem read_mark (u : Initial p w K) : extract (mark u) = extract u := by sorry

theorem read_label (s : Sector p w K) : extract (label s) = s := by sorry

def marks (i : Sectors p w K) := code (label i.1,label i.2)

theorem marks_inj (p w K : ℕ) : Function.Injective (marks (p:=p) (w:=w) (K:=K)) := by sorry

abbrev Fib (i : Sectors p w K) :=
  W (occupied i.1.1).card (occupied i.2.1).card (2^p) (2^w)

abbrev Super (p w K : ℕ) := (i : Sectors p w K) → Fib i

def enter (i : Sectors p w K) (v : Fib i) : Bundle p w K :=
  ⟨_,_,.sites i.1.1 i.1.2,.sites i.2.1 i.2.2,v⟩

def together (κ : ℕ) (q : Bool) (v : Super p w K) :=
  ∑ i, initial κ q (enter i (v i))

theorem marked (s : Sector p w K) (u : Source p w (occupied s.1).card) :
    mark (s.1,live s.1 s.2 u) = label s := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Walk
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One shared seed controls all the letters. Skips on the mask cost no
ancilla and are exact on arbitrary spectator states. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open OriginalAlphabet
variable {I : Type} {a b : ℕ} {key : I → Bits a}

theorem walk_list (d : ℕ) {C : Circuit (width (Fin d)+a)} {U : I → Circuit (width (Fin d))}
    (hC : Branches key C (fun z => run (U z))) (L : List (Fin K)) :
    let n := width (Tableaux.Word K d)
    ∃ E : Circuit (width (Bits K)+n+a), E.length ≤ L.length*(22*C.length) ∧
      ∀ z, ∃ F : Circuit (width (Bits K)+n),
        (∀ ψ, Model.split (flat _ a) (run E ψ) (key z) =
          run F (Model.split (flat _ a) ψ (key z))) ∧
        ∀ ψ s, Model.split (splitAt K n) (run F ψ) s =
          run (selected d (U z) (onBit K s) L) (Model.split (splitAt K n) ψ s) := by sorry

theorem mask_walk (K d : ℕ) {C : Circuit (width (Fin d)+a)} {U : I → Circuit (width (Fin d))}
    (hC : Branches key C (fun z => run (U z))) :
    let M := width (Bits K)+width (Tableaux.Word K d)
    ∃ E : Circuit (M+a), E.length ≤ K*(22*C.length) ∧
      ∃ F : I → Circuit M, Branches key E (fun z => run (F z)) ∧
        ∀ z, gated K d (U z) (F z) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Physical grid states, before the letter change and at the row scan. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open PulseGrid
attribute [local instance 9000] HaarPulse.Pulse.realNormed

theorem basis (K p w κ : ℕ) (dual : Bool) (y : PulseChoice) :
    ∃ B : Circuit (Width K p w κ), B.length ≤ walshCost K p y ∧
      ∀ x : Bundle p w K, run B (initial κ y.2.2.1 x) =
        source κ ⟨p,rfl⟩ dual y x := by sorry

def evolve (op : Pulse (2^p) (2^w)) (t : ℝ) (x : Bundle p w K) : Bundle p w K :=
  { x with state := (op.groupH x.k x.l).U t x.state }

theorem basis_error (dual : Bool) (y : PulseChoice) (t : ℝ) (b : ℕ)
    (e : Width K p w κ ≤ M) (V : Circuit M) (B : Circuit (Width K p w κ))
    (hB : ∀ x : Bundle p w K, run B (initial κ y.2.2.1 x) = source κ ⟨p,rfl⟩ dual y x)
    (x : Bundle p w K) :
    let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
    let f := initial (K:=K) (p:=p) (w:=w) κ y.2.2.1
    let g := source (K:=K) (p:=p) (w:=w) κ ⟨p,rfl⟩ dual y
    let a := { x with state := groupedPulse x.k x.l op b t x.state }
    ‖defect (wrap e B V) e (f x) (f (evolve op t x))‖ ≤
      ‖defect V e (g x) (g a)‖ + 2 * ‖overflow x.k x.l op b x.state‖ := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Copy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Record the two masks and their inactive letters without learning the
active words. This separates all sectors even during erroneous executions. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

abbrev Data (p w K κ : ℕ) := Tape p w κ × Pair p w K

def tagData (x : Data p w K κ) := ((mark x.2.1,mark x.2.2),x)
def chargeTag (p w K κ : ℕ) := 192*((preCost p w K+preCost p w K+0)+0)+
  3*(width (Data p w K κ)+width (Pair p w K × Data p w K κ))

theorem tag_exact (p w K κ : ℕ) :
    Reach (fun x : Data p w K κ => ket (code x))
      (fun x => ket (code (tagData x))) (chargeTag p w K κ) := by sorry

theorem tag_read (i : Sectors p w K) (v : Fib i) (z : Tape p w κ)
    (u : Words (occupied i.1.1).card (occupied i.2.1).card p w) :
    let x := (z,paired (enter i v).c (enter i v).d u)
    code (tagData x) = Control.pack (GridFlagAux.turn (Control.flat (width (Pair p w K))
      (width (Data p w K κ)))) (marks i) (code x) := by sorry

theorem plain (κ : ℕ) (q : Bool) (x : Bundle p w K) :
    initial κ q x =
    bare (paired x.c x.d) (κ:=κ) (fun z i =>
      (encodeBasis (2^κ) x.k x.l (2^p) (2^w) q x.state z).val i) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The one-hot design branch in the binary register, including the
sector bit in the highest position. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open OriginalAlphabet
variable {I : Type} {a b : ℕ} {key : I → Bits a}

open RationalPair (library)
open HaarPair (secondUnitary)
open VacuumGrid (letter_size letter_wire)

theorem reindex_branch {m : ℕ} {X : Type} (e : n = m)
    (x : X → Bits n) (y : X → Bits m)
    (hxy : ∀ i j, y i (finCongr e j) = x i j)
    (U : I → X → X → ℂ) {C : Circuit (n+a)} {V : I → Circuit n}
    (hC : Branches key C (fun z => run (V z)))
    (hV : ∀ z i j, run (V z) (ket (x i)) (x j) = U z j i) :
    ∃ E : Circuit (m+a), E.length = C.length ∧
      ∃ F : I → Circuit m, Branches key E (fun z => run (F z)) ∧
        ∀ z i j, run (F z) (ket (y i)) (y j) = U z j i := by sorry

def digitChange {s : ℕ} (e : s = 2^b) (dual : Bool) (z : Hot.Word b n) :=
  Haar.onSets (secondUnitary (PairLibrary.matrixCast e (run (Hot.digitCircuit z))) dual)

theorem digit (e : 2^p*2^w = 2^b) (dual : Bool) (n : ℕ) :
    ∃ E : Circuit (width (CharAt p w)+n*library.choices b),
      E.length = n*(library.choices b*9) ∧
      ∃ F : Hot.Word b n → Circuit (width (CharAt p w)),
        Branches Hot.label E (fun z => run (F z)) ∧
        ∀ z, Letter (p:=p) (w:=w) (F z) (digitChange e dual z) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Switch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The grid transform acts on the common physical register, including
inactive sites, with the original continuous-to-grid error. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable

open PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

open Finset BitCircuit
def switchPrice (K p w κ : ℕ) :=
  4*((2^p)*(2^w))*(2^w)*(κ^2+3*κ+2) + 22*K*(p+1)

theorem shift_error (hκ : 0 < κ) (d q : Bool) (x : Bundle p w K) :
    let ms := (univ : Finset (Axis (2^p) (2^w))).toList
    let C := switchCircuit κ (width (Pair p w K)) ms d q
    ‖run C (initial κ d x) - initial κ q x‖ =
      ‖changeDefect (k:=x.k) (l:=x.l) (2^κ) ms d q x.state‖ := by sorry

def Changes (dual : Bool) (y : PulseChoice) (d : Bool) (B : Circuit (Width K p w κ)) :=
  ∀ x : Bundle p w K,
    ‖run B (initial κ d x) - source κ ⟨p,rfl⟩ dual y x‖ =
      ‖changeDefect (k:=x.k) (l:=x.l) (2^κ)
        (univ : Finset (Axis (2^p) (2^w))).toList d y.2.2.1 x.state‖

theorem prepare_step (K p w : ℕ) (hκ : 0 < κ) (dual : Bool) (y : PulseChoice) (d : Bool) :
    ∃ B : Circuit (Width K p w κ), B.length ≤ switchPrice K p w κ ∧
      Changes (K:=K) (p:=p) (w:=w) (κ:=κ) dual y d B := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Tag
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Copy both sector labels coherently for the whole direct sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open PulseSparse (Requests)
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary
open PulseGrid (average)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
open PulseGrid (inBasisCells)
open RoutingCircuit
open OriginalAlphabet.PulseAddress
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

open NandCompiler PulseGrid

def tagged (κ : ℕ) (q : Bool) (v : Super p w K) :=
  PulseCompact.join marks (fun i => initial κ q (enter i (v i)))

theorem copy_all (p w K κ : ℕ) (q : Bool) :
    Reach (together (p:=p) (w:=w) (K:=K) κ q) (tagged κ q) (chargeTag p w K κ) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Side
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One physical pair of seed-controlled operations works for all sizes of the occupied subsets. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open OriginalAlphabet
variable {I : Type} {a b : ℕ} {key : I → Bits a}

open RationalPair (library)
open HaarPair (basisChange)
open HaarLoops
variable {l : ℕ}

theorem join_branches {C D : Circuit (n+a)} {U V : I → Circuit n}
    (hC : Branches key C (fun z => run (U z)))
    (hD : Branches key D (fun z => run (V z))) :
    ∃ E : Circuit (n+n+a), E.length = C.length+D.length ∧
      Branches key E (fun z => run (both (U z) (V z))) := by sorry

theorem sides (K : ℕ) (e : 2^p*2^w = 2^b) (dual : Bool) (n : ℕ) :
    ∃ E : Circuit (width (Pair p w K)+n*library.choices b),
      E.length ≤ (K+K)*(22*(n*(library.choices b*9))) ∧
      ∃ F : Hot.Word b n → Circuit (width (Pair p w K)),
        Branches Hot.label E (fun z => run (F z)) ∧
        ∀ {k l} (c : Frame p w K k) (f : Frame p w K l)
          (z : Hot.Word b n) (v : States k l (2^p) (2^w)),
          run (F z) (padData c f v) = padData c f
            (basisChange k l dual (PairLibrary.matrixCast e (run (Hot.digitCircuit z))) v) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Check
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Tail losses inside the common physical register. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable

open PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

open Finset
variable {I : Type*} {n : ℕ} {ε : ℝ}

def embedding (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ) (dual : Bool)
    (y : PulseChoice) (v : HaarPulse.Pulse.W k l (2^p) (2^w)) :=
  source κ ⟨p,rfl⟩ dual y (⟨k,l,c₁,c₂,v⟩ : Bundle p w K)

theorem distance (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ) (dual : Bool)
    (y : PulseChoice) (v v' : HaarPulse.Pulse.W k l (2^p) (2^w)) :
    ‖embedding c₁ c₂ κ dual y v - embedding c₁ c₂ κ dual y v'‖ ≤ ‖v - v'‖ := by sorry

theorem coherent (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ) (dual : Bool)
    (y₀ : PulseChoice)
    (x y : I → Multi (Fin n) (HaarPulse.Pulse.W k l (2^p) (2^w)))
    (h : (Summable fun i => ‖x i - y i‖^2) ∧ √(∑' i, ‖x i - y i‖^2) ≤ ε) :
    CoherentBound (fun i z => embedding c₁ c₂ κ dual y₀ (x i z) - embedding c₁ c₂ κ dual y₀ (y i z)) ε := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Prelude
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact masked prelude on both words and the retained design register. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open Model NandCompiler BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open Control (place flat split_pack place_run pack)
open GridFlagAux (turn)
open scoped Classical Matrix
variable {p w k K d n : ℕ}

open OriginalAlphabet
variable {I : Type} {b L D l : ℕ} {a : ℝ}

open RationalPair (library)
open HaarLoops HaarFinalParam OriginalAlphabet.VacuumGrid ShuffleLift
open PaddedPhysical (countPower)

def designPrice (K L D : ℕ) (a : ℝ) :=
  seedSize L D a + (K+K)*(22*(seedSize L D a * 9))

theorem prelude (K : ℕ) (e : 2^p*2^w = 2^bits L countPower D)
    (hL : 240 ≤ L) (a : ℝ) (dual : Bool) :
    let dist := library.sampler e hL a
    ∃ C : Circuit (width (Pair p w K)+seedSize L D a), C.length ≤ designPrice K L D a ∧
      ∀ {k l} (c : Frame p w K k) (f : Frame p w K l) (v : States k l (2^p) (2^w)),
        run C (clean _ (seedSize L D a) (padData c f v)) =
          ∑ z, slot (flat _ _) (Hot.key e hL a z) (padData c f (seededData dual dist v z)) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Loss from the guarded products at the end of a real pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable

open PulseSlot.Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

open Finset
variable {I : Type*}
theorem guard_transition (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ)
    (hg : (2^p) = Moments.groupCount K (bits L c D)) (hr : (2^w) = Moments.groupSize K (bits L c D))
    (dual : Bool) (dist : Haar.Design ((2^p)*(2^w))) (x : I → States k l (2^p) (2^w))
    (seq : ℕ → PulseChoice) (t : ℕ → ℝ)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hd : letI : NeZero ((2^p)*(2^w)) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ cap L c) (hk : k ≤ (2^p)*(2^w)*(2^w)) (hk' : l ≤ (2^p)*(2^w)*(2^w))
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |t i| ≤ duration L c)
    (hA : Real.exp (A+4*(a+1)) ≤ L) :
    let op := chosen (2^w) (chosen_count hg) dual
    let v := fun j i => pulseState (k:=k) (l:=l) (g:=(2^p)) (r:=(2^w)) dual dist (x i) (op ∘ seq) t j
    let R := groupedPulse k l (op (seq h)) (HaarTail.capacity (2^w) L c) (t h)
    let f := embedding c₁ c₂ κ dual (seq h)
    CoherentBound (fun i z => f (R (v h i z)) - f (v (h+1) i z))
      (2*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Variable

end
end
