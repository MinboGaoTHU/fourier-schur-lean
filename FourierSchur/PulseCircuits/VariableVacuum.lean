import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.PulseCircuits.VariableSites
import FourierSchur.SparsePulses.PlaceProgram
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.AlphabetCircuits.HotControl
import FourierSchur.SparsePulses.Resources

-- Pulse Slot Variable Vacuum
section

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
      withSeed (bank κ g r) (J v) := by
  change allCells (κ:=κ) (g:=g) (r:=r) (fun z => J
    (encodeBasis (2^κ) k l g r d ((family k l g r).incl (initial g r v)) z)) = _
  simp only [projection,map_smul,allCells,PulseCompact.join,TensorCall.controlled,one_smul,withSeed]
  refine Fintype.sum_equiv (Equiv.ofBijective _ ⟨grid_inj g r κ,grid_surj g r κ⟩) _ _ ?_
  intro z
  rw [← bank_at z]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Iterate
section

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
      (m*ε) := by
  let f := fun w : States k l g r => orbit dual y w (PaddedTime.scale y m ^ 4)
  let v := fun j i => f^[j] (x i)
  have hv (j : ℕ) (i : I) : SetZero (v j i) ∧ ‖v j i‖ = ‖x i‖ := by
    induction j with
    | zero => exact ⟨hx i,rfl⟩
    | succ j ih =>
      have heq : v (j+1) i = f (v j i) := Function.iterate_succ_apply' f j (x i)
      rw [heq]
      exact ⟨ih.1.orbit _ _ _,(orbit_norm _ _ _ _).trans ih.2⟩
  let S := fun j i z => encode (v j i) z
  have hs (j : ℕ) (_ : j < m) :
      CoherentBound (fun i z => defect U hw (S j i z) (S (j+1) i z)) ε := by
    have hnorm : HasSum (fun i => ‖v j i‖^2) 1 := by
      simpa only [fun i => (hv j i).2] using hn
    have hS : S (j+1) = fun i z => encode (f (v j i)) z := by
      funext i z
      simp only [S,v,Function.iterate_succ_apply']
    rw [hS]
    exact he (v j) (fun i => (hv j i).1) hnorm
  have hh := repeat_reference U hw S m hs
  have hend (i : I) : v m i =
      QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i) :=
    orbit_end dual y m hm (x i)
  have hS : S m = fun i z => encode
      (QueryPrecision.evolution (blockHamiltonian k l (g*r) dual) (g*r:ℕ) y (x i)) z := by
    funext i z
    simp only [S,hend]
  rw [hS] at hh
  exact hh

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Excite
section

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
    (excite (g:=g) (r:=r) κ n c).length = c.length := Control.place_length _ _

theorem excite_at (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (c : Circuit (gridBits g r κ)) (dual : Bool)
    (dist : Haar.Design (g*r)) (v : States k l g r) (z : Fin dist.n) :
    ‖Model.run (excite (g:=g) (r:=r) κ n c) (blankData κ J dual dist v z) -
      readyState κ J dual dist v z‖ =
      ‖Model.run c (ket (zeroBits _)) - bank κ g r‖ * ‖seededData dual dist v z‖ := by
  have h : readyState κ J dual dist v z =
      withSeed (bank κ g r) (J (seededData dual dist v z)) :=
    vacuum_at κ J false (seededData dual dist v z)
  rw [h,blankData,excite,left_run,left_norm,LinearIsometry.norm_map]

theorem excite_reference {I : Type*} (κ : ℕ) (J : States k l g r →ₗᵢ[ℂ] Model.Space n) (c : Circuit (gridBits g r κ)) (dual : Bool)
    (dist : Haar.Design (g*r)) (x : I → States k l g r)
    (hx : HasSum (fun i => ‖x i‖^2) 1) :
    CircuitBound (excite (g:=g) (r:=r) κ n c)
      (fun i => blankData κ J dual dist (x i))
      (fun i => readyState κ J dual dist (x i))
      ‖Model.run c (ket (zeroBits _)) - bank κ g r‖ := by
  simp only [CircuitBound,CoherentBound,excite_at,mul_pow,← mul_sum,seeded_mass]
  have h := hx.mul_left (‖Model.run c (ket (zeroBits _)) - bank κ g r‖^2)
  exact ⟨h.summable,by rw [h.tsum_eq,mul_one,Real.sqrt_sq (norm_nonneg _)]⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Ends
section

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
          CircuitBound (dagger C) z y (Real.exp (-(A*L))) := by
  intro p κ
  obtain ⟨c₀,hc,he⟩ := prepare_bank p g r (clock_bounds hL ha hA).1
  refine ⟨excite (g:=g) (r:=r) κ n c₀,(excite_length (g:=g) (r:=r) _ _ _).trans_le hc,
    dagger_cost _,?_⟩
  intro k l J I dual dist x hx y z
  have h := circuit_weaken (excite_reference κ J c₀ dual dist x hx)
    (he.trans (prep_clock hL ha hA hD hg hr))
  exact ⟨h,circuit_reverse h⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Surround
section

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
      (blankData κ J dual D (x i) z) (blankData κ J dual D (y i) z)) (δ+ε+δ) := by
  let B := fun v : I → States k l g r => padColumns h (fun i => blankData κ J dual D (v i))
  let S := fun v : I → States k l g r => padColumns h (fun i => readyState κ J dual D (v i))
  have hmid : CircuitBound U (S x) (S y) ε := h₂
  have hstart : CircuitBound (extendCircuit h C) (B x) (S x) δ := extend_bound h h₁
  have hend : CircuitBound (extendCircuit h C) (B y) (S y) δ := extend_bound h h₃
  exact circuit_append (circuit_append hstart hmid) (circuit_reverse hend)

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Table
section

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
    tableBits c d q t b (signals a dual y v z) (order k (letters (2^w) a) j) u := by
  intro i s
  let R := register a dual y j.1.card v z
  let input := order k (letters (2^w) a) j
  have hr : c.rest q t (b^2) input = c.rest q t (b^2) (exampleWord i) :=
    rest_stable c q hq t ht i j.2.2 rfl
  have hj : packed a input = j := Equiv.symm_apply_apply _ _
  cases c with
  | sites s₀ z₀ =>
    have he := row_src s₀ z₀ a hq ht b input R
    dsimp only at he
    rw [hj] at he
    have hrow : s.row j.2.2 = member s₀ j.1 m j.2.2 R := rfl
    rw [hrow,he]
    unfold tableBits
    conv_rhs => rw [GridFlagAux.code_pair,hr]
    rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Identity
section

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
      tableState c d q t b (signals a dual y v z) x := by
  let D := readRow a x
  let F := fun (i : KeyFor k l w a) (j : Tableaux.Word i.2.1.card (2*2^w)) =>
    ket (concat (spectator c d q t (b^2) i)
      (code (ports (((part m hk dual y v z D i).row j).src b (cap_letters w) (by positivity)))))
  have he : routedInput c d hk q t b dual y v z D = ∑ i : KeyFor k l w a, ∑ j,
      branch b (D i.1 i.2.1 i.2.2.1) i.2.2.2 j • F i j := by
    simp only [routedInput,PulseCompact.join,TensorCall.controlled,one_smul,Slice.start,
      map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn,concat,F]
    rfl
  rw [he,expand_rows,tableState,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (order k (letters (2^w) a))]
  apply sum_congr rfl
  intro j _
  unfold F
  rw [sliced_bits c d hk q hq t ht b dual y v z D u j]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Simulate
section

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
      ‖defect (beside L U) (Nat.add_le_add_left h L) (g (readRow a x)) (g (readRow a x'))‖^2 := by
  intro n f L g
  unfold f
  rw [← table_eq c d hk q hq t ht b dual y v z x,← table_eq c d hk q hq t ht b dual y v z x']
  exact routed_error c d hk q hq t ht hr hb h U e V hf dual y v z (readRow a x) (readRow a x')

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Grid
section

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
      ‖defect (beside j (beside L U)) (Nat.add_le_add_left (Nat.add_le_add_left h L) j) (g x) (g x')‖ := by
  intro n f L g j
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  unfold f g inputGrid idealGrid
  rw [allCells_error _ _ _ (Nat.add_le_add_left e n),allCells_error _ _ _ (Nat.add_le_add_left h L)]
  exact Finset.sum_congr rfl (fun z _ => table_error c d hk q hq t ht hr hb h U e V hf dual y v z (x z) (x' z))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Sample
section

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
      PulseCompact.Program.costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk sample u v := by
  intro op f n j
  exact table_grid_error c d hk q hq t ht hr hb h U e V hf dual y (clockWord τ sample)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u a v))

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
      PulseCompact.Program.costRight (k:=k) (l:=l) hr hb h U hg a dual y hk sample u v := by
  intro op f n j
  exact table_grid_error d c hk q hq t ht hr hb h U e V hf dual y (clockWord τ sample)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u a v))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Wave
section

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
      costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk u v := by
  intro op f n j
  exact table_grid_error c d hk q hq t ht hr hb h U e V hf dual y (clockWord τ u)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u a v))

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
      costRight (k:=k) (l:=l) hr hb h U hg a dual y hk u v := by
  intro op f n j
  exact table_grid_error d c hk q hq t ht hr hb h U e V hf dual y (clockWord τ u)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u a v))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Placed
section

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
    (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V t).length = V.length :=
  call_length t e V

theorem inputGrid_eq (t : Word p) (b : ℕ) (dual : Bool) (y : PulseChoice)
    (v : BitVec (τ+2)) (x : GridAmplitudes k l p w κ) :
    PulseRoutePlace.tableGrid t (fun z => spread (controls dual y v z)) (payload c d b) x =
      inputGrid c d (allGroups p) t b t dual y v x := by
  rfl

theorem place_error (t : Word p) (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M)
    (dual : Bool) (y : PulseChoice) (v : BitVec (τ+2)) (x x' : GridAmplitudes k l p w κ) :
    let n := idleWidth K p w (2^p) b t
    let j := gridBits (2^p) (2^w) κ
    let f := inputGrid (κ:=κ) c d (allGroups p) t b t dual y v
    let W := put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V t
    ‖defect W (Nat.le_add_right _ _) (batch c d b dual y v x) (batch c d b dual y v x')‖ =
      ‖defect (beside j (beside n V)) (Nat.add_le_add_left (Nat.add_le_add_left e n) j)
        (f x) (f x')‖ := by
  intro n j f W
  have H := PulseRoutePlace.grid_error (g:=2^p) (r:=2^w) (κ:=κ)
    (S:=Signals (2^w) κ τ) (V:=Initial p w K) (D:=MetaAt p w K (2^p))
    (R:=Cell K w (2^p) b) (H:=Header τ) t e V (fun _ => header dual y v)
    (fun z => spread (controls dual y v z)) (payload c d b) x x'
  dsimp only at H
  rw [inputGrid_eq,inputGrid_eq] at H
  exact H

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Step
section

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
      groupCost hr hb h U hg j dual y hk hl u v := by
  intro op f
  have E : PulseCompact.groupCost hr hb h U hg j dual y hk hl u v =
      costLeft (k:=k) (l:=l) hr hb h U hg j dual y hk u v := by
    unfold PulseCompact.groupCost
    exact if_neg (by simp [hy])
  have A := (place_error c d (b:=b) (κ:=κ) (τ:=τ) j e V dual y
    (clockWord τ u) (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u j v))).trans
    (wavesLeft_error (k:=k) (l:=l) (w:=w) (a:=j) c d hk (allGroups p) (all_unique p) j rfl
      hr hb h U e V hf hg dual y u v)
  exact A.trans E.symm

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
      groupCost hr hb h U hg j dual y hk hl u v := by
  intro op f
  have E : PulseCompact.groupCost hr hb h U hg j dual y hk hl u v =
      costRight (k:=k) (l:=l) hr hb h U hg j dual y hl u v := by
    unfold PulseCompact.groupCost
    exact if_pos hy
  have A := (place_error d c (b:=b) (κ:=κ) (τ:=τ) j e V dual y
    (clockWord τ u) (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u j v))).trans
    (wavesRight_error (k:=k) (l:=l) (w:=w) (a:=j) c d hl (allGroups p) (all_unique p) j rfl
      hr hb h U e V hf hg dual y u v)
  exact A.trans E.symm

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Play
section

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
      PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v := by
  intro op f
  have E : PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v =
      PulseCompact.Program.costLeft (k:=k) (l:=l) hr hb h U hg j dual y hk sample u v := by
    unfold PulseCompact.Program.groupCost
    exact if_neg (by simp [hy])
  have A := (place_error c d (b:=b) (κ:=κ) (τ:=τ) j e V dual y
    (clockWord τ sample) (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesLeft (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u j v))).trans
    (sampleLeft_error (k:=k) (l:=l) (w:=w) (a:=j) c d hk (allGroups p) (all_unique p) j rfl
      hr hb h U e V hf hg dual y sample u v)
  exact A.trans E.symm

theorem playRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth K (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ)
    (j : Word p) (v : W k l (2^p) (2^w)) :
    let op := chosen (2^w) hg dual y
    let f := stageRight c d b κ τ hg dual y sample
    ‖defect (put (K:=K) (w:=w) (κ:=κ) (τ:=τ) (b:=b) e V j) (Nat.le_add_right _ _)
        (f v) (f (guardedBlock k l op b u j v))‖ =
      PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v := by
  intro op f
  have E : PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u v =
      PulseCompact.Program.costRight (k:=k) (l:=l) hr hb h U hg j dual y hl sample u v := by
    unfold PulseCompact.Program.groupCost
    exact if_pos hy
  have A := (place_error d c (b:=b) (κ:=κ) (τ:=τ) j e V dual y
    (clockWord τ sample) (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y v)
    (wavesRight (k:=k) (l:=l) (w:=w) κ hg dual y (guardedBlock k l op b u j v))).trans
    (sampleRight_error (k:=k) (l:=l) (w:=w) (a:=j) c d hl (allGroups p) (all_unique p) j rfl
      hr hb h U e V hf hg dual y sample u v)
  exact A.trans E.symm

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Before
section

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
      (preLeft b κ τ hg dual y u) (loadCost (Pair p w K) K p w b κ τ) := by
  obtain ⟨N,a,c,ha,hc,U,hU,H⟩ := load_ket (K:=K) (κ:=κ) (w:=w) (p:=p)
    id (ordered K p w) b dual y (clockWord τ u)
    (Clock.circuit _) (Clock.length _).2 (Clock.prepare _).1
  refine ⟨N,a,c,ha,hc,U,hU,?_⟩
  intro x
  unfold source bare preLeft batch PulseRoutePlace.physical
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg (fun v => wavesLeft (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state z i • v)
    (H (z,paired x.c x.d i))

def preRight (b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) (x : Bundle p w K) :=
  batch x.d x.c b dual y (clockWord τ u)
    (wavesRight (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state)

theorem beforeRight (K b κ τ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (u : ℝ) :
    Reach (source (K:=K) (w:=w) κ hg dual y)
      (preRight b κ τ hg dual y u) (loadCost (Pair p w K) K p w b κ τ) := by
  obtain ⟨N,a,c,ha,hc,U,hU,H⟩ := load_ket (K:=K) (κ:=κ) (w:=w) (p:=p)
    Prod.swap (reversed K p w) b dual y (clockWord τ u)
    (Clock.circuit _) (Clock.length _).2 (Clock.prepare _).1
  refine ⟨N,a,c,ha,hc,U,hU,?_⟩
  intro x
  rw [source_right]
  unfold bare preRight batch PulseRoutePlace.physical
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg (fun v => wavesRight (k:=x.k) (l:=x.l) (w:=w) κ hg dual y x.state z i • v)
    (H (z,paired x.d x.c i))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Embed
section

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
    ‖initial κ q { x with state := v } - initial κ q { x with state := w' }‖ ≤ ‖v-w'‖ := by
  rw [initial,initial,← map_sub,LinearIsometry.norm_map,← map_sub]
  exact encodeBasis_norm (2^κ) q (v-w')

theorem source_eq (κ : ℕ) (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice)
    (x : Bundle p w K) :
    source κ hg dual y x =
      allCells (κ:=κ) (fun z => registerPair x.c x.d
        (routeBasis x.k x.l (chosen (2^w) hg dual y)
        (encodeBasis (2^κ) x.k x.l (2^p) (2^w) y.2.2.1 x.state z))) := by
  unfold source bare allCells PulseCompact.join TensorCall.controlled registerPair
  simp only [one_smul,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [GridFlagAux.code_pair (tapeOf z) (paired x.c x.d i)]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Trig
section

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
          else Model.split (splitAt K b) ψ s := by
  obtain ⟨D,hD,h⟩ := PulseSparsePlace.control C
  let e := splitAt K b
  let j : Fin (width (Bits K)) := loc (Fin K) 1 (i,0)
  let e' := QueryPhysical.wires e a
  refine ⟨place (Control.promote e' (Control.bitLayout j)) D,
    (Control.place_length _ _).trans_le hD,?_⟩
  intro z
  obtain ⟨F,_,hF⟩ := switch i (U z)
  refine ⟨F,?_,hF⟩
  intro ψ
  apply (Model.split e).injective
  apply PiLp.ext
  intro s
  rw [hF,← QueryPhysical.split_wires,Control.promote_control _ _ (run C) true D h,
    Control.bitLayout_index]
  change Model.split (flat b a)
    (if onBit K s i then run C (Model.split e' ψ s) else Model.split e' ψ s) (key z) = _
  unfold e' e
  split
  · rw [hC,QueryPhysical.split_wires]
  · rw [QueryPhysical.split_wires]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Sector
section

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

theorem read_mark (u : Initial p w K) : extract (mark u) = extract u := by
  unfold extract
  apply congrArg (Sigma.mk (β:=fun s : Bits K => Spare p w s) u.1)
  funext i
  change keep u.1 u.2 i.val = u.2 i.val
  have hi : u.1 i.val ≠ true := fun h =>
    Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [keep,if_neg hi]

theorem read_label (s : Sector p w K) : extract (label s) = s := by
  rw [label,read_mark]
  simp only [extract,live,Equiv.apply_symm_apply,Sigma.eta]

def marks (i : Sectors p w K) := code (label i.1,label i.2)

theorem marks_inj (p w K : ℕ) : Function.Injective (marks (p:=p) (w:=w) (K:=K)) := by
  have hi : Function.Injective (label (p:=p) (w:=w) (K:=K)) :=
    Function.LeftInverse.injective read_label
  intro x y h
  have e := Encoding.inj h
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg Prod.snd e
  exact Prod.ext (hi h₁) (hi h₂)

abbrev Fib (i : Sectors p w K) :=
  W (occupied i.1.1).card (occupied i.2.1).card (2^p) (2^w)

abbrev Super (p w K : ℕ) := (i : Sectors p w K) → Fib i

def enter (i : Sectors p w K) (v : Fib i) : Bundle p w K :=
  ⟨_,_,.sites i.1.1 i.1.2,.sites i.2.1 i.2.2,v⟩

def together (κ : ℕ) (q : Bool) (v : Super p w K) :=
  ∑ i, initial κ q (enter i (v i))

theorem marked (s : Sector p w K) (u : Source p w (occupied s.1).card) :
    mark (s.1,live s.1 s.2 u) = label s :=
  Prod.ext rfl (live_keep s.1 s.2 u (fun _ => 0))

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Walk
section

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
          run (selected d (U z) (onBit K s) L) (Model.split (splitAt K n) ψ s) := by
  intro n
  induction L with
  | nil => exact ⟨[],by simp,fun z => ⟨[],fun _ => rfl,fun _ _ => rfl⟩⟩
  | cons i L ih =>
    obtain ⟨E,hE,h⟩ := ih
    let e := BinaryQFT.localLayout (siteWires d i)
    have he : Branches key (place (QueryPhysical.wires e a) C) (fun z => run (place e (U z))) := by
      simp only [Control.run_place]
      exact hC.place e
    obtain ⟨R,hR,hr⟩ := trig i he
    rw [Control.place_length] at hR
    refine ⟨E ++ R,?_,?_⟩
    · rw [append_cost,List.length_cons,add_mul,one_mul]
      exact Nat.add_le_add hE hR
    intro z
    obtain ⟨F,hf,h'⟩ := h z
    obtain ⟨S,hs,hs'⟩ := hr z
    refine ⟨F ++ S,fun ψ => ?_,fun ψ s => ?_⟩
    · rw [run_append,hs,hf,run_append]
    · rw [run_append,hs',h']
      cases he : onBit K s i <;>
        simp only [selected,List.filter_cons,he,if_true,Bool.false_eq_true,if_false,siteList,run_append,e]

theorem mask_walk (K d : ℕ) {C : Circuit (width (Fin d)+a)} {U : I → Circuit (width (Fin d))}
    (hC : Branches key C (fun z => run (U z))) :
    let M := width (Bits K)+width (Tableaux.Word K d)
    ∃ E : Circuit (M+a), E.length ≤ K*(22*C.length) ∧
      ∃ F : I → Circuit M, Branches key E (fun z => run (F z)) ∧
        ∀ z, gated K d (U z) (F z) := by
  intro M
  obtain ⟨E,hE,h⟩ := walk_list d hC (List.finRange K)
  rw [List.length_finRange] at hE
  choose F hF hf using h
  exact ⟨E,hE,F,fun ψ z => hF z ψ,hf⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Basis
section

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
        source κ ⟨p,rfl⟩ dual y x := by
  obtain ⟨G,hG,h⟩ := walsh K p w dual y
  refine ⟨beside (gridBits (2^p) (2^w) κ) G, (beside_length _ _).trans_le hG, ?_⟩
  intro x
  rw [source_eq]
  change run _ (allCells (κ:=κ) (fun z => registerPair x.c x.d
    (encodeBasis (2^κ) x.k x.l (2^p) (2^w) y.2.2.1 x.state z))) = _
  rw [beside_cells]
  simp only [h]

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
      ‖defect V e (g x) (g a)‖ + 2 * ‖overflow x.k x.l op b x.state‖ := by
  intro op f g a
  rw [wrap_exact]
  have hc : ‖run B (f a) - run B (f (evolve op t x))‖ ≤ 2*‖overflow x.k x.l op b x.state‖ := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact (contraction κ y.2.2.1 x _ _).trans (groupedPulse_error op b t x.state)
  have he : run B (f x) = g x := hB x
  have ha : run B (f a) = g a := hB a
  refine (defect_shift e V _ (run B (f a)) _).trans (add_le_add ?_ hc)
  rw [he,ha]

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Copy
section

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
      (fun x => ket (code (tagData x))) (chargeTag p w K κ) := by
  have h := From.self (fun x : Data p w K κ => x)
  have hp := (pre p w K).fst
  have hf := ((h.snd.fst.trans (hp.restrict (fun x : Data p w K κ => x.2.1))).pair (h.snd.snd.trans (hp.restrict (fun x : Data p w K κ => x.2.2)))).pair h
  have hb := (From.self (tagData (p:=p) (w:=w) (K:=K) (κ:=κ))).snd
  exact Reach.of_from (hf.weaken (show _ ≤ preCost p w K+preCost p w K+0 by omega)) hb

theorem tag_read (i : Sectors p w K) (v : Fib i) (z : Tape p w κ)
    (u : Words (occupied i.1.1).card (occupied i.2.1).card p w) :
    let x := (z,paired (enter i v).c (enter i v).d u)
    code (tagData x) = Control.pack (GridFlagAux.turn (Control.flat (width (Pair p w K))
      (width (Data p w K κ)))) (marks i) (code x) := by
  intro x
  have he : tagData x = ((label i.1,label i.2),x) :=
    Prod.ext (Prod.ext (marked i.1 u.1) (marked i.2 u.2)) rfl
  rw [he,GridFlagAux.code_pack,GridFlagAux.pack_turn]
  rfl

theorem plain (κ : ℕ) (q : Bool) (x : Bundle p w K) :
    initial κ q x =
    bare (paired x.c x.d) (κ:=κ) (fun z i =>
      (encodeBasis (2^κ) x.k x.l (2^p) (2^w) q x.state z).val i) := by
  change allCells (κ:=κ) (fun z => registerPair x.c x.d
    (encodeBasis (2^κ) x.k x.l (2^p) (2^w) q x.state z)) = _
  unfold bare allCells PulseCompact.join TensorCall.controlled registerPair
  simp only [one_smul,map_sum,map_smul,ShuffleLift.slot_ket,GridFlagAux.pack_turn]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [GridFlagAux.code_pair (tapeOf z) (paired x.c x.d i)]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Digit
section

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
        ∀ z i j, run (F z) (ket (y i)) (y j) = U z j i := by
  subst m
  have hy : y = x := funext fun i => funext (hxy i)
  subst y
  exact ⟨C,rfl,V,hC,hV⟩

def digitChange {s : ℕ} (e : s = 2^b) (dual : Bool) (z : Hot.Word b n) :=
  Haar.onSets (secondUnitary (PairLibrary.matrixCast e (run (Hot.digitCircuit z))) dual)

theorem digit (e : 2^p*2^w = 2^b) (dual : Bool) (n : ℕ) :
    ∃ E : Circuit (width (CharAt p w)+n*library.choices b),
      E.length = n*(library.choices b*9) ∧
      ∃ F : Hot.Word b n → Circuit (width (CharAt p w)),
        Branches Hot.label E (fun z => run (F z)) ∧
        ∀ z, Letter (p:=p) (w:=w) (F z) (digitChange e dual z) := by
  let f := (letterIndex e).symm
  have hf (i : CharAt p w) (j : Fin (b+1)) :
      code i (finCongr (letter_size e).symm j) = f i j := by
    have h := letter_wire e (f i) j
    rw [show letterIndex e (f i) = i from (letterIndex e).apply_symm_apply _] at h
    exact h
  have hb (z : Hot.Word b n) (i j : CharAt p w) :
      run (plainLetter (oriented dual (Hot.digitCircuit z))) (ket (f i)) (f j) =
        digitChange e dual z j i := by
    rw [letter_entry e,show letterIndex e (f i) = i from (letterIndex e).apply_symm_apply _,
      show letterIndex e (f j) = j from (letterIndex e).apply_symm_apply _]
    rfl
  obtain ⟨E,hE,h⟩ := reindex_branch (letter_size e).symm f code hf
    (fun z => digitChange e dual z) ((Hot.walk_action b n).orient dual) hb
  rw [codedLetter,Control.place_length,oriented_length,Hot.walk_length] at hE
  exact ⟨E,hE,h⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Switch
section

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
      ‖changeDefect (k:=x.k) (l:=x.l) (2^κ) ms d q x.state‖ := by
  intro ms C
  unfold C initial
  rw [switch_exact hκ,← map_sub,LinearIsometry.norm_map]
  unfold changeDefect coordDiff
  rw [direct_eq _ d q (fun a => encodeBasis (2^κ) x.k x.l (2^p) (2^w) a x.state)]

def Changes (dual : Bool) (y : PulseChoice) (d : Bool) (B : Circuit (Width K p w κ)) :=
  ∀ x : Bundle p w K,
    ‖run B (initial κ d x) - source κ ⟨p,rfl⟩ dual y x‖ =
      ‖changeDefect (k:=x.k) (l:=x.l) (2^κ)
        (univ : Finset (Axis (2^p) (2^w))).toList d y.2.2.1 x.state‖

theorem prepare_step (K p w : ℕ) (hκ : 0 < κ) (dual : Bool) (y : PulseChoice) (d : Bool) :
    ∃ B : Circuit (Width K p w κ), B.length ≤ switchPrice K p w κ ∧
      Changes (K:=K) (p:=p) (w:=w) (κ:=κ) dual y d B := by
  obtain ⟨G,hG,h⟩ := basis K p w κ dual y
  let ms := (univ : Finset (Axis (2^p) (2^w))).toList
  let C := switchCircuit κ (width (Pair p w K)) ms d y.2.2.1
  refine ⟨C ++ G,?_,?_⟩
  · rw [append_cost]
    have hc := switch_length κ (width (Pair p w K)) ms d y.2.2.1
    unfold ms at hc
    rw [length_toList,card_univ,axes] at hc
    exact Nat.add_le_add hc (hG.trans (Nat.mul_le_mul_left _ (by split <;> omega)))
  intro x
  rw [run_append,← h x,← map_sub,LinearIsometryEquiv.norm_map]
  exact shift_error hκ d y.2.2.1 x

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Tag
section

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
    Reach (together (p:=p) (w:=w) (K:=K) κ q) (tagged κ q) (chargeTag p w K κ) := by
  obtain ⟨N,a,c,ha,hc,U,hU,H⟩ := tag_exact p w K κ
  refine ⟨N,a,c,ha,hc,U,hU,?_⟩
  intro v
  simp only [together,tagged,PulseCompact.join,TensorCall.controlled,one_smul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [plain]
  simp only [bare,map_sum,map_smul,ShuffleLift.slot_ket]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun u _ => ?_))
  have h := H (tapeOf z,paired (enter i (v i)).c (enter i (v i)).d u)
  dsimp only at h
  have he := tag_read i (v i) (tapeOf z) u
  dsimp only at he
  rw [he] at h
  exact congrArg (fun y => (encodeBasis (2^κ) (enter i (v i)).k (enter i (v i)).l (2^p) (2^w) q (enter i (v i)).state z).val u • y) h

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Side
section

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
      Branches key E (fun z => run (both (U z) (V z))) := by
  let e := flat n n
  refine ⟨place (QueryPhysical.wires e a) C ++ place (QueryPhysical.wires (turn e) a) D,
    by rw [append_cost,Control.place_length,Control.place_length],?_⟩
  intro x z
  dsimp only [both]
  rw [run_append,hD.place (turn e),hC.place e,run_append,Control.run_place,Control.run_place]

theorem sides (K : ℕ) (e : 2^p*2^w = 2^b) (dual : Bool) (n : ℕ) :
    ∃ E : Circuit (width (Pair p w K)+n*library.choices b),
      E.length ≤ (K+K)*(22*(n*(library.choices b*9))) ∧
      ∃ F : Hot.Word b n → Circuit (width (Pair p w K)),
        Branches Hot.label E (fun z => run (F z)) ∧
        ∀ {k l} (c : Frame p w K k) (f : Frame p w K l)
          (z : Hot.Word b n) (v : States k l (2^p) (2^w)),
          run (F z) (padData c f v) = padData c f
            (basisChange k l dual (PairLibrary.matrixCast e (run (Hot.digitCircuit z))) v) := by
  obtain ⟨A,hA,U,ha,hu⟩ := digit e false n
  obtain ⟨B,hB,V,hb,hv⟩ := digit e dual n
  obtain ⟨C,hC,P,hc,hp⟩ := mask_walk K _ ha
  obtain ⟨D,hD,Q,hd,hq⟩ := mask_walk K _ hb
  obtain ⟨E,hE,he⟩ := join_branches hc hd
  refine ⟨E,?_,fun z => both (P z) (Q z),he,?_⟩
  · rw [hE,add_mul,← hA]
    rw [hB,← hA] at hD
    exact Nat.add_le_add hC hD
  intro k l c f z v
  exact change_pair c f (hu z) (hv z) (hp z) (hq z) v

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Check
section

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
    ‖embedding c₁ c₂ κ dual y v - embedding c₁ c₂ κ dual y v'‖ ≤ ‖v - v'‖ := by
  obtain ⟨B,_,h⟩ := basis K p w κ dual y
  unfold embedding
  rw [← h,← h,← map_sub,LinearIsometryEquiv.norm_map]
  exact contraction κ y.2.2.1 ⟨k,l,c₁,c₂,v⟩ v v'

theorem coherent (c₁ : Frame p w K k) (c₂ : Frame p w K l) (κ : ℕ) (dual : Bool)
    (y₀ : PulseChoice)
    (x y : I → Multi (Fin n) (HaarPulse.Pulse.W k l (2^p) (2^w)))
    (h : (Summable fun i => ‖x i - y i‖^2) ∧ √(∑' i, ‖x i - y i‖^2) ≤ ε) :
    CoherentBound (fun i z => embedding c₁ c₂ κ dual y₀ (x i z) - embedding c₁ c₂ κ dual y₀ (y i z)) ε := by
  have hp (i : I) : ∑ z, ‖embedding c₁ c₂ κ dual y₀ (x i z) - embedding c₁ c₂ κ dual y₀ (y i z)‖^2 ≤
      ‖x i - y i‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _)
      (distance c₁ c₂ κ dual y₀ (x i z) (y i z)) 2
  have hs := Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hp h.1
  exact ⟨hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum hp h.1)).trans h.2⟩

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Prelude
section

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
          ∑ z, slot (flat _ _) (Hot.key e hL a z) (padData c f (seededData dual dist v z)) := by
  intro dist
  let n := library.length L D a
  let b := bits L countPower D
  let m := library.choices b
  obtain ⟨E,hE,F,hf,he⟩ := sides K e dual n
  refine ⟨place (turn (flat _ _)) (Hot.seeds n m) ++ E,?_,?_⟩
  · rw [append_cost,Control.place_length,Hot.seeds_length,designPrice,seedSize,mul_assoc n _ 9]
    exact Nat.add_le_add_left hE _
  intro k l c f v
  rw [run_append,← withSeed_clean,withSeed_run,Hot.exact_seed e hL a,withSeed_sum,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  let u := library.sampleDigits e hL a z
  let t := (Real.sqrt (dist.p z):ℂ)
  change run E (t • slot (flat _ _) (Hot.label u) (padData c f v)) = _
  rw [← map_smul,← map_smul,hf.slot_run,he,show PairLibrary.matrixCast e
    (run (Hot.digitCircuit u)) = dist.U z from Hot.branch_matrix e hL a z]
  rfl

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Guard
section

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
      (2*Real.exp (-(A*L))) := by
  intro op v R f
  have he := schedule_grouped_error (k:=k) (l:=l) (h:=h) hg hr dual dist x seq t
    hL ha hl hD hC hd hh hk hk' hx ht (seq h) (t h) hA
  exact coherent (n:=dist.n) (I:=I) c₁ c₂ κ dual (seq h)
    (fun i => repeatU (Fin dist.n) (groupedPulse k l (op (seq h)) (HaarTail.capacity (2^w) L c) (t h)) (v h i))
    (v (h+1)) he

end FourierSchur.PulseSlot.Variable

end
end
