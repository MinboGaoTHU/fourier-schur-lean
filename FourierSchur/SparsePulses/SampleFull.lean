import FourierSchur.SparsePulses.BridgeTrajectory
import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.PulseCircuits.Run
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.SparsePulses.Resources
import FourierSchur.CircuitPrimitives.PulseCompactPhysical
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.AlphabetCircuits.Generators
import FourierSchur.SparsePulses.PlaceProgram

-- Pulse Sparse Sample Full
section

/-! # One physical quartic word, including both sparse Gaussian boundaries -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

theorem once (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality A a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality A a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (σ : ℝ) (hσ : |σ| ≤ ((L:ℝ)^(smallPower A (a+1)))⁻¹)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2)) :
    ∃ J, ∃ e : width (Words p k l) ≤ J, ∃ Q : Circuit J,
      Q.length ≤ K*allPrice p K t T u τ U.length V.length ∧
      ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
        (letI : NeZero (2^p*1) := chosen_nonzero hg hr
         dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
        (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
        (∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
          (traceTimes L dual y σ) s dist x j ((2:ℝ)^p * Real.exp (-(quality A a countPower*L)))) →
        CoherentBound (fun i z => defect Q e (raw (rotatedData dual dist (x i) z))
          (raw (rotatedData dual dist (orbit dual y (x i) (σ^4)) z))) (2*Real.exp (-A*L)) := by
  subst t
  let t := (PaddedPhysical.schedule L dual y).length
  have hh : t ≤ cap L countPower := (schedule_budget hL dual y).1
  obtain ⟨J,e,Q,hq,hv⟩ := trace.{ι} hs hK hk hl hg hr hL ha hD hlg hC
    (quality_pos hA ha) he hu hT hh dual (traceLabels L dual y) (traceTimes L dual y σ)
    (fun i _ => traceTimes_bound hL hσ dual y i) f g U V s
  refine ⟨J,e,Q,hq,?_⟩
  intro I dist x hd hx hn hδ
  let w := fun i => orbit dual y (x i) (σ^4)
  have hw : HasSum (fun i => ‖w i‖^2) 1 := by simpa only [w,orbit_norm] using hn
  have hk' : k ≤ 2^p*1*1 := by omega
  have hl' : l ≤ 2^p*1*1 := by omega
  have hη := orbit_reference (k:=k) (l:=l) (A:=A) (2*u) false hg hr dual dist x hx hn
    hL ha hlg hD hC hd hk' hl' y σ hσ
  let δ := fun _ : ℕ => (2:ℝ)^p * Real.exp (-(quality A a countPower*L))
  have h₁ := hv dist x w δ (Real.exp (-A*L)) hd hn hw hδ hη
  exact ⟨h₁.1,h₁.2.trans (budget hg hr hL ha hD hA he hh (fun _ _ => le_rfl))⟩

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Play Sparse Estimate
section

/-! One printed clock word serves all reference states, labels, and slots. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit PulseCompact PulseRoute RoutingRecord
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l p m b N κ τ M q : ℕ} {t δ : ℝ}

open PulseSparseSample (comparison ReferenceError atStep)
open HaarFinalParam HaarQuadrature
universe ι
variable {L c D h J u : ℕ} {A C : ℝ}

theorem sparse_reference (hm : 0 < m) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L c D)) (hr : 1 = Moments.groupSize K (bits L c D))
    (hrb : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b κ τ ≤ J) (W₀ : Circuit J) (ha : PulseCompact.Program.achieved.{ι} hg hr hrb hb hw W₀ A C)
    (f : rowWidth k m b 0 κ τ ≤ M) (g : rowWidth l m b 0 κ τ ≤ N)
    (U : Circuit M) (V : Circuit N)
    (hf : faithful (k:=k) (m:=m) (w:=0) hrb hb hw W₀ f U) (hf' : noCross f U)
    (hg' : faithful (k:=l) (m:=m) (w:=0) hrb hb hw W₀ g V) (hg'' : noCross g V)
    {I : Type ι} (dual : Bool) (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1)
    (y : ℕ → PulseChoice) (time : ℕ → ℝ)
    (hd : letI : NeZero (2^p*1) := chosen_nonzero hg hr
          dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L))))
    (hh : h ≤ HaarFinalParam.cap L c) (hk' : k ≤ 2^p*1*1) (hl' : l ≤ 2^p*1*1)
    (hx : HasSum (fun i => ‖x i‖^2) 1) (ht : ∀ i < h, |time i| ≤ duration L c)
    (sample : ℝ) (hs : PulseCompact.Program.Resolution τ sample (time h)) :
    let v := atStep dual dist x y time h
    let op := chosen 1 (chosen_count hg) dual (y h)
    let T := groupedPulse k l op b (time h)
    CoherentBound (fun i z => comparison (m:=m) (B:=b^2) (κ:=κ) (τ:=τ) (k:=k) (l:=l)
      p K f g U V dual (y h) (clockWord τ sample) (v i z) (T (v i z)))
      ((2:ℝ)^p * Real.exp (-(A*L))) := by
  intro v op T
  have hhcost := fun (j : Word p) (as : List (Word p)) => ha (k:=k) (l:=l) (h:=h) dual dist x y time hd hh hk' hl' hx ht
    (y h) j sample (time h) as hk hl hs
  rw [← neg_mul,show (2:ℝ)^p = ((2^p:ℕ):ℝ) by simp]
  cases hy : (y h).1
  · obtain ⟨B,_,hb'⟩ := PulseSparsePlace.control U
    simp only [compareLeft (k:=k) (l:=l) (p:=p) (b:=b) (κ:=κ) (m:=m) (τ:=τ) K f g U V B hb' (chosen_count hg) dual (y h) hy]
    exact scanLeft (k:=k) (l:=l) (p:=p) (τ:=τ) (b:=b) (m:=m) (κ:=κ) hm hk hl hrb hb hw W₀ f U hf B hb' hf'
      (chosen_count hg) dual (y h) hy v sample (time h) _ hhcost
  · obtain ⟨B,_,hb'⟩ := PulseSparsePlace.control V
    simp only [compareRight (k:=k) (l:=l) (p:=p) (b:=b) (κ:=κ) (m:=m) (τ:=τ) K f g U V B hb' (chosen_count hg) dual (y h) hy]
    exact scanRight (k:=k) (l:=l) (p:=p) (τ:=τ) (b:=b) (m:=m) (κ:=κ) hm hk hl hrb hb hw W₀ g V hg' B hb' hg''
      (chosen_count hg) dual (y h) hy v sample (time h) _ hhcost
end FourierSchur.PulseSlot.Playback

end
end

-- Pulse Sparse Sample Output
section

/-! # Reuse of the same sparse workspace in every subdivision -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

def seedPair (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1)
    (z : Fin dist.n) := jointData k l (2^p) 1 (seededData dual dist x z)

theorem seedPair_eq (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1)
    (z : Fin dist.n) :
    seedPair dual dist x z = raw (rotatedData dual dist x z) := rfl

theorem repeat_word (dual : Bool) (dist : Haar.Design (2^p*1))
    (U : Circuit N) (hw : pairBits k l (2^p) 1 ≤ N)
    (y : ℝ) (m : ℕ) (hm : 0 < m) (x : I → States k l (2^p) 1)
    (hx : ∀ i, SetZero (x i)) (hn : HasSum (fun i => ‖x i‖^2) 1)
    (he : ∀ w : I → States k l (2^p) 1, (∀ i, SetZero (w i)) →
      HasSum (fun i => ‖w i‖^2) 1 →
      CoherentBound (fun i z => defect U hw
        (seedPair dual dist (w i) z)
        (seedPair dual dist (orbit dual y (w i) (PaddedTime.scale y m ^ 4)) z)) ε) :
    let Y := QueryPrecision.evolution (blockHamiltonian k l (2^p*1) dual) (2^p*1:ℕ) y
    CoherentBound (fun i z => defect (repetition U m) hw
      (seedPair dual dist (x i) z) (seedPair dual dist (Y (x i)) z)) (m*ε) := by
  intro Y
  let f := fun w : States k l (2^p) 1 => orbit dual y w (PaddedTime.scale y m ^ 4)
  let v := fun j i => f^[j] (x i)
  have hv (j : ℕ) (i : I) : SetZero (v j i) ∧ ‖v j i‖ = ‖x i‖ := by
    induction j with
    | zero => exact ⟨hx i,rfl⟩
    | succ j ih =>
      have heq : v (j+1) i = f (v j i) := Function.iterate_succ_apply' f j (x i)
      rw [heq]
      exact ⟨ih.1.orbit _ _ _,(orbit_norm _ _ _ _).trans ih.2⟩
  let S := fun j i z => seedPair dual dist (v j i) z
  have hs (j : ℕ) (_ : j < m) :
      CoherentBound (fun i z => defect U hw (S j i z) (S (j+1) i z)) ε := by
    have hnorm : HasSum (fun i => ‖v j i‖^2) 1 := by
      simpa only [fun i => (hv j i).2] using hn
    have hS : S (j+1) = fun i z => seedPair dual dist (f (v j i)) z := by
      funext i z
      simp only [S,v,Function.iterate_succ_apply']
    rw [hS]
    exact he (v j) (fun i => (hv j i).1) hnorm
  have hh := repeat_reference U hw S m hs
  have hend (i : I) : v m i = Y (x i) := orbit_end dual y m hm (x i)
  have hS : S m = fun i z => seedPair dual dist (Y (x i)) z := by
    funext i z
    simp only [S,hend]
  rw [hS] at hh
  exact hh

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Trajectory
section

/-! # End-to-end physical pair evolution in the sparse regime -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

def finiteTrajectory (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (k l : ℕ) (A C : ℝ) (price : ℕ) (dual : Bool) (y : ℝ) : Prop :=
  ∃ J, ∃ e : pairBits k l (2^p) 1 ≤ J, ∃ Q : Circuit J, Q.length ≤ price ∧
    ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      (∀ i, SetZero (x i)) → HasSum (fun i => ‖x i‖^2) 1 →
      let Y := QueryPrecision.evolution (blockHamiltonian k l (2^p*1) dual) (2^p*1:ℕ) y
      CoherentBound (fun i z => defect Q e
        (seedPair dual dist (x i) z) (seedPair dual dist (Y (x i)) z)) (Real.exp (-A*L))

theorem finite_mono {hg : 2^p = Moments.groupCount K (bits L countPower D)}
    {hr : 1 = Moments.groupSize K (bits L countPower D)} {price bound : ℕ}
    {dual : Bool} {y : ℝ}
    (h : finiteTrajectory.{ι} hg hr k l A C price dual y) (hb : price ≤ bound) :
    finiteTrajectory.{ι} hg hr k l A C bound dual y := by
  obtain ⟨J,e,Q,hq,hv⟩ := h
  exact ⟨J,e,Q,hq.trans hb,hv⟩

theorem finite_trajectory (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hlg : 80*(a+1)+1 ≤ L) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L)
    (hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower)
    (hT : T = L^(degree countPower)) (dual : Bool) (y : ℝ)
    (ht : t = (PaddedPhysical.schedule L dual y).length)
    (hD₁ : 1 ≤ D) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hsub : (2*(countPower+4+smallPower ((A+1)+1) (a+1)*4))^2 ≤ L)
    (f : rowWidth k (t*K) ((2*T)^2) (2*u) τ ≤ M)
    (g : rowWidth l (t*K) ((2*T)^2) (2*u) τ ≤ N)
    (U : Circuit M) (V : Circuit N) (s : ℕ → BitVec (τ+2))
    (href : ∀ {I : Type ι} (dist : Haar.Design (2^p*1)) (x : I → States k l (2^p) 1),
      (letI : NeZero (2^p*1) := chosen_nonzero hg hr
       dist.Good (4*cut L countPower) (Real.exp (-(C*cut L countPower*L)))) →
      HasSum (fun i => ‖x i‖^2) 1 →
      ∀ j < t, ReferenceError p K L countPower f g U V dual (traceLabels L dual y)
        (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a))) s dist x j
          ((2:ℝ)^p * Real.exp (-(quality ((A+1)+1) a countPower*L)))) :
    finiteTrajectory.{ι} hg hr k l A C
      (repetitions L (A+1) a * (K*allPrice p K t T u τ U.length V.length)) dual y := by
  let n := repetitions L (A+1) a
  let σ := PaddedTime.scale y n
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  have hN := PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))
  have hσ : |σ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ := (hN.2 y hy).1
  obtain ⟨J,e,Q,hq,hv⟩ := once.{ι} hs hK hk hl hg hr hL ha hD hlg hC
    (show 0 < (A+1)+1 by linarith) he hu hT dual y ht σ hσ f g U V s
  refine ⟨J,e,repetition Q n,?_,?_⟩
  · rw [repetition_length]
    exact Nat.mul_le_mul_left _ hq
  intro I dist x hd hx hn Y
  have h₁ (w : I → States k l (2^p) 1) (hw : ∀ i, SetZero (w i))
      (hn' : HasSum (fun i => ‖w i‖^2) 1) :
      CoherentBound (fun i z => defect Q e (seedPair dual dist (w i) z)
        (seedPair dual dist (orbit dual y (w i) (σ^4)) z)) (2*Real.exp (-((A+1)+1)*L)) := by
    simp only [seedPair_eq]
    exact hv dist w hd hw hn' (href dist w hd hn')
  have h₂ := repeat_word (p:=p) (k:=k) (l:=l) dual dist Q e y n hN.1 x hx hn h₁
  exact ⟨h₂.1,h₂.2.trans (groupLoop_budget hL A a hsub)⟩

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Close
section

/-! # Preparation and exact clearing of the retained design seed without a dense grid -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

open OriginalAlphabet (withSeed designCoefficient size_eq dataSize)
open OriginalAlphabet.VacuumGrid (blank prepend_zero data data_room decode decode_length
  walkPrice seedSize target clear)
open Control (flat pack_right)
open GridFlagAux (pack_turn)
open ShuffleLift (slot_ket)

theorem without_grid (x : Model.Space m) :
    withSeed (ket (zeros 0)) x = ReachPad (Nat.le_add_left m 0) x := by
  rw [prepend_zero,← expand x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,slot_ket,pack_turn,ReachPad_ket]
  congr 2
  funext j
  obtain ⟨j,rfl⟩ := (flat 0 m).surjective j
  cases j with
  | inl j => exact Fin.elim0 j
  | inr j =>
    rw [pack_right]
    have he : ((flat 0 m) (.inr j)).val = j.val := Nat.zero_add _
    rw [dif_pos (he.trans_lt j.isLt)]
    exact congrArg i (Fin.ext he.symm)

theorem blank_eq (dual : Bool) (dist : Haar.Design (2^p*1)) (x : States k l (2^p) 1)
    (z : Fin dist.n) :
    blank 0 k l (2^p) 1 dual dist x z =
      ReachPad (Nat.le_add_left _ (gridBits (2^p) 1 0)) (seedPair dual dist x z) :=
  without_grid _

theorem finite_block
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (dual : Bool) (y : ℝ)
    (hf : finiteTrajectory.{0} hg hr k l A (designCoefficient a) m dual y) :
    let e := size_eq hg hr
    ∃ J, ∃ h : dataSize k l (bits L countPower D) ≤ J, ∃ V : Circuit J,
      V.length ≤ 2*walkPrice k l L D a + m ∧
      ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
        ‖defect V h (data k l e x) (data k l e (target k l (2^p) 1 dual y x))‖ ≤
          Real.exp (-A*L) := by
  intro e
  let dist := OriginalAlphabet.RationalPair.library.sampler e hL a
  let _ : NeZero (2^p*1) := chosen_nonzero hg hr
  obtain ⟨J,h,Q,hq,he⟩ := hf
  have hw : gridBits (2^p) 1 0 + pairBits k l (2^p) 1 ≤ J :=
    show 0 + pairBits k l (2^p) 1 ≤ J by rw [zero_add]; exact h
  refine ⟨seedSize L D a+J,data_room e a hw,decode e a dual hw Q,?_,?_⟩
  · rw [decode_length]
    exact Nat.add_le_add_left hq _
  intro x hx hxn
  let X : Unit → States k l (2^p) 1 := fun _ => x
  let Y : Unit → States k l (2^p) 1 := fun _ => target k l (2^p) 1 dual y x
  have hX : HasSum (fun i => ‖X i‖^2) 1 := by simp [X,hxn]
  have h₁ := he dist X (OriginalAlphabet.RationalPair.library.sampler_good e hL a) (fun _ => hx) hX
  have h₂ : CoherentBound (fun i z => defect Q hw
      (blank 0 k l (2^p) 1 dual dist (X i) z)
      (blank 0 k l (2^p) 1 dual dist (Y i) z)) (Real.exp (-A*L)) := by
    simp only [blank_eq,defect,ReachPad_comp]
    exact h₁
  have hn := (clear (κ:=0) (k:=k) (l:=l) e hL a dual hw Q X Y h₂).2
  rw [tsum_fintype,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)] at hn
  exact hn

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Original
section

/-! # Sparse controlled evolution on letters of the unpadded alphabet -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample
open Model NandCompiler BitCircuit RoutingRecord PulseSparseBridge PulseSparseRotate
open scoped Classical InnerProductSpace

open PulseCompact (defect gridBits)
open PulseSparsePlace (rowWidth)
open HaarDynamics (PulseChoice)
open HaarPulse.Pulse (W)
open PulseGrid (CoherentBound coherent_add)
open Finset
variable {p k l m K κ M N r t T τ u : ℕ}

open HaarLoops (States initial)
open HaarPulse.Pulse (family)
open HaarDynamics HaarFinalParam
open HaarTail (groupedPulse)
open PulseGrid (clockDepth clock_bounds rotated pulseState_z)
open OriginalAlphabet.VacuumGrid (prepError prep_clock)
open scoped Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance 9000] HaarPulse.invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
set_option synthInstance.maxSize 960
variable {I : Type*} {L c D h d : ℕ} {a A C ε : ℝ}

open PulseGrid (initialGrid samplePrepared)
universe ι

open PulseGrid (quality quality_pos traceTimes traceLabels traceTimes_bound orbit_reference
  repetition repetition_length repeat_reference)
open PaddedPhysical (countPower smallPower orbit orbit_norm SetZero schedule_budget orbit_end)
set_option maxHeartbeats 1900000

open PulseGrid (pairBits jointData)
open PaddedPhysical (blockHamiltonian repetitions)
open OriginalAlphabet (seededData)
open HaarTail (groupLoop_budget)

open OriginalAlphabet (designCoefficient size_eq dataSize bill parityCost restricted width_le
  pulseFlow interaction sequence_cost contraction_program bill_exponent error_sum
  inside pad pad_setZero pad_norm exact_evolution)
open OriginalAlphabet.VacuumGrid (walkPrice data target sequence_circuit adjust original_room
  unpadCircuit unpad_length unpad_norm)
variable {j price : ℕ} {x y : ℝ}

def specificPrice (k l L D price : ℕ) (a A : ℝ) :=
  L^bill A a * (2*parityCost k (bits L countPower D) + (2*walkPrice k l L D a + price))

theorem restricted_circuit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hd : 1 ≤ D) (hj : 1 ≤ j) (h : j ≤ 2^p*1) (dual : Bool)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hf : ∀ y : ℝ, |y| ≤ ((2^p*1:ℕ):ℝ)/D →
      finiteTrajectory.{0} hg hr k l (A+1+1+1) (designCoefficient a) price dual y) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower D) ≤ M, ∃ V : Circuit M,
      V.length ≤ specificPrice k l L D price a A ∧
      ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (2^p*1:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by
  intro e
  have hb (t : ℝ) (ht : |t| ≤ ((2^p*1:ℕ):ℝ)/D) :
      ∃ M, ∃ hw : dataSize k l (bits L countPower D) ≤ M, ∃ V : Circuit M,
        V.length ≤ 2*walkPrice k l L D a + price ∧
        ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
          ‖defect V hw (data k l e x)
            (data k l e (target k l (2^p) 1 dual t x))‖ ≤ Real.exp (-(A+1+1)*L) := by
    obtain ⟨M,hw,V,hV,hv⟩ := finite_block (k:=k) (l:=l) hg hr hL dual t (hf t ht)
    refine ⟨M,hw,V,hV,fun x hx hn => (hv x hx hn).trans ?_⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  cases dual
  · obtain ⟨M,hw,V,hV,hv⟩ := hb y hy
    refine ⟨M,hw,V,?_,fun x hx hn => (hv x hx hn).trans ?_⟩
    · exact hV.trans ((Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_left _ (pow_pos (show 0 < L by omega) _)))
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · let q := OriginalAlphabet.sequence L (A+1) (a+1) y
    have hs' := (chosen_regime hL ha hD hg hr).2.1
    have hd' : D ≤ 2^p*1 := width_le hg hr
    have ht : 1 ≤ ((2^p*1:ℕ):ℝ)/D :=
      (one_le_div (by exact_mod_cast hd : (0:ℝ) < D)).mpr (by exact_mod_cast hd')
    obtain ⟨hp,hs⟩ := sequence_cost hL hd e hy (A+1) (a+1)
    obtain ⟨M,hw,V,hV,hv⟩ := sequence_circuit (k:=k) (l:=l) e hj h q
      (fun z hz => hb z.2 ((hs z hz).trans ht))
    refine ⟨M,hw,V,hV.trans (Nat.mul_le_mul_right _ hp),?_⟩
    intro x hx hn
    have hprog := (contraction_program h hL hd e hs' hy (bill_exponent he) x hn).2.2
    exact (adjust e hw V x (Duhamel.evolve (pulseFlow k l h) q 1 x) _).trans
      ((add_le_add (hv x ⟨hx,hn⟩) hprog).trans (error_sum hL he hp))

theorem specific (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) (hx : |x| ≤ 1)
    (hf : ∀ y : ℝ, |y| ≤ ((2^p*1:ℕ):ℝ)/D →
      finiteTrajectory.{0} hg hr k l (A+1+1+1) (designCoefficient a) price dual y) :
    PulseSlot.specific k l j D dual x (specificPrice k l L D price a A) (Real.exp (-A*L)) := by
  let e := size_eq hg hr
  let hw := width_le hg hr
  let hi := hj'.trans hw
  have hd := hj.trans hj'
  obtain ⟨M,h,V,hV,hv⟩ := restricted_circuit (k:=k) (l:=l) hg hr hL ha hD he
    hd hj hi dual (PaddedTime.rescale hx (2^p*1) D) hf
  refine ⟨M,original_room e hi h,unpadCircuit e hi h V,?_,?_⟩
  · rw [unpad_length]
    exact hV
  intro v hn
  rw [unpad_norm]
  have hu := hv (pad k l (inside hi) hw v) (pad_setZero _ hw v) ((pad_norm _ hw v).trans hn)
  rw [exact_evolution _ hw (hd.trans hw)] at hu
  exact hu

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Charge
section

/-! # The controlled tensor-power contribution to the compiled row cost -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseSlot
open DigitalPulse DigitalPulse.Arithmetic
open scoped Classical
variable {K g b κ τ r n q : ℕ}

def entry (K r b q τ : ℕ) (P : ℝ) :=
  guardedCost (K+b^2) (Price r b q τ τ P)

theorem entry_linear (K r b q τ : ℕ) (P : ℝ) :
    entry K r b q τ P = entry K r b q τ 0 + 22*q*P := by
  unfold entry guardedCost Price
  ring

theorem entry_bound (K r b q τ : ℕ) (P : ℝ) :
    ⌈entry K r b q τ P⌉₊ ≤ ⌈entry K r b q τ 0⌉₊ + 22*q*⌈P⌉₊ := by
  apply Nat.ceil_le.mpr
  rw [entry_linear K r b q τ P,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add (Nat.le_ceil _) (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))

theorem cost_separation (g K r b q τ base : ℕ) (P : ℝ) :
    base + g*⌈entry K r b q τ P⌉₊ ≤ base + g*⌈entry K r b q τ 0⌉₊ + (22*g*q)*⌈P⌉₊ := by
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left g (entry_bound K r b q τ P)) base).trans_eq (by ring)

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Weight
section

/-! # Size and weighted repetition bounds for the actual rounded group size -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseSlot
open HaarTail HaarDynamics HaarFinalParam Moments
variable {g r K L c D : ℕ}

def controlled (g q : ℕ) := 22*g*q

theorem row_weight (hg : g = groupCount K (bits L c D))
    (hr : r = groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K) (m q : ℕ) :
    m * controlled g q * (capacity r L c)^2 ≤ K*(176*m*q*(L^degree c)^2) := by
  have H := pulse_call_weight K (bits L c D) 0 (L^degree c) (22*m) q
  rw [slots,if_pos hd,← hg,← hr] at H
  unfold capacity controlled
  convert H using 1 <;> ring

theorem largest (hr : r = groupSize K (bits L c D)) (hd : D ≤ 2^bits L c D) :
    D * capacity r L c ≤ 4*max D K*L^degree c := by
  rw [hr,capacity]
  exact alphabet_bound _ hd

theorem dense_slots (hg : g = groupCount K (bits L c D))
    (hr : r = groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K) :
    K + g*(capacity r L c)^2 ≤ K*(1+8*(L^degree c)^2) := by
  have H := pulse_call_weight K (bits L c D) 0 (L^degree c) 1 1
  rw [slots,if_pos hd,← hg,← hr] at H
  unfold capacity
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add_left (by convert H using 1; ring) _

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Ledger
section

/-! # Bit-level dimensions and a polynomial allowance for each padded row -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.PulseGrid
open Model BitCircuit PulseCompact PulseSlot RoutingRecord ShearGatesWords
open DigitalPulse.Arithmetic (Input Params)
open scoped Classical
variable {K k l p w g r b d u κ τ R N : ℕ}

theorem fin_charge_width (m : ℕ) : width (Fin m) = Nat.clog 2 m := rfl
theorem flag_charge_width : width Bool = 1 := rfl

theorem header_width (τ : ℕ) : width (Header τ) = τ+6 := by
  simp only [Header,width_product,flag_charge_width,width_bitvec]
  omega

theorem packet_width (r κ τ : ℕ) : width (Input r κ τ) = τ+7+4*(r^2*κ) := by
  simp only [Input,Params,Block,width_product,flag_charge_width,width_bitvec,IntegerGates.width_words]
  omega

theorem signal_width (r κ τ : ℕ) : width (Signals r κ τ) = τ+6+4*(r^2*κ) := by
  simp only [Signals,Block,width_product,flag_charge_width,width_bitvec,IntegerGates.width_words]
  omega

theorem packed_width (d u b : ℕ) : width (Fin d × Tableaux.Word (b^2) u) =
    Nat.clog 2 d + b^2 * Nat.clog 2 u := by
  unfold Tableaux.Word
  rw [width_product,width_function,Fintype.card_fin,fin_charge_width,fin_charge_width]

theorem port_width (d u r b κ τ : ℕ) : width (Port d u r b κ τ) =
    τ+6+4*(r^2*κ) + (Nat.clog 2 d + b^2*Nat.clog 2 u) := by
  unfold Port
  rw [width_product,signal_width,packed_width]

theorem raw_row_width (d u r b κ τ : ℕ) : width (Raw d u r b κ τ) =
    τ+7+4*(r^2*κ) + (Nat.clog 2 d + b^2*Nat.clog 2 u) := by
  unfold Raw
  rw [width_product,packet_width,packed_width]

theorem load_width (r b κ τ : ℕ) : width (Load r b κ τ) =
    τ+7+4*(r^2*κ) + (Nat.clog 2 (b^2+1) + b^2*Nat.clog 2 b) := by
  unfold Load
  rw [width_product,packet_width,packed_width]

theorem out_width (K r b κ τ : ℕ) : width (Out K r b κ τ) =
    τ+7+4*(r^2*κ) + ((Nat.clog 2 (K+b^2+1)+1) +
      (τ+7+4*(r^2*κ) + (Nat.clog 2 (b^2+1) + b^2*Nat.clog 2 b))) := by
  unfold Out
  rw [width_product,packet_width,width_product,load_width,width_product,
    fin_charge_width,flag_charge_width]

def shiftAllowance {X : Type} [CommSemiring X] (t : X) := t * 2 + t * (4*t+8) + 2

theorem resize_le (hm : Nat.clog 2 (N+1) ≤ R) :
    SmallCapacity.cost N ≤ shiftAllowance R := by
  unfold SmallCapacity.cost LabelConversion.digits shiftAllowance
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hm)
    (Nat.mul_le_mul hm (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _))) _

theorem recode_le (hN : 0 < N) (hm : Nat.clog 2 N ≤ R) :
    PulseSlot.charge N ≤ shiftAllowance R := by
  apply resize_le
  rwa [Nat.sub_add_cancel hN]

theorem shift_big (R : ℕ) : R ≤ shiftAllowance R := by
  unfold shiftAllowance
  omega

theorem row_bound (hb : 0 < b) (hr : r ≤ b) (hd : 0 < d) (hu : 0 < u)
    (hK : Nat.clog 2 (K+b^2+1) ≤ R) (hd' : Nat.clog 2 d ≤ R)
    (hu' : Nat.clog 2 u ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R) (hR : 1 ≤ R) :
    fullPrice K d u r b κ τ ≤ b^2 * (100000 * shiftAllowance R) := by
  have h₂ : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
  have hz : Nat.clog 2 (b^2+1) ≤ R := (Nat.clog_mono_right _ (by omega)).trans hK
  have h₀ : Nat.clog 2 b ≤ R :=
    (Nat.clog_mono_right _ (Nat.le_succ_of_le (Nat.le_self_pow (by decide) b))).trans hz
  have hc : PulseSlot.charge (K+b^2+1) ≤ shiftAllowance R := recode_le (by omega) hK
  have he := resize_le hz
  have ha := recode_le hd hd'
  have hi := Nat.mul_le_mul_left (b^2) (recode_le hu hu')
  have hj := Nat.mul_le_mul_left (b^2) (recode_le hb h₀)
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left hr 2) hκ
  have hv := Nat.mul_le_mul_left (b^2) hu'
  have hf := Nat.mul_le_mul_left (b^2) h₀
  have hg := shift_big R
  have hh := Nat.mul_le_mul_left (b^2) hg
  have ht := Nat.le_mul_of_pos_left (shiftAllowance R) h₂
  rw [fullPrice,overhead,price,enter,leave,testCost,port_width,raw_row_width,out_width,load_width,
    mul_left_comm (b^2) 100000]
  omega

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Rate
section

/-! # Extracting the repeated-call coefficient from the concrete gate bound -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSlot
open HaarTail HaarDynamics HaarFinalParam PulseGrid DigitalPulse DigitalPulse.Arithmetic
open scoped Classical
variable {K k l g r L c D κ τ n : ℕ}

theorem pulse_calls (hg : g = Moments.groupCount K (bits L c D)) (k l r κ τ n : ℕ) :
    perPulse K k l g r L c D κ τ n = perPulse K k l g r L c D κ τ 0 + g*n := by
  subst g
  unfold perPulse routingPrice
  rw [bundle_calls _ _ _ _ _ _ _ _ n,← add_assoc]
  rfl

def outside (K k l g r L c D τ : ℕ) :=
  perPulse K k l g r L c D (2*τ) τ 0 +
    g*⌈entry K r (capacity r L c) (repeats L (degree c)) τ 0⌉₊

theorem price_components (hg : g = Moments.groupCount K (bits L c D))
    (k l r : ℕ) (a A σ F B : ℝ) (s E : ℕ) :
    let A' := quality A a c
    let d := a + (degree c:ℝ) + 2
    let τ := clockDepth a A' L c
    let b := capacity r L c
    let q := repeats L (degree c)
    let P := directCharge F B s E b σ (A'+1) d L
    pulseLimit K k l g r L c D a A σ F B s E ≤
      outside K k l g r L c D τ + controlled g q * ⌈P⌉₊ := by
  intro A' d τ b q P
  unfold pulseLimit
  rw [pulse_calls hg]
  exact cost_separation g K r b q τ _ P

theorem price_weight (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (k l m : ℕ) (a A σ F B : ℝ) (s E : ℕ) :
    let A' := quality A a c
    let d := a + (degree c:ℝ) + 2
    let τ := clockDepth a A' L c
    let b := capacity r L c
    let q := repeats L (degree c)
    let P := directCharge F B s E b σ (A'+1) d L
    let calls := m*controlled g q
    m * pulseLimit K k l g r L c D a A σ F B s E ≤
      m * outside K k l g r L c D τ + calls * ⌈P⌉₊ ∧
    calls * b^2 ≤ K * (176*m*q*(L^degree c)^2) := by
  intro A' d τ b q P calls
  refine ⟨?_,row_weight hg hr hd m q⟩
  exact (Nat.mul_le_mul_left m (price_components hg k l r a A σ F B s E)).trans_eq
    (by dsimp only [calls]; rw [Nat.mul_add,← Nat.mul_assoc])

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Arbitrary Pulse
section

/-! A physical grouped pulse with its own guard, matrix arithmetic,
tensor powers and inverse changes of word basis. No circuit is supplied
as a hypothesis. Both input and output use the grid for the requested
position or momentum coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
variable {A c σ : ℝ}

def otherGates (K k l p w b q τ : ℕ) (y : PulseChoice) :=
  2*letterCharge k l p y + bundlePrice K k l p w b (2*τ) τ 0 +
    2^p*⌈entry K (2^w) b q τ 0⌉₊

theorem raw_price (K k l p w b q τ : ℕ) (y : PulseChoice) (P : ℝ) {n : ℕ}
    (hn : (n:ℝ) ≤ entry K (2^w) b q τ P) :
    2*letterCharge k l p y + bundlePrice K k l p w b (2*τ) τ n ≤
      otherGates K k l p w b q τ y + (22*2^p*q)*⌈P⌉₊ := by
  rw [bundle_calls,← add_assoc]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (2^p)
    (Nat.cast_le.mp (hn.trans (Nat.le_ceil _)))) _).trans (cost_separation _ _ _ _ _ _ _ _)

theorem arbitrary_pulse (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p), r = 2^w →
      k ≤ K → l ≤ K → 2*r ≤ b → 2 ≤ b → 0 < q → 1 ≤ L →
      6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let τ := digits A c L
      let f := initialGrid (2*τ) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*τ) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ otherGates K k l p w b q τ y + (22*g*q)*⌈P⌉₊ ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          stepBudget k l op b q τ (Real.exp (-A*L)) v := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := frame_circuit hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hr hk hl hrb hb hq hL hL' he hq' dual y t ht op τ f P
  have hr' : 0 < r := by rw [hr]; positivity
  obtain ⟨N,hw,U,hU,hu⟩ := H K g r b q τ L hrb hb hr' hq hL hL' he hq' le_rfl
  obtain ⟨M,e,V,hV,hv⟩ := raw_run hg hr hk hl hrb hb hw U hu dual y ht (Real.exp_pos _).le
  refine ⟨M,e,V,hV.trans ?_,hv⟩
  rw [hg]
  exact raw_price K k l p w b q τ y P (by rw [← hr]; exact hU)

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Ledger Entry
section

/-! # Arithmetic and flag costs without a tensor-power call -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.PulseGrid
open Model BitCircuit PulseCompact PulseSlot RoutingRecord ShearGatesWords
open DigitalPulse.Arithmetic (Input Params)
open scoped Classical
variable {K k l p w g r b d u κ τ R N : ℕ}

open DigitalPulse.Arithmetic
variable {q : ℕ}

def wordAllowance {X : Type} [CommSemiring X] (t : X) :=
  4+2*t*3+(6*t+4)*3+16*((6*t+4)+1)^3

def loadAllowance {X : Type} [CommSemiring X] (t : X) :=
  20000*(wordAllowance t+(6*t+4)+t)

def entryAllowance {X : Type} [CommSemiring X] (t : X) :=
  10000*t+44*loadAllowance t

theorem input_width (b : ℕ) : TensorCall.InputWidth (b^2) b =
    Nat.clog 2 (b^2+1) + b^2*Nat.clog 2 b := by
  unfold TensorCall.InputWidth CosetCode.n Coset.Word
  rw [width_function,Fintype.card_fin,fin_charge_width,fin_charge_width]

theorem word_charge (hτ : τ ≤ R) : unit (2*τ) (work τ+τ+3) ≤ wordAllowance R := by
  have hw : work τ+τ+3 ≤ 6*R+4 := by unfold work; omega
  unfold unit IntegerGates.wordCost wordAllowance
  have hh := Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 3
  omega

theorem stage_load (hb : 0 < b) (hr : r ≤ b)
    (hB : Nat.clog 2 (b^2+1) ≤ R) (hτ : τ ≤ R) (hR : 1 ≤ R) :
    stageLoad r b (2*τ) τ (work τ) ≤ b^2 * loadAllowance R := by
  have h₂ : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
  have h₀ : Nat.clog 2 b ≤ R :=
    (Nat.clog_mono_right _ (Nat.le_succ_of_le (Nat.le_self_pow (by decide) b))).trans hB
  have hh := Nat.mul_le_mul_left (b^2) (word_charge hτ)
  have hi := Nat.mul_le_mul_left (b^2) h₀
  have hj := Nat.mul_le_mul_left (b^2) (show work τ+τ+3 ≤ 6*R+4 by unfold work; omega)
  have hm : r^2*(2*τ) ≤ 2*(b^2*R) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left hr 2) (Nat.mul_le_mul_left 2 hτ)).trans_eq (by ring)
  have ha := Nat.le_mul_of_pos_left R h₂
  rw [stageLoad,DigitalPulse.Arithmetic.loadCost,packet_width,input_width,
    IntegerGates.width_inputs,budget,mul_left_comm (b^2) 40,loadAllowance,
    mul_left_comm (b^2) 20000,mul_add (b^2) _ R,mul_add (b^2) _ (6*R+4)]
  omega

theorem flag_charge (hK : Nat.clog 2 (K+b^2+1) ≤ R) (hR : 1 ≤ R) :
    SmallCycleControl.price (K+b^2) ≤ 5000*R := by
  unfold SmallCycleControl.price SmallCycleControl.registers SmallCycleControl.bits
    SmallCycleControl.Digit
  rw [fin_charge_width]
  omega

theorem entry_free (q : ℕ) (hb : 0 < b) (hr : r ≤ b)
    (hK : Nat.clog 2 (K+b^2+1) ≤ R) (hτ : τ ≤ R) (hR : 1 ≤ R) :
    ⌈entry K r b q τ 0⌉₊ ≤ b^2 * entryAllowance R := by
  have hp := flag_charge hK hR
  have hc := stage_load hb hr ((Nat.clog_mono_right _ (by omega)).trans hK) hτ hR
  have hm := Nat.le_mul_of_pos_left R (show 0 < b^2 by positivity)
  apply Nat.ceil_le.mpr
  rw [entry,DigitalPulse.guardedCost,Price,mul_zero,add_zero]
  norm_cast
  rw [entryAllowance,mul_add (b^2),mul_left_comm (b^2) 10000,mul_left_comm (b^2) 44]
  omega

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Supply
section

/-! Use the same physical tensor-power implementation at every request of
this size. The precision includes q repetitions, conjugate transposition,
and restoring the compacted input and its flag. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}

def tensorAt (b d : ℕ) (P δ : ℝ) : Prop :=
  ∀ hb : 2 ≤ b, RoutedBoth (fun x : TensorCall.Input (b^2) b (d+3) d => TensorCall.exactInput hb x)
    (fun x => TensorCall.exactOutput hb x) P δ

theorem used_tensor (K g : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hr' : 0 < r) (hq : 0 < q) (hA : 0 < A) (hc : 2 ≤ c) (hL : (1:ℝ) ≤ L)
    (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ (L:ℝ))
    (he : (b:ℝ) ≤ Real.exp (c*L)) (hq' : (q:ℝ) ≤ Real.exp (c*L))
    (hs : tensorAt b (work (digits A c L)+τ) P (Real.exp (-(A+c+2)*L))) :
    ∃ N, ∃ h : totalWidth K r b (2*digits A c L) τ ≤ N, ∃ U : Circuit N,
      (U.length:ℝ) ≤ guardedCost (K+b^2) (Price r b q (digits A c L) τ P) ∧
      works hr hb h U g q (Real.exp (-A*L)) := by
  let _ : NeZero r := ⟨hr'.ne'⟩
  have hm := loss_bound hA hc hL (by linarith) hr hb he hq'
  have hd : precision A c L ≤ work (digits A c L) + τ := by
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hu : precision A c L ≤ digits A c L :=
      Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ (L:ℝ))) hp.le)
    unfold work
    omega
  obtain ⟨hm',herr⟩ := precision_bound hA hL hb hq he hq' (loss_nonneg _ _ _ _) hm hd
  obtain ⟨N,hx,hy,d,hd',hstep⟩ := grouped_call (u:=2*r) hb hq hm' (hs hb)
  have hframe := plain_from_group (P:=P) (τ:=τ) (δ:=Real.exp (-A*L)) g hr hr' hb hq hA hc hL he hq'
    ⟨N,hx,hy,d,hd',fun x => ⟨(hstep x).1.trans herr,(hstep x).2.trans herr⟩⟩
  obtain ⟨J,h,_,U,hcost,hU⟩ := guarded_use K (fun x : Frame g r b q (2*digits A c L) τ => x.k)
    _ _ (Real.exp_pos _).le hframe
  exact ⟨J,h,U,hcost,fun x => (hU x).1⟩

theorem substitute_price (b L : ℕ) (A a P : ℝ) :
    directCharge 0 P 0 0 b 0 A a L = P := by simp [directCharge]

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Pulse Reference
section

/-! One physical gate list with an arbitrary external reference. The
input is in the coordinate register of the pulse. No prefix or vacuum
hypothesis is used. The last two terms allow nonzero tails. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open DigitalPulse SmallCycleControl DigitalPulse.Arithmetic
variable {A c σ : ℝ}

theorem tail_free_error (op : Pulse g r) (b q : ℕ) (v : W k l g r)
    {L : ℝ} (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L)
    (hb : (b:ℝ) ≤ Real.exp (c*L)) (hq : (q:ℝ) ≤ Real.exp (c*L))
    (hl : overflow k l op b v = 0) (hm : failed k l op (q/2) v = 0) :
    stepBudget k l op b q (digits A c L) (Real.exp (-A*L)) v ≤
      ‖v‖ * (2*g*Real.exp (-A*L)) := by
  rw [step_good op b q _ _ v hl hm]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (penalty_bound hA hc hL hb hq)
    (norm_nonneg v)) (Nat.cast_nonneg g)).trans_eq (by ring)

universe u

theorem coordinate_pulse (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p), r = 2^w →
      k ≤ K → l ≤ K → 2*r ≤ b → 2 ≤ b → 0 < q → 1 ≤ L →
      6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let τ := digits A c L
      let f := initialGrid (2*τ) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*τ) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ otherGates K k l p w b q τ y + (22*g*q)*⌈P⌉₊ ∧
        ∀ (I : Type u) (v : I → W k l g r), HasSum (fun i => ‖v i‖^2) 1 →
          (∀ i, overflow k l op b (v i) = 0) →
          (∀ i, failed k l op (q/2) (v i) = 0) →
          let err := fun i => ‖defect C e (f (v i)) (f ((op.groupH k l).U t (v i)))‖^2
          Summable err ∧ √(∑' i, err i) ≤ 2*g*Real.exp (-A*L) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := arbitrary_pulse hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hr hk hl hrb hb hq hL hL' he hq' dual y t ht op τ f P
  obtain ⟨M,e,C,hC,hv⟩ := H K k l g r p w b q L hg hr hk hl hrb hb hq hL hL' he hq' dual y t ht
  refine ⟨M,e,C,hC,?_⟩
  intro I v hnorm hh hm err
  exact PaddedPhysical.sum_control
    (fun i => ‖defect C e (f (v i)) (f ((op.groupH k l).U t (v i)))‖)
    (fun i => ‖v i‖) hnorm (by positivity)
    (fun i => ⟨norm_nonneg _,(hv (v i)).trans
      (tail_free_error op b q (v i) hA hc hL he hq' (hh i) (hm i))⟩)

end FourierSchur.PulseSlot

end
end

-- Pulse Grid Ledger Sort
section

/-! # Dense sorting, fixed-basis rotations and row lookup with common bounded widths -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4800
noncomputable section
namespace FourierSchur.PulseGrid
open Model BitCircuit PulseCompact PulseSlot RoutingRecord ShearGatesWords
open DigitalPulse.Arithmetic (Input Params)
open scoped Classical
variable {K k l p w g r b d u κ τ R N : ℕ}

def sortingAllowance {X : Type} [CommSemiring X] (t : X) :=
  600030*(t*(3*t+2)*t^2) + 700*(t*t)

def basisAllowance {X : Type} [CommSemiring X] (t : X) :=
  (t+1)+4*t*(t^2+3*t+2)

theorem router_bound (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hp : p+w ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R)
    (hN : N ≤ K*R) (hn : PulseRoute.logSize N ≤ R)
    (hg : 2^p*(2^w)^2 ≤ K*R) :
    sorting p w N κ τ ≤ K*sortingAllowance R := by
  have hs : PulseRoute.span p w N ≤ 3*R+2 := by unfold PulseRoute.span; omega
  have hm : PulseRoute.mass p w N ≤ K*(R*(3*R+2)*R^2) :=
    (Nat.mul_le_mul (Nat.mul_le_mul hN hs) (Nat.pow_le_pow_left hn 2)).trans_eq (by ring)
  have hu : 2^p ≤ K*R := (Nat.le_mul_of_pos_right _ (by positivity)).trans hg
  have hi := Nat.mul_le_mul hu hτ
  have ht := Nat.mul_le_mul hg hκ
  have h₁ := Nat.le_mul_of_pos_left R hK
  have h₂ := Nat.le_mul_of_pos_right (K*R) hR
  have h₃ := Nat.le_mul_of_pos_right K hR
  rw [sorting,grid_width,header_width,signal_width,sortingAllowance,
    show 4*2^p*2^w*2^w*κ = 4*(2^p*(2^w)^2*κ) by ring,
    show 2^p*(τ+6+4*((2^w)^2*κ)) = 2^p*τ + 6*2^p + 4*(2^p*(2^w)^2*κ) by ring,
    mul_add K (600030*_) _,mul_left_comm K 600030,mul_left_comm K 700,← mul_assoc K R R]
  omega

theorem basis_bound (hk : k ≤ K) (hl : l ≤ K) (hp : p ≤ R) (hκ : κ ≤ R)
    (hg : g*r^2 ≤ K*R) :
    basisCharge κ k l g r p ≤ K*basisAllowance R := by
  have hv : κ^2+3*κ+2 ≤ R^2+3*R+2 := by
    have := Nat.pow_le_pow_left hκ 2
    omega
  rw [basisCharge,basisAllowance,mul_add K (R+1) _]
  refine Nat.add_le_add (Nat.mul_le_mul (max_le hk hl) (Nat.add_le_add_right hp _)) ?_
  rw [show 4*(g*r)*r = 4*(g*r^2) by ring,show K*(4*R*(R^2+3*R+2)) =
    4*(K*R)*(R^2+3*R+2) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hg) hv

theorem packed_row (hk : k ≤ K) (hb : 0 < b) (hr : 2^w ≤ b) (hR : 1 ≤ R)
    (hw : w+1 ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R)
    (hn : PulseRoute.logSize (K+2^p*b^2) ≤ R) :
    rowPrice K k p w b κ τ ≤ b^2*(100000*shiftAllowance R) := by
  have ht : 2^p ≤ 2^p*b^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hu : b^2 ≤ 2^p*b^2 := Nat.le_mul_of_pos_left _ (by positivity)
  have hp : 1 ≤ 2^p := Nat.one_le_pow _ _ (by decide)
  unfold PulseRoute.logSize at hn
  apply row_bound hb hr (by positivity) (by positivity) _ _ _ hκ hτ hR
  · exact (Nat.clog_mono_right _ (by omega)).trans hn
  · rw [Nat.clog_pow _ _ (by decide),PulseRoute.widthN]
    exact (Nat.clog_mono_right _ (by omega)).trans hn
  · rwa [Nat.clog_pow _ _ (by decide)]

theorem table_bound (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K) (hb : 0 < b)
    (hr : 2^w ≤ b) (hR : 1 ≤ R)
    (hp : p+w ≤ R) (hw : w+1 ≤ R) (hκ : κ ≤ R) (hτ : τ ≤ R)
    (hN : K+2^p*b^2 ≤ K*R) (hn : PulseRoute.logSize (K+2^p*b^2) ≤ R) :
    bundlePrice K k l p w b κ τ 0 ≤ K*(2*sortingAllowance R + R*(100000*shiftAllowance R)) := by
  have h₁ : 2^p*b^2 ≤ K*R := (Nat.le_add_left _ _).trans hN
  have h₂ := (Nat.mul_le_mul_left (2^p) (Nat.pow_le_pow_left hr 2)).trans h₁
  have hs := router_bound hK hR hp hκ hτ hN hn h₂
  have hm := max_le (packed_row hk hb hr hR hw hκ hτ hn) (packed_row hl hb hr hR hw hκ hτ hn)
  refine (bundle_charge hb hk hl p w κ τ 0).trans ?_
  rw [add_zero,mul_add K (2*_) _,mul_left_comm K 2]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ hs) ?_
  refine (Nat.mul_le_mul_left _ hm).trans ?_
  rw [← mul_assoc (2^p) (b^2),← mul_assoc K R]
  exact Nat.mul_le_mul_right _ h₁

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Select
section

/-! Select one physical tensor call per size before choosing a group or a time. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}

def callFactor (a : ℝ) := a + (degree countPower:ℝ) + 2
def rowAccuracy (a A : ℝ) := quality ((A+1)+1) a countPower + 1
def callDigits (a A : ℝ) (L : ℕ) :=
  let t := digits (rowAccuracy a A) (callFactor a) L
  work t + t
def callAccuracy (a A : ℝ) := rowAccuracy a A + callFactor a + 2
def rowTensor (r L : ℕ) (a A P : ℝ) :=
  tensorAt (capacity r L countPower) (callDigits a A L) P (Real.exp (-callAccuracy a A*L))

theorem callFactor_le (ha : (power countPower:ℝ) ≤ a) :
    (degree countPower:ℝ)+2 ≤ callFactor a := by
  unfold callFactor
  linarith [Nat.cast_nonneg (α:=ℝ) (power countPower)]

theorem callFactor_two (ha : (power countPower:ℝ) ≤ a) : 2 ≤ callFactor a :=
  (by linarith [Nat.cast_nonneg (α:=ℝ) (degree countPower)] :
    2 ≤ (degree countPower:ℝ)+2).trans (callFactor_le ha)

theorem rowAccuracy_pos (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) :
    0 < rowAccuracy a A :=
  add_pos (quality_pos (by linarith) ha) zero_lt_one

theorem pick_tensor [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hs : rowTensor r L a A P) :
    selected.{ι} (a:=a) 0 (quality ((A+1)+1) a countPower) (callFactor a) 0 P 0 0 H.1 hg hr := by
  unfold selected
  intro b q t
  have hL := H.1
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hp : 0 < quality ((A+1)+1) a countPower := quality_pos (by linarith) ha
  obtain ⟨N,hw,U,hcost,hu⟩ := used_tensor (P:=P) (τ:=t) K g
    (capacity_room r hL countPower) (capacity_two (r:=r) hL countPower)
    (NeZero.pos r) (repeats_pos h₁ (degree countPower)) (rowAccuracy_pos ha hA)
    (callFactor_two ha) h₁ H.2.2.2.1 (capacity_exp hg hr hL ha hD)
    (repeats_le h₁ (callFactor_le ha)) hs
  refine ⟨N,hw,U,?_,hu,fun _ hC => achieve.{ι} hg hr hL ha H.2.1 hD hC hp H.2.2.1 hw hu⟩
  rw [substitute_price]
  exact hcost

end FourierSchur.PulseSlot

end
end

-- Digital Pulse Edge Failure
section

/-!
# The true matrix failure projection
The zero-threshold length test selects the nonempty group before the
coordinate cut. This is an analytic decomposition, without any matrix
test gate or extra assumptions on the spectators.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

def lost (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g)
    (v : W k l g r) : Waves (States k l g r) g r :=
  cutMap (violation_measurable hr p q j t a) (basisMap k l g r p.momentum (tooLong k l p 0 a v))

theorem lost_ae (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g)
    (v : W k l g r) :
    let T := basisMap k l g r p.momentum
    ∀ᵐ u ∂volume, lost k l hr p q j t a v u =
      if u ∈ violation hr p q j t a then routeFlag k l p 0 a (T v u) else 0 := by
  intro T
  unfold lost
  filter_upwards [cut_ae (violation_measurable hr p q j t a) (T (tooLong k l p 0 a v)),
    length_ae (k:=k) (l:=l) p a 0 v] with u h₁ h₂
  rw [h₁,Set.indicator_apply,h₂]

theorem active_commute (p : Pulse g r) (b : ℕ) (t : ℝ) (a d : Fin g)
    (v : W k l g r) :
    tooLong k l p 0 a (guardedBlock k l p b t d v) =
      guardedBlock k l p b t d (tooLong k l p 0 a v) := by
  have hc : Commute (tooLong k l p 0 a) (tooLong k l p b d) :=
    (sectors k l p a).high_commute (group_self k l p a) _
      ((sectors k l p d).high_commute (group_self k l p d) _ (group_commute k l p d a)).symm
  have h : tooLong k l p 0 a (tooLong k l p b d v) = tooLong k l p b d (tooLong k l p 0 a v) :=
    DFunLike.congr_fun hc.eq v
  rw [guardedBlock_apply,map_add,blockFlag_apply,map_sub,h,guardedBlock_apply]

theorem active_product (p : Pulse g r) (b : ℕ) (t : ℝ) (a : Fin g) (as : List (Fin g))
    (v : W k l g r) :
    tooLong k l p 0 a (groupProduct (guardedBlock k l p b t) as v) =
      groupProduct (guardedBlock k l p b t) as (tooLong k l p 0 a v) := by
  induction as with
  | nil => rfl
  | cons d as ih =>
    change tooLong k l p 0 a (guardedBlock k l p b t d
      (groupProduct (guardedBlock k l p b t) as v)) = _
    rw [active_commute,ih]
    rfl

theorem lost_prefix (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g)
    (as : List (Fin g)) (v : W k l g r) :
    ‖lost k l hr p q j t a (groupProduct (guardedBlock k l p b t) as v)‖ =
      ‖lost k l hr p q j t a v‖ := by
  rw [lost,lost,active_product]
  exact prefix_mass (k:=k) (l:=l) p b t as (tooLong k l p 0 a v)
    (violation_measurable hr p q j t a)

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Grid Ledger Dense
section

/-! # A K-linear polynomial covering all non-call gates in a dense pulse -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseGrid
open PulseSlot PaddedPhysical HaarDynamics HaarFinalParam HaarTail
open scoped Classical Real
variable {K k l g r L c D τ R : ℕ} {a A C : ℝ}

def denseScale {X : Type} [CommSemiring X] (c : ℕ) (x : X) :=
  1+x^2+(1+8*(x^degree c)^2)

def gateAllowance {X : Type} [CommSemiring X] (t : X) :=
  2*basisAllowance t+(2*sortingAllowance t+t*(100000*shiftAllowance t))+t*entryAllowance t

theorem outside_bound (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hk : k ≤ K) (hl : l ≤ K) (hL : 240 ≤ L)
    (hB : bits L c D ≤ L^2) (hK : Nat.clog 2 K ≤ L^2) (ht : 2*τ ≤ L^2) :
    outside K k l g r L c D τ ≤ K*gateAllowance (denseScale c L) := by
  let R := denseScale c L
  let b := capacity r L c
  let w := Moments.groupBits K (bits L c D)
  let p := bits L c D-w
  have hw : w ≤ bits L c D := min_le_left _ _
  have hP : g = 2^p := hg
  have hW : r = 2^w := hr
  have h₀ : 1 ≤ K := (show 1 ≤ 2^bits L c D from Nat.one_le_pow _ _ (by decide)).trans hd
  have hR : 1 ≤ R := by unfold R denseScale; omega
  have hR' : L^2+1 ≤ R := by unfold R denseScale; omega
  have h₁ : 0 < g := by rw [hP]; positivity
  have h₂ : 0 < r := by rw [hW]; positivity
  have hb : 0 < b := by
    unfold b capacity
    have : 0 < L := by omega
    positivity
  have hrb : r ≤ b := (Nat.le_mul_of_pos_left r (by decide : 0 < 2)).trans
    (DigitalPulse.capacity_room r hL c)
  have hslots : K+g*b^2 ≤ K*PulseRoute.overhead 0 (L^degree c) := by
    simpa only [PulseRoute.overhead,show 4*(2+0:ℕ)=8 from rfl] using dense_slots hg hr hd
  have hn : PulseRoute.logSize (K+g*b^2) ≤ R := by
    refine (Nat.clog_mono_right _ (Nat.mul_le_mul_left 2 hslots)).trans
      ((PulseRoute.scale_bound K 0 (L^degree c)).trans ?_)
    unfold R denseScale PulseRoute.scale PulseRoute.overhead
    omega
  have hN : K+g*b^2 ≤ K*R := hslots.trans
    (Nat.mul_le_mul_left K (by unfold R denseScale PulseRoute.overhead; omega))
  have ht' : Nat.clog 2 (K+b^2+1) ≤ R := by
    have hb₂ := Nat.le_mul_of_pos_left (b^2) h₁
    unfold PulseRoute.logSize at hn
    exact (Nat.clog_mono_right _ (by omega)).trans hn
  have hv : g*b^2 ≤ K*R := by omega
  have he : g*⌈entry K r b (DigitalPulse.repeats L (degree c)) τ 0⌉₊ ≤ K*(R*entryAllowance R) := by
    refine (Nat.mul_le_mul_left g (entry_free _ hb hrb ht' (by omega) hR)).trans ?_
    rw [← mul_assoc g,← mul_assoc K]
    exact Nat.mul_le_mul_right _ hv
  have h₃ : g*r^2 ≤ K*R := (Nat.mul_le_mul_left g (Nat.pow_le_pow_left hrb 2)).trans hv
  have hba := basis_bound (p:=p) (κ:=2*τ) hk hl (by unfold p; omega) (by omega) h₃
  have hta : routingPrice K k l L c D b (2*τ) τ 0 ≤
      K*(2*sortingAllowance R + R*(100000*shiftAllowance R)) := by
    rw [hP] at hn hN
    exact table_bound (p:=p) (w:=w) hk hl h₀ hb (hW ▸ hrb) hR (by unfold p; omega)
      (by omega) (by omega) (by omega) hN hn
  unfold outside perPulse
  rw [gateAllowance,mul_add K (_+_) _,mul_add K (2*basisAllowance _) _,mul_left_comm K 2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hba) hta) he

end FourierSchur.PulseGrid

end
end

-- Pulse Slot Recursive
section

/-! Select one physical tensor call per size before choosing a group or a time. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}

theorem callAccuracy_pos (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) : 0 < callAccuracy a A := by
  unfold callAccuracy
  linarith [rowAccuracy_pos ha hA,callFactor_two ha]

def fourierPrice (b L : ℕ) (B σ z : ℝ) (E : ℕ) := 4*z + B*(b:ℝ)^σ*(L:ℝ)^E

def fourierAt (b L : ℕ) (a A z : ℝ) :=
  (GateBounds.full Main.data (b^2)).has z (Real.exp (-(callAccuracy a A+12)*L))

theorem tensor_from_fourier (hσ : Rank.omega < σ)
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
    ∀ (K g r D L : ℕ) [NeZero r],
      g = Moments.groupCount K (bits L countPower D) →
      r = Moments.groupSize K (bits L countPower D) →
      evolutionReady a A L → (D:ℝ) ≤ Real.exp (a*L) →
      let b := capacity r L countPower
      ∀ z : ℝ, fourierAt b L a A z → rowTensor r L a A (fourierPrice b L B σ z E) := by
  have hc := callFactor_two ha
  obtain ⟨B,E,hB,H⟩ := TensorFinal.lemma_3_3 hσ (callAccuracy_pos ha hA)
    (by linarith : 0 < callFactor a)
  refine ⟨B,E,hB,?_⟩
  intro K g r D L inst hg hr ht hD b z hz hb
  have hL := ht.1
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hd := work_bound (rowAccuracy_pos ha hA) hc h₁ ht.2.2.2.1 le_rfl
  exact H (b^2) b (callDigits a A L+3) (callDigits a A L) L z hb
    (by nlinarith) le_rfl h₁ (capacity_exp hg hr hL ha hD) (by omega) hd (by omega) hz

def directFourier (b L : ℕ) (a A F : ℝ) (s : ℕ) :=
  F*((b^2:ℕ):ℝ)^4 * Real.log (((b^2:ℕ):ℝ) / Real.exp (-(callAccuracy a A+12)*L))^s

theorem direct_fourier (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) :
    ∃ F : ℝ, ∃ s : ℕ, 0 < F ∧ ∀ (b L : ℕ), 2 ≤ b → 1 ≤ L →
      fourierAt b L a A (directFourier b L a A F s) := by
  obtain ⟨F,hF,s,hf⟩ := SmallCapacity.direct
  refine ⟨F,s,hF,?_⟩
  intro b L hb hl
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have hd : Real.exp (-(callAccuracy a A+12)*L) ≤ 1/10 :=
    (Real.exp_le_exp.mpr (by linarith :
      -(callAccuracy a A+12)*L ≤ -(callAccuracy a A+10)*L)).trans
      (TensorAccuracy.precision (callAccuracy_pos ha hA) hL).2.1
  obtain ⟨j,circ,hc,hx⟩ := hf (b^2) _ (by nlinarith) (Real.exp_pos _) hd (fun _ => True)
  exact ⟨j,circ,hc,fun x y hxy hx' => (hx x y hxy hx').1⟩

end FourierSchur.PulseSlot

end
end

-- Digital Pulse Edge Support
section

/-! # Only a nonempty group with a failing rounded norm contributes to the error -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

def Admissible (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ)
    (v : W k l g r) : Prop :=
  overflow k l p b v = 0 ∧
  ∀ᵐ u ∂volume, ∀ a : Fin g,
    routeFlag k l p 0 a (basisMap k l g r p.momentum v u) ≠ 0 →
      ‖padMatrix (Fin.castLEEmb hr) t q j 1 (block p a u)‖ ≤ 1

theorem lost_zero_iff (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ) (a : Fin g)
    (v : W k l g r) :
    lost k l hr p q j t a v = 0 ↔
      ∀ᵐ u ∂volume, routeFlag k l p 0 a (basisMap k l g r p.momentum v u) ≠ 0 →
        ‖padMatrix (Fin.castLEEmb hr) t q j 1 (block p a u)‖ ≤ 1 := by
  constructor
  · intro h
    have hd := lost_ae (k:=k) (l:=l) hr p q j t a v
    rw [h] at hd
    filter_upwards [hd,Lp.coeFn_zero (States k l g r) 2 (volume : Measure (Point g r))]
      with u he hz ha
    refine le_of_not_gt (fun hm => ?_)
    rw [if_pos (show u ∈ violation hr p q j t a from hm),hz] at he
    exact ha he.symm
  · intro h
    apply Lp.ext
    filter_upwards [h,lost_ae (k:=k) (l:=l) hr p q j t a v,
      Lp.coeFn_zero (States k l g r) 2 (volume : Measure (Point g r))] with u hu he hz
    rw [he,hz]
    split
    · rename_i hm
      by_contra hc
      exact not_lt.mpr (hu hc) hm
    · rfl

theorem admissible_iff (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ) (t : ℝ)
    (v : W k l g r) :
    Admissible k l hr p q j t v ↔
      overflow k l p b v = 0 ∧ ∀ a, lost k l hr p q j t a v = 0 := by
  simp only [Admissible,lost_zero_iff,ae_all_iff]

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Average Map
section

/-! # Integration of the full defect with a separate failure field -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact
open MeasureTheory hiding average
open PulseCoordinate PulseGrid Model Finset
open scoped Classical
variable {M E : Type} [Fintype M] [DecidableEq M] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {n N L : ℕ} [NeZero L]

theorem integrate (v w y : PulseGrid.Field M E) (h : n ≤ N) (c : Circuit N)
    (δ : ℝ) (A : (M → ZMod L) → E → Space n)
    (B : (M → ZMod L) → E →L[ℂ] Space n) (hB : ∀ z x, B z x = A z x)
    (hgood : ∀ z, ∀ᵐ x ∂volume, x ∈ cube z →
      ‖defect c h (A z (v x)) (A z (w x))‖^2 ≤ ‖v x‖^2 * δ^2 + 4 * ‖y x‖^2) :
    ∑ z, ‖defect c h (A z (average v z)) (A z (average w z))‖^2 ≤
      ‖v‖^2 * δ^2 + 4 * ‖y‖^2 := by
  have hA : A = fun z => ⇑(B z) := funext fun z => funext fun x => (hB z x).symm
  subst A
  let P := fun z => (ReachPad h).toContinuousLinearMap.comp (B z)
  let Q := fun z => (run c).toContinuousLinearEquiv.toContinuousLinearMap.comp (P z)
  let f := fun x => ‖v x‖^2 * δ^2 + 4 * ‖y x‖^2
  have hi (u : PulseGrid.Field M E) : Integrable (fun x => ‖u x‖^2) volume := by
    apply MemLp.integrable_norm_pow (p:=2) _ (by decide)
    simpa using Lp.memLp u
  have hf : Integrable f volume := ((hi v).mul_const _).add ((hi y).const_mul _)
  have hcost (z : M → ZMod L) : ‖defect c h (B z (average v z)) (B z (average w z))‖^2 ≤
      ∫ x in cube z, f x :=
    PulseAverage.cell_cost (Q z) (P z) v w z hf (hgood z)
  refine (sum_le_sum (fun z _ => hcost z)).trans ?_
  rw [← integral_biUnion_finset univ (s:=cube) (fun _ _ => cube_measurable _)
    (fun _ _ _ _ => cube_disjoint) (fun _ _ => hf.integrableOn)]
  refine (setIntegral_le_integral hf (ae_of_all _ fun x => by unfold f; positivity)).trans_eq ?_
  unfold f
  rw [integral_add ((hi v).mul_const _) ((hi y).const_mul _),integral_mul_const,
    integral_const_mul,field_energy,field_energy]

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Price
section

/-! # Separation of the q tensor calls from routing and real-time arithmetic -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseSlot Arithmetic HaarDynamics
variable {K g b κ τ r n q : ℕ}

def rowCharge (K r b q d : ℕ) (P : ℝ) :=
  guardedCost (K+b^2) (Price r b q d (ticks d) P)

theorem row_linear (K r b q d : ℕ) (P : ℝ) :
    rowCharge K r b q d P = rowCharge K r b q d 0 + 22*q*P := by
  unfold rowCharge guardedCost Price
  ring

theorem row_charge (K r b q d : ℕ) (P : ℝ) :
    ⌈rowCharge K r b q d P⌉₊ ≤ ⌈rowCharge K r b q d 0⌉₊ + 22*q*⌈P⌉₊ := by
  apply Nat.ceil_le.mpr
  rw [row_linear K r b q d P,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add (Nat.le_ceil _) (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))

def overhead (K k l p w b q d : ℕ) (y : PulseChoice) :=
  2*letterCharge k l p y + bundlePrice K k l p w b (2*d) (ticks d) 0 +
    2^p*⌈rowCharge K (2^w) b q d 0⌉₊

theorem schedule_charge (K k l p w b q d : ℕ) (y : PulseChoice) (P : ℝ) {n : ℕ}
    (hn : (n:ℝ) ≤ rowCharge K (2^w) b q d P) :
    2*letterCharge k l p y + bundlePrice K k l p w b (2*d) (ticks d) n ≤
      overhead K k l p w b q d y + (22*2^p*q)*⌈P⌉₊ := by
  rw [bundle_calls,← add_assoc]
  have h := (Nat.cast_le.mp (hn.trans (Nat.le_ceil _))).trans (row_charge _ _ _ _ _ _)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (2^p) h) _).trans_eq (by unfold overhead; ring)

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Grid Ledger Polynomial
section

/-! # Fixed polynomials for all remaining dense-block charges and (7.1) -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseGrid
open PulseSlot PaddedPhysical HaarDynamics HaarFinalParam HaarTail
open scoped Classical Real
variable {K k l g r L c D τ R : ℕ} {a A C : ℝ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse
open Polynomial

def blockThreshold (a A : ℝ) :=
  max (evolutionThreshold a (A+1)) RationalPair.library.constant

def blockDegree (a A : ℝ) :=
  countPower+4+smallPower (A+1+1+1) (a+1)*4+countPower

def gateRule {X : Type} [CommSemiring X] (m n d : ℕ) (t : X) :=
  2*(19*(t^m*t^3))+
    (2*(8*(3*1500^8*(t^2)^9))+t^n*gateAllowance (1+t^2+(1+8*(t^d)^2)))

def weightRule {X : Type} [CommSemiring X] (n d : ℕ) (t : X) :=
  176*t^n*(2*t^d)*(t^d)^2

def blockAllowance {X : Type} [CommSemiring X] (a A : ℝ) (t : X) :=
  gateRule (seedPower countPower) (blockDegree a A) (HaarFinalParam.degree countPower) t

def totalWeight {X : Type} [CommSemiring X] (a A : ℝ) (t : X) :=
  weightRule (blockDegree a A) (HaarFinalParam.degree countPower) t

def chargePolynomial (a A : ℝ) : Polynomial ℕ := blockAllowance a A X
def weightPolynomial (a A : ℝ) : Polynomial ℕ := totalWeight a A X
def alphabetRule {X : Type} [CommSemiring X] (d : ℕ) (t : X) := 4*t^d
def alphabetPolynomial : Polynomial ℕ := alphabetRule (HaarFinalParam.degree countPower) X

theorem eval_gateRule (m n d L : ℕ) :
    (gateRule m n d (X : Polynomial ℕ)).eval L = gateRule m n d L := by
  simp only [gateRule,gateAllowance,basisAllowance,sortingAllowance,shiftAllowance,entryAllowance,
    loadAllowance,wordAllowance,eval_add,eval_pow,eval_X,eval_mul,eval_one,eval_ofNat]

theorem eval_weightRule (n d L : ℕ) :
    (weightRule n d (X : Polynomial ℕ)).eval L = weightRule n d L := by
  simp only [weightRule,eval_mul,eval_X,eval_pow,eval_ofNat]

theorem eval_alphabetRule (d L : ℕ) :
    (alphabetRule d (X:Polynomial ℕ)).eval L = alphabetRule d L := by
  simp only [alphabetRule,eval_mul,eval_X,eval_pow,eval_ofNat]

theorem eval_charge (a A : ℝ) (L : ℕ) : (chargePolynomial a A).eval L = blockAllowance a A L :=
  eval_gateRule (seedPower countPower) (blockDegree a A) (HaarFinalParam.degree countPower) L

theorem eval_weight (a A : ℝ) (L : ℕ) : (weightPolynomial a A).eval L = totalWeight a A L :=
  eval_weightRule (blockDegree a A) (HaarFinalParam.degree countPower) L

theorem eval_alphabet (L : ℕ) : alphabetPolynomial.eval L = alphabetRule (HaarFinalParam.degree countPower) L :=
  eval_alphabetRule (HaarFinalParam.degree countPower) L

theorem exact_repeats (L c : ℕ) : repeats L c = 2*L^c := by
  unfold repeats
  rw [show 2*(L:ℝ)^c = ((2*L^c:ℕ):ℝ) by push_cast; rfl, Nat.ceil_natCast]

theorem walk_bound (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hL : 240 ≤ L) (hR : RationalPair.library.constant ≤ L) (ht : 80*(a+1)+1 ≤ L) :
    walkPrice k l L D a ≤ K*(19*(L^(seedPower countPower)*L^3)) := by
  have hm : RationalPair.library.count+1 ≤ L := (by decide : (63:ℕ)+1 ≤ 240).trans hL
  have he : seedSize L D a ≤ L^(seedPower countPower)*L^3 :=
    Nat.mul_le_mul (RationalPair.library.length_bound hL ha ht hD hm hR)
      (RationalPair.library.choices_upper hm (bits_upper hL ha ht hD))
  have hx := he.trans (Nat.le_mul_of_pos_left _ hK)
  unfold walkPrice
  refine (Nat.add_le_add hx (Nat.mul_le_mul (Nat.add_le_add hk hl)
    (Nat.mul_le_mul_right _ he))).trans_eq ?_
  ring

theorem prep_bound (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (ht : τ+3 ≤ L^2) :
    prepPrice τ g r ≤ K*(8*(3*1500^8*(L^2)^9)) := by
  refine (prep_dense hg hr hd τ).trans ?_
  rw [mul_comm 8 K,mul_assoc K 8]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ht _)))

theorem ledger_add {j b e x y z m n p : ℕ}
    (h₁ : j ≤ K*x) (h₂ : b ≤ K*y) (h₃ : e ≤ K*z) (hp : m*p ≤ m*e+n) :
    2*j+(2*b+m*p) ≤ K*(2*x+(2*y+m*z))+n :=
  (Nat.add_le_add (Nat.mul_le_mul_left _ h₁)
    (Nat.add_le_add (Nat.mul_le_mul_left _ h₂)
      (hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₃) n)))).trans_eq (by ring)

end FourierSchur.PulseGrid

end
end

-- Digital Pulse Edge Occupancy
section

/-! # The physical word count is exactly the zero test of the length projection -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

theorem zero_flag_iff (p : Pulse g r) (a : Fin g) (b : ℕ) (w : States k l g r) :
    routeFlag k l p b a w = 0 ↔
      ∀ x : PairWords k l g r, (routeBasis k l p w).val x ≠ 0 → routeCount p a x ≤ b^2 := by
  constructor
  · intro h x hx
    by_contra! hf
    have he := routeFlag_read p b a w x
    rw [h,map_zero,if_pos hf] at he
    exact hx he.symm
  · intro h
    have he (x : PairWords k l g r) :
        (routeBasis k l p (routeFlag k l p b a w)).val x = 0 := by
      rw [routeFlag_read]
      split
      · rename_i hc
        by_contra hn
        exact not_lt.mpr (h x hn) hc
      · rfl
    have hh := route_mass (k:=k) (l:=l) p (routeFlag k l p b a w)
    simp only [he,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hh
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)

theorem overflow_iff (p : Pulse g r) (b : ℕ) (v : W k l g r) :
    overflow k l p b v = 0 ↔ ∀ a, tooLong k l p b a v = 0 := by
  constructor
  · intro hv a
    have hz : v = lengthGood k l p b v := sub_eq_zero.mp hv
    rw [hz]
    exact kill_kept (tooLong_flag k l p b) (tooLong_commute k l p b) _
      (Finset.mem_toList.mpr (Finset.mem_univ a)) v
  · intro h
    have hh (a : Fin g) : tooLong k l p b a v = @ite _ False (Classical.propDecidable False) v 0 :=
      by rw [if_neg not_false,h]
    rw [overflow,LinearMap.sub_apply,Module.End.one_apply,lengthGood,
      keep_eigen _ _ (fun _ => False) hh,if_pos (by simp),sub_self]

theorem over_ae (p : Pulse g r) (b : ℕ) (v : W k l g r) :
    overflow k l p b v = 0 ↔
      ∀ᵐ u ∂volume, ∀ a : Fin g, routeFlag k l p b a (basisMap k l g r p.momentum v u) = 0 := by
  let T := basisMap k l g r p.momentum
  rw [overflow_iff,ae_all_iff]
  apply forall_congr'
  intro a
  have he := length_ae (k:=k) (l:=l) p a b v
  dsimp only at he
  have hzero : T 0 = 0 := T.toLinearMap.map_zero
  constructor
  · intro hz
    rw [hz,hzero] at he
    filter_upwards [he,Lp.coeFn_zero (States k l g r) 2 (volume : Measure (Point g r))]
      with u hu hzero
    exact hu.symm.trans hzero
  · intro hv
    apply T.injective
    rw [hzero]
    apply Lp.ext
    filter_upwards [hv,he,Lp.coeFn_zero (States k l g r) 2 (volume : Measure (Point g r))]
      with u hu hh hzero
    exact hh.trans (hu.trans hzero.symm)

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Average Both
section

/-! # Averaged defects with the true failure projection -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem integratedLeft [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (hk : k ≤ K)
    (ht : |t| ≤ 1) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireLeft (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
    let m := BitCircuit.width (PulseCompact.Labels k l g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr p q (frac κ τ) t a v‖^2 := by
  intro p T A m V
  let B := fun z : Axis g r → ZMod (2^κ) =>
    assemblyMap (E:=States k l g r) (k:=k) (l:=l) hr hb hk a dual y (clockWord τ t) z
      (fun j s x => takeLeft p a s x.val j)
  have hBA (z x) : B z x = A z x := rfl
  have hu (z : Axis g r → ZMod (2^κ)) : ∀ᵐ u ∂volume, u ∈ cube z →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A z (T v u)) (A z (T V u))‖^2 ≤ ‖T v u‖^2 * δ^2 +
          4 * ‖lost k l hr p q (frac κ τ) t a v u‖^2 := by
    filter_upwards [branch_ae (k:=k) (l:=l) p b t a v,
      lost_ae (k:=k) (l:=l) hr p q (frac κ τ) t a v] with u he hv hz
    unfold V T
    rw [he,hv]
    exact rowLeft (k:=k) (l:=l) hw hg a dual y hy hk ht z u
      (fun i => hz i (Set.mem_univ _)) (T v u)
  have hc := integrate (M:=Axis g r) (E:=States k l g r) (L:=2^κ)
    (T v) (T V) (lost k l hr p q (frac κ τ) t a v) (Nat.add_le_add_left h m)
    (place (turn (flat m N)) U) δ A B hBA hu
  rw [T.norm_map] at hc
  exact hc

theorem integratedRight [NeZero r] (hw : CellWorks hr hb h U g q δ) (hg : ∃ j : ℕ, g = 2^j)
    (a : Fin g) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (hk : l ≤ K)
    (ht : |t| ≤ 1) (v : W k l g r) :
    let p := chosen r hg dual y
    let T := basisMap k l g r p.momentum
    let A := wireRight (k:=k) (l:=l) (κ:=κ) (τ:=τ) hr hb hk hg a dual y t
    let m := BitCircuit.width (PulseCompact.Labels l k g r)
    let V := guardedBlock k l p b t a v
    ∑ z, ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
      (A z (average (T v) z)) (A z (average (T V) z))‖^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr p q (frac κ τ) t a v‖^2 := by
  intro p T A m V
  let B := fun z : Axis g r → ZMod (2^κ) =>
    assemblyMap (E:=States k l g r) (k:=l) (l:=k) hr hb hk a dual y (clockWord τ t) z
      (fun j s x => takeRight p a s x.val j)
  have hBA (z x) : B z x = A z x := rfl
  have hu (z : Axis g r → ZMod (2^κ)) : ∀ᵐ u ∂volume, u ∈ cube z →
      ‖defect (place (turn (flat m N)) U) (Nat.add_le_add_left h m)
        (A z (T v u)) (A z (T V u))‖^2 ≤ ‖T v u‖^2 * δ^2 +
          4 * ‖lost k l hr p q (frac κ τ) t a v u‖^2 := by
    filter_upwards [branch_ae (k:=k) (l:=l) p b t a v,
      lost_ae (k:=k) (l:=l) hr p q (frac κ τ) t a v] with u he hv hz
    unfold V T
    rw [he,hv]
    exact rowRight (k:=k) (l:=l) hw hg a dual y hy hk ht z u
      (fun i => hz i (Set.mem_univ _)) (T v u)
  have hc := integrate (M:=Axis g r) (E:=States k l g r) (L:=2^κ)
    (T v) (T V) (lost k l hr p q (frac κ τ) t a v) (Nat.add_le_add_left h m)
    (place (turn (flat m N)) U) δ A B hBA hu
  rw [T.norm_map] at hc
  exact hc

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Grid Ledger Block
section

/-! # Original two-word encoding and the full dense cost in Proposition 7.1 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseGrid
open PulseSlot PaddedPhysical HaarDynamics HaarFinalParam HaarTail
open scoped Classical Real
variable {K k l g r L c D τ R : ℕ} {a A C : ℝ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid DigitalPulse

theorem block_charge (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (hk : k ≤ K) (hl : l ≤ K) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (ht : blockThreshold a A ≤ L) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) (σ F B : ℝ) (s E : ℕ) :
    let b := capacity r L countPower
    let m := L^(blockDegree a A)
    let q := repeats L (degree countPower)
    let calls := m*controlled g q
    let B' := quality (A+1+1+1) a countPower
    let P := directCharge F B s E b σ (B'+1) (a+degree countPower+2) L
    blockPrice k l g r L D (pulseLimit K k l g r L countPower D a (A+1+1+1) σ F B s E) a A ≤
      K*(chargePolynomial a A).eval L + calls*⌈P⌉₊ ∧
    calls*b^2 ≤ K*(weightPolynomial a A).eval L ∧
    D*b ≤ max D K*alphabetPolynomial.eval L := by
  intro b m q calls B' P
  let t := clockDepth a B' L countPower
  have hu := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  obtain ⟨hb,hk',_,ht',hT⟩ := size_parameters ha (by linarith : 0 < A+1) hu hD hK
  have hL : 240 ≤ L := hu.1
  have h₀ : 1 ≤ K := (show 1 ≤ 2^bits L countPower D from Nat.one_le_pow _ _ (by decide)).trans hd
  have hw := walk_bound hk hl h₀ ha hD hL (max_le_iff.mp ht).2 hu.2.1
  have hP := prep_bound hg hr hd (show t+3 ≤ L^2 by
    have hv : 6*(t+3) ≤ L^2 := ht'
    omega)
  have ho := outside_bound hg hr hd hk hl hL hb hk' (show 2*t ≤ L^2 from hT)
  have hp := price_weight hg hr hd k l m a (A+1+1+1) σ F B s E
  have hz := largest hr (padded_size hL ha hD).1
  refine ⟨?_,?_,?_⟩
  · rw [eval_charge]
    exact ledger_add hw hP ho hp.1
  · rw [eval_weight]
    refine hp.2.trans_eq ?_
    rw [exact_repeats]
    rfl
  · rw [eval_alphabet]
    refine hz.trans_eq ?_
    rw [mul_comm 4 (max D K),mul_assoc]
    rfl

end FourierSchur.PulseGrid

end
end

-- Digital Pulse Edge Coverage
section

/-! # Equivalence with the two support conditions of Algorithm 7.2 -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

theorem active_iff (hr : 2*r ≤ b) (p : Pulse g r) (a : Fin g) (q j : ℕ)
    (t : ℝ) (u : Point g r) (w : States k l g r) :
    (routeFlag k l p 0 a w ≠ 0 →
      ‖padMatrix (Fin.castLEEmb hr) t q j 1 (block p a u)‖ ≤ 1) ↔
    ∀ x : PairWords k l g r, (routeBasis k l p w).val x ≠ 0 →
      ‖padMatrix (Fin.castLEEmb hr) t q j (routeCount p a x) (block p a u)‖ ≤ 1 := by
  constructor
  · intro h x hx
    by_cases hn : routeCount p a x = 0
    · simp [padMatrix,hn]
    have ha : routeFlag k l p 0 a w ≠ 0 := by
      intro hz
      have hc := (zero_flag_iff (k:=k) (l:=l) p a 0 w).mp hz x hx
      simp only [zero_pow (by decide : 2 ≠ 0)] at hc
      exact hn (Nat.eq_zero_of_le_zero hc)
    simpa only [padMatrix,if_neg hn,if_neg (by decide : 1 ≠ (0:ℕ))] using h ha
  · intro h hn
    by_contra! hu
    apply hn
    rw [zero_flag_iff]
    intro x hx
    by_cases hz : routeCount p a x = 0
    · simp [hz]
    have he := h x hx
    simp only [padMatrix,if_neg hz,if_neg (by decide : 1 ≠ (0:ℕ))] at he hu
    exact (not_lt.mpr he hu).elim

def Promise (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t : ℝ) (v : W k l g r) : Prop :=
  ∀ᵐ u ∂volume, ∀ x : PairWords k l g r,
    (routeBasis k l p (basisMap k l g r p.momentum v u)).val x ≠ 0 →
    ∀ a : Fin g, routeCount p a x ≤ b^2 ∧
      ‖padMatrix (Fin.castLEEmb hr) t q j (routeCount p a x) (block p a u)‖ ≤ 1

theorem promise_iff (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t : ℝ) (v : W k l g r) :
    Promise k l hr p q j t v ↔ Admissible k l hr p q j t v := by
  rw [Admissible,over_ae]
  constructor
  · intro hv
    constructor
    · filter_upwards [hv] with u hu a
      exact (zero_flag_iff (k:=k) (l:=l) p a b _).mpr (fun x hx => (hu x hx a).1)
    · filter_upwards [hv] with u hu a
      exact (active_iff (k:=k) (l:=l) hr p a q j t u _).mpr (fun x hx => (hu x hx a).2)
  · rintro ⟨h₁,h₂⟩
    unfold Promise
    filter_upwards [h₁,h₂] with u hu hv x hx a
    exact ⟨(zero_flag_iff (k:=k) (l:=l) p a b _).mp (hu a) x hx,
      (active_iff (k:=k) (l:=l) hr p a q j t u _).mp (hv a) x hx⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Average
section

/-! # All discrete grid cells with one table for both words -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

theorem costLeft_closed [NeZero r] (hw : CellWorks hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = false) (hk : k ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (costLeft (k:=k) (l:=l) hr hb h U hg a dual y hk t v)^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr (chosen r hg dual y) q (frac κ τ) t a v‖^2 := by
  unfold costLeft
  refine (allCells_error _ _ _ (Nat.add_le_add_left h (BitCircuit.width (PulseCompact.Labels k l g r)))).trans_le ?_
  exact integratedLeft (k:=k) (l:=l) hw hg a dual y hy hk ht v

theorem costRight_closed [NeZero r] (hw : CellWorks hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hy : y.1 = true) (hk : l ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (costRight (k:=k) (l:=l) hr hb h U hg a dual y hk t v)^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr (chosen r hg dual y) q (frac κ τ) t a v‖^2 := by
  unfold costRight
  refine (allCells_error _ _ _ (Nat.add_le_add_left h (BitCircuit.width (PulseCompact.Labels l k g r)))).trans_le ?_
  exact integratedRight (k:=k) (l:=l) hw hg a dual y hy hk ht v

theorem groupCost_closed [NeZero r] (hw : CellWorks hr hb h U g q δ)
    (hg : ∃ j : ℕ, g = 2^j) (a : Fin g) (dual : Bool) (y : PulseChoice)
    (hk : k ≤ K) (hl : l ≤ K) (ht : |t| ≤ 1) (v : W k l g r) :
    (PulseCompact.groupCost hr hb h U hg a dual y hk hl t v)^2 ≤
        ‖v‖^2 * δ^2 + 4 * ‖lost k l hr (chosen r hg dual y) q (frac κ τ) t a v‖^2 := by
  unfold PulseCompact.groupCost
  cases hy : y.1
  · exact costLeft_closed (k:=k) (l:=l) hw hg a dual y hy hk ht v
  · exact costRight_closed (k:=k) (l:=l) hw hg a dual y hy hl ht v

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Grid Ledger Calls
section

/-! # The two call estimates in (7.1) and one fixed error exponent for every compiled call -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseGrid
open PulseSlot PaddedPhysical HaarDynamics HaarFinalParam HaarTail
open scoped Classical Real
variable {K k l g r L c D τ R : ℕ} {a A C : ℝ}

open Finset
variable {m b : ℕ}

theorem range_weight (hb : m*b^2 ≤ K*(R:ℕ)) :
    (∑ _ : Fin m, b^2) ≤ K*R := by
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hb

theorem real_alphabet (hD : 1 ≤ D) (hb : D*b ≤ max D K * R) :
    (b:ℝ) ≤ max 1 ((K:ℝ)/D) * R := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hx : (D:ℝ) * b ≤ max (D:ℝ) K * R := by exact_mod_cast hb
  rw [← show (D:ℝ)/D = 1 from div_self hd.ne',max_div_div_right hd.le,div_mul_eq_mul_div,
    le_div_iff₀ hd,mul_comm (b:ℝ)]
  exact hx

theorem polynomial_bound (P : Polynomial ℕ) (hL : 1 ≤ L) :
    P.eval L ≤ P.eval 1 * L^P.natDegree := by
  rw [P.eval_eq_sum_range L,P.eval_eq_sum_range 1,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [one_pow,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (Nat.le_of_lt_succ (mem_range.mp hi)))

def exponentCost (P : Polynomial ℕ) : ℝ := ((P.eval 1:ℕ):ℝ) + (P.natDegree:ℝ)

theorem polynomial_exponential (P : Polynomial ℕ) (hL : 1 ≤ L) :
    ((P.eval L:ℕ):ℝ) ≤ Real.exp (exponentCost P * L) := by
  have hc : ((P.eval 1:ℕ):ℝ) ≤ Real.exp (((P.eval 1:ℕ):ℝ)*L) := by
    have hi := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (P.eval 1))
      (show 1 ≤ (L:ℝ) by exact_mod_cast hL)
    exact hi.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hp : (L:ℝ)^P.natDegree ≤ Real.exp ((P.natDegree:ℝ)*L) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) _
  refine (Nat.cast_le (α:=ℝ) |>.mpr (polynomial_bound P hL)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,exponentCost,add_mul,Real.exp_add]
  exact mul_le_mul hc hp (by positivity) (Real.exp_pos _).le

def callExponent (A C : ℝ) (P : Polynomial ℕ) := A + (max C 0 + exponentCost P)

theorem callExponent_pos (hA : 0 < A) (C : ℝ) (P : Polynomial ℕ) : 0 < callExponent A C P :=
  add_pos_of_pos_of_nonneg hA (add_nonneg (le_max_right ..)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem call_accuracy (A : ℝ) (P : Polynomial ℕ) (hL : 1 ≤ L)
    (hK : (K:ℝ) ≤ Real.exp (C*L)) (hb : 1 ≤ b)
    (hw : m*b^2 ≤ K*P.eval L) :
    m * Real.exp (-callExponent A C P*L) ≤ Real.exp (-A*L) := by
  have hm := (Nat.le_mul_of_pos_right m (show 0 < b^2 from pow_pos hb _)).trans hw
  have hm' : (m:ℝ) ≤ Real.exp ((max C 0+exponentCost P)*L) := by
    refine (Nat.cast_le (α:=ℝ) |>.mpr hm).trans ?_
    rw [Nat.cast_mul,add_mul,Real.exp_add]
    exact mul_le_mul (hK.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))))
      (polynomial_exponential P hL) (Nat.cast_nonneg _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,callExponent]
  congr 1
  ring

theorem compiled_calls {I α : Type*} {N n : ℕ} (A : ℝ) (P : Polynomial ℕ)
    (hL : 1 ≤ L) (hK : (K:ℝ) ≤ Real.exp (C*L)) (hb : 1 ≤ b)
    (U : α → Model.Circuit N) (a : List α) (v : List α → I → Fin n → Model.Space N)
    (hw : a.length*b^2 ≤ K*P.eval L)
    (h : ∀ as j, CircuitBound (U j) (v as) (v (j::as)) (Real.exp (-callExponent A C P*L))) :
    CircuitBound (chain U a) (v []) (v a) (Real.exp (-A*L)) := by
  have hs := chain_error U a v h
  exact ⟨hs.1,hs.2.trans (call_accuracy A P hL hK hb hw)⟩

end FourierSchur.PulseGrid

end
end

-- Digital Pulse Edge Tail
section

/-! # All prior guarded blocks preserve the exact one-group matrix tails -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact Model BitCircuit Arithmetic
open HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail PulseCoordinate FockUnitary
open Control (place flat)
open GridFlagAux (turn)
open PulseGrid (cube average)
open MeasureTheory hiding average
open Finset Tableaux
open scoped Classical Matrix
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
variable {k l K N b g r q κ τ m n : ℕ} {δ t : ℝ}
variable {hr : 2*r ≤ b} {hb : 2 ≤ b} {h : totalWidth K r b κ τ ≤ N} {U : Circuit N}

attribute [local instance 9000] HaarPulse.Pulse.realNormed

def rowBound (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t δ : ℝ) (v : W k l g r) :=
  ‖v‖ * δ + 2 * ∑ a : Fin g, ‖lost k l hr p q j t a v‖

theorem row_nonneg (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t : ℝ) (hδ : 0 ≤ δ) (v : W k l g r) :
    0 ≤ rowBound k l hr p q j t δ v := by
  unfold rowBound
  positivity

theorem row_prefix [NeZero r] (hg : ∃ i : ℕ, g = 2^i)
    (hk : k ≤ K) (hl : l ≤ K) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hr hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ)
    (a : Fin g) (as : List (Fin g)) (v : W k l g r) :
    let op := chosen r hg dual y
    let T := guardedBlock k l op b t
    (PulseCompact.groupCost hr hb hw U hg a dual y hk hl t (groupProduct T as v))^2 ≤
      (rowBound k l hr op q (frac κ τ) t δ v)^2 := by
  intro op T
  refine (groupCost_closed (k:=k) (l:=l) hu hg a dual y hk hl ht (groupProduct T as v)).trans ?_
  rw [LinearIsometryEquiv.norm_map,lost_prefix (k:=k) (l:=l) hr op q (frac κ τ) t a as v]
  have he (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      x^2*y^2 + 4*z^2 ≤ (x*y+2*z)^2 := by nlinarith [mul_nonneg (mul_nonneg hx hy) hz]
  refine (he _ _ _ (norm_nonneg v) hδ (norm_nonneg (lost k l hr op q (frac κ τ) t a v))).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun a => ‖lost k l hr op q (frac κ τ) t a v‖)
      (fun a _ => norm_nonneg (lost k l hr op q (frac κ τ) t a v)) (Finset.mem_univ a)) (by norm_num))

def totalBound (k l : ℕ) (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t δ : ℝ) (v : W k l g r) :=
  g * rowBound k l hr p q j t δ v + 2 * ‖overflow k l p b v‖

theorem total_good (hr : 2*r ≤ b) (p : Pulse g r) (q j : ℕ)
    (t δ : ℝ) (v : W k l g r) (hv : Admissible k l hr p q j t v) :
    totalBound k l hr p q j t δ v = ‖v‖ * (g*δ) := by
  obtain ⟨hv,hs⟩ := (admissible_iff (k:=k) (l:=l) hr p q j t v).mp hv
  have hz (a : Fin g) : ‖lost k l hr p q j t a v‖ = 0 :=
    (norm_eq_zero (E:=Waves (States k l g r) g r)).mpr (hs a)
  simp only [totalBound,rowBound,hv,hz,norm_zero,sum_const_zero]
  ring

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Loop
section

/-! # The entire group scan in the physical basis, with the inverse letter gates -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

theorem dense_table (hg : g = 2^p) (hrg : r = 2^w) (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hr hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := inBasisCells κ k l op
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ bundlePrice K k l p w b κ τ U.length ∧
        ∀ v : W k l g r, ‖defect V e (f v) (f (groupedPulse k l op b t v))‖ ≤
          g * rowBound k l hr op q (frac κ τ) t δ v := by
  intro op f
  let _ : NeZero r := ⟨by rw [hrg]; positivity⟩
  have hg' : ∃ i : ℕ, g = 2^i := ⟨p,hg⟩
  let T := guardedBlock k l op b t
  let D := fun j as v => groupCost hr hb hw U hg' j dual y hk hl t (groupProduct T as v)
  have H : executes.{0} f (fun v => groupedPulse k l op b t v) D g
      (bundlePrice K k l p w b κ τ U.length) := by
    subst g r
    exact dense_run.{0} (w:=w) (p:=p) hk hl hr hb hw U hg' dual y t
  exact executes.pointwise H (rowBound k l hr op q (frac κ τ) t δ)
    (row_nonneg (k:=k) (l:=l) hr op q (frac κ τ) t hδ)
    (row_prefix hg' hk hl hr hb hw U hu dual y ht hδ)

theorem physical_table (hg : g = 2^p) (hr : r = 2^w)
    (hk : k ≤ K) (hl : l ≤ K) (hrb : 2*r ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (hu : CellWorks hrb hb hw U g q δ)
    (dual : Bool) (y : PulseChoice) (ht : |t| ≤ 1) (hδ : 0 ≤ δ) :
    let op := chosen (g:=g) r ⟨p,hg⟩ dual y
    let f := initialGrid κ k l g r y.2.2.1
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ C : Circuit M,
      C.length ≤ 2*letterCharge k l p y + bundlePrice K k l p w b κ τ U.length ∧
        ∀ v : W k l g r, ‖defect C e (f v) (f ((op.groupH k l).U t v))‖ ≤
          totalBound k l hrb op q (frac κ τ) t δ v := by
  intro op f
  obtain ⟨M,e,V,hV,hv⟩ :=
    dense_table hg hr hk hl hrb hb hw U hu dual y ht hδ
  let B := letterStep k l κ hg hr y
  refine ⟨M,e,wrap e B V,?_,?_⟩
  · rw [wrap_length,show B.length = _ from letterStep_charge k l κ hg hr y]
    exact Nat.add_le_add_left hV _
  · intro v
    exact (grid_step hg hr dual y t b e V v).trans
      (add_le_add (hv v) le_rfl)

theorem reverse_defect {n : ℕ} (e : n ≤ M) (C : Circuit M) (x y : Space n) :
    ‖defect (dagger C) e y x‖ = ‖defect C e x y‖ := by
  rw [defect,defect,run_dagger,← LinearIsometryEquiv.norm_map (run C),map_sub,
    LinearIsometryEquiv.apply_symm_apply,norm_sub_rev]

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Scan
section

/-!
# The dense physical scan, with both circuit directions

The bound holds for every amplitude, including nonzero projected length
and matrix failure components. The one time word feeds every group.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open Arithmetic (work digits)

theorem scan {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      k ≤ K → l ≤ K → 2 ≤ b → 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ v : W k l g r,
          let x := f v
          let z := f ((op.groupH k l).U t v)
          let ε := totalBound k l hrb op q j t (Real.exp (-A*L)) v
          ‖defect C e x z‖ ≤ ε ∧ ‖defect (dagger C) e z x‖ ≤ ε := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := clock_circuit hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hrb hr hk hl hb hq hL hL' he hq' dual y t ht op d j f P
  have hr' : 0 < r := by rw [hr]; positivity
  obtain ⟨N,hw,U,hU,hu⟩ := H K g r b q L hrb hb hr' hq hL hL' he hq'
  obtain ⟨M,e,V,hV,hv⟩ := physical_table hg hr hk hl hrb hb hw U hu dual y ht (Real.exp_pos _).le
  refine ⟨M,e,V,hV.trans ?_,dagger_cost V,?_⟩
  · rw [hg]
    exact schedule_charge K k l p w b q d y P (by rw [← hr]; exact hU)
  · intro v x z ε
    have hf : ‖defect V e x z‖ ≤ ε := by
      have hs := hv v
      rw [frac,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hs
      exact hs
    exact ⟨hf,(reverse_defect e V x z).trans_le hf⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Reference
section

/-!
# Algorithm 7.2, both directions and arbitrary external reference

All nonzero projected group amplitudes use the true matrix test.
The amplitude family need not be normalized. The same list is used
before and after adjoining an arbitrary reference index.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open Arithmetic (work digits)

universe u

theorem compare_reference {I : Type u} {D v : I → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hv : Summable (fun i => (v i)^2))
    (hd : ∀ i, 0 ≤ D i ∧ D i ≤ v i * ε) :
    Summable (fun i => (D i)^2) ∧
      √(∑' i, (D i)^2) ≤ √(∑' i, (v i)^2) * ε := by
  have hs := hv.mul_left (ε^2)
  have he (i : I) : (D i)^2 ≤ ε^2 * (v i)^2 :=
    (pow_le_pow_left₀ (hd i).1 (hd i).2 2).trans_eq (by ring)
  have hh := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) he hs
  refine ⟨hh,?_⟩
  have ht := Real.sqrt_le_sqrt (hh.tsum_le_tsum he hs)
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hε,mul_comm] at ht
  exact ht

theorem coordinate_pulse {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      k ≤ K → l ≤ K → 2 ≤ b → 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Admissible k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by
  obtain ⟨F,B,s,E,hF,hB,H⟩ := scan hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hrb hr hk hl hb hq hL hL' he hq' dual y t ht op d j f P
  obtain ⟨M,e,C,hC,hC',hstep⟩ := H K k l g r p w b q L hg hrb hr hk hl hb hq hL hL' he hq' dual y t ht
  refine ⟨M,e,C,hC,hC',?_⟩
  intro I v hv ha x z η ef er
  have hf (i : I) : ‖defect C e (x i) (z i)‖ ≤ ‖v i‖ * (g*Real.exp (-A*L)) :=
    (hstep (v i)).1.trans_eq (total_good (k:=k) (l:=l) hrb op q j t _ (v i) (ha i))
  have hi (i : I) : ‖defect (dagger C) e (z i) (x i)‖ ≤ ‖v i‖ * (g*Real.exp (-A*L)) :=
    (reverse_defect e C (x i) (z i)).trans_le (hf i)
  exact ⟨compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖defect C e (x i) (z i)‖)
      (by positivity) hv (fun i => ⟨norm_nonneg _,hf i⟩),
    compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖defect (dagger C) e (z i) (x i)‖)
      (by positivity) hv (fun i => ⟨norm_nonneg _,hi i⟩)⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge All
section

/-!
# Algorithm 7.2 on all occupied words and their actual coordinate amplitudes

The same physical gate list, including the letter basis change and
its inverse, handles all square-summable reference families. There is
no smallness assumption on the unscaled coordinate matrix. The charge
includes the two length comparisons and the matrix uncomputation.
-/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact PulseGrid PulseSlot HaarDynamics HaarPulse PulseCoordinate HaarTail HaarPulse.Pulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r p w b q N κ τ M : ℕ} {t δ : ℝ}

open Arithmetic (work digits)
universe u

theorem algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      k ≤ K → l ≤ K → 2 ≤ b → 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        C.length ≤ overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Promise k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by

  obtain ⟨F,B,s,E,hF,hB,H⟩ := coordinate_pulse.{u} hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hrb hr hk hl hb hq hL hL' he hq' dual y t ht op d j f P
  obtain ⟨M,e,C,hC,hC',hstep⟩ := H K k l g r p w b q L hg hrb hr hk hl hb hq hL hL' he hq' dual y t ht
  refine ⟨M,e,C,hC,hC',?_⟩
  intro I v hv ha
  exact hstep I v hv (fun i => (promise_iff (k:=k) (l:=l) hrb op q j t (v i)).mp (ha i))

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Schedule Field TM
section

/-! # From the binary command index to the header gates -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Field
open Model Computability EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open GridPrinter (fadd)
open HaarDynamics
variable {n m τ : ℕ → ℕ} {q : ℕ → PulseChoice}

theorem fast_N (ht : Fast τ) (hm : Fast m) : Fast (fun z => N (τ z) (m z)) := by
  have he : (fun z => N (τ z) (m z)) = fun z => τ z+6+m z := by
    funext z
    change 1+(1+(1+(1+(τ z+2))))+m z = _
    omega
  rw [he]
  exact fadd (fadd ht (fast_const 6)) hm

theorem write_uniform {b : ℕ → Bool} {i : ∀ z, Fin (n z)} (hn : Fast n) (hb : Fast b)
    (hi : Fast (fun z => (i z).val)) :
    Generation.Uniform parameters n (fun z => write (i z) (b z)) :=
  guard_uniform hb hn (SmallUniform.uniform_not hn hi)

theorem uniform (dual : Bool) (ht : Fast τ) (hm : Fast m) (hq : Fast q) :
    Generation.Uniform parameters (fun z => N (τ z) (m z))
      (fun z => stage (τ z) (m z) dual (q z)) := by
  have hn := fast_N ht hm
  have h₀ : Fast (fun z => (a₀ (τ z) (m z)).val) := fast_const 0
  have h₁ : Fast (fun z => (a₁ (τ z) (m z)).val) := fast_const 1
  have h₂ : Fast (fun z => (a₂ (τ z) (m z)).val) := fast_const 2
  have h₃ : Fast (fun z => (a₃ (τ z) (m z)).val) := fast_const 3
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append
    (TMAdjoint.uniform_append (write_uniform hn hq.fst h₀)
      (write_uniform hn (fast_const dual) h₁)) (write_uniform hn hq.snd.fst h₂))
    (write_uniform hn hq.snd.snd.snd h₃)

end FourierSchur.OriginalAlphabet.PulseAddress.Field

namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open Model Computability EffectiveLibraryBits EffectiveLibraryTime
open GridPrinter (fmul)
open PulseGrid (clockDepth quality)
open PaddedPhysical (countPower)
open PulseSlot (Signals)
open ShearGatesWords (Block)
open SmallEraseTM (parameters)

def τ (A a : ℝ) (z : ℕ) := clockDepth a (quality ((accuracy A a+1)+1) a countPower)
  (L z) countPower

theorem τ_fast (A a : ℝ) : Fast (τ A a) := by
  have he : τ A a = fun z => slope A a * L z := funext fun _ => clock_eq _ _ _
  rw [he]
  exact fmul (fast_const _) L_fast

def cells (A a : ℝ) (z : ℕ) :=
  BitCircuit.width (Block (r z) (κ A a z) × Block (r z) (κ A a z))

theorem cells_fast (A a : ℝ) : Fast (cells A a) := by
  have he : cells A a = fun z => 4*((r z*r z)*κ A a z) := by
    funext z
    have h := PulseGrid.signal_width (r z) (κ A a z) (τ A a z)
    change 1+(1+(1+(1+(τ A a z+2)))) + cells A a z = _ at h
    rw [sq] at h
    omega
  rw [he]
  exact fmul (fast_const 4) (fmul (fmul r_fast r_fast) (κ_fast A a))

def headerWidth (A a : ℝ) (z : ℕ) := BitCircuit.width (Signals (r z) (κ A a z) (τ A a z))
def headerGates (A a : ℝ) (dual : Bool) (z : ℕ) : Circuit (headerWidth A a z) :=
  Field.stage (τ A a z) (cells A a z) dual (which z)

theorem header_uniform (A a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (headerWidth A a) (headerGates A a dual) :=
  Field.uniform dual (τ_fast A a) (cells_fast A a) which_fast

theorem erase_uniform (A a : ℝ) (dual : Bool) :
    Generation.Uniform parameters (headerWidth A a) (fun z => dagger (headerGates A a dual z)) :=
  TMAdjoint.uniform_dagger (header_uniform A a dual)

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Original Alphabet Schedule Signals
section

/-! # Actual routed signal input and its coherent erasure

The same printer works for all retained times. The argument v is the
signed digit field already present in the port. Its bits and both
sample blocks are unchanged, including in coherent superpositions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Field
open RoutingRecord Model BitCircuit PulseSlot PulseRoute HaarDynamics PulseCoordinate
open ShearGatesWords (Block)
open NandCompiler (ket join)
variable {p w κ τ : ℕ}

def empty : PulseChoice := (false,false,false,false)

theorem on_row (dual : Bool) (q : PulseChoice) (v : BitVec (τ+2)) (a : Word p)
    (x : Axis (2^p) (2^w) → ZMod (2^κ)) :
    run (stage τ (width (Block (2^w) κ × Block (2^w) κ)) dual q)
      (ket (code (signals a false empty v x))) =
      ket (code (signals a dual q v x)) := by
  have h := fill dual q v (code (signals a dual q v x).2)
  rw [cell_eq,cell_eq] at h
  simp only [signals,empty,GridFlagAux.code_pair] at h ⊢
  exact h

def Prepared (p w κ τ : ℕ) (dual : Bool) (q : PulseChoice)
    (C : Circuit (width (Signals (2^w) κ τ))) : Prop :=
  C.length ≤ 4 ∧ ∀ {I : Type} [Fintype I] (u : I → Word p) (v : I → BitVec (τ+2))
    (x : I → Axis (2^p) (2^w) → ZMod (2^κ)) (c : I → ℂ),
    let ψ := ∑ i, c i • ket (code (signals (u i) false empty (v i) (x i)))
    let φ := ∑ i, c i • ket (code (signals (u i) dual q (v i) (x i)))
    run C ψ = φ ∧ run (dagger C) φ = ψ

theorem coherent (p w κ τ : ℕ) (dual : Bool) (q : PulseChoice) :
    Prepared p w κ τ dual q (stage τ (width (Block (2^w) κ × Block (2^w) κ)) dual q) := by
  refine ⟨cost _ _ _ _,?_⟩
  intro I _ u v x c ψ φ
  let C := stage τ (width (Block (2^w) κ × Block (2^w) κ)) dual q
  have hf : run C ψ = φ := by
    unfold ψ φ
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact congrArg (fun b : Space (width (Signals (2^w) κ τ)) => c i • b)
      (on_row dual q (v i) (u i) (x i))
  exact ⟨hf,by rw [run_dagger,← hf,LinearIsometryEquiv.symm_apply_apply]⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Field

namespace FourierSchur.OriginalAlphabet.PulseAddress.Binary
open RoutingRecord Model PulseSlot PulseRoute HaarDynamics PulseCoordinate
open NandCompiler (ket)
open BitCircuit (code)

def w (z : ℕ) := Moments.groupBits (raw z).2.2.1 (b z)
def p (z : ℕ) := b z - w z

theorem chosen_eq (dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    which z = PulseGrid.traceLabels (L z) dual y (index z) := by
  rw [trace_choice dual y hz]
  simp only [which,address]

theorem headers (A a : ℝ) (dual : Bool) (y : ℝ) {z : ℕ} (hz : index z < total (L z)) :
    Field.Prepared (p z) (w z) (κ A a z) (τ A a z) dual
      (PulseGrid.traceLabels (L z) dual y (index z)) (headerGates A a dual z) := by
  rw [← chosen_eq dual y hz]
  exact Field.coherent (p z) (w z) (κ A a z) (τ A a z) dual (which z)

end FourierSchur.OriginalAlphabet.PulseAddress.Binary

end
end

-- Original Alphabet Schedule Digit
section

/-! # Retained signed-digit weights in the actual pulse-time machine

The seven binary fields are k, l, K, D, L-1, the G.1 pulse index and
the addressed retained-time digit. Both sign-digit calls have weight -1.
The requested time is rescaled by the actual padded dimension divided by D.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Digit
open EffectiveLibraryBits EffectiveLibraryBinary A2TM SmallEraseTM
open PaddedPhysical (countPower repetitions invert)
open Binary (g r index raw)
open Clock (Aux feed)
open PulseSlot.Signed (weights)
open GridPrinter (fmul)

def weight (p j : ℕ) : ℝ :=
  if j < p+1 then (2:ℝ)^min j p / 2^p else -1

theorem signed (p : ℕ) (i : Fin (p+1+2)) : weight p i.val = weights p i := by
  cases i using Fin.addCases (m:=p+1) (n:=2) with
  | left j =>
    rw [weight,weights,Fin.append_left,Fin.val_castAdd,if_pos j.isLt,
      min_eq_left (Nat.le_of_lt_succ j.isLt)]
  | right j =>
    rw [weight,weights,Fin.append_right,Fin.val_natAdd,if_neg (by omega)]

theorem exact_weight {α : Type} [Data α] {p j : α → ℕ} (hp : Small p) (hj : Fast j) :
    Exact (fun x => weight (p x) (j x)) := by
  have ht := SmallUniform.small_of_cap (SmallUniform.min_fast.comp (hj.pair hp.binary))
    hp (fun _ => min_le_right _ _)
  exact Exact.branch (nat_lt.comp (hj.pair (hp.add (Small.const 1)).binary))
    ((Exact.two.pow ht).div (Exact.two.pow hp)) Exact.one.neg

def tag (z j : ℕ) := Nat.pair z j
def base (x : Aux) := x.2.unpair.1
def level (x : Aux) := x.1.val+1
def offset (q : ℕ) := (raw q.unpair.1).2.2.2.2
def bits (A C : ℝ) (x : Aux) := timePrecision (level x) A C
def input (A C : ℝ) (x : Aux) :=
  weight (bits A C x) x.2.unpair.2 * ((g (base x)*r (base x):ℕ):ℝ) /
    (raw (base x)).2.2.2.1
def depth (B a : ℝ) (x : Aux) := slope B a * level x
def pulses (B a : ℝ) (x : Aux) := repetitions (level x) (accuracy B a+1) a

theorem base_fast : Fast base := TMPair.unpair.fst.comp (fast_id (α:=Aux)).snd
theorem level_small : Small level := (Small.of_fast (fast_id (α:=Aux)).fst).add (Small.const 1)
theorem offset_fast : Fast offset := Binary.raw_fast.snd.snd.snd.snd.comp TMPair.unpair.fst
theorem bits_small (A C : ℝ) : Small (bits A C) :=
  (Small.const (2*⌈A+1+(4*C+2)⌉₊)).mul level_small

theorem input_exact (A C : ℝ) : Exact (input A C) := by
  have hg := Binary.g_fast.comp base_fast
  have hr := Binary.r_fast.comp base_fast
  have hd := Binary.raw_fast.snd.snd.snd.fst.comp base_fast
  have hj := TMPair.unpair.snd.comp (fast_id (α:=Aux)).snd
  exact ((exact_weight (bits_small A C) hj).mul
    (RealTM.natural (fmul hg hr))).div (RealTM.natural hd)

theorem depth_small (B a : ℝ) : Small (depth B a) :=
  (Small.const (slope B a)).mul level_small
theorem pulses_fast (B a : ℝ) : Fast (pulses B a) :=
  (fast_rounds B a).comp level_small.binary

theorem depth_ge (B a : ℝ) (q : ℕ) : offset q ≤ depth B a (feed offset q) :=
  by
    have hs : 0 < slope B a := by unfold slope; exact Nat.succ_pos _
    simp only [depth,level,feed]
    exact (Nat.le_succ (offset q)).trans (Nat.le_mul_of_pos_left (offset q+1) hs)

def target (A C B a : ℝ) (dual : Bool) (x : Aux) :=
  duration (level x) (invert dual (input A C x))
    (PaddedTime.scale (input A C x) (pulses B a x)) (index (base x))

theorem target_printable (A C B a : ℝ) (dual : Bool) : Printable (target A C B a dual) := by
  intro p hp
  exact RealTM.actual_printable level_small (fun _ => Nat.succ_pos _)
    (TMPair.unpair.snd.comp base_fast) (fast_const dual) (input_exact A C) (pulses_fast B a) hp

theorem load_input (A C : ℝ) (z : ℕ) (j : Fin (timePrecision (Binary.L z) A C+1+2)) :
    input A C (feed offset (tag z j.val)) =
      weights (timePrecision (Binary.L z) A C) j * ((g z*r z:ℕ):ℝ)/(raw z).2.2.2.1 := by
  simp only [input,bits,level,base,offset,tag,feed,Nat.unpair_pair]
  rw [← signed]
  rfl

end FourierSchur.OriginalAlphabet.PulseAddress.Digit

end
end

-- Original Alphabet Schedule Result
section

/-! # Algorithm 7.1, lines 2 and 8, on a signed retained-time digit

For every input digit and every chronological pulse, a single charged
binary machine prints actual X gates, not a list of real instructions.
It also prints their exact adjoint. Its physical output is a valid clock
word within one ulp of the time of the G.1 evolution. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Digit
open Model SmallEraseTM Clock PaddedPhysical HaarFinalParam
open Binary (L index g r raw)
open PulseSlot.Signed (weights bounded)
open NandCompiler (ket zeros)
open PulseCompact (clock clockWord)

def ticks (B a : ℝ) (q : ℕ) := depth B a (feed offset q)
def width (B a : ℝ) (q : ℕ) := ticks B a q+2

theorem sync (B a : ℝ) (z j : ℕ) : ticks B a (tag z j) = Binary.τ B a z := by
  rw [Binary.τ,clock_eq]
  simp only [ticks,feed,offset,depth,level,tag,Nat.unpair_pair,Binary.L]

def padded (z : ℕ) (x : ℝ) := x*((g z*r z:ℕ):ℝ)/(raw z).2.2.2.1
def time (B a : ℝ) (dual : Bool) (z : ℕ) (y : ℝ) :=
  PulseGrid.traceTimes (L z) dual y (PaddedTime.scale y (Binary.times B a z)) (index z)

theorem target_eq (A C B a : ℝ) (dual : Bool) {z : ℕ} (hz : index z < total (L z))
    (j : Fin (timePrecision (L z) A C+1+2)) :
    target A C B a dual (feed offset (tag z j.val)) =
      time B a dual z (padded z (weights (timePrecision (L z) A C) j)) := by
  rw [time,trace_duration _ _ _ hz,target,load_input]
  simp only [pulses,level,base,tag,offset,feed,Nat.unpair_pair,L,padded,Binary.times]

theorem time_unit (B a : ℝ) (dual : Bool) {z : ℕ} (hl : 240 ≤ L z)
    (hd : 1 ≤ (raw z).2.2.2.1) {x : ℝ} (hx : |x| ≤ 1) :
    |time B a dual z (padded z x)| ≤ 1 := by
  have hs : g z*r z = 2^HaarFinalParam.bits (L z) countPower (raw z).2.2.2.1 := by
    rw [g,r,Moments.group_partition]
    rfl
  have hu := (PaddedTime.fixed_subdivision hl hd hs
    (smallPower ((accuracy B a+1)+1) (a+1))).2 (padded z x) (PaddedTime.rescale hx _ _)
  exact (PulseGrid.traceTimes_bound (A:=(accuracy B a+1)+1) (a:=a+1)
    hl hu.1 dual _ (index z)).trans (duration_range hl countPower).2

def Correct (n : ℕ) (t : ℝ) (Q : Circuit (n+2)) : Prop :=
  n+2 ≤ Q.length ∧ Q.length ≤ 2*(n+2) ∧
  ∃ s : ℝ, |s| ≤ 1 ∧ clock n s = s ∧ |s-t| ≤ ((2:ℝ)^n)⁻¹ ∧
    run Q (ket (zeros (n+2))) = ket (BitCircuit.code (clockWord n s)) ∧
    run (dagger Q) (ket (BitCircuit.code (clockWord n s))) = ket (zeros (n+2))

theorem correct_of_unit {n : ℕ} {t : ℝ} {Q : Circuit (n+2)}
    (hc : Clock.Prepared n t Q) (ht : |t| ≤ 1) : Correct n t Q := by
  obtain ⟨h₁,h₂,s,h₃,h₄,h₅,h₆⟩ := hc
  exact ⟨h₁,h₂,s,h₃,h₄,h₅ ht,h₆⟩

theorem generated (A C B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ q, Circuit (width B a q),
      Generation.Uniform parameters (width B a) Q ∧
      Generation.Uniform parameters (width B a) (fun q => dagger (Q q)) ∧
      ∀ z, 240 ≤ L z → 1 ≤ (raw z).2.2.2.1 → index z < total (L z) →
        ∀ j : Fin (timePrecision (L z) A C+1+2),
          Correct (ticks B a (tag z j.val))
            (time B a dual z (padded z (weights (timePrecision (L z) A C) j)))
            (Q (tag z j.val)) := by
  obtain ⟨Q,hQ,hQ',h⟩ := Clock.generate offset_fast (depth_small B a)
    (target_printable A C B a dual) (depth_ge B a)
  refine ⟨Q,hQ,hQ',fun z hl hd hz j => ?_⟩
  have hh := h (tag z j.val)
  rw [target_eq A C B a dual hz j] at hh
  exact correct_of_unit hh (time_unit B a dual hl hd (bounded _ _))

end FourierSchur.OriginalAlphabet.PulseAddress.Digit

end
end

-- Original Alphabet Schedule Active
section

/-! # Gate generators for the time, routed controls and grid switch of a pulse -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Digit
open Model SmallEraseTM
open Binary (L index g r raw)
open PulseSlot.Signed (weights)

theorem tensor {n : ℕ} {t : ℝ} {Q : Circuit (n+2)} (hc : Correct n t Q) :
    Clock.Acts n t Q := by
  obtain ⟨_,_,s,hs,he,h₁,h₂,h₃⟩ := hc
  refine ⟨s,hs,he,h₁,h₂,h₃,?_⟩
  intro g r b m q p a u hn hz v
  rw [he]
  exact Clock.tensor_bound p a u h₁ hn hz v

def At (A C B a : ℝ) (dual : Bool) (Q : ∀ q, Circuit (width B a q))
    (z : ℕ) (j : Fin (timePrecision (L z) A C+1+2)) : Prop :=
  Clock.Acts (ticks B a (tag z j.val))
    (time B a dual z (padded z (weights (timePrecision (L z) A C) j))) (Q (tag z j.val))

theorem generated_controls (A C B a : ℝ) (d dual : Bool) :
    ∃ Q : ∀ q, Circuit (width B a q),
    Generation.Uniform parameters (width B a) Q ∧
    Generation.Uniform parameters (width B a) (fun q => dagger (Q q)) ∧
    Generation.Uniform parameters (Binary.headerWidth B a) (Binary.headerGates B a dual) ∧
    Generation.Uniform parameters (Binary.headerWidth B a)
      (fun z => dagger (Binary.headerGates B a dual z)) ∧
    Generation.Uniform parameters (Binary.width B a) (Binary.front B a d) ∧
    Generation.Uniform parameters (Binary.width B a) (fun z => dagger (Binary.front B a d z)) ∧
    ∀ z, 240 ≤ L z → 1 ≤ (raw z).2.2.2.1 → index z < total (L z) →
    ∀ j : Fin (timePrecision (L z) A C+1+2),
      ticks B a (tag z j.val) = Binary.τ B a z ∧
      (Q (tag z j.val)).length ≤ 2*(ticks B a (tag z j.val) + 2) ∧
      At A C B a dual Q z j := by
  obtain ⟨Q,hQ,hQ',h⟩ := generated A C B a dual
  refine ⟨Q,hQ,hQ',Binary.header_uniform B a dual,Binary.erase_uniform B a dual,
    Binary.uniform B a d,Binary.inverse_uniform B a d,?_⟩
  intro z hl hd hz j
  have hc := h z hl hd hz j
  exact ⟨sync B a z j.val,hc.2.1,tensor hc⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Digit

end
end

-- Original Alphabet Bank
section

/-! # Printing a full bank of distinct local circuits

Each local request consists of the original binary size and one natural
index. The printer translates every wire to its own consecutive block. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model Model.Generation Control EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (indexed)
open GridPrinter (fadd fmul)
open Hot (bankLayout rows rows_at batch batch_action)
open GridTensorCore (state)
variable {m n : ℕ} {N W : ℕ → ℕ}

def bank (C : Fin n → Circuit m) := batch (rows n m) C (List.finRange n)

theorem run_bank (C : Fin n → Circuit m) (x : Fin n → Space m) :
    run (bank C) (state (rows n m) x) = state (rows n m) (fun i => run (C i) (x i)) := by
  rw [bank,batch_action _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,if_true]

theorem length_bank (C : Fin n → Circuit m) {l u : ℕ}
    (h : ∀ i, l ≤ (C i).length ∧ (C i).length ≤ u) :
    n*l ≤ (bank C).length ∧ (bank C).length ≤ n*u := by
  have hh (t : List (Fin n)) : t.length*l ≤ (batch (rows n m) C t).length ∧
      (batch (rows n m) C t).length ≤ t.length*u := by
    induction t with
    | nil => simp [batch]
    | cons i t ih =>
      rw [show batch (rows n m) C (i::t) = place (bankLayout (rows n m) i) (C i) ++
        batch (rows n m) C t from rfl,List.length_append,place_length,List.length_cons,
        Nat.succ_mul,Nat.succ_mul]
      have := h i
      omega
  simpa only [bank,List.length_finRange] using hh (List.finRange n)

def circuit (N : ℕ → ℕ) (D : ∀ x, ℕ → Circuit (W x)) (x : ℕ) :=
  bank (fun i : Fin (N x) => D x i.val)

def slot (hn : ∀ x, 0 < N x) (x i : ℕ) : Fin (N x) := ⟨i%N x,Nat.mod_lt i (hn x)⟩
def row (hn : ∀ x, 0 < N x) (D : ∀ x, ℕ → Circuit (W x)) (x i : ℕ) :=
  place (bankLayout (rows (N x) (W x)) (slot hn x i)) (D x i)

theorem as_rows (hn : ∀ x, 0 < N x) (D : ∀ x, ℕ → Circuit (W x)) :
    SmallUniform.rows (row hn D) N = circuit N D := by
  funext x
  have hr : (List.finRange (N x)).map Fin.val = List.range (N x) := by
    apply List.ext_getElem <;> simp
  rw [SmallUniform.rows,← hr,List.flatMap_map,circuit,bank,batch]
  apply congrArg (fun f => (List.finRange (N x)).flatMap f)
  funext i
  have he : slot hn x i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact congrArg (fun j => place (bankLayout (rows (N x) (W x)) j) (D x i.val)) he

theorem uniform {D : ∀ x, ℕ → Circuit (W x)} (hn : ∀ x, 0 < N x) (hN : Fast N) (hW : Fast W)
    (hd : Generation.Uniform parameters (fun z => W z.unpair.1) (indexed D))
    (hl : ∀ x (i : Fin (N x)), 0 < (D x i.val).length) :
    Generation.Uniform parameters (fun x => N x*W x) (circuit N D) := by
  have hm := fmul hN hW
  let addr := fun (z j : ℕ) => j + W z.unpair.1 * (z.unpair.2 % N z.unpair.1)
  have ha : Fast (fun t : ℕ × ℕ => addr t.1 t.2) := by
    have h := fast_id (α:=ℕ × ℕ)
    have e := TMPair.unpair.comp h.fst
    exact fadd h.snd (fmul (hW.comp e.fst) (fmod e.snd (hN.comp e.fst)))
  have hh : Generation.Uniform parameters (fun z => N z.unpair.1*W z.unpair.1) (indexed (row hn D)) :=
    Rewire.uniform hd
      (fun z => bankLayout (rows (N z.unpair.1) (W z.unpair.1)) (slot hn z.unpair.1 z.unpair.2))
      id (SmallUniform.binary_k (indexed D)) _
      (hm.comp TMPair.unpair.fst) (fun _ => rfl) addr ha
      (fun z i => (rows_at (slot hn z.unpair.1 z.unpair.2) i).symm)
  rw [← as_rows hn D]
  refine SmallUniform.uniform_range _ hm hN ?_ hh
  intro x
  rw [as_rows hn D]
  have hs := (length_bank (fun i : Fin (N x) => D x i.val) (l:=1)
    (u:=Finset.univ.sup (fun i : Fin (N x) => (D x i.val).length))
    (fun i => ⟨hl x i,Finset.le_sup (f:=fun j => (D x j.val).length) (Finset.mem_univ i)⟩)).1
  simpa only [circuit,mul_one] using hs

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Original Alphabet Outer Request
section

/-! # One binary address for both contraction loops and the retained time digit

Inputs are k, l, K, D, L-1, inner index, signed digit, outer index and
original alphabet size j. No rounded times or parity decisions are supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open EffectiveLibraryBits A2TM SmallEraseTM PaddedPhysical
open Binary (L index raw)
open Digit (level base pulses depth padded)
open Clock (Aux feed)
open PulseSlot.Signed (weights)

def tag (z h u j : ℕ) := Nat.pair (Digit.tag z h) (Nat.pair u j)
def sub (x : Aux) : Aux := (x.1,x.2.unpair.1)
def outer (q : ℕ) := q.unpair.2.unpair.1
def alphabet (q : ℕ) := q.unpair.2.unpair.2
def inner (q : ℕ) := q.unpair.1.unpair.1
def offset (q : ℕ) := Digit.offset q.unpair.1
def ticks (B a : ℝ) (q : ℕ) := depth B a (feed offset q)
def width (B a : ℝ) (q : ℕ) := ticks B a q+2

theorem coordinates (z h u j : ℕ) :
    inner (tag z h u j) = z ∧ outer (tag z h u j) = u ∧ alphabet (tag z h u j) = j := by
  simp only [inner,outer,alphabet,tag,Digit.tag,Nat.unpair_pair,and_self]

theorem sub_fast : Fast sub := by
  have h := fast_id (α:=Aux)
  exact h.fst.pair (TMPair.unpair.fst.comp h.snd)
theorem inner_fast : Fast inner := TMPair.unpair.fst.comp TMPair.unpair.fst
theorem outer_fast : Fast outer := TMPair.unpair.fst.comp TMPair.unpair.snd
theorem alphabet_fast : Fast alphabet := TMPair.unpair.snd.comp TMPair.unpair.snd
theorem offset_fast : Fast offset := Digit.offset_fast.comp TMPair.unpair.fst

theorem sync (B a : ℝ) (z h u j : ℕ) : ticks B a (tag z h u j) = Binary.τ B a z := by
  rw [← Digit.sync B a z h]
  simp only [ticks,Digit.ticks,depth,level,feed,offset,tag,Nat.unpair_pair]

theorem depth_ge (B a : ℝ) (q : ℕ) : offset q ≤ depth B a (feed offset q) := by
  have h := Digit.depth_ge B a q.unpair.1
  simpa only [offset,feed,level,depth] using h

def target (A C R B a : ℝ) (x : Aux) :=
  let y := time (level x) (R+1) (a+1) (Digit.input A C (sub x)) (outer x.2)
  duration (level x) (invert true y) (PaddedTime.scale y (pulses B a x)) (index (base (sub x)))

theorem target_printable (A C R B a : ℝ) : Printable (target A C R B a) := by
  intro p hp
  exact printable Digit.level_small (fun _ => Nat.succ_pos _)
    (TMPair.unpair.snd.comp (Digit.base_fast.comp sub_fast))
    (outer_fast.comp (fast_id (α:=Aux)).snd) ((Digit.input_exact A C).comp sub_fast)
    (Digit.pulses_fast B a) (R+1) (a+1) hp

def atDigit (A C R a : ℝ) (z : ℕ) (h : Fin (timePrecision (L z) A C+1+2)) (u : ℕ) :=
  time (L z) (R+1) (a+1) (padded z (weights (timePrecision (L z) A C) h)) u

theorem target_eq (A C R B a : ℝ) {z : ℕ} (hz : index z < PulseAddress.total (L z))
    (h : Fin (timePrecision (L z) A C+1+2)) (u j : ℕ) :
    target A C R B a (feed offset (tag z h.val u j)) =
      Digit.time B a true z (atDigit A C R a z h u) := by
  have hs : sub (feed offset (tag z h.val u j)) = feed Digit.offset (Digit.tag z h.val) := by
    simp only [sub,feed,offset,tag,Nat.unpair_pair]
  rw [Digit.time,trace_duration _ _ _ hz]
  simp only [target,hs,Digit.load_input,atDigit]
  simp only [pulses,level,base,outer,offset,Digit.offset,tag,Digit.tag,feed,Nat.unpair_pair,L,
    padded,Binary.times]

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Pulse Slot Emitted
section

/-! The full chronological list of clock registers of a retained digit.
The width, signed samples and their uncomputation all refer to one fixed
pair of uniform machines, with the level and pulse index in binary. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5100
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open PaddedPhysical (countPower repetitions schedule)
open PulseGrid (quality clockDepth traceTimes)
open PulseCompact (clockWord clock)
open Signed (weights)
open NandCompiler (ket zeros)
open SmallEraseTM (parameters)
open scoped Classical

def depth (L : ℕ) (B a : ℝ) :=
  clockDepth a (quality ((accuracy B a+1)+1) a countPower) L countPower

def address (k l K D L i j : ℕ) := Digit.tag (Binary.request k l K D (L-1) i) j

def argument (L D : ℕ) (x : ℝ) :=
  x*((2^HaarFinalParam.bits L countPower D:ℕ):ℝ)/D

def target (L : ℕ) (B a : ℝ) (dual : Bool) (y : ℝ) :=
  traceTimes L dual y (PaddedTime.scale y (repetitions L (accuracy B a+1) a))

def Emitted {n : ℕ} (Q : Circuit (n+2)) (τ : ℕ) (sample t : ℝ) : Prop :=
  n = τ ∧ n+2 ≤ Q.length ∧ Q.length ≤ 2*(n+2) ∧
  PulseCompact.Program.Resolution τ sample t ∧
  run Q (ket (zeros (n+2))) = ket (BitCircuit.code (clockWord n sample)) ∧
  run (dagger Q) (ket (BitCircuit.code (clockWord n sample))) = ket (zeros (n+2)) ∧
  Q = Clock.circuit (BitCircuit.code (clockWord n sample))

theorem emitted {n τ : ℕ} {v : ℤ} {t : ℝ} (h : n = τ)
    (hr : |v| ≤ 2^n) (he : |Clock.read n v-t| ≤ ((2:ℝ)^n)⁻¹) :
    ∃ sample, Emitted (n:=n) (Clock.load (n+2) v) τ sample t := by
  subst τ
  obtain ⟨hl,hu⟩ := Clock.length (BitCircuit.code (BitVec.ofInt (n+2) v))
  refine ⟨Clock.read n v,rfl,hl,hu,PulseCompact.Program.resolved
    (Clock.fixed hr).1 (Clock.fixed hr).2 he,?_⟩
  rw [Clock.word]
  exact ⟨(Clock.prepare _).1,(Clock.prepare _).2,rfl⟩

def Bank (A C B a : ℝ) (dual : Bool) (Q : ∀ z, Circuit (Digit.width B a z)) : Prop :=
  ∀ k l K D L : ℕ, 240 ≤ L → 1 ≤ D → ∀ j : Fin (timePrecision L A C+1+2),
  let y := argument L D (weights (timePrecision L A C) j)
  ∃ sample : ℕ → ℝ, ∀ i < (schedule L dual y).length,
    Emitted (n:=Digit.ticks B a (address k l K D L i j.val))
      (Q (address k l K D L i j.val)) (depth L B a) (sample i) (target L B a dual y i)

theorem bank (A C B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ z, Circuit (Digit.width B a z),
      Generation.Uniform parameters (Digit.width B a) Q ∧
      Generation.Uniform parameters (Digit.width B a) (fun z => dagger (Q z)) ∧
      Bank A C B a dual Q := by
  have hn := Digit.depth_small B a
  obtain ⟨v,hv,he⟩ := Clock.machine hn (Digit.target_printable A C B a dual)
  have hQ := Clock.uniform Digit.offset_fast (hn.add (A2TM.Small.const 2)) hv
    (fun z => (Digit.depth_ge B a z).trans (Nat.le_add_right _ _))
  let Q := fun z => Clock.load (Digit.ticks B a z+2) (v (Clock.feed Digit.offset z))
  refine ⟨Q,hQ,TMAdjoint.uniform_dagger hQ,?_⟩
  have H (z : ℕ) (hl : 240 ≤ Binary.L z) (hd : 1 ≤ (Binary.raw z).2.2.2.1)
      (hz : Binary.index z < total (Binary.L z))
      (j : Fin (timePrecision (Binary.L z) A C+1+2)) :
      ∃ s, Emitted (n:=Digit.ticks B a (Digit.tag z j.val)) (Q (Digit.tag z j.val))
        (Binary.τ B a z) s (Digit.time B a dual z (Digit.padded z (weights (timePrecision (Binary.L z) A C) j))) := by
    have hv' := he (Clock.feed Digit.offset (Digit.tag z j.val))
    rw [Digit.target_eq A C B a dual hz j] at hv'
    exact emitted (Digit.sync B a z j.val) hv'.1
      (hv'.2 (Digit.time_unit B a dual hl hd (Signed.bounded _ _)))
  intro k l K D L hL hD j y
  let z := fun i => Binary.request k l K D (L-1) i
  have hr (i) : Binary.raw (z i) = (k,l,K,D,L-1) := (Binary.read ..).1
  have hi (i) : Binary.index (z i) = i := (Binary.read ..).2
  have hl (i) : Binary.L (z i) = L := by
    rw [Binary.L,hr]
    exact Nat.sub_add_cancel (by omega)
  have hd (i) : 1 ≤ (Binary.raw (z i)).2.2.2.1 := by rw [hr]; exact hD
  have he (i) (h : i < (schedule L dual y).length) :
      ∃ s, Emitted (n:=Digit.ticks B a (address k l K D L i j.val))
        (Q (address k l K D L i j.val)) (depth L B a) s (target L B a dual y i) := by
    rw [count] at h
    have H' := H (z i) (by rw [hl]; exact hL) (hd i) (by rw [hl,hi]; exact h)
    rw [hl] at H'
    have H'' := H' j
    have heq : Binary.g (z i)*Binary.r (z i) = 2^HaarFinalParam.bits L countPower D := by
      rw [Binary.g,Binary.r,Moments.group_partition,Binary.b,hl,hr]
    unfold Digit.time Digit.padded Binary.times Binary.τ at H''
    rw [hl,hi,heq,hr] at H''
    exact H''
  choose! sample hs using he
  exact ⟨sample,hs⟩

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Clock
section

/-! # All signed clock words in one consecutive bank

The widths may depend on the problem, but are constant across the
chronological pulse index. The subroutine for each pulse is obtained by
pairing the size with a binary index. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits SmallEraseTM GridTensorCore
open SmallUniform (indexed)
open NandCompiler (ket zeros)
open PulseCompact (clock clockWord)
open Hot (rows)
variable {N W : ℕ → ℕ} {n m : ℕ}

theorem from_indexed (C : ∀ z : ℕ, Circuit (W z.unpair.1)) :
    ∃ D : ∀ x, ℕ → Circuit (W x), indexed D = C := by
  let D := fun x i => cast (congrArg Circuit (congrArg W
    (congrArg Prod.fst (Nat.unpair_pair x i)))) (C (Nat.pair x i))
  refine ⟨D,?_⟩
  funext z
  apply eq_of_heq
  exact (cast_heq _ _).trans (by
    have he : Nat.pair z.unpair.1 z.unpair.2 = z := Nat.pair_unpair z
    have hh {t u : ℕ} (e : t=u) : HEq (C t) (C u) := by subst u; rfl
    exact hh he)

theorem lower {f : ℕ → ℕ → ℝ} (D : ∀ x, ℕ → Circuit (W x+2))
    (h : ∀ z : ℕ, Clock.Prepared (W z.unpair.1) (f z.unpair.1 z.unpair.2) (indexed D z))
    (x i : ℕ) : Clock.Prepared (W x) (f x i) (D x i) := by
  have hh (u : ℕ × ℕ) : Clock.Prepared (W u.1) (f u.1 u.2) (D u.1 u.2) := by
    have hp := h (Nat.pair u.1 u.2)
    exact (congrArg (fun t : ℕ × ℕ => Clock.Prepared (W t.1) (f t.1 t.2) (D t.1 t.2))
      (Nat.unpair_pair u.1 u.2)).mp hp
  exact hh (x,i)

def loaded (n m : ℕ) (s : Fin n → ℝ) :=
  state (rows n (m+2)) (fun i => ket (BitCircuit.code (clockWord m (s i))))

def blank (n m : ℕ) := state (rows n (m+2)) (fun _ => ket (zeros (m+2)))

def Prepared (n m : ℕ) (t : Fin n → ℝ) (C : Circuit (n*(m+2))) : Prop :=
  n*(m+2) ≤ C.length ∧ C.length ≤ n*(2*(m+2)) ∧
  ∃ s : Fin n → ℝ, (∀ i, |s i| ≤ 1 ∧ clock m (s i) = s i ∧
    (|t i| ≤ 1 → |s i-t i| ≤ ((2:ℝ)^m)⁻¹)) ∧
    run C (blank n m) = loaded n m s ∧ run (dagger C) (loaded n m s) = blank n m

theorem prepared {t : Fin n → ℝ} (C : Fin n → Circuit (m+2))
    (h : ∀ i, Clock.Prepared m (t i) (C i)) : Prepared n m t (bank C) := by
  have hc := length_bank C (l:=m+2) (u:=2*(m+2)) (fun i => ⟨(h i).1,(h i).2.1⟩)
  choose s hs he ht hf _ using fun i => (h i).2.2
  have hw : run (bank C) (blank n m) = loaded n m s := by
    rw [blank,run_bank,loaded]
    exact congrArg (state (rows n (m+2))) (funext hf)
  exact ⟨hc.1,hc.2,s,fun i => ⟨hs i,he i,ht i⟩,hw,
    by rw [run_dagger,← hw,LinearIsometryEquiv.symm_apply_apply]⟩

theorem pack {f : ℕ → ℕ → ℝ} (hn : ∀ x, 0 < N x) (hN : Fast N) (hW : Fast W)
    (C : ∀ z : ℕ, Circuit (W z.unpair.1+2))
    (hc : Generation.Uniform parameters _ C)
    (h : ∀ z : ℕ, Clock.Prepared (W z.unpair.1) (f z.unpair.1 z.unpair.2) (C z)) :
    ∃ Q : ∀ x, Circuit (N x*(W x+2)),
      Generation.Uniform parameters _ Q ∧
      Generation.Uniform parameters _ (fun x => dagger (Q x)) ∧
      ∀ x, Prepared (N x) (W x) (fun i => f x i.val) (Q x) := by
  obtain ⟨D,rfl⟩ := from_indexed (W:=fun x => W x+2) C
  have hh := lower D h
  have hu := uniform (D:=D) hn hN (GridPrinter.fadd hW (fast_const 2)) hc
    (fun x i => (Nat.succ_pos _).trans_le (hh x i.val).1)
  exact ⟨_,hu,TMAdjoint.uniform_dagger hu,fun x =>
    prepared (fun i : Fin (N x) => D x i.val) (fun i => hh x i.val)⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Original Alphabet Outer Result
section

/-! # The physical clock and its inverse in the actual contraction sequence -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer
open Model SmallEraseTM PaddedPhysical
open Binary (L index raw g r)
open Digit (padded)
open PulseSlot.Signed (weights bounded)
open HaarFinalParam (duration_range)
variable {z u : ℕ}

theorem at_valid (A C R a : ℝ) (hl : 240 ≤ L z) (hd : 1 ≤ (raw z).2.2.2.1)
    (hu : u < length (L z) (R+1) (a+1)) (h : Fin (timePrecision (L z) A C+1+2)) :
    |atDigit A C R a z h u| ≤ ((g z*r z:ℕ):ℝ)/(raw z).2.2.2.1 := by
  let d := (raw z).2.2.2.1
  have hs : g z*r z = 2^HaarFinalParam.bits (L z) countPower d := by
    rw [g,r,Moments.group_partition]
    rfl
  let y := padded z (weights (timePrecision (L z) A C) h)
  have hy : |y| ≤ ((g z*r z:ℕ):ℝ)/d := PaddedTime.rescale (bounded _ h) _ _
  have hm := sequence_at (R+1) (a+1) y hu
  have hv := (sequence_cost hl hd hs hy (R+1) (a+1)).2 _ (List.mem_of_getElem? hm)
  have hs' : d ≤ g z*r z := by
    rw [hs,HaarFinalParam.bits]
    exact (le_max_left _ _).trans (Nat.le_pow_clog (by decide) _)
  exact hv.trans ((one_le_div (by exact_mod_cast hd : (0:ℝ)<d)).mpr (by exact_mod_cast hs'))

theorem unit (A C R B a : ℝ) (hl : 240 ≤ L z) (hd : 1 ≤ (raw z).2.2.2.1)
    (hu : u < length (L z) (R+1) (a+1)) (h : Fin (timePrecision (L z) A C+1+2)) :
    |Digit.time B a true z (atDigit A C R a z h u)| ≤ 1 := by
  have hs : g z*r z = 2^HaarFinalParam.bits (L z) countPower (raw z).2.2.2.1 := by
    rw [g,r,Moments.group_partition]
    rfl
  have he := (PaddedTime.fixed_subdivision hl hd hs
    (smallPower ((accuracy B a+1)+1) (a+1))).2 _ (at_valid A C R a hl hd hu h)
  exact (PulseGrid.traceTimes_bound (A:=(accuracy B a+1)+1) (a:=a+1)
    hl he.1 true _ (index z)).trans (duration_range hl countPower).2

def At (A C R B a : ℝ) (Q : ∀ q, Circuit (width B a q)) (z : ℕ)
    (h : Fin (timePrecision (L z) A C+1+2)) (u j : ℕ) : Prop :=
  Clock.Acts (ticks B a (tag z h.val u j))
    (Digit.time B a true z (atDigit A C R a z h u)) (Q (tag z h.val u j))

theorem generated (A C R B a : ℝ) :
    ∃ Q : ∀ q, Circuit (width B a q),
    Generation.Uniform parameters (width B a) Q ∧
    Generation.Uniform parameters (width B a) (fun q => dagger (Q q)) ∧
    ∀ z, 240 ≤ L z → 1 ≤ (raw z).2.2.2.1 → index z < PulseAddress.total (L z) →
    ∀ u, u < length (L z) (R+1) (a+1) →
    ∀ (h : Fin (timePrecision (L z) A C+1+2)) (j : ℕ),
      ticks B a (tag z h.val u j) = Binary.τ B a z ∧
      (Q (tag z h.val u j)).length ≤ 2*(ticks B a (tag z h.val u j)+2) ∧
      At A C R B a Q z h u j := by
  obtain ⟨Q,hQ,hQ',ht⟩ := Clock.generate offset_fast (Digit.depth_small B a)
    (target_printable A C R B a) (depth_ge B a)
  refine ⟨Q,hQ,hQ',?_⟩
  intro z hl hd hz u hu h j
  have hc := ht (tag z h.val u j)
  rw [target_eq A C R B a hz h u j] at hc
  exact ⟨sync B a z h.val u j,hc.2.1,Clock.acts hc (unit A C R B a hl hd hu h)⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Outer

end
end

-- Original Alphabet Outer Parity
section

/-! # The parity-conjugation gate list selected by the outer schedule -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Outer.Parity
open Computability EffectiveLibraryBits EffectiveLibraryTime Model Model.Generation
open Threshold.Parity (Input)
open Binary (L raw)
open TMPlaceCore (cat fast_unsigned)
open SmallEraseTM (parameters)
open HaarPair (PairSpace)

def fields (q : ℕ) : Input :=
  ((raw (inner q)).1,(raw (inner q)).2.1,Binary.b (inner q),alphabet q)
def active (q : ℕ) := switch (L (inner q)) (outer q)
def width (q : ℕ) := Threshold.Parity.size (fields q)
def base (q : ℕ) : Circuit (width q) := Threshold.Parity.program (fields q)
def gates := guard active base

theorem fields_fast : Fast fields := by
  have hh := Binary.raw_fast.comp inner_fast
  exact hh.fst.pair (hh.snd.fst.pair ((Binary.b_small.binary.comp inner_fast).pair alphabet_fast))
theorem active_fast : Fast active := fast_switch (Binary.L_fast.comp inner_fast) outer_fast
theorem width_fast : Fast width := Threshold.Parity.fast_size.comp fields_fast

theorem base_uniform : Generation.Uniform parameters width base := by
  let f := fun s => unsigned (Threshold.Parity.key (fields (TMParse.number s))) ++ TMParse.rest s
  have hf : Poly f := cat
    (fast_unsigned.comp (Opening.fast_local.comp (fields_fast.comp TMParse.number_fast))) TMParse.rest_fast
  refine uniform_pullback Threshold.Parity.uniform fields parameters f hf ?_
  intro z p
  unfold f Threshold.Parity.parameters
  rw [SmallEraseTM.query_eq,Retained.Printer.request,TMParse.number_unsigned,TMParse.rest_unsigned]
  rfl

theorem uniform : Generation.Uniform parameters width gates :=
  guard_uniform active_fast width_fast base_uniform

theorem inverse_uniform : Generation.Uniform parameters width (fun z => dagger (gates z)) :=
  TMAdjoint.uniform_dagger uniform

def Realizes (x : Input) (i : Fin 2) (C : Circuit (Threshold.Parity.size x)) : Prop :=
  ∀ {s : ℕ} (e : s = 2^x.2.2.1) (h : x.2.2.2 ≤ s), 1 ≤ x.2.2.1 →
    C.length ≤ parityCost x.1 x.2.2.1 ∧
    ∀ v : PairSpace x.1 x.2.1 s,
      let y := if i = 0 then v else parity x.1 x.2.1 s (inside h) v
      run C (pairEncode x.1 x.2.1 e v.val) = pairEncode x.1 x.2.1 e y.val ∧
      run (dagger C) (pairEncode x.1 x.2.1 e y.val) = pairEncode x.1 x.2.1 e v.val

theorem realize (x : Input) (b : Bool) :
    Realizes x (label b) (if b then Threshold.Parity.program x else []) := by
  rcases x with ⟨k,l,B,j⟩
  intro s e h hb
  obtain ⟨hc,hv⟩ := Threshold.Parity.realization k l e h hb
  cases b
  · exact ⟨Nat.zero_le _,fun _ => ⟨rfl,rfl⟩⟩
  refine ⟨hc,?_⟩
  intro v y
  have hh : run (Threshold.Parity.program (k,l,B,j)) (pairEncode k l e v.val) =
      pairEncode k l e y.val := hv v
  exact ⟨hh,by rw [if_pos rfl,run_dagger,← hh]; exact LinearIsometryEquiv.symm_apply_apply _ _⟩

theorem physical (z h u j : ℕ) :
    Realizes (fields (tag z h u j)) (label (switch (L z) u)) (gates (tag z h u j)) := by
  have he := coordinates z h u j
  have ht : active (tag z h u j) = switch (L z) u := by rw [active,he.1,he.2.1]
  rw [← ht]
  simp only [gates,guard,base]
  exact @realize (fields (tag z h u j)) (active (tag z h u j))

end FourierSchur.OriginalAlphabet.PulseAddress.Outer.Parity

end
end

-- Pulse Slot Write Header
section

/-! Execute the printed gate list on the time field, then set the four
pulse flags. This lemma addresses the entire tape, not a single block. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit Control NandCompiler
open OriginalAlphabet.PulseAddress
open HaarDynamics (PulseChoice)
open PulseCompact (beside beside_length)
variable {m n τ : ℕ}

theorem next {x y : Bits n} (v : Bits m) {C : Circuit n} (hc : run C (ket x) = ket y) :
    run (beside m C) (ket (join v x)) = ket (join v y) := by
  have h := GridFlagAux.place_ket (GridFlagAux.turn (flat m n)) v x y C hc
  rw [GridFlagAux.pack_turn, GridFlagAux.pack_turn] at h
  exact h

theorem first_run {x y : Bits n} (v : Bits m) {C : Circuit n} (hc : run C (ket x) = ket y) :
    run (place (flat n m) C) (ket (join x v)) = ket (join y v) :=
  GridFlagAux.place_ket (flat n m) v x y C hc

theorem leading_zero (m : ℕ) : join (code false) (zeros m) = zeros (1+m) := by
  apply bits_ext
  · intro j
    rw [join_left]
    rfl
  · intro j
    rw [join_right]
    rfl

theorem prepend_false {y : Bits n} {C : Circuit n}
    (h : run C (ket (zeros n)) = ket y) :
    run (beside 1 C) (ket (zeros (1+n))) = ket (join (code false) y) := by
  rw [← leading_zero]
  exact next _ h

def enter (Q : Circuit (τ+2)) : Circuit (width (Header τ)) :=
  beside 1 (beside 1 (beside 1 (beside 1 Q)))

theorem enter_run {Q : Circuit (τ+2)} {v : BitVec (τ+2)}
    (h : run Q (ket (zeros (τ+2))) = ket (code v)) :
    run (enter Q) (ket (zeros (width (Header τ)))) =
    ket (code (false,false,false,false,v)) := by
  simp only [GridFlagAux.code_pair]
  exact prepend_false (prepend_false (prepend_false (prepend_false h)))

def writeHeader (m : ℕ) (dual : Bool) (q : PulseChoice) (Q : Circuit (τ+2)) :=
  place (flat (width (Header τ)) m) (enter Q) ++ Field.stage τ m dual q

theorem header_charge (m : ℕ) (dual : Bool) (q : PulseChoice) (Q : Circuit (τ+2)) :
    (writeHeader m dual q Q).length ≤ Q.length+4 := by
  rw [writeHeader,List.length_append,place_length,enter]
  rw [beside_length,beside_length,beside_length,beside_length]
  exact Nat.add_le_add_left (Field.cost _ _ _ _) _

theorem header_run {Q : Circuit (τ+2)} {v : BitVec (τ+2)}
    (h : run Q (ket (zeros (τ+2))) = ket (code v))
    (x : Bits m) (dual : Bool) (q : PulseChoice) :
    run (writeHeader m dual q Q) (ket (join (zeros (width (Header τ))) x)) =
      ket (join (code (header dual q v)) x) := by
  rw [writeHeader,run_append,first_run x (enter_run h)]
  have hf := Field.fill dual q v x
  rw [Field.cell_eq,Field.cell_eq] at hf
  exact hf

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Request
section

/-! # The full G.1 bank count and physical precision from the size record -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits A2TM SmallEraseTM PaddedPhysical
open Clock (Aux feed)
open GridPrinter.Request (parse key parse_key parse_fast)
open Hot.Actual (pair_nat)
open HaarDynamics (PulseChoice)

theorem stamp_pos (q : Pulse.Tree PulseChoice) (b e : Bool) : 0 < (stamp q b e).length := by
  induction q generalizing b e with
  | letter i => exact Nat.succ_pos _
  | fork q r hq hr =>
    rw [stamp,List.length_append,List.length_append,List.length_append]
    have := hq b e
    omega

theorem marks_pos : 0 < marks.length := by
  have h (t : Terms) (ht : 0 < t.length) : 0 < (marksOf t).length := by
    cases t with
    | nil => simp at ht
    | cons a t =>
      rw [marksOf,List.flatMap_cons,List.length_append]
      exact (stamp_pos a.2 true _).trans_le (Nat.le_add_right _ _)
  have hv := (encode_raw (fun _ => (0:ℂ))).length
  exact h rawTerms (by rw [hv]; decide)

theorem total_pos {L : ℕ} (hl : 0 < L) : 0 < total L := by
  have hi : 0 < iterations L := by unfold iterations; positivity
  have hs : 0 < size (iterations L) := Nat.mul_pos hi marks_pos
  exact Nat.mul_pos (by omega : 0 < 2*L-1) (Nat.add_pos_left hs _)

def input (k l K d L₀ h : ℕ) := Nat.pair (key (k,l,K,d,L₀)) h
def pulse (x i : ℕ) := Nat.pair x.unpair.1 i
def offset (x : ℕ) := (parse x.unpair.1).2.2.2.2
def level (x : ℕ) := offset x+1
def count (x : ℕ) := total (level x)
def ticks (B a : ℝ) (x : ℕ) := slope B a * level x
def width (B a : ℝ) (x : ℕ) := count x*(ticks B a x+2)

theorem time_slot (x i : ℕ) :
    Binary.L (pulse x i) = level x ∧ Binary.index (pulse x i) = i := by
  simp only [Binary.L,Binary.index,Binary.raw,pulse,level,offset,Nat.unpair_pair,and_self]

theorem offset_fast : Fast offset := (parse_fast.comp TMPair.unpair.fst).snd.snd.snd.snd
theorem level_fast : Fast level := GridPrinter.fadd offset_fast (fast_const 1)
theorem count_fast : Fast count := fast_total.comp level_fast
theorem count_pos (x : ℕ) : 0 < count x := total_pos (Nat.succ_pos _)
theorem ticks_fast (B a : ℝ) : Fast (ticks B a) :=
  GridPrinter.fmul (fast_const (slope B a)) level_fast

def plain (q : ℕ) := Digit.tag (pulse q.unpair.1 q.unpair.2) q.unpair.1.unpair.2
theorem plain_fast : Fast plain := by
  have h := TMPair.unpair.comp TMPair.unpair.fst
  exact pair_nat (pair_nat h.fst TMPair.unpair.snd) h.snd

def lifted (f : ℕ → ℕ) (q : Aux) : Aux := (q.1,f q.2)
theorem lifted_fast {f : ℕ → ℕ} (hf : Fast f) : Fast (lifted f) :=
  (fast_id (α:=Aux)).fst.pair (hf.comp (fast_id (α:=Aux)).snd)

theorem direct {M O : ℕ → ℕ} (hm : ∀ x, 0 < M x) (hM : Fast M) (hO : Fast O) {s : Aux → ℝ} (k : ℕ) (hk : 0 < k) (hs : Printable s) :
    ∃ Q : ∀ x, Circuit (M x*(k*(O x+1)+2)),
    Generation.Uniform parameters (fun x => M x*(k*(O x+1)+2)) Q ∧
    Generation.Uniform parameters (fun x => M x*(k*(O x+1)+2)) (fun x => dagger (Q x)) ∧
    ∀ x, Prepared (M x) (k*(O x+1))
      (fun i => s (⟨O x⟩,Nat.pair x i.val)) (Q x) := by
  let L := fun z : ℕ => O z.unpair.1
  have hl : Fast L := hO.comp TMPair.unpair.fst
  let n := fun q : Aux => k * (q.1.val+1)
  have hn : Small n := (Small.const k).mul Digit.level_small
  have he (z : ℕ) : L z ≤ n (feed L z) :=
    (Nat.le_succ (L z)).trans (Nat.le_mul_of_pos_left _ hk)
  obtain ⟨C,hC,_,h⟩ := Clock.generate hl hn hs he
  let t := fun x i => s (⟨O x⟩,Nat.pair x i)
  have ht (z : ℕ) : Clock.Prepared (k*(O z.unpair.1+1)) (t z.unpair.1 z.unpair.2) (C z) := by
    rw [show t z.unpair.1 z.unpair.2 = s (feed L z) by
      simp only [t,Nat.pair_unpair,feed,L]]
    exact h z
  exact pack (f:=t) hm hM (GridPrinter.fmul (fast_const k) (GridPrinter.fadd hO (fast_const 1))) C hC ht

theorem generate {s : Aux → ℝ} (B a : ℝ) (hs : Printable s) :
    ∃ Q : ∀ x, Circuit (width B a x),
    Generation.Uniform parameters (width B a) Q ∧
    Generation.Uniform parameters (width B a) (fun x => dagger (Q x)) ∧
    ∀ x, Prepared (count x) (ticks B a x)
      (fun i => s (⟨offset x⟩,Nat.pair x i.val)) (Q x) := by
  have hh : 0 < slope B a := by unfold slope; exact Nat.succ_pos _
  unfold width ticks level
  exact direct count_pos count_fast offset_fast (slope B a) hh hs

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Pulse Slot Reassociate
section

/-! Reorder entire encoded registers and reassociate without charging a
Boolean reconstruction circuit for each signal. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model NandCompiler Reach
variable {n m t : ℕ} {I : Type}

theorem rotate_bits (x : I → Bits n) (y : I → Bits m) :
    Reach (fun i => ket (join (x i) (y i))) (fun i => ket (join (y i) (x i))) (n+m) := by
  obtain ⟨C,hC,H⟩ := Reach.swap n m
  refine ⟨n+m,le_rfl,by omega,by omega,by omega,C,hC,?_⟩
  intro i
  rw [ReachPad_self]
  exact H _ _

theorem assoc_bits (x : Bits n) (y : Bits m) (z : Bits t) :
    join x (join y z) = leading (n+(m+t)) (join (join x y) z) := by
  apply leading_ext
  · intro i j h
    obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin (m+t) ≃ Fin (n+(m+t))).surjective i
    cases a with
    | inl k =>
      change (left n (m+t) k).val = j.val at h
      have hj : j = left (n+m) t (left n m k) := Fin.ext h.symm
      rw [hj,join_left,join_left]
      exact join_left x _ k
    | inr k =>
      obtain ⟨a,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin t ≃ Fin (m+t)).surjective k
      cases a with
      | inl b =>
        have hj : j = left (n+m) t (right n m b) := Fin.ext h.symm
        rw [hj,join_left,join_right]
        exact (join_right x (join y z) (left m t b)).trans (join_left y z b)
      | inr b =>
        change n+(m+b.val) = j.val at h
        have hj : j = right (n+m) t b := Fin.ext (h.symm.trans (Nat.add_assoc n m b.val).symm)
        rw [hj,join_right]
        exact (join_right x (join y z) (right m t b)).trans (join_right y z b)
  · intro i hi
    omega

theorem regroup (x : I → Bits n) (y : I → Bits m) (z : I → Bits t) :
    Reach (fun i => ket (join (x i) (join (y i) (z i))))
      (fun i => ket (join (join (x i) (y i)) (z i))) 0 := by
  refine ⟨n+(m+t),le_rfl,by omega,by omega,by omega,[],by simp,?_⟩
  intro i
  rw [ReachPad_self,ReachPad_ket]
  exact congrArg ket (assoc_bits _ _ _)

end FourierSchur.PulseSlot.Playback

end
end

-- Original Alphabet Bank Result
section

/-! # Algorithm 7.1, lines 2 and 8, for the entire inner G.1 word

The printer now receives no pulse index. At each fixed retained digit it
prepares all chronological clock cells on one contiguous physical tape.
The reverse printer returns the entire tape to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (Printable parameters)
open NandCompiler (ket zeros)
open Clock (Aux)
open PulseSlot.Signed (weights)
open PaddedPhysical (countPower)

def target (A C B a : ℝ) (dual : Bool) (x : Aux) :=
  Digit.target A C B a dual (lifted plain x)

theorem target_printable (A C B a : ℝ) (dual : Bool) : Printable (target A C B a dual) := by
  have hu := lifted_fast plain_fast
  intro p hp
  exact RealTM.actual_printable (Digit.level_small.comp hu) (fun _ => Nat.succ_pos _)
    (TMPair.unpair.snd.comp (Digit.base_fast.comp hu)) (fast_const dual)
    ((Digit.input_exact A C).comp hu) ((Digit.pulses_fast B a).comp hu) hp

def weight (A C : ℝ) (x : ℕ) := Digit.weight (timePrecision (level x) A C) x.unpair.2
def padded (A C : ℝ) (x : ℕ) := Digit.padded (pulse x 0) (weight A C x)
def time (A C B a : ℝ) (dual : Bool) (x i : ℕ) :=
  Digit.time B a dual (pulse x i) (padded A C x)

theorem weight_le (A C : ℝ) (x : ℕ) : |weight A C x| ≤ 1 := by
  unfold weight Digit.weight
  split
  · rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
  norm_num

theorem input_at (A C : ℝ) (x i : ℕ) :
    Digit.input A C (lifted plain (⟨offset x⟩,Nat.pair x i)) =
      Digit.padded (pulse x i) (weight A C x) := by
  simp only [Digit.input,Digit.bits,Digit.level,Digit.base,Digit.padded,level,weight,
    lifted,plain,Digit.tag,Nat.unpair_pair]

theorem same (A C : ℝ) (x i : ℕ) :
    Digit.padded (pulse x i) (weight A C x) = padded A C x := by
  simp only [padded,Digit.padded,Binary.g,Binary.r,Binary.b,Binary.L,Binary.raw,pulse,
    Nat.unpair_pair]

theorem target_at (A C B a : ℝ) (dual : Bool) (x : ℕ) (i : Fin (count x)) :
    target A C B a dual (⟨offset x⟩,Nat.pair x i.val) = time A C B a dual x i.val := by
  have ht : Binary.index (pulse x i.val) < total (Binary.L (pulse x i.val)) := by
    rw [(time_slot _ _).1,(time_slot _ _).2]
    exact i.isLt
  rw [time,Digit.time,trace_duration _ _ _ ht,target,Digit.target,input_at,same]
  simp only [Digit.level,Digit.pulses,Digit.base,lifted,plain,Digit.tag,
    Binary.times,Binary.L,Binary.raw,pulse,Nat.unpair_pair,offset]

theorem time_bound (A C B a : ℝ) (dual : Bool) {x : ℕ} (hl : 240 ≤ level x)
    (hd : 1 ≤ (Binary.raw (pulse x 0)).2.2.2.1) (i : ℕ) :
    |time A C B a dual x i| ≤ 1 := by
  have he : 1 ≤ (Binary.raw (pulse x i)).2.2.2.1 := by
    simpa only [Binary.raw,pulse,Nat.unpair_pair] using hd
  rw [time,← same A C x i]
  exact Digit.time_unit B a dual ((time_slot x i).1.symm ▸ hl) he (weight_le A C x)

theorem generated (A C B a : ℝ) (dual : Bool) :
    ∃ Q : ∀ x, Circuit (width B a x),
    Generation.Uniform parameters (width B a) Q ∧
    Generation.Uniform parameters (width B a) (fun x => dagger (Q x)) ∧
    ∀ x, Prepared (count x) (ticks B a x)
      (fun i => time A C B a dual x i.val) (Q x) := by
  obtain ⟨Q,hQ,hQ',he⟩ := generate B a (target_printable A C B a dual)
  refine ⟨Q,hQ,hQ',fun x => ?_⟩
  have h := he x
  rw [funext (target_at A C B a dual x)] at h
  exact h

end FourierSchur.OriginalAlphabet.PulseAddress.Bank

end
end

-- Pulse Slot Header Reach
section

/-! Write the actual chronological clock and flags and leave all spectator
bits intact. The active time gates have an explicit slot in this preparation. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model BitCircuit NandCompiler
open HaarDynamics (PulseChoice)
open ShuffleLift (slot slot_ket)
open PulseCompact (clockWord)
variable {n m t τ : ℕ} {I : Type}

theorem write_prefix {Q : Circuit (τ+2)} {v : BitVec (τ+2)}
    (h : run Q (ket (zeros (τ+2))) = ket (code v))
    (x : I → Bits m) (dual : Bool) (q : PulseChoice) :
    Reach (fun i => ket (x i)) (fun i => ket (join (code (header dual q v)) (x i)))
      (m+width (Header τ)+(Q.length+4)) := by
  let n := width (Header τ)
  obtain ⟨C,hC,H⟩ := Reach.swap m n
  have hrot : Reach (fun i => ket (x i)) (fun i => ket (join (zeros n) (x i))) (m+n) := by
    refine ⟨m+n,Nat.le_add_right _ _,by omega,by omega,by omega,C,hC,?_⟩
    intro i
    rw [ReachPad_add,clean_ket]
    exact H _ _
  apply hrot.trans
  refine ⟨n+m,le_rfl,le_rfl,Nat.le_add_right _ _,Nat.le_add_right _ _,writeHeader m dual q Q,header_charge _ _ _ _,?_⟩
  intro i
  rw [ReachPad_self,ReachPad_self]
  exact header_run h _ _ _

theorem prepend_region {x : I → Bits n} {y : I → Bits m} {B : ℕ}
    (h : Reach (fun i => ket (x i)) (fun i => ket (y i)) B) (z : I → Bits t) :
    Reach (fun i => ket (join (z i) (x i))) (fun i => ket (join (z i) (y i))) B := by
  have hh := h.left z
  simp only [slot_ket,GridFlagAux.pack_turn] at hh
  exact hh

theorem feed {Q : Circuit (τ+2)} {v : BitVec (τ+2)}
    (h : run Q (ket (zeros (τ+2))) = ket (code v))
    (hQ : Q.length ≤ 2*(τ+2)) (x : I → Bits m) (y : I → Bits n)
    (dual : Bool) (q : PulseChoice) :
    Reach (fun i => ket (join (x i) (y i)))
      (fun i => ket (join (join (code (header dual q v)) (x i)) (y i)))
      (m+n+width (Header τ)+(2*(τ+2)+4)) := by
  have h₁ := write_prefix h (fun i => join (x i) (y i)) dual q
  have h₂ := regroup (fun _ => code (header dual q v)) x y
  exact (h₁.trans h₂).mono (by omega)

end FourierSchur.PulseSlot.Playback

end
end
