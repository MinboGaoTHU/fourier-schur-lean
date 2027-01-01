import FourierSchur.AlphabetCircuits.BankOuter
import FourierSchur.PulseCircuits.Run
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.SparsePulses.BridgeTrajectory
import FourierSchur.AlphabetCircuits.ScheduleTM
import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.Interactions.LinkPlan
import FourierSchur.QueryCircuits.QueryNarrowBoth
import FourierSchur.SparsePulses.PlaceProgram

-- Pulse Slot Padded Clock
section

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

theorem adjust (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool) (A : ℝ) (hw : dataSize k l d ≤ M)
    (u : Bits (timePrecision L A (a+1)+2)) (v : sector k l s) (x : ℝ)
    (hx : v ≠ 0 → |x| ≤ 1 ∧ Retained.bits (timePrecision L A (a+1)) x = u)
    (z : Space M)
    (hz : ‖z - ReachPad hw (signal k l e (move k l s D dual (value (timePrecision L A (a+1)) u) v))‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L)) :
    ‖z - ReachPad hw (signal k l e (move k l s D dual x v))‖ ≤ ‖v‖ * Real.exp (-A*L) := by
  by_cases hv : v = 0
  · simp [hv,signal,move] at hz ⊢
    exact hz
  obtain ⟨h₁,h₂⟩ := hx hv
  have ht := move_precision hd hL e hs dual A h₁ v
  rw [← h₂,Retained.bits_exact _ h₁] at hz
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad hw (signal k l e (move k l s D dual (digitalTime L A (a+1) x) v))) _).trans ?_
  rw [← map_sub,LinearIsometry.norm_map]
  refine (add_le_add hz ht).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Retained.rounding_charge hL A) (norm_nonneg v)

def cleanBlock (k l D : ℕ) (e : s = 2^d) (dual : Bool) (B : ℕ) (δ : ℝ) : Prop :=
  ∀ y : ℝ, |y| ≤ (s:ℝ)/D →
    ∃ M, ∃ hw : dataSize k l d ≤ M, ∃ U : Circuit M,
      U.length ≤ B ∧ ∀ x : HaarPair.PairSpace k l s, SetZero x → ‖x‖ = 1 →
        ‖defect U hw (pairEncode k l e x.val) (pairEncode k l e
          (QueryPrecision.evolution (blockHamiltonian k l s dual) s y x).val)‖ ≤ δ

def clocked (k l D L : ℕ) (e : s = 2^d) (dual : Bool) (B : ℕ) (A a : ℝ) : Prop :=
  let p := timePrecision L A (a+1)
  ∃ M, ∃ hw : dataSize k l d ≤ M, ∃ U : Circuit (p+2+M),
    U.length ≤ (p+2)*(22*B) ∧
      ∀ {I : Type ι} (x : I → Bits (p+2) → ℝ) (v : I → Bits (p+2) → sector k l s),
        (∀ i u, v i u ≠ 0 → |x i u| ≤ 1 ∧ Retained.bits p (x i u) = u) →
        HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
        let f := signal k l e
        let w := fun i u => move k l s D dual (x i u) (v i u)
        let err := fun i => ‖defect U (Nat.add_le_add_left hw (p+2))
          (input f (v i)) (input f (w i))‖^2
        Summable err ∧ √(∑' i,err i) ≤ Real.exp (-A*L)

theorem clock_block (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool) (hc : Retained.coefficient A (a+1) ≤ L)
    (hb : cleanBlock k l D e dual B (Real.exp (-(A+1+1)*L))) :
    clocked.{ι} k l D L e dual B A a := by
  unfold clocked
  intro p
  have hf (t : ℝ) (ht : |t| ≤ 1) :=
    hb _ (PaddedTime.rescale ht s D)
  obtain ⟨M,hw,U,hU,hu⟩ := fixed_digits (B:=B) (δ:=Real.exp (-(A+1+1)*L)) p
    (signal k l e) (move k l s D dual) (move_zero dual) (move_add dual) (move_norm dual)
    (Real.exp_pos _).le (by
      intro t ht
      obtain ⟨M,hw,U,hU,hu⟩ := hf t ht
      exact ⟨M,hw,U,hU,move_bound e dual t U hw hu⟩)
  refine ⟨M,hw,U,hU,?_⟩
  intro I x v hx hn f w err
  apply coherent_reference f hw U v w (Real.exp_pos _).le hn
  intro i u ψ hψ
  exact adjust hd hL e hs dual A hw u (v i u) (x i u) (hx i u) _
    ((hu u (v i u) ψ hψ).trans
      (mul_le_mul_of_nonneg_left (Retained.bits_charge hL hc) (norm_nonneg _)))

end FourierSchur.PulseSlot.Padded

end
end

-- Pulse Sparse Sample Control
section

/-! # Signed time words and arbitrary coherent retained real times -/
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

open OriginalAlphabet (designCoefficient bill timePrecision)
open OriginalAlphabet.Retained (State coefficient correct digits_linear front)
open OriginalAlphabet.VacuumGrid (rawBits)
open PulseSlot.Signed (signed_controls digits decoded query)
open PulseGrid (call_accuracy range_weight callExponent real_alphabet)
open PulseSlot (scalePoly scaled_price)
variable {j price ω : ℕ} {P : ℝ}

theorem signed (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill (A+1) a)^2 ≤ L)
    (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) (hω : ω+3 ≤ L^2)
    (hf : ∀ y : ℝ, |y| ≤ ((2^p*1:ℕ):ℝ)/D →
      finiteTrajectory.{0} hg hr k l (A+1+1+1+1) (designCoefficient a) price dual y) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (2*ω+4+M),
      V.length ≤ (ω+3)*(22*specificPrice k l L D price a (A+1)) ∧
      query ω k l j D dual hw V (Real.exp (-A*L)) := by
  obtain ⟨M,hw,V,hV,hv⟩ := signed_controls ω dual (Real.exp_pos _).le
    (fun _ ht => specific hg hr hL ha hD he hj hj' dual ht hf)
  refine ⟨M,hw,V,hV,?_⟩
  intro u v ψ hu hψ
  have h₁ := (hv u v ψ hψ).trans (mul_le_mul_of_nonneg_left (PulseSlot.Signed.digits hL hω A) (norm_nonneg v))
  by_cases hz : v = 0
  · simpa only [hz,map_zero] using h₁
  rw [decoded u (hu hz)] at h₁
  exact h₁

theorem retained (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill (A+1+1) a)^2 ≤ L)
    (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hD' : (D:ℝ) ≤ Real.exp (C*L)) (hc : coefficient A C ≤ L)
    (hf : ∀ y : ℝ, |y| ≤ ((2^p*1:ℕ):ℝ)/D →
      finiteTrajectory.{0} hg hr k l (A+1+1+1+1+1) (designCoefficient a) price dual y) :
    let ω := timePrecision L A C
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (ω+2+M),
      V.length ≤ (ω+2)*(22*specificPrice k l L D price a (A+1+1)) ∧
      correct.{ι} k l j D L A C dual hw V ∧
      ∀ (b : Bits (ω+2)) (v : State k l j D) (ψ : Model.Space (ω+2+M)),
        split (front (ω+2) M) ψ b = ReachPad hw (OriginalAlphabet.Retained.data v) →
        ‖split (front (ω+2) M) (Model.run V ψ) b -
          ReachPad hw (OriginalAlphabet.Retained.data
            (OriginalAlphabet.Retained.evolution k l j D dual (OriginalAlphabet.Retained.value ω b) v))‖ ≤
              ‖v‖ * Real.exp (-(A+1)*L) :=
  OriginalAlphabet.Retained.physical.{ι} hj' (hj.trans hj') hL dual hD' hc
    (fun _ ht => specific hg hr hL ha hD he hj hj' dual ht hf)

end FourierSchur.PulseSparseSample

end
end

-- Pulse Sparse Sample Weight
section

/-! # Final time controls, weighted calls and uniform accuracy reserve per call -/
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

open OriginalAlphabet (designCoefficient bill timePrecision)
open OriginalAlphabet.Retained (State coefficient correct digits_linear front)
open OriginalAlphabet.VacuumGrid (rawBits)
open PulseSlot.Signed (signed_controls digits decoded query)
open PulseGrid (call_accuracy range_weight callExponent real_alphabet)
open PulseSlot (scalePoly scaled_price)
variable {j price ω : ℕ} {P : ℝ}

def gateBudget (a A : ℝ) := scalePoly (totalGatePolynomial a A)
def weightBudget (a A : ℝ) := scalePoly (totalWeightPolynomial a A)
def callCount (K L ω : ℕ) (a A : ℝ) := (ω+2)*22*(K*(totalCallPolynomial a A).eval L)

theorem time_charge
    (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hd : 1 ≤ D)
    (hL : 240 ≤ L) (hR : OriginalAlphabet.RationalPair.library.constant ≤ L)
    (ht : 80*(a+1)+1 ≤ L) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hm : price ≤ K*(gatePolynomial a (A+1+1+1)).eval L +
      (K*(callPolynomial a (A+1+1+1)).eval L)*⌈P⌉₊) (hω : ω ≤ L^2) (B : ℝ) :
    let calls := callCount K L ω a A
    let b := 2*L^degree countPower
    (ω+2)*(22*specificPrice k l L D price a A) ≤ K*(gateBudget a A).eval L + calls*⌈P⌉₊ ∧
      (∑ _ : Fin calls, b^2) ≤ K*(weightBudget a A).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      calls * Real.exp (-callExponent B C (weightBudget a A)*L) ≤ Real.exp (-B*L) := by
  intro calls b
  have hp := specific_charge hk hl hK ha hD hL hR ht hm
  have hv := scaled_price _ _ hω hp.1 hp.2.1
  have hb : 1 ≤ b := Nat.succ_le_of_lt (by
    have : 0 < L := by omega
    unfold b
    positivity)
  exact ⟨hv.1,range_weight hv.2,real_alphabet hd hp.2.2,
    call_accuracy B (weightBudget a A) (by omega) hK' hb hv.2⟩

theorem retained_digits (hL : 240 ≤ L) (hc : coefficient A C ≤ L) :
    timePrecision L A C ≤ L^2 := by
  have ht := (digits_linear (by omega : 1 ≤ L) A C).trans (Nat.mul_le_mul_right L hc)
  rw [sq]
  omega

end FourierSchur.PulseSparseSample

end
end

-- Pulse Slot Sparse Retained
section

/-! The retained-time circuit and the full sparse physical charge. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open HaarFinalParam HaarQuadrature
open DigitalPulse SmallCycleControl
open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
universe ι
variable {K k l p L D j : ℕ} {a σ A C : ℝ}

def sparseStart (A C : ℝ) := max (sparseThreshold (growth C) (A+1+1))
  (max (Retained.coefficient A C) RationalPair.library.constant)

theorem sparse_retained (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ sparseStart A C, ∀ (K D : ℕ),
        K < 2^bits L countPower D → 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool,
        let a := growth C
        let p := timePrecision L A C
        let b := capacity 1 L countPower
        let m := PulseSparseSample.callCount K L p a (A+1+1)
        let P := PulseSparseSample.gateBudget a (A+1+1)
        let Q := PulseSparseSample.weightBudget a (A+1+1)
        let price := unitBound b L (A+1+1) C σ F B s E
        ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
          Retained.correct.{ι} k l j D L A C dual hw V ∧
          V.length ≤ K*P.eval L + m*price ∧
          (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
          (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L ∧
          m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  obtain ⟨F,B,s,E,hF,hB,H⟩ := sparse_schedule.{0} hσ (by linarith : 0 < A+1+1+1+1+1) ha
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L ht K D hs hK hD hK' k l j hk hl hj hj' dual a p b m P Q price
  obtain ⟨ht',ht''⟩ := max_le_iff.mp ht
  obtain ⟨hc,hR⟩ := max_le_iff.mp ht''
  obtain ⟨hT,he⟩ := max_le_iff.mp ht'
  have hL := (evolution_bounds _ _ _).mp hT
  have hr := (Moments.sparse_group_size hs.le).symm
  have hg := Moments.group_partition K (bits L countPower D)
  rw [← hr,mul_one] at hg
  let G := sparseUnit L a (A+1+1+1+1+1) σ F B s E
  let n := sparsePrice K L a (A+1+1+1+1+1) G
  obtain ⟨M,hw,V,hV,hv,_⟩ := PulseSparseSample.retained.{ι} (price:=n) (k:=k) (l:=l)
    hg.symm hr hL.1 ha (growth_bound hD) he hj hj' dual hD hc
    (H L hT K D _ hs hK hg.symm hr (growth_bound hD) (growth_bound hK') (hj.trans hj') _
      (coefficient_lower a) k l hk hl dual)
  have hcost := PulseSparseSample.time_charge (A:=A+1+1) (P:=G) (price:=n)
    hk hl hK ha (growth_bound hD) (hj.trans hj') hL.1 hR hL.2.1 hK' le_rfl
    (PulseSparseSample.retained_digits hL.1 hc) A
  exact ⟨M,hw,V,hv,hV.trans hcost.1,hcost.2⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Sparse Both
section

/-! A common gate bound for both size regimes, with the same accuracy exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model BitCircuit PulseCompact
open HaarDynamics PulseCoordinate DigitalPulse.Arithmetic HaarTail HaarPulse HaarPulse.Pulse
open HaarLoops FockUnitary PulseGrid
open PulseSparsePlace (Controls)
open scoped Classical
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open HaarFinalParam HaarQuadrature
open DigitalPulse SmallCycleControl
open PaddedPhysical (countPower)
open OriginalAlphabet OriginalAlphabet.VacuumGrid
universe ι
variable {K k l p L D j : ℕ} {a σ A C : ℝ}

variable {v m b : ℕ}

theorem enlarge_bill {P Q R P' Q' R' : Polynomial ℕ} {z z' : ℕ} {B B' : ℝ}
    (hv : v ≤ K*P.eval L + m*z)
    (hw : (∑ _ : Fin m, b^2) ≤ K*Q.eval L)
    (hb : (b:ℝ) ≤ max 1 ((K:ℝ)/D)*R.eval L)
    (he : m*Real.exp (-B*L) ≤ Real.exp (-A*L))
    (hP : P.eval L ≤ P'.eval L) (hQ : Q.eval L ≤ Q'.eval L) (hR : R.eval L ≤ R'.eval L)
    (hz : z ≤ z') (hB : B ≤ B') :
    v ≤ K*P'.eval L + m*z' ∧
    (∑ _ : Fin m, b^2) ≤ K*Q'.eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*R'.eval L ∧
    m*Real.exp (-B'*L) ≤ Real.exp (-A*L) := by
  refine ⟨hv.trans (Nat.add_le_add (Nat.mul_le_mul_left K hP) (Nat.mul_le_mul_left m hz)),
    hw.trans (Nat.mul_le_mul_left K hQ),hb.trans ?_,le_trans ?_ he⟩
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hR) (le_max_of_le_left zero_le_one)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hB) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

def allSizes (A C : ℝ) := max (finalThreshold A C) (sparseStart A C)

theorem either_regime (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B F' B' : ℝ, ∃ s E s' E' : ℕ, 0 < F ∧ 0 < B ∧ 0 < F' ∧ 0 < B' ∧
    ∃ P Q R : Polynomial ℕ, ∃ A' : ℝ, 0 < A' ∧
      ∀ L ≥ allSizes A C, ∀ (K D : ℕ), 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool,
        let r := Moments.groupSize K (bits L countPower D)
        let p := timePrecision L A C
        let b := capacity r L countPower
        let price := unitBound b L (A+1+1) C σ F B s E + unitBound b L (A+1+1) C σ F' B' s' E'
        ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), ∃ m : ℕ,
          Retained.correct.{ι} k l j D L A C dual hw V ∧
          V.length ≤ K*P.eval L + m*price ∧
          (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
          (b:ℝ) ≤ max 1 ((K:ℝ)/D)*R.eval L ∧
          m*Real.exp (-A'*L) ≤ Real.exp (-A*L) := by
  obtain ⟨F,B,s,E,hF,hB,P,Q,R,A₁,hA₁,H⟩ := retained_interaction.{ι} hσ hA C
  obtain ⟨F',B',s',E',hF',hB',H'⟩ := sparse_retained.{ι} hσ hA C
  let P' := PulseSparseSample.gateBudget (growth C) (A+1+1)
  let Q' := PulseSparseSample.weightBudget (growth C) (A+1+1)
  let R' := PulseSparseSample.alphabetPolynomial
  let A₂ := callExponent A C Q'
  refine ⟨F,B,F',B',s,E,s',E',hF,hB,hF',hB',P+P',Q+Q',R+R',max A₁ A₂,
    hA₁.trans_le (le_max_left _ _),?_⟩
  intro L ht K D hK hD hK' k l j hk hl hj hj' dual r p b price
  obtain ⟨hd,hs⟩ := max_le_iff.mp ht
  rcases le_or_gt (2^bits L countPower D) K with h|h
  · obtain ⟨M,hw,V,hv,_,hh⟩ := H L hd K D hD hK' k l j hk hl hj hj' dual
    obtain ⟨m,hv₁,hv₂,hv₃,hv₄⟩ := hh h
    refine ⟨M,hw,V,m,hv,enlarge_bill (P:=P) (Q:=Q) (R:=R)
      hv₁ hv₂ hv₃ hv₄ ?_ ?_ ?_ (Nat.le_add_right _ _) (le_max_left _ _)⟩ <;>
      rw [Polynomial.eval_add] <;> exact Nat.le_add_right _ _
  · obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := H' L hs K D h hK hD hK' k l j hk hl hj hj' dual
    have hr : r = 1 := Moments.sparse_group_size h.le
    unfold price b
    rw [hr]
    refine ⟨M,hw,V,_,hv,enlarge_bill (P:=P') (Q:=Q') (R:=R')
      hv₁ hv₂ hv₃ hv₄ ?_ ?_ ?_ (Nat.le_add_left _ _) (le_max_right _ _)⟩ <;>
      rw [Polynomial.eval_add] <;> exact Nat.le_add_left _ _

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Substitute Sparse
section

/-! Propagate the substituted tensor implementation through sparse evolution and time control. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

theorem sparse_from_tensor {p : ℕ} (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D) (ht : rowTensor 1 L a A P)
    (dual : Bool) (y : ℝ) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by
  obtain ⟨N,hw,U,hu,_,hU⟩ := pick_tensor.{ι} hg hr ha hA H hD ht
  rw [substitute_price] at hu
  exact sparse_rows.{ι} (P:=P) hs hK hk hl hg hr ha hA H hD hK' hC hD₁ rfl hw U hu
    (hU C hC) dual y hy

theorem retained_small (hA : 0 < A) (ht : sparseStart A C ≤ L)
    (hs : K < 2^bits L countPower D) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : rowTensor 1 L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    let a := growth C
    let p := timePrecision L A C
    let b := capacity 1 L countPower
    let m := PulseSparseSample.callCount K L p a (A+1+1)
    let X := PulseSparseSample.gateBudget a (A+1+1)
    let Q := PulseSparseSample.weightBudget a (A+1+1)
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*X.eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by
  intro a p b m X Q
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  obtain ⟨ht',ht''⟩ := max_le_iff.mp ht
  obtain ⟨hc,hR⟩ := max_le_iff.mp ht''
  obtain ⟨hT,he⟩ := max_le_iff.mp ht'
  have hL := (evolution_bounds _ _ _).mp hT
  have hr := (Moments.sparse_group_size hs.le).symm
  have hg := Moments.group_partition K (bits L countPower D)
  rw [← hr,mul_one] at hg
  let n := sparsePrice K L a (A+1+1+1+1+1) P
  obtain ⟨M,hw,V,hV,hv,_⟩ := PulseSparseSample.retained.{ι} (price:=n) (k:=k) (l:=l)
    hg.symm hr hL.1 ha (growth_bound hD) he hj hj' dual hD hc
    (sparse_from_tensor.{0} hs hK hk hl hg.symm hr ha (by linarith : 0 < A+1+1+1+1+1)
      hL (growth_bound hD) (growth_bound hK') (coefficient_lower a) (hj.trans hj') hu dual)
  have hcost := PulseSparseSample.time_charge (A:=A+1+1) (P:=P) (price:=n)
    hk hl hK ha (growth_bound hD) (hj.trans hj') hL.1 hR hL.2.1 hK' le_rfl
    (PulseSparseSample.retained_digits hL.1 hc) A
  exact ⟨M,hw,V,hv,hV.trans hcost.1,hcost.2⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Substitute Both
section

/-! Propagate the substituted tensor implementation over both size ranges. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

def interactionGates (A C : ℝ) := gatePoly A C + PulseSparseSample.gateBudget (growth C) (A+1+1)
def interactionWeight (A C : ℝ) := weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)
def interactionAlphabet := alphabetPolynomial + PulseSparseSample.alphabetPolynomial
def interactionAccuracy (A C : ℝ) := max (callExponent A C (weightPoly A C))
  (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))
def interactionGroup (K L D : ℕ) := Moments.groupSize K (bits L countPower D)
def interactionBlock (K L D : ℕ) := capacity (interactionGroup K L D) L countPower

theorem interactionAccuracy_pos (hA : 0 < A) (C : ℝ) : 0 < interactionAccuracy A C :=
  (callExponent_pos hA C _).trans_le (le_max_left _ _)

def physicalInteraction (K k l j L D : ℕ) (A C : ℝ) (dual : Bool) (price : ℕ) : Prop :=
  let p := timePrecision L A C
  let b := interactionBlock K L D
  ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), ∃ m : ℕ,
    Retained.correct.{ι} k l j D L A C dual hw V ∧
    V.length ≤ K*(gatePoly A C + PulseSparseSample.gateBudget (growth C) (A+1+1)).eval L + m*price ∧
    (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial + PulseSparseSample.alphabetPolynomial).eval L ∧
    m*Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))*L) ≤ Real.exp (-A*L)

theorem raise_dense {v m b z : ℕ} {B B' : ℝ} {X Y Z X' Y' Z' : Polynomial ℕ}
    (hv : v ≤ K*X.eval L + m*z)
    (hw : (∑ _ : Fin m, b^2) ≤ K*Y.eval L)
    (hb : (b:ℝ) ≤ max 1 ((K:ℝ)/D)*Z.eval L)
    (he : m*Real.exp (-B*L) ≤ Real.exp (-A*L)) :
    v ≤ K*(X+X').eval L + m*z ∧
      (∑ _ : Fin m, b^2) ≤ K*(Y+Y').eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(Z+Z').eval L ∧
      m*Real.exp (-max B B'*L) ≤ Real.exp (-A*L) := by
  refine enlarge_bill hv hw hb he ?_ ?_ ?_ le_rfl (le_max_left _ _) <;>
    rw [Polynomial.eval_add] <;> exact Nat.le_add_right _ _

theorem raise_sparse {v m b z : ℕ} {B B' : ℝ} {X Y Z X' Y' Z' : Polynomial ℕ}
    (hv : v ≤ K*X'.eval L + m*z)
    (hw : (∑ _ : Fin m, b^2) ≤ K*Y'.eval L)
    (hb : (b:ℝ) ≤ max 1 ((K:ℝ)/D)*Z'.eval L)
    (he : m*Real.exp (-B'*L) ≤ Real.exp (-A*L)) :
    v ≤ K*(X+X').eval L + m*z ∧
      (∑ _ : Fin m, b^2) ≤ K*(Y+Y').eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(Z+Z').eval L ∧
      m*Real.exp (-max B B'*L) ≤ Real.exp (-A*L) := by
  refine enlarge_bill hv hw hb he ?_ ?_ ?_ le_rfl (le_max_right _ _) <;>
    rw [Polynomial.eval_add] <;> exact Nat.le_add_left _ _

theorem tensor_interaction (hA : 0 < A) (ht : allSizes A C ≤ L) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : rowTensor (interactionGroup K L D) L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    physicalInteraction.{ι} K k l j L D A C dual ⌈P⌉₊ := by
  obtain ⟨hd,hs⟩ := max_le_iff.mp ht
  unfold physicalInteraction
  intro p b
  rcases le_or_gt (2^bits L countPower D) K with h|h
  · obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := retained_from_tensor.{ι}
      (r:=interactionGroup K L D) (g:=Moments.groupCount K (bits L countPower D)) rfl rfl hA hd h hD hK' hu hk hl hj hj' dual
    exact ⟨M,hw,V,count A C (Moments.groupCount K (bits L countPower D)) L,hv,raise_dense hv₁ hv₂ hv₃ hv₄⟩
  · have hr : interactionGroup K L D = 1 := Moments.sparse_group_size h.le
    rw [hr] at hu
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := retained_small.{ι} hA hs h hK hD hK' hu hk hl hj hj' dual
    unfold b interactionBlock
    rw [hr]
    exact ⟨M,hw,V,PulseSparseSample.callCount K L p (growth C) (A+1+1),hv,raise_sparse hv₁ hv₂ hv₃ hv₄⟩

end FourierSchur.PulseSlot

end
end

-- Pulse Slot Play Substitute Sparse
section

/-! The sparse price includes the whole program and the reference trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

theorem sparse_from_tensor {p : ℕ} (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D) (ht : rowTensor 1 L a A P)
    (dual : Bool) (y : ℝ) (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (sample : ℕ → ℝ) (hsample : ∀ j < (PaddedPhysical.schedule L dual y).length,
       PulseCompact.Program.Resolution (clockDepth a (quality ((A+1)+1) a countPower) L countPower)
         (sample j) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1) a)) j)) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by
  obtain ⟨N,hw,U,hu,hwork,_⟩ := pick_tensor.{ι} hg hr ha hA H hD ht
  rw [substitute_price] at hu
  have hp : 0 < quality ((A+1)+1) a countPower := quality_pos (by linarith) ha
  have hprog : PulseCompact.Program.achieved.{ι} hg hr (capacity_room 1 H.1 countPower)
      (capacity_two H.1 countPower) hw U (quality ((A+1)+1) a countPower) C := PulseCompact.Program.achieve.{ι} hg hr H.1 ha H.2.1 hD hC hp H.2.2.1 hw hwork
  exact sparse_rows.{ι} (P:=P) hs hK hk hl hg hr ha hA H hD hK' hC hD₁ rfl hw U hu
    hprog dual y hy sample hsample

end FourierSchur.PulseSlot.Playback

end
end

-- Digital Pulse Edge Cut
section

/-! # The actual failure field is controlled by the proved trajectory moments -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

theorem length_contraction (op : Pulse g r) (a : Fin g) (b : ℕ)
    (v : States k l g r) : ‖routeFlag k l op b a v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [route_mass (k:=k) (l:=l) op,route_mass (k:=k) (l:=l) op v]
  apply Finset.sum_le_sum
  intro x _
  rw [routeFlag_read]
  split
  · exact le_rfl
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

theorem violation_subset (hr : 0 < r) (hq : 0 < q) (hbd : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (hrb : 2*r ≤ b) (op : Pulse g r) (a : Fin g) (τ : ℕ)
    (ht : |t| ≤ 1) :
    violation hrb op q (frac (2*d) τ) t a ⊆ bad op (q/2) := by
  intro u hu
  by_contra h
  have hz : ‖block op a u‖ ≤ q/2 := le_of_not_gt fun hn => h ⟨a,hn⟩
  have hh := bound_from_grid (n:=1) (τ:=τ) hr hq hbd hm (Fin.castLEEmb hrb) ht
    (Z:=block op a u) (by linarith)
  rw [frac,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hu
  exact not_lt.mpr hh hu

theorem charged_lost (hr : 0 < r) (hq : 0 < q) (hbd : b ≤ 2^d)
    (hm : 256*slack r d ≤ 1) (hrb : 2*r ≤ b) (op : Pulse g r) (a : Fin g) (τ : ℕ)
    (ht : |t| ≤ 1) (v : W k l g r) :
    ‖lost k l hrb op q (frac (2*d) τ) t a v‖ ≤ ‖failed k l op (q/2) v‖ := by
  rw [failed_apply]
  apply Lp.norm_le_norm_of_ae_le
  let T := basisMap k l g r op.momentum
  filter_upwards [lost_ae (k:=k) (l:=l) hrb op q (frac (2*d) τ) t a v,
    cut_ae (bad_measurable op (q/2)) (T v)] with u hu hf
  rw [hu,hf]
  split
  · rename_i hv
    rw [Set.indicator_of_mem (violation_subset hr hq hbd hm hrb op a τ ht hv)]
    exact length_contraction (k:=k) (l:=l) op a 0 (T v u)
  · rw [norm_zero]
    exact norm_nonneg _

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Fourier Bill
section

/-! The four Fourier calls per tensor power and their concrete specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarFinalParam HaarQuadrature
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical OriginalAlphabet OriginalAlphabet.VacuumGrid
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}
variable {k l j : ℕ} {C x : ℝ}

def innerGoal (A : ℝ) := A+1+1+1+1+1

theorem interaction_ready (ht : allSizes A C ≤ L) :
    evolutionReady (growth C) (innerGoal A) L :=
  (alphabet_ready (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).1).1).2).1).2

theorem interaction_from_fourier (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ z : ℝ, fourierAt b L (growth C) (innerGoal A) z →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool, physicalInteraction.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  obtain ⟨B,E,hB,H⟩ := tensor_from_fourier hσ ha hp
  refine ⟨B,E,hB,?_⟩
  intro L ht K D hk hD hK b z hz k l j h₁ h₂ hj hj' dual
  let r := interactionGroup K L D
  let _ : NeZero r := ⟨by unfold r interactionGroup Moments.groupSize; positivity⟩
  have h := H K (Moments.groupCount K (bits L countPower D)) r D L rfl rfl
    (interaction_ready ht) (growth_bound hD) z hz
  exact tensor_interaction.{ι} hA ht hk hD hK h h₁ h₂ hj hj' dual

theorem concrete_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        let z := directFourier b L (growth C) (innerGoal A) F s
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool, physicalInteraction.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  obtain ⟨B,E,hB,H⟩ := interaction_from_fourier.{ι} hσ hA C
  obtain ⟨F,s,hF,H'⟩ := direct_fourier ha hp
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L ht K D hk hD hK b z
  have hL := (interaction_ready ht).1
  let _ : NeZero (interactionGroup K L D) :=
    ⟨by unfold interactionGroup Moments.groupSize; positivity⟩
  exact H L ht K D hk hD hK z
    (H' b L (capacity_two (r:=interactionGroup K L D) hL countPower) (by omega))

end FourierSchur.PulseSlot

end
end

-- Digital Pulse Edge Calibrate
section

/-! # The real-clock table meets the coherent per-group trajectory budget -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

theorem clock_achieve [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D))
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (hl : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : Real.exp (A+1+4*(a+1)) ≤ L)
    (hbd : capacity r L c ≤ 2^d) (hm : 256*slack r d ≤ 1)
    (hw : totalWidth K r (capacity r L c) (2*d) τ ≤ N)
    {U : Circuit N} (hu : CellWorks (capacity_room r hL c) (capacity_two hL c) hw U g
      (repeats L (degree c)) (Real.exp (-(A+1)*L))) :
    achieved.{ι} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C := by
  intro I k l h dual dist x p t hd hh hk hl' hx ht y j u as h₁ h₂ hu'
  have he : 0 < Real.exp (-(A+1)*L) := Real.exp_pos _
  refine apply_schedule (k:=k) (l:=l) (A:=A) (h:=h) hg hr dual dist x p t hL ha hl hD hC
    hd hh hk hl' hx ht y hA (capacity r L c) u as _ he.le (by linarith)
    (PulseCompact.groupCost (capacity_room r hL c) (capacity_two hL c) hw U
      (chosen_count hg) j dual y h₁ h₂ u) ?_
  intro v
  have h₀ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hm' := charged_lost (k:=k) (l:=l) (NeZero.pos r) (repeats_pos h₀ (degree c))
    hbd hm (capacity_room r hL c) (chosen r (chosen_count hg) dual y) j τ hu' v
  rw [cutoff_exact] at hm'
  refine (groupCost_closed (k:=k) (l:=l) hu (chosen_count hg) j dual y h₁ h₂ hu' v).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg (lost k l (capacity_room r hL c)
      (chosen r (chosen_count hg) dual y) (repeats L (degree c)) (frac (2*d) τ) u j v)) hm' 2)
    (by norm_num : (0:ℝ) ≤ 4))

theorem tight_width {A c L : ℝ} (hA : 0 < A) (hc : 3 ≤ c) (hL : 2 ≤ L)
    (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ L) :
    ((work (digits A c L) + ticks (digits A c L) + 3:ℕ):ℝ) ≤ L^c := by
  have hu := precision_upper (by linarith : 0 < A+2) (by linarith : 0 < c) (by linarith : 1 ≤ L)
  have hh : work (digits A c L) + ticks (digits A c L) + 3 ≤ 12*(digits A c L+3) := by
    unfold work ticks; omega
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 12)).trans ?_
  calc
    _ ≤ 2*(L*L) := by linarith [mul_le_mul_of_nonneg_right hL' (by linarith : 0 ≤ L)]
    _ ≤ L*(L*L) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = L^(3:ℝ) := by rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
    _ ≤ L^c := Real.rpow_le_rpow_of_exponent_le (by linarith) hc

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Padded Actual
section

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

def runAt (k l s : ℕ) (dual : Bool) (y : ℝ) (x : sector k l s) : sector k l s :=
  ⟨QueryPrecision.evolution (blockHamiltonian k l s dual) s y x.val,
    SetZero.evolution x.property dual y⟩

theorem normalized (hs : 0 < s) (hD : 1 ≤ D) (dual : Bool) (y : ℝ) (v : sector k l s) :
    move k l s D dual (y*D/s) v = runAt k l s dual y v := by
  have hd : (D:ℝ) ≠ 0 := by positivity
  have hs' : (s:ℝ) ≠ 0 := by positivity
  apply Subtype.ext
  simp only [move,runAt,div_mul_cancel₀ _ hs',mul_div_cancel_right₀ _ hd]

def correct (k l D L : ℕ) (e : s = 2^d) (dual : Bool) (B : ℕ) (A a : ℝ) : Prop :=
  let p := timePrecision L A (a+1)
  ∃ M, ∃ hw : dataSize k l d ≤ M, ∃ U : Circuit (p+2+M),
    U.length ≤ (p+2)*(22*B) ∧
      ∀ {I : Type ι} (y : I → Bits (p+2) → ℝ) (v : I → Bits (p+2) → sector k l s),
        (∀ i u, v i u ≠ 0 → |y i u| ≤ (s:ℝ)/D ∧ Retained.bits p (y i u * D/s) = u) →
        HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
        let f := signal k l e
        let w := fun i u => runAt k l s dual (y i u) (v i u)
        let err := fun i => ‖defect U (Nat.add_le_add_left hw (p+2))
          (input f (v i)) (input f (w i))‖^2
        Summable err ∧ √(∑' i,err i) ≤ Real.exp (-A*L)

theorem to_actual (hD : 1 ≤ D) {e : s = 2^d} {dual : Bool}
    (h : clocked.{ι} k l D L e dual B A a) : correct.{ι} k l D L e dual B A a := by
  obtain ⟨M,hw,U,hU,hu⟩ := h
  have hs : 0 < s := by rw [e]; positivity
  unfold correct
  intro p
  refine ⟨M,hw,U,hU,?_⟩
  intro I y v hy hv
  have hnorm (i : I) (u : Bits (p+2)) (h : v i u ≠ 0) :
      |y i u * D/s| ≤ 1 ∧ Retained.bits p (y i u * D/s) = u := by
    refine ⟨?_,(hy i u h).2⟩
    rw [abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast,div_le_iff₀ (by positivity),one_mul]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < D)).mp (hy i u h).1
  have herr := hu (fun i u => y i u * D/s) v hnorm hv
  simpa only [normalized hs hD] using herr

end FourierSchur.PulseSlot.Padded

end
end

-- Digital Pulse Edge Select
section

/-! # One selected reversible row is shared by both physical layouts -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open HighestWeight (powerMatrix)
open NormedSpace (exp)
open scoped Classical Matrix.Norms.L2Operator ShearGatesPhysical

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

def depth (L : ℕ) (a A : ℝ) :=
  clockDepth a (quality ((A+1)+1) a countPower) L countPower

def blockPrice (r L : ℕ) (a A σ F B : ℝ) (s E : ℕ) := directCharge F B s E
  (capacity r L countPower) σ (rowAccuracy a A) (callFactor a) L

def RealRows [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (a A P : ℝ) : Prop :=
  let t := depth L a A
  let b := capacity r L countPower
  let q := repeats L (degree countPower)
  ∃ N, ∃ hw : totalWidth K r b (2*t) (ticks t) ≤ N, ∃ U : Circuit N,
    (U.length:ℝ) ≤ rowCharge K r b q t P ∧
    CellWorks (capacity_room r hL countPower) (capacity_two hL countPower) hw U g q
      (Real.exp (-rowAccuracy a A*L)) ∧
    ∀ C, 128*(a+1) ≤ C →
      achieved.{ι} hg hr (capacity_room r hL countPower) (capacity_two hL countPower)
        hw U (quality ((A+1)+1) a countPower) C

theorem rows (hσ : Rank.omega < σ) (hA : 0 < A) (ha : (power countPower:ℝ) ≤ a) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ (K D L g r : ℕ) [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
        (hr : r = Moments.groupSize K (bits L countPower D))
        (H : evolutionReady a A L), (D:ℝ) ≤ Real.exp (a*L) →
      RealRows.{ι} hg hr H.1 a A (blockPrice r L a A σ F B s E) := by
  have hA' := rowAccuracy_pos ha hA
  have hc := callFactor_two ha
  have hc' : 3 ≤ callFactor a := by
    have hd : 1 ≤ (degree countPower:ℝ) := by exact_mod_cast
      (show 1 ≤ degree countPower by unfold degree; omega)
    linarith [callFactor_le ha]
  obtain ⟨Z,_,_,_,hz⟩ := coefficient_plan
  obtain ⟨F,B,s,E,hF,hB,h⟩ := direct_accepts hσ hA' (by linarith : 0 < callFactor a)
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K D L g r nr hg hr H hD
  unfold RealRows
  intro t b q
  have hL := H.1
  have h₁ : 1 ≤ (L:ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have h₂ : 2 ≤ (L:ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
  have hroom := capacity_room r hL countPower
  have hb := capacity_two (r:=r) hL countPower
  have hq := repeats_pos h₁ (degree countPower)
  have hbe := capacity_exp hg hr hL ha hD
  obtain ⟨ht,hrt,hbt,hqt,hm,hδ⟩ := fractional hA' hc h₁ H.2.2.2.1 hroom hb hq hbe
    (repeats_le h₁ (callFactor_le ha))
  have hv := h b (work t+ticks t) L hb h₁ hbe (tight_width hA' hc' h₂ H.2.2.2.1)
  have hj := hz r q t (NeZero.pos r) hq hrt hqt
  have hu := relax (timed_clean g (NeZero.pos r) hq ht hb hbt hm hj hv) hδ
  obtain ⟨N,hn,_,U,hU,hstep⟩ := guarded_use K Timed.k _ _ (Real.exp_pos _).le hu
  have hw := cell_gate (d:=t) (K:=K) (g:=g) (q:=q) hroom hb hn U (fun x => (hstep x).1)
  exact ⟨N,hn,U,hU,hw,fun _ hC => clock_achieve.{ι} hg hr hL ha H.2.1 hD hC H.2.2.1 hbt hm hn hw⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Digits
section

/-! # Select the one sign bit and the positive dyadic places used by the retained register. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained
open Model Control PulseGrid PulseCompact
open GridFlagAux (turn)
open ShuffleLift (slot slot_block)
open scoped Classical Real
variable {E : Type} [NormedAddCommGroup E] {p n N B : ℕ} {δ : ℝ}

def printedIndex {p : ℕ} (i : Fin (p+2)) : Fin (p+1+2) := i.castSucc

theorem printed_weight (p : ℕ) (i : Fin (p+2)) :
    PulseSlot.Signed.weights p (printedIndex i) = weight p i := by
  rw [← PulseAddress.Digit.signed]
  change PulseAddress.Digit.weight p i.val = _
  cases i using Fin.addCases (m:=p+1) (n:=1) with
  | left j =>
    rw [PulseAddress.Digit.weight,weight,Fin.append_left,Fin.val_castAdd,if_pos j.isLt,
      min_eq_left (Nat.le_of_lt_succ j.isLt)]
  | right j =>
    rw [PulseAddress.Digit.weight,weight,Fin.append_right,Fin.val_natAdd,if_neg (by omega)]

theorem printed_digits (p : ℕ) (f : E → Space n) (T : ℝ → E → E)
    (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (hδ : 0 ≤ δ)
    (h : ∀ i : Fin (p+2), ∃ M, ∃ hw : n ≤ M, ∃ V : Circuit M,
      V.length ≤ B ∧ ∀ v, ‖defect V hw (f v) (f (T (weight p i) v))‖ ≤ ‖v‖*δ) :
    ∃ M, ∃ hw : n ≤ M, ∃ C : Circuit (p+2+M), C.length ≤ (p+2)*(22*B) ∧
      ∀ (u : Bits (p+2)) (v : E) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (f v) →
      ‖split (front (p+2) M) (run C ψ) u - ReachPad hw (f (T (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by
  obtain ⟨M,hw,V,hV⟩ := common_width (weight p) f T h
  obtain ⟨C,hC,hc⟩ := controlled_list V (fun i => (hV i).1) (List.finRange (p+2))
  rw [List.length_finRange] at hC
  refine ⟨M,hw,C,hC,?_⟩
  intro u v ψ hψ
  have he := selected_error (weight p) T h₀ hadd hn f hw V hδ (fun i => (hV i).2)
    u (List.finRange (p+2)) v
  have hu : angle (weight p) u (List.finRange (p+2)) = value p u := (Fin.sum_univ_def _).symm
  rw [List.length_finRange,hu] at he
  rw [hc,hψ]
  exact he

end FourierSchur.OriginalAlphabet.Retained

end
end

-- Pulse Slot Padded Size
section

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open HaarTail (capacity)
variable {P σ : ℝ}

def ready (a A : ℝ) (L : ℕ) :=
  max (evolutionThreshold a (A+1+1+1)) (Retained.coefficient A (a+1)) ≤ L

def denseCost (K k l g r L D : ℕ) (a A P : ℝ) :=
  blockPrice k l g r L D (pulseLimit K k l g r L countPower D a (A+1+1+1+1+1) 0 0 P 0 0)
    a (A+1+1)

def lightCost (K k l L D : ℕ) (a A P : ℝ) :=
  2*walkPrice k l L D a + sparsePrice K L a (A+1+1+1) P

theorem dense (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (h : rowTensor r L a (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hk' : k ≤ g*r*r) (hl' : l ≤ g*r*r) (dual : Bool) :
    correct.{ι} k l D L (size_eq hg hr) dual (denseCost K k l g r L D a A P) A a := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have he := (evolution_bounds _ _ _).mp h₁
  have hs : ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L) := by
    rw [size_eq hg hr]
    exact (padded_size he.1 ha hD).2.2
  refine to_actual hd (clock_block hd he.1 _ hs dual h₂ ?_)
  intro y hy
  exact finite_block (k:=k) (l:=l) hg hr he.1 ha (by linarith : 0 < A+1+1) hD hk' hl' dual y
    (dense_from_tensor.{0} hg hr ha (by linarith : 0 < A+1+1+1) he hD hd h
      (coefficient_lower a) hk hl dual false y hy)

theorem sparse (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (h : rowTensor 1 L a (A+1+1+1) P) (hk : k ≤ K) (hl : l ≤ K) (dual : Bool) :
    correct.{ι} k l D L (size_eq hg hr) dual (lightCost K k l L D a A P) A a := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have he := (evolution_bounds _ _ _).mp h₁
  have hu : ((2^p*1:ℕ):ℝ) ≤ Real.exp ((a+1)*L) := by
    rw [size_eq hg hr]
    exact (padded_size he.1 ha hD).2.2
  refine to_actual hd (clock_block hd he.1 _ hu dual h₂ ?_)
  intro y hy
  obtain ⟨M,hw,U,hU,hv⟩ := PulseSparseSample.finite_block (k:=k) (l:=l) (a:=a) hg hr he.1 dual y
    (sparse_from_tensor.{0} hs hK hk hl hg hr ha (by linarith : 0 < A+1+1+1) he
      hD hK' (coefficient_lower a) hd h dual y hy)
  refine ⟨M,hw,U,hU,fun x hx hn => (hv x hx hn).trans ?_⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end FourierSchur.PulseSlot.Padded

end
end

-- Digital Pulse Edge Track Entry
section

/-! # Reusing the wire ledger at the larger time precision -/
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

open PulseSlot PulseGrid BitCircuit Arithmetic
variable {K r b q d p k t u m N n : ℕ} {P : ℝ}

theorem time_capacity (d : ℕ) : d ≤ ticks d := by unfold ticks; omega

theorem stage_mono (r b : ℕ) {i j k l : ℕ} (h₁ : i ≤ j) (h₂ : k ≤ l) :
    stageLoad r b (2*i) k (work i) ≤ stageLoad r b (2*j) l (work j) := by
  rw [stageLoad,stageLoad,Arithmetic.loadCost,Arithmetic.loadCost,packet_width,packet_width,
    IntegerGates.width_inputs,IntegerGates.width_inputs]
  unfold budget unit IntegerGates.wordCost work
  gcongr

theorem rowCharge_mono (K r b q d : ℕ) (P : ℝ) :
    rowCharge K r b q d P ≤ PulseSlot.entry K r b q (ticks d) P := by
  unfold rowCharge PulseSlot.entry guardedCost Price
  have h := stage_mono r b (time_capacity d) (le_refl (ticks d))
  gcongr

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Dense
section

/-! # Returning from each real-clock scan to the fixed grid and the prepared vacuum -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

variable {x y : ℝ}

def wideLimit (K k l g r L D : ℕ) (a A P : ℝ) :=
  let t := depth L a A
  let b := capacity r L countPower
  let q := repeats L (degree countPower)
  perPulse K k l g r L countPower D (2*t) (ticks t)
    ⌈rowCharge K r b q t P⌉₊

theorem dense_from_rows (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hD₁ : 1 ≤ D)
    [NeZero r] (hs : RealRows.{ι} hg hr H.1 a A P) (hC : 128*(a+1) ≤ C)
    (hk : k ≤ K) (hl : l ≤ K) (dual grid : Bool) (y : ℝ) (hy : |y| ≤ ((g*r:ℕ):ℝ)/D) :
    finiteTrajectory.{ι} hg hr k l a A C
      (wideLimit K k l g r L D a A P) dual grid y := by
  have hL := H.1
  let A' := quality ((A+1)+1) a countPower
  have hp : 0 < A' := quality_pos (by linarith) ha
  have hex : Real.exp (A'+4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  obtain ⟨N,hw,U,hu,_,hU⟩ := hs
  refine finite_trajectory.{ι} hg hr hL ha H.2.1 hD hC hD₁ dual grid y hy H.2.2.2.2 ?_
  intro h hh p t ht
  obtain ⟨M,e,V,hV,hv⟩ := dense_track.{ι} hg hr hk hl hL ha H.2.1 hD hC hp hex hw U
    (hU C hC) dual grid p t hh ht
  refine ⟨M,e,V,hV.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg h)
    apply Nat.cast_le.mpr
    exact perPulse_mono (Nat.cast_le.mp (hu.trans (Nat.le_ceil _)))
  intro I dist z hd hk' hl' hx op v X
  have Hx := hv dist z hd hk' hl' hx
  exact ⟨Hx.1,Hx.2.trans (track_budget hg hr hL ha hD hh ((A+1)+1))⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Ledger
section

/-! # The same sparse polynomial bound covers the finer signed time word -/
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

open PulseSparseSample
open PulseGrid (quality quality_pos evolutionReady size_parameters exact_repeats clockDepth)
open HaarFinalParam (degree power bits cap)
open PaddedPhysical (countPower smallPower repetitions)
open scoped Real
variable {p k l t u K L T R b q n m D : ℕ} {P a A : ℝ}
set_option maxHeartbeats 2800000

theorem variable_charge
    (hs : K < 2^p) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (h : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : (K:ℝ) ≤ Real.exp (a*L))
    (ht : t ≤ cap L countPower) (hT : T = L^degree countPower)
    (hu' : 2*u ≤ L^2)
    (hq : q = repeats L (degree countPower))
    (hm : m ≤ rowPrice K k t (2*T) u q P)
    (hn : n ≤ rowPrice K l t (2*T) u q P) :
    let calls := K * (callPolynomial a A).eval L
    repetitions L (A+1) a * (K * allPrice p K t T u u m n) ≤
        K*(gatePolynomial a A).eval L + calls*⌈P⌉₊ ∧
      calls*(2*T)^2 ≤ K*(weightPolynomial a A).eval L ∧
      D*(2*T) ≤ max D K*alphabetPolynomial.eval L := by
  intro calls
  have hL := h.1
  have h₀ : 0 < L := by omega
  have hp : p = bits L countPower D := by
    apply Nat.pow_right_injective (by decide : (2:ℕ) ≤ 2)
    change 2^p = 2^bits L countPower D
    rw [← Nat.mul_one (2^p),hg,hr,Moments.group_partition]
  have hp' : p ≤ L^2 := hp.trans_le (size_parameters ha hA h hD hK).1
  rw [exact_repeats] at hq
  subst q T
  let R := envelope countPower (degree countPower) L
  have hR : 1+p+t+(2*L^degree countPower)^2 ≤ R := by
    unfold cap at ht
    unfold R envelope
    omega
  have hT' : L^degree countPower ≤ R := by unfold R envelope; omega
  have hU : 2*u ≤ R := by unfold R envelope; omega
  have h₁ := ports_bound hs hk hl hR hT' (pow_pos h₀ _) hU hm hn
  refine ⟨?_,?_,?_⟩
  · unfold calls
    rw [eval_gate,eval_call]
    exact charge_mul h₁
  · unfold calls
    rw [eval_weight,mul_assoc]
  · rw [eval_alphabet]
    exact Nat.mul_le_mul_right _ (le_max_left D K)

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Block
section

/-! It suffices to run G.1 at the explicitly addressed retained-bit weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

def digitBlocks (k l D p : ℕ) (e : s = 2^d) (dual : Bool) (B : ℕ) (δ : ℝ) : Prop :=
  ∀ j : Fin (p+2), let y := Retained.weight p j * s / D

    ∃ M, ∃ hw : dataSize k l d ≤ M, ∃ U : Circuit M,
      U.length ≤ B ∧ ∀ x : HaarPair.PairSpace k l s, SetZero x → ‖x‖ = 1 →
        ‖defect U hw (pairEncode k l e x.val) (pairEncode k l e
          (QueryPrecision.evolution (blockHamiltonian k l s dual) s y x).val)‖ ≤ δ

theorem clock_printed (hd : 1 ≤ D) (hL : 240 ≤ L) (e : s = 2^d)
    (hs : (s:ℝ) ≤ Real.exp ((a+1)*L)) (dual : Bool) (hc : Retained.coefficient A (a+1) ≤ L)
    (hb : digitBlocks k l D (timePrecision L A (a+1)) e dual B (Real.exp (-(A+1+1)*L))) :
    clocked.{ι} k l D L e dual B A a := by
  unfold clocked
  intro p
  obtain ⟨M,hw,U,hU,hu⟩ := Retained.printed_digits (B:=B) (δ:=Real.exp (-(A+1+1)*L)) p
    (signal k l e) (move k l s D dual) (move_zero dual) (move_add dual) (move_norm dual)
    (Real.exp_pos _).le (by
      intro j
      obtain ⟨M,hw,U,hU,hu⟩ := hb j
      exact ⟨M,hw,U,hU,move_bound e dual (Retained.weight p j) U hw hu⟩)
  refine ⟨M,hw,U,hU,?_⟩
  intro I x v hx hn f w err
  apply coherent_reference f hw U v w (Real.exp_pos _).le hn
  intro i u ψ hψ
  exact adjust hd hL e hs dual A hw u (v i u) (x i u) (hx i u) _
    ((hu u (v i u) ψ hψ).trans
      (mul_le_mul_of_nonneg_left (Retained.bits_charge hL hc) (norm_nonneg _)))

end FourierSchur.PulseSlot.Padded

end
end

-- Pulse Slot Padded Answer
section

/-! Padded words with a retained time register, including the set-zero restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

def charge (K k l g r L D : ℕ) (a A P : ℝ) :=
  if g*r ≤ K then denseCost K k l g r L D a A P else lightCost K k l L D a A P

theorem by_size (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : 0 < K) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    {P : ℝ} (h : rowTensor r L a (A+1+1+1) P)
    (hk : k ≤ min K (g*r*r)) (hl : l ≤ min K (g*r*r)) (dual : Bool) :
    correct.{ι} k l D L (size_eq hg hr) dual (charge K k l g r L D a A P) A a := by
  obtain ⟨hk₀,hk'⟩ := le_min_iff.mp hk
  obtain ⟨hl₀,hl'⟩ := le_min_iff.mp hl
  unfold charge
  split
  · exact dense.{ι} hg hr ha hA ht hd hD h hk₀ hl₀ hk' hl' dual
  · rename_i hn
    have hs := Nat.lt_of_not_ge hn
    rw [size_eq hg hr] at hs
    have hr' := hr.trans (Moments.sparse_group_size hs.le)
    subst hr'
    have hg' := size_eq hg hr
    rw [mul_one] at hg'
    subst hg'
    exact sparse.{ι} hs hK hg hr ha hA ht hd hD hK' h hk₀ hl₀ dual

theorem padded_circuits {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K g r D L : ℕ) (hg : g = Moments.groupCount K (bits L countPower D))
      (hr : r = Moments.groupSize K (bits L countPower D)),
      ready a A L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) → 0 < K → (K:ℝ) ≤ Real.exp (a*L) →
      ∀ (k l : ℕ), k ≤ min K (g*r*r) → l ≤ min K (g*r*r) → ∀ dual : Bool,
      let b := HaarTail.capacity r L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A+1+1+1) F s) E
      correct.{ι} k l D L (size_eq hg hr) dual (charge K k l g r L D a A P) A a := by
  have hp : 0 < A+1+1+1 := by linarith
  obtain ⟨B,E,hB,H⟩ := tensor_from_fourier hσ ha hp
  obtain ⟨F,s,hF,H'⟩ := direct_fourier ha hp
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K g r D L hg hr ht hd hD hK hK' k l hk hl dual b P
  have he := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  have hL := he.1
  let _ : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  exact by_size.{ι} hg hr ha hA ht hd hD hK hK'
    (H K g r D L hg hr he hD _ (H' b L (DigitalPulse.capacity_two hL countPower) (by omega))) hk hl dual

end FourierSchur.PulseSlot.Padded

end
end

-- Digital Pulse Edge Track Port
section

/-! # Stable sparse ports with a coherent long clock and a protected input copy -/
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

open PulseSlot PulseGrid BitCircuit
open PulseSparseSample (rowPrice allPrice)
open PulseRoute (widthN)
open PulseCompact (totalWidth)
open scoped Classical
variable {K r b q d p k t u m N n : ℕ} {P : ℝ}

theorem slot_mono (K d u r b κ κ' τ : ℕ) (h : κ ≤ κ') :
    fullPrice K d u r b κ τ ≤ fullPrice K d u r b κ' τ := by
  simp only [fullPrice,PulseSlot.overhead,PulseSlot.price,enter,port_width,raw_row_width,
    out_width]
  gcongr

theorem real_port (k t : ℕ) (hr : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b (2*u) (ticks u) ≤ N) (U : Circuit N)
    (hU : (U.length:ℝ) ≤ rowCharge K 1 b q u P) :
    ∃ M, ∃ e : rowWidth k (t*K) b 0 (2*u) (ticks u) ≤ M, ∃ V : Circuit M,
      V.length ≤ rowPrice K k t b (ticks u) q P ∧
      faithful (k:=k) (m:=t*K) (w:=0) hr hb hw U e V ∧ noCross e V := by
  obtain ⟨M,e,V,hv,hf,hn⟩ := stable_port k (t*K) hb hw U
  have hceil : U.length ≤ ⌈PulseSlot.entry K 1 b q (ticks u) P⌉₊ :=
    Nat.cast_le (α:=ℝ) |>.mp ((hU.trans (rowCharge_mono _ _ _ _ _ _)).trans (Nat.le_ceil _))
  have hz : 2*u ≤ 2*ticks u := Nat.mul_le_mul_left _ (time_capacity _)
  refine ⟨M,e,V,hv.trans ?_,hf,hn⟩
  unfold PulseSparseSample.rowPrice
  apply Nat.add_le_add (Nat.add_le_add (slot_mono _ _ _ _ _ _ _ _ hz) hceil)
  rw [signal_width,signal_width]
  gcongr

theorem all_mono (p K t T u m n : ℕ) :
    allPrice p K t T u (ticks u) m n ≤ allPrice p K t T (ticks u) (ticks u) m n := by
  have h := time_capacity u
  unfold allPrice PulseSparseSample.stepPrice PulseSparseRotate.perStep PulseSparseBridge.overhead
    PulseSparseBridge.boundaryRate PulseSparseBridge.setupRate PulseSparsePlace.rate
    PulseSparsePlace.localCost PulseSparsePlace.routeRate PulseSparsePlace.packRate
    PulseRoute.rate PulseSparse.poly OriginalAlphabet.VacuumGrid.prepPrice
    GaussianPreparation.realCost MPS.lineCost
  gcongr

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Price
section

/-! # The dense ledger bounds the larger time field at the same polynomial cost -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

set_option maxHeartbeats 2100000
set_option maxRecDepth 6600

def exterior (K k l g r L c D u : ℕ) :=
  perPulse K k l g r L c D (2*u) (ticks u) 0 +
    g*⌈PulseSlot.entry K r (capacity r L c) (repeats L (degree c)) (ticks u) 0⌉₊

theorem exterior_bound (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hd : 2^bits L c D ≤ K)
    (hk : k ≤ K) (hl : l ≤ K) (hL : 240 ≤ L)
    (hB : bits L c D ≤ L^2) (hK : Nat.clog 2 K ≤ L^2) (ht : ticks τ ≤ L^2) :
    exterior K k l g r L c D τ ≤ K*gateAllowance (denseScale c L) := by
  have hκ : 2*τ ≤ L^2 := by unfold ticks at ht; omega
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
  have he : g*⌈PulseSlot.entry K r b (DigitalPulse.repeats L (degree c)) (ticks τ) 0⌉₊ ≤ K*(R*entryAllowance R) := by
    refine (Nat.mul_le_mul_left g (entry_free _ hb hrb ht' (by omega) hR)).trans ?_
    rw [← mul_assoc g,← mul_assoc K]
    exact Nat.mul_le_mul_right _ hv
  have h₃ : g*r^2 ≤ K*R := (Nat.mul_le_mul_left g (Nat.pow_le_pow_left hrb 2)).trans hv
  have hba := basis_bound (p:=p) (κ:=2*τ) hk hl (by unfold p; omega) (by omega) h₃
  have hta : routingPrice K k l L c D b (2*τ) (ticks τ) 0 ≤
      K*(2*sortingAllowance R + R*(100000*shiftAllowance R)) := by
    rw [hP] at hn hN
    exact table_bound (p:=p) (w:=w) hk hl h₀ hb (hW ▸ hrb) hR (by unfold p; omega)
      (by omega) (by omega) (by omega) hN hn
  unfold exterior perPulse
  rw [gateAllowance,mul_add K (_+_) _,mul_add K (2*basisAllowance _) _,mul_left_comm K 2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hba) hta) he

theorem wide_components (hg : g = Moments.groupCount K (bits L countPower D))
    (k l r : ℕ) (a A P : ℝ) :
    let t := depth L a A
    let q := repeats L (degree countPower)
    wideLimit K k l g r L D a A P ≤
      exterior K k l g r L countPower D t + PulseSlot.controlled g q * ⌈P⌉₊ := by
  intro t q
  let b := capacity r L countPower
  refine (perPulse_mono (Nat.ceil_mono (rowCharge_mono K r b q t P))).trans ?_
  rw [pulse_calls hg]
  exact cost_separation g K r b q (ticks t) _ P

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Original
section

/-! # Preparation and removal of the physical vacuum, seed and parity on the original alphabet -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {j : ℕ} {x : ℝ}
set_option maxHeartbeats 3900000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960

def densePrice (K k l g r L D : ℕ) (A C P : ℝ) :=
  restrictedPrice k l g r L D (wideLimit K k l g r L D (growth C) (A+1+1+1) P)
    (growth C) A

theorem original_from_rows [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : originalThreshold A C ≤ L) (hd : (D:ℝ) ≤ Real.exp (C*L))
    (hs : RealRows.{0} hg hr (alphabet_ready (max_le_iff.mp ht).1).2.1 (growth C) (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D)
    (dual : Bool) (hx : |x| ≤ 1) :
    specific k l j D dual x (densePrice K k l g r L D A C P) (Real.exp (-A*L)) := by
  obtain ⟨hT',he⟩ := max_le_iff.mp ht
  have hready := (alphabet_ready hT').2
  have hD := hj.trans hj'
  by_cases hv : ∃ v : HaarPair.Space k l j D, ‖v‖ = 1
  · obtain ⟨v,hv⟩ := hv
    have limits := lengths v (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
    have hc := (chosen_regime hready.1 (le_max_right C _) (growth_bound hd) hg hr).2.2
    let W := wideLimit K k l g r L D (growth C) (A+1+1+1) P
    obtain ⟨M,h,V,hV,herr⟩ := finite_original (price:=W) (k:=k) (l:=l)
      hg hr hready.1 (le_max_right C _) hA hD (growth_bound hd)
      (hc k j hj' hk limits.1) (hc l j hj' hl limits.2) he hj hj' dual hx
      (dense_from_rows.{0} hg hr (le_max_right C _) (by linarith : 0 < A+1+1+1) hready
        (growth_bound hd) hD hs (coefficient_lower _) hk hl dual false)
    let e := size_eq hg hr
    let hi := hj'.trans (width_le hg hr)
    refine ⟨M,original_room e hi h,unpadCircuit e hi h V,?_,?_⟩
    · rw [unpad_length]
      exact hV
    intro w hw
    rw [unpad_norm]
    exact herr w hw
  · exact ⟨rawBits k l j,le_rfl,[],Nat.zero_le _,fun w hw => (hv ⟨w,hw⟩).elim⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Bank Track
section

/-! Match the chronologically addressed pulses to the single-sign encoding
used by the physical retained register. Include the choice of effective
accuracy before any of the input sizes are provided. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
namespace FourierSchur.PulseSlot.Playback
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open PaddedPhysical (countPower repetitions schedule)
open PulseGrid (quality clockDepth traceTimes)
open SmallEraseTM (parameters)
variable {k l K D L s : ℕ} {A a B : ℝ} {dual : Bool}

def level (A a : ℝ) := accuracy (A+1+1+1) a - 3

theorem level_large (A a : ℝ) : A ≤ level A a := by
  unfold level
  linarith [accuracy_large (A+1+1+1) a]

theorem level_exact (A a : ℝ) : accuracy (A+1+1+1) a = level A a+1+1+1 := by
  unfold level
  ring

def record (k l K D L : ℕ) (A B a : ℝ) (dual : Bool) (Q : ∀ z, Circuit (Digit.width B a z))
    (j : Fin (timePrecision L A (a+1)+2)) (y : ℝ) (sample : ℕ → ℝ) : Prop :=
  ∀ i < (schedule L dual y).length,
    let z := address k l K D L i (Retained.printedIndex j).val
    Emitted (n:=Digit.ticks B a z) (Q z)
      (clockDepth a (quality ((A+1+1+1+1)+1) a countPower) L countPower)
      (sample i) (traceTimes L dual y (PaddedTime.scale y (repetitions L (A+1+1+1+1) a)) i)

theorem physical_record {Q : ∀ z, Circuit (Digit.width B a z)}
    (hQ : Bank A (a+1) B a dual Q) (hA : accuracy B a = A+1+1+1)
    (e : s = 2^HaarFinalParam.bits L countPower D) (hL : 240 ≤ L) (hD : 1 ≤ D)
    (k l K : ℕ) (j : Fin (timePrecision L A (a+1)+2)) :
    ∃ sample, record k l K D L A B a dual Q j (Retained.weight _ j * s / D) sample := by
  have h := hQ k l K D L hL hD (Retained.printedIndex j)
  rw [Retained.printed_weight] at h
  subst s
  unfold record
  unfold target depth argument at h
  rw [hA] at h
  exact h

end FourierSchur.PulseSlot.Playback

end
end

-- Digital Pulse Edge Track Sparse
section

/-! # Sparse oscillator initialization, pulse scan and reset, on the occupied subspace -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open PaddedPhysical (smallPower repetitions schedule_budget)
variable {p : ℕ}
set_option maxHeartbeats 7200000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960
theorem sparse_from_rows (hs : K < 2^p) (hK : 0 < K) (hk : k ≤ K) (hl : l ≤ K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (H : evolutionReady a A L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (hC : 128*(a+1) ≤ C) (hD₁ : 1 ≤ D)
    (rows : RealRows.{ι} hg hr H.1 a A P) (dual : Bool) (y : ℝ)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D) :
    PulseSparseSample.finiteTrajectory.{ι} hg hr k l A C (sparsePrice K L a A P) dual y := by
  let u := depth L a A
  have hu : u = clockDepth a (quality ((A+1)+1) a countPower) L countPower := rfl
  obtain ⟨J,hw,W₀,hc,_,ha'⟩ := rows
  let t := (PaddedPhysical.schedule L dual y).length
  let T := L^degree countPower
  let b := capacity 1 L countPower
  have hL := H.1
  have hh : t ≤ HaarFinalParam.cap L countPower := (schedule_budget hL dual y).1
  have hgr : 2^p*1 = 2^bits L countPower D := by rw [hg,hr,Moments.group_partition]
  let ρ := PaddedTime.scale y (repetitions L (A+1) a)
  have hρ : |ρ| ≤ ((L:ℝ)^(smallPower ((A+1)+1) (a+1)))⁻¹ :=
    ((PaddedTime.fixed_subdivision hL hD₁ hgr (smallPower ((A+1)+1) (a+1))).2 y hy).1
  let time := traceTimes L dual y ρ
  have ht : ∀ j, |time j| ≤ duration L countPower := traceTimes_bound hL hρ dual y
  have he : Real.exp (quality ((A+1)+1) a countPower + 4*(a+1)) ≤ L :=
    (Real.exp_le_exp.mpr (by linarith)).trans H.2.2.1
  have h₁ := capacity_room 1 hL countPower
  have h₂ := capacity_two (r:=1) hL countPower
  obtain ⟨M,f,U,hU,hf,hf'⟩ := real_port k t h₁ h₂ hw W₀ hc
  obtain ⟨N,g,V,hV,hg',hg''⟩ := real_port l t h₁ h₂ hw W₀ hc
  have hsz : 6*(u+3) ≤ L^2 := (size_parameters ha hA H hD hK').2.2.2.1
  have hbudget : 2*ticks u ≤ L^2 := by unfold ticks; omega
  have hcost := (variable_charge (T:=T) (u:=ticks u) (P:=P)
    hs hk hl hg hr ha hA H hD hK' hh rfl hbudget rfl hU hV).1
  refine PulseSparseSample.finite_mono (PulseSparseSample.finite_trajectory.{ι} (T:=T) (t:=t) (τ:=ticks u)
    hs hK hk hl hg hr hL ha hD H.2.1 hC hA he hu rfl dual y rfl hD₁ hy H.2.2.2.2
    f g U V (fun j => clockWord (ticks u) (time j)) ?_)
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (all_mono p K t T u U.length V.length))).trans hcost)
  intro I dist x hd hx j hj
  exact sparse_reference (k:=k) (l:=l) (m:=t*K) (b:=b) (κ:=2*u) (τ:=ticks u) (p:=p) (h:=j)
    (Nat.mul_pos (Nat.zero_lt_of_lt hj) hK) hk hl hg hr h₁ h₂ hw W₀ (ha' C hC) f g U V hf hf' hg' hg''
    dual dist x (traceLabels L dual y) time hd (hj.le.trans hh) (by omega) (by omega)
    hx (fun i _ => ht i) ((ht j).trans (duration_range hL _).2)

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Cost
section

/-! # Vacuum, parity and tensor-call accounting for the real-clock grid -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
set_option maxHeartbeats 3000000
set_option maxRecDepth 7400

theorem core_charge (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D)) (hd : 2^bits L countPower D ≤ K)
    (hk : k ≤ K) (hl : l ≤ K) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (ht : blockThreshold a A ≤ L) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (hK : (K:ℝ) ≤ Real.exp (a*L)) (P : ℝ) :
    let b := capacity r L countPower
    let m := L^(blockDegree a A)
    let q := repeats L (degree countPower)
    let calls := m*controlled g q
    let B' := quality (A+1+1+1) a countPower
    OriginalAlphabet.VacuumGrid.blockPrice k l g r L D (wideLimit K k l g r L D a (A+1) P) a A ≤
      K*(chargePolynomial a A).eval L + calls*⌈P⌉₊ ∧
    calls*b^2 ≤ K*(weightPolynomial a A).eval L ∧
    D*b ≤ max D K*alphabetPolynomial.eval L := by
  intro b m q calls B'
  let t := clockDepth a B' L countPower
  have hu := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  obtain ⟨hb,hk',_,ht',_⟩ := size_parameters ha (by linarith : 0 < A+1) hu hD hK
  have hL : 240 ≤ L := hu.1
  have h₀ : 1 ≤ K := (show 1 ≤ 2^bits L countPower D from Nat.one_le_pow _ _ (by decide)).trans hd
  have hw := walk_bound hk hl h₀ ha hD hL (max_le_iff.mp ht).2 hu.2.1
  have hP := prep_bound hg hr hd (show t+3 ≤ L^2 by
    have hv : 6*(t+3) ≤ L^2 := ht'
    omega)
  have hτ : 6*(t+3) ≤ L^2 := ht'
  have ho := exterior_bound hg hr hd hk hl hL hb hk' (show ticks t ≤ L^2 by unfold ticks; omega)
  have hp := Nat.mul_le_mul_left m (wide_components hg k l r a (A+1) P)
  rw [Nat.mul_add,← Nat.mul_assoc m] at hp
  have hz := largest hr (padded_size hL ha hD).1
  refine ⟨?_,?_,?_⟩
  · rw [eval_charge]
    exact ledger_add hw hP ho hp
  · rw [PulseGrid.eval_weight]
    refine (row_weight hg hr hd m q).trans_eq ?_
    unfold q
    rw [exact_repeats]
    rfl
  · rw [eval_alphabet]
    refine hz.trans_eq ?_
    rw [mul_comm 4 (max D K),mul_assoc]
    rfl

theorem outer_charge (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hd : 2^bits L countPower D ≤ K) (hk : k ≤ K) (hl : l ≤ K) (hA : 0 < A)
    (ht : blockThreshold (growth C) (A+1+1) ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (P : ℝ) :
    let b := capacity r L countPower
    let calls := totalCalls A C g L
    let price := ⌈P⌉₊
    densePrice K k l g r L D A C P ≤ K*(parityBudget A C).eval L + calls*price ∧
    calls*b^2 ≤ K*(parityWeight A C).eval L ∧
    D*b ≤ max D K*alphabetPolynomial.eval L := by
  intro b calls price
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < A+1+1 := by linarith
  have he := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  have hb := bits_upper he.1 ha he.2.1 (growth_bound hD)
  have H := core_charge hg hr hd hk hl ha hp ht (growth_bound hD) (growth_bound hK) P
  have G := outer_price A (growth C) (chargePolynomial (growth C) (A+1+1))
    (weightPolynomial (growth C) (A+1+1)) hk hb H.1 H.2.1
  exact ⟨G.1,G.2,H.2.2⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Dense
section

/-! Actual retained weights, the common binary printer and the exact
G.1 clock values drive all the dense trajectory estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded.Scheduled
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open HaarTail (capacity)
variable {P σ : ℝ}

open OriginalAlphabet.PulseAddress (accuracy)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

theorem dense (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L))
    (h : rowTensor r L a (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hk' : k ≤ g*r*r) (hl' : l ≤ g*r*r) (hQ : Playback.Bank A (a+1) B₀ a dual Q)
    (hB : accuracy B₀ a = A+1+1+1) :
    correct.{ι} k l D L (size_eq hg hr) dual (denseCost K k l g r L D a A P) A a := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have he := (evolution_bounds _ _ _).mp h₁
  have hs : ((g*r:ℕ):ℝ) ≤ Real.exp ((a+1)*L) := by
    rw [size_eq hg hr]
    exact (padded_size he.1 ha hD).2.2
  refine to_actual hd (clock_printed hd he.1 _ hs dual h₂ ?_)
  intro j y
  have hy := PaddedTime.rescale (Retained.weight_bound _ j) (g*r) D
  obtain ⟨sample,hrecord⟩ := Playback.physical_record hQ hB (size_eq hg hr) he.1 hd k l K j
  exact finite_block (k:=k) (l:=l) hg hr he.1 ha (by linarith : 0 < A+1+1) hD hk' hl' dual y
    (Playback.dense_from_tensor.{0} hg hr ha (by linarith : 0 < A+1+1+1) he hD hd h
      (coefficient_lower a) hk hl dual false y hy sample
      (fun i hi => (hrecord i hi).2.2.2.1))

end FourierSchur.PulseSlot.Padded.Scheduled

end
end

-- Pulse Slot Printed Sparse
section

/-! Actual retained weights, the common binary printer and the exact
G.1 clock values drive all the sparse trajectory estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded.Scheduled
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open HaarTail (capacity)
variable {P σ : ℝ}

open OriginalAlphabet.PulseAddress (accuracy)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

theorem sparse (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    (h : rowTensor 1 L a (A+1+1+1) P) (hk : k ≤ K) (hl : l ≤ K) (hQ : Playback.Bank A (a+1) B₀ a dual Q)
    (hB : accuracy B₀ a = A+1+1+1) :
    correct.{ι} k l D L (size_eq hg hr) dual (lightCost K k l L D a A P) A a := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  have he := (evolution_bounds _ _ _).mp h₁
  have hu : ((2^p*1:ℕ):ℝ) ≤ Real.exp ((a+1)*L) := by
    rw [size_eq hg hr]
    exact (padded_size he.1 ha hD).2.2
  refine to_actual hd (clock_printed hd he.1 _ hu dual h₂ ?_)
  intro j y
  have hy := PaddedTime.rescale (Retained.weight_bound _ j) (2^p*1) D
  obtain ⟨sample,hrecord⟩ := Playback.physical_record hQ hB (size_eq hg hr) he.1 hd k l K j
  obtain ⟨M,hw,U,hU,hv⟩ := PulseSparseSample.finite_block (k:=k) (l:=l) (a:=a) hg hr he.1 dual y
    (Playback.sparse_from_tensor.{0} hs hK hk hl hg hr ha (by linarith : 0 < A+1+1+1) he
      hD hK' (coefficient_lower a) hd h dual y hy sample
      (fun i hi => (hrecord i hi).2.2.2.1))
  refine ⟨M,hw,U,hU,fun x hx hn => (hv x hx hn).trans ?_⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end FourierSchur.PulseSlot.Padded.Scheduled

end
end

-- Digital Pulse Edge Track Sparse Poly
section

/-! # Reversible active-mode table with zero restored spare modes and controlled seed -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {j : ℕ}
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960

theorem retained_small_rows (hA : 0 < A) (ht : sparseStart A C ≤ L)
    (hs : K < 2^bits L countPower D) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hg : 2^bits L countPower D = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    {h₀ : 240 ≤ L} (hu : RealRows.{0} hg hr h₀ (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    let a := growth C
    let p := timePrecision L A C
    let b := capacity 1 L countPower
    let m := PulseSparseSample.callCount K L p a (A+1+1)
    let X := PulseSparseSample.gateBudget a (A+1+1)
    let Q := PulseSparseSample.weightBudget a (A+1+1)
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*X.eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*Q.eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*PulseSparseSample.alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C Q*L) ≤ Real.exp (-A*L) := by
  intro a p b m X Q
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  obtain ⟨ht',ht''⟩ := max_le_iff.mp ht
  obtain ⟨hc,hR⟩ := max_le_iff.mp ht''
  obtain ⟨hT,he⟩ := max_le_iff.mp ht'
  have hL := (evolution_bounds _ _ _).mp hT
  let n := sparsePrice K L a (A+1+1+1+1+1) P
  obtain ⟨M,hw,V,hV,hv,_⟩ := PulseSparseSample.retained.{ι} (price:=n) (k:=k) (l:=l)
    hg hr hL.1 ha (growth_bound hD) he hj hj' dual hD hc
    (sparse_from_rows.{0} hs hK hk hl hg hr ha (by linarith : 0 < A+1+1+1+1+1)
      hL (growth_bound hD) (growth_bound hK') (coefficient_lower a) (hj.trans hj') hu dual)
  have hcost := PulseSparseSample.time_charge (A:=A+1+1) (P:=P) (price:=n)
    hk hl hK ha (growth_bound hD) (hj.trans hj') hL.1 hR hL.2.1 hK' le_rfl
    (PulseSparseSample.retained_digits hL.1 hc) A
  exact ⟨M,hw,V,hv,hV.trans hcost.1,hcost.2⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Digital Pulse Edge Track Retained
section

/-! # Controlled real-clock scan through all dense oscillator registers -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {j : ℕ}
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960

theorem retained_from_rows [NeZero r] (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : finalThreshold A C ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L))
    {h₀ : 240 ≤ L} (hs : RealRows.{0} hg hr h₀ (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool) :
    let p := timePrecision L A C
    let b := capacity r L countPower
    let m := count A C g L
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      Retained.correct.{ι} k l j D L A C dual hw V ∧
      V.length ≤ K*(gatePoly A C).eval L + m*⌈P⌉₊ ∧
      (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C).eval L ∧
      (b:ℝ) ≤ max 1 ((K:ℝ)/D)*alphabetPolynomial.eval L ∧
      m*Real.exp (-callExponent A C (weightPoly A C)*L) ≤ Real.exp (-A*L) := by
  intro p b m
  obtain ⟨hc,ho⟩ := max_le_iff.mp (max_le_iff.mp ht).1
  have hL := (alphabet_ready (max_le_iff.mp ho).1).2.1
  obtain ⟨M,hw,V,hV,hv,_⟩ := Retained.physical.{ι} hj' (hj.trans hj') hL dual hD hc
    (fun _ ht' => original_from_rows hg hr (by linarith : 0 < A+1+1) ho hD hs hk hl hj hj' dual ht')

  have hP := (max_le_iff.mp ht).2
  have H := outer_charge hg hr hd hk hl (by linarith : 0 < A+1+1) hP hD hK P
  have htw : timePrecision L A C ≤ L^2 := by
    have h := (Retained.digits_linear (by omega : 1 ≤ L) A C).trans (Nat.mul_le_mul_right L hc)
    rw [sq]
    omega
  have ht₁ := scaled_price _ _ htw H.1 H.2.1
  have hb : 1 ≤ b := by
    have : 0 < r := by rw [hr,Moments.groupSize]; positivity
    have : 0 < L := by omega
    unfold b capacity
    exact Nat.succ_le_of_lt (by positivity)
  exact ⟨M,hw,V,hv,hV.trans ht₁.1,range_weight ht₁.2,real_alphabet (hj.trans hj') H.2.2,
    call_accuracy A (weightPoly A C) (by omega) hK hb ht₁.2⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Size
section

/-! Uniform generation of all addressed pulse clocks and their inverses
together with the padded action and its full-workspace bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded.Scheduled
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

theorem by_size (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A) (ht : ready a A L)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (a*L)) (hK : 0 < K) (hK' : (K:ℝ) ≤ Real.exp (a*L))
    {P : ℝ} (h : rowTensor r L a (A+1+1+1) P)
    (hk : k ≤ min K (g*r*r)) (hl : l ≤ min K (g*r*r)) (hQ : Playback.Bank A (a+1) B₀ a dual Q)
    (hB : accuracy B₀ a = A+1+1+1) :
    correct.{ι} k l D L (size_eq hg hr) dual (charge K k l g r L D a A P) A a := by
  obtain ⟨hk₀,hk'⟩ := le_min_iff.mp hk
  obtain ⟨hl₀,hl'⟩ := le_min_iff.mp hl
  unfold charge
  split
  · exact dense.{ι} hg hr ha hA ht hd hD h hk₀ hl₀ hk' hl' hQ hB
  · rename_i hn
    have hs := Nat.lt_of_not_ge hn
    rw [size_eq hg hr] at hs
    have hr' := hr.trans (Moments.sparse_group_size hs.le)
    subst hr'
    have hg' := size_eq hg hr
    rw [mul_one] at hg'
    subst hg'
    exact sparse.{ι} hs hK hg hr ha hA ht hd hD hK' h hk₀ hl₀ hQ hB

end FourierSchur.PulseSlot.Padded.Scheduled

end
end

-- Digital Pulse Edge Track All
section

/-! # True-angle clock implementation through the complete controlled interaction

The very same row construction supplies the dense and active-mode allocations.
The price is for actual calls.  No promise on the norm of the oscillator
coordinate and no supplied tensor circuit are needed in this theorem. -/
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

open PulseCompact HaarDynamics HaarPulse HaarPulse.Pulse HaarLoops HaarTail
open PulseCoordinate FockUnitary HaarFinalParam HaarQuadrature PulseGrid
open Arithmetic (work digits)
open MeasureTheory hiding average
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {K k l g r b q d κ τ N L c D : ℕ} {a A C δ t : ℝ}
universe ι

open PaddedPhysical (countPower)
open PulseSlot
variable {F B σ P : ℝ} {s E : ℕ}

open OriginalAlphabet OriginalAlphabet.VacuumGrid
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 960

theorem real_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ dual : Bool, physicalInteraction.{ι} K k l j L D A C dual
          ⌈directCharge F B s E b σ (rowAccuracy (growth C) (innerGoal A))
            (callFactor (growth C)) L⌉₊ := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  obtain ⟨F,B,s,E,hF,hB,H⟩ := rows.{0} hσ hp ha
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro L ht K D hK hD hK' b k l j hk hl hj hj' dual
  obtain ⟨hd,hs⟩ := max_le_iff.mp ht
  have he := interaction_ready ht
  unfold physicalInteraction
  intro p b'
  rcases le_or_gt (2^bits L countPower D) K with h|h
  · let r := interactionGroup K L D
    let _ : NeZero r := ⟨by unfold r interactionGroup Moments.groupSize; positivity⟩
    have hu := H K D L (Moments.groupCount K (bits L countPower D)) r rfl rfl he (growth_bound hD)
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := retained_from_rows.{ι}
      (r:=r) (g:=Moments.groupCount K (bits L countPower D)) rfl rfl hA hd h hD hK' hu hk hl hj hj' dual
    exact ⟨M,hw,V,count A C (Moments.groupCount K (bits L countPower D)) L,hv,
      raise_dense hv₁ hv₂ hv₃ hv₄⟩
  · have hr : interactionGroup K L D = 1 := Moments.sparse_group_size h.le
    have h₁ : 1 = Moments.groupSize K (bits L countPower D) := hr.symm
    have hg := Moments.group_partition K (bits L countPower D)
    rw [← h₁,mul_one] at hg
    have hu := H K D L _ _ hg.symm h₁ he (growth_bound hD)
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := retained_small_rows.{ι}
      hA hs h hK hD hK' hg.symm h₁ hu hk hl hj hj' dual
    unfold b b' interactionBlock
    rw [hr]
    exact ⟨M,hw,V,PulseSparseSample.callCount K L p (growth C) (A+1+1),hv,
      raise_sparse hv₁ hv₂ hv₃ hv₄⟩

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Printed Answer
section

/-! Uniform generation of all addressed pulse clocks and their inverses
together with the padded action and its full-workspace bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Padded.Scheduled
open Model Control PulseGrid PulseCompact HaarDynamics HaarFinalParam HaarLoops
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open PaddedPhysical (countPower SetZero blockHamiltonian blockEntry zeroLetter block_self)
open scoped Classical Real
attribute [local instance 9000] space_complete
universe ι
variable {K k l g r s D d M p L B : ℕ} {δ A a C : ℝ}

open Retained (front fixed_digits value coherent_reference input)

open OriginalAlphabet.PulseAddress (accuracy)
open SmallEraseTM (parameters)
variable {B₀ : ℝ} {dual : Bool} {Q : ∀ z, Circuit (OriginalAlphabet.PulseAddress.Digit.width B₀ a z)}

theorem padded_circuits {σ : ℝ} (hσ : Rank.omega < σ) (ha : (power countPower:ℝ) ≤ a)
    (hA : 0 < A) (dual : Bool) :
    let A₀ := Playback.level A a
    let R := OriginalAlphabet.PulseAddress.Digit.width (A+1+1+1) a
    ∃ Q : ∀ z, Circuit (R z),
    Generation.Uniform parameters R Q ∧
    Generation.Uniform parameters R (fun z => dagger (Q z)) ∧
    Playback.Bank A₀ (a+1) (A+1+1+1) a dual Q ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K g r D L : ℕ) (hg : g = Moments.groupCount K (bits L countPower D))
      (hr : r = Moments.groupSize K (bits L countPower D)),
      ready a A₀ L → 1 ≤ D → (D:ℝ) ≤ Real.exp (a*L) → 0 < K → (K:ℝ) ≤ Real.exp (a*L) →
      ∀ (k l : ℕ), k ≤ min K (g*r*r) → l ≤ min K (g*r*r) →
      let b := HaarTail.capacity r L countPower
      let P := fourierPrice b L B σ (directFourier b L a (A₀+1+1+1) F s) E
      correct.{ι} k l D L (size_eq hg hr) dual (charge K k l g r L D a A₀ P) A₀ a := by
  intro A₀ R
  have h₀ := hA.trans_le (Playback.level_large A a)
  obtain ⟨Q,hQ,hQ',Hq⟩ := Playback.bank A₀ (a+1) (A+1+1+1) a dual
  refine ⟨Q,hQ,hQ',Hq,?_⟩
  have hp : 0 < A₀+1+1+1 := by linarith
  obtain ⟨B,E,hB,H⟩ := tensor_from_fourier hσ ha hp
  obtain ⟨F,s,hF,H'⟩ := direct_fourier ha hp
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K g r D L hg hr ht hd hD hK hK' k l hk hl b P
  have he := (evolution_bounds _ _ _).mp (max_le_iff.mp ht).1
  have hL := he.1
  let _ : NeZero r := ⟨by rw [hr,Moments.groupSize]; positivity⟩
  exact Scheduled.by_size.{ι} hg hr ha h₀ ht hd hD hK hK'
    (H K g r D L hg hr he hD _ (H' b L (DigitalPulse.capacity_two hL countPower) (by omega))) hk hl Hq (Playback.level_exact A a)

end FourierSchur.PulseSlot.Padded.Scheduled

end
end

-- Digital Pulse Edge TM Four Price
section

/-! # Recover every sparse row field and the correct signed pulse from the original size request

The request consists of k,l,K,D,L−1 and the chronological pulse index.
Neither the allocation length, the pulse orientation nor any derived
wire or clock width is an extra input to the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open Model.Generation EffectiveLibraryBits EffectiveLibraryTime A2TM
open SmallEraseTM (parameters)
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Binary (raw L index which actionBit raw_fast which_fast
  κ_fast count_fast bit_fast L_fast)
open OriginalAlphabet.GridPrinter (fadd fmul)
open PaddedPhysical (countPower)
open HaarFinalParam (degree)
open PulseGrid (traceLabels)
open scoped Classical
variable {A a : ℝ} {z : ℕ}

def sparseLetters (z : ℕ) := if (which z).1 then (raw z).2.1 else (raw z).1
def sparseSlots (z : ℕ) := total (L z) * (raw z).2.2.1
def sparseCapacity (z : ℕ) := (2*(L z)^(degree countPower))^2
def sparseIndex (A a : ℝ) (z : ℕ) := Binary.κ A a z-1
def sparseClock (A a : ℝ) (z : ℕ) := Binary.κ A a z+4
def sparseWidth (A a : ℝ) (z : ℕ) := fourWidth (sparseLetters z) (sparseSlots z)
  (sparseCapacity z) (sparseIndex A a z) (sparseClock A a z)

theorem sparseLetters_fast : Fast sparseLetters :=
  which_fast.fst.branch raw_fast.snd.fst raw_fast.fst

theorem sparseSlots_fast : Fast sparseSlots := fmul count_fast raw_fast.snd.snd.fst

theorem sparseCapacity_fast : Fast sparseCapacity :=
  WalkPrinter.power_fast (fmul (fast_const 2)
    (WalkPrinter.power_fast L_fast (Small.const (degree countPower)))) (Small.const 2)

theorem sparseIndex_fast (A a : ℝ) : Fast (sparseIndex A a) :=
  EffectiveLibraryBinary.nat_sub.comp ((κ_fast A a).pair (fast_const 1))

theorem sparseClock_fast (A a : ℝ) : Fast (sparseClock A a) :=
  fadd (κ_fast A a) (fast_const 4)

theorem sparseWidth_fast (A a : ℝ) : Fast (sparseWidth A a) :=
  fadd (fadd (header_fast (sparseClock_fast A a))
    (fmul (fast_const 4) (fadd (sparseIndex_fast A a) (fast_const 1))))
    (data_fast sparseLetters_fast sparseSlots_fast sparseCapacity_fast)

theorem sparseIndex_exact (A a : ℝ) (z : ℕ) :
    sparseIndex A a z+1 = 2*depth (L z) a (accuracy A a) :=
  Nat.sub_add_cancel (digits_pos A a (show 0 < L z from Nat.succ_pos _))

theorem sparseClock_exact (A a : ℝ) (z : ℕ) :
    sparseClock A a z = ticks (depth (L z) a (accuracy A a)) := rfl

theorem sparseSlots_exact (z : ℕ) (dual : Bool) (y : ℝ) :
    sparseSlots z = (PaddedPhysical.schedule (L z) dual y).length * (raw z).2.2.1 := by
  rw [sparseSlots,PulseAddress.count]

theorem sparseLetters_exact (dual : Bool) (y : ℝ) (hz : index z < total (L z)) :
    sparseLetters z =
      if (traceLabels (L z) dual y (index z)).1 then (raw z).2.1 else (raw z).1 := by
  rw [trace_choice dual y hz]
  rfl

def sparseLayer (A a : ℝ) (z : ℕ) : Circuit (sparseWidth A a z) :=
  fourRow (sparseLetters z) (sparseSlots z) (sparseCapacity z)
    (sparseIndex A a z) (sparseClock A a z) (actionBit z)

theorem uniform_sparseLayer (A a : ℝ) :
    Generation.Uniform parameters (sparseWidth A a) (sparseLayer A a) := by
  let G := fun z => fourRow (sparseLetters z) (sparseSlots z) (sparseCapacity z)
    (sparseIndex A a z) (sparseClock A a z) true
  have h : sparseLayer A a = PulseAddress.guard actionBit G := by
    funext z
    unfold sparseLayer PulseAddress.guard
    cases actionBit z <;> rfl
  rw [h]
  exact guard_uniform bit_fast (sparseWidth_fast A a)
    (uniform_fourRow sparseLetters_fast sparseSlots_fast (sparseIndex_fast A a)
      sparseCapacity_fast (sparseClock_fast A a) true)

theorem uniform_sparseLayer_inverse (A a : ℝ) :
    Generation.Uniform parameters (sparseWidth A a) (fun z => dagger (sparseLayer A a z)) :=
  TMAdjoint.uniform_dagger (uniform_sparseLayer A a)

end FourierSchur.DigitalPulse.Edge

end
end

-- Pulse Slot Tape Entry
section

/-! Read the full nested G.1 clock bank at an arbitrary digit, parity
pulse and inner pulse. Both endpoints and both sign addresses are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open PaddedPhysical (countPower repetitions)
open HaarFinalParam (bits)
open PulseGrid (traceTimes quality clockDepth)
open PulseCompact.Program (Resolution resolved)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

theorem angle_bound (hl : 240 ≤ L x) (hd : 1 ≤ d x)
    (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) :
    |angle h u| ≤ ((2^bits (L x) countPower (d x):ℕ):ℝ)/d x := by
  cases dual with
  | false =>
    rw [angle,if_neg (by decide),inputTime]
    exact PaddedTime.rescale (PulseSlot.Signed.bounded _ h) _ _
  | true =>
    have hu : u.val < Contraction.outerCount R a (row x h.val) := by
      rw [Contraction.outerCount,row_level]
      exact u.isLt
    have he := Contraction.outer_bound A C R a (by rw [row_level]; exact hl)
      (by rw [row_dim]; exact hd) hu
    rw [domain_eq,Contraction.outerTime,row_padded,row_level,row_dim] at he
    exact he

def lookup (s : Fin (cells A C R a dual x) → ℝ) (h : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (i : ℕ) :=
  if hi : i < total (L x) then s (address h u ⟨i,hi⟩) else 0

theorem at_pulse {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Reads A C R B a dual x s) (h : Fin (digits A C x))
    (u : Fin (outer R a dual x)) (i : ℕ)
    (hi : i < (PaddedPhysical.schedule (L x) dual (angle h u)).length) :
    Resolution (clockDepth a (quality ((accuracy B a+1)+1) a countPower) (L x) countPower)
      (lookup s h u i) (traceTimes (L x) dual (angle h u)
        (PaddedTime.scale (angle h u) (repetitions (L x) (accuracy B a+1) a)) i) := by
  rw [PulseAddress.count] at hi
  have hc := hs h u ⟨i,hi⟩
  rw [lookup,dif_pos hi,clock_eq]
  exact resolved hc.1 hc.2.1 hc.2.2.1

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Digital Pulse Edge TM Four Control
section

/-! # Put the sparse Fourier pair around a single controlled row

The two basis changes do not need any quantum controls.  Both are
generated from the size record.  Their actions cancel exactly on every
unselected slot, including coherent superpositions of stored digits. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open PulseSparsePlace (Controls)
open Control (place_run)
variable {C D : Circuit n} {F : Circuit (n+1)}

def around (C D : Circuit n) := C ++ D ++ dagger C

def controlledAround (C : Circuit n) (F : Circuit (n+1)) :=
  place (flat n 1) C ++ F ++ place (flat n 1) (dagger C)

theorem around_controls (C : Circuit n) (h : Controls D F) :
    Controls (around C D) (controlledAround C F) := by
  intro ψ v
  rw [controlledAround,run_append,run_append,place_run,h,place_run]
  by_cases hv : v 0 = true
  · rw [if_pos hv,if_pos hv,around,run_append,run_append]
  · rw [if_neg hv,if_neg hv,run_dagger,LinearIsometryEquiv.symm_apply_apply]

theorem around_length (C : Circuit n) (F : Circuit (n+1)) :
    (controlledAround C F).length = 2*C.length + F.length := by
  rw [controlledAround,append_cost,append_cost,Control.place_length,Control.place_length,
    dagger_cost]
  omega

theorem around_available (C D : Circuit n) :
    ∃ F : Circuit (n+1), F.length ≤ 2*C.length+22*D.length ∧ Controls (around C D) F := by
  obtain ⟨F,hF,h⟩ := PulseSparsePlace.control D
  exact ⟨controlledAround C F,(around_length _ _).trans_le (Nat.add_le_add_left hF _),
    around_controls C h⟩

theorem around_uniform {w : ℕ → ℕ} (hw : Fast w) {C : ∀ z, Circuit (w z)}
    {F : ∀ z, Circuit (w z+1)} (hC : Generation.Uniform parameters w C)
    (hF : Generation.Uniform parameters (fun z => w z+1) F) :
    Generation.Uniform parameters (fun z => w z+1) (fun z => controlledAround (C z) (F z)) := by
  have h := nat_add.comp (hw.pair (fast_const 1))
  exact TMAdjoint.uniform_append (TMAdjoint.uniform_append (uniform_flat hC (fun _ => 1) h) hF)
    (uniform_flat (TMAdjoint.uniform_dagger hC) (fun _ => 1) h)

theorem around_defect (C D : Circuit n) (x y : Space n) :
    ‖run (around C D) x - y‖ = ‖run D (run C x) - run C y‖ := by
  rw [around,run_append,run_append,run_dagger,← (run C).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply]

theorem around_preserves {e : Fin n ≃ Fin m} {V W : Circuit m}
    (h : ∀ x, run V (transport e x) = transport e (run C x))
    (h' : ∀ x, run W (transport e x) = transport e (run D x)) (ψ : Space n) :
    run (around V W) (transport e ψ) = transport e (run (around C D) ψ) := by
  rw [around,around,run_append,run_append,h,h',transport_dagger h,run_append,run_append]

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Select Playback
section

/-! # The actual masked clock words satisfy the playback hypothesis

On a disabled branch the target schedule has time zero. Its length and
all its labels agree with the active schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 5800
noncomputable section
namespace FourierSchur.OriginalAlphabet.Select
open Model Retained
open GridPrinter.Request (Input)
open PulseAddress.Bank
open PulseAddress (accuracy clock_eq total)
open PulseCompact.Program (Resolution resolved)
open PulseGrid (traceTimes traceLabels clockDepth quality)
open PaddedPhysical (schedule repetitions countPower)
variable {A C a : ℝ} {dual : Bool} {x : Input}

def chosenTime (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x))) :=
  if t (pin (Timed.precision A C x) h.val) then All.angle h u else 0

theorem chosen_bound (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (hL : 240 ≤ All.L (Tape.request x)) (hd : 1 ≤ All.d (Tape.request x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x))) :
    |chosenTime A C a dual x t h u| ≤
      ((2^HaarFinalParam.bits (All.L (Tape.request x)) countPower
        (All.d (Tape.request x)):ℕ):ℝ)/All.d (Tape.request x) := by
  unfold chosenTime
  split
  · exact All.angle_bound hL hd h u
  rw [abs_zero]
  positivity

theorem zero_trace (L n i : ℕ) (hi : i < total L) (dual : Bool) :
    traceTimes L dual 0 (PaddedTime.scale 0 n) i = 0 := by
  rw [PulseAddress.trace_duration dual _ _ hi]
  simp [PulseAddress.duration,PaddedTime.scale]

theorem pulse {s : Fin (Tape.index A C a dual x) → ℝ} (hs : Controls A C a dual x s)
    (t : Bits (Timed.clock A C x)) (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x))) (i : ℕ) :
    let L := All.L (Tape.request x)
    let y := chosenTime A C a dual x t h u
    let B := PulseAddress.accuracy (Tape.inner A) a
    i < (schedule L dual y).length →
      traceLabels L dual y i = traceLabels L dual (All.angle h u) i ∧
      Resolution (clockDepth a (quality ((B+1)+1) a countPower) L countPower)
        (All.lookup (take A C a dual x t s) h u i)
        (traceTimes L dual y (PaddedTime.scale y (repetitions L (B+1) a)) i) := by
  intro L y B hi
  rw [PulseAddress.count] at hi
  have hc := hs t h u ⟨i,hi⟩
  refine ⟨PulseAddress.same_labels _ _ _ _ hi,?_⟩
  dsimp only [B,L]
  erw [All.lookup,dif_pos hi,clock_eq]
  have he : traceTimes L dual y (PaddedTime.scale y (repetitions L (B+1) a)) i =
      if t (pin (Timed.precision A C x) h.val) then All.targetTime (Tape.inner A) a h u i
      else 0 := by
    unfold y chosenTime
    split
    · rfl
    exact zero_trace _ _ _ hi _
  erw [he]
  exact resolved hc.1 hc.2.1 hc.2.2.1

end FourierSchur.OriginalAlphabet.Select

end
end

-- Digital Pulse Edge TM Four Port
section

/-! # Substituting the generated Fourier layers into the actual two-sided sparse row

The address equivalence identifies the packed bit order with the abstract
coordinate register.  It is applied to gate wire addresses and has zero
gate cost.  The same middle control works for all oscillator inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge
open Model

open PulseGrid PulseCompact PulseCoordinate PulseRoutePlace
open PulseSparsePlace (rowWidth order order_length lanes Planes fourier withRow rotate)
open PulseSlot (Header Signals)
open BitCircuit (width code)
open Control (place flat)
open NandCompiler (ket)
open Model.Generation SmallEraseTM EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_add nat_mul)
open scoped Classical
variable {n p k m B τ : ℕ}
open PulseSparsePlace (Controls rotate_length)
open PulseSparseRotate (rotated extend_length)
open PulseSparseBridge (rowChange)
variable {M : ℕ}

def boundRow (k m B p τ : ℕ) (q : Bool) : Circuit (rowWidth k m B (p+1) τ) :=
  relabel (portMap k m B p τ) (fourRow k m B p τ q)

theorem boundRow_length (k m B p τ : ℕ) (q : Bool) :
    (boundRow k m B p τ q).length ≤ 4*((p+1)^2+3*(p+1)+2) :=
  (relabel_length _ _).trans_le (fourRow_length _ _ _ _ _ _)

theorem boundRow_run (k m B p τ : ℕ) (q : Bool) :
    run (boundRow k m B p τ q) = run (rotate k m B (p+1) τ (fourier (p+1) q)) := by
  apply LinearIsometryEquiv.ext
  intro v
  obtain ⟨x,rfl⟩ := (transport (portMap k m B p τ)).surjective v
  rw [boundRow,run_relabel,fourRow_exact]

theorem rowChange_append (k m B p τ : ℕ) (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :
    rowChange k m B τ P q =
      rotate k m B (p+1) τ P ++ rotate k m B (p+1) τ (fourier (p+1) q) := by
  simp only [rowChange,rotate,beside,relabel,place,List.map_append]

def pairedRow (k m B p τ : ℕ) (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :=
  rotate k m B (p+1) τ P ++ boundRow k m B p τ q

theorem pairedRow_run (k m B p τ : ℕ) (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :
    run (pairedRow k m B p τ P q) = run (rowChange k m B τ P q) := by
  apply LinearIsometryEquiv.ext
  intro v
  rw [pairedRow,rowChange_append,run_append,run_append,boundRow_run]

theorem pairedRow_cost (k m B p τ : ℕ) (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :
    (pairedRow k m B p τ P q).length ≤ P.length + 4*((p+1)^2+3*(p+1)+2) := by
  rw [pairedRow,append_cost,rotate_length]
  exact Nat.add_le_add_left (boundRow_length _ _ _ _ _ _) _

theorem pairedRow_controls (h : rowWidth k m B (p+1) τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 (p+1))) (q : Bool)
    (F : Circuit (M+1)) (hF : Controls V F) :
    Controls (rotated h (rowChange k m B τ P q) V)
      (controlledAround (PulseSparseRotate.extend h (pairedRow k m B p τ P q)) F) := by
  have hh := around_controls (PulseSparseRotate.extend h (pairedRow k m B p τ P q)) hF
  intro ψ y
  rw [hh]
  have he : run (PulseSparseRotate.extend h (pairedRow k m B p τ P q)) =
      run (PulseSparseRotate.extend h (rowChange k m B τ P q)) := by
    rw [PulseSparseRotate.extend,PulseSparseRotate.extend,Control.run_place,Control.run_place,
      pairedRow_run]
  rw [around,PulseSparseRotate.rotated,run_append,run_append,run_append,run_append,run_dagger,run_dagger,he]

theorem actual_controlled_row (h : rowWidth k m B (p+1) τ ≤ M) (V : Circuit M)
    (P : Circuit (gridBits 1 1 (p+1))) (q : Bool) :
    ∃ F : Circuit (M+1), F.length ≤ 22*V.length ∧ Controls V F ∧
      let E := PulseSparseRotate.extend h (pairedRow k m B p τ P q)
      (controlledAround E F).length ≤ 2*(P.length+4*((p+1)^2+3*(p+1)+2))+22*V.length ∧
      Controls (rotated h (rowChange k m B τ P q) V) (controlledAround E F) := by
  obtain ⟨F,hF,hc⟩ := PulseSparsePlace.control V
  refine ⟨F,hF,hc,?_⟩
  intro E
  refine ⟨?_,pairedRow_controls h V P q F hc⟩
  dsimp only [E]
  rw [around_length,PulseSparseRotate.extend_length]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (pairedRow_cost _ _ _ _ _ _ _)) hF

end FourierSchur.DigitalPulse.Edge

end
end

-- Original Alphabet Commands Read
section

/-! # Reconstruction of every routed digital header from the two physical arrays

The payload is read from the selected clock tape and the four header
Booleans are the first four bits of the corresponding command row. The
two remaining wires specify precisely the grid transform and parity. -/
set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 5700
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model Retained PulseAddress
open GridPrinter.Request (Input)
open PulseAddress.Bank
open PulseGrid (traceLabels traceTimes quality clockDepth)
open PulseCompact (clockWord)
open PulseCompact.Program (Resolution)
open PaddedPhysical (repetitions schedule countPower)
open GridTensorCore (read)
variable {A C a : ℝ} {dual : Bool} {x : Input}

def fields (A C a : ℝ) (dual : Bool) (x : Input) (i : Fin (Tape.index A C a dual x)) :=
  read (Hot.rows (Tape.index A C a dual x) 6) (staticBits A C a dual x) i

def payload (A C a : ℝ) (dual : Bool) (x : Input) (t : Bits (Timed.clock A C x))
    (s : Fin (Tape.index A C a dual x) → ℝ) :=
  read (Hot.rows (Tape.index A C a dual x) (Tape.depth A a x+2))
    (Select.words (Tape.depth A a x) (Select.take A C a dual x t s))

def Records (A C a : ℝ) (dual : Bool) (x : Input) (s : Fin (Tape.index A C a dual x) → ℝ) : Prop :=
  ∀ (t : Bits (Timed.clock A C x))
    (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (total (All.L (Tape.request x)))),
    let j := All.address h u i
    let L := All.L (Tape.request x)
    let y := Select.chosenTime A C a dual x t h u
    let B := PulseAddress.accuracy (Tape.inner A) a
    let q := traceLabels L dual y i.val
    let f := fields A C a dual x j
    let z := Select.take A C a dual x t s j
    let w := clockWord (Tape.depth A a x) z
    payload A C a dual x t s j = BitCircuit.code w ∧
    header f w = PulseSlot.header dual q w ∧ f 4 = q.2.2.1 ∧
    f 5 = (if dual then Outer.switch L u.val else false) ∧
    Resolution (clockDepth a (quality ((B+1)+1) a countPower) L countPower) z
      (traceTimes L dual y (PaddedTime.scale y (repetitions L (B+1) a)) i.val)

theorem read_flags (h : Fin (All.digits A C (Tape.request x)))
    (u : Fin (All.outer (Tape.outer A a) a dual (Tape.request x)))
    (i : Fin (total (All.L (Tape.request x)))) :
    fields A C a dual x (All.address h u i) =
      flags dual (traceLabels (All.L (Tape.request x)) dual (All.angle h u) i.val)
        (if dual then Outer.switch (All.L (Tape.request x)) u.val else false) :=
  (read_at A C (Tape.outer A a) a dual (Tape.request x) (All.address h u i)).trans
    (exact_entry h u i)

theorem records {s : Fin (Tape.index A C a dual x) → ℝ} (hs : Select.Controls A C a dual x s) :
    Records A C a dual x s := by
  intro t h u i j L y B q f z w
  have hi : i.val < (schedule L dual y).length := by rw [PulseAddress.count]; exact i.isLt
  obtain ⟨he,hh⟩ := Select.pulse hs t h u i.val hi
  have hf : f = flags dual q (if dual then Outer.switch L u.val else false) := by
    unfold q
    rw [he]
    exact read_flags h u i
  have hv : payload A C a dual x t s j = BitCircuit.code w := by
    unfold payload Select.words
    rw [Equiv.apply_symm_apply]
  erw [All.lookup,dif_pos i.isLt] at hh
  rw [hf]
  have hr := signal dual q (if dual then Outer.switch L u.val else false) w
  exact ⟨hv,hr.1,hr.2.1,hr.2.2,hh⟩

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Digital Pulse Edge TM Guard
section

/-! The length digit, the selection bit and all oscillator words remain in
the input order. Only the comparison scratch is put after the payload. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

def select (k N : ℕ) : Layout (registers k+N) (N+1) (bits k) :=
  promote (turn (flat (registers k) N)) (turn (flat (bits k) 1))

def attach (k : ℕ) (D : Circuit (N+1)) := place (select k N) D

theorem attach_length (k : ℕ) (D : Circuit (N+1)) :
    (attach k D).length = D.length := place_length _ _

theorem attach_run (i d : Digit k) (hF : Controls C F) (v : Space N) :
    run (attach k F) (tagged (mark i d) v) =
      tagged (mark i d) (if d < i then run C v else v) := by
  let s := turn (flat (bits k) 1)
  let e := turn (flat (registers k) N)
  have hm : mark i d (s (.inl 0)) = decide (d < i) := by
    unfold mark
    rw [code_pair]
    exact pack_right (flat (bits k) 1) (BitCircuit.code (decide (d < i))) (BitCircuit.code d) 0
  apply (Model.split e).injective
  apply PiLp.ext
  intro t
  rw [attach,select,promote_control e s _ _ F hF]
  simp only [e,tagged,slot_block]
  by_cases he : t = mark i d
  · subst t
    simp [hm]
  · simp [he]

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Original Alphabet Commands Result
section

/-! # The physical command and timing arrays, generated together with the design

Both adjoints and their charges refer to the same emitted circuit. The
full time register remains coherent, including on non-basis inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5100
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model Retained
open GridPrinter.Request (Input parameters)
variable {A C a : ℝ} {dual flip : Bool} {k l L d j : ℕ}

def budget (A C a : ℝ) (dual flip : Bool) (x : Input) :=
  Select.budget A C a dual flip x + Tape.index A C a dual x * 24

theorem final_cost (V : ∀ x, Circuit (Select.width A C a dual x)) (x : Input)
    (h : (V x).length + (dagger (V x)).length ≤ Select.budget A C a dual flip x) :
    (combine A C a dual V x).length + (dagger (combine A C a dual V x)).length ≤
      budget A C a dual flip x := by
  rw [dagger_cost] at h
  have hh := combined_cost V x
  rw [dagger_cost,budget]
  omega

def Implements (A C a : ℝ) (dual flip : Bool) (k l : ℕ) (hL : 240 ≤ L) (hj : j ≤ d)
    (V : Circuit (size A C a dual (k,l,L,d,j))) : Prop :=
  let x := (k,l,L,d,j)
  V.length + (dagger V).length ≤ budget A C a dual flip x ∧
  ∃ s : Fin (Tape.index A C a dual x) → ℝ,
    Select.Controls A C a dual x s ∧ Records A C a dual x s ∧
    ∀ (I : Type) [Fintype I] (t : I → Bits (Timed.clock A C x))
      (v : I → State k l j d) (μ : I → ℂ),
      let ψ := clean _ (extra A C a dual x)
        (∑ i, μ i • Select.start A C a dual hj (t i) (v i))
      let φ := endState A C a dual x
        (∑ i, μ i • Select.output A C a dual flip hL hj s (t i) (v i))
      run V ψ = φ ∧ run (dagger V) φ = ψ

theorem reversible {n : ℕ} (U : Circuit n) {ψ φ : Space n} (h : run U ψ = φ) :
    run U ψ = φ ∧ run (dagger U) φ = ψ :=
  ⟨h,by rw [run_dagger,← h,LinearIsometryEquiv.symm_apply_apply]⟩

theorem generated (A C a : ℝ) (dual flip : Bool) :
    ∃ V : ∀ x, Circuit (size A C a dual x), Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ (k l L d j : ℕ) (hL : 240 ≤ L) (_hd : 1 ≤ d) (hj : j ≤ d),
        Implements A C a dual flip k l hL hj (V (k,l,L,d,j)) := by
  obtain ⟨V,hV,_,hv⟩ := Select.generated A C a dual flip
  have hu := combined_uniform hV
  refine ⟨_,hu,TMAdjoint.uniform_dagger hu,?_⟩
  intro k l L d j hl hd hj
  obtain ⟨hc,s,hs,hr⟩ := hv k l L d j hl hd hj
  refine ⟨final_cost V _ hc,s,hs,records hs,?_⟩
  intro I inst t v μ ψ φ
  exact reversible _ (combined_run V (k,l,L,d,j) (hr I t v μ).1)

end FourierSchur.OriginalAlphabet.Commands

end
end

-- Digital Pulse Edge TM Guard Place
section

/-! The payload and its flag have a single fast address map, independent of matrix precision. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Guard
open Model Model.Generation Control GridFlagAux ShuffleLift
open SmallCycleControl (bits registers price Digit off mark tagged)
open PulseSparsePlace (Controls)
open SmallUniform (flagWidth compareDigit flag_room gap_run uniform_gap widen widen_length widen_run)
open EffectiveLibraryBits A2TM SmallEraseTM
open EffectiveLibraryBinary (nat_add nat_mul nat_sub)
open SmallAmplifyTM (copies copies_succ copies_length)
open scoped Classical
variable {n m N k K b q : ℕ} {C : Circuit N} {F : Circuit (N+1)}

open TMPlaceCore (fast_unsigned)
open SmallUniform (uniform_place registers_fast)
variable {w a : ℕ → ℕ} {D : ∀ z, Circuit (w z+1)}

def address (p : ℕ × ℕ) (j : ℕ) := if j < p.2 then p.1+1+j else p.1

theorem address_fast : Fast (fun z : (ℕ × ℕ) × ℕ => address z.1 z.2) := by
  have h := fast_id (α:=(ℕ × ℕ) × ℕ)
  have h₁ := nat_add.comp (h.fst.fst.pair (fast_const 1))
  exact A2TM.choose (EffectiveLibraryBinary.nat_lt.comp (h.snd.pair h.fst.snd))
    (nat_add.comp (h₁.pair h.snd)) h.fst.fst

theorem address_eq (k N : ℕ) (i : Fin (N+1)) :
    (select k N (.inl i)).val = address (bits k,N) i.val := by
  obtain ⟨t,rfl⟩ := (flat N 1).surjective i
  cases t with
  | inl j =>
    have he : select k N (.inl (flat N 1 (.inl j))) =
        turn (flat (registers k) N) (.inl j) := by simp [select,promote,flat]
    rw [he,address,if_pos (show (flat N 1 (.inl j)).val < N from j.isLt)]
    rfl
  | inr j =>
    have he : select k N (.inl (flat N 1 (.inr j))) =
        turn (flat (registers k) N) (.inr (turn (flat (bits k) 1) (.inl j))) := by
      simp [select,promote,flat]
    have hj : j = 0 := Fin.eq_zero j
    rw [he,hj,address,if_neg (show ¬ (flat N 1 (.inr 0)).val < N from Nat.lt_irrefl _)]
    rfl

theorem attach_uniform (ha : Fast a) (hw : Fast w)
    (hD : Uniform parameters (fun z => w z+1) D) :
    Uniform parameters (fun z => registers (a z)+w z) (fun z => attach (a z) (D z)) := by
  have hk := SmallUniform.binary_k D
  have hT := nat_add.comp ((registers_fast.comp ha).pair hw)
  have hs := (bits_small.binary.comp ha).pair hw
  exact uniform_place (a:=fun z => bits (a z)) (u:=fun z => registers (a z)+w z) hD
    (fun z => select (a z) (w z)) (fun z => (bits (a z),w z)) address address_fast
    (fun z => address_eq (a z) (w z)) ((fast_unsigned.comp hT).apply (u:=Prod.fst) hk)
    (hs.apply (u:=Prod.fst) hk)

theorem powers (hF : Controls C F) (q : ℕ) : Controls (copies C q) (copies F q) := by
  intro ψ t
  induction q with
  | zero => simp [copies,run]
  | succ j ih =>
    rw [copies_succ,copies_succ,run_append,hF,ih]
    split <;> simp [run_append]

end FourierSchur.DigitalPulse.Edge.Guard

end
end

-- Original Alphabet Commands Cost
section

/-! # A fixed polynomial for the two physical endpoint programs

The bound is linear in an upper bound K for the two word lengths. Neither
the alphabet size nor any dimension of the selected tapes occurs in the
polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 5900
noncomputable section
namespace FourierSchur.OriginalAlphabet.Commands
open Model PulseAddress.Bank
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open GridPrinter.Request (parameters)
open Polynomial (X)
variable {k l j L d K : ℕ} {a : ℝ}

def rule (u v m : ℕ) : Polynomial ℕ :=
  2*((X^2+1)*(4*(X^2+1)^4)+19*(X^u*X^3)) + 38*(Polynomial.C m * X^v)

theorem eval_rule (u v m L : ℕ) :
    (rule u v m).eval L =
      2*((L^2+1)*(4*(L^2+1)^4)+19*(L^u*L^3)) + 38*(m * L^v) := by
  simp only [rule,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_one]

def polynomial (A C a : ℝ) (dual : Bool) : Polynomial ℕ :=
  rule (seedPower countPower) (All.power (Tape.outer A a) a dual+2)
    ((All.rate A C+3)*(PulseAddress.slope (Tape.inner A) a+2))

theorem eval (A C a : ℝ) (dual : Bool) (k l j : ℕ) (hL : 1 ≤ L) (d : ℕ) :
    (polynomial A C a dual).eval L =
      2*((L^2+1)*(4*(L^2+1)^4)+19*(L^(seedPower countPower)*L^3)) +
      38*Tape.price A C a dual (k,l,L,d,j) := by
  rw [polynomial,eval_rule,Tape.price,All.price,Tape.level hL]

theorem tape_size (A C a : ℝ) (dual : Bool) (k l j : ℕ) (hL : 240 ≤ L) (hd : 1 ≤ d) :
    Tape.index A C a dual (k,l,L,d,j) ≤ Tape.work A C a dual (k,l,L,d,j) ∧
      Tape.work A C a dual (k,l,L,d,j) ≤ Tape.price A C a dual (k,l,L,d,j) := by
  let x := Tape.request (k,l,L,d,j)
  have hl : 240 ≤ All.L x := by rw [Tape.level (by omega : 1 ≤ L)]; exact hL
  have he : 1 ≤ All.d x := by rw [Tape.dimension]; exact hd
  refine ⟨?_,All.width_bound A C (Tape.outer A a) (Tape.inner A) a dual hl he⟩
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem bound (A C : ℝ) (dual flip : Bool) (j : ℕ)
    (hk : k ≤ K) (hl : l ≤ K) (hK : 1 ≤ K)
    (ha : (power countPower:ℝ) ≤ a) (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L))
    (hL : 240 ≤ L) (hR : RationalPair.library.constant ≤ L) (ht : 80*(a+1)+1 ≤ L) :
    budget A C a dual flip (k,l,L,d,j) ≤ K*(polynomial A C a dual).eval L := by
  have h₁ := PulseGrid.walk_bound hk hl hK ha hD hL hR ht
  have h₂ := parity_bound hk (bits_upper hL ha ht hD)
  have h₃ := tape_size A C a dual k l j hL hd
  have h₄ := Nat.le_mul_of_pos_left (Tape.price A C a dual (k,l,L,d,j)) hK
  rw [eval A C a dual k l j (by omega : 1 ≤ L) d]
  rw [Nat.mul_add,Nat.mul_left_comm K 2,Nat.mul_left_comm K 38,Nat.mul_add K]
  simp only [budget,Select.budget,Tape.budget,Opening.b]
  split <;> omega

theorem full (A C a : ℝ) (dual flip : Bool) :
    ∃ V : ∀ x, Circuit (size A C a dual x), Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ (k l L d j K : ℕ), k ≤ K → l ≤ K → 1 ≤ K →
        (power countPower:ℝ) ≤ a → 1 ≤ d → (d:ℝ) ≤ Real.exp (a*L) →
        ∀ (hL : 240 ≤ L), RationalPair.library.constant ≤ L → 80*(a+1)+1 ≤ L →
        ∀ (hj : j ≤ d), Implements A C a dual flip k l hL hj (V (k,l,L,d,j)) ∧
          (V (k,l,L,d,j)).length + (dagger (V (k,l,L,d,j))).length ≤
            K * (polynomial A C a dual).eval L := by
  obtain ⟨V,hV,hV',he⟩ := generated A C a dual flip
  refine ⟨V,hV,hV',?_⟩
  intro k l L d j K hk hl hK ha hd hD hL hR ht hj
  have h := he k l L d j hL hd hj
  exact ⟨h,h.1.trans (bound A C dual flip j hk hl hK ha hd hD hL hR ht)⟩

end FourierSchur.OriginalAlphabet.Commands

end
end
