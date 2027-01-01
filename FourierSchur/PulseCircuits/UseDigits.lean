import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.PulseCircuits.Run
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.AlphabetCircuits.BankOuter

-- Pulse Slot Use Digits
section

/-! A retained query assembled exclusively from the addressed digit calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.OriginalAlphabet.Retained.OnTape
open Model PulseGrid PulseCompact PulseSlot VacuumGrid
open scoped Classical Real
universe u
variable {k l j d p M L B : ℕ} {A C δ : ℝ}

theorem simultaneous (p : ℕ) (dual : Bool) (hδ : 0 ≤ δ)
    (h : ∀ j₀ : Fin (p+2), specific k l j d dual (weight p j₀) B δ) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), V.length ≤ (p+2)*(22*B) ∧
      ∀ (u : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (data v) →
      ‖split (front (p+2) M) (run V ψ) u -
        ReachPad hw (data (evolution k l j d dual (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by
  refine printed_digits p data (fun t v => evolution k l j d dual t v) (evolution_zero dual)
    (evolution_add dual) (evolution_norm dual) hδ ?_
  intro i
  obtain ⟨M,hw,V,hV,hv⟩ := h i
  exact ⟨M,hw,V,hV,arbitrary_norm dual (weight p i) V hw hv⟩

theorem physical (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hD : (d:ℝ) ≤ Real.exp (C*L)) (hp : coefficient A C ≤ L)
    (h : ∀ j₀ : Fin (timePrecision L A C+2),
      specific k l j d dual (weight _ j₀) B (Real.exp (-(A+1+1)*L))) :
    let p := timePrecision L A C
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      V.length ≤ (p+2)*(22*B) ∧ correct.{u} k l j d L A C dual hw V ∧
      ∀ (b : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
        split (front (p+2) M) ψ b = ReachPad hw (data v) →
        ‖split (front (p+2) M) (run V ψ) b -
          ReachPad hw (data (evolution k l j d dual (value p b) v))‖ ≤
          ‖v‖ * Real.exp (-(A+1)*L) := by
  intro p
  obtain ⟨M,hw,V,hV,hv⟩ := simultaneous p dual (Real.exp_pos _).le h
  have he (b : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M))
      (hb : split (front (p+2) M) ψ b = ReachPad hw (data v)) :
      ‖split (front (p+2) M) (run V ψ) b -
        ReachPad hw (data (evolution k l j d dual (value p b) v))‖ ≤
        ‖v‖ * Real.exp (-(A+1)*L) :=
    (hv b v ψ hb).trans (mul_le_mul_of_nonneg_left (bits_charge hL hp) (norm_nonneg v))
  refine ⟨M,hw,V,hV,?_,he⟩
  intro I x v hx hn y e
  apply coherent_reference data hw V v y (Real.exp_pos _).le hn
  intro i b ψ hψ
  exact adjust_time hj hd hL dual hD A hw b (v i b) (x i b) (hx i b) _ (he b (v i b) ψ hψ)

end FourierSchur.OriginalAlphabet.Retained.OnTape

end
end

-- Pulse Slot Active Time
section

/-! Characterise precisely the calls made by the original-alphabet restriction.
The outer parity word of a contraction is accessed in chronological order. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 5500
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical (countPower)
open HaarFinalParam (bits)
variable {A C R B a y t : ℝ} {dual : Bool} {x : ℕ}

def Used (L : ℕ) (R a : ℝ) (dual : Bool) (y t : ℝ) : Prop :=
  if dual then ∃ i < Outer.length L (R+1) (a+1), Outer.time L (R+1) (a+1) y i = t
  else y = t

theorem direct (L : ℕ) (R a y : ℝ) : Used L R a false y y := by
  simp [Used]

theorem of_member {L : ℕ} {z} (hz : z ∈ sequence L (R+1) (a+1) y) :
    Used L R a true y z.2 := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz
  have hi' : i < Outer.length L (R+1) (a+1) := by rwa [Outer.length_eq] at hi
  have hu := Outer.sequence_at (R+1) (a+1) y hi'
  rw [List.getElem?_eq_getElem hi,he] at hu
  exact ⟨i,hi',congrArg Prod.snd (Option.some.inj hu).symm⟩

namespace Bank.All

theorem located (h : Fin (digits A C x)) (ht : Used (L x) R a dual (inputTime h) t) :
    ∃ u : Fin (outer R a dual x), angle h u = t := by
  cases dual with
  | false =>
    simp only [Used,Bool.false_eq_true,if_false] at ht
    refine ⟨⟨0,by simp [outer]⟩,?_⟩
    simp only [angle,Bool.false_eq_true,if_false,ht]
  | true =>
    rw [Used,if_pos rfl] at ht
    obtain ⟨i,hi,he⟩ := ht
    refine ⟨⟨i,by simpa [outer] using hi⟩,?_⟩
    rw [angle,if_pos rfl]
    exact he

theorem locate_digit {s : ℕ} (e : s = 2^bits (L x) countPower (d x))
    (j : Fin (p A C x+2))
    (ht : Used (L x) R a dual (Retained.weight (p A C x) j * s / d x) t) :
    ∃ u : Fin (outer R a dual x), angle (A:=A) (C:=C) (Retained.printedIndex j) u = t := by
  apply located (A:=A) (C:=C) (Retained.printedIndex j)
  change Used (L x) R a dual
    (PulseSlot.Signed.weights (p A C x) (Retained.printedIndex j) * ((2^bits (L x) countPower (d x):ℕ):ℝ) / d x) t
  rw [Retained.printed_weight,← e]
  exact ht

end Bank.All
end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Pulse Slot Tape Blocks
section

/-! Link each used real time to a physical bank row. Row indices are
the outer product counters and the columns are the inner pulse counters. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress
open PaddedPhysical (countPower repetitions)
open HaarFinalParam (bits)
open PulseGrid (traceTimes quality clockDepth)
open PulseCompact.Program (Resolution)
variable {A C R B a t : ℝ} {dual : Bool} {x L D s : ℕ}

abbrev TapeData := ℕ → ℕ → ℕ → ℝ

def ReadsAt (L D : ℕ) (a R : ℝ) (dual : Bool) (y : ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, Used L R a dual y t →
    |t| ≤ ((2^bits L countPower D:ℕ):ℝ)/D ∧
    ∃ u : ℕ, u < (if dual then Outer.length L (R+1) (a+1) else 1) ∧
      (if dual then Outer.time L (R+1) (a+1) y u else y) = t ∧
      ∀ i < (PaddedPhysical.schedule L dual t).length,
        Resolution (clockDepth a (quality ((R+1+1+1+1)+1) a countPower) L countPower)
          (f u i) (traceTimes L dual t (PaddedTime.scale t (repetitions L (R+1+1+1+1) a)) i)

def Supplies (L D : ℕ) (A C a : ℝ) (dual : Bool) (f : TapeData) : Prop :=
  ∀ j : Fin (timePrecision L A C+2),
    ReadsAt L D a (A+1+1) dual
      (Retained.weight _ j * ((2^bits L countPower D:ℕ):ℝ) / D) (f j.val)

theorem Supplies.row {f : TapeData} (h : Supplies L D A C a dual f)
    (hs : s = 2^bits L countPower D) (j : Fin (timePrecision L A C+2)) :
    ReadsAt L D a (A+1+1) dual (Retained.weight _ j * s / D) (f j.val) := by
  subst s
  exact h j

namespace Bank.All

def readTape {x : ℕ} (s : Fin (cells A C R a dual x) → ℝ) : TapeData :=
  fun j u => if hj : j < digits A C x then if hu : u < outer R a dual x then
    lookup s ⟨j,hj⟩ ⟨u,hu⟩ else fun _ => 0 else fun _ => 0

theorem supplies {x : ℕ} {s : Fin (cells A C (A+1+1) a dual x) → ℝ}
    (he : accuracy B a = A+1+1+1+1+1) (hl : 240 ≤ All.L x) (hd : 1 ≤ d x)
    (h : Reads A C (A+1+1) B a dual x s) :
    Supplies (All.L x) (d x) A C a dual (readTape s) := by
  intro j t ht
  obtain ⟨u,hu⟩ := locate_digit (A:=A) (C:=C) (x:=x) rfl j ht
  let b : Fin (digits A C x) := Retained.printedIndex j
  have heq : inputTime (A:=A) (C:=C) (x:=x) b =
      Retained.weight _ j * ((2^bits (All.L x) countPower (d x):ℕ):ℝ) / d x := by
    unfold inputTime b p
    rw [Retained.printed_weight]
  subst t
  refine ⟨angle_bound hl hd b u,u.val,u.isLt,?_,?_⟩
  · rw [← heq]
    rfl
  intro i hi
  have hc := at_pulse h b u i hi
  rw [he] at hc
  rw [readTape,dif_pos (show j.val < digits A C x from b.isLt),dif_pos u.isLt]
  exact hc

end Bank.All
end FourierSchur.OriginalAlphabet.PulseAddress

end
end

-- Pulse Slot Use Dense
section

/-! Require only those padded calls that occur in the printed outer product. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.OriginalAlphabet.VacuumGrid.OnTape
open OriginalAlphabet.PulseAddress (Used direct of_member)
open Model PulseGrid PulseCompact PulseCoordinate BitCircuit ShearGatesDigits Finset
open HaarLoops HaarPulse HaarPulse.Pulse HaarQuadrature HaarDynamics FockUnitary Tableaux
open scoped Classical Real TensorProduct InnerProductSpace
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] realNormed
variable {k l g r κ n : ℕ}

open HaarFinalParam
open PaddedPhysical (countPower SetZero)
variable {j K L d price : ℕ} {A a y : ℝ}

theorem finite_restricted
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ g*r) (dual : Bool)
    (hy : |y| ≤ ((g*r:ℕ):ℝ)/d)
    (hf : ∀ t : ℝ, Used L A a dual y t →
      finiteTrajectory.{0} hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ restrictedPrice k l g r L d price a A ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (g*r:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by
  intro e
  have hb (t : ℝ) (ht : Used L A a dual y t) :=
    finite_block (k:=k) (l:=l) (A:=A+1+1) hg hr hL ha (by linarith) hD hk hk' dual t (hf t ht)
  cases dual
  · obtain ⟨M,hw,V,hV,hv⟩ := hb y (direct _ _ _ _)
    refine ⟨M,hw,V,hV.trans (block_le_price hL),?_⟩
    intro x hx hn
    exact (hv x hx hn).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  · let p := sequence L (A+1) (a+1) y
    have hs' := (chosen_regime hL ha hD hg hr).2.1
    obtain ⟨hp,_⟩ := sequence_cost hL hd e hy (A+1) (a+1)
    obtain ⟨M,hw,V,hV,hv⟩ := sequence_circuit (k:=k) (l:=l) e hj h p
      (fun z hz => hb z.2 (of_member hz))
    refine ⟨M,hw,V,hV.trans (Nat.mul_le_mul_right _ hp),?_⟩
    intro x hx hn
    have hprog := (contraction_program h hL hd e hs' hy (bill_exponent he) x hn).2.2
    exact (adjust e hw V x (Duhamel.evolve (pulseFlow k l h) p 1 x) _).trans
      ((add_le_add (hv x ⟨hx,hn⟩) hprog).trans (error_sum hL he hp))

theorem finite_original
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(g*r:ℕ)/d) t →
      finiteTrajectory.{0} hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    let hw := width_le hg hr
    let f := fun v => data k l e (pad k l (inside (h.trans hw)) hw v)
    ∃ M, ∃ hp : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      V.length ≤ restrictedPrice k l g r L d price a A ∧
      ∀ v : HaarPair.Space k l j d, ‖v‖ = 1 →
        ‖defect V hp (f v) (f (QueryPrecision.evolution (interaction k l j d dual) d x v))‖ ≤
          Real.exp (-A*L) := by
  intro e hw f
  have hs : 0 < g*r := hd.trans hw
  obtain ⟨M,hp,V,hV,hv⟩ := finite_restricted (k:=k) (l:=l)
    hg hr hL ha hA hd hD hk hk' he hj (h.trans hw) dual (PaddedTime.rescale hx (g*r) d) hf
  refine ⟨M,hp,V,hV,?_⟩
  intro v hn
  have hu := hv (pad k l (inside (h.trans hw)) hw v) (pad_setZero _ hw v) ((pad_norm _ hw v).trans hn)
  rw [exact_evolution _ hw hs] at hu
  exact hu

end FourierSchur.OriginalAlphabet.VacuumGrid.OnTape

end
end

-- Pulse Slot Use Sparse
section

/-! Require only those padded calls that occur in the printed outer product. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSparseSample.OnTape
open OriginalAlphabet.PulseAddress (Used direct of_member)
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

theorem restricted_circuit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (he : (2*bill A a)^2 ≤ L)
    (hd : 1 ≤ D) (hj : 1 ≤ j) (h : j ≤ 2^p*1) (dual : Bool)
    (hy : |y| ≤ ((2^p*1:ℕ):ℝ)/D)
    (hf : ∀ t : ℝ, Used L A a dual y t →
      finiteTrajectory.{0} hg hr k l (A+1+1+1) (designCoefficient a) price dual t) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower D) ≤ M, ∃ V : Circuit M,
      V.length ≤ specificPrice k l L D price a A ∧
      ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (2^p*1:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by
  intro e
  have hb (t : ℝ) (ht : Used L A a dual y t) :
      ∃ M, ∃ hw : dataSize k l (bits L countPower D) ≤ M, ∃ V : Circuit M,
        V.length ≤ 2*walkPrice k l L D a + price ∧
        ∀ x : States k l (2^p) 1, SetZero x → ‖x‖ = 1 →
          ‖defect V hw (data k l e x)
            (data k l e (target k l (2^p) 1 dual t x))‖ ≤ Real.exp (-(A+1+1)*L) := by
    obtain ⟨M,hw,V,hV,hv⟩ := finite_block (k:=k) (l:=l) hg hr hL dual t (hf t ht)
    refine ⟨M,hw,V,hV,fun x hx hn => (hv x hx hn).trans ?_⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  cases dual
  · obtain ⟨M,hw,V,hV,hv⟩ := hb y (direct _ _ _ _)
    refine ⟨M,hw,V,?_,fun x hx hn => (hv x hx hn).trans ?_⟩
    · exact hV.trans ((Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_left _ (pow_pos (show 0 < L by omega) _)))
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · let q := OriginalAlphabet.sequence L (A+1) (a+1) y
    have hs' := (chosen_regime hL ha hD hg hr).2.1
    obtain ⟨hp,_⟩ := sequence_cost hL hd e hy (A+1) (a+1)
    obtain ⟨M,hw,V,hV,hv⟩ := sequence_circuit (k:=k) (l:=l) e hj h q
      (fun z hz => hb z.2 (of_member hz))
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
    (hf : ∀ t : ℝ, Used L A a dual (x*(2^p*1:ℕ)/D) t →
      finiteTrajectory.{0} hg hr k l (A+1+1+1) (designCoefficient a) price dual t) :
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

end FourierSchur.PulseSparseSample.OnTape

end
end

-- Pulse Slot Tape Literal
section

/-! A single binary two-index machine prints the literal list inserted at
the front of either physical sort. The elapsed level and address, including
both occurrences of the sign place, are input fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6100
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open Clock (Aux feed)
open PulseCompact (clock clockWord)
open SmallUniform (indexed)

def clocks (B a : ℝ) := ∀ x : ℕ, ℕ → Circuit (ticks B a x+2)

def exactRow {n : ℕ} (Q : Circuit (n+2)) (t : ℝ) (s : ℝ) : Prop :=
  |s| ≤ 1 ∧ clock n s = s ∧ |s-t| ≤ ((2:ℝ)^n)⁻¹ ∧
    Q = Clock.circuit (BitCircuit.code (clockWord n s))

theorem literal (A C R B a : ℝ) (dual : Bool) :
    ∃ D : clocks B a,
      Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (indexed D) ∧
      Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (fun z => dagger (indexed D z)) ∧
      (∀ x i, 1 ≤ (D x i).length) ∧
      ∀ x, 240 ≤ L x → 1 ≤ d x → ∀ i, ∃ s,
        exactRow (D x i) (value A C R B a dual x i) s := by
  let k := slope B a
  have hk : 0 < k := Nat.succ_pos _
  let lvl := fun z : ℕ => off z.unpair.1
  have hl : Fast lvl := off_fast.comp TMPair.unpair.fst
  let n := fun q : Aux => k * (q.1.val+1)
  have hn : Small n := (Small.const k).mul Digit.level_small
  have he (z : ℕ) : lvl z ≤ n (feed lvl z) :=
    (Nat.le_succ (lvl z)).trans (Nat.le_mul_of_pos_left _ hk)
  obtain ⟨v,hv,hreal⟩ := Clock.machine hn (printable A C R B a dual)
  let D : clocks B a := fun x i => Clock.load (ticks B a x+2) (v (⟨off x⟩,Nat.pair x i))
  have hu : Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (indexed D) := by
    have ht := Clock.uniform hl (hn.add (Small.const 2)) hv
      (fun z => (he z).trans (Nat.le_add_right _ _))
    have hh : indexed D =
        (fun z => Clock.load (ticks B a z.unpair.1+2) (v (feed lvl z))) := by
      funext z
      simp only [indexed,D,Nat.pair_unpair]
      rfl
    rw [hh]
    exact ht
  refine ⟨D,hu,TMAdjoint.uniform_dagger hu,?_,?_⟩
  · intro x i
    exact (Nat.succ_pos _).trans_le (Clock.length _).1
  intro x hx hd i
  have hp := hreal (⟨off x⟩,Nat.pair x i)
  rw [data_at] at hp
  let w := v (⟨off x⟩,Nat.pair x i)
  have hw : |w| ≤ 2^ticks B a x := hp.1
  refine ⟨Clock.read (ticks B a x) w,(Clock.fixed hw).1,(Clock.fixed hw).2,
    hp.2 (value_bound A C R B a dual hx hd i),?_⟩
  rw [Clock.word]
  rfl

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Tape Dense
section

/-! The original-alphabet interaction uses only the rows addressed
by the retained digit and the chronological parity index. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.WithBank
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

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

theorem original_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : originalThreshold A C ≤ L) (hd : (D:ℝ) ≤ Real.exp (C*L))
    (hs : rowTensor r L (growth C) (A+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D)
    (dual : Bool) (hx : |x| ≤ 1)
    {f : ℕ → ℕ → ℝ} (hf : ReadsAt L D (growth C) A dual (x * ((g*r:ℕ):ℝ) / D) f) :
    specific k l j D dual x (originalPrice K k l g r L D A C 0 0 P 0 0) (Real.exp (-A*L)) := by
  obtain ⟨hT',he⟩ := max_le_iff.mp ht
  have hready := (alphabet_ready hT').2
  have hD := hj.trans hj'
  by_cases hv : ∃ v : HaarPair.Space k l j D, ‖v‖ = 1
  · obtain ⟨v,hv⟩ := hv
    have limits := lengths v (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
    have hc := (chosen_regime hready.1 (le_max_right C _) (growth_bound hd) hg hr).2.2
    let W := pulseLimit K k l g r L countPower D (growth C) (A+1+1+1+1+1) 0 0 P 0 0
    obtain ⟨M,h,V,hV,herr⟩ := VacuumGrid.OnTape.finite_original (price:=W) (k:=k) (l:=l)
      hg hr hready.1 (le_max_right C _) hA hD (growth_bound hd)
      (hc k j hj' hk limits.1) (hc l j hj' hl limits.2) he hj hj' dual hx
      (by
        intro t ht
        obtain ⟨hu,u,_,_,htime⟩ := hf t ht
        rw [← size_eq hg hr] at hu
        exact Playback.dense_from_tensor.{0} hg hr (le_max_right C _) (by linarith : 0 < A+1+1+1)
          hready (growth_bound hd) hD hs (coefficient_lower _) hk hl dual false t hu (f u) htime)
    let e := size_eq hg hr
    let hi := hj'.trans (width_le hg hr)
    refine ⟨M,original_room e hi h,unpadCircuit e hi h V,?_,?_⟩
    · rw [unpad_length]
      exact hV
    intro w hw
    rw [unpad_norm]
    exact herr w hw
  · exact ⟨rawBits k l j,le_rfl,[],Nat.zero_le _,fun w hw => (hv ⟨w,hw⟩).elim⟩

theorem retained_from_tensor (hg : g = Moments.groupCount K (bits L countPower D))
    (hr : r = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (ht : finalThreshold A C ≤ L)
    (hd : 2^bits L countPower D ≤ K) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hK : (K:ℝ) ≤ Real.exp (C*L))
    (hs : rowTensor r L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hbank : Supplies L D A C (growth C) dual bank) :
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
  obtain ⟨M,hw,V,hV,hv,_⟩ := Retained.OnTape.physical.{ι} hj' (hj.trans hj') hL dual hD hc
    (fun i => original_from_tensor hg hr (by linarith : 0 < A+1+1) ho hD hs hk hl hj hj' dual
      (Retained.weight_bound _ i) (hbank.row (size_eq hg hr) i))
  have hcost := retained_cost hg hr hd hk hl hA ht (hj.trans hj') hD hK 0 0 P 0 0
  have hz : unitBound b L (A+1+1) C 0 0 P 0 0 = ⌈P⌉₊ := by
    unfold unitBound
    dsimp only
    rw [substitute_price]
  refine ⟨M,hw,V,hv,hV.trans ?_,hcost.2⟩
  rw [← hz]
  exact hcost.1

end FourierSchur.PulseSlot.WithBank

end
end

-- Pulse Slot Tape Sparse
section

/-! The original-alphabet interaction uses only the rows addressed
by the retained digit and the chronological parity index. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.WithBank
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

open OriginalAlphabet.PulseAddress (Supplies ReadsAt TapeData)
variable {bank : TapeData}

theorem retained_small (hA : 0 < A) (ht : sparseStart A C ≤ L)
    (hs : K < 2^bits L countPower D) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : rowTensor 1 L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hbank : Supplies L D A C (growth C) dual bank) :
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
  obtain ⟨M,hw,V,hV,hv,_⟩ := Retained.OnTape.physical.{ι}
    (B:=PulseSparseSample.specificPrice k l L D n a (A+1+1)) hj' (hj.trans hj') hL.1 dual hD hc (by
      intro i
      refine PulseSparseSample.OnTape.specific (price:=n) hg.symm hr hL.1 ha
        (growth_bound hD) he hj hj' dual (Retained.weight_bound _ i) ?_
      intro t ht
      obtain ⟨hy,u,_,_,hsample⟩ := hbank.row (size_eq hg.symm hr) i t ht
      rw [← size_eq hg.symm hr] at hy
      exact Playback.sparse_from_tensor.{0} hs hK hk hl hg.symm hr ha
        (by linarith : 0 < A+1+1+1+1+1) hL (growth_bound hD) (growth_bound hK')
        (coefficient_lower a) (hj.trans hj') hu dual t hy (bank i.val u) hsample)
  have hcost := PulseSparseSample.time_charge (A:=A+1+1) (P:=P) (price:=n)
    hk hl hK ha (growth_bound hD) (hj.trans hj') hL.1 hR hL.2.1 hK' le_rfl
    (PulseSparseSample.retained_digits hL.1 hc) A
  exact ⟨M,hw,V,hv,hV.trans hcost.1,hcost.2⟩

end FourierSchur.PulseSlot.WithBank

end
end
