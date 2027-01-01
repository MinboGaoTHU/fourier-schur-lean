import Reference.PulseCircuits.PhysicalGuard
import Reference.PulseCircuits.VisitPayment
import Reference.PulseCircuits.Run
import Reference.PulseGeneration.EdgePhysical
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.Gaussian.StatePreparation
import Reference.PulseCircuits.MaskWidth

-- Pulse Slot Restrict Rounding
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rounding the retained input directly on the original width-restricted words. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

theorem rounding (hj : j ≤ D) (hd : 1 ≤ D) (hL : 240 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (dual : Bool)
    {t : ℝ} (ht : |t| ≤ 1) (v : Raw p w K j D) :
    ‖act dual (digitalTime L A C t) v - act dual t v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by sorry

theorem adjust (hj : j ≤ D) (hd : 1 ≤ D) (hL : 240 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (A : ℝ) (dual : Bool)
    (f : Raw p w K j D →ₗᵢ[ℂ] Space n) (e : n ≤ M)
    (u : Bits (timePrecision L A C+2)) (v : Raw p w K j D) (t : ℝ)
    (ht : v ≠ 0 → |t| ≤ 1 ∧ Retained.bits (timePrecision L A C) t = u)
    (z : Space M)
    (hz : ‖z - ReachPad e (f (act dual (value (timePrecision L A C) u) v))‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L)) :
    ‖z - ReachPad e (f (act dual t v))‖ ≤ ‖v‖ * Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compose the actual digits before quantifying over the reference, mask,
time and input. The same error bound holds for the inverse gate list. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

def retained (Z : Circuit s) (d q B L : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (A C : ℝ) : Prop :=
  let b := timePrecision L A C
  let f := rawMap h hw hc
  ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    budget Z (d+1) U ((b+2)*q) ((b+2)*(22*B)) ∧
    budget (dagger Z) (d+1) (dagger U) ((b+2)*q) ((b+2)*(22*B)) ∧
    ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → Raw p w K j D),
      (∀ i u, v i u ≠ 0 → |x i u| ≤ 1 ∧ Retained.bits b (x i u) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let w' := fun i u => act dual (x i u) (v i u)
      let e' := Nat.add_le_add_left e (b+2)
      let ef := fun i => ‖defect U e' (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e' (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem join {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hj : j ≤ D) (hd : 1 ≤ D) (hL : 240 ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hr : Retained.coefficient A C ≤ L)
    (hb : ∀ i : Fin (timePrecision L A C+2),
      single Z d q B h hw hc dual (Retained.weight _ i) (Real.exp (-(A+1+1)*L))) :
    retained.{ι} Z d q B L h hw hc dual A C := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Invoke the contraction sequence precisely at rows read from the clock
tape. Use the same printed records for different masks and word lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

def invoked (Z : Circuit s) (d q B p w K L D : ℕ) (A C : ℝ)
    (dual : Bool) : Prop :=
  ∀ i : Fin (timePrecision L A C+2), ∀ y,
    Used L (A+1+1) (growth C) dual
      (Retained.weight _ i * ((2^p*2^w:ℕ):ℝ)/D) y →
    cleanBlock.{0} Z d q K p w B dual y (Real.exp (-(A+1+1+1+1)*L))

theorem assemble (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hf : invoked Z d q B p w K L D A C dual) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    let e := earlier L (A+1+1) (growth C) dual
    retained.{ι} Z d (e*q) (cost K p w L B (A+1+1) (growth C)) L
      (hj'.trans hw) hw hc dual A C := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the real digital pulse samples at every requested outer time. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

theorem dense_rows (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hs : solved Z (2^w) L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    invoked Z 1 (copied L (2^p) (growth C) (innerGoal A))
      (blockOrdinary K p w L D (growth C) (A+1+1)) p w K L D A C dual := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Sparse
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sparse implementation uses tK row visits, even with inactive words. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

theorem sparse_rows (hs : K < 2^p) (hK : 0 < K)
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hd : 1 ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hz : solved Z 1 L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    invoked Z 2 (Visit.Sparse.slots K L (growth C) (innerGoal A))
      (Flex.digitCost K p L D (growth C) (A+1+1)) p 0 K L D A C dual := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Tariff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single ordinary-gate polynomial, valid on either side of K=s. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

def overhead (n : ℕ) (P : Polynomial ℕ) :=
  let X := (Polynomial.X : Polynomial ℕ)
  X^2*(22*(X^n*(2*(22*((X^2+1)*(4*(X^2+1)^4)))+
    (2*(5000*(X^2+2))+22*P))))

def poly (A C : ℝ) :=
  let a := growth C
  overhead (bill (A+1+1) a) (chargePolynomial a (A+1+1+1+1) + Flex.costPoly a (A+1+1))

theorem aggregate (P : Polynomial ℕ) (n : ℕ) (b r f c : ℕ)
    (hb : b ≤ L^2) (hr : r ≤ 22*K*((L^2+1)*(4*(L^2+1)^4)))
    (hf : f ≤ K*(5000*(L^2+2))) (hc : c ≤ 22*(K*P.eval L)) :
    b*(22*(L^n*(2*r+(2*f+c)))) ≤ K*(overhead n P).eval L := by sorry

theorem rate (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hb : B ≤ 22*(K*(chargePolynomial (growth C) (A+1+1+1+1) +
      Flex.costPoly (growth C) (A+1+1)).eval L)) :
    (timePrecision L A C+2)*(22*cost K p w L B (A+1+1) (growth C)) ≤ K*(poly A C).eval L := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Rates
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialize the common rate in both size regimes. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

theorem dense_rate (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hs : 2^bits L countPower D ≤ K) :
    let a := growth C
    let b := blockOrdinary K p w L D a (A+1+1)
    (timePrecision L A C+2)*(22*cost K p w L b (A+1+1) a) ≤ K*(poly A C).eval L := by sorry

theorem sparse_rate (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 1 = Moments.groupSize K (bits L countPower D))
    (hA : 0 < A) (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hs : K < 2^p) (hk : 0 < K) :
    let a := growth C
    let b := Flex.digitCost K p L D a (A+1+1)
    (timePrecision L A C+2)*(22*cost K p 0 L b (A+1+1) a) ≤ K*(poly A C).eval L := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Count
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Translate the physical chronological visits to the section 6 library,
including the reverse of the list. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (transcript controls parts)

def paid (Z : Circuit s) (L : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (A C : ℝ) : Prop :=
  let b := timePrecision L A C
  let f := rawMap h hw hc
  let price := K*(poly A C).eval L
  let lib := parts Z (interactionBlock K L D) (Visit.controls K L D)
  let vs := transcript K L D A C dual
  ∃ M, ∃ e : width (Pair p w K) ≤ M, ∃ U : Circuit (b+2+M),
    (∃ u ≤ price, Billed lib U u vs ∧ Billed lib (dagger U) u vs) ∧
    U.length ≤ price + vs.length * (22^(Visit.controls K L D)*Z.length) ∧
    (dagger U).length = U.length ∧
    ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → Raw p w K j D),
      (∀ i u, v i u ≠ 0 → |x i u| ≤ 1 ∧ Retained.bits b (x i u) = u) →
      HasSum (fun i => ∑ u, ‖v i u‖^2) 1 →
      let w' := fun i u => act dual (x i u) (v i u)
      let e' := Nat.add_le_add_left e (b+2)
      let ef := fun i => ‖defect U e' (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger U) e' (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem pay {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hz : retained.{ι} Z d q B L h hw hc dual A C)
    (hu : d+1 = Visit.controls K L D)
    (hq : (timePrecision L A C+2)*q = (Visit.calls K L D A C dual).length)
    (hb : (timePrecision L A C+2)*(22*B) ≤ K*(poly A C).eval L) :
    paid.{ι} Z L h hw hc dual A C := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Installed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both group sizes use the same form of direct-sum interaction and
the charges are on the entire chronological list of tensor visits. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (transcript controls parts)

theorem install (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hk : 0 < K) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hz : solved Z (interactionGroup K L D) L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    paid.{ι} Z L (hj'.trans hw) hw hc dual A C := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Restrict Interaction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retained original-alphabet evolution on the direct sum of every mask,
active word and unused letter, with both gate lists and (7.1). The
chronological sample printer is uniform in the binary size request. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Restrict
open Model BitCircuit PulseGrid RoutingRecord PulseRoute
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarTail HaarLoops HaarDynamics
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w k l K j d n M b s L B q : ℕ} {a A δ : ℝ}

open Visit (budget)
open PulseCompact
variable {Z : Circuit s}

open PaddedPhysical (countPower)
open HaarFinalParam (bits power)
variable {D : ℕ}

variable {C : ℝ} {dual : Bool} {t : ℝ}
open OriginalAlphabet.Retained (value coherent_reference input)

universe ι

open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (transcript controls parts)

open Visit.Printer
open PulseAddress.Bank
open WithBank (aim aim_le)
variable {σ : ℝ}

theorem interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := growth C
    let B := Tape.inner (A+1)
    let T := aim A a
    A ≤ T ∧
    ∃ Q : All.clocks B a, Outputs T C dual Q ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal T) F s
           let V := Visit.Printer.print T C dual Q x
           ∀ ht : allSizes T C ≤ L, ∀ hx : 0 < K, 1 ≤ D →
             ∀ hD : (D:ℝ) ≤ Real.exp (C*L), (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (innerGoal T) ∧
             ∃ t : TapeValues T C dual x,
               All.Copies T C (T+1+1) dual Q x t ∧ PerVisit T C dual Q x hx t ∧
               Supplies L D T C a dual (All.readTape t) ∧
               V.length + (dagger V).length ≤ K*(clockBudget T C B).eval L ∧
               Ledger K L D T C dual ∧ fitsInvoice K L D T C dual ∧
               ∀ (p w j : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
                 (hr : 2^w = Moments.groupSize K (bits L countPower D)),
                 1 ≤ j → ∀ hj : j ≤ D,
                 let hw := width_le hg hr
                 let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj
                 paid.{ι} U L (hj.trans hw) hw hc dual T C := by sorry

end FourierSchur.PulseSlot.Variable.Restrict

end
end

-- Pulse Slot Physical Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Time digit errors are summed in chronological order with no
rescaling of inactive branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open PulseCompact (defect)
variable {E : Type} [Norm E]

theorem bit_error (f : E → Space n) (hf : ∀ v, ‖f v‖ = ‖v‖) (z : E) (hz : f z = ket (zeros n)) (hz' : ‖z‖ = 1)
    (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v) (hrest : ∀ t, T t z = z)
    (w : ℝ) (U : Circuit (n+a))
    (hu : ∀ v, ‖defect U (Nat.le_add_right n a) (f v) (f (T w v))‖ ≤ ‖v‖*δ)
    (v : E) (flag : Bool) :
    ‖branch n a U flag (Model.clean n (n+a) (f v)) -
      Model.clean n (n+a) (f (T (if flag then w else 0) v))‖ ≤ ‖v‖*δ := by sorry

theorem series_error (f : E → Space n) (hf : ∀ v, ‖f v‖ = ‖v‖) (z : E) (hz : f z = ket (zeros n)) (hz' : ‖z‖ = 1)
    (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v) (hrest : ∀ t, T t z = z)
    (hadd : ∀ s t v, T (s+t) v = T s (T t v)) (hn : ∀ s v, ‖T s v‖ = ‖v‖)
    (w : Fin p → ℝ) (U : Fin p → Circuit (n+a))
    (hu : ∀ i v, ‖defect (U i) (Nat.le_add_right n a) (f v) (f (T (w i) v))‖ ≤ ‖v‖*δ)
    (v : E) (t : Bits p) (is : List (Fin p)) :
    ‖serial n a U t is (Model.clean n (n+a) (f v)) -
      Model.clean n (n+a) (f (T (angle w t is) v))‖ ≤ ‖v‖*(is.length*δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Query Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Align a two’s-complement query with a more precise pulse table. Read the sign wire twice, each time with the same final negative unit pulse. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}

def liftDigit (h : b ≤ P) : Fin (b+1+2) → Fin (P+2) :=
  Fin.append (fun i : Fin (b+1) => Fin.castAdd 1 (⟨P-b+i.val,by omega⟩ : Fin (P+1)))
    (fun _ : Fin 2 => Fin.natAdd (P+1) (0 : Fin 1))

theorem digit_weight (h : b ≤ P) (i : Fin (b+1+2)) :
    weight P (liftDigit h i) = weights b i := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Digit Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All pieces of an addressed time digit come from the input word,
with arbitrary gate-entry precision passed unchanged to the subprogram. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_eq)
open OriginalAlphabet.GridPrinter (fadd)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range)
open OriginalAlphabet
variable {N P W : ℕ → ℕ} {F : ∀ x, Circuit (N x + W x)}

theorem play_uniform (hn : Fast N) (hp : Fast P) (hw : Fast W) {I : ∀ z, Fin (P z)}
    (hi : Fast (fun z => (I z).val)) (h : ∀ z, 0 < N z)
    (hF : Uniform parameters _ F) :
    Uniform parameters (fun z => P z+(N z+(N z+W z)))
      (fun z => play (h z) (W z) (I z) (F z)) := by sorry

def digit (h : 0 < p) (i : ℕ) : Fin p := ⟨i%p,Nat.mod_lt _ h⟩

theorem digits (h : 0 < p) : (List.range p).map (digit h) = List.finRange p := by sorry

def line (h : 0 < n) (hp : 0 < p) (a : ℕ) (U : ℕ → Circuit (n+a)) (i : ℕ) :=
  play h a (digit hp i) (U i)

theorem line_eq (h : 0 < n) (hp : 0 < p) (U : ℕ → Circuit (n+a)) :
    (List.range p).flatMap (line h hp a U) =
      stage h a (fun i : Fin p => U i) (List.finRange p) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Table
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Accuracy at the emitted precision, on each retained signed word,
without a physical control on the embedded tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open PulseCompact (defect)
variable {E : Type} [Norm E]

open OriginalAlphabet.Retained (value weight)

theorem table_error (f : E → Space n) (hf : ∀ v, ‖f v‖ = ‖v‖) (z : E) (hz : f z = ket (zeros n)) (hz' : ‖z‖ = 1)
    (T : ℝ → E → E) (h₀ : ∀ v, T 0 v = v) (hrest : ∀ t, T t z = z)
    (hadd : ∀ s t v, T (s+t) v = T s (T t v)) (hn : ∀ s v, ‖T s v‖ = ‖v‖)
    (hp : 0 < n) (U : Fin (p+2) → Circuit (n+a))
    (hu : ∀ i v, ‖defect (U i) (Nat.le_add_right n a) (f v) (f (T (weight p i) v))‖ ≤ ‖v‖*δ)
    (v : E) (t : Bits (p+2)) (ψ : Space (p+2+(n+(n+a))))
    (hψ : split (front (p+2) (n+(n+a))) ψ t = ReachPad (Nat.le_add_right n (n+a)) (f v)) :
    ‖split (front (p+2) (n+(n+a))) (run (stage hp a U (List.finRange (p+2))) ψ) t -
      ReachPad (Nat.le_add_right n (n+a)) (f (T (value p t) v))‖ ≤ ‖v‖*((p+2:ℕ)*δ) := by sorry

theorem table_bill (hn : 0 < n) {U : Fin p → Circuit (n+a)}
    (hb : ∀ i, budget Z d (U i) q B) :
    let V := stage hn a U (List.finRange p)
    budget Z d V (p*q) (p*(14*n+B)) ∧
    budget (dagger Z) d (dagger V) (p*q) (p*(14*n+B)) ∧
    V.length = p*(14*n)+∑ i, (U i).length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Query Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Run the signed selection on the original clock. The addresses need not be disjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}

def scan (hn : 0 < n) (a : ℕ) (U : Fin (b+1+2) → Circuit (n+a))
    (is : List (Fin (b+1+2))) :=
  is.flatMap fun i => play hn a (addresses b i) (U i)

theorem scan_at (hn : 0 < n) (a : ℕ) (U : Fin (b+1+2) → Circuit (n+a))
    (is : List (Fin (b+1+2))) (v : Space (2*b+4+(n+(n+a)))) (t : Bits (2*b+4)) :
    split (front (2*b+4) (n+(n+a))) (run (scan (b:=b) hn a U is) v) t =
      serial n a U (t ∘ addresses b) is (split (front (2*b+4) (n+(n+a))) v t) := by sorry

theorem scan_budget (hn : 0 < n) {U : Fin (b+1+2) → Circuit (n+a)}
    (hb : ∀ i, budget Z d (U i) q B) (is : List (Fin (b+1+2))) :
    budget Z d (scan (b:=b) hn a U is) (is.length*q) (is.length*(14*n+B)) := by sorry

theorem scan_length (hn : 0 < n) (U : Fin (b+1+2) → Circuit (n+a)) (is : List (Fin (b+1+2))) :
    (scan (b:=b) hn a U is).length = is.length*(14*n)+(is.map (fun i => (U i).length)).sum := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Family
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The entire controlled time table and its inverse are printed at
the final output cost, including when the inner circuit has length zero. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 290000
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Select
open Model Control GridFlagAux
open DigitalPulse.Edge
open NandCompiler (ket zeros)
open PulseCompact (beside)
open OriginalAlphabet.Retained (front)
open Visit (budget)
open scoped Classical Real
variable {n a b j k l m p s d q B : ℕ} {Z : Circuit s} {δ : ℝ}

open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_eq)
open OriginalAlphabet.GridPrinter (fadd)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range)
open OriginalAlphabet
variable {N P W : ℕ → ℕ} {F : ∀ x, Circuit (N x + W x)}

variable {V : ∀ i, ℕ → Circuit (N i+W i)}

def table (hn : ∀ i, 0 < N i) (_hp : ∀ i, 0 < P i) (V : ∀ i, ℕ → Circuit (N i+W i))
    (i : ℕ) :=
  stage (hn i) (W i) (fun j : Fin (P i) => V i j.val) (List.finRange (P i))

theorem table_uniform (hN : Fast N) (hP : Fast P) (hW : Fast W)
    (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 < P i)
    (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters (fun i => P i+(N i+(N i+W i))) (table hn hp V) := by sorry

theorem table_inverse (hN : Fast N) (hP : Fast P) (hW : Fast W)
    (hn : ∀ i, 0 < N i) (hp : ∀ i, 0 < P i)
    (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters (fun i => P i+(N i+(N i+W i))) (fun i => dagger (table hn hp V i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Select

end
end

-- Pulse Slot Physical Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All retained-time digits use one ordered data register. The
reindexing is a mathematical change of representation of the inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

def dataWidth (K p w : ℕ) := dataSize K K (digits p w)

theorem positive (hk : 0 < K) (p w : ℕ) : 0 < dataWidth K p w := by sorry

def packet (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    Restrict.Raw p w K j D →ₗᵢ[ℂ] Space (dataWidth K p w) :=
  (transport (wires K p w).symm).toLinearIsometry.comp (rawMap h hw hc)

theorem packet_zero (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) :
    packet h hw hc (Blank.vacuum p w K j D) = ket (zeros _) := by sorry

def valid (Z : Circuit s) (d q B : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (δ : ℝ)
    (U : Fin (b+2) → Circuit (dataWidth K p w+u)) : Prop :=
  ∀ i, budget Z d (U i) q B ∧ ∀ v, ‖defect (U i) (Nat.le_add_right _ u) (packet h hw hc v)
    (packet h hw hc (act dual (weight b i) v))‖ ≤ ‖v‖*δ

theorem simultaneous {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hs : ∀ i : Fin (b+2), Restrict.single Z d q B h hw hc dual (weight b i) δ) :
    ∃ u, ∃ U : Fin (b+2) → Circuit (dataWidth K p w+u), valid Z d q B h hw hc dual δ U := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Specialize the two-branch estimate to the empty raw pair and the
operator on occupied masks, retaining the signed time word. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

open Retained (front)
theorem accuracy {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hk : 0 < K) {U : Fin (b+2) → Circuit (dataWidth K p w+u)}
    (hu : valid (u:=u) (b:=b) Z d q B h hw hc dual δ U) :
    let n := dataWidth K p w
    let f := packet h hw hc
    let V := Select.stage (positive hk p w) u U (List.finRange (b+2))
    let e := Nat.le_add_right n (n+u)
    ∀ (r : Bits (b+2)) v (ψ : Space (b+2+(n+(n+u)))),
      Model.split (front (b+2) (n+(n+u))) ψ r = ReachPad e (f v) →
      ‖Model.split (front (b+2) (n+(n+u))) (run V ψ) r -
        ReachPad e (f (act dual (value b r) v))‖ ≤ ‖v‖ * ((b+2:ℕ)*δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Physical Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two data swaps fit the previous ordinary gate polynomial.
The counted tensor invocations lose one level of control. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

theorem width_fee (K p w : ℕ) : dataWidth K p w ≤ Restrict.fee K p w := by sorry

theorem width_cost (K p w B : ℕ) (hL : 1 ≤ L) (A a : ℝ) :
    dataWidth K p w ≤ Restrict.cost K p w L B A a := by sorry

theorem tariff (hL : 1 ≤ L) (p w : ℕ) {K B b g : ℕ} {A a : ℝ}
    (hh : b*(22*Restrict.cost K p w L B A a) ≤ g) :
    b*(14*dataWidth K p w+Restrict.cost K p w L B A a) ≤ g := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Driver
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single printed sequence reads the signed clock. Its gate accounting retains the original tensor calls even on the inactive branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)

def drive (hb : b ≤ P) (hn : 0 < n) (a : ℕ) (U : Fin (P+2) → Circuit (n+a)) :=
  scan (b:=b) hn a (U ∘ liftDigit hb) (List.finRange (b+1+2))

theorem drive_cost (hb : b ≤ P) (hn : 0 < n) {U : Fin (P+2) → Circuit (n+a)}
    (hU : ∀ i, budget Z d (U i) q B) :
    budget Z d (drive hb hn a U) ((b+3)*q) ((b+3)*(14*n+B)) ∧
    budget (dagger Z) d (dagger (drive hb hn a U)) ((b+3)*q) ((b+3)*(14*n+B)) ∧
    (drive hb hn a U).length = (b+3)*(14*n)+∑ i, (U (liftDigit hb i)).length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Retain
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The original alphabet, retained time and arbitrary reference
systems on the explicit switched circuit. Both orientations are charged. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι

def circuit (hk : 0 < K) (U : Fin (b+2) → Circuit (dataWidth K p w+u)) :=
  Select.stage (positive hk p w) u U (List.finRange (b+2))

def correct (Z : Circuit s) (d q B L : ℕ) (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w)
    (hc : Fits p w K j D) (dual : Bool) (A C : ℝ)
    (V : Circuit (timePrecision L A C+2+(dataWidth K p w+(dataWidth K p w+u)))) : Prop :=
  let n := dataWidth K p w
  let b := timePrecision L A C
  let f := packet h hw hc
  budget Z d V ((b+2)*q) ((b+2)*(14*n+B)) ∧
  budget (dagger Z) d (dagger V) ((b+2)*q) ((b+2)*(14*n+B)) ∧
  ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → Restrict.Raw p w K j D),
    (∀ i r, v i r ≠ 0 → |x i r| ≤ 1 ∧ Retained.bits b (x i r) = r) →
    HasSum (fun i => ∑ r, ‖v i r‖^2) 1 →
    let w' := fun i r => act dual (x i r) (v i r)
    let e' := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (b+2)
    let ef := fun i => ‖defect V e' (input f (v i)) (input f (w' i))‖^2
    let er := fun i => ‖defect (dagger V) e' (input f (w' i)) (input f (v i))‖^2
    (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
    (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem retain {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hk : 0 < K) (hj : j ≤ D) (hd : 1 ≤ D) (hL : 240 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hr : Retained.coefficient A C ≤ L)
    {U : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u)}
    (hu : valid (u:=u) (b:=timePrecision L A C) Z d q B h hw hc dual (Real.exp (-(A+1+1)*L)) U) :
    correct.{ι} (u:=u) Z d q B L h hw hc dual A C (circuit (p:=p) (w:=w) (u:=u) (b:=timePrecision L A C) hk U) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Front
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Separate an arbitrary retained control register from a padded system without changing the physical order of the wires. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)

open OriginalAlphabet.Retained (input split_input)
variable {m : ℕ}

theorem front_pad (e : n ≤ m) (x : Space (k+n)) (t : Bits k) :
    split (front k m) (ReachPad (Nat.add_le_add_left e k) x) t =
      ReachPad e (split (front k n) x t) := by sorry

theorem front_bound (e : n ≤ m) (V : Circuit (k+m)) (x y : Space (k+n))
    (hδ : 0 ≤ δ)
    (h : ∀ (r : Bits k) ψ,
      split (front k m) ψ r = ReachPad e (split (front k n) x r) →
      ‖split (front k m) (run V ψ) r - ReachPad e (split (front k n) y r)‖ ≤
        ‖split (front k n) x r‖*δ) :
    ‖defect V (Nat.add_le_add_left e k) x y‖ ≤ ‖x‖*δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Accuracy
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Estimate each signed control slice in the presence of a workspace. No assumption on the other slices is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)

theorem drive_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {U : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (hu : valid (u:=u) (b:=P) Z d q B h hw hc dual δ U) :
    let n := dataWidth K p w
    let f := packet h hw hc
    let V := drive hb (positive hk p w) u U
    let e := Nat.le_add_right n (n+u)
    ∀ (r : Bits (2*b+4)) v (ψ : Space (2*b+4+(n+(n+u)))),
      Model.split (front (2*b+4) (n+(n+u))) ψ r = ReachPad e (f v) →
      ‖Model.split (front (2*b+4) (n+(n+u))) (run V ψ) r -
        ReachPad e (f (act dual (decode b r) v))‖ ≤ ‖v‖ * ((b+3:ℕ)*δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Addresses
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compute the physical addresses of signed controls and the corresponding pulse-table rows on binary inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

theorem lift_val {P : ℕ} (h : b ≤ P) (i : Fin (b+1+2)) :
    (liftDigit h i).val = if i.val < b+1 then P-b+i.val else P+1 := by sorry

theorem wire_val (b : ℕ) (i : Fin (b+1+2)) :
    (addresses b i).val = if i.val < b+1 then i.val else 2*b+3 := by sorry

theorem fast_lift (hR : Fast R) (hH : Fast H) (hb : ∀ z, R z ≤ H z)
    (i : ∀ z, Fin (R z+1+2)) (hi : Fast (fun z => (i z).val)) :
    Fast (fun z => (liftDigit (hb z) (i z)).val) := by sorry

theorem fast_wire (hR : Fast R) (i : ∀ z, Fin (R z+1+2)) (hi : Fast (fun z => (i z).val)) :
    Fast (fun z => (addresses (R z) (i z)).val) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Assemble
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Use the actual rows of the original interaction to obtain one
explicit time selector and a simultaneous physical error estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι
open HaarFinalParam (power)
open Visit (solved copied earlier)
open PulseAddress (Supplies TapeData Used)
open Restrict (invoked cost fit)
variable {bank : TapeData}

theorem assemble (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hk : 0 < K) (hj : 1 ≤ j) (hj' : j ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hf : invoked Z d q B p w K L D A C dual) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    let e := earlier L (A+1+1) (growth C) dual
    ∃ u, ∃ U : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u),
    correct.{ι} (u:=u) Z d (e*q) (cost K p w L B (A+1+1) (growth C)) L
      (hj'.trans hw) hw hc dual A C (circuit (p:=p) (w:=w) (u:=u) (b:=timePrecision L A C) hk U) := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Polarity
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Complement the retained orientation qubit to alternate the active branch of a pair of unconditional calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open NandCompiler (zeros)
open SmallUniform (bitNot not_run uniform_not)
open Toffoli (flipAt flip_same flip_other flip_twice)
open Control (pack pack_left pack_right split_pack)
open GridFlagAux (pack_zero)
variable {m : ℕ}

def toggle (n : ℕ) : Circuit (1+n) :=
  [bitNot (front 1 n (.inr 0))]

theorem toggle_pack (t : Bits 1) (x : Bits n) :
    run (toggle n) (ket (pack (front 1 n) t x)) =
      ket (pack (front 1 n) (flipAt 0 t) x) := by sorry

theorem toggle_at (t : Bits 1) (ψ : Space (1+n)) :
    split (front 1 n) (run (toggle n) ψ) t =
      split (front 1 n) ψ (flipAt 0 t) := by sorry

theorem toggle_uniform {N : ℕ → ℕ} (hN : EffectiveLibraryBits.Fast N) :
    Generation.Uniform SmallEraseTM.parameters (fun z => 1+N z) (fun z => toggle (N z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Reindex
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A total binary reindexing supplies the requested row to the machine for single pulses. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

def aligned (hb : ∀ z, R z ≤ H z) (V : ∀ i, ℕ → Circuit (N i+W i)) (z i : ℕ) :=
  V z (liftDigit (hb z) (Select.digit (by omega : 0 < R z+1+2) i)).val

theorem aligned_uniform (hR : Fast R) (hH : Fast H) (hb : ∀ z, R z ≤ H z)
    (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters _ (indexed (aligned hb V)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Invoice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In the realized binary time circuit the ordinary charge covers both
data swaps, while the number and sizes of embedded calls are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι
open HaarFinalParam (power)
open Visit (solved copied earlier)
open PulseAddress (Supplies TapeData Used)
open Restrict (invoked cost fit)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (controls parts)
open Restrict (poly sparse_rows dense_rows sparse_rate dense_rate receipt fitsInvoice)

def paid (Z : Circuit s) (L : ℕ) (hk : 0 < K)
    (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (dual : Bool) (A C : ℝ) : Prop :=
  let b := timePrecision L A C
  let n := dataWidth K p w
  let f := packet h hw hc
  let price := K*(poly A C).eval L
  let d := Visit.controls K L D - 1
  let lib := parts Z (interactionBlock K L D) d
  let vs := Visit.transcript K L D A C dual
  ∃ u, ∃ U : Fin (b+2) → Circuit (n+u),
    let V := circuit (p:=p) (w:=w) (u:=u) (b:=timePrecision L A C) hk U
    (∃ c ≤ price, Billed lib V c vs ∧ Billed lib (dagger V) c vs) ∧
    V.length ≤ price + vs.length * (22^d*Z.length) ∧
    (dagger V).length = V.length ∧
    ∀ {I : Type ι} (x : I → Bits (b+2) → ℝ) (v : I → Bits (b+2) → Restrict.Raw p w K j D),
      (∀ i r, v i r ≠ 0 → |x i r| ≤ 1 ∧ Retained.bits b (x i r) = r) →
      HasSum (fun i => ∑ r, ‖v i r‖^2) 1 →
      let w' := fun i r => act dual (x i r) (v i r)
      let e' := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (b+2)
      let ef := fun i => ‖defect V e' (input f (v i)) (input f (w' i))‖^2
      let er := fun i => ‖defect (dagger V) e' (input f (w' i)) (input f (v i))‖^2
      (Summable ef ∧ √(∑' i,ef i) ≤ Real.exp (-A*L)) ∧
      (Summable er ∧ √(∑' i,er i) ≤ Real.exp (-A*L))

theorem pay {hk : 0 < K} {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hL : 1 ≤ L)
    (hz : ∃ u, ∃ U : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u),
      correct.{ι} (u:=u) Z d q (cost K p w L B (A+1+1) (growth C)) L h hw hc dual A C
        (circuit (p:=p) (w:=w) (u:=u) (b:=timePrecision L A C) hk U))
    (hu : d+1 = Visit.controls K L D)
    (hq : (timePrecision L A C+2)*q = (Visit.calls K L D A C dual).length)
    (hb : (timePrecision L A C+2)*(22*cost K p w L B (A+1+1) (growth C)) ≤ K*(poly A C).eval L) :
    paid.{ι} Z L hk h hw hc dual A C := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Fork
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both drivers run at their original tensor control depth. Only the selected one receives the clock and the data. The other one receives a blank register. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open NandCompiler (zeros)
open SmallUniform (bitNot not_run uniform_not)
open Toffoli (flipAt flip_same flip_other flip_twice)
open Control (pack pack_left pack_right split_pack)
open GridFlagAux (pack_zero)
variable {m : ℕ}
open Select (on off branch)
open PulseGrid (extendCircuit extend_defect extend_length)

def fork (hn : 0 < n) (a : ℕ) (V : Bool → Circuit (n+a)) :=
  play hn a (0 : Fin 1) (V true) ++ toggle (n+(n+a)) ++
  play hn a (0 : Fin 1) (V false) ++ toggle (n+(n+a))

def both (n a : ℕ) (V : Bool → Circuit (n+a)) (b : Bool) : UnitaryOn (n+(n+a)) :=
  (Select.branch n a (V true) b).trans (Select.branch n a (V false) (!b))

theorem fork_at (hn : 0 < n) (V : Bool → Circuit (n+a))
    (ψ : Space (1+(n+(n+a)))) (t : Bits 1) :
    split (front 1 (n+(n+a))) (run (fork hn a V) ψ) t =
      both n a V (t 0) (split (front 1 (n+(n+a))) ψ t) := by sorry

theorem fork_cost (hn : 0 < n) {V : Bool → Circuit (n+a)}
    {f : Bool → ℕ} (hv : ∀ b, budget Z d (V b) (f b) B) :
    budget Z d (fork hn a V) (f true+f false) (2*(14*n+B+1)) ∧
    (fork hn a V).length = 2*(14*n+1)+(V true).length+(V false).length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Printer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Print the exact signed-control sequence for every clock width and precision, without a new control on a tensor-power subroutine. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

def emit (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (V : ∀ i, ℕ → Circuit (N i+W i)) (z : ℕ) :=
  drive (hb z) (hn z) (W z) (fun i => V z i.val)

def command (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (V : ∀ i, ℕ → Circuit (N i+W i)) (z i : ℕ) :=
  play (hn z) (W z) (addresses (R z) (Select.digit (by omega) i)) (aligned hb V z i)

theorem rows_eq (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (V : ∀ i, ℕ → Circuit (N i+W i)) :
    SmallUniform.rows (command hb hn V) (fun z => R z+1+2) = emit hb hn V := by sorry

theorem emit_uniform (hN : Fast N) (hR : Fast R) (hH : Fast H) (hW : Fast W)
    (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z) (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters (fun z => 2*R z+4+(N z+(N z+W z))) (emit hb hn V) := by sorry

theorem undo_uniform (hN : Fast N) (hR : Fast R) (hH : Fast H) (hW : Fast W)
    (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z) (hV : Uniform parameters _ (indexed V)) :
    Uniform parameters (fun z => 2*R z+4+(N z+(N z+W z))) (fun z => dagger (emit hb hn V z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both regimes use a single, explicit retained-time program. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι
open HaarFinalParam (power)
open Visit (solved copied earlier)
open PulseAddress (Supplies TapeData Used)
open Restrict (invoked cost fit)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (controls parts)
open Restrict (poly sparse_rows dense_rows sparse_rate dense_rate receipt fitsInvoice)

theorem install (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hk : 0 < K) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hz : solved Z (interactionGroup K L D) L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    paid.{ι} Z L hk (hj'.trans hw) hw hc dual A C := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Both
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The active and idle errors add in norm. An idle call following the active one is estimated on the ideal output. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open NandCompiler (zeros)
open SmallUniform (bitNot not_run uniform_not)
open Toffoli (flipAt flip_same flip_other flip_twice)
open Control (pack pack_left pack_right split_pack)
open GridFlagAux (pack_zero)
variable {m : ℕ}
open Select (on off branch)
open PulseGrid (extendCircuit extend_defect extend_length)

theorem both_error (V : Bool → Circuit (n+a)) (x y : Space n) (b : Bool)
    (hy : ‖y‖ = ‖x‖)
    (hc : ∀ i, ‖defect (V i) (Nat.le_add_right n a) (ket (zeros n)) (ket (zeros n))‖ ≤ δ)
    (ha : ‖defect (V b) (Nat.le_add_right n a) x y‖ ≤ ‖x‖*δ) :
    ‖both n a V b (Model.clean n (n+a) x) - Model.clean n (n+a) y‖ ≤ ‖x‖*(δ+δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Physical Interaction
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A complete physical instance for the retained original alphabet
with only the time switches implemented as controlled transpositions.
The separate typed generator for these switches is Select.table_uniform. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical
open Model BitCircuit PulseGrid RoutingRecord PulseRoute GridTensorCore
open OriginalAlphabet OriginalAlphabet.Threshold
open HaarDynamics HaarLoops HaarTail
open scoped Classical Matrix Real
attribute [local instance 9000] space_complete
variable {p w K k l j d b m n : ℕ}

open PaddedPhysical (countPower)
open HaarFinalParam (bits)
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open TMPlaceCore (fast_unsigned cat)
open Hot.Actual (pair_nat)
open Visit.Printer (upper upper_fast)
open PulseAddress.Bank

open OriginalAlphabet.VacuumGrid
open PulseAddress.Outer (label switch)
open Restrict (reflect reflect_norm twice step step_norm execute Program)
open Visit (budget)
open PulseCompact
variable {M s q B : ℕ} {Z : Circuit s} {δ t : ℝ}

open Restrict (Fits embed act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (zeros ket)
variable {D L : ℕ} {A a C : ℝ} {dual : Bool}

open PulseRoutePlace (relabel padWires defect_norm)
open Restrict (rawMap act_zero act_add act_norm)
open Retained (weight input value coherent_reference)
variable {u : ℕ}

universe ι
open HaarFinalParam (power)
open Visit (solved copied earlier)
open PulseAddress (Supplies TapeData Used)
open Restrict (invoked cost fit)
variable {bank : TapeData}

open QueryPhysical (squares Billed)
open Visit (controls parts)
open Restrict (poly sparse_rows dense_rows sparse_rate dense_rate receipt fitsInvoice)

open Visit.Printer
open WithBank (aim aim_le)
variable {σ : ℝ}

theorem interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
    let a := growth C
    let B := Tape.inner (A+1)
    let T := aim A a
    A ≤ T ∧
    ∃ Q : All.clocks B a, Outputs T C dual Q ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal T) F s
           let V := Visit.Printer.print T C dual Q x
           ∀ ht : allSizes T C ≤ L, ∀ hx : 0 < K, 1 ≤ D →
             ∀ hD : (D:ℝ) ≤ Real.exp (C*L), (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (innerGoal T) ∧
             ∃ t : TapeValues T C dual x,
               All.Copies T C (T+1+1) dual Q x t ∧ PerVisit T C dual Q x hx t ∧
               Supplies L D T C a dual (All.readTape t) ∧
               V.length + (dagger V).length ≤ K*(clockBudget T C B).eval L ∧
               Ledger K L D T C dual ∧ fitsInvoice K L D T C dual ∧
               ∀ (p w j : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
                 (hr : 2^w = Moments.groupSize K (bits L countPower D)),
                 1 ≤ j → ∀ hj : j ≤ D,
                 let hw := width_le hg hr
                 let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj
                 paid.{ι} U L hx (hj.trans hw) hw hc dual T C := by sorry

end FourierSchur.PulseSlot.Variable.Physical

end
end

-- Pulse Slot Query Pair
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A coherent superposition of the two orientations costs two drivers and two flips. No extra layer of tensor controls is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open NandCompiler (zeros)
open SmallUniform (bitNot not_run uniform_not)
open Toffoli (flipAt flip_same flip_other flip_twice)
open Control (pack pack_left pack_right split_pack)
open GridFlagAux (pack_zero)
variable {m : ℕ}
open Select (on off branch)
open PulseGrid (extendCircuit extend_defect extend_length)

theorem fork_error (hn : 0 < n) (V : Bool → Circuit (n+a)) (x y : Space (1+n))
    (hδ : 0 ≤ δ)
    (hc : ∀ i, ‖defect (V i) (Nat.le_add_right n a) (ket (zeros n)) (ket (zeros n))‖ ≤ δ)
    (ha : ∀ r, let v := split (front 1 n) x r
               let w := split (front 1 n) y r
               ‖w‖ = ‖v‖ ∧ ‖defect (V (r 0)) (Nat.le_add_right n a) v w‖ ≤ ‖v‖*δ) :
    ‖defect (fork hn a V) (Nat.add_le_add_left (Nat.le_add_right n (n+a)) 1) x y‖ ≤
      ‖x‖*(δ+δ) := by sorry

variable {M : Bool → ℕ}

def arms (n : ℕ) (M : Bool → ℕ) (V : ∀ i, Circuit (M i)) (i : Bool) :=
  extendCircuit (by cases i <;> omega : M i ≤ n+(M true+M false)) (V i)

def duplex (hn : 0 < n) (M : Bool → ℕ) (V : ∀ i, Circuit (M i)) :=
  fork hn (M true+M false) (arms n M V)

theorem duplex_cost (hn : 0 < n) {V : ∀ i, Circuit (M i)}
    {f : Bool → ℕ} (hv : ∀ b, budget Z d (V b) (f b) B) :
    budget Z d (duplex hn M V) (f true+f false) (2*(14*n+B+1)) ∧
    (duplex hn M V).length = 2*(14*n+1)+(V true).length+(V false).length := by sorry

theorem duplex_error (hn : 0 < n) (V : ∀ i, Circuit (M i)) (x y : Space (1+n))
    (hδ : 0 ≤ δ) (hw : ∀ i, n ≤ M i)
    (hc : ∀ i, ‖defect (V i) (hw i) (ket (zeros n)) (ket (zeros n))‖ ≤ δ)
    (ha : ∀ r, let v := split (front 1 n) x r
               let w := split (front 1 n) y r
               ‖w‖ = ‖v‖ ∧ ‖defect (V (r 0)) (hw (r 0)) v w‖ ≤ ‖v‖*δ) :
    ‖defect (duplex hn M V) (Nat.add_le_add_left (Nat.le_add_right n (n+(M true+M false))) 1)
      x y‖ ≤ ‖x‖*(δ+δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Spot
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Locate any fixed pair of active words, in order, inside the common retained-time domain. Neither occupied length is supplied to the gate printer. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

def atSector (i : Sectors p w K) (v : Block j D i) : Restrict.Raw p w K j D :=
  PiLp.single 2 i v

theorem here (i : Sectors p w K) (v : Block j D i) : atSector i v i = v := by sorry

theorem away {i r : Sectors p w K} (he : r ≠ i) (v : Block j D i) :
    atSector i v r = 0 := by sorry

theorem at_action (i : Sectors p w K) (v : Block j D i) (dual : Bool) (t : ℝ) :
    act dual t (atSector i v) = atSector i (evolution _ _ j D dual t v) := by sorry

def spot : {k l : ℕ} → Frame p w K k → Frame p w K l →
    State k l j D → Restrict.Raw p w K j D
  | _,_,.sites s z,.sites t r,v => atSector (⟨s,z⟩,⟨t,r⟩) v

theorem spot_action (c : Frame p w K k) (f : Frame p w K l)
    (v : State k l j D) (dual : Bool) (t : ℝ) :
    act dual t (spot c f v) = spot c f (evolution k l j D dual t v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Pair TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate the two drivers in order on a common physical width. Printing the two swaps and toggles is charged to the actual output length. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

variable {S : Bool → ℕ → ℕ} {J : ∀ i z, Circuit (S i z)}

theorem fork_uniform (hN : Fast N) (hW : Fast W) (hn : ∀ z, 0 < N z)
    {U : ∀ z, Bool → Circuit (N z+W z)}
    (hu : ∀ i, Uniform parameters _ (fun z => U z i)) :
    Uniform parameters _ (fun z => fork (hn z) (W z) (U z)) := by sorry

theorem duplex_uniform (hN : Fast N) (hS : ∀ i, Fast (S i)) (hn : ∀ z, 0 < N z)
    (hJ : ∀ i, Uniform parameters _ (J i)) :
    Uniform parameters _ (fun z => duplex (hn z) (fun i => S i z) (fun i => J i z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical packet for a single summand is the ordinary letter inclusion on live sites and the original spare data everywhere else. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

theorem read_sector (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (i : Sectors p w K) (v : Block j D i) :
    Restrict.rawMap h hw hc (atSector i v) = wordPart i (pad _ _ (inside h) hw v) := by sorry

theorem read_frame (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (c : Frame p w K k) (f : Frame p w K l) (v : State k l j D) :
    packet h hw hc (spot c f v) =
      transport (wires K p w).symm (registerPair c f (pad k l (inside h) hw v)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Expansion
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Expansion on the original alphabet only. No larger-alphabet term outside the image contributes. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

theorem packet_sum (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (c : Frame p w K k) (f : Frame p w K l) (v : State k l j D) :
    packet h hw hc (spot c f v) =
      ∑ z : Word k j × Word l j, v.val z •
        ket (words (paired c f (pairWords k l (inside h) z))) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Sites
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identify the frame for an ordered inclusion of the occupied positions into a larger physical word. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open OriginalAlphabet (word)
variable {s : Bits K} {t : Finset (Fin n)}

theorem choose_sites (h : j ≤ 2^p*2^w) (e : (occupied s).card = k)
    (z : Outside (occupied s) j) :
    ∃ c : Frame p w K k, ∀ (x : Word k j) (u : Word K j),
      (∀ i : Fin k, u ((occupied s).orderIsoOfFin e i).val = x i) →
      (∀ i : ↥((occupied s)ᶜ : Finset (Fin K)), u i.val = z i) →
      c.fill (OriginalAlphabet.word k (inside h) x) = (s,OriginalAlphabet.word K (inside h) u) := by sorry

theorem image_order (e : Fin K ↪o Fin n) (et : t = (occupied s).image e)
    (he : (occupied s).card = t.card) (i : Fin t.card) :
    e ((occupied s).orderIsoOfFin he i).val = (t.orderIsoOfFin rfl i).val := by sorry

theorem image_frame (h : j ≤ 2^p*2^w) (e : Fin K ↪o Fin n) (et : t = (occupied s).image e)
    (z : Outside (occupied s) j) :
    ∃ c : Frame p w K t.card, ∀ u : Word n j,
      (∀ i : ↥((occupied s)ᶜ : Finset (Fin K)), u (e i.val) = z i) →
      c.fill (OriginalAlphabet.word _ (inside h) (wordEquiv t u).2) = (s,OriginalAlphabet.word K (inside h) (u ∘ e)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Outside
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Restrict the same spectator assignment to the two halves of the query input. The only assumptions concern register order and disjointness. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

theorem untouched (e : Fin K ↪o Fin n) (et : t = (occupied s).image e)
    (er : ∀ i, e i ∉ u) (i : ↥((occupied s)ᶜ : Finset (Fin K))) :
    e i.val ∈ (t ∪ u)ᶜ := by sorry

theorem half_frame (h : j ≤ 2^p*2^w) (e : Fin K ↪o Fin n) (et : t = (occupied s).image e)
    (er : ∀ i, e i ∉ u) (hr : r = t ∪ u) (z : Outside r j) :
    ∃ f : Frame p w K t.card, ∀ v : Word n j, (wordEquiv r v).1 = z →
      f.fill (OriginalAlphabet.word _ (inside h) (wordEquiv t v).2) =
        (s,OriginalAlphabet.word K (inside h) (v ∘ e)) := by sorry

theorem missing_left (c : Controls b K) (i : Fin K) :
    Fin.castAdd K i ∉ QueryPhysical.right c := by sorry

theorem missing_right (c : Controls b K) (i : Fin K) :
    Fin.natAdd K i ∉ QueryPhysical.left c := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Halves
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two frames are bookkeeping only. Every physical input uses the same sitewise inclusion, regardless of the inactive letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

open QueryPhysical (left right masks)
open FourierSchur.PulseSlot.Masked (merge_extract slice_evolution supported slice_norm)

def includeWord (h : j ≤ 2^p*2^w) (c : Controls b K) (v : Word (K+K) j) : Pair p w K :=
  ((c.2.2.1,OriginalAlphabet.word K (inside h) (v ∘ Fin.castAdd K)),
   (c.2.2.2,OriginalAlphabet.word K (inside h) (v ∘ Fin.natAdd K)))

abbrev inactive (c : Controls b K) (j : ℕ) := Rest (left c) (right c) j

def combineSites (c : Controls b K) (z : inactive c j)
    (x : Word (left c).card j × Word (right c).card j) : Word (K+K) j :=
  FourierSchur.PulseSlot.Masked.merge (left c) (right c) z x.1 x.2

theorem frames (h : j ≤ 2^p*2^w) (c : Controls b K) (z : inactive c j) :
    ∃ a : Frame p w K (left c).card, ∃ f : Frame p w K (right c).card,
      ∀ x : Word (left c).card j × Word (right c).card j,
        paired a f (pairWords _ _ (inside h) x) = includeWord h c (combineSites c z x) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Data
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The physical inclusion of the full input word is isometric even with arbitrary superposition of the unoccupied letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

open QueryPhysical (left right masks)
open FourierSchur.PulseSlot.Masked (merge_extract slice_evolution supported slice_norm)

open QueryPhysical (Sections Supported)
abbrev localData (p w K : ℕ) := OriginalAlphabet.dataSize K K (digits p w)

def onData (h : j ≤ 2^p*2^w) (c : Controls b K) (v : QueryPhysical.Words K j) :
    Space (localData p w K) :=
  ∑ z : Word (K+K) j, v z • ket (words (includeWord h c z))

theorem include_inj (h : j ≤ 2^p*2^w) (c : Controls b K) :
    Function.Injective (fun v => words (includeWord h c v)) := by sorry

theorem onData_norm (h : j ≤ 2^p*2^w) (c : Controls b K) (v : QueryPhysical.Words K j) :
    ‖onData h c v‖ = ‖v‖ := by sorry

abbrev grid (c : Controls b K) (j : ℕ) :=
  Word (left c).card j × Word (right c).card j

def atRest (h : j ≤ 2^p*2^w) (c : Controls b K) (z : inactive c j)
    (v : HaarPair.Joint (left c).card (right c).card j) : Space (localData p w K) :=
  ∑ x : grid c j, v x • ket (words (includeWord h c (combineSites c z x)))

theorem expand_data (h : j ≤ 2^p*2^w) (c : Controls b K) (v : QueryPhysical.Words K j) :
    onData h c v = ∑ z : inactive c j, atRest h c z (slice (left c) (right c) z v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Active
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Intertwine the Hecke query Hamiltonian and both orientations of the actual pulse in the common input domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

open QueryPhysical (left right masks)
open FourierSchur.PulseSlot.Masked (merge_extract slice_evolution supported slice_norm)

open QueryPhysical (Sections Supported)
def moved (c : Controls b K) (D : ℕ) (t : ℝ) (v : QueryPhysical.Words K j) :=
  QueryPrecision.evolution (QueryPrecision.interaction j (left c) (right c) c.2.1) D t v

theorem slice_packet (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Sections b K j) (hv : Supported D v) (c : Controls b K) (z : inactive c j) :
    ∃ u : Restrict.Raw p w K j D,
      packet h hw hc u = atRest h c z (slice (left c) (right c) z (v c)) ∧
      ∀ t : ℝ, packet h hw hc (act c.2.1 t u) =
        atRest h c z (slice (left c) (right c) z (moved c D t (v c))) := by sorry

theorem act_sum {I : Type} [Fintype I] (u : I → Restrict.Raw p w K j D)
    (dual : Bool) (t : ℝ) :
    act dual t (∑ z, u z) = ∑ z, act dual t (u z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Intertwine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! All spectator assignments are summed before the pulse. The chosen vector works for every real time and the outgoing word has exactly the original query layout. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}

open SiteWidth (Outside wordEquiv)
open QueryPhysical (Controls)
open FourierSchur.PulseSlot.Masked (Rest extract extract_merge partition slice)
variable {s : Bits K} {t u r : Finset (Fin n)}

open QueryPhysical (left right masks)
open FourierSchur.PulseSlot.Masked (merge_extract slice_evolution supported slice_norm)

open QueryPhysical (Sections Supported)

theorem supported_packet (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Sections b K j) (hv : Supported D v) (c : Controls b K) :
    ∃ u : Restrict.Raw p w K j D,
      ‖u‖ = ‖v c‖ ∧ packet h hw hc u = onData h c (v c) ∧
      ∀ t : ℝ, packet h hw hc (act c.2.1 t u) = onData h c (moved c D t (v c)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Slice
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The signed driver acts on each supported query with its original clock. Zero-amplitude branches impose no time promise. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)

theorem time_eq (v : Sections b K j) (hv : Supported D v) (c : Controls b K) :
    moved c D (decode b (code c.1)) (v c) = pulse D digital v c := by sorry

theorem drive_slice {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {U : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (v : Sections b K j) (hv : Supported D v) (c : Controls b K)
    (hu : valid (u:=u) (b:=P) Z d q B h hw hc c.2.1 δ U) :
    let n := dataWidth K p w
    let V := drive hb (positive hk p w) u U
    let e := Nat.le_add_right n (n+u)
    let L := front (2*b+4) (n+(n+u))
    ∀ ψ, Model.split L ψ (code c.1) = ReachPad e (onData h c (v c)) →
      ‖Model.split L (run V ψ) (code c.1) -
        ReachPad e (onData h c (pulse D digital v c))‖ ≤ ‖v c‖ * ((b+3:ℕ)*δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Clock
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The clock may be in superposition, including entanglement with all data and with the positions outside the active sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)

abbrev Masks (K : ℕ) := Bits K × Bits K

def address (dual : Bool) (m : Masks K) (t : Bits (2*b+4)) : Controls b K :=
  (bitvec _ t,dual,m)

def Represents (h : j ≤ 2^p*2^w) (dual : Bool) (m : Masks K) (v : Sections b K j)
    (x : Space (2*b+4+dataWidth K p w)) : Prop :=
  ∀ t, let c := address (b:=b) dual m t
       split (front (2*b+4) (dataWidth K p w)) x t = onData h c (v c)

theorem clock_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {U : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (v : Sections b K j) (hv : Supported D v) (m : Masks K) (hδ : 0 ≤ δ)
    (hu : valid (u:=u) (b:=P) Z d q B h hw hc dual δ U) :
    let n := dataWidth K p w
    let V := drive hb (positive hk p w) u U
    let e := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (2*b+4)
    ∀ x y, Represents h dual m v x → Represents h dual m (pulse D digital v) y →
      ‖defect V e x y‖ ≤ ‖x‖ * ((b+3:ℕ)*δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Cold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An idle driver sees the vacuum data and the zero time. Its full workspace error is bounded by exactly the same tolerance. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)

theorem blank_at (n k : ℕ) (r : Bits k) :
    split (front k n) (ket (zeros (k+n))) r = if r = zeros k then ket (zeros n) else 0 := by sorry

theorem idle {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {U : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (hδ : 0 ≤ δ) (hu : valid (u:=u) (b:=P) Z d q B h hw hc dual δ U) :
    let n := dataWidth K p w
    let V := drive hb (positive hk p w) u U
    let e := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (2*b+4)
    let x := ket (zeros (2*b+4+n))
    ‖defect V e x x‖ ≤ ((b+3:ℕ)*δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Norm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both orientations preserve the norm on every full time-word block, including the zero branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)

theorem pulse_norm (v : Sections b K j) (c : Controls b K) :
    ‖pulse D digital v c‖ = ‖v c‖ := by sorry

theorem clock_norm {h : j ≤ 2^p*2^w} {m : Masks K} {v : Sections b K j}
    {x y : Space (2*b+4+dataWidth K p w)} (hx : Represents h dual m v x)
    (hy : Represents h dual m (pulse D digital v) y) :
    ‖y‖ = ‖x‖ := by sorry

def Loaded (h : j ≤ 2^p*2^w) (m : Masks K) (v : Sections b K j)
    (x : Space (1+(2*b+4+dataWidth K p w))) : Prop :=
  ∀ i, Represents h (i 0) m v (split (front 1 (2*b+4+dataWidth K p w)) x i)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Sum
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Superpose all occupancies coherently on the very same signed time slice. Pull the norm through the physical isometry before estimating any errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}

def grouped (h : j ≤ 2^p*2^w) (v : Sections b K j) (dual : Bool) (t : Bits (2*b+4)) :
    Space (dataWidth K p w) :=
  ∑ m : Masks K, onData h (address (b:=b) dual m t) (v (address (b:=b) dual m t))

theorem packet_grouped (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D)
    (v : Sections b K j) (hv : Supported D v) (dual : Bool) (t : Bits (2*b+4)) :
    ∃ x : Restrict.Raw p w K j D,
      packet h hw hc x = grouped h v dual t ∧
      packet h hw hc (act dual (decode b t) x) = grouped h (pulse D digital v) dual t := by sorry

def Records (h : j ≤ 2^p*2^w) (v : Sections b K j) (dual : Bool)
    (x : Space (2*b+4+dataWidth K p w)) : Prop :=
  ∀ t, split (front (2*b+4) (dataWidth K p w)) x t = grouped h v dual t

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Joint
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One clock driver simultaneously handles all masks. The bound has no dependence on their number. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}

theorem joint_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K) {V : Fin (P+2) → Circuit (dataWidth K p w+u)}
    (v : Sections b K j) (hv : Supported D v) (hδ : 0 ≤ δ)
    (hu : valid (u:=u) (b:=P) Z d q B h hw hc dual δ V)
    {x y : Space (2*b+4+dataWidth K p w)}
    (hx : Records h v dual x) (hy : Records h (pulse D digital v) dual y) :
    let n := dataWidth K p w
    let e := Nat.add_le_add_left (Nat.le_add_right n (n+u)) (2*b+4)
    ‖y‖ = ‖x‖ ∧ ‖defect (drive hb (positive hk p w) u V) e x y‖ ≤ ‖x‖ * ((b+3:ℕ)*δ) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Total
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A signed time superposition and both interaction orientations use one concrete gate list, with different workspaces and numbers of tensor calls allowed on each side. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}

def spanSize (b n a : ℕ) := 2*b+4+(n+(n+a))
def live (b n : ℕ) := 2*b+4+n
theorem live_pos (b n : ℕ) : 0 < live b n := by sorry

def room (b n : ℕ) (U : Bool → ℕ) := spanSize b n (U true)+spanSize b n (U false)
def extra (b n : ℕ) (U : Bool → ℕ) := live b n+room b n U

def combine (hb : b ≤ P) (hn : 0 < n) (U : Bool → ℕ)
    (V : ∀ i, Fin (P+2) → Circuit (n+U i)) :=
  duplex (live_pos b n) (fun i => spanSize b n (U i)) (fun i => drive hb hn (U i) (V i))

def fee (b n B : ℕ) := 2*(14*live b n+(b+3)*(14*n+B)+1)

def encounters (b : ℕ) (f : Bool → ℕ) := (b+3)*f true+(b+3)*f false

variable {f : Bool → ℕ}

theorem combined_fee (hb : b ≤ P) (hn : 0 < n) {V : ∀ i, Fin (P+2) → Circuit (n+U i)}
    (hv : ∀ i j, budget Z d (V i j) (f i) B) :
    budget Z d (combine hb hn U V) (encounters b f) (fee b n B) := by sorry

def Manifest (h : j ≤ 2^p*2^w) (v : Sections b K j)
    (x : Space (1+live b (dataWidth K p w))) : Prop :=
  ∀ i, Records h v (i 0) (split (front 1 (live b (dataWidth K p w))) x i)

def tol (b : ℕ) (δ : ℝ) := (b+3:ℕ)*δ+(b+3:ℕ)*δ

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Install all dyadic actions on the common width before any clock or orientation is selected. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
open Restrict (invoked cost fit poly dense_rate sparse_rate)
variable {L : ℕ} {A C : ℝ} {bank : TapeData}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

theorem implement (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hf : invoked Z d q B p w K L D A C dual) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    let e := earlier L (A+1+1) (growth C) dual
    ∃ u, ∃ U : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u),
    valid (b:=timePrecision L A C) (u:=u) Z d (e*q) (cost K p w L B (A+1+1) (growth C))
      (hj'.trans hw) hw hc dual (Real.exp (-(A+1+1)*L)) U := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Complete
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The norm estimate for the physical list includes both inactive and active work registers and every choice of masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

theorem complete_error {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K)
    {V : ∀ i, Fin (P+2) → Circuit (dataWidth K p w+U i)}
    (hδ : 0 ≤ δ) (hu : ∀ i, valid (u:=U i) (b:=P) Z d (f i) B h hw hc i δ (V i))
    {v : Sections b K j} (hv : Supported D v)
    {x y : Space (1+live b (dataWidth K p w))} (hx : Manifest h v x)
    (hy : Manifest h (pulse D digital v) y) :
    let n := dataWidth K p w
    let e := Nat.add_le_add_left (Nat.le_add_right (live b n) (extra b n U)) 1
    ‖defect (combine hb (positive hk p w) U V) e x y‖ ≤ ‖x‖*tol b δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Read
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Read a control word and orientation directly from computational-basis kets. Selection is linear in the full, possibly entangled, state. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}
open Control (pack)
open ElementaryFixed (W)

variable {m : ℕ}

def read (m n : ℕ) (r : Bits m) : Space (m+n) →ₗ[ℂ] Space n :=
  (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Bits m => Space n) r).toLinearMap.comp (split (front m n)).toLinearEquiv.toLinearMap

theorem read_ket (r t : Bits m) (x : Bits n) :
    read m n r (ket (pack (front m n) t x)) = if r = t then ket x else 0 := by sorry

theorem bit_eq (r : Bits 1) (d : Bool) : r = code d ↔ r 0 = d := by sorry

theorem clock_eq (r : Bits (2*b+4)) (d : W b) : r = code d ↔ bitvec _ r = d := by sorry

def layout (h : j ≤ 2^p*2^w) (c : Controls b K) (z : Word (K+K) j) :=
  pack (front 1 (live b (dataWidth K p w))) (code c.2.1)
    (pack (front (2*b+4) (dataWidth K p w)) (code c.1) (words (includeWord h c z)))

def encoded (h : j ≤ 2^p*2^w) (v : Sections b K j) :
    Space (1+live b (dataWidth K p w)) :=
  ∑ z : Controls b K × Word (K+K) j, v z.1 z.2 • ket (layout h z.1 z.2)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Full TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! In a single instance both signs are combined. Use one binary input for both tables and all clock bits, and produce a forward or adjoint list with exactly those addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open Model.Generation EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open OriginalAlphabet.GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
open SmallUniform (indexed binary_k uniform_range uniform_reindex)
open OriginalAlphabet
open Select (play digit digits play_uniform)
open Signed (addresses)
open Hot.Actual (pair_nat)
variable {N R W H I : ℕ → ℕ} {V : ∀ i, ℕ → Circuit (N i+W i)}

variable {S : Bool → ℕ → ℕ}
variable {T : ∀ i z, ℕ → Circuit (N z+S i z)}

def combined (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (T : ∀ i z, ℕ → Circuit (N z+S i z)) (z : ℕ) :=
  combine (hb z) (hn z) (fun i => S i z) (fun i j => T i z j.val)

theorem combined_uniform (hN : Fast N) (hR : Fast R) (hH : Fast H) (hS : ∀ i, Fast (S i))
    (hb : ∀ z, R z ≤ H z) (hn : ∀ z, 0 < N z)
    (ht : ∀ i, Uniform parameters _ (indexed (T i))) :
    Uniform parameters _ (combined hb hn T) ∧
    Uniform parameters _ (fun z => dagger (combined hb hn T z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Issued
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Record the row tariff and number of tensor calls at each signed bit. The tariff is independent of the orientation, so the same account can be used for both. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
open Restrict (invoked cost fit poly dense_rate sparse_rate)
variable {L : ℕ} {A C : ℝ} {bank : TapeData}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

def count (K L D : ℕ) (A C : ℝ) (dual : Bool) :=
  (Visit.calls K L D A C dual).length / (timePrecision L A C+2)
def bound (K L : ℕ) (A C : ℝ) :=
  K*(poly A C).eval L / (timePrecision L A C+2)

def Issued (Z : Circuit s) (L : ℕ)
    (h : j ≤ 2^p*2^w) (hw : D ≤ 2^p*2^w) (hc : Fits p w K j D) (dual : Bool) (A C : ℝ) : Prop :=
  let P := timePrecision L A C
  let n := dataWidth K p w
  let d := Visit.controls K L D-1
  let q := count K L D A C dual
  let B := bound K L A C
  (P+2)*q = (Visit.calls K L D A C dual).length ∧ n ≤ B ∧
  ∃ u, ∃ V : Fin (P+2) → Circuit (n+u),
    valid (b:=P) (u:=u) Z d q B h hw hc dual (Real.exp (-(A+1+1)*L)) V

theorem issue {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hL : 1 ≤ L)
    (hz : ∃ u, ∃ V : Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+u),
      valid (u:=u) (b:=timePrecision L A C) Z d q (cost K p w L B (A+1+1) (growth C))
        h hw hc dual (Real.exp (-(A+1+1)*L)) V)
    (hu : d+1 = Visit.controls K L D)
    (hq : (timePrecision L A C+2)*q = (Visit.calls K L D A C dual).length)
    (hb : (timePrecision L A C+2)*(22*cost K p w L B (A+1+1) (growth C)) ≤ K*(poly A C).eval L) :
    Issued Z L h hw hc dual A C := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Basis
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identify the ordered register on basis amplitudes, including the two masks, the signed clock, and the orientation bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}
open Control (pack)
open ElementaryFixed (W)

theorem encoded_at (h : j ≤ 2^p*2^w) (v : Sections b K j) (r : Bits 1)
    (t : Bits (2*b+4)) :
    read (2*b+4) (dataWidth K p w) t
      (read 1 (live b (dataWidth K p w)) r (encoded h v)) =
      grouped h v (r 0) t := by sorry

theorem encoded_manifest (h : j ≤ 2^p*2^w) (v : Sections b K j) : Manifest h v (encoded h v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Dispatch
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Select the dense or sparse implementation at the original alphabet size. The receipt prices every entry before picking its time word. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
open Restrict (invoked cost fit poly dense_rate sparse_rate)
variable {L : ℕ} {A C : ℝ} {bank : TapeData}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

theorem dispatch (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hk : 0 < K) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L)
    (hz : solved Z (interactionGroup K L D) L (growth C) (innerGoal A))
    (hb : Supplies L D A C (growth C) dual bank) :
    let hw := width_le hg hr
    let hc := fit hg hr (interaction_ready ht).1 (le_max_right ..) (growth_bound hD) hj'
    Issued Z L (hj'.trans hw) hw hc dual A C := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Action
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! An estimate on the entire physical encoding and the identical adjoint gate list. Every orientation contributes its full actual number of subroutine calls. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}
open Control (pack)
open ElementaryFixed (W)

theorem inverse {m : ℕ} (e : n ≤ m) (F : Circuit m) (x y : Space n) (r : ℝ)
    (hh : ‖defect F e x y‖ ≤ ‖x‖ * r) :
    ‖defect F e x y‖ ≤ ‖x‖ * r ∧ ‖defect (dagger F) e y x‖ ≤ ‖x‖ * r := by sorry

theorem signed_program {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b ≤ P) (hk : 0 < K)
    {V : ∀ i, Fin (P+2) → Circuit (dataWidth K p w+U i)}
    (hδ : 0 ≤ δ) (hu : ∀ i, valid (u:=U i) (b:=P) Z d (f i) B h hw hc i δ (V i)) :
    let n := dataWidth K p w
    let e := Nat.add_le_add_left (Nat.le_add_right (live b n) (live b n+(spanSize b n (U true)+spanSize b n (U false)))) 1
    let F := combine hb (positive hk p w) U V
    budget Z d F (encounters b f) (fee b n B) ∧
    ∀ (v : Sections b K j), Supported D v →
      let x := encoded h v
      let y := encoded h (pulse D digital v)
      ‖defect F e x y‖ ≤ ‖x‖*tol b δ ∧ ‖defect (dagger F) e y x‖ ≤ ‖x‖*tol b δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Isometry
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Recover every mask bit, inactive site, sign and clock from the ordered bits. This gives an isometry on the whole query domain independently of all width promises. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}
open Control (pack)
open ElementaryFixed (W)

theorem layout_injective (h : j ≤ 2^p*2^w) :
    Function.Injective (fun z : Controls b K × Word (K+K) j => layout h z.1 z.2) := by sorry

theorem encoded_norm (h : j ≤ 2^p*2^w) (v : Sections b K j) :
    ‖encoded h v‖ = ‖QueryPhysical.state v‖ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Tariff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Selecting the original signed clock and both orientations fits one linear gate allowance. Sum the errors on the clock digits before applying the orientation bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query
open Model BitCircuit
open OriginalAlphabet (pad inside padJoint pairWords)
open OriginalAlphabet.Retained (State evolution)
open Restrict (Fits Raw Block act)
open PulseRoutePlace (transport transport_ket)
open NandCompiler (ket)
open Tableaux (Word)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {p w K j D k l n b : ℕ}
open OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open PulseAddress (Supplies TapeData Used)
open Visit (solved copied earlier)
open Restrict (invoked cost fit poly dense_rate sparse_rate)
variable {L : ℕ} {A C : ℝ} {bank : TapeData}
open OriginalAlphabet.Retained (weight front)
open Signed (addresses weights decode)
open Select (play play_price play_budget played serial)
open Control (angle)
open Visit (budget)
variable {P u s d q B a : ℕ} {Z : Circuit s} {δ : ℝ} {dual : Bool}
open Restrict (act_zero act_add act_norm)
open PulseCompact (defect)
open QueryPhysical (Controls Sections Supported digital pulse)
open ElementaryFixed (val)
open NandCompiler (zeros)
open GridFlagAux (bitvec code_bitvec bitvec_code pack_zero split_ket)
open PulseGrid (extendCircuit)
variable {U : Bool → ℕ}
variable {f : Bool → ℕ}

theorem tolerated (hb : b < timePrecision L A C) (ht : allSizes A C ≤ L) :
    tol b (Real.exp (-(A+1+1)*L)) ≤ Real.exp (-A*L) := by sorry

theorem price_le (hp : b < P) (hn : 0 < n) (hn' : n ≤ B) (hB : (P+2)*B ≤ k) :
    fee b n B ≤ 120*k := by sorry

theorem ordinary (hb : b < timePrecision L A C) (hn : 0 < n) (hw : n ≤ bound K L A C) :
    fee b n (bound K L A C) ≤ 120*(K*(poly A C).eval L) := by sorry

theorem call_bound (hb : b < timePrecision L A C) (dual : Bool) :
    (b+3)*count K L D A C dual ≤ (Visit.calls K L D A C dual).length := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end
