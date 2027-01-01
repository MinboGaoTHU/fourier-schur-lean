import Reference.PulseCircuits.RestrictRounding
import Reference.Synthesis.UniformSynthesis
import Reference.PulseCircuits.VisitPayment
import Reference.CircuitPrimitives.FockUnitaryPulseFull
import Reference.PulseCircuits.MaskedLetter
import Reference.AlphabetCircuits.ClockFan
import Reference.PulseGeneration.PathAccept
import Reference.AlphabetCircuits.GridSurround

-- Pulse Slot Query Receipt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The joint driver runs both orientations at one fewer tensor control layer. The transcript counts the duplicated sign query as two distinct occurrences. -/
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

open QueryPhysical (squares Billed)
open PulseGrid PulseCompact
open Visit (parts controls)

def loadCount (b K L D : ℕ) (A C : ℝ) := encounters b (count K L D A C)
def record (b K L D : ℕ) (A C : ℝ) :=
  List.replicate (loadCount b K L D A C) (interactionBlock K L D)

theorem both_charged (hb : b < timePrecision L A C) (hL : 240 ≤ L) (K D : ℕ) :
    loadCount b K L D A C * 22^(Visit.controls K L D-1) ≤ Visit.allowance K L D A C := by sorry

theorem raw_count (hb : b < timePrecision L A C) (hL : 240 ≤ L) (K D : ℕ) :
    loadCount b K L D A C ≤ Visit.allowance K L D A C := by sorry

def Accounting (b K L D : ℕ) (A C : ℝ) : Prop :=
  let bs := record b K L D A C
  let G := PulseSparseSample.weightBudget (growth C) (A+1+1)
  squares bs ≤ K*(weightPoly A C + G).eval L ∧
  (∀ a ∈ bs, (a:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial +
    PulseSparseSample.alphabetPolynomial).eval L) ∧
  bs.length * Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C G)*L) ≤
    Real.exp (-A*L)

theorem billing (hb : b < timePrecision L A C) (hL : 240 ≤ L)
    (he : Visit.installed.{0} Z K k l j L D A C dual) : Accounting b K L D A C := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Check
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge the actual two-orientation circuit and its adjoint against the section 6 library. This assertion concerns the same list that acts on the time and mask superposition. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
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

open QueryPhysical (squares Billed)
open PulseGrid PulseCompact
open Visit (parts controls)

abbrev Size (b n : ℕ) (U : Bool → ℕ) :=
  1+(live b n+(live b n+(spanSize b n (U true)+spanSize b n (U false))))
theorem fits_size (b n : ℕ) (U : Bool → ℕ) : 1+live b n ≤ Size b n U := by sorry

def Check (Z : Circuit s) (b L : ℕ) (A C : ℝ) (h : j ≤ 2^p*2^w) (K D : ℕ)
    (U : Bool → ℕ) (F : Circuit (Size b (dataWidth K p w) U)) : Prop :=
  let n := dataWidth K p w
  let d := Visit.controls K L D-1
  let lib := Visit.parts Z (interactionBlock K L D) d
  let bs := record b K L D A C
  let e := fits_size b n U
  (∃ g ≤ 120*(K*(poly A C).eval L), Billed lib F g bs ∧ Billed lib (dagger F) g bs) ∧
  ∀ v : Sections b K j, Supported D v →
    let x := encoded h v
    let y := encoded h (pulse D digital v)
    ‖defect F e x y‖ ≤ ‖x‖*Real.exp (-A*L) ∧
    ‖defect (dagger F) e y x‖ ≤ ‖x‖*Real.exp (-A*L)

theorem check {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b < timePrecision L A C) (hk : 0 < K) (ht : allSizes A C ≤ L)
    (hn : dataWidth K p w ≤ bound K L A C)
    {V : ∀ i, Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+U i)}
    (hu : ∀ i, valid (u:=U i) (b:=timePrecision L A C) Z (Visit.controls K L D-1)
      (count K L D A C i) (bound K L A C) h hw hc i (Real.exp (-(A+1+1)*L)) (V i)) :
    Check Z b L A C h K D U (combine hb.le (positive hk p w) U V) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Packed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Dense and sparse alphabets produce the same concrete signed driver. All lengths at every mask share it, with the two orientations realized by distinct tapes for the same tensor device. -/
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

open QueryPhysical (squares Billed)
open PulseGrid PulseCompact
open Visit (parts controls)

def Packed (Z : Circuit s) (b L : ℕ) (A C : ℝ) (h : j ≤ 2^p*2^w) (K D : ℕ) : Prop :=
  ∃ hb : b < timePrecision L A C, ∃ hk : 0 < K,
  ∃ U : Bool → ℕ, ∃ V : ∀ i, Fin (timePrecision L A C+2) → Circuit (dataWidth K p w+U i),
    Check Z b L A C h K D U (combine hb.le (positive hk p w) U V)

theorem joint_issue {h : j ≤ 2^p*2^w} {hw : D ≤ 2^p*2^w} {hc : Fits p w K j D}
    (hb : b < timePrecision L A C) (hk : 0 < K) (ht : allSizes A C ≤ L)
    (hu : ∀ i, Issued Z L h hw hc i A C) : Packed Z b L A C h K D := by sorry

theorem physical (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hk : 0 < K) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hb : b < timePrecision L A C)
    (hz : solved Z (interactionGroup K L D) L (growth C) (innerGoal A))
    {F : Bool → TapeData} (hs : ∀ i, Supplies L D A C (growth C) i (F i)) :
    Packed Z b L A C (hj'.trans (width_le hg hr)) K D := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Summary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single device for both orientations, every alphabet and every supported input. Fixed clock machines precede the size parameters. The bit count may be chosen after installing the tables. -/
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

open QueryPhysical (squares Billed)
open PulseGrid PulseCompact
open Visit (parts controls)

open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
variable {σ : ℝ}

theorem common_device (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    let a := growth C
    let B := Tape.inner (A+1)
    let R := aim A a
    A ≤ R ∧
    ∃ Q : Bool → All.clocks B a, (∀ i, Outputs R C i (Q i)) ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal R) F s
           allSizes R C ≤ L → ∀ hx : 0 < K, 1 ≤ D →
             (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ Z : Circuit o, (Z.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved Z (interactionGroup K L D) L a (innerGoal R) ∧
             ∃ t : ∀ i, TapeValues R C i x,
               (∀ i, All.Copies R C (R+1+1) i (Q i) x (t i) ∧
                 PerVisit R C i (Q i) x hx (t i) ∧ Supplies L D R C a i (All.readTape (t i))) ∧
               ∀ m < timePrecision L R C,
                 Accounting m K L D R C ∧
                 ∀ (p w j : ℕ) (hg : 2^p = Moments.groupCount K (bits L countPower D))
                   (hr : 2^w = Moments.groupSize K (bits L countPower D)),
                   1 ≤ j → ∀ hj : j ≤ D, Packed Z m L R C (hj.trans (width_le hg hr)) K D := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Wire Zero
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact zero extension and static permutations. A placement keeps the same bit at each source position, with false on all positions outside the source image. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {X A B C D : Type} {m n N K j p w b : ℕ}

def Routed (u : X → A → Bool) (v : X → B → Bool) : Prop :=
  ∃ f : A ↪ B, (∀ x i, v x (f i) = u x i) ∧ (∀ j, j ∉ Set.range f → ∀ x, v x j = false)

theorem Routed.equiv {u : X → A → Bool} {v : X → B → Bool} (f : A ≃ B)
    (h : ∀ x i, v x (f i) = u x i) : Routed u v := by sorry

theorem Routed.refl (u : X → A → Bool) : Routed u u := by sorry

theorem Routed.trans {u : X → A → Bool} {v : X → B → Bool} {z : X → C → Bool}
    (h : Routed u v) (k : Routed v z) : Routed u z := by sorry

theorem Routed.reindex {u : X → A → Bool} {v : X → B → Bool} (h : Routed u v)
    {Y : Type} (f : Y → X) : Routed (fun y => u (f y)) (fun y => v (f y)) := by sorry

def pair (u : X → A → Bool) (v : X → B → Bool) : X → A ⊕ B → Bool :=
  fun x => Sum.elim (u x) (v x)

theorem Routed.pairing {u : X → A → Bool} {v : X → B → Bool}
    {q : X → C → Bool} {r : X → D → Bool} (h : Routed u v) (k : Routed q r) :
    Routed (pair u q) (pair v r) := by sorry

theorem Routed.append {u : X → Bits m} {v : X → Bits n} :
    Routed (pair u v) (fun x => Fin.append (u x) (v x)) := by sorry

theorem Routed.separate {u : X → Bits m} {v : X → Bits n} :
    Routed (fun x => Fin.append (u x) (v x)) (pair u v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Query Session
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The actual phase-correction script of section 6 fits a single signed pulse table. The same accuracy choice handles every query length. -/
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

open QueryPhysical (squares Billed)
open PulseGrid PulseCompact
open Visit (parts controls)

open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
variable {σ : ℝ}

open QueryPulseThreshold (callBits callExponent)
variable {r : ℕ}

def requested (A : ℝ) (r : ℕ) := QueryPulseThreshold.callExponent (A+6) 1 r + 4

theorem request_pos (hA : 0 ≤ A) (r : ℕ) : 0 < requested A r := by sorry

theorem table_room (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (h : requested A r ≤ σ) :
    callBits L (A+6) 1 r < timePrecision L σ C := by sorry

theorem session_charge (h : requested A r ≤ σ) (L : ℕ) :
    Real.exp (-σ*L) ≤ Real.exp (-QueryPulseThreshold.callExponent (A+6) 1 r*L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Wire Letter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The alphabet inclusion adds only high zeros. This includes the set bit of each physical letter and every high address bit absent from the smaller alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {X A B C D : Type} {m n N K j p w b : ℕ}

open OriginalAlphabet (inside)
open RoutingCircuit (toBits toBits_val)

theorem digit (a : Fin j) (i : Fin (width (Fin j))) :
    code a i = (a.val).testBit i.val := by sorry

theorem letter (h : j ≤ 2^p*2^w) : Routed (code (A:=Fin j)) (fun i => code (inside h i)) := by sorry

theorem Routed.array {ι : Type} [Fintype ι] [Encoding A] [Encoding B] {f : A → B}
    (h : Routed (code (A:=A)) (fun i => code (f i))) :
    Routed (code (A:=ι → A)) (fun i => code (f ∘ i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Array
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Split a two-sided word into its two contiguous site families and extend their addresses. The masks stay separate at this stage. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {X A B C D : Type} {m n N K j p w b : ℕ}

open Tableaux (Word)
open OriginalAlphabet (inside)
open OriginalAlphabet.Retained (front)
open Control (pack)

theorem split_word (m n j : ℕ) :
    Routed (code (A:=Word (m+n) j)) (pair (fun x => code (x ∘ Fin.castAdd n))
      (fun x => code (x ∘ Fin.natAdd m))) := by sorry

theorem extend_word (K : ℕ) (h : j ≤ 2^p*2^w) :
    Routed (code (A:=Word (K+K) j)) (pair
      (fun x => code (OriginalAlphabet.word K (inside h) (x ∘ Fin.castAdd K)))
      (fun x => code (OriginalAlphabet.word K (inside h) (x ∘ Fin.natAdd K)))) := by sorry

theorem Routed.gather {u : X → A → Bool} {v : X → B → Bool} {q : X → Bits m} {r : X → Bits n}
    (h : Routed u q) (k : Routed v r) :
    Routed (pair u v) (fun x => Fin.append (q x) (r x)) := by sorry

theorem Routed.front_pair {u : X → A → Bool} {v : X → B → Bool} {q : X → Bits m}
    {r : X → Bits n} (h : Routed u q) (k : Routed v r) :
    Routed (pair u v) (fun x => pack (front m n) (q x) (r x)) := by sorry

theorem Routed.view {u : X → Bits m} {v : X → Bits n} {q : X → A → Bool}
    {r : X → B → Bool} (h : Routed u q) (k : Routed v r) :
    Routed (fun x => Fin.append (u x) (v x)) (pair q r) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrange
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exchange time and polarity, interleave both masks with their own sites, and transport to the concrete physical ordering of the two words. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {X A B C D : Type} {m n N K j p w b : ℕ}

open OriginalAlphabet (inside)
open Tableaux (Word)

theorem order_six {E F : Type} (t : X → A → Bool) (d : X → B → Bool)
    (a : X → C → Bool) (b : X → D → Bool) (l : X → E → Bool) (r : X → F → Bool) :
    Routed (pair (pair t (pair d (pair a b))) (pair l r))
      (pair d (pair t (pair (pair a l) (pair b r)))) := by sorry

theorem physical_words (x : X → Pair p w K) :
    Routed (pair
      (pair (fun z => code (x z).1.1) (fun z => code (x z).1.2))
      (pair (fun z => code (x z).2.1) (fun z => code (x z).2.2)))
      (fun z => words (x z)) := by sorry

theorem times (b K : ℕ) :
    Routed (code (A:=Controls b K)) (pair (fun x => code x.1)
      (pair (fun x => code x.2.1) (pair (fun x => code x.2.2.1) (fun x => code x.2.2.2)))) := by sorry

theorem query (b K : ℕ) (h : j ≤ 2^p*2^w) :
    Routed (code (A:=Controls b K × Word (K+K) j)) (fun z => Query.layout h z.1 z.2) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Install
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The embedding extends to a permutation with at most one SWAP per packet bit. Its gates touch the packet alone, even if additional workspace is present. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {X A B C D : Type} {m n N K j p w b : ℕ}

theorem Routed.permute {u : X → Bits m} {v : X → Bits n} (h : Routed u v) :
    m ≤ n ∧ ∃ e : Equiv.Perm (Fin n), ∀ x, Reach.leading n (u x) ∘ e = v x := by sorry

theorem Routed.install {u : X → Bits m} {v : X → Bits n} (h : Routed u v) (hw : n ≤ N) :
    ∃ hm : m ≤ N, ∃ c : Circuit N, c.length ≤ n ∧
      ∀ x, run c (ReachPad hm (ket (u x))) = ReachPad hw (ket (v x)) := by sorry

theorem install (b K : ℕ) (h : j ≤ 2^p*2^w) (hw : 1+live b (dataWidth K p w) ≤ N) :
    ∃ hm : wiresCount b K j ≤ N, ∃ c : Circuit N, c.length ≤ 1+live b (dataWidth K p w) ∧
      ∀ v : Sections b K j, run c (ReachPad hm (QueryPhysical.state v)) = ReachPad hw (encoded h v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Delivery
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Wiring and its inverse are charged around the very same pulse sequence, with the retained time, both masks and all auxiliary registers included in the error. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid

variable {lib : Library} {u F : Circuit N} {qs : List ℕ}

def wrap (u F : Circuit N) := u ++ F ++ dagger u

theorem paid (u : Circuit N) (hf : Billed lib F g qs) :
    Billed lib (wrap u F) (u.length+g+u.length) qs := by sorry

theorem adjoint (u F : Circuit N) : dagger (wrap u F) = wrap u (dagger F) := by sorry

theorem exact_defect (u F : Circuit N) {h : n ≤ N} {e : m ≤ N} {x y : Space n}
    {a b : Space m} (hx : run u (ReachPad h x) = ReachPad e a)
    (hy : run u (ReachPad h y) = ReachPad e b) :
    ‖defect (wrap u F) h x y‖ = ‖defect F e a b‖ := by sorry

theorem digital_norm {x y : Space (wiresCount b K j)} (h : digitalStep b K j D x y) :
    ‖y‖ = ‖x‖ := by sorry

def translated (lib : Library) (b K j D B : ℕ) (qs : List ℕ) (δ : ℝ) : Prop :=
  ∃ N, ∃ h : wiresCount b K j ≤ N, ∃ F : Circuit N, ∃ g ≤ B,
    Billed lib F g qs ∧ Billed lib (dagger F) g qs ∧
    ∀ x y, digitalStep b K j D x y → ‖defect F h x y‖ ≤ δ*‖x‖

theorem deliver {h : j ≤ 2^p*2^w} {U : Bool → ℕ}
    {F : Circuit (Size b (dataWidth K p w) U)}
    (hc : Check Z b L A C h K D U F) :
    translated (Visit.parts Z (interactionBlock K L D) (Visit.controls K L D-1))
       b K j D (2*(1+live b (dataWidth K p w))+120*(K*(poly A C).eval L))
       (record b K L D A C) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Compress
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preserve the exact two transcripts when removing untouched wires. Tensor charges and ordinary gates remain separate, including when a transcript escalates through embedded controls. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid

open Visit (Wiring reduced actualPair)
variable {lib : Library} {qs : List ℕ}

theorem shrink {a : ℕ} {e : Layout N n a} {F : Circuit N}
    (h : Billed lib F g qs) {P : Circuit n} (hw : Wiring e F P) :
    Billed (reduced lib) P g qs := by sorry

theorem actual (hp : Priced lib R) (h : translated lib b K j D B qs δ) :
    actualPair (reduced lib) (digitalStep b K j D) B (B+squares qs*R) qs δ := by sorry

theorem compile {G : ℕ} {T : ℝ} {u : ℕ}
    (h : actualPair lib (digitalStep b K j D) B u qs δ)
    (hB : B ≤ G) (hu : 2*u ≤ G) (hq : squares qs ≤ G)
    (hm : ∀ a ∈ qs, (a:ℝ) ≤ T) : Compiles lib (digitalStep b K j D) G T δ := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Tariff
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Both wire permutations have linear cost in the number of sites times a polynomial of the level. No tensor charge is spent on the change of representation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)

def setup (P : Polynomial ℕ) : Polynomial ℕ :=
  let x := (Polynomial.X : Polynomial ℕ)
  2*(1+2*x^2+2*(x^2+2))+120*P

def ordinaryPoly (A C : ℝ) := setup (poly A C)

def squarePoly (A C : ℝ) := weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)
def ceilingPoly := alphabetPolynomial + PulseSparseSample.alphabetPolynomial

theorem ordinary_eval (P : Polynomial ℕ) (L : ℕ) :
    (setup P).eval L = 2*(1+2*L^2+2*(L^2+2))+120*P.eval L := by sorry

theorem clock_size (ht : allSizes A C ≤ L) (hb : b < timePrecision L A C) :
    2*b+4 ≤ 2*L^2 := by sorry

theorem gate_limit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (ht : allSizes A C ≤ L) (hb : b < timePrecision L A C) (hk : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) :
    2*(1+live b (dataWidth K p w))+120*(K*(poly A C).eval L) ≤ K*(ordinaryPoly A C).eval L := by sorry

theorem packed {h : j ≤ 2^p*2^w}
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (ht : allSizes A C ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hp : Packed Z b L A C h K D) :
    translated (Visit.parts Z (interactionBlock K L D) (Visit.controls K L D-1))
       b K j D (K*(ordinaryPoly A C).eval L) (record b K L D A C) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Machine
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One actual tensor device for all masks, clock widths and alphabets of a size request. The two uniform time-tape programs are fixed before the request. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

def available (Z : Circuit s) (K L D : ℕ) (A C : ℝ) :=
  ∀ b < timePrecision L A C, Accounting b K L D A C ∧
    ∀ j, 1 ≤ j → j ≤ D →
      translated (Visit.parts Z (interactionBlock K L D) (Visit.controls K L D-1))
        b K j D (K*(ordinaryPoly A C).eval L) (record b K L D A C) (Real.exp (-A*L))

def allowance (K L D : ℕ) (A C σ F G : ℝ) (t E : ℕ) :=
  let B := interactionBlock K L D
  fourierPrice B L G σ (directFourier B L (growth C) (innerGoal A) F t) E

def installed (Z : Circuit s) (K L D : ℕ) (A C σ F G : ℝ) (t E : ℕ) :=
  (Z.length:ℝ) ≤ allowance K L D A C σ F G t E ∧
    Visit.solved Z (interactionGroup K L D) L (growth C) (innerGoal A) ∧
    available Z K L D A C

def receipts {B : ℝ} (A C : ℝ) (Q : Bool → All.clocks B (growth C)) (x : ℕ)
    (hx : 0 < upper x) :=
  ∃ t : ∀ i, TapeValues A C i x, ∀ i, All.Copies A C (A+1+1) i (Q i) x (t i) ∧
    PerVisit A C i (Q i) x hx (t i) ∧
    Supplies (All.L x) (All.d x) A C (growth C) i (All.readTape (t i))

theorem generated (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    let U := aim A (growth C)
    ∃ Q : Bool → All.clocks (Tape.inner (A+1)) (growth C), (∀ i, Outputs U C i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           allSizes U C ≤ L → ∀ hx : 0 < K, 1 ≤ D →
             (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
             receipts U C Q x hx ∧
             ∃ s, ∃ Z : Circuit s, installed Z K L D U C σ F G t E := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Supply
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Pick the base device once per positive slot size, after the two printing machines are fixed, and install it for every retained time and all requested letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

def Supply (M L D : ℕ) (A C σ F G : ℝ) (t E : ℕ) :=
  ∃ W : Fin M → ℕ, ∃ Z : ∀ i, Circuit (W i),
    ∀ i : Fin M, installed (Z i) (i.val+1) L D A C σ F G t E

theorem request (hL : 1 ≤ L) (K D : ℕ) :
    upper (key (0,0,K,D,L-1)) = K ∧ All.d (key (0,0,K,D,L-1)) = D ∧
    All.L (key (0,0,K,D,L-1)) = L := by sorry

theorem assembled (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    let U := aim A (growth C)
    ∃ Q : Bool → All.clocks (Tape.inner (A+1)) (growth C), (∀ i, Outputs U C i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ L ≥ allSizes U C, ∀ D M : ℕ, 1 ≤ D →
        (D:ℝ) ≤ Real.exp (C*L) → (M:ℝ) ≤ Real.exp (C*L) →
        (∀ K : ℕ, 0 < K → K ≤ M → ∃ hx, receipts U C Q (key (0,0,K,D,L-1)) hx) ∧
        Supply M L D U C σ F G t E := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Menu
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A single tensor library includes the installed circuits at all slot sizes. The scale factor is an explicit ceiling of the largest gate bound per squared dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

variable {W : Fin M → ℕ} {V : ∀ i, Circuit (W i)}

def menu (L D : ℕ) (V : ∀ i, Circuit (W i)) : Library :=
  fun n a c => ∃ i : Fin M, Visit.parts (V i) (interactionBlock (i.val+1) L D)
    (Visit.controls (i.val+1) L D-1) n a c

def unitPrice (K L D : ℕ) (A C σ F G : ℝ) (t E : ℕ) : ℕ :=
  let B := interactionBlock K L D
  ⌈(22:ℝ)^(Visit.controls K L D-1)*allowance K L D A C σ F G t E / B^2⌉₊

def rate (M L D : ℕ) (A C σ F G : ℝ) (t E : ℕ) :=
  Finset.univ.sup fun i : Fin M => unitPrice (i.val+1) L D A C σ F G t E

theorem rate_of_device (hL : 240 ≤ L) (h : installed Z K L D A C σ F G t E) :
    22^(Visit.controls K L D-1)*Z.length ≤ (interactionBlock K L D)^2 *
      unitPrice K L D A C σ F G t E := by sorry

theorem priced_menu (hL : 240 ≤ L)
    (h : ∀ i, installed (V i) (i.val+1) L D A C σ F G t E) :
    Priced (menu L D V) (rate M L D A C σ F G t E) := by sorry

theorem change_lib {lib lib' : Library} {U : Circuit N} {qs : List ℕ}
    (inc : ∀ n a c, lib n a c → lib' n a c) (h : Billed lib U g qs) : Billed lib' U g qs := by sorry

theorem translated_menu (h : ∀ i, installed (V i) (i.val+1) L D A C σ F G t E)
    (hb : b < timePrecision L A C) (hk : 0 < K) (hm : K ≤ M)
    (hj : 1 ≤ j) (hd : j ≤ D) :
    Accounting b K L D A C ∧
    translated (menu L D V) b K j D (K*(ordinaryPoly A C).eval L)
      (record b K L D A C) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Bank
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Install both clock orientations in the Section 6 Bank. Keep the stronger individual gate and query estimates beside the common budget, which must also accommodate all active workspace. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

open Visit (actualPair reduced)
variable {W : Fin M → ℕ} {V : ∀ i, Circuit (W i)} {lib : Library}

abbrev budgetAt (L : ℕ) (A C : ℝ) (R : ℕ) :=
  2*((ordinaryPoly A C).eval L+(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L*R) +
    (weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L + (alphabetPolynomial + PulseSparseSample.alphabetPolynomial).eval L

def exactSlots (lib : Library) (M L D : ℕ) (A C : ℝ) (R : ℕ) :=
  ∀ b < timePrecision L A C, ∀ K, 0 < K → K ≤ M → ∀ j, 1 ≤ j → j ≤ D →
    let qs := record b K L D A C
    let u := K*(ordinaryPoly A C).eval L
    Accounting b K L D A C ∧ actualPair lib (digitalStep b K j D) u
      (u+squares qs*R) qs (Real.exp (-A*L))

theorem exact_slots (hL : 240 ≤ L)
    (h : ∀ i, installed (V i) (i.val+1) L D A C σ F G t E) :
    exactSlots (reduced (menu L D V)) M L D A C (rate M L D A C σ F G t E) := by sorry

theorem arithmetic {P Q H x : ℕ} (h : x ≤ K*Q) :
    let G := 2*(P+Q*R)+Q+H
    K*P ≤ K*G ∧ 2*(K*P+x*R) ≤ K*G ∧ x ≤ K*G ∧ H ≤ G := by sorry

theorem one {P Q H : ℕ} {qs : List ℕ} (hs : squares qs ≤ K*Q)
    (hm : ∀ a ∈ qs, (a:ℝ) ≤ max 1 ((K:ℝ)/D)*H)
    (hc : actualPair lib (digitalStep b K j D) (K*P) (K*P+squares qs*R) qs δ) :
    let G := 2*(P+Q*R)+Q+H
    Compiles lib (digitalStep b K j D) (K*G) (max 1 ((K:ℝ)/D)*G) δ := by sorry

theorem bank_core {P Q H : ℕ} {qs : ℕ → List ℕ}
    (hs : ∀ K, 0 < K → K ≤ M → ∀ j, 1 ≤ j → j ≤ D →
      squares (qs K) ≤ K*Q ∧ (∀ a ∈ qs K, (a:ℝ) ≤ max 1 ((K:ℝ)/D)*H) ∧
      actualPair lib (digitalStep b K j D) (K*P) (K*P+squares (qs K)*R) (qs K) δ)
    (hp : Priced lib R) (hδ : 0 ≤ δ) (hM : 0 < M) (hr : 0 < r) (hd : r ≤ D) :
    QuerySegmentsBank.Bank lib b M r D (2*(P+Q*R)+Q+H) R δ := by sorry

theorem bank (hp : Priced lib R) (h : exactSlots lib M L D A C R)
    (hb : b < timePrecision L A C) (hM : 0 < M) (hr : 0 < r) (hd : r ≤ D) :
    QuerySegmentsBank.Bank lib b M r D (budgetAt L A C R) R (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Session
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Supply the phase-correction layer with one library, at its requested retained clock width and precision, across every query size and both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

variable {lib : Library}

theorem issued (hL : 240 ≤ L) (hs : Supply M L D A C σ F G t E) :
    ∃ lib : Library, let R := rate M L D A C σ F G t E
      Priced lib R ∧ exactSlots lib M L D A C R := by sorry

theorem all_banks (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    let U := aim A (growth C)
    ∃ Q : Bool → All.clocks (Tape.inner (A+1)) (growth C), (∀ i, Outputs U C i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ L ≥ allSizes U C, ∀ D M : ℕ, 1 ≤ D → 0 < M →
        (D:ℝ) ≤ Real.exp (C*L) → (M:ℝ) ≤ Real.exp (C*L) →
        (∀ K : ℕ, 0 < K → K ≤ M → ∃ hx, receipts U C Q (key (0,0,K,D,L-1)) hx) ∧
        ∃ lib : Library, let R := rate M L D U C σ F G t E
          exactSlots lib M L D U C R ∧
          ∀ b < timePrecision L U C, ∀ r, 0 < r → r ≤ D →
            QuerySegmentsBank.Bank lib b M r D (budgetAt L U C R) R (Real.exp (-U*L)) := by sorry

open QueryPulseThreshold (callBits callExponent)
theorem session (hσ : Rank.omega < σ) (hA : 0 ≤ A) (hC : 1 ≤ C) (r : ℕ) :
    let U := aim (requested A r) (growth C)
    ∃ Q : Bool → All.clocks (Tape.inner (requested A r+1)) (growth C), (∀ i, Outputs U C i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ L ≥ allSizes U C, ∀ D M : ℕ, 1 ≤ D → 0 < M →
        (D:ℝ) ≤ Real.exp (C*L) → (M:ℝ) ≤ Real.exp (C*L) →
        (∀ K : ℕ, 0 < K → K ≤ M → ∃ hx, receipts U C Q (key (0,0,K,D,L-1)) hx) ∧
        ∃ lib : Library, let R := rate M L D U C σ F G t E
          exactSlots lib M L D U C R ∧ Real.exp (-U*L) ≤
            Real.exp (-QueryPulseThreshold.callExponent (A+6) 1 r*L) ∧
          ∀ d, 0 < d → d ≤ D →
            QuerySegmentsBank.Bank lib (callBits L (A+6) 1 r) M d D
              (budgetAt L U C R) R (Real.exp (-U*L)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Price
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Direct tensor pricing. Bound the binary logarithm in the cost of a concrete Fourier child by the square of the level, uniformly over all slot dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

open HaarFinalParam (degree)
variable {u : ℕ}

theorem dimension (hD : 1 ≤ D) (hu : 1 ≤ u) (hM : K ≤ D*u) (hL : 4 ≤ L) :
    interactionBlock K L D ≤ u*L^(degree countPower+1) := by sorry

def logFactor (A C : ℝ) :=
  2*callFactor (growth C)+ (callAccuracy (growth C) (innerGoal A)+12)

theorem log_bound {z a : ℝ} (hb : 1 ≤ b) (h : (b:ℝ) ≤ Real.exp (a*L))
    (hz : 0 ≤ z) (hu : 2*a+z ≤ L) :
    let y := Real.log (((b^2:ℕ):ℝ) / Real.exp (-z*L))
    0 ≤ y ∧ y ≤ (L:ℝ)^2 := by sorry

theorem child_log (hA : 0 < A) (hL : 240 ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hl : logFactor A C ≤ L) :
    let b := interactionBlock K L D
    let y := Real.log (((b^2:ℕ):ℝ) /
      Real.exp (-(callAccuracy (growth C) (innerGoal A)+12)*L))
    0 ≤ y ∧ y ≤ (L:ℝ)^2 := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Child
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! After division by the square of the dimension, the direct implementation contributes at most the sixth power of the block size times a fixed power of the level. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

variable {u : ℕ}

theorem direct_cost {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ (L:ℝ)^2)
    (hl : F ≤ L) (b t E : ℕ) (hL : 1 ≤ L) :
    F*((b^2:ℕ):ℝ)^4*y^t ≤ (b:ℝ)^8*L^(2*t+E+1) := by sorry

theorem child_gates (hb : 1 ≤ b) (hl : G ≤ L) (t E : ℕ) (hL : 1 ≤ L) :
    G*(b:ℝ)^(4:ℝ)*(L:ℝ)^E ≤ (b:ℝ)^8*L^(2*t+E+1) := by sorry

theorem child_price (hA : 0 < A) (hL : 240 ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hl : logFactor A C ≤ L) (hF' : F ≤ L) (hG' : G ≤ L) :
    allowance K L D A C 4 F G t E ≤ (interactionBlock K L D:ℝ)^8*L^(2*t+E+2) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Rate
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed degree valid for all M and D. The sixth power comes from the direct child bound divided by b². It is kept separate from ordinary gates and the query-square budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

open HaarFinalParam (degree)
variable {u : ℕ}

def rateDegree (t E : ℕ) := (degree countPower+1)*6+(2*t+E+2)+1

theorem unit_bound {p d : ℕ} {V : ℝ}
    (hb : 1 ≤ b) (hd : d ≤ 2) (hL : 484 ≤ L) (hp : b ≤ u*L^p)
    (hh : V ≤ (b:ℝ)^8*L^(2*t+E+2)) :
    ⌈(22:ℝ)^d*V / (b:ℝ)^2⌉₊ ≤ u^6*L^(p*6+(2*t+E+2)+1) := by sorry

theorem rate_bound (hA : 0 < A) (hL : 484 ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hl : logFactor A C ≤ L) (hF : F ≤ L) (hG : G ≤ L) (hd : 1 ≤ D)
    (hu : 1 ≤ u) (hm : M ≤ D*u) :
    rate M L D A C 4 F G t E ≤ u^6 * L^rateDegree t E := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Scale
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Choose a common polynomial degree for the slot budget and the implementation rate, keeping the dependence on the aspect ratio visible. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

variable {u : ℕ}

theorem poly_scaling (P Q H : Polynomial ℕ) (e : ℕ) :
    ∃ a k : ℕ, 2 ≤ k ∧ ∀ L ≥ a, ∀ u : ℕ, 1 ≤ u → ∀ R ≤ u^6*L^e,
      R ≤ u^6*L^k ∧ 2*(P.eval L+Q.eval L*R)+Q.eval L+H.eval L ≤ u^6*L^k := by sorry

theorem scaling (hA : 0 < A) (C F G : ℝ) (t E : ℕ) :
    ∃ a k : ℕ, 2 ≤ k ∧ ∀ L ≥ a, ∀ M D u : ℕ, 1 ≤ D → (D:ℝ) ≤ Real.exp (C*L) →
      1 ≤ u → M ≤ D*u →
      let R := rate M L D A C 4 F G t E
      R ≤ u^6*L^k ∧ budgetAt L A C R ≤ u^6*L^k := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Threshold
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One size threshold and one degree work for all retained controls, both sides of each task, and every positive site and alphabet bound within the exponential envelope. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

open QueryPulseThreshold (callBits)

def layerSlots (lib : Library) (L M D r R : ℕ) (A C U : ℝ) :=
  exactSlots lib M L D U C R ∧
  Real.exp (-U*L) ≤ Real.exp (-QueryPulseThreshold.callExponent (A+6) 1 r*L) ∧
  ∀ d, 0 < d → d ≤ D → QuerySegmentsBank.Bank lib (callBits L (A+6) 1 r)
    M d D (budgetAt L U C R) R (Real.exp (-U*L))

theorem threshold (hA : 0 ≤ A) (hC : 1 ≤ C) (r : ℕ) :
    let U := aim (requested A r) (growth C)
    ∃ Q : Bool → All.clocks (Tape.inner (requested A r+1)) (growth C), (∀ i, Outputs U C i (Q i)) ∧
    ∃ a k : ℕ, 2 ≤ k ∧ ∀ L ≥ a, ∀ D M : ℕ, 1 ≤ D → 0 < M →
      (D:ℝ) ≤ Real.exp (C*L) → (M:ℝ) ≤ Real.exp (C*L) →
      (∀ K : ℕ, 0 < K → K ≤ M → ∃ hx, receipts U C Q (key (0,0,K,D,L-1)) hx) ∧
      ∃ lib : Library, ∃ R : ℕ, layerSlots lib L M D r R A C U ∧
        ∀ u : ℕ, 1 ≤ u → M ≤ D*u → R ≤ u^6*L^k ∧ budgetAt L U C R ≤ u^6*L^k := by sorry

theorem powers {u k : ℕ} (hL : 1 ≤ L)
    (h : ∀ q : ℕ, 1 ≤ q → M ≤ D*q → R ≤ q^6*L^k ∧ B ≤ q^6*L^k)
    (hm : M ≤ D*L^u) : R ≤ L^(u*6+k) ∧ B ≤ L^(u*6+k) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Phase
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Interface for the fixed-length narrow-width basis theorem. The accuracy includes the four extra logarithm charges and the six extra layer charges. Constants precede all site and alphabet bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r : ℕ} {A C δ σ : ℝ} {Z : Circuit s}
open PulseCompact (defect)
open OriginalAlphabet (timePrecision)
open Restrict (poly)
open Visit (budget)
open PulseGrid
open OriginalAlphabet
open HaarFinalParam (bits power)
open PaddedPhysical (countPower)
open OriginalAlphabet.PulseAddress OriginalAlphabet.PulseAddress.Bank
open Visit.Printer
open WithBank (aim aim_le)
open GridPrinter.Request (key parse_key)
variable {a F G : ℝ} {E t : ℕ}

open QueryPulseThreshold (callBits)
variable {lib : Library}

def provision (M L D r : ℕ) (A : ℝ) (k : ℕ) : Prop :=
  ∃ lib : Library, ∃ R G : ℕ, ∃ δ : ℝ,
    (∀ d, 0 < d → d ≤ D → QuerySegmentsBank.Bank lib (callBits L (A+4+6) 1 r) M d D G R δ) ∧
    δ ≤ Real.exp (-QueryPulseThreshold.callExponent (A+4+6) 1 r * L) ∧
    (∀ u : ℕ, 1 ≤ u → M ≤ D*u → R ≤ u^6*L^k ∧ G ≤ u^6*L^k) ∧
    exactSlots lib M L D (aim (requested (A+4) r) (growth 1)) 1 R

theorem phase (hA : 0 ≤ A) (r : ℕ) :
    let U := aim (requested (A+4) r) (growth 1)
    ∃ Q : Bool → All.clocks (Tape.inner (requested (A+4) r+1)) (growth 1),
      (∀ i, Outputs U 1 i (Q i)) ∧
    ∃ a k : ℕ, 2 ≤ k ∧ ∀ L ≥ a, QueryPulseThreshold.threshold (A+4+6) 1 r ≤ L ∧
    ∀ D M : ℕ, 1 ≤ D → 0 < M → (D:ℝ) ≤ Real.exp L → (M:ℝ) ≤ Real.exp L →
      (∀ K : ℕ, 0 < K → K ≤ M → ∃ hx, receipts U 1 Q (key (0,0,K,D,L-1)) hx) ∧
      provision M L D r A k := by sorry

theorem ready {k u : ℕ} (h : provision M L D r A k) (hL : 1 ≤ L)
    (hd : 0 < d) (hd' : d ≤ D) (hm : M ≤ D*L^u) :
    ∃ lib : Library, ∃ R G : ℕ, ∃ δ : ℝ,
      QuerySegmentsBank.Bank lib (callBits L (A+4+6) 1 r) M d D G R δ ∧
      δ ≤ Real.exp (-QueryPulseThreshold.callExponent (A+4+6) 1 r * L) ∧
      G ≤ L^(u*6+k) ∧ R ≤ L^(u*6+k) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Natural
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The compact physical representation has a polarity bit, the signed clock, the two masks in order and row-major binary letters. Addressing does not invoke the arbitrary function encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)

def size (b K m : ℕ) := 1+(2*b+4+((K+K)*1+(K+K)*m))

def masksAt (c : Controls b K) : Bits ((K+K)*1) :=
  (GridTensorCore.read (rows (K+K) 1)).symm (fun i => code (join c.2.2.1 c.2.2.2 i))

def fields (z : Word (K+K) j) : Bits ((K+K)*Nat.clog 2 j) :=
  (GridTensorCore.read (rows (K+K) (Nat.clog 2 j))).symm (fun i => code (z i))

def compact (c : Controls b K) (z : Word (K+K) j) : Bits (size b K (Nat.clog 2 j)) :=
  join (code c.2.1) (join (code c.1) (join (masksAt c) (fields (K:=K) z)))

def initial (v : Sections b K j) : Space (size b K (Nat.clog 2 j)) :=
  ∑ z : Controls b K × Word (K+K) j, v z.1 z.2 • ket (compact z.1 z.2)

theorem mask_read (c : Controls b K) (i : Fin (K+K)) :
    GridTensorCore.read (rows (K+K) 1) (masksAt c) i = code (join c.2.2.1 c.2.2.2 i) := by sorry

theorem field_read (z : Word (K+K) j) (i : Fin (K+K)) :
    GridTensorCore.read (rows (K+K) (Nat.clog 2 j)) (fields (K:=K) z) i = code (z i) := by sorry

theorem bits_fit (h : j ≤ 2^p*2^w) : Nat.clog 2 j ≤ digits p w := by sorry

theorem local_field (h : j ≤ 2^p*2^w) (v : Fin j) :
    code (inside h v) ∘ low p w = Reach.leading (digits p w) (code v) := by sorry

theorem local_word (h : j ≤ 2^p*2^w) (c : Controls b K) (z : Word (K+K) j) (i : Fin (K+K)) :
    GridTensorCore.read (rows (K+K) (digits p w+1)) (words (includeWord h c z)) i =
      join (Reach.leading (digits p w) (code (z i))) (code (join c.2.2.1 c.2.2.2 i)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Scatter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A row-major address permutation moves the mask of each letter to the front and separates the high zero wires. The formulas include zero-width letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)

def exchange (m n : ℕ) : Fin (m+n) ≃ Fin (n+m) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

theorem exchange_bits (x : Bits n) (y : Bits m) :
    join x y ∘ exchange m n = join y x := by sorry

def scatter (g m t : ℕ) (h : d = m+t) : Fin (g*(d+1)) ≃ Fin (g*1+(g*m+g*t)) :=
  (Stripe.merge g d 1).trans ((exchange (g*d) (g*1)).trans
    (RowMove.combine (Equiv.refl _) (Stripe.split g m t h)))

theorem scatter_bits (h : d = m+t) (x : Bits (g*1)) (y : Bits (g*m)) (i : Fin g) :
    GridTensorCore.read (rows g (d+1))
      (join x (join y (zeros (g*t))) ∘ scatter g m t h) i =
      join (Reach.leading d (GridTensorCore.read (rows g m) y i))
        (GridTensorCore.read (rows g 1) x i) := by sorry

theorem scatter_layout (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (c : Controls b K) (z : Word (K+K) j) :
    join (masksAt c) (join (fields (K:=K) z) (zeros ((K+K)*t))) ∘
      scatter (K+K) (Nat.clog 2 j) t ht = words (includeWord h c z) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Shift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Shift the row permutation past the retained controls. All unused high digits form one clean suffix in the compact representation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)

def large (b K m t : ℕ) :=
  1+(2*b+4+((K+K)*1+((K+K)*m+(K+K)*t)))

theorem room (b K m t : ℕ) : size b K m ≤ large b K m t := by sorry

def shift (b K m t : ℕ) (ht : digits p w = m+t) :
    Fin (1+live b (dataWidth K p w)) ≃ Fin (large b K m t) :=
  RowMove.combine (Equiv.refl (Fin 1)) (RowMove.combine (Equiv.refl (Fin (2*b+4)))
    (scatter (K+K) m t ht))

theorem width_shift (b K m t : ℕ) (ht : digits p w = m+t) :
    1+live b (dataWidth K p w) = large b K m t := by sorry

theorem pad_front (hn : n ≤ N) (x : Bits m) (y : Bits n) :
    Reach.leading (m+N) (join x y) = join x (Reach.leading N y) := by sorry

theorem prefixed (e : Fin n ≃ Fin N) (h : m ≤ N) (x : Bits m) (y : Bits n)
    (z : Bits g) (he : Reach.leading N x ∘ e = y) :
    Reach.leading (g+N) (join z x) ∘ RowMove.combine (Equiv.refl (Fin g)) e = join z y := by sorry

theorem front (z : Bits m) (x : Bits n) : pack (Retained.front m n) z x = join z x := by sorry

theorem prefixed_pack (e : Fin n ≃ Fin N) (h : m ≤ N) (x : Bits m) (y : Bits n)
    (z : Bits g) (he : Reach.leading N x ∘ e = y) :
    Reach.leading (g+N) (join z x) ∘ RowMove.combine (Equiv.refl (Fin g)) e =
      pack (Retained.front g n) z y := by sorry

theorem payload (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (c : Controls b K) (z : Word (K+K) j) :
    Reach.leading ((K+K)*1+((K+K)*Nat.clog 2 j+(K+K)*t))
      (join (masksAt c) (fields (K:=K) z)) ∘ scatter (K+K) (Nat.clog 2 j) t ht =
      words (includeWord h c z) := by sorry

theorem shift_bits (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (c : Controls b K) (z : Word (K+K) j) :
    Reach.leading (large b K (Nat.clog 2 j) t) (compact c z) ∘
      shift b K (Nat.clog 2 j) t ht = Query.layout h c z := by sorry

theorem shift_state (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (v : Sections b K j) :
    transport (shift b K (Nat.clog 2 j) t ht) (encoded h v) =
      ReachPad (room b K _ t) (initial v) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Physical
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Transport the full device onto the compact register without adding gates or changing an angle. The all-zero suffix includes every high digit left out of the compact encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)

open PulseRoutePlace (padWires)

def route (ht : digits p w = m+t) (hn : 1+live b (dataWidth K p w) ≤ N) :
    Equiv.Perm (Fin N) :=
  let e := Nat.add_sub_of_le hn
  padWires (shift b K m t ht) _ e (by rw [← width_shift b K m t ht]; exact e)

theorem route_le (ht : digits p w = m+t) (hn : 1+live b (dataWidth K p w) ≤ N) :
    size b K m ≤ N := by sorry

theorem route_state (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (hn : 1+live b (dataWidth K p w) ≤ N) (v : Sections b K j) :
    transport (route ht hn) (ReachPad hn (encoded h v)) = ReachPad (route_le ht hn) (initial v) := by sorry

theorem norm_initial (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (v : Sections b K j) :
    ‖initial v‖ = ‖QueryPhysical.state v‖ := by sorry

theorem route_defect (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (hn : 1+live b (dataWidth K p w) ≤ N) (v z : Sections b K j) (F : Circuit N) :
    ‖defect (relabel (route ht hn) F) (route_le ht hn) (initial v) (initial z)‖ =
      ‖defect F hn (encoded h v) (encoded h z)‖ := by sorry

theorem route_bill {F : Circuit N} {qs : List ℕ} (e : Equiv.Perm (Fin N))
    (hf : Billed (Visit.parts Z m d) F g qs) :
    Billed (Visit.parts Z m d) (relabel e F) g qs := by sorry

theorem route_reverse (F : Circuit N) (e : Equiv.Perm (Fin N)) :
    dagger (relabel e F) = relabel e (dagger F) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Native Order
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Correctness and both query transcripts on contiguous masks and unpadded row-major letter fields. The tensor device and controller order are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)

open Restrict (poly)
open PulseRoutePlace (relabel)
variable {U : Bool → ℕ}

def inOrder (Z : Circuit s) (F : Circuit N) (b K D j L : ℕ) (A C : ℝ) :=
  let lib := Visit.parts Z (interactionBlock K L D) (Visit.controls K L D-1)
  let qs := record b K L D A C
  ∃ hm : size b K (Nat.clog 2 j) ≤ N, ∃ g ≤ 120*(K*(poly A C).eval L),
    Billed lib F g qs ∧ Billed lib (dagger F) g qs ∧
    ∀ v : Sections b K j, Supported D v →
      let x := initial v
      let y := initial (pulse D digital v)
      ‖defect F hm x y‖ ≤ ‖x‖*Real.exp (-A*L) ∧
      ‖defect (dagger F) hm y x‖ ≤ ‖x‖*Real.exp (-A*L)

theorem convert (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    {F : Circuit (Size b (dataWidth K p w) U)}
    (hc : Check Z b L A C h K D U F) :
    inOrder Z (relabel (route ht (fits_size b (dataWidth K p w) U)) F) b K D j L A C := by sorry

theorem concrete (h : j ≤ 2^p*2^w) (hc : Packed Z b L A C h K D) :
    ∃ N, ∃ F : Circuit N, inOrder Z F b K D j L A C := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Addr
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Binary arithmetic for the compact-register relabeling. The quotient and residue used by each field split are evaluated on indices, independently of any amplitude. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

def exactAddr (f : ℕ → ℕ) (e : Fin m ≃ Fin n) : Prop :=
  ∀ i, f i.val = (e i).val

theorem chain {e : Fin m ≃ Fin n} {d : Fin n ≃ Fin g} {f k : ℕ → ℕ}
    (he : exactAddr f e) (hd : exactAddr k d) :
    exactAddr (k ∘ f) (e.trans d) := by sorry

theorem prefix_addr {e : Fin m ≃ Fin n} {f : ℕ → ℕ}
    (g : ℕ) (he : exactAddr f e) :
    exactAddr (Window.shift g f) (RowMove.combine (Equiv.refl (Fin g)) e) := by sorry

def flip (m n i : ℕ) := if i < m then n+i else i-m

theorem flip_addr (m n : ℕ) : exactAddr (flip m n) (exchange m n) := by sorry

def table (g m t d : ℕ) :=
  (Window.shift (g*1) (Stripe.addr g m t) ∘ flip (g*d) (g*1)) ∘ Stripe.addr g d 1

theorem table_addr (g m t : ℕ) (h : d = m+t) :
    exactAddr (table g m t d) (scatter g m t h) := by sorry

def clock (b K m t d : ℕ) :=
  Window.shift 1 (Window.shift (2*b+4) (table (K+K) m t d))

theorem clock_addr (b K m t : ℕ) (ht : digits p w = m+t) :
    exactAddr (clock b K m t (digits p w)) (shift b K m t ht) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Binary
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compute every destination wire with a fixed binary machine. The inactive suffix is fixed pointwise and letter fields of width zero are accepted. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

def suffix (m : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < m then f i else i

theorem lift_addr {e : Fin m ≃ Fin n} {f : ℕ → ℕ} (he : exactAddr f e) (a : ℕ) :
    exactAddr (suffix m f) (PulseRoutePlace.liftWires e a) := by sorry

theorem pad_addr {e : Fin m ≃ Fin n} {f : ℕ → ℕ} (he : exactAddr f e)
    (h : m+a = N) (k : n+a = M) :
    exactAddr (suffix m f) (PulseRoutePlace.padWires e a h k) := by sorry

def mapWire (b K m t p w : ℕ) :=
  suffix (1+live b (dataWidth K p w)) (clock b K m t (digits p w))

theorem map_addr (ht : digits p w = m+t) (hn : 1+live b (dataWidth K p w) ≤ N) :
    exactAddr (mapWire b K m t p w) (route ht hn) := by sorry

def computes (f : ℕ → ℕ → ℕ) := Fast (fun z : ℕ × ℕ => f z.1 z.2)

theorem run_after {f k : ℕ → ℕ → ℕ} (hf : computes f) (hk : computes k) :
    computes (fun z => k z ∘ f z) := by sorry

theorem flip_fast (hi : Fast I) (hj : Fast J) : computes (fun z => flip (I z) (J z)) := by sorry

theorem suffix_fast {f : ℕ → ℕ → ℕ} (hi : Fast I) (hf : computes f) :
    computes (fun z => suffix (I z) (f z)) := by sorry

theorem under_prefix {f : ℕ → ℕ → ℕ} (hi : Fast I) (hf : computes f) :
    computes (fun z => Window.shift (I z) (f z)) := by sorry

theorem addr_binary (hg : Fast I) (hm : Fast J) (ht : Fast T) :
    computes (fun z => Stripe.addr (I z) (J z) (T z)) := by sorry

theorem table_fast (hg : Fast I) (hm : Fast J) (ht : Fast T) (hd : Fast H) :
    computes (fun z => table (I z) (J z) (T z) (H z)) := by sorry

theorem map_fast (hb : Fast I) (hk : Fast J) (hm : Fast T) (ht : Fast H) (hp : Fast P)
    (hw : Fast W) :
    computes (fun z => mapWire (I z) (J z) (T z) (H z) (P z) (W z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Program
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Generate the relabeled circuit and its adjoint by the same two binary programs, using only the proven wire-number arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

variable {F : ∀ z, Circuit (S z)}

def natural (ht : ∀ z, digits (P z) (W z) = T z + H z)
    (hn : ∀ z, 1+live (I z) (dataWidth (J z) (P z) (W z)) ≤ S z)
    (F : ∀ z, Circuit (S z)) (z : ℕ) :=
  relabel (route (ht z) (hn z)) (F z)

theorem generated_natural (hb : Fast I) (hk : Fast J) (hm : Fast T) (hd : Fast H)
    (hp : Fast P) (hw : Fast W) (hs : Fast S)
    (ht : ∀ z, digits (P z) (W z) = T z + H z)
    (hn : ∀ z, 1+live (I z) (dataWidth (J z) (P z) (W z)) ≤ S z)
    (hf : Generation.Uniform parameters S F) :
    Generation.Uniform parameters S (natural ht hn F) ∧
    Generation.Uniform parameters S (fun z => dagger (natural ht hn F z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Driver
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compose the signed-pulse printer with physical address generation. Its input is the ordinary binary request. The indexed subroutines remain exactly the supplied two row families. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model BitCircuit QueryPhysical
open NandCompiler (ket join zeros)
open scoped Classical Real
attribute [local instance 9000] HaarLoops.space_complete
attribute [local instance] QueryPhysical.finiteBits
variable {m n N K j p w b L D d f q g s R B M r a t : ℕ} {A C δ : ℝ} {Z : Circuit s}
open OriginalAlphabet OriginalAlphabet.ClockLift
open Hot (rows)
open RowMove (combine join_order)
open Tableaux (Word)
open GridTensorCore (read read_at)
open NandCompiler (left right join_left join_right bits_ext)
open PulseRoutePlace (transport relabel run_relabel transport_ket transport_apply relabel_length)
open Control (pack flat)
open PulseCompact (defect)
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_lt)
open GridPrinter (fadd fmul)
open SmallEraseTM (parameters)
variable {I J T P W H S : ℕ → ℕ}

open SmallUniform (indexed)
variable {U : Bool → ℕ → ℕ}

def sizeAt (b K p w : ℕ) (u : Bool → ℕ) := Size b (dataWidth K p w) u

theorem data_fast (hk : Fast J) (hp : Fast P) (hw : Fast W) :
    Fast (fun z => dataWidth (J z) (P z) (W z)) := by sorry

theorem size_fast (hb : Fast I) (hk : Fast J) (hp : Fast P) (hw : Fast W)
    (hu : ∀ i, Fast (U i)) :
    Fast (fun z => sizeAt (I z) (J z) (P z) (W z) (fun i => U i z)) := by sorry

def driver (hb : ∀ z, I z ≤ H z) (hk : ∀ z, 0 < J z)
    (hj : ∀ z, T z ≤ 2^P z*2^W z)
    (V : ∀ i z, ℕ → Circuit (dataWidth (J z) (P z) (W z)+U i z)) (z : ℕ) :
    Circuit (sizeAt (I z) (J z) (P z) (W z) (fun i => U i z)) :=
  relabel (route (Nat.add_sub_of_le (bits_fit (hj z))).symm
    (fits_size (I z) (dataWidth (J z) (P z) (W z)) (fun i => U i z)))
    (combined (S:=U) hb (fun z => positive (hk z) (P z) (W z)) V z)

theorem driver_uniform {V : ∀ i z, ℕ → Circuit (dataWidth (J z) (P z) (W z)+U i z)}
    (hi : Fast I) (hJ : Fast J) (hp : Fast P) (hw : Fast W) (ht : Fast T) (hH : Fast H)
    (hu : ∀ i, Fast (U i))
    (hb : ∀ z, I z ≤ H z) (hk : ∀ z, 0 < J z) (hj : ∀ z, T z ≤ 2^P z*2^W z)
    (hv : ∀ i, Generation.Uniform parameters _ (indexed (V i))) :
    Generation.Uniform parameters _ (driver (U:=U) hb hk hj V) ∧
    Generation.Uniform parameters _ (fun z => dagger (driver (U:=U) hb hk hj V z)) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
