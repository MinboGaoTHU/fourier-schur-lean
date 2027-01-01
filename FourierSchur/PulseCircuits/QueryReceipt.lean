import FourierSchur.PulseCircuits.RestrictRounding
import FourierSchur.Synthesis.UniformSynthesis
import FourierSchur.PulseCircuits.VisitPayment
import FourierSchur.CircuitPrimitives.FockUnitaryPulseFull
import FourierSchur.PulseCircuits.MaskedLetter
import FourierSchur.AlphabetCircuits.ClockFan
import FourierSchur.PulseGeneration.PathAccept
import FourierSchur.AlphabetCircuits.GridSurround

-- Pulse Slot Query Receipt
section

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
    loadCount b K L D A C * 22^(Visit.controls K L D-1) ≤ Visit.allowance K L D A C := by
  have hc (i : Bool) := (Nat.mul_le_mul_right _ (call_bound (K:=K) (D:=D) hb i)).trans
    (Visit.charged hL K D A C i)
  have h₁ := hc true
  have h₂ := hc false
  have hp : 22^(Visit.controls K L D-1) * 22 = Visit.factor K L D := by
    rw [← Visit.controls_factor,← pow_succ,Nat.sub_add_cancel]
    unfold Visit.controls
    split <;> decide
  rw [← hp,← Nat.mul_assoc] at h₁ h₂
  rw [loadCount,encounters,Nat.add_mul]
  omega

theorem raw_count (hb : b < timePrecision L A C) (hL : 240 ≤ L) (K D : ℕ) :
    loadCount b K L D A C ≤ Visit.allowance K L D A C :=
  (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < (22:ℕ)) _)).trans (both_charged hb hL K D)

def Accounting (b K L D : ℕ) (A C : ℝ) : Prop :=
  let bs := record b K L D A C
  let G := PulseSparseSample.weightBudget (growth C) (A+1+1)
  squares bs ≤ K*(weightPoly A C + G).eval L ∧
  (∀ a ∈ bs, (a:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial +
    PulseSparseSample.alphabetPolynomial).eval L) ∧
  bs.length * Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C G)*L) ≤
    Real.exp (-A*L)

theorem billing (hb : b < timePrecision L A C) (hL : 240 ≤ L)
    (he : Visit.installed.{0} Z K k l j L D A C dual) : Accounting b K L D A C := by
  obtain ⟨_,_,_,_,_,hs,ha,hq⟩ := he
  have hx := raw_count hb hL K D
  exact ⟨Visit.weight_count hx hs, Visit.size_count _ ha,
    Visit.error_count _ hx (Real.exp_pos _).le hq⟩

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Check
section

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
theorem fits_size (b n : ℕ) (U : Bool → ℕ) : 1+live b n ≤ Size b n U :=
  Nat.add_le_add_left (Nat.le_add_right _ _) 1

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
    Check Z b L A C h K D U (combine hb.le (positive hk p w) U V) := by
  obtain ⟨⟨g,hg,hf⟩,he⟩ := signed_program (U:=U) (V:=V) (f:=count K L D A C)
    hb.le hk (Real.exp_pos _).le hu
  dsimp only [Check,Size]
  refine ⟨⟨g,hg.trans (ordinary hb (positive hk p w) hn),Visit.both_paid _ hf⟩,?_⟩
  intro v hv
  have hh := mul_le_mul_of_nonneg_left (tolerated hb ht) (norm_nonneg (encoded h v))
  exact ⟨(he v hv).1.trans hh,(he v hv).2.trans hh⟩

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Packed
section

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
    (hu : ∀ i, Issued Z L h hw hc i A C) : Packed Z b L A C h K D := by
  have hn := (hu false).2.1
  choose U V hv using fun i => (hu i).2.2
  exact ⟨hb,hk,U,V,Query.check (U:=U) (V:=V) hb hk ht hn hv⟩

theorem physical (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (hj : 1 ≤ j) (hj' : j ≤ D) (hk : 0 < K) (hA : 0 < A)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK : (K:ℝ) ≤ Real.exp (C*L))
    (ht : allSizes A C ≤ L) (hb : b < timePrecision L A C)
    (hz : solved Z (interactionGroup K L D) L (growth C) (innerGoal A))
    {F : Bool → TapeData} (hs : ∀ i, Supplies L D A C (growth C) i (F i)) :
    Packed Z b L A C (hj'.trans (width_le hg hr)) K D :=
  joint_issue hb hk ht fun i => dispatch hg hr hj hj' hk hA hD hK ht hz (hs i)

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Query Summary
section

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
                   1 ≤ j → ∀ hj : j ≤ D, Packed Z m L R C (hj.trans (width_le hg hr)) K D := by
  intro a B R
  have hR : A ≤ R := aim_le A a
  have hr := hA.trans_le hR
  choose Q hu hq using fun i : Bool => Visit.Printer.generated A C i
  obtain ⟨F,G,s,E,hF,hG,H⟩ := Visit.concrete_device.{0} hσ hr C
  refine ⟨hR,Q,hu,F,G,s,E,hF,hG,?_⟩
  intro x L D K b z hl hx hd hD hK
  have hL := (interaction_ready hl).1
  obtain ⟨o,Z,hZ,hsol,hv⟩ := H L hl K D hx hD hK
  choose t hc hp hs using fun i : Bool => hq i x hL hd hx
  refine ⟨o,Z,hZ,hsol,t,fun i => ⟨hc i,hp i,hs i⟩,?_⟩
  intro m hm
  refine ⟨billing hm hL (hv 0 0 1 (Nat.zero_le _) (Nat.zero_le _) le_rfl hd false _ (hs false)),?_⟩
  intro p w j hg hw hj hj'
  exact Query.physical hg hw hj hj' hx hr hD hK hl hm hsol (F:=fun i => All.readTape (t i)) hs

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Wire Zero
section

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
    (h : ∀ x i, v x (f i) = u x i) : Routed u v :=
  ⟨f.toEmbedding,h,fun j hj => False.elim (hj (f.surjective j))⟩

theorem Routed.refl (u : X → A → Bool) : Routed u u :=
  .equiv (.refl A) fun _ _ => rfl

theorem Routed.trans {u : X → A → Bool} {v : X → B → Bool} {z : X → C → Bool}
    (h : Routed u v) (k : Routed v z) : Routed u z := by
  obtain ⟨f,hf,h₀⟩ := h
  obtain ⟨g,hg,k₀⟩ := k
  refine ⟨f.trans g,fun x i => (hg x (f i)).trans (hf x i),?_⟩
  intro j hj x
  by_cases h : j ∈ Set.range g
  · obtain ⟨i,rfl⟩ := h
    rw [hg]
    exact h₀ i (fun ⟨l,hl⟩ => hj ⟨l,congrArg g hl⟩) x
  exact k₀ j h x

theorem Routed.reindex {u : X → A → Bool} {v : X → B → Bool} (h : Routed u v)
    {Y : Type} (f : Y → X) : Routed (fun y => u (f y)) (fun y => v (f y)) := by
  obtain ⟨g,hg,h₀⟩ := h
  exact ⟨g,fun y => hg (f y),fun j hj y => h₀ j hj (f y)⟩

def pair (u : X → A → Bool) (v : X → B → Bool) : X → A ⊕ B → Bool :=
  fun x => Sum.elim (u x) (v x)

theorem Routed.pairing {u : X → A → Bool} {v : X → B → Bool}
    {q : X → C → Bool} {r : X → D → Bool} (h : Routed u v) (k : Routed q r) :
    Routed (pair u q) (pair v r) := by
  obtain ⟨f,hf,h₀⟩ := h
  obtain ⟨g,hg,k₀⟩ := k
  refine ⟨f.sumMap g,?_,?_⟩
  · rintro x (i|j)
    · exact hf x i
    · exact hg x j
  · rintro (i|j) hi x
    · exact h₀ i (fun ⟨a,e⟩ => hi ⟨.inl a,congrArg Sum.inl e⟩) x
    · exact k₀ j (fun ⟨a,e⟩ => hi ⟨.inr a,congrArg Sum.inr e⟩) x

theorem Routed.append {u : X → Bits m} {v : X → Bits n} :
    Routed (pair u v) (fun x => Fin.append (u x) (v x)) := by
  apply Routed.equiv finSumFinEquiv
  rintro x (i|j)
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

theorem Routed.separate {u : X → Bits m} {v : X → Bits n} :
    Routed (fun x => Fin.append (u x) (v x)) (pair u v) := by
  apply Routed.equiv finSumFinEquiv.symm
  intro x i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).surjective i
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j => exact (Fin.append_left _ _ _).symm
  | inr j => exact (Fin.append_right _ _ _).symm

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Query Session
section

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

theorem request_pos (hA : 0 ≤ A) (r : ℕ) : 0 < requested A r := by
  unfold requested QueryPulseThreshold.callExponent
  positivity

theorem table_room (hA : 0 ≤ A) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (h : requested A r ≤ σ) :
    callBits L (A+6) 1 r < timePrecision L σ C := by
  have ha := (request_pos hA r).le
  have ht : requested A r + (1:ℕ) ≤ σ+1+(4*C+2) := by
    push_cast
    linarith
  have hp := Nat.ceil_mono ht
  rw [Nat.ceil_add_natCast ha] at hp
  have hh : callBits L (A+6) 1 r = QueryPrecision.bits (requested A r) L := by
    unfold requested callBits QueryPulseThreshold.bits QueryPulseThreshold.callExponent
    congr 1
    ring
  rw [hh,timePrecision]
  unfold QueryPrecision.bits
  exact Nat.mul_lt_mul_of_pos_right (by omega) hL

theorem session_charge (h : requested A r ≤ σ) (L : ℕ) :
    Real.exp (-σ*L) ≤ Real.exp (-QueryPulseThreshold.callExponent (A+6) 1 r*L) := by
  unfold requested at h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end FourierSchur.PulseSlot.Variable.Physical.Query

end
end

-- Pulse Slot Wire Letter
section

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
    code a i = (a.val).testBit i.val := by
  change (toBits a).toNat.testBit i.val = _
  rw [toBits_val]

theorem letter (h : j ≤ 2^p*2^w) : Routed (code (A:=Fin j)) (fun i => code (inside h i)) := by
  have he : width (Fin j) ≤ width (CharAt p w) := by
    rw [letter_width]
    change Nat.clog 2 j ≤ p+w+1
    exact (Nat.clog_le_of_le_pow (by rw [pow_add]; exact h : j ≤ 2^(p+w))).trans
      (Nat.le_succ _)
  have hi (i : Fin j) : (inside h i).val = i.val := by
    change i.val + 2^p * 2^w * 0 = _
    rw [mul_zero,add_zero]
  refine ⟨Fin.castLEEmb he,fun x i => ?_,?_⟩
  · dsimp only
    rw [digit,digit,hi]
    rfl
  intro i hz x
  have hl : Nat.clog 2 j ≤ i.val := by
    by_contra! hh
    exact hz ⟨⟨i.val,hh⟩,rfl⟩
  dsimp only
  rw [digit,hi]
  exact Nat.testBit_eq_false_of_lt (x.isLt.trans_le
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) hl)))

theorem Routed.array {ι : Type} [Fintype ι] [Encoding A] [Encoding B] {f : A → B}
    (h : Routed (code (A:=A)) (fun i => code (f i))) :
    Routed (code (A:=ι → A)) (fun i => code (f ∘ i)) := by
  obtain ⟨g,hg,h₀⟩ := h
  let l := loc ι (width A)
  let r := loc ι (width B)
  let e := l.symm.toEmbedding.trans
    (((Function.Embedding.refl ι).prodMap g).trans r.toEmbedding)
  have he (i : ι) (j : Fin (width A)) : e (l (i,j)) = r (i,g j) := by
    simp [e]
  refine ⟨e,?_,?_⟩
  · intro x z
    obtain ⟨⟨i,j⟩,rfl⟩ := l.surjective z
    dsimp only
    rw [he]
    rw [show r = loc ι (width B) from rfl,show l = loc ι (width A) from rfl,
      code_loc,code_loc]
    exact hg (x i) j
  intro z hz x
  obtain ⟨⟨i,j⟩,rfl⟩ := r.surjective z
  dsimp only
  rw [show r = loc ι (width B) from rfl,code_loc]
  apply h₀ j _ (x i)
  rintro ⟨k,rfl⟩
  exact hz ⟨l (i,k),he i k⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Array
section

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
      (fun x => code (x ∘ Fin.natAdd m))) := by
  let d := width (Fin j)
  let e := (Equiv.sumCongr (loc (Fin m) d).symm (loc (Fin n) d).symm).trans
    ((Equiv.sumProdDistrib (Fin m) (Fin n) (Fin d)).symm.trans
      ((Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans (loc (Fin (m+n)) d)))
  apply Routed.equiv e.symm
  intro x z
  obtain ⟨y,rfl⟩ := e.surjective z
  rw [Equiv.symm_apply_apply]
  cases y with
  | inl i =>
    obtain ⟨⟨a,t⟩,rfl⟩ := (loc (Fin m) d).surjective i
    have he : e (.inl (loc (Fin m) d (a,t))) = loc (Fin (m+n)) d (Fin.castAdd n a,t) := by
      simp only [e,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
      rfl
    rw [he]
    exact (code_loc (x ∘ Fin.castAdd n) a t).trans (code_loc x (Fin.castAdd n a) t).symm
  | inr i =>
    obtain ⟨⟨a,t⟩,rfl⟩ := (loc (Fin n) d).surjective i
    have he : e (.inr (loc (Fin n) d (a,t))) = loc (Fin (m+n)) d (Fin.natAdd m a,t) := by
      simp only [e,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.symm_apply_apply]
      rfl
    rw [he]
    exact (code_loc (x ∘ Fin.natAdd m) a t).trans (code_loc x (Fin.natAdd m a) t).symm

theorem extend_word (K : ℕ) (h : j ≤ 2^p*2^w) :
    Routed (code (A:=Word (K+K) j)) (pair
      (fun x => code (OriginalAlphabet.word K (inside h) (x ∘ Fin.castAdd K)))
      (fun x => code (OriginalAlphabet.word K (inside h) (x ∘ Fin.natAdd K)))) := by
  have hs := Routed.array (ι:=Fin K) (f:=inside h) (letter h)
  exact (split_word K K j).trans ((hs.reindex (fun x => x ∘ Fin.castAdd K)).pairing
    (hs.reindex (fun x => x ∘ Fin.natAdd K)))

theorem Routed.gather {u : X → A → Bool} {v : X → B → Bool} {q : X → Bits m} {r : X → Bits n}
    (h : Routed u q) (k : Routed v r) :
    Routed (pair u v) (fun x => Fin.append (q x) (r x)) :=
  (h.pairing k).trans .append

theorem Routed.front_pair {u : X → A → Bool} {v : X → B → Bool} {q : X → Bits m}
    {r : X → Bits n} (h : Routed u q) (k : Routed v r) :
    Routed (pair u v) (fun x => pack (front m n) (q x) (r x)) := by
  apply (h.pairing k).trans
  apply Routed.equiv finSumFinEquiv
  rintro x (i|i)
  · exact Control.pack_right (front m n) (q x) (r x) i
  · exact Control.pack_left (front m n) (q x) (r x) i

theorem Routed.view {u : X → Bits m} {v : X → Bits n} {q : X → A → Bool}
    {r : X → B → Bool} (h : Routed u q) (k : Routed v r) :
    Routed (fun x => Fin.append (u x) (v x)) (pair q r) :=
  Routed.separate.trans (h.pairing k)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Arrange
section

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
      (pair d (pair t (pair (pair a l) (pair b r)))) := by
  let e : ((A ⊕ B ⊕ C ⊕ D) ⊕ E ⊕ F) ≃ B ⊕ A ⊕ (C ⊕ E) ⊕ (D ⊕ F) :=
    { toFun := fun
        | .inl (.inl i) => .inr (.inl i)
        | .inl (.inr (.inl i)) => .inl i
        | .inl (.inr (.inr (.inl i))) => .inr (.inr (.inl (.inl i)))
        | .inl (.inr (.inr (.inr i))) => .inr (.inr (.inr (.inl i)))
        | .inr (.inl i) => .inr (.inr (.inl (.inr i)))
        | .inr (.inr i) => .inr (.inr (.inr (.inr i)))
      invFun := fun
        | .inl i => .inl (.inr (.inl i))
        | .inr (.inl i) => .inl (.inl i)
        | .inr (.inr (.inl (.inl i))) => .inl (.inr (.inr (.inl i)))
        | .inr (.inr (.inr (.inl i))) => .inl (.inr (.inr (.inr i)))
        | .inr (.inr (.inl (.inr i))) => .inr (.inl i)
        | .inr (.inr (.inr (.inr i))) => .inr (.inr i)
      left_inv := by rintro ((_|_|_|_)|_|_) <;> rfl
      right_inv := by rintro (_|_|(_|_)|_|_) <;> rfl }
  apply Routed.equiv e
  rintro x ((_|_|_|_)|_|_) <;> rfl

theorem physical_words (x : X → Pair p w K) :
    Routed (pair
      (pair (fun z => code (x z).1.1) (fun z => code (x z).1.2))
      (pair (fun z => code (x z).2.1) (fun z => code (x z).2.2)))
      (fun z => words (x z)) := by
  have h : Routed (fun z => code (x z)) (fun z => words (x z)) := by
    apply Routed.equiv (Physical.wires K p w).symm
    intro z i
    rw [← order,Function.comp_apply,Equiv.apply_symm_apply]
  exact (Routed.gather (Routed.append (u:=fun z => code (x z).1.1) (v:=fun z => code (x z).1.2))
    (Routed.append (u:=fun z => code (x z).2.1) (v:=fun z => code (x z).2.2))).trans h

theorem times (b K : ℕ) :
    Routed (code (A:=Controls b K)) (pair (fun x => code x.1)
      (pair (fun x => code x.2.1) (pair (fun x => code x.2.2.1) (fun x => code x.2.2.2)))) :=
  (Routed.refl (fun x : Controls b K => code x.1)).view
    ((Routed.refl (fun x : Controls b K => code x.2.1)).view
      (Routed.separate (u:=fun x : Controls b K => code x.2.2.1)
        (v:=fun x => code x.2.2.2)))

theorem query (b K : ℕ) (h : j ≤ 2^p*2^w) :
    Routed (code (A:=Controls b K × Word (K+K) j)) (fun z => Query.layout h z.1 z.2) := by
  let I := Controls b K × Word (K+K) j
  let t := fun z : I => code z.1.1
  let d := fun z : I => code z.1.2.1
  let u := fun z : I => includeWord h z.1 z.2
  have hs := ((times b K).reindex (fun z : I => z.1)).view
    ((extend_word K h).reindex (fun z : I => z.2))
  exact hs.trans ((order_six t d (fun z => code (u z).1.1) (fun z => code (u z).2.1)
    (fun z => code (u z).1.2) (fun z => code (u z).2.2)).trans
      ((Routed.refl d).front_pair ((Routed.refl t).front_pair (physical_words u))))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Install
section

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
    m ≤ n ∧ ∃ e : Equiv.Perm (Fin n), ∀ x, Reach.leading n (u x) ∘ e = v x := by
  obtain ⟨f,hf,h₀⟩ := h
  have hl : m ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f (Fin.castLE hl) f.injective
    (Fin.castLE_injective hl)
  refine ⟨hl,e,?_⟩
  intro x
  funext i
  by_cases h : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    rw [Function.comp_apply,he,hf,Reach.leading,dif_pos (show (Fin.castLE hl j).val < m from j.isLt)]
    rfl
  have hz : ¬(e i).val < m := by
    intro hi
    exact h ⟨⟨(e i).val,hi⟩,e.injective (he ⟨(e i).val,hi⟩)⟩
  rw [h₀ i h x,Function.comp_apply,Reach.leading,dif_neg hz]

theorem Routed.install {u : X → Bits m} {v : X → Bits n} (h : Routed u v) (hw : n ≤ N) :
    ∃ hm : m ≤ N, ∃ c : Circuit N, c.length ≤ n ∧
      ∀ x, run c (ReachPad hm (ket (u x))) = ReachPad hw (ket (v x)) := by
  obtain ⟨hl,e,he⟩ := h.permute
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hw
  obtain ⟨c,hc,hc'⟩ := Reach.front_permutation e a
  refine ⟨hl.trans hw,c,hc,?_⟩
  intro x
  rw [ReachPad_ket,ReachPad_ket]
  have hh := hc' (Reach.leading n (u x)) (zeros a)
  rw [Reach.leading_more _ hl,he,Reach.leading_join] at hh
  exact hh

theorem install (b K : ℕ) (h : j ≤ 2^p*2^w) (hw : 1+live b (dataWidth K p w) ≤ N) :
    ∃ hm : wiresCount b K j ≤ N, ∃ c : Circuit N, c.length ≤ 1+live b (dataWidth K p w) ∧
      ∀ v : Sections b K j, run c (ReachPad hm (QueryPhysical.state v)) = ReachPad hw (encoded h v) := by
  obtain ⟨hm,c,hc,he⟩ := (query b K h).install hw
  refine ⟨hm,c,hc,?_⟩
  intro v
  simp only [QueryPhysical.state,encoded,map_sum,map_smul]
  exact Finset.sum_congr rfl fun z _ => congrArg (fun u => v z.1 z.2 • u) (he z)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Delivery
section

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
    Billed lib (wrap u F) (u.length+g+u.length) qs := by
  have hd : Billed lib (dagger u) u.length [] := by
    rw [← dagger_cost u]
    exact .gates _
  simpa only [wrap,List.nil_append,List.append_nil] using
    Billed.seq (Billed.seq (.gates u) hf) hd

theorem adjoint (u F : Circuit N) : dagger (wrap u F) = wrap u (dagger F) := by
  have hd (V W : Circuit N) : dagger (V++W) = dagger W ++ dagger V := by
    rw [dagger,List.reverse_append,List.map_append]
    rfl
  rw [wrap,hd,hd,wrap,TMAdjoint.involutive,List.append_assoc]

theorem exact_defect (u F : Circuit N) {h : n ≤ N} {e : m ≤ N} {x y : Space n}
    {a b : Space m} (hx : run u (ReachPad h x) = ReachPad e a)
    (hy : run u (ReachPad h y) = ReachPad e b) :
    ‖defect (wrap u F) h x y‖ = ‖defect F e a b‖ := by
  unfold defect wrap
  rw [run_append,run_append,hx,run_dagger,← (run u).norm_map,map_sub,
    LinearIsometryEquiv.apply_symm_apply,hy]

theorem digital_norm {x y : Space (wiresCount b K j)} (h : digitalStep b K j D x y) :
    ‖y‖ = ‖x‖ := by
  obtain ⟨v,_,rfl,rfl⟩ := h
  exact state_pulse _ _ _

def translated (lib : Library) (b K j D B : ℕ) (qs : List ℕ) (δ : ℝ) : Prop :=
  ∃ N, ∃ h : wiresCount b K j ≤ N, ∃ F : Circuit N, ∃ g ≤ B,
    Billed lib F g qs ∧ Billed lib (dagger F) g qs ∧
    ∀ x y, digitalStep b K j D x y → ‖defect F h x y‖ ≤ δ*‖x‖

theorem deliver {h : j ≤ 2^p*2^w} {U : Bool → ℕ}
    {F : Circuit (Size b (dataWidth K p w) U)}
    (hc : Check Z b L A C h K D U F) :
    translated (Visit.parts Z (interactionBlock K L D) (Visit.controls K L D-1))
       b K j D (2*(1+live b (dataWidth K p w))+120*(K*(poly A C).eval L))
       (record b K L D A C) (Real.exp (-A*L)) := by
  obtain ⟨⟨g,hg,hf,hr⟩,he⟩ := hc
  obtain ⟨hm,c,hc,hx⟩ := install b K h (fits_size b (dataWidth K p w) U)
  refine ⟨_,hm,wrap c F,c.length+g+c.length,by omega,paid c hf,?_,?_⟩
  · rw [adjoint]
    exact paid c hr
  rintro _ _ ⟨v,hv,rfl,rfl⟩
  rw [exact_defect c F (hx v) (hx _),← encoded_norm h v,mul_comm]
  exact (he v hv).1

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Compress
section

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
    Billed (reduced lib) P g qs := by
  induction h generalizing P with
  | gates V =>
    rw [hw.size]
    exact .gates _
  | call hc => exact .call ⟨_,_,e,_,hc,hw⟩
  | @seq U V r t l m _ _ hu hv =>
    have ha := List.forall₂_take U.length hw
    have hb := List.forall₂_drop U.length hw
    rw [List.take_left] at ha
    rw [List.drop_left] at hb
    have he := Billed.seq (hu ha) (hv hb)
    rwa [List.take_append_drop] at he

theorem actual (hp : Priced lib R) (h : translated lib b K j D B qs δ) :
    actualPair (reduced lib) (digitalStep b K j D) B (B+squares qs*R) qs δ := by
  obtain ⟨N,hn,F,g,hg,hf,hr,he⟩ := h
  have hf' := (priced hp hf).trans (Nat.add_le_add_right hg _)
  obtain ⟨m,hm,a,e,hk,hc⟩ := Visit.directory hn F
  obtain ⟨P,ht⟩ := Visit.trim hc
  refine ⟨m,hm.trans (Nat.mul_le_mul_left 2 hf'),P,g,hg,ht.size.symm.trans_le hf',
    shrink hf ht,shrink hr ht.reverse,?_⟩
  intro x y hxy
  rw [ht.defect_norm hk,ht.reverse.defect_norm hk,Visit.backward,digital_norm hxy]
  exact ⟨he x y hxy,he x y hxy⟩

theorem compile {G : ℕ} {T : ℝ} {u : ℕ}
    (h : actualPair lib (digitalStep b K j D) B u qs δ)
    (hB : B ≤ G) (hu : 2*u ≤ G) (hq : squares qs ≤ G)
    (hm : ∀ a ∈ qs, (a:ℝ) ≤ T) : Compiles lib (digitalStep b K j D) G T δ := by
  obtain ⟨m,hm',P,g,hg,_,hf,_,he⟩ := h
  exact ⟨m,hm'.trans hu,P,g,hg.trans hB,qs,hq,hm,hf,fun x y hxy => (he x y hxy).1⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Tariff
section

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
    (setup P).eval L = 2*(1+2*L^2+2*(L^2+2))+120*P.eval L := by
  unfold setup
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]

theorem clock_size (ht : allSizes A C ≤ L) (hb : b < timePrecision L A C) :
    2*b+4 ≤ 2*L^2 := by
  have hL := (interaction_ready ht).1
  have hc : Retained.coefficient A C ≤ L :=
    (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp ht).2).2).1
  have hm := (Retained.digits_linear (by omega : 1 ≤ L) A C).trans
    ((Nat.mul_le_mul_right _ hc).trans_eq (sq L).symm)
  omega

theorem gate_limit (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (ht : allSizes A C ≤ L) (hb : b < timePrecision L A C) (hk : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) :
    2*(1+live b (dataWidth K p w))+120*(K*(poly A C).eval L) ≤ K*(ordinaryPoly A C).eval L := by
  have h := interaction_ready ht
  have hd := bits_upper h.1 (le_max_right ..) h.2.1 (growth_bound hD)
  have hp : p+w ≤ L^2 := (exponents hg hr).2.2.trans_le hd
  have hc : 1+(2*b+4) ≤ K*(1+2*L^2) :=
    (Nat.add_le_add_left (clock_size ht hb) 1).trans (Nat.le_mul_of_pos_left _ hk)
  have hl : dataWidth K p w ≤ (K+K)*(L^2+2) :=
    Nat.mul_le_mul_left _ (show p+w+1+1 ≤ L^2+2 by omega)
  rw [ordinaryPoly,ordinary_eval]
  unfold live
  calc
    _ ≤ 2*(K*(1+2*L^2)+(K+K)*(L^2+2))+120*(K*(poly A C).eval L) := by omega
    _ = _ := by ring

theorem packed {h : j ≤ 2^p*2^w}
    (hg : 2^p = Moments.groupCount K (bits L countPower D))
    (hr : 2^w = Moments.groupSize K (bits L countPower D))
    (ht : allSizes A C ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hp : Packed Z b L A C h K D) :
    translated (Visit.parts Z (interactionBlock K L D) (Visit.controls K L D-1))
       b K j D (K*(ordinaryPoly A C).eval L) (record b K L D A C) (Real.exp (-A*L)) := by
  obtain ⟨hb,hk,U,V,hc⟩ := hp
  obtain ⟨N,hn,F,g,hg',he⟩ := deliver hc
  exact ⟨N,hn,F,g,hg'.trans (gate_limit hg hr ht hb hk hD),he⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Machine
section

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
             ∃ s, ∃ Z : Circuit s, installed Z K L D U C σ F G t E := by
  intro U
  obtain ⟨_,Q,hQ,F,G,t,E,hF,hG,H⟩ := common_device hσ hA C
  refine ⟨Q,hQ,F,G,t,E,hF,hG,?_⟩
  intro x L D K ht hx hd hD hK
  obtain ⟨s,Z,hZ,hs,v,hv,hp⟩ := H x ht hx hd hD hK
  refine ⟨⟨v,hv⟩,s,Z,hZ,hs,?_⟩
  intro b hb
  refine ⟨(hp b hb).1,?_⟩
  intro j hj hj'
  let w := Moments.groupBits K (bits L countPower D)
  let p := bits L countPower D - w
  have hg : 2^p = Moments.groupCount K (bits L countPower D) := rfl
  have hr : 2^w = Moments.groupSize K (bits L countPower D) := rfl
  exact packed hg hr ht hD ((hp b hb).2 p w j hg hr hj hj')

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Supply
section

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
    All.L (key (0,0,K,D,L-1)) = L := by
  simp only [upper,All.L,All.off,All.d,parse_key,Nat.sub_add_cancel hL,and_self]

theorem assembled (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    let U := aim A (growth C)
    ∃ Q : Bool → All.clocks (Tape.inner (A+1)) (growth C), (∀ i, Outputs U C i (Q i)) ∧
    ∃ F G : ℝ, ∃ t E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ L ≥ allSizes U C, ∀ D M : ℕ, 1 ≤ D →
        (D:ℝ) ≤ Real.exp (C*L) → (M:ℝ) ≤ Real.exp (C*L) →
        (∀ K : ℕ, 0 < K → K ≤ M → ∃ hx, receipts U C Q (key (0,0,K,D,L-1)) hx) ∧
        Supply M L D U C σ F G t E := by
  intro U
  obtain ⟨Q,hQ,F,G,t,E,hF,hG,H⟩ := generated hσ hA C
  refine ⟨Q,hQ,F,G,t,E,hF,hG,?_⟩
  intro L ht D M hd hD hM
  have hL : 1 ≤ L := (by decide : 1 ≤ 240).trans (interaction_ready ht).1
  have all (K : ℕ) (hk : 0 < K) (hm : K ≤ M) :
      (∃ hx, receipts U C Q (key (0,0,K,D,L-1)) hx) ∧
      ∃ s, ∃ Z : Circuit s, installed Z K L D U C σ F G t E := by
    obtain ⟨h₁,h₂,h₃⟩ := request hL K D
    have hh : 0 < upper (key (0,0,K,D,L-1)) := hk.trans_eq h₁.symm
    have hx := H (key (0,0,K,D,L-1)) (ht.trans_eq h₃.symm) hh (hd.trans_eq h₂.symm)
      (by rw [h₂,h₃]; exact hD) (by rw [h₁,h₃]; exact (Nat.cast_le.mpr hm).trans hM)
    have he := hx.2
    rw [h₁,h₂,h₃] at he
    exact ⟨⟨hh,hx.1⟩,he⟩
  choose W Z hz using fun i : Fin M => (all (i.val+1) (Nat.succ_pos _) i.isLt).2
  exact ⟨fun K hk hm => (all K hk hm).1,W,Z,hz⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Menu
section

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
      unitPrice K L D A C σ F G t E := by
  have hb : 0 < interactionBlock K L D := block_pos hL K D
  have hw : (22:ℝ)^(Visit.controls K L D-1)*Z.length /
      (interactionBlock K L D : ℝ)^2 ≤ (unitPrice K L D A C σ F G t E : ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 (by positivity))
      (sq_nonneg _)).trans (Nat.le_ceil _)
  have hw' := (div_le_iff₀ (by positivity)).mp hw
  rw [mul_comm (_ : ℝ) ((interactionBlock K L D : ℝ)^2)] at hw'
  exact_mod_cast hw'

theorem priced_menu (hL : 240 ≤ L)
    (h : ∀ i, installed (V i) (i.val+1) L D A C σ F G t E) :
    Priced (menu L D V) (rate M L D A C σ F G t E) := by
  rintro n b c ⟨i,hi⟩
  have hl : unitPrice (i.val+1) L D A C σ F G t E ≤ rate M L D A C σ F G t E :=
    Finset.le_sup (f:=fun j : Fin M => unitPrice (j.val+1) L D A C σ F G t E) (Finset.mem_univ i)
  exact Visit.parts_priced ((rate_of_device hL (h i)).trans (Nat.mul_le_mul_left _ hl)) _ _ _ hi

theorem change_lib {lib lib' : Library} {U : Circuit N} {qs : List ℕ}
    (inc : ∀ n a c, lib n a c → lib' n a c) (h : Billed lib U g qs) : Billed lib' U g qs := by
  induction h with
  | gates V => exact .gates V
  | call hc => exact .call (inc _ _ _ hc)
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂

theorem translated_menu (h : ∀ i, installed (V i) (i.val+1) L D A C σ F G t E)
    (hb : b < timePrecision L A C) (hk : 0 < K) (hm : K ≤ M)
    (hj : 1 ≤ j) (hd : j ≤ D) :
    Accounting b K L D A C ∧
    translated (menu L D V) b K j D (K*(ordinaryPoly A C).eval L)
      (record b K L D A C) (Real.exp (-A*L)) := by
  cases K with
  | zero => omega
  | succ k =>
    let i : Fin M := ⟨k,hm⟩
    have hh := (h i).2.2 b hb
    obtain ⟨N,hn,P,g,hg,hf,hr,he⟩ := hh.2 j hj hd
    exact ⟨hh.1,N,hn,P,g,hg,change_lib (fun _ _ _ h => ⟨i,h⟩) hf,
      change_lib (fun _ _ _ h => ⟨i,h⟩) hr,he⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Bank
section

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
    exactSlots (reduced (menu L D V)) M L D A C (rate M L D A C σ F G t E) := by
  intro b hb K hk hm j hj hd
  obtain ⟨ha,hh⟩ := translated_menu h hb hk hm hj hd
  exact ⟨ha,actual (priced_menu hL h) hh⟩

theorem arithmetic {P Q H x : ℕ} (h : x ≤ K*Q) :
    let G := 2*(P+Q*R)+Q+H
    K*P ≤ K*G ∧ 2*(K*P+x*R) ≤ K*G ∧ x ≤ K*G ∧ H ≤ G := by
  intro G
  have he : K*G = 2*K*P+2*(K*Q*R)+K*Q+K*H := by unfold G; ring
  have hs := Nat.mul_le_mul_right R h
  unfold G at *
  rw [Nat.mul_assoc 2] at he
  omega

theorem one {P Q H : ℕ} {qs : List ℕ} (hs : squares qs ≤ K*Q)
    (hm : ∀ a ∈ qs, (a:ℝ) ≤ max 1 ((K:ℝ)/D)*H)
    (hc : actualPair lib (digitalStep b K j D) (K*P) (K*P+squares qs*R) qs δ) :
    let G := 2*(P+Q*R)+Q+H
    Compiles lib (digitalStep b K j D) (K*G) (max 1 ((K:ℝ)/D)*G) δ := by
  intro G
  obtain ⟨h₁,h₂,h₃,h₄⟩ := arithmetic (P:=P) (H:=H) (R:=R) hs
  refine compile hc h₁ h₂ h₃ fun a hq => (hm a hq).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₄) (le_trans zero_le_one (le_max_left ..))

theorem bank_core {P Q H : ℕ} {qs : ℕ → List ℕ}
    (hs : ∀ K, 0 < K → K ≤ M → ∀ j, 1 ≤ j → j ≤ D →
      squares (qs K) ≤ K*Q ∧ (∀ a ∈ qs K, (a:ℝ) ≤ max 1 ((K:ℝ)/D)*H) ∧
      actualPair lib (digitalStep b K j D) (K*P) (K*P+squares (qs K)*R) (qs K) δ)
    (hp : Priced lib R) (hδ : 0 ≤ δ) (hM : 0 < M) (hr : 0 < r) (hd : r ≤ D) :
    QuerySegmentsBank.Bank lib b M r D (2*(P+Q*R)+Q+H) R δ := by
  refine ⟨?_,hp,hδ,hM,hr,hd⟩
  intro K j hk hm hj hj'
  obtain ⟨ha,hf,hc⟩ := hs K hk hm j hj (hj'.trans hd)
  exact one ha hf hc

theorem bank (hp : Priced lib R) (h : exactSlots lib M L D A C R)
    (hb : b < timePrecision L A C) (hM : 0 < M) (hr : 0 < r) (hd : r ≤ D) :
    QuerySegmentsBank.Bank lib b M r D (budgetAt L A C R) R (Real.exp (-A*L)) := by
  apply bank_core (qs:=fun K => record b K L D A C) _ hp (Real.exp_pos _).le hM hr hd
  intro K hk hm j hj hj'
  have he := h b hb K hk hm j hj hj'
  exact ⟨he.1.1,he.1.2.1,he.2⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Session
section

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
      Priced lib R ∧ exactSlots lib M L D A C R := by
  obtain ⟨W,V,hV⟩ := hs
  exact ⟨_,Visit.reduced_priced (priced_menu hL hV),exact_slots hL hV⟩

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
            QuerySegmentsBank.Bank lib b M r D (budgetAt L U C R) R (Real.exp (-U*L)) := by
  intro U
  obtain ⟨Q,hQ,F,G,t,E,hF,hG,H⟩ := assembled hσ hA C
  refine ⟨Q,hQ,F,G,t,E,hF,hG,?_⟩
  intro L ht D M hd hM hD hm
  obtain ⟨hc,hs⟩ := H L ht D M hd hD hm
  obtain ⟨lib,hp,he⟩ := issued (interaction_ready ht).1 hs
  exact ⟨hc,lib,he,fun b hb r hr hr' => bank hp he hb hM hr hr'⟩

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
              (budgetAt L U C R) R (Real.exp (-U*L)) := by
  dsimp only
  obtain ⟨Q,hQ,F,G,t,E,hF,hG,H⟩ := all_banks hσ (request_pos hA r) C
  refine ⟨Q,hQ,F,G,t,E,hF,hG,?_⟩
  intro L ht D M hd hM hD hm
  obtain ⟨hc,lib,he,hb⟩ := H L ht D M hd hM hD hm
  have hL := (by decide : 1 ≤ 240).trans (interaction_ready ht).1
  have hu : requested A r ≤ aim (requested A r) (growth C) := aim_le _ _
  have ht₀ : callBits L (A+6) 1 r < timePrecision L (aim (requested A r) (growth C)) C := table_room hA hC hL hu
  have hb₀ := hb (callBits L (A+6) 1 r) ht₀
  refine ⟨hc,lib,he,session_charge hu L,?_⟩
  exact hb₀

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Price
section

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
    interactionBlock K L D ≤ u*L^(degree countPower+1) := by
  have hh : D ≤ 2^bits L countPower D :=
    (le_max_left D (4*HaarFinalParam.cut L countPower)).trans (Nat.le_pow_clog (by decide) _)
  have hc := Moments.alphabet_bound (K:=K) (L^degree countPower) hh
  have hm : max D K ≤ D*u := max_le (Nat.le_mul_of_pos_right _ hu) hM
  refine Nat.le_of_mul_le_mul_left ?_ hD
  exact hc.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hL hm)).trans_eq
    (by rw [pow_succ]; ring))

def logFactor (A C : ℝ) :=
  2*callFactor (growth C)+ (callAccuracy (growth C) (innerGoal A)+12)

theorem log_bound {z a : ℝ} (hb : 1 ≤ b) (h : (b:ℝ) ≤ Real.exp (a*L))
    (hz : 0 ≤ z) (hu : 2*a+z ≤ L) :
    let y := Real.log (((b^2:ℕ):ℝ) / Real.exp (-z*L))
    0 ≤ y ∧ y ≤ (L:ℝ)^2 := by
  intro y
  have h₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := lt_of_lt_of_le zero_lt_one h₁
  have he : y = 2*Real.log b + z*L := by
    unfold y
    rw [Nat.cast_pow,Real.log_div (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    push_cast
    ring
  rw [he]
  refine ⟨add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h₁)) (by positivity),?_⟩
  have hl := Real.log_le_log hp h
  rw [Real.log_exp] at hl
  calc
    _ ≤ (2*a+z)*L := by linarith
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

theorem child_log (hA : 0 < A) (hL : 240 ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hl : logFactor A C ≤ L) :
    let b := interactionBlock K L D
    let y := Real.log (((b^2:ℕ):ℝ) /
      Real.exp (-(callAccuracy (growth C) (innerGoal A)+12)*L))
    0 ≤ y ∧ y ≤ (L:ℝ)^2 := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right ..
  have hb := DigitalPulse.capacity_exp (K:=K) rfl rfl hL ha (growth_bound hD)
  have hu := callAccuracy_pos ha (show 0 < innerGoal A by unfold innerGoal; linarith)
  exact log_bound (block_pos hL K D) hb (by linarith) hl

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Child
section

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
    F*((b^2:ℕ):ℝ)^4*y^t ≤ (b:ℝ)^8*L^(2*t+E+1) := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hL
  rw [Nat.cast_pow,← pow_mul,show 2*4 = 8 from rfl]
  calc
    _ ≤ L*(b:ℝ)^8*((L:ℝ)^2)^t := by gcongr
    _ = (b:ℝ)^8*L^(2*t+1) := by rw [pow_succ (L:ℝ) (2*t),pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (by omega)) (by positivity)

theorem child_gates (hb : 1 ≤ b) (hl : G ≤ L) (t E : ℕ) (hL : 1 ≤ L) :
    G*(b:ℝ)^(4:ℝ)*(L:ℝ)^E ≤ (b:ℝ)^8*L^(2*t+E+1) := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  rw [show (4:ℝ) = ((4:ℕ):ℝ) from by norm_num,Real.rpow_natCast]
  calc
    _ ≤ L*(b:ℝ)^8*(L:ℝ)^E :=
      mul_le_mul_of_nonneg_right (mul_le_mul hl (pow_le_pow_right₀ hb' (by decide))
        (by positivity) (by positivity)) (by positivity)
    _ = (b:ℝ)^8*L^(E+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (by omega)) (by positivity)

theorem child_price (hA : 0 < A) (hL : 240 ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hl : logFactor A C ≤ L) (hF' : F ≤ L) (hG' : G ≤ L) :
    allowance K L D A C 4 F G t E ≤ (interactionBlock K L D:ℝ)^8*L^(2*t+E+2) := by
  obtain ⟨hy,hy'⟩ := child_log (K:=K) hA hL hD hl
  let b := interactionBlock K L D
  have hm : 1 ≤ L := by omega
  have h₁ := direct_cost hy hy' hF' b t E hm
  have h₂ := child_gates (block_pos hL K D) hG' t E hm
  have hs : (5:ℝ) ≤ L := by exact_mod_cast (by omega : 5 ≤ L)
  unfold allowance fourierPrice directFourier
  dsimp only
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) h₂).trans ?_
  rw [show 2*t+E+2 = (2*t+E+1)+1 from rfl,pow_succ (L:ℝ) (2*t+E+1)]
  calc
    _ = (b:ℝ)^8*L^(2*t+E+1)*5 := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Rate
section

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
    ⌈(22:ℝ)^d*V / (b:ℝ)^2⌉₊ ≤ u^6*L^(p*6+(2*t+E+2)+1) := by
  have hB : (0:ℝ) < b := by exact_mod_cast hb
  have hl : (22:ℝ)^d ≤ L := by
    have ha : 22^d ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 22) hd).trans hL
    exact_mod_cast ha
  have h₁ : (b:ℝ) ≤ u*(L:ℝ)^p := by exact_mod_cast hp
  rw [Nat.ceil_le,div_le_iff₀ (by positivity)]
  push_cast
  calc
    _ ≤ (22:ℝ)^d*((b:ℝ)^8*L^(2*t+E+2)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ L*((b:ℝ)^8*L^(2*t+E+2)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = L*((b:ℝ)^6*L^(2*t+E+2))*b^2 := by ring
    _ ≤ L*((u*(L:ℝ)^p)^6*L^(2*t+E+2))*b^2 := by gcongr
    _ = _ := by rw [pow_succ (L:ℝ) (p*6+(2*t+E+2)),pow_add (L:ℝ) (p*6),pow_mul (L:ℝ) p]; ring

theorem rate_bound (hA : 0 < A) (hL : 484 ≤ L) (hD : (D:ℝ) ≤ Real.exp (C*L))
    (hl : logFactor A C ≤ L) (hF : F ≤ L) (hG : G ≤ L) (hd : 1 ≤ D)
    (hu : 1 ≤ u) (hm : M ≤ D*u) :
    rate M L D A C 4 F G t E ≤ u^6 * L^rateDegree t E := by
  have hL' : 240 ≤ L := by omega
  apply Finset.sup_le
  intro i _
  let K := i.val+1
  have hp := dimension hd hu (le_trans (show K ≤ M from i.isLt) hm) (by omega : 4 ≤ L)
  have hc : Visit.controls K L D - 1 ≤ 2 := by unfold Visit.controls; split <;> decide
  exact unit_bound (block_pos hL' K D) hc hL hp (child_price hA hL' hD hl hF hG)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Scale
section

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
      R ≤ u^6*L^k ∧ 2*(P.eval L+Q.eval L*R)+Q.eval L+H.eval L ≤ u^6*L^k := by
  let T := 2*(P+Q)+Q+H
  let d := T.natDegree+2
  refine ⟨max 1 (T.eval 1),e+d,by unfold d; omega,?_⟩
  intro L hl u hu R hR
  obtain ⟨hL,hT⟩ := max_le_iff.mp hl
  have ht : T.eval L ≤ L^d := by
    calc
      _ ≤ T.eval 1 * L^T.natDegree := polynomial_bound T hL
      _ ≤ L * L^T.natDegree := Nat.mul_le_mul_right _ hT
      _ = L^(T.natDegree+1) := (pow_succ' _ _).symm
      _ ≤ L^d := Nat.pow_le_pow_right hL (by unfold d; omega)
  have h0 : 1 ≤ u^6*L^e := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [pow_add,← Nat.mul_assoc]
  refine ⟨hR.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
  refine le_trans ?_ (Nat.mul_le_mul_left _ ht)
  simp only [T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
  have h₁ := Nat.le_mul_of_pos_left (P.eval L) h0
  have h₂ := Nat.mul_le_mul_right (Q.eval L) hR
  have h₃ := Nat.le_mul_of_pos_left (Q.eval L) h0
  have h₄ := Nat.le_mul_of_pos_left (H.eval L) h0
  calc
    _ ≤ 2*(u^6*L^e * P.eval L+u^6*L^e * Q.eval L)+u^6*L^e * Q.eval L+u^6*L^e * H.eval L :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add h₁
        ((Nat.mul_comm _ _).trans_le h₂))) h₃) h₄
    _ = _ := by ring

theorem scaling (hA : 0 < A) (C F G : ℝ) (t E : ℕ) :
    ∃ a k : ℕ, 2 ≤ k ∧ ∀ L ≥ a, ∀ M D u : ℕ, 1 ≤ D → (D:ℝ) ≤ Real.exp (C*L) →
      1 ≤ u → M ≤ D*u →
      let R := rate M L D A C 4 F G t E
      R ≤ u^6*L^k ∧ budgetAt L A C R ≤ u^6*L^k := by
  obtain ⟨a,k,hk,h⟩ := poly_scaling (ordinaryPoly A C)
    (weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1))
    (alphabetPolynomial + PulseSparseSample.alphabetPolynomial) (rateDegree t E)
  refine ⟨max a (max 484 (max ⌈logFactor A C⌉₊ (max ⌈F⌉₊ ⌈G⌉₊))),k,hk,?_⟩
  intro L hl M D u hd hD hu hm
  simp only [max_le_iff,Nat.ceil_le] at hl
  exact h L hl.1 u hu _ (rate_bound hA hl.2.1 hD hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2 hd hu hm)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Threshold
section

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
        ∀ u : ℕ, 1 ≤ u → M ≤ D*u → R ≤ u^6*L^k ∧ budgetAt L U C R ≤ u^6*L^k := by
  dsimp only
  have hσ : Rank.omega < (4:ℝ) := Rank.omega_le_three.trans_lt (by norm_num)
  obtain ⟨Q,hQ,F,G,t,E,_,_,H⟩ := session hσ hA hC r
  have hu : 0 < (aim (requested A r) (growth C)) := (request_pos hA r).trans_le (aim_le ..)
  obtain ⟨a,k,hk,h⟩ := scaling hu C F G t E
  refine ⟨Q,hQ,max a (allSizes (aim (requested A r) (growth C)) C),k,hk,?_⟩
  intro L hl D M hd hm hD hM
  obtain ⟨hl,ht⟩ := max_le_iff.mp hl
  obtain ⟨hc,lib,hb⟩ := H L ht D M hd hm hD hM
  exact ⟨hc,lib,rate M L D (aim (requested A r) (growth C)) C 4 F G t E,hb,fun u h₁ h₂ => h L hl M D u hd hD h₁ h₂⟩

theorem powers {u k : ℕ} (hL : 1 ≤ L)
    (h : ∀ q : ℕ, 1 ≤ q → M ≤ D*q → R ≤ q^6*L^k ∧ B ≤ q^6*L^k)
    (hm : M ≤ D*L^u) : R ≤ L^(u*6+k) ∧ B ≤ L^(u*6+k) := by
  rw [pow_add,pow_mul]
  exact h (L^u) (Nat.one_le_pow _ _ hL) hm

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Phase
section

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
      provision M L D r A k := by
  intro U
  obtain ⟨Q,hQ,a,k,hk,H⟩ := threshold (by linarith : 0 ≤ A+4) (le_refl 1) r
  refine ⟨Q,hQ,max a (QueryPulseThreshold.threshold (A+4+6) 1 r),k,hk,?_⟩
  intro L hL
  obtain ⟨hL,ht⟩ := max_le_iff.mp hL
  refine ⟨ht,?_⟩
  intro D M hd hm hD hM
  obtain ⟨hc,lib,R,⟨he,hδ,hb⟩,hp⟩ := H L hL D M hd hm (by rwa [one_mul]) (by rwa [one_mul])
  exact ⟨hc,lib,R,_,_,hb,hδ,hp,he⟩

theorem ready {k u : ℕ} (h : provision M L D r A k) (hL : 1 ≤ L)
    (hd : 0 < d) (hd' : d ≤ D) (hm : M ≤ D*L^u) :
    ∃ lib : Library, ∃ R G : ℕ, ∃ δ : ℝ,
      QuerySegmentsBank.Bank lib (callBits L (A+4+6) 1 r) M d D G R δ ∧
      δ ≤ Real.exp (-QueryPulseThreshold.callExponent (A+4+6) 1 r * L) ∧
      G ≤ L^(u*6+k) ∧ R ≤ L^(u*6+k) := by
  obtain ⟨lib,R,G,δ,hb,hδ,hp,_⟩ := h
  obtain ⟨hR,hG⟩ := powers hL hp hm
  exact ⟨lib,R,G,δ,hb d hd hd',hδ,hG,hR⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Natural
section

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
    GridTensorCore.read (rows (K+K) 1) (masksAt c) i = code (join c.2.2.1 c.2.2.2 i) := by
  rw [masksAt,Equiv.apply_symm_apply]

theorem field_read (z : Word (K+K) j) (i : Fin (K+K)) :
    GridTensorCore.read (rows (K+K) (Nat.clog 2 j)) (fields (K:=K) z) i = code (z i) := by
  rw [fields,Equiv.apply_symm_apply]

theorem bits_fit (h : j ≤ 2^p*2^w) : Nat.clog 2 j ≤ digits p w :=
  (Nat.clog_le_of_le_pow (by rw [pow_add]; exact h : j ≤ 2^(p+w))).trans (Nat.le_succ _)

theorem local_field (h : j ≤ 2^p*2^w) (v : Fin j) :
    code (inside h v) ∘ low p w = Reach.leading (digits p w) (code v) := by
  have hi : (inside h v).val = v.val := by
    change v.val + 2^p * 2^w * 0 = _
    rw [mul_zero,add_zero]
  apply Reach.leading_ext
  · intro i q he
    rw [Function.comp_apply,digit,digit,hi]
    exact congrArg (Nat.testBit v.val) he
  intro i hl
  rw [Function.comp_apply,digit,hi]
  exact Nat.testBit_eq_false_of_lt (v.isLt.trans_le
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) hl)))

theorem local_word (h : j ≤ 2^p*2^w) (c : Controls b K) (z : Word (K+K) j) (i : Fin (K+K)) :
    GridTensorCore.read (rows (K+K) (digits p w+1)) (words (includeWord h c z)) i =
      join (Reach.leading (digits p w) (code (z i))) (code (join c.2.2.1 c.2.2.2 i)) := by
  cases i using Fin.addCases with
  | left i =>
    rw [show Fin.castAdd K i = left K K i from rfl,← local_field h,join_left]
    erw [Masked.source_left]
    rfl
  | right i =>
    rw [show Fin.natAdd K i = right K K i from rfl,← local_field h,join_right]
    erw [Masked.source_right]
    rfl

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Scatter
section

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
    join x y ∘ exchange m n = join y x := by
  apply bits_ext
  · intro i
    have he : exchange m n (left m n i) = right n m i := by
      rw [exchange,NandCompiler.left,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [Function.comp_apply,he,join_right,join_left]
  intro i
  have he : exchange m n (right m n i) = left n m i := by
    rw [exchange,NandCompiler.right,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  rw [Function.comp_apply,he,join_left,join_right]

def scatter (g m t : ℕ) (h : d = m+t) : Fin (g*(d+1)) ≃ Fin (g*1+(g*m+g*t)) :=
  (Stripe.merge g d 1).trans ((exchange (g*d) (g*1)).trans
    (RowMove.combine (Equiv.refl _) (Stripe.split g m t h)))

theorem scatter_bits (h : d = m+t) (x : Bits (g*1)) (y : Bits (g*m)) (i : Fin g) :
    GridTensorCore.read (rows g (d+1))
      (join x (join y (zeros (g*t))) ∘ scatter g m t h) i =
      join (Reach.leading d (GridTensorCore.read (rows g m) y i))
        (GridTensorCore.read (rows g 1) x i) := by
  subst d
  rw [scatter,show Stripe.split g m t rfl = Stripe.merge g m t from rfl]
  have h₁ : join x (join y (zeros (g*t))) ∘ RowMove.combine (Equiv.refl _)
      (Stripe.merge g m t) = join x (join y (zeros (g*t)) ∘ Stripe.merge g m t) :=
    join_order _ _ _ _
  change GridTensorCore.read (rows g (m+t+1))
      (((join x (join y (zeros (g*t))) ∘ RowMove.combine (Equiv.refl _)
        (Stripe.merge g m t)) ∘ exchange (g*(m+t)) (g*1)) ∘ Stripe.merge g (m+t) 1) i = _
  rw [h₁,exchange_bits,Stripe.joined,Stripe.joined,← Reach.leading_join]
  rfl

theorem scatter_layout (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (c : Controls b K) (z : Word (K+K) j) :
    join (masksAt c) (join (fields (K:=K) z) (zeros ((K+K)*t))) ∘
      scatter (K+K) (Nat.clog 2 j) t ht = words (includeWord h c z) := by
  apply (GridTensorCore.read (rows (K+K) (digits p w+1))).injective
  funext i
  rw [scatter_bits,mask_read,field_read,local_word]

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Shift
section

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

theorem room (b K m t : ℕ) : size b K m ≤ large b K m t :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.le_add_right _ _) _) _) _

def shift (b K m t : ℕ) (ht : digits p w = m+t) :
    Fin (1+live b (dataWidth K p w)) ≃ Fin (large b K m t) :=
  RowMove.combine (Equiv.refl (Fin 1)) (RowMove.combine (Equiv.refl (Fin (2*b+4)))
    (scatter (K+K) m t ht))

theorem width_shift (b K m t : ℕ) (ht : digits p w = m+t) :
    1+live b (dataWidth K p w) = large b K m t := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (shift b K m t ht)

theorem pad_front (hn : n ≤ N) (x : Bits m) (y : Bits n) :
    Reach.leading (m+N) (join x y) = join x (Reach.leading N y) :=
  Stripe.pad_join hn x y

theorem prefixed (e : Fin n ≃ Fin N) (h : m ≤ N) (x : Bits m) (y : Bits n)
    (z : Bits g) (he : Reach.leading N x ∘ e = y) :
    Reach.leading (g+N) (join z x) ∘ RowMove.combine (Equiv.refl (Fin g)) e = join z y := by
  rw [pad_front h,join_order,he]
  rfl

theorem front (z : Bits m) (x : Bits n) : pack (Retained.front m n) z x = join z x := by
  rw [Retained.front,GridFlagAux.pack_turn]
  rfl

theorem prefixed_pack (e : Fin n ≃ Fin N) (h : m ≤ N) (x : Bits m) (y : Bits n)
    (z : Bits g) (he : Reach.leading N x ∘ e = y) :
    Reach.leading (g+N) (join z x) ∘ RowMove.combine (Equiv.refl (Fin g)) e =
      pack (Retained.front g n) z y := by
  rw [front]
  exact prefixed e h x y z he

theorem payload (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (c : Controls b K) (z : Word (K+K) j) :
    Reach.leading ((K+K)*1+((K+K)*Nat.clog 2 j+(K+K)*t))
      (join (masksAt c) (fields (K:=K) z)) ∘ scatter (K+K) (Nat.clog 2 j) t ht =
      words (includeWord h c z) := by
  rw [pad_front (Nat.le_add_right _ ((K+K)*t)),← Reach.leading_join]
  exact scatter_layout h ht c z

theorem shift_bits (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (c : Controls b K) (z : Word (K+K) j) :
    Reach.leading (large b K (Nat.clog 2 j) t) (compact c z) ∘
      shift b K (Nat.clog 2 j) t ht = Query.layout h c z := by
  let u := (K+K)*t
  let v := (K+K)*Nat.clog 2 j
  have h₁ := Nat.le_add_right v u
  have h₂ := Nat.add_le_add_left h₁ ((K+K)*1)
  have h₃ := Nat.add_le_add_left h₂ (2*b+4)
  have hx := prefixed_pack (scatter (K+K) (Nat.clog 2 j) t ht) h₂ _ _ (code c.1)
    (payload h ht c z)
  exact prefixed_pack _ h₃ _ _ (code c.2.1) hx

theorem shift_state (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (v : Sections b K j) :
    transport (shift b K (Nat.clog 2 j) t ht) (encoded h v) =
      ReachPad (room b K _ t) (initial v) := by
  simp only [encoded,initial,map_sum,map_smul,transport_ket,ReachPad_ket]
  refine Finset.sum_congr rfl fun z _ => congrArg (fun u => v z.1 z.2 • ket u) ?_
  rw [← shift_bits h ht]
  funext i
  exact congrArg (Reach.leading _ (compact z.1 z.2))
    ((shift b K (Nat.clog 2 j) t ht).apply_symm_apply i)

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Physical
section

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
    size b K m ≤ N :=
  (room b K m t).trans ((width_shift b K m t ht).symm.trans_le hn)

theorem route_state (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (hn : 1+live b (dataWidth K p w) ≤ N) (v : Sections b K j) :
    transport (route ht hn) (ReachPad hn (encoded h v)) = ReachPad (route_le ht hn) (initial v) := by
  have h₁ := (width_shift b K _ t ht).symm.trans_le hn
  unfold route
  rw [PulseRoutePlace.transport_pad _ _ _ _ hn h₁,shift_state h ht,ReachPad_comp]

theorem norm_initial (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (v : Sections b K j) :
    ‖initial v‖ = ‖QueryPhysical.state v‖ := by
  rw [← (ReachPad (room b K _ t)).norm_map,← shift_state h ht,LinearIsometryEquiv.norm_map,
    encoded_norm]

theorem route_defect (h : j ≤ 2^p*2^w) (ht : digits p w = Nat.clog 2 j+t)
    (hn : 1+live b (dataWidth K p w) ≤ N) (v z : Sections b K j) (F : Circuit N) :
    ‖defect (relabel (route ht hn) F) (route_le ht hn) (initial v) (initial z)‖ =
      ‖defect F hn (encoded h v) (encoded h z)‖ := by
  rw [defect,defect,← route_state h ht hn,← route_state h ht hn,run_relabel,
    ← map_sub,LinearIsometryEquiv.norm_map]

theorem route_bill {F : Circuit N} {qs : List ℕ} (e : Equiv.Perm (Fin N))
    (hf : Billed (Visit.parts Z m d) F g qs) :
    Billed (Visit.parts Z m d) (relabel e F) g qs := by
  induction hf with
  | gates V => rw [← relabel_length e V]; exact .gates _
  | call h =>
    apply Billed.call
    rcases h with ⟨he,h|h⟩
    · exact ⟨he,.inl (.rename e h)⟩
    exact ⟨he,.inr (.rename e h)⟩
  | seq _ _ h₁ h₂ =>
    rw [relabel,List.map_append]
    exact .seq h₁ h₂

theorem route_reverse (F : Circuit N) (e : Equiv.Perm (Fin N)) :
    dagger (relabel e F) = relabel e (dagger F) := by
  unfold dagger relabel
  rw [← List.map_reverse,List.map_map,List.map_map]
  rfl

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Native Order
section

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
    inOrder Z (relabel (route ht (fits_size b (dataWidth K p w) U)) F) b K D j L A C := by
  obtain ⟨⟨g,hg,hf,hr⟩,he⟩ := hc
  let hn := fits_size b (dataWidth K p w) U
  refine ⟨route_le ht hn,g,hg,route_bill _ hf,?_,?_⟩
  · rw [route_reverse]
    exact route_bill _ hr
  intro v hv
  dsimp only
  rw [route_reverse,route_defect h ht hn,route_defect h ht hn,norm_initial h ht,
    ← encoded_norm h v]
  exact he v hv

theorem concrete (h : j ≤ 2^p*2^w) (hc : Packed Z b L A C h K D) :
    ∃ N, ∃ F : Circuit N, inOrder Z F b K D j L A C := by
  obtain ⟨hb,hk,U,V,hf⟩ := hc
  exact ⟨_,_,convert h (Nat.add_sub_of_le (bits_fit h)).symm hf⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Addr
section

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
    exactAddr (k ∘ f) (e.trans d) := by
  intro i
  rw [Function.comp_apply,he i,hd (e i)]
  rfl

theorem prefix_addr {e : Fin m ≃ Fin n} {f : ℕ → ℕ}
    (g : ℕ) (he : exactAddr f e) :
    exactAddr (Window.shift g f) (RowMove.combine (Equiv.refl (Fin g)) e) := by
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin g ⊕ Fin m ≃ _).surjective i
  rw [Window.shift,RowMove.combine,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change (if j.val < g then _ else _) = _
    rw [if_pos j.isLt]
    rfl
  | inr j =>
    change (if g+j.val < g then g+j.val else g+f (g+j.val-g)) = _
    rw [if_neg (by omega),Nat.add_sub_cancel_left,he j]
    rfl

def flip (m n i : ℕ) := if i < m then n+i else i-m

theorem flip_addr (m n : ℕ) : exactAddr (flip m n) (exchange m n) := by
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin n ≃ _).surjective i
  rw [flip,exchange,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change (if j.val < m then _ else _) = _
    rw [if_pos j.isLt]
    rfl
  | inr j =>
    change (if m+j.val < m then n+(m+j.val) else m+j.val-m) = _
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
    rfl

def table (g m t d : ℕ) :=
  (Window.shift (g*1) (Stripe.addr g m t) ∘ flip (g*d) (g*1)) ∘ Stripe.addr g d 1

theorem table_addr (g m t : ℕ) (h : d = m+t) :
    exactAddr (table g m t d) (scatter g m t h) :=
  chain (Stripe.addr_eq g d 1) (chain (flip_addr _ _) (prefix_addr _ (Stripe.split_val g m t h)))

def clock (b K m t d : ℕ) :=
  Window.shift 1 (Window.shift (2*b+4) (table (K+K) m t d))

theorem clock_addr (b K m t : ℕ) (ht : digits p w = m+t) :
    exactAddr (clock b K m t (digits p w)) (shift b K m t ht) :=
  prefix_addr 1 (prefix_addr (2*b+4) (table_addr (K+K) m t ht))

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Binary
section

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
    exactAddr (suffix m f) (PulseRoutePlace.liftWires e a) := by
  intro i
  have hm : m = n := by simpa using Fintype.card_congr e
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin a ≃ _).surjective i
  rw [suffix,PulseRoutePlace.liftWires,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change (if j.val < m then f j.val else _) = _
    rw [if_pos j.isLt,he j]
    rfl
  | inr j =>
    change (if m+j.val < m then _ else m+j.val) = n+j.val
    rw [if_neg (by omega),hm]

theorem pad_addr {e : Fin m ≃ Fin n} {f : ℕ → ℕ} (he : exactAddr f e)
    (h : m+a = N) (k : n+a = M) :
    exactAddr (suffix m f) (PulseRoutePlace.padWires e a h k) := by
  subst N M
  exact lift_addr he _

def mapWire (b K m t p w : ℕ) :=
  suffix (1+live b (dataWidth K p w)) (clock b K m t (digits p w))

theorem map_addr (ht : digits p w = m+t) (hn : 1+live b (dataWidth K p w) ≤ N) :
    exactAddr (mapWire b K m t p w) (route ht hn) :=
  pad_addr (clock_addr b K m t ht) (Nat.add_sub_of_le hn)
    (by rw [← width_shift b K m t ht]; exact Nat.add_sub_of_le hn)

def computes (f : ℕ → ℕ → ℕ) := Fast (fun z : ℕ × ℕ => f z.1 z.2)

theorem run_after {f k : ℕ → ℕ → ℕ} (hf : computes f) (hk : computes k) :
    computes (fun z => k z ∘ f z) :=
  EffectiveLibraryBits.Fast.comp hk ((fast_id (α:=ℕ × ℕ)).fst.pair hf)

theorem flip_fast (hi : Fast I) (hj : Fast J) : computes (fun z => flip (I z) (J z)) := by
  have h := fast_id (α:=ℕ × ℕ)
  have hx := hi.comp h.fst
  exact A2TM.choose (nat_lt.comp (h.snd.pair hx)) (fadd (hj.comp h.fst) h.snd)
    (RawShuffle.difference h.snd hx)

theorem suffix_fast {f : ℕ → ℕ → ℕ} (hi : Fast I) (hf : computes f) :
    computes (fun z => suffix (I z) (f z)) := by
  have h := fast_id (α:=ℕ × ℕ)
  exact A2TM.choose (nat_lt.comp (h.snd.pair (hi.comp h.fst))) hf h.snd

theorem under_prefix {f : ℕ → ℕ → ℕ} (hi : Fast I) (hf : computes f) :
    computes (fun z => Window.shift (I z) (f z)) :=
  Window.shift_fast (f:=f) hi hf

theorem addr_binary (hg : Fast I) (hm : Fast J) (ht : Fast T) :
    computes (fun z => Stripe.addr (I z) (J z) (T z)) :=
  Stripe.addr_fast hg hm ht

theorem table_fast (hg : Fast I) (hm : Fast J) (ht : Fast T) (hd : Fast H) :
    computes (fun z => table (I z) (J z) (T z) (H z)) := by
  have h := fmul hg (fast_const 1)
  have h₁ : computes (fun z => Stripe.addr (I z) (H z) 1) :=
    addr_binary hg hd (fast_const 1)
  have h₂ := flip_fast (fmul hg hd) h
  have h₃ : computes (fun z => Window.shift (I z*1) (Stripe.addr (I z) (J z) (T z))) :=
    under_prefix h (addr_binary hg hm ht)
  exact run_after h₁ (run_after h₂ h₃)

theorem map_fast (hb : Fast I) (hk : Fast J) (hm : Fast T) (ht : Fast H) (hp : Fast P)
    (hw : Fast W) :
    computes (fun z => mapWire (I z) (J z) (T z) (H z) (P z) (W z)) := by
  have hd := fadd (fadd hp hw) (fast_const 1)
  have hg := fadd hk hk
  have hf := fadd (fmul (fast_const 2) hb) (fast_const 4)
  have hx := fadd (fast_const 1) (fadd hf (fmul hg (fadd hd (fast_const 1))))
  have h₁ : computes (fun z => clock (I z) (J z) (T z) (H z) (digits (P z) (W z))) :=
    under_prefix (fast_const 1) (under_prefix hf (table_fast hg hm ht hd))
  exact suffix_fast hx h₁

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Program
section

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
    Generation.Uniform parameters S (fun z => dagger (natural ht hn F z)) := by
  have hu : Generation.Uniform parameters S (natural ht hn F) :=
    Stripe.uniform (fun z => route (ht z) (hn z))
      (fun z => mapWire (I z) (J z) (T z) (H z) (P z) (W z))
      (map_fast hb hk hm hd hp hw) (fun z => map_addr (ht z) (hn z)) hs hf
  exact ⟨hu,TMAdjoint.uniform_dagger hu⟩

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Wire Driver
section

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
    Fast (fun z => dataWidth (J z) (P z) (W z)) :=
  fmul (fadd hk hk) (fadd (fadd (fadd hp hw) (fast_const 1)) (fast_const 1))

theorem size_fast (hb : Fast I) (hk : Fast J) (hp : Fast P) (hw : Fast W)
    (hu : ∀ i, Fast (U i)) :
    Fast (fun z => sizeAt (I z) (J z) (P z) (W z) (fun i => U i z)) := by
  have h := fadd (fmul (fast_const 2) hb) (fast_const 4)
  have hN := data_fast hk hp hw
  have hl := fadd h hN
  have hs (i : Bool) := fadd h (fadd hN (fadd hN (hu i)))
  exact fadd (fast_const 1) (fadd hl (fadd hl (fadd (hs true) (hs false))))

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
    Generation.Uniform parameters _ (fun z => dagger (driver (U:=U) hb hk hj V z)) := by
  have hc := Hot.Actual.fast_clog.comp ht
  have hq := RawShuffle.difference (fadd (fadd hp hw) (fast_const 1)) hc
  have hs := size_fast hi hJ hp hw hu
  have hf := (combined_uniform (N:=fun z => dataWidth (J z) (P z) (W z))
    (S:=U) (T:=V) (data_fast hJ hp hw) hi hH hu hb
    (fun z => positive (hk z) (P z) (W z)) hv).1
  exact generated_natural hi hJ hc hq hp hw hs
    (fun z => (Nat.add_sub_of_le (bits_fit (hj z))).symm)
    (fun z => fits_size (I z) (dataWidth (J z) (P z) (W z)) (fun i => U i z)) hf

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
