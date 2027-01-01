import Reference.PulseCircuits.UseDigits
import Reference.PulseCircuits.PaddedClock
import Reference.PulseGeneration.Trace
import Reference.AlphabetCircuits.BankOuter
import Reference.PulseCircuits.Run
import Reference.PulseGeneration.EdgePhysical
import Reference.AlphabetCircuits.ScheduleCutoff
import Reference.AlphabetCircuits.GridSurround
import Reference.CircuitPrimitives.SmallUniformBlockAddress
import Reference.RowOperations.RowHalvingPaidAssembly
import Reference.Interactions.LinkPlan
import Reference.PulseGeneration.Flag
import Reference.SparsePulses.SampleFull
import Reference.SparsePulses.PlaceProgram

-- Pulse Slot Tape Printed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The rows of the sequential printer and the indexed printer are literally
the same gate lists. Both machines include the uncomputation direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model EffectiveLibraryBits A2TM
open SmallEraseTM (parameters)
open NandCompiler (ket zeros)
open GridTensorCore (state)
open Hot (rows)
open PulseCompact (clockWord)
open SmallUniform (indexed)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def lists (A C R : ℝ) (dual : Bool) (D : clocks B a) :
    ∀ x, Circuit (width A C R B a dual x) :=
  circuit (W:=fun x => ticks B a x+2) (cells A C R a dual) D

def Copies (A C R : ℝ) (dual : Bool) (D : clocks B a) (x : ℕ)
    (s : Fin (cells A C R a dual x) → ℝ) : Prop :=
  let Q := lists A C R dual D x
  let n := cells A C R a dual x
  let m := ticks B a x
  (∀ i : Fin n, exactRow (D x i.val) (value A C R B a dual x i.val) (s i)) ∧
  Reads A C R B a dual x s ∧
  Q.length + (dagger Q).length ≤ 4*price A C R B a dual x ∧
  run Q (blank n m) = loaded n m s ∧ run (dagger Q) (loaded n m s) = blank n m

theorem copies {D : clocks B a} {s : Fin (cells A C R a dual x) → ℝ}
    (hl : 240 ≤ L x) (hd : 1 ≤ d x)
    (hs : ∀ i : Fin (cells A C R a dual x),
      exactRow (D x i.val) (value A C R B a dual x i.val) (s i)) :
    Copies A C R dual D x s := by sorry

def Machines (A C R : ℝ) (dual : Bool) (D : clocks B a) : Prop :=
  Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (indexed D) ∧
  Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (fun z => dagger (indexed D z)) ∧
  Generation.Uniform parameters (width A C R B a dual) (lists A C R dual D) ∧
  Generation.Uniform parameters (width A C R B a dual) (fun x => dagger (lists A C R dual D x))

theorem printed (A C R B a : ℝ) (dual : Bool) :
    ∃ D : clocks B a, Machines A C R dual D ∧
      ∀ x, 240 ≤ L x → 1 ≤ d x → ∃ s, Copies A C R dual D x s := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Tape Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Compute the full accounting on the actual row reads, in both regimes. -/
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

theorem tensor_interaction (hA : 0 < A) (ht : allSizes A C ≤ L) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : rowTensor (interactionGroup K L D) L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hsup : Supplies L D A C (growth C) dual bank) :
    physicalInteraction.{ι} K k l j L D A C dual ⌈P⌉₊ := by sorry

theorem interaction_from_fourier (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ z : ℝ, fourierAt b L (growth C) (innerGoal A) z →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        physicalInteraction.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by sorry

theorem concrete_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        let z := directFourier b L (growth C) (innerGoal A) F s
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        physicalInteraction.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by sorry

end FourierSchur.PulseSlot.WithBank

end
end

-- Pulse Slot Tape Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Identify each row, including its reverse, with the gate list used in
the dense and sparse preparation steps. The precision rewrite is exact. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model
open PulseCompact (clockWord)
open PulseGrid (clockDepth quality)
open PaddedPhysical (countPower)
open SmallUniform (indexed)
variable {A C R B a : ℝ} {dual : Bool} {x : ℕ}

def keyAt (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :=
  Nat.pair x (address h u i).val

theorem same_bits {D : clocks B a} {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Copies A C R dual D x s)
    (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    D x (address h u i).val =
      Clock.circuit (BitCircuit.code (clockWord (ticks B a x) (readTape s h.val u.val i.val))) := by sorry

theorem same_row {D : clocks B a} {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Copies A C R dual D x s)
    (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    let row := Clock.circuit (BitCircuit.code
      (clockWord (ticks B a x) (readTape s h.val u.val i.val)))
    let z := keyAt h u i
    ∃ eq : ticks B a z.unpair.1+2 = ticks B a x+2,
      cast (congrArg Circuit eq) (indexed D z) = row ∧
      cast (congrArg Circuit eq) (dagger (indexed D z)) = dagger row := by sorry

def Matched (A C : ℝ) (dual : Bool) (D : clocks B a) (x : ℕ)
    (s : Fin (cells A C (A+1+1) a dual x) → ℝ) : Prop :=
  Copies A C (A+1+1) dual D x s ∧
  Supplies (L x) (d x) A C a dual (readTape s) ∧
  clockDepth a (quality ((A+1+1+1+1+1+1)+1) a countPower) (L x) countPower = ticks B a x ∧
  ∀ h : Fin (digits A C x), ∀ u : Fin (outer (A+1+1) a dual x), ∀ i : Fin (total (L x)),
    D x (address h u i).val =
      Clock.circuit (BitCircuit.code (clockWord (ticks B a x) (readTape s h.val u.val i.val)))

theorem matched (he : accuracy B a = A+1+1+1+1+1) (C : ℝ) (dual : Bool) :
    ∃ D : clocks B a, Machines A C (A+1+1) dual D ∧
      ∀ x, 240 ≤ L x → 1 ≤ d x → ∃ s, Matched A C dual D x s := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Tape Records
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The command machine and the controlled interaction use the same
time digits. The command tape is read at its emitted binary addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.OriginalAlphabet.PulseAddress.Bank.All
open Model
open GridPrinter.Request (Input)
open PaddedPhysical (countPower repetitions)
open HaarFinalParam (bits)
open PulseGrid (traceTimes quality clockDepth)
open PulseCompact.Program (Resolution)
variable {A C R B a U W : ℝ} {dual : Bool} {x : ℕ}

def Addressed (U W R B a : ℝ) (dual : Bool) (x : ℕ)
    (s : Fin (cells U W R a dual x) → ℝ) : Prop :=
  ∀ (h : Fin (digits U W x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))),
    Resolution (clockDepth a (quality ((accuracy B a+1)+1) a countPower) (L x) countPower)
      (s (address h u i)) (targetTime B a h u i.val)

theorem addressed {v : Input} {s : Fin (Tape.index U W a dual v) → ℝ}
    (hr : Commands.Records U W a dual v s) :
    Addressed U W (Tape.outer U a) (Tape.inner U) a dual (Tape.request v) s := by sorry

theorem use_records {s : Fin (cells U W R a dual x) → ℝ}
    (hp : timePrecision (L x) A C = p U W x)
    (hr : R = A+1+1) (he : accuracy B a = R+1+1+1)
    (hl : 240 ≤ L x) (hd : 1 ≤ d x) (h : Addressed U W R B a dual x s) :
    Supplies (L x) (d x) A C a dual (readTape s) := by sorry

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Tape Align
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fix all real exponents before any size is read. The two formulas for
the retained precision agree *before* rounding, even at integer boundaries. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.PulseSlot.WithBank
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open GridPrinter.Request (Input)
variable {A C a : ℝ} {dual : Bool}

def aim (A a : ℝ) := Tape.outer (A+1) a - 2
def adjustment (A C a : ℝ) := C+(aim A a-(A+1))/4

theorem aim_le (A a : ℝ) : A ≤ aim A a := by sorry

theorem sync_precision (A C a : ℝ) (n : ℕ) :
    timePrecision n (aim A a) C = timePrecision n (A+1) (adjustment A C a) := by sorry

theorem sync_depth (A a : ℝ) : accuracy (Tape.inner (A+1)) a = innerGoal (aim A a) := by sorry

theorem commands_used {k l j n D : ℕ} (hl : 240 ≤ n) (hd : 1 ≤ D)
    {s : Fin (Tape.index (A+1) (adjustment A C a) a dual (k,l,n,D,j)) → ℝ}
    (hr : Commands.Records (A+1) (adjustment A C a) a dual (k,l,n,D,j) s) :
    Supplies n D (aim A a) C a dual
      (All.readTape (A:=A+1) (C:=adjustment A C a) (R:=Tape.outer (A+1) a)
        (a:=a) (dual:=dual) (x:=Tape.request (k,l,n,D,j)) s) := by sorry

end FourierSchur.PulseSlot.WithBank

end
end

-- Pulse Slot Tape Answer
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Fixed machines for the retained time, all G.1 calls and both controls.
The same records supply the entire physical interaction, with a concrete
tensor subroutine and with both resource estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 980
noncomputable section
namespace FourierSchur.PulseSlot.WithBank
open OriginalAlphabet OriginalAlphabet.PulseAddress Model
open GridPrinter.Request (parameters)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open PulseGrid PulseCompact
universe ι
variable {A C σ : ℝ}

def start (A C : ℝ) :=
  max (allSizes (aim A (growth C)) C) RationalPair.library.constant

theorem printed_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual flip : Bool) :
    let a := growth C
    let T := aim A a
    let W := adjustment A C a
    A ≤ T ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∃ V : ∀ x, Circuit (Commands.size (A+1) W a dual x),
      Generation.Uniform parameters _ V ∧
      Generation.Uniform parameters _ (fun x => dagger (V x)) ∧
      ∀ L ≥ start A C, ∀ (K D : ℕ), 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        let z := directFourier b L a (innerGoal T) F s
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → ∀ hj : j ≤ D,
        let x := (k,l,L,D,j)
        ∃ hL : 240 ≤ L, Commands.Implements (A+1) W a dual flip k l hL hj (V x) ∧
          (V x).length + (dagger (V x)).length ≤ K*(Commands.polynomial (A+1) W a dual).eval L ∧
          timePrecision L T C = Retained.Timed.precision (A+1) W x ∧
          physicalInteraction.{ι} K k l j L D T C dual ⌈fourierPrice b L B σ z E⌉₊ := by sorry

end FourierSchur.PulseSlot.WithBank

end
end

-- Pulse Slot Visit Run
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Full dense group scan with the clock present through both routing passes. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Play
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
open Playback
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
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem runLeft (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth k (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) (tv : Trace R₀ V q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = false) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) k l p w b κ τ + 2^p*V.length) := by sorry

theorem runRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) (tv : Trace R₀ V q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) l k p w b κ τ + 2^p*V.length) := by sorry

end FourierSchur.PulseSlot.Visit.Play

end
end

-- Pulse Slot Visit Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The grid acts on the ideal real-time trajectory in both orientations. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 300000
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Play
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
open Playback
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
universe u
variable {K k l p w m b N κ τ M : ℕ} {a : Word p}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem dense_run (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N) (tu : Trace R₀ U q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (bundlePrice K k l p w b κ τ U.length) := by sorry

end FourierSchur.PulseSlot.Visit.Play

end
end

-- Pulse Slot Visit Prefix
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The prefix uses the true durations of earlier pulses and the printed clock of this one. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Play
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
open Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem table_run (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (tu : Trace R₀ U q₀)
    (dual : Bool) (y : PulseChoice) (sample t : ℝ) :
    let op := chosen r (chosen_count hg) dual y
    let T := guardedBlock k l op b t
    let E := fun j as v => PulseCompact.Program.groupCost hrb hb hw U (chosen_count hg) j dual y hk hl sample t (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b t x)
      E g (routingPrice K k l L c D b κ τ U.length) := by sorry

theorem table_prefix (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hrb : 2*r ≤ b) (hb : 2 ≤ b) (hw : totalWidth K r b κ τ ≤ N) (U : Circuit N) (tu : Trace R₀ U q₀)
    (dual : Bool) (y : PulseChoice) (sample s : ℝ) :
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      V.length ≤ routingPrice K k l L c D b κ τ U.length ∧ Trace R₀ V (g*q₀) ∧
      ∀ (_ : PulseCompact.Program.Resolution τ sample s) {A C : ℝ}, PulseCompact.Program.achieved.{u} hg hr hrb hb hw U A C →
      ∀ {I : Type u} {h : ℕ} (dist : Haar.Design (g*r)) (x : I → States k l g r)
        (p : ℕ → PulseChoice) (t : ℕ → ℝ),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      h ≤ cap L c → k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      (∀ i < h, |t i| ≤ duration L c) →
      let op := chosen r (chosen_count hg) dual
      let v := fun i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t h
      let f := inBasisCells κ k l (op y)
      let R := groupedPulse k l (op y) b s
      CoherentBound (fun i z => defect V e (f (v i z)) (f (R (v i z)))) (g*Real.exp (-(A*L))) := by sorry

end FourierSchur.PulseSlot.Visit.Play

end
end

-- Digital Pulse Edge TM Trace Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The very same row program occurs q times at each physical group. The reverse pass traces the dagger sublists in reverse order. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.Scanned
open Guard (Trace Certified both_sides)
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

variable {j₀ : ℕ} {R₀ : Circuit j₀}
open Arithmetic (work digits stageLoad)
open Guard (device device_cost device_length)
variable {H d : ℕ}
universe u
theorem algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K k l g r p w b q : ℕ) (L : ℝ) (hg : g = 2^p) (hrb : 2*r ≤ b), r = 2^w →
      0 < K → k ≤ K → l ≤ K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=g) r ⟨p,hg⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initialGrid (2*d) k l g r y.2.2.1
      let P := directCharge F B s E b σ A c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N, ∃ R : Circuit (N+1),
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+c+2)*L)) ∧
        PulseSparsePlace.Controls T R ∧ R.length ≤ 22*T.length ∧
      ∃ M, ∃ e : basisWidth (2*d) k l g r ≤ M, ∃ C : Circuit M,
        Trace R C (g*q) ∧ Trace (dagger R) (dagger C) (g*q) ∧
        (∃ m ≤ Edge.overhead K k l p w b q d y, C.length = m + (g*q)*R.length) ∧
        C.length ≤ Edge.overhead K k l p w b q d y + (22*g*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → W k l g r), Summable (fun i => ‖v i‖^2) →
          (∀ i, Promise k l hrb op q j t (v i)) →
          let x := fun i => f (v i)
          let z := fun i => f ((op.groupH k l).U t (v i))
          let η := √(∑' i, ‖v i‖^2) * (g*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end FourierSchur.DigitalPulse.Edge.Scanned

end
end

-- Pulse Slot Visit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Addresses of individual tensor powers in the chronological, controlled
retained-time expansion. Each slot includes all q repetitions, also on
branches on which the physical guard is zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.PulseAddress
open HaarFinalParam (bits degree)
open PaddedPhysical (repetitions countPower)
open DigitalPulse (repeats)
variable {n m k L K D : ℕ} {A a C R : ℝ} {dual : Bool}

def earlier (L : ℕ) (R a : ℝ) (dual : Bool) :=
  if dual then Outer.length L (R+1) (a+1) else 1

def times (L : ℕ) (R a : ℝ) := repetitions L (R+1+1+1+1) a

def width (K L D : ℕ) :=
  if 2^bits L countPower D ≤ K then Moments.groupCount K (bits L countPower D)
  else total L * K

abbrev Index (p o N t g q : ℕ) :=
  Fin (p+2) × Fin o × Fin N × Fin t × Fin g × Fin q

abbrev Trace (K L D : ℕ) (A C : ℝ) (dual : Bool) :=
  Index (timePrecision L A C) (earlier L (A+1+1) (growth C) dual)
    (times L (A+1+1) (growth C)) (total L) (width K L D) (repeats L (degree countPower))

/-- First index is slowest. The continuation includes every position of
each inner loop, independently of repeated or zero time values. -/
def next {X : Type} (n : ℕ) (xs : List X) :=
  (List.finRange n).flatMap (fun i => xs.map (fun x => (i,x)))

theorem next_length {X : Type} (n : ℕ) (xs : List X) :
    (next n xs).length = n*xs.length := by sorry

theorem next_mem {X : Type} (n : ℕ) (xs : List X)
    (hx : ∀ x, x ∈ xs) : ∀ z : Fin n × X, z ∈ next n xs := by sorry

def order (p o N t g q : ℕ) : List (Index p o N t g q) :=
  next (p+2) (next o (next N (next t (next g (List.finRange q)))))

theorem all (p o N t g q : ℕ) (z : Index p o N t g q) :
    z ∈ order p o N t g q := by sorry

theorem size (p o N t g q : ℕ) :
    (order p o N t g q).length = (p+2)*(o*(N*(t*(g*q)))) := by sorry

theorem once (p o N t g q : ℕ) : (order p o N t g q).Nodup := by sorry

def calls (K L D : ℕ) (A C : ℝ) (dual : Bool) : List (Trace K L D A C dual) :=
  order _ _ _ _ _ _

theorem earlier_le (hl : 240 ≤ L) (R a : ℝ) (dual : Bool) :
    earlier L R a dual ≤ L^bill R a := by sorry

theorem pulses_le (hl : 240 ≤ L) : total L ≤ L^countPower := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Bounds
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Count the physical loop addresses before any gate-cost substitution.
The two factors of 22 in the dense estimate pay for the retained bit
and the length guard. The sparse loop also controls the selected row. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.PulseAddress
open HaarFinalParam (bits degree)
open PaddedPhysical (repetitions countPower)
open DigitalPulse (repeats)
open PulseGrid (blockDegree exact_repeats)
variable {L K D : ℕ} {A C a R : ℝ} {dual : Bool}

theorem dense_length (h : 2^bits L countPower D ≤ K) (hl : 240 ≤ L)
    (A C : ℝ) (dual : Bool) :
    (calls K L D A C dual).length * 22 * 22 ≤
      PulseSlot.count A C (Moments.groupCount K (bits L countPower D)) L := by sorry

open PulseSparseSample (envelope callRule wordExponent sparseCalls)

theorem large_enough (hl : 240 ≤ L) :
    total L ≤ envelope countPower (degree countPower) L := by sorry

theorem sparse_length (h : K < 2^bits L countPower D) (hl : 240 ≤ L)
    (A C : ℝ) (dual : Bool) :
    (calls K L D A C dual).length * 22 * 22 * 22 ≤
      PulseSparseSample.callCount K L (timePrecision L A C) (growth C) (A+1+1) := by sorry

def allowance (K L D : ℕ) (A C : ℝ) :=
  if 2^bits L countPower D ≤ K then
    PulseSlot.count A C (Moments.groupCount K (bits L countPower D)) L
  else PulseSparseSample.callCount K L (timePrecision L A C) (growth C) (A+1+1)

def factor (K L D : ℕ) := if 2^bits L countPower D ≤ K then 22*22 else 22*22*22

theorem charged (hl : 240 ≤ L) (K D : ℕ) (A C : ℝ) (dual : Bool) :
    (calls K L D A C dual).length * factor K L D ≤ allowance K L D A C := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Address
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! No two scheduled calls share an address once the repetition counter,
the allocated position and the iteration inside the guarded power are
included. Several calls intentionally use the same command row. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
variable {U W R a : ℝ} {dual : Bool} {x N g q : ℕ}

theorem cell_injective {h h' : Fin (All.digits U W x)}
    {u u' : Fin (All.outer R a dual x)} {i i' : Fin (total (All.L x))}
    (he : All.address h u i = All.address h' u' i') :
    h = h' ∧ u = u' ∧ i = i' := by sorry

abbrev BankIndex (U W R a : ℝ) (dual : Bool) (x N g q : ℕ) :=
  Index (All.p U W x) (All.outer R a dual x) N (total (All.L x)) g q

def location (z : BankIndex U W R a dual x N g q) :
    Fin (All.cells U W R a dual x) × Fin N × Fin g × Fin q :=
  (All.address (A:=U) (C:=W) (R:=R) (a:=a) (dual:=dual) (x:=x)
    (Retained.printedIndex z.1) z.2.1 z.2.2.2.1, z.2.2.1, z.2.2.2.2)

theorem location_injective :
    Function.Injective (location (U:=U) (W:=W) (R:=R) (a:=a) (dual:=dual)
      (x:=x) (N:=N) (g:=g) (q:=q)) := by sorry

theorem once_per_location (U W R a : ℝ) (dual : Bool) (x N g q : ℕ) :
    ((order (All.p U W x) (All.outer R a dual x) N (total (All.L x)) g q).map
      (location (U:=U) (W:=W) (R:=R) (a:=a) (dual:=dual) (x:=x))).Nodup := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! From a binary size request compute all six counter ranges, including
the dense/sparse branch. The source level in the request is L−1. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open EffectiveLibraryBits A2TM
open EffectiveLibraryBinary (nat_le)
open GridPrinter (fadd fmul)
open GridPrinter.Request (parse parse_fast key parse_key)
open PaddedPhysical (countPower smallPower)
open HaarFinalParam (bits degree)
open DigitalPulse (repeats)
open PulseGrid (exact_repeats)
variable {A C : ℝ} {dual : Bool}

def upper (x : ℕ) := (parse x).2.2.1
def places (A C : ℝ) (x : ℕ) := timePrecision (All.L x) A C + 2
def parities (A C : ℝ) (dual : Bool) (x : ℕ) := earlier (All.L x) (A+1+1) (growth C) dual
def rounds (A C : ℝ) (x : ℕ) := times (All.L x) (A+1+1) (growth C)
def pulses (x : ℕ) := total (All.L x)
def slots (x : ℕ) := width (upper x) (All.L x) (All.d x)
def powers (x : ℕ) := repeats (All.L x) (degree countPower)
def count (A C : ℝ) (dual : Bool) (x : ℕ) :=
  places A C x * (parities A C dual x * (rounds A C x * (pulses x * (slots x * powers x))))

theorem upper_fast : Fast upper := by sorry

theorem places_fast (A C : ℝ) : Fast (places A C) := by sorry

theorem parities_fast (A C : ℝ) (dual : Bool) : Fast (parities A C dual) := by sorry

theorem rounds_fast (A C : ℝ) : Fast (rounds A C) := by sorry

theorem pulses_fast : Fast pulses := by sorry

theorem branch_fast {K b t : ℕ → ℕ} (hk : Fast K) (hb : Small b) (ht : Fast t) :
    Fast (fun x => if 2^b x ≤ K x then Moments.groupCount (K x) (b x) else t x*K x) := by sorry

theorem slots_fast : Fast slots := by sorry

theorem powers_fast : Fast powers := by sorry

theorem count_fast (A C : ℝ) (dual : Bool) : Fast (count A C dual) := by sorry

theorem exact_count (A C : ℝ) (dual : Bool) (k l K D L : ℕ) (hl : 1 ≤ L) :
    count A C dual (key (k,l,K,D,L-1)) = (calls K L D A C dual).length := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Ledger
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The sum on the left ranges over the nested-loop trace, not over
an arbitrary existential counter. Controlled expansions are also paid. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.PulseAddress
open HaarFinalParam (bits degree)
open PaddedPhysical (countPower)
open DigitalPulse (repeats)
variable {K L D : ℕ} {A C : ℝ} {dual : Bool}

theorem factor_pos (K L D : ℕ) : 1 ≤ factor K L D := by sorry

theorem length_le (hl : 240 ≤ L) (K D : ℕ) (A C : ℝ) (dual : Bool) :
    (calls K L D A C dual).length ≤ allowance K L D A C := by sorry

theorem certificate (hl : 240 ≤ L) {b : ℕ} {P : Polynomial ℕ} {δ ε : ℝ}
    (hw : (∑ _ : Fin (allowance K L D A C), b^2) ≤ K*P.eval L)
    (hδ : 0 ≤ δ) (he : allowance K L D A C*δ ≤ ε) (dual : Bool) :
    let v := calls K L D A C dual
    v.Nodup ∧ (∀ z, z ∈ v) ∧
    (v.map (fun _ => factor K L D*b^2)).sum ≤ K*P.eval L ∧
    (v.map (fun _ => (factor K L D:ℝ)*δ)).sum ≤ ε := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Flat
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The ordinal in the unrolled schedule agrees with the actual list,
including empty sizes. No quotient is taken by zero on a used address. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet.PulseAddress
variable {p o N t g q k n : ℕ}

theorem next_at {X : Type} (xs : List X) (i : Fin n) {x : X}
    (hk : k < xs.length) (hx : xs[k]? = some x) :
    (next n xs)[i.val*xs.length + k]? = some (i,x) := by sorry

def position (z : Index p o N t g q) :=
  z.1.val * (o*(N*(t*(g*q)))) + (z.2.1.val * (N*(t*(g*q))) +
    (z.2.2.1.val * (t*(g*q)) + (z.2.2.2.1.val * (g*q) +
      (z.2.2.2.2.1.val*q + z.2.2.2.2.2.val))))

theorem position_lt (z : Index p o N t g q) :
    position z < (p+2)*(o*(N*(t*(g*q)))) := by sorry

theorem next_read {X : Type} (xs : List X) (i : Fin n) {x : X}
    (hx : xs[k]? = some x) :
    (next n xs)[i.val*xs.length + k]? = some (i,x) := by sorry

theorem read (z : Index p o N t g q) : (order p o N t g q)[position z]? = some z := by sorry

theorem distinct : Function.Injective (position (p:=p) (o:=o) (N:=N) (t:=t) (g:=g) (q:=q)) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Charge
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Retain the actual size-dependent loop bound when introducing the physical
circuit witness in either regime. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open WithBank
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

def billed (K k l j L D : ℕ) (A C : ℝ) (dual : Bool) (price : ℕ) : Prop :=
  let p := timePrecision L A C
  let b := interactionBlock K L D
  let m := allowance K L D A C
  ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
    Retained.correct.{ι} k l j D L A C dual hw V ∧
    V.length ≤ K*(gatePoly A C + PulseSparseSample.gateBudget (growth C) (A+1+1)).eval L + m*price ∧
    (∑ _ : Fin m, b^2) ≤ K*(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L ∧
    (b:ℝ) ≤ max 1 ((K:ℝ)/D)*(alphabetPolynomial + PulseSparseSample.alphabetPolynomial).eval L ∧
    m*Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))*L) ≤ Real.exp (-A*L)

theorem tensor_interaction (hA : 0 < A) (ht : allSizes A C ≤ L) (hK : 0 < K)
    (hD : (D:ℝ) ≤ Real.exp (C*L)) (hK' : (K:ℝ) ≤ Real.exp (C*L))
    (hu : rowTensor (interactionGroup K L D) L (growth C) (A+1+1+1+1+1) P)
    (hk : k ≤ K) (hl : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) (dual : Bool)
    (hsup : Supplies L D A C (growth C) dual bank) :
    billed.{ι} K k l j L D A C dual ⌈P⌉₊ := by sorry

theorem interaction_from_fourier (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ z : ℝ, fourierAt b L (growth C) (innerGoal A) z →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        billed.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by sorry

theorem concrete_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        let z := directFourier b L (growth C) (innerGoal A) F s
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        billed.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Unroll
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact multidimensional readback from a single natural-number counter. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet.PulseAddress.Bank.All (block_div block_lt)
variable {p o N t g q k : ℕ}

abbrev Address := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def fields (z : Index p o N t g q) : Address :=
  (z.1.val,z.2.1.val,z.2.2.1.val,z.2.2.2.1.val,z.2.2.2.2.1.val,z.2.2.2.2.2.val)

def decode (o N t g q j : ℕ) : Address :=
  let j₁ := j % (o*(N*(t*(g*q))))
  let j₂ := j₁ % (N*(t*(g*q)))
  let j₃ := j₂ % (t*(g*q))
  let j₄ := j₃ % (g*q)
  (j/(o*(N*(t*(g*q)))),j₁/(N*(t*(g*q))),j₂/(t*(g*q)),j₃/(g*q),j₄/q,j₄%q)

theorem decode_position (z : Index p o N t g q) :
    decode o N t g q (position z) = fields z := by sorry

theorem get_position (z : Index p o N t g q) (hk : (order p o N t g q)[k]? = some z) :
    k = position z := by sorry

theorem decode_at (hk : k < (order p o N t g q).length) :
    decode o N t g q k = fields ((order p o N t g q)[k]) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Read TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact binary address for a position in the chronological list. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open EffectiveLibraryBits EffectiveLibraryTime A2TM
open GridPrinter (fadd fmul)
open GridPrinter.Request (parse parse_fast key parse_key)
variable {x j : ℕ} {A C : ℝ} {dual : Bool}

theorem decode_fast {o N t g q k : ℕ → ℕ} (ho : Fast o) (hN : Fast N)
    (ht : Fast t) (hg : Fast g) (hq : Fast q) (hk : Fast k) :
    Fast (fun x => decode (o x) (N x) (t x) (g x) (q x) (k x)) := by sorry

def expand (A C : ℝ) (dual : Bool) (z : ℕ) :=
  let x := z.unpair.1
  decode (parities A C dual x) (rounds A C x) (pulses x) (slots x) (powers x) z.unpair.2

theorem expand_fast (A C : ℝ) (dual : Bool) : Fast (expand A C dual) := by sorry

def cell (o t : ℕ) (a : Address) := a.1*(o*t) + (a.2.1*t + a.2.2.2.1)

def source (A C : ℝ) (dual : Bool) (z : ℕ) :=
  cell (parities A C dual z.unpair.1) (pulses z.unpair.1) (expand A C dual z)

theorem source_fast (A C : ℝ) (dual : Bool) : Fast (source A C dual) := by sorry

theorem cell_exact {U W R a : ℝ} {N g q : ℕ} (z : BankIndex U W R a dual x N g q) :
    cell (All.outer R a dual x) (total (All.L x)) (fields z) = (location z).1.val := by sorry

theorem expand_at {k l K D L : ℕ} (hl : 1 ≤ L) (hj : j < (calls K L D A C dual).length) :
    expand A C dual (Nat.pair (key (k,l,K,D,L-1)) j) =
      fields ((calls K L D A C dual)[j]) := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Route
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Reindex the literal output programs by the ordinal of the compiled
tensor-power occurrence. Repeated use of a row is reproduced each time. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (indexed uniform_reindex)
open GridPrinter.Request (change_width)
open Hot.Actual (pair_nat)
variable {A C B a : ℝ} {dual : Bool} {x : ℕ} {W : ℕ → ℕ}

def arrange (A C : ℝ) (dual : Bool) (D : ∀ x, ℕ → Circuit (W x)) :=
  fun x i => D x (source A C dual (Nat.pair x i))

theorem uniform_arrange {D : ∀ x, ℕ → Circuit (W x)}
    (h : Generation.Uniform parameters (fun z => W z.unpair.1) (indexed D))
    (A C : ℝ) (dual : Bool) :
    Generation.Uniform parameters (fun z => W z.unpair.1) (indexed (arrange A C dual D)) := by sorry

abbrev Items (A C : ℝ) (dual : Bool) (x : ℕ) :=
  BankIndex A C (A+1+1) (growth C) dual x (rounds A C x) (slots x) (powers x)

def program (A C : ℝ) (dual : Bool) (x : ℕ) : List (Items A C dual x) :=
  order _ _ _ _ _ _

theorem program_length (A C : ℝ) (dual : Bool) (x : ℕ) :
    (program A C dual x).length = count A C dual x := by sorry

theorem lookup_at (z : Items A C dual x) :
    source A C dual (Nat.pair x (position z)) = (location z).1.val := by sorry

theorem exact_row (D : ∀ x, ℕ → Circuit (W x)) (z : Items A C dual x) :
    arrange A C dual D x (position z) = D x (location z).1.val := by sorry

theorem at_ordinal (D : ∀ x, ℕ → Circuit (W x)) {i : ℕ}
    (hi : i < (program A C dual x).length) :
    arrange A C dual D x i = D x (location ((program A C dual x)[i])).1.val := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform printer and inverse for all clocks in chronological order.
The convention for the unused zero-size request is a single row.
At every valid size the array has precisely one row per visit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (indexed)
open EffectiveLibraryBinary (nat_le)
open GridPrinter (fadd)
open GridPrinter.Request (parse key parse_key)
variable {A B C a : ℝ} {dual : Bool} {x : ℕ}

def extent (A C : ℝ) (dual : Bool) (x : ℕ) := max 1 (count A C dual x)

theorem extent_fast (A C : ℝ) (dual : Bool) : Fast (extent A C dual) := by sorry

theorem extent_eq (A C : ℝ) (dual : Bool) (hx : 0 < upper x) :
    extent A C dual x = (program A C dual x).length := by sorry

def space (A C B a : ℝ) (dual : Bool) (x : ℕ) := extent A C dual x * (All.ticks B a x+2)

def print (A C : ℝ) (dual : Bool) (D : All.clocks B a) :
    ∀ x, Circuit (space A C B a dual x) :=
  Bank.circuit (W:=fun x => All.ticks B a x+2) (extent A C dual) (arrange A C dual D)

theorem uniform_print {D : All.clocks B a}
    (hu : Generation.Uniform parameters (fun z => All.ticks B a z.unpair.1+2) (indexed D))
    (hl : ∀ x i, 1 ≤ (D x i).length) (A C : ℝ) (dual : Bool) :
    Generation.Uniform parameters _ (print A C dual D) ∧
    Generation.Uniform parameters _ (fun x => dagger (print A C dual D x)) := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual ket equalities for the chronological array. Each visit uses
the sample from the corresponding cell of the unexpanded tape. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open GridTensorCore (state)
open Hot (rows)
open PulseCompact (clockWord)
open SmallEraseTM (parameters)
open SmallUniform (indexed)
variable {A B C : ℝ} {dual : Bool} {x : ℕ} {m n : ℕ}

theorem prepared_rows (Q : Fin n → Circuit (m+2)) (s : Fin n → ℝ)
    (he : ∀ i, Q i = Clock.circuit (BitCircuit.code (clockWord m (s i)))) :
    (bank Q).length + (dagger (bank Q)).length ≤ 4*(n*(m+2)) ∧
      run (bank Q) (Bank.blank n m) = loaded n m s ∧
      run (dagger (bank Q)) (loaded n m s) = Bank.blank n m := by sorry

abbrev TapeValues (A C : ℝ) (dual : Bool) (x : ℕ) :=
  Fin (All.cells A C (A+1+1) (growth C) dual x) → ℝ

def expandTape (hx : 0 < upper x) (s : TapeValues A C dual x)
    (i : Fin (extent A C dual x)) : ℝ :=
  s (location ((program A C dual x)[i.val]'(by rw [← extent_eq A C dual hx]; exact i.isLt))).1

def PerVisit (A C : ℝ) (dual : Bool) (D : All.clocks B (growth C)) (x : ℕ)
    (hx : 0 < upper x) (s : TapeValues A C dual x) : Prop :=
  let m := All.ticks B (growth C) x
  let n := extent A C dual x
  let U := print A C dual D x
  let v := expandTape hx s
  (∀ i : Fin n, arrange A C dual D x i.val =
    Clock.circuit (BitCircuit.code (clockWord m (v i)))) ∧
  U.length + (dagger U).length ≤ 4*(n*(m+2)) ∧
  run U (Bank.blank n m) = loaded n m v ∧ run (dagger U) (loaded n m v) = Bank.blank n m

theorem per_visit {D : All.clocks B (growth C)} {s : TapeValues A C dual x}
    (hx : 0 < upper x) (hs : All.Copies A C (A+1+1) dual D x s) :
    PerVisit A C dual D x hx s := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The two uniform clock programs (shared tape and expanded tape) use
the same dyadic sample on every chronological occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open EffectiveLibraryBits
open SmallEraseTM (parameters)
open SmallUniform (indexed)
open GridPrinter (fadd)
open WithBank (aim sync_depth)
variable {A B C : ℝ} {dual : Bool} {x : ℕ}

def Outputs (A C : ℝ) (dual : Bool) (D : All.clocks B (growth C)) : Prop :=
  All.Machines A C (A+1+1) dual D ∧
  Generation.Uniform parameters _ (print A C dual D) ∧
  Generation.Uniform parameters _ (fun x => dagger (print A C dual D x))

theorem generated (A C : ℝ) (dual : Bool) :
    let a := growth C
    let B := Tape.inner (A+1)
    let U := aim A a
    ∃ D : All.clocks B a, Outputs U C dual D ∧
      ∀ x, 240 ≤ All.L x → 1 ≤ All.d x → ∀ hx : 0 < upper x,
        ∃ s : TapeValues U C dual x,
          All.Copies U C (U+1+1) dual D x s ∧ PerVisit U C dual D x hx s ∧
          Supplies (All.L x) (All.d x) U C a dual (All.readTape s) := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Non-oracle gates for the ordered clock tape and its inverse, priced
against exactly the weighted sum used in the interaction proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open Polynomial (X)
open PaddedPhysical (countPower)
variable {A B C : ℝ} {dual : Bool} {x K L D b m n : ℕ}

def extra (P : Polynomial ℕ) (u : ℕ) : Polynomial ℕ :=
  P * Polynomial.C 4 * (Polynomial.C u*X+Polynomial.C 2)

theorem extra_eval (P : Polynomial ℕ) (u z : ℕ) :
    (extra P u).eval z = P.eval z * 4 * (u*z+2) := by sorry

theorem extra_le {P : Polynomial ℕ} {p r : ℕ} (hp : p ≤ 4 * (m*(r*L+2))) (hm : m ≤ K*P.eval L) :
    p ≤ K*(extra P r).eval L := by sorry

theorem from_weight {R : ℕ} (hb : 1 ≤ b)
    (hw : (∑ _ : Fin m, b^2) ≤ R) : m ≤ R := by sorry

theorem block_pos (hL : 240 ≤ L) (K D : ℕ) : 1 ≤ interactionBlock K L D := by sorry

theorem extent_le (hL : 240 ≤ All.L x) (hx : 0 < upper x) (A C : ℝ) (dual : Bool) :
    extent A C dual x ≤ allowance (upper x) (All.L x) (All.d x) A C := by sorry

theorem cost {P : Polynomial ℕ} {Q : All.clocks B (growth C)} {s : TapeValues A C dual x}
    (hL : 240 ≤ All.L x) (hx : 0 < upper x)
    (hs : PerVisit A C dual Q x hx s)
    (hw : (∑ _ : Fin (allowance (upper x) (All.L x) (All.d x) A C),
      interactionBlock (upper x) (All.L x) (All.d x)^2) ≤
        upper x * P.eval (All.L x)) :
    let V := print A C dual Q x
    V.length + (dagger V).length ≤ upper x * (extra P (slope B (growth C))).eval (All.L x) := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Closed
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Close the controller and cost statements with concrete tensor gates.
Every supplied time comes from a single pair of uniform machines chosen
before the input. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open PulseGrid PulseCompact
open WithBank (aim aim_le)
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
universe ι
variable {A B C σ : ℝ} {dual : Bool} {x : ℕ}

def Ledger (K L d : ℕ) (A C : ℝ) (dual : Bool) : Prop :=
  let v := calls K L d A C dual
  let b := interactionBlock K L d
  let δ := Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))*L)
  v.Nodup ∧ (∀ z, z ∈ v) ∧
    (v.map (fun _ => factor K L d*b^2)).sum ≤ K*(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)).eval L ∧
    (v.map (fun _ => (factor K L d:ℝ)*δ)).sum ≤ Real.exp (-A*L)

def clockBudget (A C B : ℝ) :=
  extra (weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)) (slope B (growth C))

theorem settle {k l j z : ℕ} {Q : All.clocks B (growth C)} {s : TapeValues A C dual x}
    (hL : 240 ≤ All.L x) (hx : 0 < upper x)
    (hs : PerVisit A C dual Q x hx s)
    (hb : billed.{ι} (upper x) k l j (All.L x) (All.d x) A C dual z) :
    let V := print A C dual Q x
    V.length + (dagger V).length ≤ upper x * (clockBudget A C B).eval (All.L x) ∧
      Ledger (upper x) (All.L x) (All.d x) A C dual := by sorry

theorem tracked_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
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
           let V := print T C dual Q x
           allSizes T C ≤ L → ∀ hx : 0 < K, 1 ≤ D →
             (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
             ∃ t : TapeValues T C dual x,
               All.Copies T C (T+1+1) dual Q x t ∧ PerVisit T C dual Q x hx t ∧
               Supplies L D T C a dual (All.readTape t) ∧
               V.length + (dagger V).length ≤ K*(clockBudget T C B).eval L ∧
               Ledger K L D T C dual ∧
               ∀ k l j : ℕ, k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
               billed.{ι} K k l j L D T C dual ⌈fourierPrice b L G σ z E⌉₊ := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Tiles
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Literal decomposition of a compiled list into ordinary gates and
embeddings of a fixed tensor device. A new control is introduced on
each segment, preserving its address and its place in the list. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control
open PulseRoutePlace (relabel relabel_length)
variable {n m a N d k q r u v : ℕ} {T : Circuit n} {U V : Circuit m}

def Controls (U : Circuit m) (D : Circuit (m+1)) (flag : Bool) : Prop :=
  ∀ (ψ : Space (m+1)) (b : Bits 1),
    split (flat m 1) (run D ψ) b =
      if b 0 = flag then run U (split (flat m 1) ψ b) else split (flat m 1) ψ b

inductive Block {n : ℕ} (T : Circuit n) : {m : ℕ} → Circuit m → ℕ → Prop
  | base : Block T T 0
  | embed {m N a d : ℕ} {U : Circuit m} (e : Layout N m a) :
      Block T U d → Block T (place e U) d
  | rename {m N d : ℕ} {U : Circuit m} (e : Fin m ≃ Fin N) :
      Block T U d → Block T (relabel e U) d
  | guard {m d : ℕ} {U : Circuit m} {D : Circuit (m+1)} {b : Bool} :
      Block T U d → Controls U D b → D.length ≤ 22*U.length → Block T D (d+1)

inductive Tiles {n : ℕ} (T : Circuit n) (d : ℕ) : {m : ℕ} → Circuit m → ℕ → ℕ → Prop
  | plain {m : ℕ} (U : Circuit m) : Tiles T d U 0 U.length
  | one {m : ℕ} {U : Circuit m} : Block T U d → Tiles T d U 1 0
  | append {m k q u v : ℕ} {U V : Circuit m} :
      Tiles T d U k u → Tiles T d V q v → Tiles T d (U ++ V) (k+q) (u+v)

theorem block_price (h : Block T U d) : U.length ≤ 22^d*T.length := by sorry

theorem total_price (h : Tiles T d U k u) :
    U.length ≤ u+k*(22^d*T.length) := by sorry

theorem embed_tiles (h : Tiles T d U k u) (e : Layout N m a) :
    Tiles T d (place e U) k u := by sorry

theorem rename_tiles (h : Tiles T d U k u) (e : Fin m ≃ Fin N) :
    Tiles T d (relabel e U) k u := by sorry

theorem of_trace (h : DigitalPulse.Edge.Guard.Trace T U k) :
    ∃ u, Tiles T 0 U k u ∧ U.length = u+k*T.length := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Guard
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Turning an entire segmented circuit into a controlled one, without
hiding any oracle leaves inside a bound on the final gate count. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control OriginalAlphabet OriginalAlphabet.Retained
variable {n m p d k u : ℕ} {T : Circuit n} {U V : Circuit m}

theorem joined {C D : Circuit (m+1)} {b : Bool} (h : Controls U C b) (g : Controls V D b) :
    Controls (U ++ V) (C ++ D) b := by sorry

theorem controlled_tiles (h : Tiles T d U k u) (flag : Bool) :
    ∃ C : Circuit (m+1), Controls U C flag ∧ C.length ≤ 22*U.length ∧
      ∃ v ≤ 22*u, Tiles T (d+1) C k v := by sorry

theorem digit (i : Fin p) (h : Tiles T d U k u) :
    ∃ D : Circuit (p+m), D.length ≤ 22*U.length ∧ (∃ v ≤ 22*u, Tiles T (d+1) D k v) ∧
      ∀ ψ t, split (front p m) (run D ψ) t =
        run (tick U (t i)) (split (front p m) ψ t) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Guard List
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The control schedule acts on arbitrary amplitudes. Its number of call
leaves is an exact sum over the selected program positions, including
the compiled branch for a zero digit. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control OriginalAlphabet OriginalAlphabet.Retained
open PulseGrid PulseCompact
variable {n m p d k u b : ℕ} {T : Circuit n} {U V : Circuit m}

def budget (T : Circuit n) (d : ℕ) (U : Circuit m) (f : ℕ) (u : ℕ) : Prop :=
  ∃ v ≤ u, Tiles T d U f v

theorem extend {N : ℕ} (h : budget T d U k u) (e : m ≤ N) :
    budget T d (extendCircuit e U) k u := by sorry

theorem budget.join {q v : ℕ} (h : budget T d U k u) (g : budget T d V q v) :
    budget T d (U ++ V) (k+q) (u+v) := by sorry

theorem list (V : Fin p → Circuit m) (q : Fin p → ℕ)
    (h : ∀ i, budget T d (V i) (q i) u) (is : List (Fin p)) :
    ∃ C : Circuit (p+m),
      budget T (d+1) C (is.map q).sum (is.length*(22*u)) ∧
      ∀ ψ t, split (front p m) (run C ψ) t =
        run (selected V t is) (split (front p m) ψ t) := by sorry

theorem uniform_count (V : Fin p → Circuit m)
    (h : ∀ i, budget T d (V i) k u) :
    ∃ C : Circuit (p+m), budget T (d+1) C (p*k) (p*(22*u)) ∧
      ∀ ψ t, split (front p m) (run C ψ) t =
        run (selected V t (List.finRange p)) (split (front p m) ψ t) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Lift
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The same marked leaves persist under layout changes and dagger.
Controls at successive levels all have their literal block semantics. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control
open DigitalPulse.Edge
open PulseRoutePlace (relabel relabel_length)
variable {n m a N d k q r u v : ℕ} {T : Circuit n} {U V : Circuit m}

theorem dagger_control {C : Circuit (m+1)} {b : Bool} (h : Controls U C b) :
    Controls (dagger U) (dagger C) b := by sorry

theorem dagger_embed {N a : ℕ} (e : Layout N m a) (U : Circuit m) :
    dagger (place e U) = place e (dagger U) := by sorry

theorem dagger_rename {N : ℕ} (e : Fin m ≃ Fin N) (U : Circuit m) :
    dagger (relabel e U) = relabel e (dagger U) := by sorry

theorem block_dagger (h : Block T U d) : Block (dagger T) (dagger U) d := by sorry

theorem tiles_dagger (h : Tiles T d U k u) :
    Tiles (dagger T) d (dagger U) k u := by sorry

theorem lift_trace {R : Circuit N} (hr : Block T R d) (h : Guard.Trace R U k) :
    ∃ u, Tiles T d U k u ∧ U.length = u+k*R.length := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Digit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Carry the exact number of physically controlled occurrences through
workspace extension, coherent time selection and summing the errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control PulseGrid PulseCompact
open OriginalAlphabet OriginalAlphabet.Retained
open GridFlagAux (turn)
open scoped Classical Real
variable {E : Type} [NormedAddCommGroup E] {p n N B a q m : ℕ} {δ : ℝ} {R : Circuit m}

theorem common_width (w : Fin p → ℝ) (f : E → Space n) (T : ℝ → E → E)
    (h : ∀ i, ∃ M, ∃ hw : n ≤ M, ∃ V : Circuit M,
      budget R a V q B ∧ ∀ v, ‖defect V hw (f v) (f (T (w i) v))‖ ≤ ‖v‖*δ) :
    ∃ M, ∃ hw : n ≤ M, ∃ V : Fin p → Circuit M, ∀ i,
      budget R a (V i) q B ∧ ∀ v, ‖defect (V i) hw (f v) (f (T (w i) v))‖ ≤ ‖v‖*δ := by sorry

theorem printed_digits (p : ℕ) (f : E → Space n) (T : ℝ → E → E)
    (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (hδ : 0 ≤ δ)
    (h : ∀ i : Fin (p+2), ∃ M, ∃ hw : n ≤ M, ∃ V : Circuit M,
      budget R a V q B ∧ ∀ v, ‖defect V hw (f v) (f (T (weight p i) v))‖ ≤ ‖v‖*δ) :
    ∃ M, ∃ hw : n ≤ M, ∃ C : Circuit (p+2+M), budget R (a+1) C ((p+2)*q) ((p+2)*(22*B)) ∧
      ∀ (u : Bits (p+2)) (v : E) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (f v) →
      ‖split (front (p+2) M) (run C ψ) u - ReachPad hw (f (T (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Retained
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Coherent retained-time error for literal controlled sublists,
with the total number of calls and a separate ordinary gate budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model PulseGrid PulseCompact OriginalAlphabet OriginalAlphabet.VacuumGrid OriginalAlphabet.Retained
open scoped Classical Real
universe u
variable {k l j d p M L B : ℕ} {A C δ : ℝ}

variable {n a q : ℕ} {R : Circuit n}

def marked (R : Circuit n) (a q k l j D : ℕ) (dual : Bool) (x : ℝ) (price : ℕ) (δ : ℝ) : Prop :=
  ∃ M, ∃ h : rawBits k l j ≤ M, ∃ V : Circuit M, budget R a V q price ∧
    ∀ v : HaarPair.Space k l j D, ‖v‖ = 1 →
      ‖defect V h (raw k l j v.val)
        (raw k l j (QueryPrecision.evolution (interaction k l j D dual) D x v).val)‖ ≤ δ

theorem simultaneous (p : ℕ) (dual : Bool) (hδ : 0 ≤ δ)
    (h : ∀ j₀ : Fin (p+2), marked R a q k l j d dual (weight p j₀) B δ) :
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M), budget R (a+1) V ((p+2)*q) ((p+2)*(22*B)) ∧
      ∀ (u : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (data v) →
      ‖split (front (p+2) M) (run V ψ) u -
        ReachPad hw (data (evolution k l j d dual (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by sorry

theorem physical (hj : j ≤ d) (hd : 1 ≤ d) (hL : 240 ≤ L) (dual : Bool)
    (hD : (d:ℝ) ≤ Real.exp (C*L)) (hp : coefficient A C ≤ L)
    (h : ∀ j₀ : Fin (timePrecision L A C+2),
      marked R a q k l j d dual (weight _ j₀) B (Real.exp (-(A+1+1)*L))) :
    let p := timePrecision L A C
    ∃ M, ∃ hw : rawBits k l j ≤ M, ∃ V : Circuit (p+2+M),
      budget R (a+1) V ((p+2)*q) ((p+2)*(22*B)) ∧ correct.{u} k l j d L A C dual hw V ∧
      ∀ (b : Bits (p+2)) (v : State k l j d) (ψ : Space (p+2+M)),
        split (front (p+2) M) ψ b = ReachPad hw (data v) →
        ‖split (front (p+2) M) (run V ψ) b -
          ReachPad hw (data (evolution k l j d dual (value p b) v))‖ ≤
          ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Serial
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Serial composition preserves exact counts of embedded calls even when
the two circuits are allocated different numbers of clean wires. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model PulseGrid PulseCompact OriginalAlphabet.VacuumGrid
variable {m n N B s d q : ℕ} {δ : ℝ} {Z : Circuit s}
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : J → Module.End ℂ E}

theorem ordinary (Z : Circuit s) (d : ℕ) (C : Circuit n) : budget Z d C 0 C.length := by sorry

theorem budget.mono {C : Circuit n} {b : ℕ} (h : budget Z d C q b) (hb : b ≤ B) :
    budget Z d C q B := by sorry

theorem wrapped {C : Circuit n} {U : Circuit N} {b : ℕ} (h : n ≤ N)
    (hC : C.length ≤ b) (hU : budget Z d U q B) :
    budget Z d (surround h C U) q (2*b+B) := by sorry

theorem serial (T : Duhamel.Flow X) (R : E → Prop) (f : E → Space n)
    (hR : ∀ i t v, R v → R (T.P i t v))
    (p : FourierSchur.Pulse.Word J)
    (hp : ∀ a ∈ p, ∃ N, ∃ h : n ≤ N, ∃ U : Circuit N, budget Z d U q B ∧
      ∀ v, R v → ‖defect U h (f v) (f (T.P a.1 a.2 v))‖ ≤ δ) :
    ∃ N, ∃ h : n ≤ N, ∃ U : Circuit N, budget Z d U (p.length*q) (p.length*B) ∧
      ∀ v, R v → ‖defect U h (f v) (f (Duhamel.evolve T p 1 v))‖ ≤ p.length * δ := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Meter
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Seed preparation and removal of leading zeroes preserve the call count. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model PulseGrid PulseCompact OriginalAlphabet OriginalAlphabet.VacuumGrid
open HaarFinalParam (bits)
open PaddedPhysical (countPower)
variable {s a₀ q b m N w B g r κ k l L d : ℕ} {Z : Circuit s}

theorem budget.rename {U : Circuit m} (h : budget Z a₀ U q B) (e : Fin m ≃ Fin N) :
    budget Z a₀ (PulseRoutePlace.relabel e U) q B := by sorry

theorem budget.embedded {U : Circuit m} (h : budget Z a₀ U q B) (e : Layout N m w) :
    budget Z a₀ (Control.place e U) q B := by sorry

theorem decoded (e : g*r = 2^bits L countPower d) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) {U : Circuit N} (hU : budget Z a₀ U q B) :
    budget Z a₀ (VacuumGrid.decode e a dual h U) q (2*walkPrice k l L d a + B) := by sorry

theorem unpad {j : ℕ} (e : g = 2^b) (h : j ≤ g) (hw : dataSize k l b ≤ m)
    {V : Circuit m} (hV : budget Z a₀ V q B) :
    budget Z a₀ (unpadCircuit e h hw V) q B := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Relay
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Routed computation with an explicit tiling of the emitted gates.
Only ordinary gates contribute to the real-valued charge. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model PulseGrid
variable {X : Type} {n m l N s d k j : ℕ} {δ ε B C : ℝ}
  {x : X → Space n} {y : X → Space m} {z : X → Space l} {T : Circuit s}

def Relay (T : Circuit s) (d k : ℕ) (x : X → Space n) (y : X → Space m) (B δ : ℝ) : Prop :=
  ∃ N, ∃ hn : n ≤ N, ∃ hm : m ≤ N, ∃ c : Circuit N, ∃ u, Tiles T d c k u ∧ (u:ℝ) ≤ B ∧
    ∀ i, ‖run c (ReachPad hn (x i)) - ReachPad hm (y i)‖ ≤ δ

theorem relay_free (T : Circuit s) (d : ℕ) (h : Routed x y B δ) :
    Relay T d 0 x y B δ := by sorry

theorem Relay.trans (h : Relay T d k x y B δ) (h' : Relay T d j y z C ε) :
    Relay T d (k+j) x z (B+C) (δ+ε) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The variable-width list used for the physical clock is traced
on its actual wires, including the case of no elapsed steps. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model PulseGrid DigitalPulse.Edge.Guard
variable {s d q h m N a : ℕ} {Z : Circuit s} {W : ℕ → ℕ}

theorem track (U : ∀ j, Circuit (W j)) (hw : ∀ j < h, W j ≤ N)
    (ht : ∀ j < h, DigitalPulse.Edge.Guard.Trace Z (U j) q) :
    DigitalPulse.Edge.Guard.Trace Z (timeList N U h hw) (h*q) := by sorry

theorem track_budgeted (U : ∀ j, Circuit (W j)) (hw : ∀ j < h, W j ≤ N)
    (ht : ∀ j < h, budget Z d (U j) q a) :
    budget Z d (timeList N U h hw) (h*q) (h*a) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Clean
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Preparing and erasing the matrix control, with the tensor calls
marked throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic.Marked
open PulseSlot.Visit (Relay embed_tiles relay_free)
open BitCircuit RoutingCircuit Model NandCompiler PulseCoordinate HaarDynamics
open ShearGatesWords ShearGatesDigits
open scoped Classical
open SmallCycleControl (tagged)
open GridFlagAux (bitvec code_bitvec code_pair pack_turn turn)
open ShuffleLift (slot slot_ket slot_run)
open Control (flat)
variable {A B X : Type} [Encoding A] [Encoding B] {n s : ℕ} {P δ : ℝ}
variable {o q : ℕ} {T : Circuit o}

theorem use_clean (F : A → B) (h : HasCost F s) (a : X → A) (v w : X → Space n)
    (hu : Relay T 0 q (fun i => tagged (code (F (a i))) (v i))
      (fun i => tagged (code (F (a i))) (w i)) P δ) :
    Relay T 0 q (fun i => tagged (code (a i)) (v i))
      (fun i => tagged (code (a i)) (w i))
      (loadCost A B n s + P + loadCost A B n s) δ := by sorry

end FourierSchur.DigitalPulse.Arithmetic.Marked

end
end

-- Pulse Slot Visit Power
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The repeated tensor device is supplied once at the fixed word width.
It is used unchanged for all admissible groups and grid samples. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open DigitalPulse
open Model Matrix ShearGatesWords ShearGatesNumbers
open ShearGatesAccuracy (target)
open TensorCall (Input Raw transform exactInput exactOutput physical)
open SmallAmplifyTM (copies copies_length copies_succ)
open scoped Matrix.Norms.L2Operator ShearGatesPhysical Classical
variable {u b l p d q s : ℕ} {δ η : ℝ} {T : Circuit s}

def implements {X : Type} {n : ℕ} (T : Circuit s) (x y : X → Space n) (δ : ℝ) : Prop :=
  ∃ h : n ≤ s, ∀ i, ‖run T (ReachPad h (x i)) - ReachPad h (y i)‖ ≤ δ

def solves (T : Circuit s) (l p d : ℕ) (hb : 2 ≤ b) (δ : ℝ) : Prop :=
  implements T (fun x : Input l b p d => exactInput hb x) (fun x => exactOutput hb x) δ

theorem power_tiles (T : Circuit s) (q : ℕ) : Tiles T 0 (copies T q) q 0 := by sorry

theorem repeated_call (hb : 2 ≤ b) (q : ℕ) (h : solves T l p d hb δ) :
    Relay T 0 q (fun x : Input l b p d => exactInput hb x)
      (fun x => exactInput hb (progress x q)) 0 (q*δ) := by sorry

variable [NeZero u]

theorem grouped_call (hb : 2 ≤ b) (hq : 0 < q) (hm : radius b q d η ≤ 1/2)
    (h : solves T (b^2) (d+3) d hb δ) :
    Relay T 0 q (fun G : Group u b q η => G.src hb d) (fun G => G.dst hb d)
      0 (q*δ + (b:ℝ)^2 * (q * radius b q d η)) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Limit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The overflow branch may contain arbitrary payloads. Its comparison
and inverse do not change the multiplicity of tensor calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic.Marked
open PulseSlot.Visit (Relay controlled_tiles Tiles embed_tiles relay_free)
open Model Control BitCircuit NandCompiler GridFlagAux RoutingCircuit
open SmallCycleControl ShuffleLift
open scoped Classical Matrix.Norms.L2Operator
variable {n m K b : ℕ} {B δ : ℝ} {X : Type}

variable {o q u : ℕ} {T : Circuit o}

theorem zero_control (i : Digit K) (c : Circuit n) (tc : Tiles T 0 c q u) :
    ∃ d : Circuit (registers K+n), ∃ v, Tiles T 1 d q v ∧ v ≤ 22*u ∧
    ∀ (j : Digit K) (v : Space n), run d (tagged (overflowTag i j) v) =
      tagged (overflowTag i j) (if j ≤ i then run c v else v) := by sorry

theorem length_test (i : Digit K) (j : X → Digit K) (v w : X → Space n)
    (hδ : 0 ≤ δ) (h : Relay T 0 q (fun x : {x // j x ≤ i} => v x.val)
      (fun x => w x.val) B δ) (ho : ∀ x, i < j x → w x = v x) :
    Relay T 1 q (fun x => tagged (off (j x)) (v x))
      (fun x => tagged (off (j x)) (w x)) (guardedCost K B) δ := by sorry

theorem guarded_use (K : ℕ) (d : X → Digit (b^2)) (v w : X → Space n)
    (hδ : 0 ≤ δ) (h : Relay T 0 q v w B δ) :
    Relay T 1 q (guarded K d v) (guarded K d w) (guardedCost (K+b^2) B) δ := by sorry

end FourierSchur.DigitalPulse.Arithmetic.Marked

end
end

-- Pulse Slot Visit Track
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Chronological dense product for clocks decoded from actual gate lists. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 315000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Play
open DigitalPulse.Edge.Guard (Trace Certified all_calls row_compile)
open Playback
open Model PulseCompact PulseGrid HaarDynamics PulseCoordinate HaarTail HaarPulse
open DigitalPulse HaarLoops FockUnitary HaarFinalParam HaarQuadrature
open scoped Classical Real
attribute [local instance 9000] space_complete
attribute [local instance 9000] invariantInner
attribute [local instance 9000] HaarPulse.Pulse.realNormed
universe u
variable {K k l g r p w b N κ τ M h L c D : ℕ} {a A C : ℝ}

variable {j₀ q₀ : ℕ} {R₀ : Circuit j₀}

theorem dense_track [NeZero r] (hg : g = Moments.groupCount K (bits L c D))
    (hr : r = Moments.groupSize K (bits L c D)) (hk : k ≤ K) (hl : l ≤ K)
    (hL : 240 ≤ L) (ha : (power c:ℝ) ≤ a) (haL : 80*(a+1)+1 ≤ L)
    (hD : (D:ℝ) ≤ Real.exp (a*L)) (hC : 128*(a+1) ≤ C)
    (hA : 0 < A) (he : Real.exp (A+4*(a+1)) ≤ L)
    (hw : totalWidth K r (capacity r L c) (2*clockDepth a A L c) τ ≤ N) (U : Circuit N) (tu : DigitalPulse.Edge.Guard.Trace R₀ U q₀)
    (hU : PulseCompact.Program.achieved.{u} hg hr (capacity_room r hL c) (capacity_two hL c) hw U A C)
    (dual d : Bool) (p : ℕ → PulseChoice) (t : ℕ → ℝ) (hh : h ≤ cap L c)
    (ht : ∀ i < h, |t i| ≤ duration L c) (sample : ℕ → ℝ)
    (hc : ∀ i < h, PulseCompact.Program.Resolution τ (sample i) (t i)) :
    let κ := 2*clockDepth a A L c
    ∃ M, ∃ e : basisWidth κ k l g r ≤ M, ∃ V : Circuit M,
      (V.length:ℝ) ≤ h*(perPulse K k l g r L c D κ τ U.length:ℝ) ∧ DigitalPulse.Edge.Guard.Trace R₀ V (h*(g*q₀)) ∧
      ∀ {I : Type u} (dist : Haar.Design (g*r)) (x : I → States k l g r),
      (letI : NeZero (g*r) := chosen_nonzero hg hr
       dist.Good (4*cut L c) (Real.exp (-(C*cut L c*L)))) →
      k ≤ g*r*r → l ≤ g*r*r → HasSum (fun i => ‖x i‖^2) 1 →
      let op := chosen r (chosen_count hg) dual
      let v := fun j i => pulseState (k:=k) (l:=l) (g:=g) (r:=r) dual dist (x i) (op ∘ p) t j
      let X := fun j i z => initialGrid κ k l g r d (v j i z)
      CoherentBound (fun i z => defect V e (X 0 i z) (X h i z))
        (h*(4*Real.exp (-(A*L)) + g*Real.exp (-(A*L)))) := by sorry

end FourierSchur.PulseSlot.Visit.Play

end
end

-- Pulse Slot Visit Frame
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Exact number of uses of a single tensor in the compiled frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
noncomputable section
namespace FourierSchur.DigitalPulse.Arithmetic.Marked
open PulseSlot.Visit (Relay)
open ShearGatesWords ShearGatesNumbers PulseCoordinate HaarPulse HaarDynamics
open Model BitCircuit
open TensorCall (fixedSrc InputWidth)
open SmallCycleControl (tagged)
open scoped Matrix Matrix.Norms.L2Operator Classical
variable {g r b q κ f τ e : ℕ} {z : ℤ} {P δ : ℝ}

variable {o : ℕ} {T : Circuit o}

theorem cleaned (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b)
    (hq : 0 < q) (hk : 1 ≤ κ) (ha : |gain r q κ f z - 1| ≤ ((2:ℝ)^e)⁻¹)
    (h : Relay T 0 q (fun x : Group (2*r) b q (loss r q κ e) => x.src hb (f+τ))
      (fun x => x.dst hb (f+τ)) P δ) :
    Relay T 0 q (fun x : Frame g r b q κ τ => x.src hr hb) (fun x => x.dst hr hb)
      (stageLoad r b κ τ f + P + stageLoad r b κ τ f) δ := by sorry

variable {A c L : ℝ}

theorem plain_from_group (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) (he : (b:ℝ) ≤ Real.exp (c*L))
    (hq' : (q:ℝ) ≤ Real.exp (c*L))
    (h : let d := digits A c L
         Relay T 0 q (fun x : Group (2*r) b q (loss r q (2*d) d) => x.src hb (work d+τ))
           (fun x => x.dst hb (work d+τ)) (q*P) δ) :
    Relay T 0 q (fun x : Frame g r b q (2*digits A c L) τ => x.src hr hb)
      (fun x => x.dst hr hb) (Price r b q (digits A c L) τ P) δ := by sorry

end FourierSchur.DigitalPulse.Arithmetic.Marked

end
end

-- Pulse Slot Visit Use
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Allocate the group circuit once. Each pulse uses exactly q copies
of the designated circuit, regardless of the group label or control. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 960
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model DigitalPulse BitCircuit SmallCycleControl DigitalPulse.Arithmetic
open HaarDynamics HaarPulse HaarLoops HaarTail PulseCoordinate FockUnitary HaarFinalParam
open PulseGrid PulseCompact PaddedPhysical
open scoped Classical Matrix
universe ι
variable {K g r b q τ L D : ℕ} {P A a σ c : ℝ}

variable {o : ℕ} {T : Circuit o}

theorem used_tensor (K g : ℕ) (hr : 2*r ≤ b) (hb : 2 ≤ b)
    (hr' : 0 < r) (hq : 0 < q) (hA : 0 < A) (hc : 2 ≤ c) (hL : (1:ℝ) ≤ L)
    (hL' : 6*((A+2+4*c+2)/Real.log 2 + 4) ≤ (L:ℝ))
    (he : (b:ℝ) ≤ Real.exp (c*L)) (hq' : (q:ℝ) ≤ Real.exp (c*L))
    (hs : solves T (b^2) (work (digits A c L)+τ+3) (work (digits A c L)+τ) hb (Real.exp (-(A+c+2)*L))) :
    ∃ N, ∃ h : totalWidth K r b (2*digits A c L) τ ≤ N, ∃ U : Circuit N,
      budget T 1 U q ⌈guardedCost (K+b^2) (Price r b q (digits A c L) τ 0)⌉₊ ∧
      works hr hb h U g q (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Replace
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Substitute the marked device into each invocation of the row circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model Control PulseGrid DigitalPulse.Edge
open PulseRoutePlace (relabel_length)
open HaarFinalParam (bits)
variable {m N s d k q b n g r K L c D κ τ : ℕ} {T : Circuit s} {R : Circuit N} {U : Circuit m}

theorem subtrace {a : ℕ} (hr : Tiles T d R q a) (h : Guard.Trace R U k) :
    ∃ u, Tiles T d U (k*q) (u+k*a) ∧ U.length = u+k*R.length := by sorry

theorem replace (hr : budget T d R q b) (h : Guard.Trace R U k)
    (he : U.length ≤ n+k*R.length) :
    budget T d U (k*q) (n+k*b) := by sorry

theorem affine (hg : g = Moments.groupCount K (bits L c D)) (k l r κ τ n : ℕ) :
    perPulse K k l g r L c D κ τ n = perPulse K k l g r L c D κ τ 0 + g*n := by sorry

theorem in_word {l i : ℕ} (hg : g = Moments.groupCount K (bits L c D))
    (hR : budget T d R q b) (h : Guard.Trace R U (i*(g*1)))
    (hp : (U.length:ℝ) ≤ i*(perPulse K k l g r L c D κ τ R.length:ℝ)) :
    budget T d U (i*(g*q)) (i*perPulse K k l g r L c D κ τ b) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sparse Port
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Saving and restoring the signal bits on a sparse row does not change
the set of tensor sublists. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6800
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Sparse
open Model BitCircuit RoutingRecord PulseRoute PulseCompact Control
open scoped Classical
variable {s n M N k m K b u κ τ d q a : ℕ} {T : Circuit s}

theorem protect_row (e : Fin n → Fin M) (V : Circuit M) (hv : budget T d V q a) :
    ∃ W : Circuit (M+n), budget T d W q (a+2*n) ∧ protectedRow e V W := by sorry

theorem sparse_port (k t : ℕ) (hr : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b (2*u) u ≤ N) (U : Circuit N)
    (hU : budget T d U q ⌈PulseSlot.entry K 1 b q u 0⌉₊) :
    ∃ M, ∃ e : rowWidth k (t*K) b 0 (2*u) u ≤ M, ∃ V : Circuit M,
      budget T d V q (PulseSparseSample.rowPrice K k t b u q 0) ∧
      faithful (k:=k) (m:=t*K) (w:=0) hr hb hw U e V ∧ noCross e V := by sorry

end FourierSchur.PulseSlot.Visit.Sparse

end
end

-- Pulse Slot Visit Sparse Finish
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Charge both directions of compression while preserving the
physical sublists in the middle of the conjugation. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSparsePlace.Counted
open PulseSlot.Visit (budget)
open Model BitCircuit
open PulseCompact (defect)
open NandCompiler (ket)
open scoped Classical
variable {X L R : Type} [Encoding L] [Encoding R]
variable {n m N M B s a d q : ℕ} {T : Circuit s}

theorem exact_conjugate {x : X → Space n} {y : X → Space m}
    (pre : Reach x y B) (U : Circuit N) (h : m ≤ N) (hU : budget T d U q a) :
    ∃ M, ∃ e : n ≤ M, ∃ V : Circuit M, budget T d V q (2*B+a) ∧
      ∀ i j, ‖defect V e (x i) (x j)‖ = ‖defect U h (y i) (y j)‖ := by sorry

theorem finish {x : X → L} {y : X → R}
    (pre : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n)
    (h : width R ≤ M) (D : Circuit M) (hD : budget T d D q a) :
    ∃ N, ∃ e : width L ≤ N, ∃ C : Circuit N, budget T d C q (2*n+a) ∧ SameError x y h D e C := by sorry

end FourierSchur.PulseSparsePlace.Counted

end
end

-- Pulse Slot Visit Sparse Sweep
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Every allocated slot is compiled, including those bypassed by
the current basis input. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
noncomputable section
namespace FourierSchur.PulseSparsePlace.Counted
open PulseSlot.Visit (budget controlled_tiles)
open Model BitCircuit
open NandCompiler (ket)
open scoped Classical
variable {k l p m B K κ τ M N n s a d q : ℕ} {T : Circuit s}
variable {X L : Type} [Encoding L]

theorem sweep_budget (E S V A R : Type) [Encoding E] [Encoding S] [Encoding V]
    [Encoding A] [Encoding R] (h : width (S × R) ≤ M) (D : Circuit (M+1)) (ts : List (Fin m))
    (hd : budget T d D q a) : budget T d (sweep E S V A R h D ts) (ts.length*q) (ts.length*a) := by sorry

theorem compile {x : X → L} {y : X → Register p m k l B κ τ}
    (pre : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n)
    (h : rowWidth k m B κ τ ≤ M) (U : Circuit M) (hu : budget T d U q a) :
    ∃ N, ∃ e : width L ≤ N, ∃ C : Circuit N, budget T (d+1) C (m*q) (charge n m a) ∧
      Executes x y h U e C := by sorry

end FourierSchur.PulseSparsePlace.Counted

end
end
