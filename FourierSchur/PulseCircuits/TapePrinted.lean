import FourierSchur.PulseCircuits.UseDigits
import FourierSchur.PulseCircuits.PaddedClock
import FourierSchur.PulseGeneration.Trace
import FourierSchur.AlphabetCircuits.BankOuter
import FourierSchur.PulseCircuits.Run
import FourierSchur.PulseGeneration.EdgePhysical
import FourierSchur.AlphabetCircuits.ScheduleCutoff
import FourierSchur.AlphabetCircuits.GridSurround
import FourierSchur.CircuitPrimitives.SmallUniformBlockAddress
import FourierSchur.RowOperations.RowHalvingPaidAssembly
import FourierSchur.Interactions.LinkPlan
import FourierSchur.PulseGeneration.Flag
import FourierSchur.SparsePulses.SampleFull
import FourierSchur.SparsePulses.PlaceProgram

-- Pulse Slot Tape Printed
section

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
    Copies A C R dual D x s := by
  let n := cells A C R a dual x
  let m := ticks B a x
  let E : Fin n → Circuit (m+2) := fun i => D x i.val
  have he (i : Fin n) : E i = Clock.circuit (BitCircuit.code (clockWord m (s i))) :=
    (hs i).2.2.2
  have hh : (bank E).length ≤ n * (2*(m+2)) :=
    (length_bank E (l:=m+2) (fun i => by rw [he]; exact Clock.length _)).2
  have hw : run (bank E) (blank n m) = loaded n m s := by
    rw [blank,run_bank,loaded]
    apply congrArg (state (rows n (m+2)))
    funext i
    rw [he]
    exact (Clock.prepare _).1
  exact ⟨hs,reads (fun i => ⟨(hs i).1,(hs i).2.1,(hs i).2.2.1⟩),
    length_bound (A:=A) (C:=C) (R:=R) (B:=B) (a:=a) (dual:=dual) (Q:=bank E) hl hd hh,
    hw,show run (dagger (bank E)) (loaded n m s) = blank n m by
      rw [run_dagger,← hw,LinearIsometryEquiv.symm_apply_apply]⟩

def Machines (A C R : ℝ) (dual : Bool) (D : clocks B a) : Prop :=
  Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (indexed D) ∧
  Generation.Uniform parameters (fun z => ticks B a z.unpair.1+2) (fun z => dagger (indexed D z)) ∧
  Generation.Uniform parameters (width A C R B a dual) (lists A C R dual D) ∧
  Generation.Uniform parameters (width A C R B a dual) (fun x => dagger (lists A C R dual D x))

theorem printed (A C R B a : ℝ) (dual : Bool) :
    ∃ D : clocks B a, Machines A C R dual D ∧
      ∀ x, 240 ≤ L x → 1 ≤ d x → ∃ s, Copies A C R dual D x s := by
  obtain ⟨D,hu,hv,hl,h⟩ := literal A C R B a dual
  have ht : Fast (ticks B a) := GridPrinter.fmul (fast_const _) L_fast
  have hw := uniform (D:=D) (cells_pos A C R a dual) (cells_fast A C R a dual)
    (GridPrinter.fadd ht (fast_const 2)) hu (fun x i => hl x i.val)
  refine ⟨D,⟨hu,hv,hw,TMAdjoint.uniform_dagger hw⟩,?_⟩
  intro x hx hd
  choose s hs using fun i : Fin (cells A C R a dual x) => h x hx hd i.val
  exact ⟨s,copies hx hd hs⟩

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Tape Charge
section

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
    physicalInteraction.{ι} K k l j L D A C dual ⌈P⌉₊ := by
  obtain ⟨hd,hs⟩ := max_le_iff.mp ht
  unfold physicalInteraction
  intro p b
  rcases le_or_gt (2^bits L countPower D) K with h|h
  · obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := retained_from_tensor.{ι}
      (r:=interactionGroup K L D) (g:=Moments.groupCount K (bits L countPower D)) rfl rfl hA hd h hD hK' hu hk hl hj hj' dual hsup
    exact ⟨M,hw,V,count A C (Moments.groupCount K (bits L countPower D)) L,hv,raise_dense hv₁ hv₂ hv₃ hv₄⟩
  · have hr : interactionGroup K L D = 1 := Moments.sparse_group_size h.le
    rw [hr] at hu
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := retained_small.{ι} hA hs h hK hD hK' hu hk hl hj hj' dual hsup
    unfold b interactionBlock
    rw [hr]
    exact ⟨M,hw,V,PulseSparseSample.callCount K L p (growth C) (A+1+1),hv,raise_sparse hv₁ hv₂ hv₃ hv₄⟩

theorem interaction_from_fourier (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ z : ℝ, fourierAt b L (growth C) (innerGoal A) z →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        physicalInteraction.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  obtain ⟨B,E,hB,H⟩ := tensor_from_fourier hσ ha hp
  refine ⟨B,E,hB,?_⟩
  intro L ht K D hk hD hK b z hz k l j h₁ h₂ hj hj' dual f hf
  let r := interactionGroup K L D
  let _ : NeZero r := ⟨by unfold r interactionGroup Moments.groupSize; positivity⟩
  have h := H K (Moments.groupCount K (bits L countPower D)) r D L rfl rfl
    (interaction_ready ht) (growth_bound hD) z hz
  exact tensor_interaction.{ι} hA ht hk hD hK h h₁ h₂ hj hj' dual hf

theorem concrete_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        let z := directFourier b L (growth C) (innerGoal A) F s
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        physicalInteraction.{ι} K k l j L D A C dual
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

end FourierSchur.PulseSlot.WithBank

end
end

-- Pulse Slot Tape Rows
section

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
      Clock.circuit (BitCircuit.code (clockWord (ticks B a x) (readTape s h.val u.val i.val))) := by
  rw [readTape,dif_pos h.isLt,dif_pos u.isLt,lookup,dif_pos i.isLt]
  exact (hs.1 (address h u i)).2.2.2

theorem same_row {D : clocks B a} {s : Fin (cells A C R a dual x) → ℝ}
    (hs : Copies A C R dual D x s)
    (h : Fin (digits A C x)) (u : Fin (outer R a dual x)) (i : Fin (total (L x))) :
    let row := Clock.circuit (BitCircuit.code
      (clockWord (ticks B a x) (readTape s h.val u.val i.val)))
    let z := keyAt h u i
    ∃ eq : ticks B a z.unpair.1+2 = ticks B a x+2,
      cast (congrArg Circuit eq) (indexed D z) = row ∧
      cast (congrArg Circuit eq) (dagger (indexed D z)) = dagger row := by
  have ht (w : ℕ) (hw : w = x) (b : ℕ) (hb : b = (address h u i).val) :
      ∃ eq : ticks B a w+2 = ticks B a x+2,
        cast (congrArg Circuit eq) (D w b) = D x (address h u i).val ∧
        cast (congrArg Circuit eq) (dagger (D w b)) = dagger (D x (address h u i).val) := by
    subst w b
    exact ⟨rfl,rfl,rfl⟩
  dsimp only [indexed,keyAt]
  rw [← same_bits hs h u i]
  exact ht _ (by rw [Nat.unpair_pair]) _ (by rw [Nat.unpair_pair])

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
      ∀ x, 240 ≤ L x → 1 ≤ d x → ∃ s, Matched A C dual D x s := by
  obtain ⟨D,hD,h⟩ := printed A C (A+1+1) B a dual
  refine ⟨D,hD,fun x hl hd => ?_⟩
  obtain ⟨s,hs⟩ := h x hl hd
  refine ⟨s,hs,supplies he hl hd hs.2.1,?_,same_bits hs⟩
  rw [← he,clock_eq]
  rfl

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Tape Records
section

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
    Addressed U W (Tape.outer U a) (Tape.inner U) a dual (Tape.request v) s := by
  intro h u i
  have he := (hr (fun _ => true) h u i).2.2.2.2
  simp only [Select.take,Select.chosenTime,if_true] at he
  exact he

theorem use_records {s : Fin (cells U W R a dual x) → ℝ}
    (hp : timePrecision (L x) A C = p U W x)
    (hr : R = A+1+1) (he : accuracy B a = R+1+1+1)
    (hl : 240 ≤ L x) (hd : 1 ≤ d x) (h : Addressed U W R B a dual x s) :
    Supplies (L x) (d x) A C a dual (readTape s) := by
  unfold Supplies
  rw [hp,← hr]
  intro j t ht
  obtain ⟨u,hu⟩ := locate_digit (A:=U) (C:=W) (x:=x) rfl j ht
  let b : Fin (digits U W x) := Retained.printedIndex j
  have heq : inputTime (A:=U) (C:=W) (x:=x) b =
      Retained.weight _ j * ((2^bits (L x) countPower (d x):ℕ):ℝ) / d x := by
    unfold inputTime b
    rw [Retained.printed_weight]
  subst t
  refine ⟨angle_bound hl hd b u,u.val,u.isLt,?_,?_⟩
  · rw [← heq]
    rfl
  intro i hi
  rw [PulseAddress.count] at hi
  have hc := h b u ⟨i,hi⟩
  rw [targetTime,he] at hc
  rw [readTape,dif_pos (show j.val < digits U W x from b.isLt),dif_pos u.isLt,
    lookup,dif_pos hi]
  exact hc

end FourierSchur.OriginalAlphabet.PulseAddress.Bank.All

end
end

-- Pulse Slot Tape Align
section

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

theorem aim_le (A a : ℝ) : A ≤ aim A a := by
  unfold aim
  linarith [(Tape.accurate (A+1) a).1]

theorem sync_precision (A C a : ℝ) (n : ℕ) :
    timePrecision n (aim A a) C = timePrecision n (A+1) (adjustment A C a) := by
  have e : aim A a+1+(4*C+2) = A+1+1+(4*adjustment A C a+2) := by
    unfold adjustment
    ring
  rw [timePrecision,timePrecision,e]

theorem sync_depth (A a : ℝ) : accuracy (Tape.inner (A+1)) a = innerGoal (aim A a) := by
  unfold aim innerGoal
  linarith [(Tape.accurate (A+1) a).2]

theorem commands_used {k l j n D : ℕ} (hl : 240 ≤ n) (hd : 1 ≤ D)
    {s : Fin (Tape.index (A+1) (adjustment A C a) a dual (k,l,n,D,j)) → ℝ}
    (hr : Commands.Records (A+1) (adjustment A C a) a dual (k,l,n,D,j) s) :
    Supplies n D (aim A a) C a dual
      (All.readTape (A:=A+1) (C:=adjustment A C a) (R:=Tape.outer (A+1) a)
        (a:=a) (dual:=dual) (x:=Tape.request (k,l,n,D,j)) s) := by
  have hn := Tape.level (k:=k) (l:=l) (d:=D) (j:=j) (by omega : 1 ≤ n)
  have he := Tape.dimension k l n D j
  have hs := All.use_records (A:=aim A a) (C:=C) (sync_precision A C a _)
    (by unfold aim; ring) (Tape.accurate (A+1) a).2.symm
    (by rw [hn]; exact hl) (by rw [he]; exact hd) (All.addressed hr)
  rw [hn,he] at hs
  exact hs

end FourierSchur.PulseSlot.WithBank

end
end

-- Pulse Slot Tape Answer
section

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
          physicalInteraction.{ι} K k l j L D T C dual ⌈fourierPrice b L B σ z E⌉₊ := by
  intro a T W
  have ht : A ≤ T := aim_le _ _
  obtain ⟨F,B,s,E,hF,hB,H⟩ := concrete_interaction.{ι} hσ (hA.trans_le ht) C
  obtain ⟨V,hu,hv,hc⟩ := Commands.full (A+1) W a dual flip
  refine ⟨ht,F,B,s,E,hF,hB,V,hu,hv,?_⟩
  intro L hl K D hK hd hk b z k l j hk₁ hl₁ hj hj' x
  obtain ⟨ht',hr⟩ := max_le_iff.mp hl
  have hL := interaction_ready ht'
  have ha : (power countPower:ℝ) ≤ a := le_max_right _ _
  obtain ⟨h,hh⟩ := hc k l L D j K hk₁ hl₁ hK ha (hj.trans hj') (growth_bound hd)
    hL.1 hr hL.2.1 hj'
  refine ⟨hL.1,h,hh,sync_precision A C a L,?_⟩
  obtain ⟨t,_,hw,_⟩ := h.2
  exact H L ht' K D hK hd hk k l j hk₁ hl₁ hj hj' dual _
    (commands_used (A:=A) (C:=C) (a:=a) hL.1 (hj.trans hj') hw)

end FourierSchur.PulseSlot.WithBank

end
end

-- Pulse Slot Visit Run
section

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
      D (2^p) (2*loadCost (Words k l p w) k l p w b κ τ + 2^p*V.length) := by
  intro op T D
  let f := stageLeft (k:=k) (l:=l) (w:=w) b κ τ hg dual y sample
  let G := fun j => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u
  let c := put (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) l e V
  have hc (j : Word p) : (c j).length ≤ V.length :=
    le_of_eq (put_length (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V j)
  exact all_calls.{u} f T G (Nat.le_add_right _ _) c hc
    (Playback.stepLeft (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy sample u)
    (Actual.put_trace (k:=k) (w:=w) (κ:=κ) (τ:=τ) (b:=b) l e V tv)
    (inBasisCells κ k l op) (Playback.beforeLeft k l p w b κ τ hg dual y sample)

theorem runRight (hk : k ≤ K) (hl : l ≤ K)
    (hr : 2*(2^w) ≤ b) (hb : 2 ≤ b) (h : totalWidth K (2^w) b κ τ ≤ N) (U : Circuit N)
    (e : rowWidth l (2^p) b w κ τ ≤ M) (V : Circuit M) (hf : faithful hr hb h U e V) (tv : Trace R₀ V q₀)
    (hg : ∃ j : ℕ, 2^p = 2^j) (dual : Bool) (y : PulseChoice) (hy : y.1 = true) (sample u : ℝ) :
    let op := chosen (2^w) hg dual y
    let T := guardedBlock k l op b u
    let D := fun j as v => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u (groupProduct T as v)
    Certified.{u} R₀ q₀ (inBasisCells κ k l op) (fun x => groupedPulse k l op b u x)
      D (2^p) (2*loadCost (Words k l p w) l k p w b κ τ + 2^p*V.length) := by
  intro op T D
  let f := stageRight (k:=k) (l:=l) (w:=w) b κ τ hg dual y sample
  let G := fun j => PulseCompact.Program.groupCost hr hb h U hg j dual y hk hl sample u
  let c := put (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) (p:=p) k e V
  have hc (j : Word p) : (c j).length ≤ V.length :=
    le_of_eq (put_length (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V j)
  exact all_calls.{u} f T G (Nat.le_add_right _ _) c hc
    (Playback.stepRight (w:=w) (p:=p) hk hl hr hb h U e V hf hg dual y hy sample u)
    (Actual.put_trace (k:=l) (w:=w) (κ:=κ) (τ:=τ) (b:=b) k e V tv)
    (inBasisCells κ k l op) (Playback.beforeRight k l p w b κ τ hg dual y sample)

end FourierSchur.PulseSlot.Visit.Play

end
end

-- Pulse Slot Visit Rows
section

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
      D (2^p) (bundlePrice K k l p w b κ τ U.length) := by
  intro op T D
  cases hy : y.1
  · obtain ⟨M,e,V,hV,tv,hf⟩ := row_compile (w:=w) k (2^p) hr hb h U tu
    apply (Play.runLeft.{u} (w:=w) (p:=p) hk hl hr hb h U e V hf tv hg dual y hy sample u).weaken
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hV) _).trans (le_max_left _ _)
  · obtain ⟨M,e,V,hV,tv,hf⟩ := row_compile (w:=w) l (2^p) hr hb h U tu
    apply (Play.runRight.{u} (w:=w) (p:=p) hk hl hr hb h U e V hf tv hg dual y hy sample u).weaken
    have e₁ : loadCost (Words k l p w) l k p w b κ τ =
        loadCost (Words l k p w) l k p w b κ τ := by
      let a := width (Source p w k)
      let d := width (Source p w l)
      have hw : width (Words k l p w) = width (Words l k p w) := Nat.add_comm a d
      have ht : width (Tape p w κ × Words k l p w) =
          width (Tape p w κ × Words l k p w) := congrArg (width (Tape p w κ) + ·) hw
      unfold loadCost
      rw [ht]
    rw [e₁]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hV) _).trans (le_max_right _ _)

end FourierSchur.PulseSlot.Visit.Play

end
end

-- Pulse Slot Visit Prefix
section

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
      E g (routingPrice K k l L c D b κ τ U.length) := by
  subst g r
  exact Play.dense_run.{u} (p:=bits L c D - Moments.groupBits K (bits L c D))
    (w:=Moments.groupBits K (bits L c D)) hk hl hrb hb hw U tu (chosen_count (K:=K) (L:=L) (c:=c) (D:=D) rfl) dual y sample t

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
      CoherentBound (fun i z => defect V e (f (v i z)) (f (R (v i z)))) (g*Real.exp (-(A*L))) := by
  obtain ⟨M,e,V,hV,tv,H⟩ := Play.table_run.{u} hg hr hk hl hrb hb hw U tu dual y sample s
  refine ⟨M,e,V,hV,tv,?_⟩
  intro hs A C ha I h dist x p t hd hh hk' hl' hx ht op v f R
  rw [← neg_mul]
  exact H (fun i z => v i z) (Real.exp (-A*L))
    (fun j as => ha (k:=k) (l:=l) (h:=h) dual dist x p t hd hh hk' hl' hx ht y j sample s as hk hl hs)

end FourierSchur.PulseSlot.Visit.Play

end
end

-- Digital Pulse Edge TM Trace Algorithm
section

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
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by

  obtain ⟨Z,_,_,_,F,B,s,E,hF,hB,H⟩ := Guard.actual_cells hσ hA hc
  refine ⟨F,B,s,E,hF,hB,?_⟩
  intro K k l g r p w b q L hg hrb hr hK hk hl hb hq hL hL' he hq' dual y t ht op d j f P
  have hr' : 0 < r := by rw [hr]; positivity
  obtain ⟨H₀,N,pre,T,R,hi,_,hw,_,_,hpre,hT,hsol,hctrl,hR,_,_,hcell⟩ :=
    H K g r b q L hrb hb hK hr' hq hL hL' he hq'
  let U := device K b (Guard.inletBits r d) q pre R
  have hu := Guard.port K b (Guard.child_pad hi N)
  obtain ⟨M,e,C,hV,tv,hv⟩ :=
    physical_table hg hr hk hl hrb hb hu U hcell (Guard.device_calls _ _ _ _ _ _) dual y ht (Real.exp_pos _).le
  have hcost : C.length ≤ Edge.overhead K k l p w b q d y + g*q*R.length := by
    rw [hg]
    exact hV.trans (aux_charge K k l p w b q d y (by rw [← hr]; exact hpre))
  refine ⟨N,hw,T,R,hT,hsol,hctrl,hR,M,e,C,tv,Guard.inverted tv,
    Guard.unmarked tv hcost,hcost.trans (Nat.add_le_add_left (multiplied hT hR g q) _),dagger_cost C,?_⟩
  intro I v hsum ha x z η ef er
  have hf (i : I) : ‖defect C e (x i) (z i)‖ ≤ ‖v i‖ * (g*Real.exp (-A*L)) := by
    have hs := hv (v i)
    rw [frac,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hs
    exact hs.trans_eq (total_good (k:=k) (l:=l) hrb op q j t _ (v i)
      ((promise_iff (k:=k) (l:=l) hrb op q j t (v i)).mp (ha i)))
  have hi (i : I) : ‖defect (dagger C) e (z i) (x i)‖ ≤ ‖v i‖ * (g*Real.exp (-A*L)) :=
    (reverse_defect e C (x i) (z i)).trans_le (hf i)
  exact ⟨compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖defect C e (x i) (z i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hf i⟩),
    compare_reference (v:=fun i => ‖v i‖) (D:=fun i => ‖defect (dagger C) e (z i) (x i)‖)
      (by positivity) hsum (fun i => ⟨norm_nonneg _,hi i⟩)⟩

end FourierSchur.DigitalPulse.Edge.Scanned

end
end

-- Pulse Slot Visit
section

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
    (next n xs).length = n*xs.length := by
  have h (l : List (Fin n)) :
      (l.flatMap (fun i => xs.map (fun x => (i,x)))).length = l.length*xs.length := by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,
        List.length_cons,Nat.succ_mul,add_comm]
  rw [next,h,List.length_finRange]

theorem next_mem {X : Type} (n : ℕ) (xs : List X)
    (hx : ∀ x, x ∈ xs) : ∀ z : Fin n × X, z ∈ next n xs := by
  rintro ⟨i,x⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨x,hx x,rfl⟩⟩

def order (p o N t g q : ℕ) : List (Index p o N t g q) :=
  next (p+2) (next o (next N (next t (next g (List.finRange q)))))

theorem all (p o N t g q : ℕ) (z : Index p o N t g q) :
    z ∈ order p o N t g q :=
  next_mem _ _ (next_mem _ _ (next_mem _ _ (next_mem _ _
    (next_mem _ _ (fun i => List.mem_finRange i))))) z

theorem size (p o N t g q : ℕ) :
    (order p o N t g q).length = (p+2)*(o*(N*(t*(g*q)))) := by
  simp only [order,next_length,List.length_finRange]

theorem once (p o N t g q : ℕ) : (order p o N t g q).Nodup := by
  classical
  have h : (order p o N t g q).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (all _ _ _ _ _ _ i))
  rw [← Multiset.coe_nodup,← Multiset.toFinset_card_eq_card_iff_nodup]
  change (order p o N t g q).toFinset.card = (order p o N t g q).length
  rw [h,size,Finset.card_univ]
  simp only [Index,Fintype.card_prod,Fintype.card_fin]

def calls (K L D : ℕ) (A C : ℝ) (dual : Bool) : List (Trace K L D A C dual) :=
  order _ _ _ _ _ _

theorem earlier_le (hl : 240 ≤ L) (R a : ℝ) (dual : Bool) :
    earlier L R a dual ≤ L^bill R a := by
  cases dual
  · exact Nat.one_le_pow _ _ (by omega : 0 < L)
  have h := (sequence_cost (d:=1) (y:=0) hl le_rfl rfl (by rw [abs_zero]; positivity)
    (R+1) (a+1)).1
  rw [Outer.length_eq] at h
  exact h

theorem pulses_le (hl : 240 ≤ L) : total L ≤ L^countPower := by
  rw [← PulseAddress.count L false 0]
  exact (PaddedPhysical.schedule_budget hl false 0).1

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Bounds
section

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
      PulseSlot.count A C (Moments.groupCount K (bits L countPower D)) L := by
  rw [calls,size,width,if_pos h]
  have ho := earlier_le hl (A+1+1) (growth C) dual
  have hp := pulses_le hl
  have he : L^blockDegree (growth C) (A+1+1+1+1) =
      times L (A+1+1) (growth C) * L^countPower := by
    unfold blockDegree
    rw [pow_add]
    rfl
  rw [PulseSlot.count,totalCalls,he,controlled]
  apply le_trans (b:=((timePrecision L A C+2)*(L^bill (A+1+1) (growth C)*
    (times L (A+1+1) (growth C)*(L^countPower*
      (Moments.groupCount K (bits L countPower D)*repeats L (degree countPower))))))*22*22)
  · gcongr
  exact le_of_eq (by ring)

open PulseSparseSample (envelope callRule wordExponent sparseCalls)

theorem large_enough (hl : 240 ≤ L) :
    total L ≤ envelope countPower (degree countPower) L := by
  have h := pulses_le hl
  unfold envelope
  omega

theorem sparse_length (h : K < 2^bits L countPower D) (hl : 240 ≤ L)
    (A C : ℝ) (dual : Bool) :
    (calls K L D A C dual).length * 22 * 22 * 22 ≤
      PulseSparseSample.callCount K L (timePrecision L A C) (growth C) (A+1+1) := by
  rw [calls,size,width,if_neg (not_le.mpr h),exact_repeats]
  have ho := earlier_le hl (A+1+1) (growth C) dual
  have hp := large_enough hl
  rw [PulseSparseSample.callCount,PulseSparseSample.eval_total_call,PulseSparseSample.eval_call,
      callRule,sparseCalls]
  have he : L^wordExponent (growth C) (A+1+1+1+1+1) = times L (A+1+1) (growth C) := rfl
  rw [he]
  let R := envelope countPower (degree countPower) L
  apply le_trans (b:=((timePrecision L A C+2)*(L^bill (A+1+1) (growth C)*
    (times L (A+1+1) (growth C)*(R*((R*K)*(2*L^degree countPower))))))*22*22*22)
  · unfold R
    gcongr
  unfold R
  exact le_of_eq (by ring)

def allowance (K L D : ℕ) (A C : ℝ) :=
  if 2^bits L countPower D ≤ K then
    PulseSlot.count A C (Moments.groupCount K (bits L countPower D)) L
  else PulseSparseSample.callCount K L (timePrecision L A C) (growth C) (A+1+1)

def factor (K L D : ℕ) := if 2^bits L countPower D ≤ K then 22*22 else 22*22*22

theorem charged (hl : 240 ≤ L) (K D : ℕ) (A C : ℝ) (dual : Bool) :
    (calls K L D A C dual).length * factor K L D ≤ allowance K L D A C := by
  rcases le_or_gt (2^bits L countPower D) K with h|h
  · rw [factor,allowance,if_pos h,if_pos h,← Nat.mul_assoc]
    exact dense_length h hl A C dual
  rw [factor,allowance,if_neg (not_le.mpr h),if_neg (not_le.mpr h),← Nat.mul_assoc,← Nat.mul_assoc]
  exact sparse_length h hl A C dual

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Address
section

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
    h = h' ∧ u = u' ∧ i = i' := by
  obtain ⟨ha,hb⟩ := All.unpack h u i
  rw [he,(All.unpack h' u' i').1] at ha
  rw [he,(All.unpack h' u' i').2] at hb
  have eu : u'.val = u.val := by
    have hv := congrArg (fun n => n / total (All.L x)) hb
    rwa [All.block_div _ i'.isLt,All.block_div _ i.isLt] at hv
  rw [eu] at hb
  exact ⟨Fin.ext ha.symm,Fin.ext eu.symm,Fin.ext (Nat.add_left_cancel hb).symm⟩

abbrev BankIndex (U W R a : ℝ) (dual : Bool) (x N g q : ℕ) :=
  Index (All.p U W x) (All.outer R a dual x) N (total (All.L x)) g q

def location (z : BankIndex U W R a dual x N g q) :
    Fin (All.cells U W R a dual x) × Fin N × Fin g × Fin q :=
  (All.address (A:=U) (C:=W) (R:=R) (a:=a) (dual:=dual) (x:=x)
    (Retained.printedIndex z.1) z.2.1 z.2.2.2.1, z.2.2.1, z.2.2.2.2)

theorem location_injective :
    Function.Injective (location (U:=U) (W:=W) (R:=R) (a:=a) (dual:=dual)
      (x:=x) (N:=N) (g:=g) (q:=q)) := by
  rintro ⟨h,u,n,i,y⟩ ⟨h',u',n',i',y'⟩ he
  obtain ⟨hc,he'⟩ := Prod.mk.inj he
  obtain ⟨hh,hu,hi⟩ := cell_injective hc
  obtain ⟨hn,hy⟩ := Prod.mk.inj he'
  have hv := congrArg Fin.val hh
  have hh' : h = h' := Fin.ext hv
  exact Prod.ext hh' (Prod.ext hu (Prod.ext hn (Prod.ext hi hy)))

theorem once_per_location (U W R a : ℝ) (dual : Bool) (x N g q : ℕ) :
    ((order (All.p U W x) (All.outer R a dual x) N (total (All.L x)) g q).map
      (location (U:=U) (W:=W) (R:=R) (a:=a) (dual:=dual) (x:=x))).Nodup :=
  (once _ _ _ _ _ _).map location_injective

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit TM
section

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

theorem upper_fast : Fast upper := parse_fast.snd.snd.fst
theorem places_fast (A C : ℝ) : Fast (places A C) :=
  fadd (fmul (fast_const (2*⌈A+1+(4*C+2)⌉₊)) All.L_fast) (fast_const 2)

theorem parities_fast (A C : ℝ) (dual : Bool) : Fast (parities A C dual) := by
  cases dual
  · exact fast_const 1
  exact (Outer.fast_length (A+1+1+1) (growth C+1)).comp All.L_fast

theorem rounds_fast (A C : ℝ) : Fast (rounds A C) :=
  WalkPrinter.power_fast All.L_fast (Small.const
    (countPower+4+smallPower (A+1+1+1+1+1+1+1) (growth C+1)*4))

theorem pulses_fast : Fast pulses := fast_total.comp All.L_fast

theorem branch_fast {K b t : ℕ → ℕ} (hk : Fast K) (hb : Small b) (ht : Fast t) :
    Fast (fun x => if 2^b x ≤ K x then Moments.groupCount (K x) (b x) else t x*K x) := by
  have hs : Fast (fun x => 2^b x) := WalkPrinter.power_fast (fast_const 2) hb
  have hp : Fast (fun x => decide (2^b x ≤ K x)) := nat_le.comp (hs.pair hk)
  exact A2TM.choose (p:=fun x => 2^b x ≤ K x) hp (fast_groups hk hb) (fmul ht hk)

theorem slots_fast : Fast slots := by
  have hd : Fast All.d := parse_fast.snd.snd.snd.fst
  have hr := branch_fast upper_fast (small_width All.L_fast hd) pulses_fast
  exact hr

theorem powers_fast : Fast powers := by
  unfold powers
  simp only [exact_repeats]
  exact fmul (fast_const 2) (WalkPrinter.power_fast All.L_fast (Small.const _))

theorem count_fast (A C : ℝ) (dual : Bool) : Fast (count A C dual) :=
  fmul (places_fast A C) (fmul (parities_fast A C dual)
    (fmul (rounds_fast A C) (fmul pulses_fast (fmul slots_fast powers_fast))))

theorem exact_count (A C : ℝ) (dual : Bool) (k l K D L : ℕ) (hl : 1 ≤ L) :
    count A C dual (key (k,l,K,D,L-1)) = (calls K L D A C dual).length := by
  simp only [count,places,parities,rounds,pulses,slots,powers,upper,All.L,
    All.off,All.d,parse_key,Nat.sub_add_cancel hl,calls,size]

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Ledger
section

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

theorem factor_pos (K L D : ℕ) : 1 ≤ factor K L D := by
  unfold factor
  split <;> decide

theorem length_le (hl : 240 ≤ L) (K D : ℕ) (A C : ℝ) (dual : Bool) :
    (calls K L D A C dual).length ≤ allowance K L D A C :=
  (Nat.le_mul_of_pos_right _ (factor_pos K L D)).trans (charged hl K D A C dual)

theorem certificate (hl : 240 ≤ L) {b : ℕ} {P : Polynomial ℕ} {δ ε : ℝ}
    (hw : (∑ _ : Fin (allowance K L D A C), b^2) ≤ K*P.eval L)
    (hδ : 0 ≤ δ) (he : allowance K L D A C*δ ≤ ε) (dual : Bool) :
    let v := calls K L D A C dual
    v.Nodup ∧ (∀ z, z ∈ v) ∧
    (v.map (fun _ => factor K L D*b^2)).sum ≤ K*P.eval L ∧
    (v.map (fun _ => (factor K L D:ℝ)*δ)).sum ≤ ε := by
  intro v
  refine ⟨once _ _ _ _ _ _,all _ _ _ _ _ _,?_,?_⟩
  · rw [List.map_const',List.sum_replicate,smul_eq_mul,← mul_assoc]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hw
    exact (Nat.mul_le_mul_right _ (charged hl K D A C dual)).trans hw
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (charged hl K D A C dual)) hδ).trans he

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Flat
section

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
    (next n xs)[i.val*xs.length + k]? = some (i,x) := by
  let f : ℕ → Fin n := fun j => ⟨j%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have hr : List.finRange n = (List.range n).map f := by
    apply List.ext_getElem
    · simp
    intro j hj hj'
    simp only [List.length_finRange] at hj
    apply Fin.ext
    simp [f,Nat.mod_eq_of_lt hj]
  have he : f i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [next,hr,List.flatMap_map]
  have hn : i.val * xs.length + k < n * xs.length := Bank.All.block_lt i.isLt hk
  rw [row_at (fun a => xs.map (fun x => (f a,x))) (fun _ => List.length_map _) hn,Bank.All.block_div _ hk,
    Nat.mul_add_mod_of_lt hk,he,List.getElem?_map,hx]
  rfl

def position (z : Index p o N t g q) :=
  z.1.val * (o*(N*(t*(g*q)))) + (z.2.1.val * (N*(t*(g*q))) +
    (z.2.2.1.val * (t*(g*q)) + (z.2.2.2.1.val * (g*q) +
      (z.2.2.2.2.1.val*q + z.2.2.2.2.2.val))))

theorem position_lt (z : Index p o N t g q) :
    position z < (p+2)*(o*(N*(t*(g*q)))) :=
  Bank.All.block_lt z.1.isLt (Bank.All.block_lt z.2.1.isLt
    (Bank.All.block_lt z.2.2.1.isLt (Bank.All.block_lt z.2.2.2.1.isLt
      (Bank.All.block_lt z.2.2.2.2.1.isLt z.2.2.2.2.2.isLt))))

theorem next_read {X : Type} (xs : List X) (i : Fin n) {x : X}
    (hx : xs[k]? = some x) :
    (next n xs)[i.val*xs.length + k]? = some (i,x) :=
  next_at xs i (List.getElem?_eq_some_iff.mp hx).choose hx

theorem read (z : Index p o N t g q) : (order p o N t g q)[position z]? = some z := by
  rcases z with ⟨d,u,w,h,r,v⟩
  have hv : (List.finRange q)[v.val]? = some v := by simp [v.isLt]
  have he := next_read _ d (next_read _ u (next_read _ w (next_read _ h (next_read _ r hv))))
  simp only [next_length,List.length_finRange] at he
  exact he

theorem distinct : Function.Injective (position (p:=p) (o:=o) (N:=N) (t:=t) (g:=g) (q:=q)) := by
  intro x y h
  have he := read x
  rw [h,read] at he
  exact (Option.some.inj he).symm

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Charge
section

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
    billed.{ι} K k l j L D A C dual ⌈P⌉₊ := by
  obtain ⟨hd,hs⟩ := max_le_iff.mp ht
  unfold billed
  intro p b m
  unfold m allowance
  rcases le_or_gt (2^bits L countPower D) K with h|h
  · rw [if_pos h]
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := WithBank.retained_from_tensor.{ι}
      (r:=interactionGroup K L D) (g:=Moments.groupCount K (bits L countPower D)) rfl rfl hA hd h hD hK' hu hk hl hj hj' dual hsup
    exact ⟨M,hw,V,hv,raise_dense hv₁ hv₂ hv₃ hv₄⟩
  · rw [if_neg (not_le.mpr h)]
    have hr : interactionGroup K L D = 1 := Moments.sparse_group_size h.le
    rw [hr] at hu
    obtain ⟨M,hw,V,hv,hv₁,hv₂,hv₃,hv₄⟩ := WithBank.retained_small.{ι} hA hs h hK hD hK' hu hk hl hj hj' dual hsup
    unfold b interactionBlock
    rw [hr]
    exact ⟨M,hw,V,hv,raise_sparse hv₁ hv₂ hv₃ hv₄⟩

theorem interaction_from_fourier (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ B : ℝ, ∃ E : ℕ, 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        ∀ z : ℝ, fourierAt b L (growth C) (innerGoal A) z →
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        billed.{ι} K k l j L D A C dual
          ⌈fourierPrice b L B σ z E⌉₊ := by
  have ha : (power countPower:ℝ) ≤ growth C := le_max_right _ _
  have hp : 0 < innerGoal A := by unfold innerGoal; linarith
  obtain ⟨B,E,hB,H⟩ := tensor_from_fourier hσ ha hp
  refine ⟨B,E,hB,?_⟩
  intro L ht K D hk hD hK b z hz k l j h₁ h₂ hj hj' dual f hf
  let r := interactionGroup K L D
  let _ : NeZero r := ⟨by unfold r interactionGroup Moments.groupSize; positivity⟩
  have h := H K (Moments.groupCount K (bits L countPower D)) r D L rfl rfl
    (interaction_ready ht) (growth_bound hD) z hz
  exact tensor_interaction.{ι} hA ht hk hD hK h h₁ h₂ hj hj' dual hf

theorem concrete_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
      ∀ L ≥ allSizes A C, ∀ K D : ℕ, 0 < K →
        (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
        let b := interactionBlock K L D
        let z := directFourier b L (growth C) (innerGoal A) F s
        ∀ (k l j : ℕ), k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
        ∀ (dual : Bool) (f : TapeData), Supplies L D A C (growth C) dual f →
        billed.{ι} K k l j L D A C dual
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

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Unroll
section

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
    decode o N t g q (position z) = fields z := by
  rcases z with ⟨d,u,w,h,r,v⟩
  have h₁ := block_lt r.isLt v.isLt
  have h₂ := block_lt h.isLt h₁
  have h₃ := block_lt w.isLt h₂
  have h₄ := block_lt u.isLt h₃
  simp only [decode,position,fields,block_div _ h₄,Nat.mul_add_mod_of_lt h₄,
    block_div _ h₃,Nat.mul_add_mod_of_lt h₃,block_div _ h₂,Nat.mul_add_mod_of_lt h₂,
    block_div _ h₁,Nat.mul_add_mod_of_lt h₁,block_div _ v.isLt,Nat.mul_add_mod_of_lt v.isLt]

theorem get_position (z : Index p o N t g q) (hk : (order p o N t g q)[k]? = some z) :
    k = position z := by
  have h : position z < (order p o N t g q).length := by rw [size]; exact position_lt z
  exact ((List.getElem?_inj h (once _ _ _ _ _ _)).mp ((read z).trans hk.symm)).symm

theorem decode_at (hk : k < (order p o N t g q).length) :
    decode o N t g q k = fields ((order p o N t g q)[k]) := by
  have he := get_position _ (List.getElem?_eq_getElem hk)
  exact (congrArg (decode o N t g q) he).trans (decode_position _)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Read TM
section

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
    Fast (fun x => decode (o x) (N x) (t x) (g x) (q x) (k x)) := by
  have hgq := fmul hg hq
  have ht' := fmul ht hgq
  have hn := fmul hN ht'
  have hs := fmul ho hn
  have h₁ := fmod hk hs
  have h₂ := fmod h₁ hn
  have h₃ := fmod h₂ ht'
  have h₄ := fmod h₃ hgq
  exact (fdiv hk hs).pair ((fdiv h₁ hn).pair ((fdiv h₂ ht').pair
    ((fdiv h₃ hgq).pair ((fdiv h₄ hq).pair (fmod h₄ hq)))))

def expand (A C : ℝ) (dual : Bool) (z : ℕ) :=
  let x := z.unpair.1
  decode (parities A C dual x) (rounds A C x) (pulses x) (slots x) (powers x) z.unpair.2

theorem expand_fast (A C : ℝ) (dual : Bool) : Fast (expand A C dual) :=
  decode_fast ((parities_fast A C dual).comp TMPair.unpair.fst)
    ((rounds_fast A C).comp TMPair.unpair.fst) (pulses_fast.comp TMPair.unpair.fst)
    (slots_fast.comp TMPair.unpair.fst) (powers_fast.comp TMPair.unpair.fst) TMPair.unpair.snd

def cell (o t : ℕ) (a : Address) := a.1*(o*t) + (a.2.1*t + a.2.2.2.1)

def source (A C : ℝ) (dual : Bool) (z : ℕ) :=
  cell (parities A C dual z.unpair.1) (pulses z.unpair.1) (expand A C dual z)

theorem source_fast (A C : ℝ) (dual : Bool) : Fast (source A C dual) := by
  have ho := (parities_fast A C dual).comp TMPair.unpair.fst
  have ht := pulses_fast.comp TMPair.unpair.fst
  have h := expand_fast A C dual
  exact fadd (fmul h.fst (fmul ho ht)) (fadd (fmul h.snd.fst ht) h.snd.snd.snd.fst)

theorem cell_exact {U W R a : ℝ} {N g q : ℕ} (z : BankIndex U W R a dual x N g q) :
    cell (All.outer R a dual x) (total (All.L x)) (fields z) = (location z).1.val := by
  simp only [cell,fields,location,All.address,All.stride_eq,Retained.printedIndex,Fin.val_castSucc]

theorem expand_at {k l K D L : ℕ} (hl : 1 ≤ L) (hj : j < (calls K L D A C dual).length) :
    expand A C dual (Nat.pair (key (k,l,K,D,L-1)) j) =
      fields ((calls K L D A C dual)[j]) := by
  simp only [expand,Nat.unpair_pair,parities,rounds,pulses,slots,powers,upper,All.L,
    All.off,All.d,parse_key,Nat.sub_add_cancel hl]
  exact decode_at hj

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Route
section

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
    Generation.Uniform parameters (fun z => W z.unpair.1) (indexed (arrange A C dual D)) := by
  let f := fun z : ℕ => Nat.pair z.unpair.1 (source A C dual z)
  have hf : Fast f := pair_nat TMPair.unpair.fst (source_fast A C dual)
  refine change_width (uniform_reindex h hf) ?_ ?_
  · intro i
    simp only [f,Nat.unpair_pair]
  intro i
  have hd {u v : ℕ × ℕ} (he : u = v) : HEq (D u.1 u.2) (D v.1 v.2) := by
    subst v
    rfl
  simp only [indexed,arrange,Nat.pair_unpair]
  exact hd (u:=(f i).unpair) (v:=(i.unpair.1,source A C dual i)) (Nat.unpair_pair _ _)

abbrev Items (A C : ℝ) (dual : Bool) (x : ℕ) :=
  BankIndex A C (A+1+1) (growth C) dual x (rounds A C x) (slots x) (powers x)

def program (A C : ℝ) (dual : Bool) (x : ℕ) : List (Items A C dual x) :=
  order _ _ _ _ _ _

theorem program_length (A C : ℝ) (dual : Bool) (x : ℕ) :
    (program A C dual x).length = count A C dual x := by
  rw [program,size]
  rfl

theorem lookup_at (z : Items A C dual x) :
    source A C dual (Nat.pair x (position z)) = (location z).1.val := by
  have he : expand A C dual (Nat.pair x (position z)) = fields z := by
    simp only [expand,Nat.unpair_pair]
    exact decode_position z
  rw [source,he,Nat.unpair_pair]
  exact cell_exact z

theorem exact_row (D : ∀ x, ℕ → Circuit (W x)) (z : Items A C dual x) :
    arrange A C dual D x (position z) = D x (location z).1.val := by
  rw [arrange,lookup_at z]

theorem at_ordinal (D : ∀ x, ℕ → Circuit (W x)) {i : ℕ}
    (hi : i < (program A C dual x).length) :
    arrange A C dual D x i = D x (location ((program A C dual x)[i])).1.val := by
  have he := get_position _ (List.getElem?_eq_getElem hi)
  exact (congrArg (arrange A C dual D x) he).trans (exact_row D _)

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Print
section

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

theorem extent_fast (A C : ℝ) (dual : Bool) : Fast (extent A C dual) := by
  have hc := count_fast A C dual
  unfold extent
  simp only [max_def]
  exact A2TM.choose (nat_le.comp ((fast_const 1).pair hc)) hc (fast_const 1)

theorem extent_eq (A C : ℝ) (dual : Bool) (hx : 0 < upper x) :
    extent A C dual x = (program A C dual x).length := by
  rw [extent,program_length]
  have hl : 0 < All.L x := Nat.succ_pos _
  have hp : 0 < pulses x := Bank.total_pos hl
  have ho : 0 < parities A C dual x := by
    cases dual
    · exact Nat.zero_lt_one
    have h := Bank.Contraction.outer_pos (A+1+1) (growth C) (All.row x 0)
    rw [Bank.Contraction.outerCount,All.row_level] at h
    exact h
  have hn : 0 < rounds A C x := pow_pos hl _
  have hg : 0 < slots x := by
    unfold slots width
    split
    · unfold Moments.groupCount
      positivity
    exact Nat.mul_pos hp hx
  have hq : 0 < powers x := by
    rw [powers,PulseGrid.exact_repeats]
    exact Nat.mul_pos (by decide) (pow_pos hl _)
  exact max_eq_right (Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos ho (Nat.mul_pos hn (Nat.mul_pos hp (Nat.mul_pos hg hq)))))

def space (A C B a : ℝ) (dual : Bool) (x : ℕ) := extent A C dual x * (All.ticks B a x+2)

def print (A C : ℝ) (dual : Bool) (D : All.clocks B a) :
    ∀ x, Circuit (space A C B a dual x) :=
  Bank.circuit (W:=fun x => All.ticks B a x+2) (extent A C dual) (arrange A C dual D)

theorem uniform_print {D : All.clocks B a}
    (hu : Generation.Uniform parameters (fun z => All.ticks B a z.unpair.1+2) (indexed D))
    (hl : ∀ x i, 1 ≤ (D x i).length) (A C : ℝ) (dual : Bool) :
    Generation.Uniform parameters _ (print A C dual D) ∧
    Generation.Uniform parameters _ (fun x => dagger (print A C dual D x)) := by
  have ht : Fast (All.ticks B a) := GridPrinter.fmul (fast_const _) All.L_fast
  have hh := Bank.uniform (D:=arrange A C dual D)
    (fun x => show 0 < extent A C dual x from Nat.zero_lt_one.trans_le (le_max_left 1 (count A C dual x)))
    (extent_fast A C dual) (fadd ht (fast_const 2)) (uniform_arrange (D:=D) (W:=fun x => All.ticks B a x+2) hu A C dual)
    (fun x i => hl x (source A C dual (Nat.pair x i.val)))
  exact ⟨hh,TMAdjoint.uniform_dagger hh⟩

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Emit
section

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
      run (dagger (bank Q)) (loaded n m s) = Bank.blank n m := by
  have hh : (bank Q).length ≤ n * (2*(m+2)) :=
    (length_bank Q (l:=m+2) (fun i => by rw [he]; exact Clock.length _)).2
  have hw : run (bank Q) (Bank.blank n m) = loaded n m s := by
    rw [Bank.blank,run_bank,loaded]
    apply congrArg (state (rows n (m+2)))
    funext i
    rw [he]
    exact (Clock.prepare _).1
  refine ⟨?_,hw,by rw [run_dagger,← hw,LinearIsometryEquiv.symm_apply_apply]⟩
  rw [dagger_cost]
  rw [Nat.mul_left_comm] at hh
  omega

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
    PerVisit A C dual D x hx s := by
  let m := All.ticks B (growth C) x
  let n := extent A C dual x
  let E : Fin n → Circuit (m+2) := fun i => arrange A C dual D x i.val
  have he (i : Fin n) : E i =
      Clock.circuit (BitCircuit.code (clockWord m (expandTape hx s i))) := by
    have hi : i.val < (program A C dual x).length := by
      rw [← extent_eq A C dual hx]
      exact i.isLt
    unfold E
    rw [at_ordinal (W:=fun x => All.ticks B (growth C) x+2) D hi]
    exact (hs.1 _).2.2.2
  exact ⟨he,prepared_rows E (expandTape hx s) he⟩

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Uniform
section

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
          Supplies (All.L x) (All.d x) U C a dual (All.readTape s) := by
  intro a B U
  obtain ⟨D,hu,hv,hl,h⟩ := All.literal U C (U+1+1) B a dual
  have hr := uniform_print (D:=D) hu hl U C dual
  have ht : Fast (All.ticks B a) := GridPrinter.fmul (fast_const _) All.L_fast
  have hw := Bank.uniform (D:=D) (All.cells_pos U C (U+1+1) a dual)
    (All.cells_fast U C (U+1+1) a dual) (fadd ht (fast_const 2)) hu (fun x i => hl x i.val)
  refine ⟨D,⟨⟨hu,hv,hw,TMAdjoint.uniform_dagger hw⟩,hr⟩,?_⟩
  intro x hL hd hx
  choose s hs using fun i : Fin (All.cells U C (U+1+1) a dual x) => h x hL hd i.val
  have hc := All.copies hL hd hs
  exact ⟨s,hc,per_visit hx hc,All.supplies (sync_depth A a) hL hd hc.2.1⟩

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Cost
section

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
    (extra P u).eval z = P.eval z * 4 * (u*z+2) := by
  simp only [extra,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]

theorem extra_le {P : Polynomial ℕ} {p r : ℕ} (hp : p ≤ 4 * (m*(r*L+2))) (hm : m ≤ K*P.eval L) :
    p ≤ K*(extra P r).eval L := by
  rw [extra_eval]
  exact hp.trans ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hm)).trans_eq (by ring))

theorem from_weight {R : ℕ} (hb : 1 ≤ b)
    (hw : (∑ _ : Fin m, b^2) ≤ R) : m ≤ R := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hw
  exact (Nat.le_mul_of_pos_right _ (pow_pos hb _)).trans hw

theorem block_pos (hL : 240 ≤ L) (K D : ℕ) : 1 ≤ interactionBlock K L D := by
  have h : 0 < L := by omega
  have hr : 0 < interactionGroup K L D := by
    unfold interactionGroup Moments.groupSize
    positivity
  unfold interactionBlock HaarTail.capacity
  exact Nat.succ_le_of_lt (by positivity)

theorem extent_le (hL : 240 ≤ All.L x) (hx : 0 < upper x) (A C : ℝ) (dual : Bool) :
    extent A C dual x ≤ allowance (upper x) (All.L x) (All.d x) A C := by
  rw [extent_eq A C dual hx]
  exact length_le hL _ _ _ _ _

theorem cost {P : Polynomial ℕ} {Q : All.clocks B (growth C)} {s : TapeValues A C dual x}
    (hL : 240 ≤ All.L x) (hx : 0 < upper x)
    (hs : PerVisit A C dual Q x hx s)
    (hw : (∑ _ : Fin (allowance (upper x) (All.L x) (All.d x) A C),
      interactionBlock (upper x) (All.L x) (All.d x)^2) ≤
        upper x * P.eval (All.L x)) :
    let V := print A C dual Q x
    V.length + (dagger V).length ≤ upper x * (extra P (slope B (growth C))).eval (All.L x) := by
  intro V
  have he := (extent_le hL hx A C dual).trans (from_weight (block_pos hL _ _) hw)
  exact extra_le (r:=slope B (growth C)) hs.2.1 he

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Closed
section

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
      Ledger (upper x) (All.L x) (All.d x) A C dual := by
  obtain ⟨M,hw,V,hv,_,hm,_,he⟩ := hb
  unfold clockBudget Ledger
  exact ⟨cost (P:=(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1))) hL hx hs hm,
    certificate (A:=A) (C:=C) (K:=upper x) (D:=All.d x) (P:=(weightPoly A C + PulseSparseSample.weightBudget (growth C) (A+1+1)))
      (δ:=Real.exp (-max (callExponent A C (weightPoly A C)) (callExponent A C (PulseSparseSample.weightBudget (growth C) (A+1+1)))*All.L x))
      hL hm (Real.exp_pos _).le he dual⟩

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
               billed.{ι} K k l j L D T C dual ⌈fourierPrice b L G σ z E⌉₊ := by
  intro a B T
  have ht : A ≤ T := aim_le A a
  obtain ⟨Q,hu,hq⟩ := generated A C dual
  obtain ⟨F,G,s,E,hF,hG,H⟩ := Visit.concrete_interaction.{ι} hσ (hA.trans_le ht) C
  refine ⟨ht,Q,hu,F,G,s,E,hF,hG,?_⟩
  intro x L D K b z V hl hx hd hD hK
  have hL := (interaction_ready hl).1
  obtain ⟨t,hc,hv,hs⟩ := hq x hL hd hx
  have hw (k l j : ℕ) (hk : k ≤ K) (hl' : l ≤ K) (hj : 1 ≤ j) (hj' : j ≤ D) :=
    H L hl K D hx hD hK k l j hk hl' hj hj' dual _ hs
  obtain ⟨hp,hr⟩ := settle hL hx hv (hw 0 0 1 (Nat.zero_le _) (Nat.zero_le _) le_rfl hd)
  exact ⟨t,hc,hv,hs,hp,hr,hw⟩

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Tiles
section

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

theorem block_price (h : Block T U d) : U.length ≤ 22^d*T.length := by
  induction h with
  | base => simp
  | embed e _ ih => rwa [place_length]
  | rename e _ ih => rwa [relabel_length]
  | guard _ _ hc ih =>
    rw [pow_succ',mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left 22 ih)

theorem total_price (h : Tiles T d U k u) :
    U.length ≤ u+k*(22^d*T.length) := by
  induction h with
  | plain => simp
  | one h => simpa only [one_mul,zero_add] using block_price h
  | append _ _ ih hj =>
    rw [append_cost,add_mul]
    omega

theorem embed_tiles (h : Tiles T d U k u) (e : Layout N m a) :
    Tiles T d (place e U) k u := by
  induction h generalizing N a with
  | plain U => rw [← place_length e U]; exact .plain _
  | one h => exact .one (.embed e h)
  | append _ _ ih hj =>
    simp only [place,List.map_append]
    exact .append (ih e) (hj e)

theorem rename_tiles (h : Tiles T d U k u) (e : Fin m ≃ Fin N) :
    Tiles T d (relabel e U) k u := by
  induction h generalizing N with
  | plain U => rw [← relabel_length e U]; exact .plain _
  | one h => exact .one (.rename e h)
  | append _ _ ih hj =>
    simp only [relabel,List.map_append]
    exact .append (ih e) (hj e)

theorem of_trace (h : DigitalPulse.Edge.Guard.Trace T U k) :
    ∃ u, Tiles T 0 U k u ∧ U.length = u+k*T.length := by
  induction h with
  | empty => exact ⟨0,.plain [],by simp⟩
  | elementary g => exact ⟨1,.plain [g],by simp⟩
  | call => exact ⟨0,.one .base,by simp⟩
  | join _ _ hi hj =>
    obtain ⟨u,hu,he⟩ := hi
    obtain ⟨v,hv,hf⟩ := hj
    refine ⟨u+v,.append hu hv,?_⟩
    rw [append_cost,add_mul,he,hf]
    omega
  | atWires e _ hi =>
    obtain ⟨u,hu,he⟩ := hi
    exact ⟨u,embed_tiles hu e,by rw [place_length,he]⟩
  | permute e _ hi =>
    obtain ⟨u,hu,he⟩ := hi
    exact ⟨u,rename_tiles hu e,by rw [relabel_length,he]⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Guard
section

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
    Controls (U ++ V) (C ++ D) b := by
  intro ψ t
  rw [run_append,g,h,run_append]
  split <;> rfl

theorem controlled_tiles (h : Tiles T d U k u) (flag : Bool) :
    ∃ C : Circuit (m+1), Controls U C flag ∧ C.length ≤ 22*U.length ∧
      ∃ v ≤ 22*u, Tiles T (d+1) C k v := by
  induction h with
  | plain U =>
    obtain ⟨C,hC,h⟩ := controlled_circuit U flag
    exact ⟨C,h,hC,C.length,hC,.plain _⟩
  | @one U h =>
    obtain ⟨C,hC,hc⟩ := controlled_circuit U flag
    exact ⟨C,hc,hC,0,le_rfl,.one (.guard h hc hC)⟩
  | append _ _ ih hj =>
    obtain ⟨C,hc,hC,u,hu,h₁⟩ := ih
    obtain ⟨D,hd,hD,v,hv,h₂⟩ := hj
    refine ⟨C++D,joined hc hd,?_,u+v,?_,.append h₁ h₂⟩
    · rw [append_cost,append_cost,Nat.mul_add]
      exact Nat.add_le_add hC hD
    rw [Nat.mul_add]
    exact Nat.add_le_add hu hv

theorem digit (i : Fin p) (h : Tiles T d U k u) :
    ∃ D : Circuit (p+m), D.length ≤ 22*U.length ∧ (∃ v ≤ 22*u, Tiles T (d+1) D k v) ∧
      ∀ ψ t, split (front p m) (run D ψ) t =
        run (tick U (t i)) (split (front p m) ψ t) := by
  obtain ⟨C,hc,hC,v,hv,hs⟩ := controlled_tiles h true
  let L := front p m
  refine ⟨place (promote L (bitLayout i)) C,(place_length _ _).trans_le hC,
    ⟨v,hv,embed_tiles hs _⟩,?_⟩
  intro ψ t
  rw [promote_control L (bitLayout i) (run U) true C hc,bitLayout_index]
  cases t i <;> rfl

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Guard List
section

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
    budget T d (extendCircuit e U) k u := by
  obtain ⟨v,hv,h⟩ := h
  exact ⟨v,hv,embed_tiles h _⟩

theorem budget.join {q v : ℕ} (h : budget T d U k u) (g : budget T d V q v) :
    budget T d (U ++ V) (k+q) (u+v) := by
  obtain ⟨i,hi,he⟩ := h
  obtain ⟨j,hj,hf⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,.append he hf⟩

theorem list (V : Fin p → Circuit m) (q : Fin p → ℕ)
    (h : ∀ i, budget T d (V i) (q i) u) (is : List (Fin p)) :
    ∃ C : Circuit (p+m),
      budget T (d+1) C (is.map q).sum (is.length*(22*u)) ∧
      ∀ ψ t, split (front p m) (run C ψ) t =
        run (selected V t is) (split (front p m) ψ t) := by
  induction is with
  | nil => exact ⟨[],⟨0,Nat.zero_le _,.plain []⟩,fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨v,hv,hs⟩ := h i
    obtain ⟨D,_,⟨w,hw,ht⟩,hd⟩ := digit i hs
    have hD : budget T (d+1) D (q i) (22*u) :=
      ⟨w,hw.trans (Nat.mul_le_mul_left 22 hv),ht⟩
    refine ⟨D++C,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ (22*u),List.map_cons,List.sum_cons]
      exact hD.join hC
    intro ψ t
    rw [run_append,hc,hd,selected_cons,run_append]

theorem uniform_count (V : Fin p → Circuit m)
    (h : ∀ i, budget T d (V i) k u) :
    ∃ C : Circuit (p+m), budget T (d+1) C (p*k) (p*(22*u)) ∧
      ∀ ψ t, split (front p m) (run C ψ) t =
        run (selected V t (List.finRange p)) (split (front p m) ψ t) := by
  simpa only [List.length_finRange,List.map_const',List.sum_replicate,smul_eq_mul]
    using list V (fun _ => k) h (List.finRange p)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Lift
section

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
    Controls (dagger U) (dagger C) b := by
  intro ψ t
  have he := h (run (dagger C) ψ) t
  rw [run_dagger,LinearIsometryEquiv.apply_symm_apply] at he
  rw [run_dagger,run_dagger,he]
  split
  · rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem dagger_embed {N a : ℕ} (e : Layout N m a) (U : Circuit m) :
    dagger (place e U) = place e (dagger U) := by
  simp only [dagger,place,← List.map_reverse,List.map_map]
  rfl

theorem dagger_rename {N : ℕ} (e : Fin m ≃ Fin N) (U : Circuit m) :
    dagger (relabel e U) = relabel e (dagger U) := by
  simp only [dagger,relabel,← List.map_reverse,List.map_map]
  rfl

theorem block_dagger (h : Block T U d) : Block (dagger T) (dagger U) d := by
  induction h with
  | base => exact .base
  | embed e h ih => rw [dagger_embed]; exact .embed e ih
  | rename e h ih => rw [dagger_rename]; exact .rename e ih
  | guard _ he hl ih =>
    exact .guard ih (dagger_control he) (by rwa [dagger_cost,dagger_cost])

theorem tiles_dagger (h : Tiles T d U k u) :
    Tiles (dagger T) d (dagger U) k u := by
  induction h with
  | plain W => rw [← dagger_cost W]; exact .plain _
  | one h => exact .one (block_dagger h)
  | append _ _ hi hj =>
    have h' := Tiles.append hj hi
    unfold dagger at *
    rw [List.reverse_append,List.map_append]
    convert h' using 1 <;> omega

theorem lift_trace {R : Circuit N} (hr : Block T R d) (h : Guard.Trace R U k) :
    ∃ u, Tiles T d U k u ∧ U.length = u+k*R.length := by
  induction h with
  | empty => exact ⟨0,.plain [],by simp⟩
  | elementary g => exact ⟨1,.plain [g],by simp⟩
  | call => exact ⟨0,.one hr,by simp⟩
  | join _ _ hi hj =>
    obtain ⟨u,hu,he⟩ := hi
    obtain ⟨v,hv,hf⟩ := hj
    refine ⟨u+v,.append hu hv,?_⟩
    rw [append_cost,add_mul,he,hf]
    omega
  | atWires e _ hi =>
    obtain ⟨u,hu,he⟩ := hi
    exact ⟨u,embed_tiles hu e,by rw [place_length,he]⟩
  | permute e _ hi =>
    obtain ⟨u,hu,he⟩ := hi
    exact ⟨u,rename_tiles hu e,by rw [relabel_length,he]⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Digit
section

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
      budget R a (V i) q B ∧ ∀ v, ‖defect (V i) hw (f v) (f (T (w i) v))‖ ≤ ‖v‖*δ := by
  choose M hw V hV using h
  let N := max n (Finset.univ.sup M)
  have hn : n ≤ N := le_max_left ..
  have hi (i : Fin p) : M i ≤ N :=
    (Finset.le_sup (f:=M) (Finset.mem_univ i)).trans (le_max_right ..)
  refine ⟨N,hn,fun i => extendCircuit (hi i) (V i),fun i => ⟨?_,?_⟩⟩
  · exact Visit.extend (hV i).1 _
  · intro v
    exact (extend_defect (hw i) (hi i) (V i) _ _).trans_le ((hV i).2 v)

theorem printed_digits (p : ℕ) (f : E → Space n) (T : ℝ → E → E)
    (h₀ : ∀ v, T 0 v = v) (hadd : ∀ s t v, T (s+t) v = T s (T t v))
    (hn : ∀ s v, ‖T s v‖ = ‖v‖) (hδ : 0 ≤ δ)
    (h : ∀ i : Fin (p+2), ∃ M, ∃ hw : n ≤ M, ∃ V : Circuit M,
      budget R a V q B ∧ ∀ v, ‖defect V hw (f v) (f (T (weight p i) v))‖ ≤ ‖v‖*δ) :
    ∃ M, ∃ hw : n ≤ M, ∃ C : Circuit (p+2+M), budget R (a+1) C ((p+2)*q) ((p+2)*(22*B)) ∧
      ∀ (u : Bits (p+2)) (v : E) (ψ : Space (p+2+M)),
      split (front (p+2) M) ψ u = ReachPad hw (f v) →
      ‖split (front (p+2) M) (run C ψ) u - ReachPad hw (f (T (value p u) v))‖ ≤
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by
  obtain ⟨M,hw,V,hV⟩ := common_width (weight p) f T h
  obtain ⟨C,hC,hc⟩ := uniform_count V (fun i => (hV i).1)
  refine ⟨M,hw,C,hC,?_⟩
  intro u v ψ hψ
  have he := selected_error (weight p) T h₀ hadd hn f hw V hδ (fun i => (hV i).2)
    u (List.finRange (p+2)) v
  have hu : angle (weight p) u (List.finRange (p+2)) = value p u := (Fin.sum_univ_def _).symm
  rw [List.length_finRange,hu] at he
  rw [hc,hψ]
  exact he

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Retained
section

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
        ‖v‖ * (((p+2:ℕ):ℝ)*δ) := by
  refine Visit.printed_digits p data (fun t v => evolution k l j d dual t v) (evolution_zero dual)
    (evolution_add dual) (evolution_norm dual) hδ ?_
  intro i
  obtain ⟨M,hw,V,hV,hv⟩ := h i
  exact ⟨M,hw,V,hV,arbitrary_norm dual (weight p i) V hw hv⟩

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

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Serial
section

/-! Serial composition preserves exact counts of embedded calls even when
the two circuits are allocated different numbers of clean wires. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model PulseGrid PulseCompact OriginalAlphabet.VacuumGrid
variable {m n N B s d q : ℕ} {δ : ℝ} {Z : Circuit s}
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : J → Module.End ℂ E}

theorem ordinary (Z : Circuit s) (d : ℕ) (C : Circuit n) : budget Z d C 0 C.length :=
  ⟨_,le_rfl,.plain _⟩

theorem budget.mono {C : Circuit n} {b : ℕ} (h : budget Z d C q b) (hb : b ≤ B) :
    budget Z d C q B := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,hi.trans hb,h⟩

theorem wrapped {C : Circuit n} {U : Circuit N} {b : ℕ} (h : n ≤ N)
    (hC : C.length ≤ b) (hU : budget Z d U q B) :
    budget Z d (surround h C U) q (2*b+B) := by
  have ha := ((ordinary Z d (extendCircuit h C)).join hU).join
    (ordinary Z d (dagger (extendCircuit h C)))
  rw [Nat.zero_add, Nat.add_zero, dagger_cost, extend_length] at ha
  exact ha.mono (by omega)

theorem serial (T : Duhamel.Flow X) (R : E → Prop) (f : E → Space n)
    (hR : ∀ i t v, R v → R (T.P i t v))
    (p : FourierSchur.Pulse.Word J)
    (hp : ∀ a ∈ p, ∃ N, ∃ h : n ≤ N, ∃ U : Circuit N, budget Z d U q B ∧
      ∀ v, R v → ‖defect U h (f v) (f (T.P a.1 a.2 v))‖ ≤ δ) :
    ∃ N, ∃ h : n ≤ N, ∃ U : Circuit N, budget Z d U (p.length*q) (p.length*B) ∧
      ∀ v, R v → ‖defect U h (f v) (f (Duhamel.evolve T p 1 v))‖ ≤ p.length * δ := by
  induction p with
  | nil =>
    refine ⟨n,le_refl _,[],by simpa using (ordinary Z d ([] : Circuit n)),fun v _ => ?_⟩
    simp [defect,Model.run,Duhamel.evolve]
  | cons a p ih =>
    obtain ⟨m,h,C,hC,hc⟩ := hp a (List.mem_cons_self ..)
    obtain ⟨N,j,D,hD,hd⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    refine ⟨max m N,h.trans (le_max_left _ _),
      extendCircuit (le_max_left m N) C ++ extendCircuit (le_max_right m N) D,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.add_comm (p.length*q) q,
        Nat.add_comm (p.length*B) B]
      exact (Visit.extend hC _).join (Visit.extend hD _)
    intro v hv
    obtain ⟨i,t⟩ := a
    rw [Duhamel.evolve,Module.End.mul_apply,mul_one,List.length_cons,Nat.cast_succ,
      add_mul,one_mul,add_comm]
    exact (serial_bound C D h j _ (f (T.P i t v)) _).trans
      (add_le_add (hc v hv) (hd _ (hR i t v hv)))

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Meter
section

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
    budget Z a₀ (PulseRoutePlace.relabel e U) q B := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,rename_tiles he _⟩

theorem budget.embedded {U : Circuit m} (h : budget Z a₀ U q B) (e : Layout N m w) :
    budget Z a₀ (Control.place e U) q B := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,embed_tiles he _⟩

theorem decoded (e : g*r = 2^bits L countPower d) (a : ℝ) (dual : Bool)
    (h : gridBits g r κ + pairBits k l g r ≤ N) {U : Circuit N} (hU : budget Z a₀ U q B) :
    budget Z a₀ (VacuumGrid.decode e a dual h U) q (2*walkPrice k l L d a + B) := by
  unfold VacuumGrid.decode combine orderCircuit
  exact wrapped _ (opening_length _ _ _ _ _ _).le ((hU.embedded _).rename _)

theorem unpad {j : ℕ} (e : g = 2^b) (h : j ≤ g) (hw : dataSize k l b ≤ m)
    {V : Circuit m} (hV : budget Z a₀ V q B) :
    budget Z a₀ (unpadCircuit e h hw V) q B := hV.rename _

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Relay
section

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
    Relay T d 0 x y B δ := by
  obtain ⟨N,hx,hy,c,hc,he⟩ := h
  exact ⟨N,hx,hy,c,_,.plain c,hc,he⟩

theorem Relay.trans (h : Relay T d k x y B δ) (h' : Relay T d j y z C ε) :
    Relay T d (k+j) x z (B+C) (δ+ε) := by
  obtain ⟨N,hx,hy,c,u,tc,hc,he⟩ := h
  obtain ⟨M,hy',hz,f,v,tf,hf,hg⟩ := h'
  have hN : N ≤ max N M := le_max_left _ _
  have hM : M ≤ max N M := le_max_right _ _
  let p := extendCircuit hN c
  let q := extendCircuit hM f
  have ep := extend_action hN c
  have eq := extend_action hM f
  refine ⟨max N M,hx.trans hN,hz.trans hM,p++q,u+v,.append (embed_tiles tc _) (embed_tiles tf _),
    by rw [Nat.cast_add]; exact add_le_add hc hf,fun i => ?_⟩
  rw [run_append]
  have tri := dist_triangle (run q (run p (ReachPad (hx.trans hN) (x i))))
    (run q (ReachPad (hy.trans hN) (y i))) (ReachPad (hz.trans hM) (z i))
  simp only [dist_eq_norm] at tri
  refine tri.trans (add_le_add ?_ ?_)
  · unfold p
    rw [← map_sub,(run q).norm_map,← ReachPad_comp hx hN,ep,← ReachPad_comp hy hN,
      ← map_sub,LinearIsometry.norm_map]
    exact he i
  · unfold q
    rw [← ReachPad_comp hy' hM,eq,← ReachPad_comp hz hM,← map_sub,
      LinearIsometry.norm_map]
    exact hg i

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Time
section

/-! The variable-width list used for the physical clock is traced
on its actual wires, including the case of no elapsed steps. -/
set_option autoImplicit false
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open Model PulseGrid DigitalPulse.Edge.Guard
variable {s d q h m N a : ℕ} {Z : Circuit s} {W : ℕ → ℕ}

theorem track (U : ∀ j, Circuit (W j)) (hw : ∀ j < h, W j ≤ N)
    (ht : ∀ j < h, DigitalPulse.Edge.Guard.Trace Z (U j) q) :
    DigitalPulse.Edge.Guard.Trace Z (timeList N U h hw) (h*q) := by
  induction h with
  | zero => rw [timeList,Nat.zero_mul]; exact .empty
  | succ h ih =>
    rw [timeList,Nat.succ_mul]
    exact .join (ih _ fun j hj => ht j (Nat.lt_succ_of_lt hj))
      (.atWires _ (ht h (Nat.lt_succ_self _)))

theorem track_budgeted (U : ∀ j, Circuit (W j)) (hw : ∀ j < h, W j ≤ N)
    (ht : ∀ j < h, budget Z d (U j) q a) :
    budget Z d (timeList N U h hw) (h*q) (h*a) := by
  induction h with
  | zero => rw [timeList,Nat.zero_mul,Nat.zero_mul]; exact ⟨0,le_rfl,.plain []⟩
  | succ h ih =>
    rw [timeList,Nat.succ_mul,Nat.succ_mul]
    exact (ih _ fun j hj => ht j (Nat.lt_succ_of_lt hj)).join
      (Visit.extend (ht h (Nat.lt_succ_self _)) _)

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Clean
section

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
      (loadCost A B n s + P + loadCost A B n s) δ := by
  have hstep : Relay T 0 q (fun i => tagged (code (a i)) (tagged (code (F (a i))) (v i)))
      (fun i => tagged (code (a i)) (tagged (code (F (a i))) (w i))) P δ := by
    obtain ⟨N,hx,hy,c,u,tc,hc,he⟩ := hu
    refine ⟨width A+N,Nat.add_le_add_left hx _,Nat.add_le_add_left hy _,
      Control.place (turn (flat (width A) N)) c,u,embed_tiles tc _,hc,?_⟩
    intro i
    unfold tagged
    rw [Reach.pad_front hx,Reach.pad_front hy,slot_run,← map_sub,LinearIsometry.norm_map]
    exact he i
  simpa only [zero_add,add_zero] using
    (((relay_free T 0 (load F h a v).close.routed).trans hstep).trans
      (relay_free T 0 (load F h a w).symm.close.routed))

end FourierSchur.DigitalPulse.Arithmetic.Marked

end
end

-- Pulse Slot Visit Power
section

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

theorem power_tiles (T : Circuit s) (q : ℕ) : Tiles T 0 (copies T q) q 0 := by
  induction q with
  | zero => exact .plain []
  | succ q ih => rw [copies_succ]; exact .append ih (.one .base)

theorem repeated_call (hb : 2 ≤ b) (q : ℕ) (h : solves T l p d hb δ) :
    Relay T 0 q (fun x : Input l b p d => exactInput hb x)
      (fun x => exactInput hb (progress x q)) 0 (q*δ) := by
  obtain ⟨hx,he⟩ := h
  refine ⟨s,hx,hx,copies T q,0,power_tiles T q,by norm_num,?_⟩
  intro x
  dsimp only
  induction q with
  | zero =>
    rw [progress_start]
    change ‖run [] _ - _‖ ≤ _
    simp [run]
  | succ j ih =>
    rw [copies_succ,run_append,progress_step,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (run T (ReachPad hx (exactInput hb (progress x j)))) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add ih (he (progress x j))

variable [NeZero u]

theorem grouped_call (hb : 2 ≤ b) (hq : 0 < q) (hm : radius b q d η ≤ 1/2)
    (h : solves T (b^2) (d+3) d hb δ) :
    Relay T 0 q (fun G : Group u b q η => G.src hb d) (fun G => G.dst hb d)
      0 (q*δ + (b:ℝ)^2 * (q * radius b q d η)) := by
  obtain ⟨N,hx,hy,c,u',t,hc,he⟩ := Visit.repeated_call hb q h
  refine ⟨N,hx,hy,c,u',t,hc,?_⟩
  intro G
  dsimp only
  rw [← G.input_eq hb hq hm]
  have hη := (norm_nonneg _).trans G.hc
  have hm' : 0 ≤ radius b q d η := by unfold radius; positivity
  have hk : (G.k.val:ℝ) ≤ (b:ℝ)^2 := by exact_mod_cast Nat.le_of_lt_succ G.k.isLt
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (ReachPad hy (exactInput hb (progress (G.input hq hm) q))) _).trans ?_
  refine add_le_add (he (G.input hq hm)) ?_
  rw [← map_sub,LinearIsometry.norm_map]
  exact (G.output_error hb hq hm).trans (mul_le_mul_of_nonneg_right hk (by positivity))

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Limit
section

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
      tagged (overflowTag i j) (if j ≤ i then run c v else v) := by
  let s : Layout (registers K) 1 (bits K) := turn (flat (bits K) 1)
  let e := turn (flat (registers K) n)
  obtain ⟨d,ed,_,v,hd,td⟩ := controlled_tiles tc false
  refine ⟨place (promote e s) d,v,embed_tiles td _,hd,?_⟩
  intro j v
  have h : overflowTag i j (s (.inl 0)) = decide (i < j) := by
    unfold overflowTag
    rw [code_pair]
    exact pack_right (flat (bits K) 1) (code (decide (i < j))) (code j) 0
  apply (Model.split e).injective
  apply PiLp.ext
  intro u
  rw [promote_control e s _ _ d ed]
  simp only [e,tagged,slot_block]
  by_cases hu : u = overflowTag i j
  · subst u
    simp [h]
  · simp [hu]

theorem length_test (i : Digit K) (j : X → Digit K) (v w : X → Space n)
    (hδ : 0 ≤ δ) (h : Relay T 0 q (fun x : {x // j x ≤ i} => v x.val)
      (fun x => w x.val) B δ) (ho : ∀ x, i < j x → w x = v x) :
    Relay T 1 q (fun x => tagged (off (j x)) (v x))
      (fun x => tagged (off (j x)) (w x)) (guardedCost K B) δ := by
  have hh : Relay T 1 q (fun x => tagged (overflowTag i (j x)) (v x))
      (fun x => tagged (overflowTag i (j x)) (w x)) (22*B) δ := by
    obtain ⟨N,hn,_,c,u,tc,hc,he⟩ := h
    obtain ⟨d,v,td,hd,ed⟩ := Marked.zero_control i c tc
    refine ⟨registers K+N,Nat.add_le_add_left hn _,Nat.add_le_add_left hn _,d,v,td,?_,?_⟩
    · refine (Nat.cast_le.mpr hd).trans ?_
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    intro x
    unfold tagged at ed ⊢
    rw [Reach.pad_front hn,Reach.pad_front hn,ed,← map_sub,LinearIsometry.norm_map]
    split
    · next hx => exact he ⟨x,hx⟩
    · next hx => rw [ho x (lt_of_not_ge hx),sub_self,norm_zero]; exact hδ
  have ht := (test i).reindex j
  have ha := (change_tag ht v).close.routed
  have hb := (change_tag ht.symm w).close.routed
  simpa only [guardedCost,zero_add,add_zero] using ((relay_free T 1 ha).trans hh).trans (relay_free T 1 hb)

theorem guarded_use (K : ℕ) (d : X → Digit (b^2)) (v w : X → Space n)
    (hδ : 0 ≤ δ) (h : Relay T 0 q v w B δ) :
    Relay T 1 q (guarded K d v) (guarded K d w) (guardedCost (K+b^2) B) δ := by
  apply Marked.length_test (threshold K b) (lengthCode d) (payload v) (payload w) hδ
  · obtain ⟨N,hx,hy,c,u,tc,hc,he⟩ := h
    refine ⟨N,hx,hy,c,u,tc,hc,?_⟩
    rintro ⟨x,hx⟩
    cases x with
    | inl x => exact he x
    | inr x =>
      change x.1.val.val ≤ b^2 at hx
      exact False.elim ((not_lt_of_ge hx) x.1.property)
  · rintro (x|x) hx
    · change b^2 < (d x).val at hx
      exact False.elim (not_lt_of_ge (Nat.le_of_lt_succ (d x).isLt) hx)
    · rfl

end FourierSchur.DigitalPulse.Arithmetic.Marked

end
end

-- Pulse Slot Visit Track
section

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
        (h*(4*Real.exp (-(A*L)) + g*Real.exp (-(A*L)))) := by
  intro κ
  choose W e V H using fun s : ℕ =>
    Play.table_prefix.{u} hg hr hk hl (capacity_room r hL c) (capacity_two hL c) hw U tu dual (p s) (sample s) (t s)
  let b := bits L c D - Moments.groupBits K (bits L c D)
  let w := Moments.groupBits K (bits L c D)
  let B := fun s => physicalStep κ k l (b:=b) (t:=w) hg hr (p s) d
  let Q := fun s => wrap (e s) (B s) (V s)
  let n := basisWidth κ k l g r
  refine ⟨trackWidth n h W,track_base n h W,timeCircuit n h Q,?_,?_,?_⟩
  · apply time_price
    intro s _
    exact Nat.cast_le.mpr (show (Q s).length ≤ perPulse K k l g r L c D κ τ U.length by
      rw [show Q s = wrap (e s) (B s) (V s) from rfl,wrap_length]
      exact Nat.add_le_add (Nat.mul_le_mul_left 2
        (physical_charge κ k l (b:=b) (u:=w) hg hr (p s) d)) (H s).1)
  · exact Visit.track Q _ (fun j _ => DigitalPulse.Edge.Guard.both_sides _ (H j).2.1)
  intro I dist x hd hk' hl' hx op v X
  refine time_error Q (fun j _ => e j) X ?_
  intro j hj
  have hj' := Nat.le_of_lt hj
  have hf := (H j).2.2 (hc j hj) hU
    (h:=j) dist x p t hd (hj'.trans hh) hk' hl' hx (fun i hi => ht i (hi.trans hj))
  exact transition (k:=k) (l:=l) (h:=j) hg hr dual dist x p t hL ha haL hD hC hd
    (Nat.le_trans hj hh) hk' hl' hx (fun i hi => ht i (Nat.lt_of_lt_of_le hi hj)) hA he d (V j) (e j) hf

end FourierSchur.PulseSlot.Visit.Play

end
end

-- Pulse Slot Visit Frame
section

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
      (stageLoad r b κ τ f + P + stageLoad r b κ τ f) δ := by
  apply Marked.use_clean (output b f z) (output_cost r b τ f z hk) Frame.reg
    (fun x => x.initial hr hb) (fun x => x.final hr hb)
  obtain ⟨N,hx,hy,c,u,tc,hc,he⟩ := h
  refine ⟨N,hx,hy,c,u,tc,hc,?_⟩
  intro D
  have hd := he (D.group hr ha)
  dsimp only at hd
  rw [Group.dst_exponential,Group.src,D.control hr hr' hq hk ha] at hd
  exact hd

variable {A c L : ℝ}

theorem plain_from_group (g : ℕ) (hr : 2*r ≤ b) (hr' : 0 < r) (hb : 2 ≤ b) (hq : 0 < q)
    (hA : 0 < A) (hc : 2 ≤ c) (hL : 1 ≤ L) (he : (b:ℝ) ≤ Real.exp (c*L))
    (hq' : (q:ℝ) ≤ Real.exp (c*L))
    (h : let d := digits A c L
         Relay T 0 q (fun x : Group (2*r) b q (loss r q (2*d) d) => x.src hb (work d+τ))
           (fun x => x.dst hb (work d+τ)) (q*P) δ) :
    Relay T 0 q (fun x : Frame g r b q (2*digits A c L) τ => x.src hr hb)
      (fun x => x.dst hr hb) (Price r b q (digits A c L) τ P) δ := by
  let d := digits A c L
  obtain ⟨hd,hm,_⟩ := bits_control hA hc hL
  have hq'' : q ≤ 2^d := by exact_mod_cast hq'.trans hm
  have hr'' : r ≤ 2^d :=
    (by omega : r ≤ b).trans (by exact_mod_cast he.trans hm)
  obtain ⟨Z,_,hz⟩ := uniform_gain
  have hg := hz r q d hr' hq hr'' hq''
  exact Marked.cleaned (f:=work d) (τ:=τ) g hr hr' hb hq (by omega) hg h

end FourierSchur.DigitalPulse.Arithmetic.Marked

end
end

-- Pulse Slot Visit Use
section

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
  obtain ⟨N,hx,hy,d,u,tu,hd',hstep⟩ := Visit.grouped_call (u:=2*r) hb hq hm' hs
  have hframe := Marked.plain_from_group (P:=0) (τ:=τ) (δ:=Real.exp (-A*L)) g hr hr' hb hq hA hc hL he hq'
    ⟨N,hx,hy,d,u,tu,by simpa using hd',fun x => (hstep x).trans herr⟩
  obtain ⟨J,h,_,U,v,tv,hcost,hU⟩ := Marked.guarded_use K (fun x : Frame g r b q (2*digits A c L) τ => x.k)
    _ _ (Real.exp_pos _).le hframe
  exact ⟨J,h,U,⟨v,Nat.cast_le.mp (hcost.trans (Nat.le_ceil _)),tv⟩,hU⟩

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Replace
section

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
    ∃ u, Tiles T d U (k*q) (u+k*a) ∧ U.length = u+k*R.length := by
  induction h with
  | empty => exact ⟨0,by simp only [Nat.zero_mul,Nat.add_zero]; exact .plain [],by simp⟩
  | elementary f => exact ⟨1,by simp only [Nat.zero_mul,Nat.add_zero]; exact .plain [f],by simp⟩
  | call => exact ⟨0,by simpa using hr,by simp⟩
  | join _ _ hi hj =>
    obtain ⟨u,hu,he⟩ := hi
    obtain ⟨v,hv,hf⟩ := hj
    refine ⟨u+v,?_,?_⟩
    · rw [Nat.add_mul,Nat.add_mul,add_add_add_comm]
      exact .append hu hv
    rw [append_cost,add_mul,he,hf]
    omega
  | atWires e _ hi =>
    obtain ⟨u,hu,he⟩ := hi
    exact ⟨u,embed_tiles hu e,by rw [place_length,he]⟩
  | permute e _ hi =>
    obtain ⟨u,hu,he⟩ := hi
    exact ⟨u,rename_tiles hu e,by rw [relabel_length,he]⟩

theorem replace (hr : budget T d R q b) (h : Guard.Trace R U k)
    (he : U.length ≤ n+k*R.length) :
    budget T d U (k*q) (n+k*b) := by
  obtain ⟨a,ha,hr⟩ := hr
  obtain ⟨u,hu,eq⟩ := subtrace hr h
  rw [eq] at he
  exact ⟨_,Nat.add_le_add (Nat.le_of_add_le_add_right he) (Nat.mul_le_mul_left _ ha),hu⟩

theorem affine (hg : g = Moments.groupCount K (bits L c D)) (k l r κ τ n : ℕ) :
    perPulse K k l g r L c D κ τ n = perPulse K k l g r L c D κ τ 0 + g*n := by
  have hd (k l p w b : ℕ) : densePrice K k l p w b κ τ n =
      densePrice K k l p w b κ τ 0 + 2^p*n := by
    simp only [densePrice,Nat.add_zero,Nat.mul_add,add_assoc]
  subst g
  unfold perPulse routingPrice bundlePrice
  dsimp only
  rw [hd,hd l k,max_add_add_right,add_assoc]
  rfl

theorem in_word {l i : ℕ} (hg : g = Moments.groupCount K (bits L c D))
    (hR : budget T d R q b) (h : Guard.Trace R U (i*(g*1)))
    (hp : (U.length:ℝ) ≤ i*(perPulse K k l g r L c D κ τ R.length:ℝ)) :
    budget T d U (i*(g*q)) (i*perPulse K k l g r L c D κ τ b) := by
  have H : U.length ≤ i * perPulse K k l g r L c D κ τ R.length := by exact_mod_cast hp
  rw [affine hg, mul_add, ← mul_assoc] at H
  rw [affine hg, mul_add, ← mul_assoc i g b, ← mul_assoc i g q]
  rw [mul_one] at h
  exact Visit.replace hR h H

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Sparse Port
section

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
    ∃ W : Circuit (M+n), budget T d W q (a+2*n) ∧ protectedRow e V W := by
  obtain ⟨C,hC,g⟩ := copy_selected e
  refine ⟨C ++ place (flat M n) V ++ dagger C,?_,fun x y => ?_⟩
  · have h := ((ordinary T d C).join (hv.embedded (flat M n))).join (ordinary T d (dagger C))
    rw [Nat.zero_add,Nat.add_zero,dagger_cost] at h
    exact h.mono (by omega)
  rw [run_append,run_append,run_dagger,← LinearIsometryEquiv.inner_map_eq_flip,g,g]
  exact marked_element _ _ _ _ _

theorem sparse_port (k t : ℕ) (hr : 2*1 ≤ b) (hb : 2 ≤ b)
    (hw : totalWidth K 1 b (2*u) u ≤ N) (U : Circuit N)
    (hU : budget T d U q ⌈PulseSlot.entry K 1 b q u 0⌉₊) :
    ∃ M, ∃ e : rowWidth k (t*K) b 0 (2*u) u ≤ M, ∃ V : Circuit M,
      budget T d V q (PulseSparseSample.rowPrice K k t b u q 0) ∧
      faithful (k:=k) (m:=t*K) (w:=0) hr hb hw U e V ∧ noCross e V := by
  obtain ⟨M,e,V,hv,tv,hf⟩ := DigitalPulse.Edge.Guard.row_compile (w:=0) k (t*K) hr hb hw U (.call (T:=U))
  have ht := Visit.replace hU tv (by rw [one_mul]; exact hv :
    V.length ≤ fullPrice K (2^widthN (k+t*K)) 2 1 b (2*u) u + 1*U.length)
  rw [one_mul,one_mul] at ht
  obtain ⟨W,hW,hp⟩ := Sparse.protect_row (signalWire e) V ht
  refine ⟨_,e.trans (Nat.le_add_right _ _),W,hW,?_,noCross_of_copy e V W hp⟩
  intro x y hx hy he
  exact (copied_start e V W hp x y he (cap_letters 0) (by positivity)).trans (hf x y hx hy he)

end FourierSchur.PulseSlot.Visit.Sparse

end
end

-- Pulse Slot Visit Sparse Finish
section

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
      ∀ i j, ‖defect V e (x i) (x j)‖ = ‖defect U h (y i) (y j)‖ := by
  obtain ⟨W,hx,hy,_,_,c,hc,he⟩ := pre
  have hw : W ≤ max W N := le_max_left _ _
  have hu : N ≤ max W N := le_max_right _ _
  obtain ⟨p,hp,ep⟩ := ReachPad_place hw c
  let D := PulseGrid.extendCircuit hu U
  have eq (x : Space N) : run D (ReachPad hu x) = ReachPad hu (run U x) := PulseGrid.extend_action hu U x
  refine ⟨max W N,hx.trans hw,p ++ D ++ dagger p,?_,?_⟩
  · have hb := ((PulseSlot.Visit.ordinary T d p).join (PulseSlot.Visit.extend hU hu)).join
      (PulseSlot.Visit.ordinary T d (dagger p))
    rw [Nat.zero_add,Nat.add_zero,dagger_cost,hp] at hb
    exact hb.mono (by omega)
  have hprep (i) : run p (ReachPad (hx.trans hw) (x i)) = ReachPad (h.trans hu) (y i) := by
    rw [← ReachPad_comp hx hw,ep,he,ReachPad_comp hy hw]
  intro i j
  rw [defect,defect,run_append,run_append,run_dagger,
    ← (run p).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply,hprep,hprep,
    ← ReachPad_comp h hu,eq,← ReachPad_comp h hu,← map_sub,LinearIsometry.norm_map]

theorem finish {x : X → L} {y : X → R}
    (pre : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n)
    (h : width R ≤ M) (D : Circuit M) (hD : budget T d D q a) :
    ∃ N, ∃ e : width L ≤ N, ∃ C : Circuit N, budget T d C q (2*n+a) ∧ SameError x y h D e C := by
  obtain ⟨N,e,C,hc,he⟩ := Counted.exact_conjugate (linear_reach (x:=x) (y:=y) pre) D h hD
  exact ⟨N,e,C,hc,fun u v u' v' ht ht' => he ⟨(u,v),ht⟩ ⟨(u',v'),ht'⟩⟩

end FourierSchur.PulseSparsePlace.Counted

end
end

-- Pulse Slot Visit Sparse Sweep
section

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
    (hd : budget T d D q a) : budget T d (sweep E S V A R h D ts) (ts.length*q) (ts.length*a) := by
  induction ts with
  | nil =>
    rw [List.length_nil,zero_mul,zero_mul]
    exact ⟨0,le_rfl,.plain []⟩
  | cons t ts ih =>
    have ht : budget T d (atSlot E S V A R t h D) q a := (hd.embedded _).rename _
    rw [List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.add_comm (ts.length*q) q,
      Nat.add_comm (ts.length*a) a]
    exact ht.join ih

theorem compile {x : X → L} {y : X → Register p m k l B κ τ}
    (pre : Reach (fun i => ket (code (x i))) (fun i => ket (code (y i))) n)
    (h : rowWidth k m B κ τ ≤ M) (U : Circuit M) (hu : budget T d U q a) :
    ∃ N, ∃ e : width L ≤ N, ∃ C : Circuit N, budget T (d+1) C (m*q) (charge n m a) ∧
      Executes x y h U e C := by
  obtain ⟨u,hu,tu⟩ := hu
  obtain ⟨D,hd,hD,v,hv,tv⟩ := controlled_tiles tu true
  have ht : budget T (d+1) D q (22*a) := ⟨v,hv.trans (Nat.mul_le_mul_left _ hu),tv⟩
  have hs : budget T (d+1) (program p l h D) (m*q) (m*(22*a)) := by
    unfold program
    simpa only [List.length_finRange] using
      sweep_budget (Context p m τ) (PulseSlot.Signals 1 κ τ) (Spare p l)
        (PulseRoutePlace.Meta p 0 k m) (PulseRoutePlace.DataRow 0 k m B) h D (List.finRange m) ht
  obtain ⟨N,e,C,hc,he⟩ := Counted.finish (x:=x) (y:=y) pre (Nat.le_add_right _ _) (program p l h D) hs
  exact ⟨N,e,C,hc,D,hD,hd,he⟩

end FourierSchur.PulseSparsePlace.Counted

end
end
