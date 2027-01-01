import Reference.PulseCircuits.VisitPayment
import Reference.PulseCircuits.VariableScan
import Reference.PulseCircuits.UseDigits
import Reference.AlphabetCircuits.GridSurround
import Reference.Interactions.ShareNarrow
import Reference.SparsePulses.SampleEmpty
import Reference.PulseCircuits.VariableVacuum
import Reference.PulseCircuits.Run
import Reference.PulseCircuits.RestrictFlip
import Reference.CircuitPrimitives.SmallUniformPathUpdate

-- Pulse Slot Visit Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The very same row program occurs q times at each physical group. The reverse pass traces the dagger sublists in reverse order. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.DigitalPulse.Edge.WithControl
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
        Visit.Paid T C (g*q) (Edge.overhead K k l p w b q d y) ∧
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

end FourierSchur.DigitalPulse.Edge.WithControl

end
end

-- Pulse Slot Visit Dense
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Require only those padded calls that occur in the printed outer product. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {s a₀ q : ℕ} {Z : Model.Circuit s}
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
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    ∃ M, ∃ hw : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V (earlier L A a dual*q) (restrictedPrice k l g r L d price a A) ∧
      ∀ x : States k l g r, SetZero x → ‖x‖ = 1 →
        ‖defect V hw (data k l e x)
          (data k l e (QueryPrecision.evolution (restricted k l h dual) (g*r:ℕ) y x))‖ ≤
          Real.exp (-A*L) := by sorry

theorem finite_original
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(g*r:ℕ)/d) t →
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    let e := size_eq hg hr
    let hw := width_le hg hr
    let f := fun v => data k l e (pad k l (inside (h.trans hw)) hw v)
    ∃ M, ∃ hp : dataSize k l (bits L countPower d) ≤ M, ∃ V : Circuit M,
      budget Z a₀ V (earlier L A a dual*q) (restrictedPrice k l g r L d price a A) ∧
      ∀ v : HaarPair.Space k l j d, ‖v‖ = 1 →
        ‖defect V hp (f v) (f (QueryPrecision.evolution (interaction k l j d dual) d x v))‖ ≤
          Real.exp (-A*L) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Unpad
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Remove the padding without changing the call tree. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 285000
set_option synthInstance.maxSize 960
set_option maxRecDepth 5200
noncomputable section
namespace FourierSchur.PulseSlot.Visit
open OriginalAlphabet OriginalAlphabet.VacuumGrid
variable {s a₀ q : ℕ} {Z : Model.Circuit s}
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

theorem dense_marked
    (hg : g = Moments.groupCount K (bits L countPower d))
    (hr : r = Moments.groupSize K (bits L countPower d))
    (hL : 240 ≤ L) (ha : (power countPower:ℝ) ≤ a) (hA : 0 < A)
    (hd : 1 ≤ d) (hD : (d:ℝ) ≤ Real.exp (a*L)) (hk : k ≤ g*r*r) (hk' : l ≤ g*r*r)
    (he : (2*bill A a)^2 ≤ L) (hj : 1 ≤ j) (h : j ≤ d) (dual : Bool)
    {x : ℝ} (hx : |x| ≤ 1)
    (hf : ∀ t : ℝ, Used L A a dual (x*(g*r:ℕ)/d) t →
      Visit.path.{0} Z a₀ q hg hr k l a (A+1+1+1) (designCoefficient a) price dual false t) :
    marked Z a₀ (earlier L A a dual*q) k l j d dual x
      (restrictedPrice k l g r L d price a A) (Real.exp (-A*L)) := by sorry

end FourierSchur.PulseSlot.Visit

end
end

-- Pulse Slot Visit Receipt
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The compiled interaction with its actual Section 6 transcript
and relative norm error, also for the exact reversed gate list. -/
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
variable {A B C σ : ℝ} {dual : Bool} {x : ℕ}

theorem audited_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) (dual : Bool) :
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
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (T+1+1+1+1+1) ∧
             ∃ t : TapeValues T C dual x,
               All.Copies T C (T+1+1) dual Q x t ∧ PerVisit T C dual Q x hx t ∧
               Supplies L D T C a dual (All.readTape t) ∧
               V.length + (dagger V).length ≤ K*(clockBudget T C B).eval L ∧
               Ledger K L D T C dual ∧
               ∀ k l j : ℕ, k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
               installed.{0} U K k l j L D T C dual ∧ auditable U K k l j L D T C dual := by sorry

end FourierSchur.PulseSlot.Visit.Printer

end
end

-- Pulse Slot Visit Sign TM
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Clamp the second sign visit to the address of the first sign visit.
All six counters are computed from the input, including branch choices. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open Model EffectiveLibraryBits EffectiveLibraryTime
open SmallEraseTM (parameters)
open SmallUniform (indexed uniform_reindex)
open GridPrinter.Request (change_width)
open Hot.Actual (pair_nat)
variable {A C B a : ℝ} {dual : Bool} {x : ℕ} {W : ℕ → ℕ}

open GridPrinter (fadd fmul)
theorem prefix_fast (A C : ℝ) :
    Fast (fun x => timePrecision (All.L x) A C + 1) := by sorry

def clipped (A C : ℝ) (dual : Bool) (z : ℕ) : Address :=
  let v := expand A C dual z
  (min v.1 (timePrecision (All.L z.unpair.1) A C+1), v.2)

theorem clipped_fast (A C : ℝ) (dual : Bool) : Fast (clipped A C dual) := by sorry

def addr (A C : ℝ) (dual : Bool) (z : ℕ) :=
  cell (parities A C dual z.unpair.1) (pulses z.unpair.1) (clipped A C dual z)

theorem addr_fast (A C : ℝ) (dual : Bool) : Fast (addr A C dual) := by sorry

theorem index_val (p : ℕ) (i : Fin (p+1+2)) :
    (Visit.index p i).val = min i.val (p+1) := by sorry

def count (A C : ℝ) (dual : Bool) (x : ℕ) :=
  (places A C x+1) * (parities A C dual x * (rounds A C x * (pulses x * (slots x * powers x))))

theorem count_fast (A C : ℝ) (dual : Bool) : Fast (count A C dual) := by sorry

def arrange (A C : ℝ) (dual : Bool) (D : ∀ x, ℕ → Circuit (W x)) :=
  fun x i => D x (addr A C dual (Nat.pair x i))

theorem uniform_arrange {D : ∀ x, ℕ → Circuit (W x)}
    (h : Generation.Uniform parameters (fun z => W z.unpair.1) (indexed D))
    (A C : ℝ) (dual : Bool) :
    Generation.Uniform parameters (fun z => W z.unpair.1) (indexed (arrange A C dual D)) := by sorry

abbrev SignedItems (A C : ℝ) (dual : Bool) (x : ℕ) :=
  SignedTrace (upper x) (All.L x) (All.d x) A C dual

def program (A C : ℝ) (dual : Bool) (x : ℕ) : List (SignedItems A C dual x) :=
  signedCalls (upper x) (All.L x) (All.d x) A C dual

theorem program_length (A C : ℝ) (dual : Bool) (x : ℕ) :
    (program A C dual x).length = count A C dual x := by sorry

def row (z : SignedItems A C dual x) :=
  location (show Items A C dual x from unsign (K:=upper x) (L:=All.L x) (D:=All.d x)
    (A:=A) (C:=C) (dual:=dual) z)

theorem lookup_at (z : SignedItems A C dual x) :
    addr A C dual (Nat.pair x (position z)) = (row z).1.val := by sorry

theorem exact_row (D : ∀ x, ℕ → Circuit (W x)) (z : SignedItems A C dual x) :
    arrange A C dual D x (position z) = D x (row z).1.val := by sorry

theorem at_ordinal (D : ∀ x, ℕ → Circuit (W x)) {i : ℕ}
    (hi : i < (program A C dual x).length) :
    arrange A C dual D x i = D x (row ((program A C dual x)[i])).1.val := by sorry

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Sign Print
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A uniform printer and inverse for all clocks in chronological order.
Both sign occurrences are included. The convention for the unused zero-size request is a single row.
At every valid size the array has precisely one row per visit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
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

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Sign Emit
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Actual ket equalities for the chronological array. Each visit uses
the sample from the corresponding cell of the unexpanded tape. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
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

def expandTape (hx : 0 < upper x) (s : TapeValues A C dual x)
    (i : Fin (extent A C dual x)) : ℝ :=
  s (row ((program A C dual x)[i.val]'(by rw [← extent_eq A C dual hx]; exact i.isLt))).1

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

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Sign Uniform
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! The shared and signed clock programs (shared tape and expanded tape) use
the same dyadic sample on every chronological occurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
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

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Sign Cost
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Non-oracle gates for the ordered clock tape and its inverse, priced
against exactly the weighted sum used in the interaction proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open Polynomial (X)
open PaddedPhysical (countPower)
variable {A B C : ℝ} {dual : Bool} {x K L D b m n : ℕ}

theorem extent_le (hL : 240 ≤ All.L x) (hx : 0 < upper x) (A C : ℝ) (dual : Bool) :
    extent A C dual x ≤ 2*allowance (upper x) (All.L x) (All.d x) A C := by sorry

theorem cost {P : Polynomial ℕ} {Q : All.clocks B (growth C)} {s : TapeValues A C dual x}
    (hL : 240 ≤ All.L x) (hx : 0 < upper x)
    (hs : PerVisit A C dual Q x hx s)
    (hw : (∑ _ : Fin (allowance (upper x) (All.L x) (All.d x) A C),
      interactionBlock (upper x) (All.L x) (All.d x)^2) ≤
        upper x * P.eval (All.L x)) :
    let V := print A C dual Q x
    V.length + (dagger V).length ≤ 2*(upper x * (extra P (slope B (growth C))).eval (All.L x)) := by sorry

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Dual Rows
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Uniform forward and reverse signed schedules for both orientations.
One row per physical tensor call, even for a compiled inactive branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open PulseGrid PulseCompact
open WithBank (aim aim_le)
variable {A B C σ : ℝ} {dual : Bool} {x : ℕ}

def success (A B C : ℝ) (dual : Bool) (Q : All.clocks B (growth C))
    (x : ℕ) (hx : 0 < upper x) (s : TapeValues A C dual x) :=
  let V := print A C dual Q x
  All.Copies A C (A+1+1) dual Q x s ∧ PerVisit A C dual Q x hx s ∧
  Supplies (All.L x) (All.d x) A C (growth C) dual (All.readTape s) ∧
  V.length + (dagger V).length ≤ 2*(upper x*(clockBudget A C B).eval (All.L x))

theorem two_sizes (A C : ℝ) (hx : 0 < upper x) :
    extent A C false x + extent A C true x =
    slotCount (upper x) (All.L x) (All.d x) A C := by sorry

theorem finish {n : ℕ} {T : Circuit n} {Q : All.clocks B (growth C)}
    (hL : 240 ≤ All.L x) (hx : 0 < upper x)
    {s : TapeValues A C dual x}
    (hc : All.Copies A C (A+1+1) dual Q x s) (hv : PerVisit A C dual Q x hx s)
    (hs : Supplies (All.L x) (All.d x) A C (growth C) dual (All.readTape s))
    (ht : signInstalled T (upper x) 0 0 1 (All.L x) (All.d x) A C dual) :
    success A B C dual Q x hx s := by sorry

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Visit Dual System
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! A fixed-length interaction with the sign and the two's-complement time
both on the input. Include the actual invoice, the reverse, workspace and the
physical signed sample array. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 1100
noncomputable section
namespace FourierSchur.PulseSlot.Visit.Printer.SignedRows
open Model OriginalAlphabet OriginalAlphabet.PulseAddress
open OriginalAlphabet.PulseAddress.Bank
open PulseGrid PulseCompact
open WithBank (aim aim_le)
variable {A B C σ : ℝ} {dual : Bool} {x : ℕ}

theorem signed_interaction (hσ : Rank.omega < σ) (hA : 0 < A) (C : ℝ) :
    let a := growth C
    let B := Tape.inner (A+1)
    let R := aim A a
    A ≤ R ∧
    ∃ Q : Bool → All.clocks B a, (∀ b, Outputs R C b (Q b)) ∧
    ∃ F G : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < G ∧
      ∀ x, let L := All.L x
           let D := All.d x
           let K := upper x
           let b := interactionBlock K L D
           let z := directFourier b L a (innerGoal R) F s
           let bs := dualList K L D R C
           allSizes R C ≤ L → ∀ hx : 0 < K, 1 ≤ D →
             (D:ℝ) ≤ Real.exp (C*L) → (K:ℝ) ≤ Real.exp (C*L) →
             ∃ o, ∃ U : Circuit o, (U.length:ℝ) ≤ fourierPrice b L G σ z E ∧
               solved U (interactionGroup K L D) L a (R+1+1+1+1+1) ∧
             ∃ t : ∀ b, TapeValues R C b x,
               (∀ b, success R B C b (Q b) x hx (t b)) ∧
               extent R C false x + extent R C true x = bs.length ∧
               QueryPhysical.squares bs ≤ 4*weightLimit K L R C ∧
               (∀ a ∈ bs, (a:ℝ) ≤ alphabetLimit K L D) ∧
               ∀ k l j : ℕ, k ≤ K → l ≤ K → 1 ≤ j → j ≤ D →
               actualPair (reduced (parts U b (controls K L D+1)))
                 (dualSpec (timePrecision L R C) k l j D)
                 (88*ordinaryBound K L R C) (dualSize K L D R C U.length)
                 bs (Real.exp (-R*L)) := by sorry

end FourierSchur.PulseSlot.Visit.Printer.SignedRows

end
end

-- Pulse Slot Variable Algorithm
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Algorithm 7.2 with physical masks. The same gate list and adjoint work
for every reference-indexed choice of the two lengths and their embeddings.
All workspace errors, every marked cell and every marked tensor call are included. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse DigitalPulse.Edge DigitalPulse.Edge.Scanned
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
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

theorem masked_algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w b q : ℕ) (L : ℝ) (hrb : 2*(2^w) ≤ b),
      0 < K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := initial (p:=p) (w:=w) (K:=K) (2*d) y.2.2.1
      let P := directCharge F B s E b σ (A+1) c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N,
        let X := Binary.Order.ordered (Binary.Order.tensor b d) hw T
        let R := Echo.Local.trigger X
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+1+c+2)*L)) ∧
        PulseSparsePlace.Controls (Echo.twin X) R ∧ R.length ≤ 30*T.length ∧
      let pre := loader Z (index (2^w) b q d)
      let U := device K b (inletCount (2^w) d) q pre R
      pre.length ≤ stageLoad (2^w) b (2*d) (ticks d) (work d) ∧
      U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*pre.length + q*R.length ∧
      ∃ M, ∃ e : Width K p w (2*d) ≤ M, ∃ C : Circuit M,
        Trace U C (2^p) ∧ Trace (dagger U) (dagger C) (2^p) ∧
        Trace R C ((2^p)*q) ∧ Trace (dagger R) (dagger C) ((2^p)*q) ∧
        Trace (dagger X) C ((2^p)*q) ∧ Trace X (dagger C) ((2^p)*q) ∧
        Trace (Echo.Local.selected X) C ((2^p)*q) ∧
        (∃ m ≤ ordinary K p w b q d y, C.length = m + ((2^p)*q)*R.length) ∧
        C.length ≤ ordinary K p w b q d y + (30*(2^p)*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → Bundle p w K), Summable (fun i => ‖(v i).state‖^2) →
          (∀ i, Promise (v i).k (v i).l hrb op q j t (v i).state) →
          let x := fun i => f (v i)
          let z := fun i => f (evolve op t (v i))
          let η := √(∑' i, ‖(v i).state‖^2) * (((2^p:ℕ):ℝ)*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Block
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Forward error on the full superposition is exactly the quadratic
sum of sector errors. This includes uncomputation of the sector labels. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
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

open DigitalPulse DigitalPulse.Edge
open DigitalPulse.Edge.Guard (Trace Certified)
open PulseGrid
attribute [local instance 9000] HaarPulse.Pulse.realNormed
variable {j₀ q : ℕ} {R₀ : Circuit j₀} {δ t : ℝ}

open Control (flat)
open GridFlagAux (turn)

def direct (op : Pulse (2^p) (2^w)) (t : ℝ) (v : Super p w K) : Super p w K :=
  fun i => (op.groupH (occupied i.1.1).card (occupied i.2.1).card).U t (v i)

theorem all_sectors (e : Width K p w κ ≤ M) (C : Circuit M) (h : Trace R₀ C q) (a : Bool) :
    let f := initial (p:=p) (w:=w) (K:=K) κ a
    let F := together (p:=p) (w:=w) (K:=K) κ a
    ∃ N, ∃ j : Width K p w κ ≤ N, ∃ D : Circuit N,
      D.length ≤ 2*chargeTag p w K κ+C.length ∧ Trace R₀ D q ∧
      ∀ x y : Super p w K, ‖defect D j (F x) (F y)‖^2 =
        ∑ i, ‖defect C e (f (enter i (x i))) (f (enter i (y i)))‖^2 := by sorry

def massSq (v : Super p w K) := ∑ i, ‖v i‖^2
def sizeOfState (v : Super p w K) := Real.sqrt (massSq v)

theorem massSq_nonneg (v : Super p w K) : 0 ≤ massSq v := by sorry

theorem size_sq (v : Super p w K) : sizeOfState v ^ 2 = massSq v := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Variable Coherent
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! One forward circuit and one adjoint on arbitrary superpositions of all
sectors, with no factor depending on the number of sectors in the loss. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 280000
noncomputable section
namespace FourierSchur.PulseSlot.Variable
open DigitalPulse DigitalPulse.Edge DigitalPulse.Edge.Scanned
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
open Binary.Order (ordered tensor cellOrder logical physical_room inletCount algorithm_cells)
open Binary.Requests (shape loader index)
open Model.Generation (Uniform)
open EffectiveLibraryBits (Fast)
open SmallEraseTM (parameters)

def fullOrdinary (K p w b q d : ℕ) (y : PulseChoice) :=
  2 * chargeTag p w K (2*d) + ordinary K p w b q d y

theorem coherent_algorithm_7_2 {σ A c : ℝ} (hσ : Rank.omega < σ) (hA : 0 < A) (hc : 2 ≤ c) :
    ∃ Z : Arithmetic.Request → ℤ, Fast Z ∧
      Uniform parameters (fun i => (shape i).total) (loader Z) ∧
      Uniform parameters (fun i => (shape i).total) (fun i => dagger (loader Z i)) ∧
    ∃ F B : ℝ, ∃ s E : ℕ, 0 < F ∧ 0 < B ∧
    ∀ (K p w b q : ℕ) (L : ℝ) (hrb : 2*(2^w) ≤ b),
      0 < K → ∀ hb : 2 ≤ b, 0 < q → 1 ≤ L →
      7*((A+2+4*c+2)/Real.log 2 + 4) ≤ L →
      (b:ℝ) ≤ Real.exp (c*L) → (q:ℝ) ≤ Real.exp (c*L) →
      ∀ (dual : Bool) (y : PulseChoice) (t : ℝ), |t| ≤ 1 →
      let op := chosen (g:=2^p) (2^w) ⟨p,rfl⟩ dual y
      let d := digits A c L
      let j := work d + ticks d
      let f := together (p:=p) (w:=w) (K:=K) (2*d) y.2.2.1
      let P := directCharge F B s E b σ (A+1) c L
      ∃ N, ∃ hw : Guard.widthAt b j ≤ N, ∃ T : Circuit N,
        let X := Binary.Order.ordered (Binary.Order.tensor b d) hw T
        let R := Echo.Local.trigger X
        (T.length:ℝ) ≤ P ∧ Guard.Solves hb hw T (Real.exp (-(A+1+c+2)*L)) ∧
        PulseSparsePlace.Controls (Echo.twin X) R ∧ R.length ≤ 30*T.length ∧
      let pre := loader Z (index (2^w) b q d)
      let U := device K b (inletCount (2^w) d) q pre R
      pre.length ≤ stageLoad (2^w) b (2*d) (ticks d) (work d) ∧
      U.length = 2*(SmallUniform.compareDigit (K+b^2) (b^2+1)).length +
        2*pre.length + q*R.length ∧
      ∃ M, ∃ e : Width K p w (2*d) ≤ M, ∃ C : Circuit M,
        Trace U C (2^p) ∧ Trace (dagger U) (dagger C) (2^p) ∧
        Trace R C ((2^p)*q) ∧ Trace (dagger R) (dagger C) ((2^p)*q) ∧
        Trace (dagger X) C ((2^p)*q) ∧ Trace X (dagger C) ((2^p)*q) ∧
        Trace (Echo.Local.selected X) C ((2^p)*q) ∧
        (∃ m ≤ fullOrdinary K p w b q d y, C.length = m + ((2^p)*q)*R.length) ∧
        C.length ≤ fullOrdinary K p w b q d y + (30*(2^p)*q)*⌈P⌉₊ ∧
        (dagger C).length = C.length ∧
        ∀ (I : Type u) (v : I → Super p w K), Summable (fun i => sizeOfState (v i)^2) →
          (∀ i (s : Sectors p w K), Promise (occupied s.1.1).card (occupied s.2.1).card hrb op q j t (v i s)) →
          let x := fun i => f (v i)
          let z := fun i => f (direct op t (v i))
          let η := √(∑' i, sizeOfState (v i)^2) * (((2^p:ℕ):ℝ)*Real.exp (-A*L))
          let ef := fun i => ‖defect C e (x i) (z i)‖^2
          let er := fun i => ‖defect (dagger C) e (z i) (x i)‖^2
          (Summable ef ∧ √(∑' i, ef i) ≤ η) ∧ (Summable er ∧ √(∑' i, er i) ≤ η) := by sorry

end FourierSchur.PulseSlot.Variable

end
end

-- Pulse Slot Sparse Cap Seed Time
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Real retained time for Algorithm 7.1. The physical alphabet has size s,
while the width promise and the denominator of the digital evolution are d. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

def normalizedTime (s d : ℕ) (y : ℝ) := y * d / s
def paddedTime (s d : ℕ) (x : ℝ) := x * s / d

theorem paddedTime_limit (s d : ℕ) (hx : |x| ≤ 1) :
    |paddedTime s d x| ≤ (s:ℝ)/d := by sorry

theorem normalizedTime_limit (hs : 1 ≤ s) (hd : 1 ≤ d) (hy : |y| ≤ (s:ℝ)/d) :
    |normalizedTime s d y| ≤ 1 := by sorry

theorem paddedTime_normalized (hs : 1 ≤ s) (hd : 1 ≤ d) (y : ℝ) :
    paddedTime s d (normalizedTime s d y) = y := by sorry

theorem normalizedTime_padded (hs : 1 ≤ s) (hd : 1 ≤ d) (x : ℝ) :
    normalizedTime s d (paddedTime s d x) = x := by sorry

def paddedClock (p s d : ℕ) (y : ℝ) : Bits (2*p+4) :=
  code (ElementaryFixed.quant p (normalizedTime s d y))

theorem paddedClock_read (p s d : ℕ) (y : ℝ) :
    Signed.duration p (paddedClock p s d y) = QueryPrecision.time p (normalizedTime s d y) := by sorry

theorem paddedClock_error (p : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) (hy : |y| ≤ (s:ℝ)/d) :
    |Signed.duration p (paddedClock p s d y)| ≤ 1 ∧
    |Signed.duration p (paddedClock p s d y) - normalizedTime s d y| ≤ ((2:ℝ)^p)⁻¹ := by sorry

theorem paddedEvolution (dual : Bool) (hs : 1 ≤ s) (hd : 1 ≤ d) (y : ℝ) :
    evolution k l s d dual (normalizedTime s d y) =
      QueryPrecision.evolution (interaction k l s d dual) s y := by sorry

theorem paddedEvolution_full (dual : Bool) (hs : 1 ≤ s) (hd : 1 ≤ d) (y : ℝ) (v : State k l s d) :
    (evolution k l s d dual (normalizedTime s d y) v).val =
      QueryPrecision.evolution (fullHamiltonian k l s dual) s y v.val := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end

-- Pulse Slot Sparse Cap Seed Time Error
section
/- Frozen Comparator reference only. Never imported by the solution. -/

/-! Rounding costs on the full padded alphabet. Both the alphabet and
the width are exponentially bounded. Their relative order is immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1080
noncomputable section
namespace FourierSchur.PulseSlot.Variable.Physical.Query.Wire
open Model OriginalAlphabet OriginalAlphabet.Retained
open BitCircuit (code)
open PaddedPhysical (countPower)
open HaarFinalParam (power)
open scoped Classical Real
variable {k l s d p w K L : ℕ} {A C a x y : ℝ}

theorem paddedHamiltonian_bound (k l : ℕ) (dual : Bool) (hL : 240 ≤ L)
    (hs : (s:ℝ) ≤ Real.exp (C*L)) (hd : (d:ℝ) ≤ Real.exp (C*L)) :
    ‖interaction k l s d dual‖ ≤ Real.exp ((4*C+2)*L) := by sorry

theorem paddedTime_error (A : ℝ) (dual : Bool) (hL : 240 ≤ L)
    (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hS : (s:ℝ) ≤ Real.exp (C*L)) (hD : (d:ℝ) ≤ Real.exp (C*L))
    (hp : p = timePrecision L A C)
    (hy : |y| ≤ (s:ℝ)/d) (v : State k l s d) :
    let t := Signed.duration p (paddedClock p s d y)
    ‖evolution k l s d dual t v - evolution k l s d dual (normalizedTime s d y) v‖ ≤
      ‖v‖ * Real.exp (-(A+1)*L) := by sorry

open Restrict (act)

def paddedAction (dual : Bool) (y : ℝ) (v : Restrict.Raw p w K s d) : Restrict.Raw p w K s d :=
  act dual (normalizedTime s d y) v

theorem paddedAction_sector (dual : Bool) (hs : 1 ≤ s) (hd : 1 ≤ d)
    (y : ℝ) (v : Restrict.Raw p w K s d) (i : Sectors p w K) :
    (paddedAction dual y v i).val =
      QueryPrecision.evolution (fullHamiltonian (occupied i.1.1).card (occupied i.2.1).card s dual)
        s y (v i).val := by sorry

theorem paddedAction_error {q : ℕ} (A : ℝ) (dual : Bool) (hL : 240 ≤ L)
    (hs : 1 ≤ s) (hd : 1 ≤ d)
    (hS : (s:ℝ) ≤ Real.exp (C*L)) (hD : (d:ℝ) ≤ Real.exp (C*L))
    (hq : q = timePrecision L A C) (t : Bits (2*q+4))
    (v : Restrict.Raw p w K s d) (hy : v ≠ 0 → |y| ≤ (s:ℝ)/d ∧ paddedClock q s d y = t) :
    ‖act dual (Signed.duration q t) v - paddedAction dual y v‖ ≤ ‖v‖ * Real.exp (-(A+1)*L) := by sorry

end FourierSchur.PulseSlot.Variable.Physical.Query.Wire

end
end
